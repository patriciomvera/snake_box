import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s35602 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227943) (lf 90117) (lf 90117)) (node (lf 990879889489035404) (lf 8412526031313100505116) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 32438948806682) (lf 8412724220483030745172) (lf 32438948806682) (lf 32438948806682)) (node (lf 51683154083866) (lf 7305658327697637818380) (lf 51683154083866) (lf 51683154083866))) (node (node (lf 7379382255801213173892) (lf 864776894657298443) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8338730055520019054755) (lf 8855337969871575646252) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 1103489670241091596) (lf 1613893) (lf 1613893)) (node (lf 106993846205060452603936802) (lf 828752501456273430) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 1543675923) (lf 1026932871938015243) (lf 1543675923) (lf 1543675923)) (node (lf 102266259726498) (lf 9150593965840568942644) (lf 102266259726498) (lf 102266259726498)) (node (lf 99740291179273090748661770) (lf 1103503967247908926) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080994217999302828) (lf 7305676353091263610912) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 88520954929301) (lf 8412526029114077249560) (lf 88520954929301) (lf 88520954929301)) (node (lf 132503030833297) (lf 8855446067257749012544) (lf 132503030833297) (lf 132503030833297)) (node (lf 1080987069697327304) (lf 7305658325498614562824) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 16040845503) (lf 104465953521726) (lf 16040845503) (lf 16040845503)))) (node (node (node (lf 1204359) (lf 3309887) (lf 1204359) (lf 1204359)) (node (lf 10671579287) (lf 8265042150715703230492) (lf 10671579287) (lf 10671579287)) (node (lf 12953575611) (lf 1008926170412744794) (lf 12953575611) (lf 12953575611)) (node (lf 15101305037) (lf 6493929535256949604372) (lf 15101305037) (lf 15101305037))) (node (node (lf 112710479093893) (lf 1116987273641295883) (lf 112710479093893) (lf 112710479093893)) (node (lf 15369347237) (lf 9150611975841031946284) (lf 15369347237) (lf 15369347237)) (node (lf 125908377182403) (lf 1103489670912180246) (lf 125908377182403) (lf 125908377182403)) (node (lf 1099008066820260036) (lf 8781415873493153955862) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 46732801122323) (lf 1026940568519524363) (lf 46732801122323) (lf 46732801122323)) (node (lf 130303739076749) (lf 7527172404258653405242) (lf 130303739076749) (lf 130303739076749)) (node (lf 5167939596) (lf 5682227753418909384712) (lf 5167939596) (lf 5167939596)) (node (lf 62129856913457) (lf 828753601907441700) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10805780617) (lf 7379562404179991855128) (lf 10805780617) (lf 10805780617)) (node (lf 12550824099) (lf 9150503904843137646664) (lf 12550824099) (lf 12550824099)) (node (lf 1794259) (lf 101164197412872) (lf 1794259) (lf 1794259)) (node (lf 3187075) (lf 1071964470836527172) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 4630683653) (lf 4630683653)) (node (lf 87046200935750735069642768) (lf 9150566931048665137180) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 35738356162593) (lf 1117015860944126048) (lf 35738356162593) (lf 35738356162593)) (node (lf 1843423) (lf 7305658332095684329492) (lf 1843423) (lf 1843423))) (node (node (lf 647199) (lf 918836583665713163) (lf 647199) (lf 647199)) (node (lf 11879637157) (lf 9150449850652492824628) (lf 11879637157) (lf 11879637157)) (node (lf 12027628456416746422278) (lf 1103475378200330276) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 130857387704518) (lf 882787997316579350) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 99516339658901) (lf 1035953267681312868) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449600047) (lf 1008908578226700346) (lf 7449600047) (lf 7449600047)) (node (lf 5302214727) (lf 7305577260705321746440) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 909828290939273254) (lf 811091) (lf 811091))) (node (node (lf 102814874558611) (lf 8855355973274968883224) (lf 102814874558611) (lf 102814874558611)) (node (lf 1098979476296204436) (lf 1008916274808094792) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1728711) (lf 6051198665889813790732) (lf 1728711) (lf 1728711)) (lf 3178765))) (node (node (node (lf 581639) (lf 126452897726475) (lf 581639) (lf 581639)) (node (lf 8265006124671624773776) (lf 8486313016404165951532) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1153027620231053472) (lf 1103473177297993736) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 123710025212065) (lf 891794097059708948) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 2214731789) (lf 1035933474257109003) (lf 2214731789) (lf 2214731789)) (node (lf 25841543503907) (lf 8043735278220454035508) (lf 25841543503907) (lf 25841543503907)) (node (lf 57729259970569) (lf 134701583761450) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960349040712) (lf 828753601236353050) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10256524826167014998022) (lf 8412417942723020161048) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 62125695672337) (lf 900825485704495168) (lf 62125695672337) (lf 62125695672337)) (node (lf 13893214409) (lf 828750301493461000) (lf 13893214409) (lf 13893214409)) (node (lf 205616728432742) (lf 7305766430581369323562) (lf 205616728432742) (lf 205616728432742))) (node (node (lf 17594132414476) (lf 8486529178191163850776) (lf 17594132414476) (lf 17594132414476)) (node (lf 1581241) (lf 8855419052257054507084) (lf 1581241) (lf 1581241)) (node (lf 2040009) (lf 6493929530858903093260) (lf 2040009) (lf 2040009)) (lf 3277079)))) (node (node (node (node (lf 548871) (lf 3162411) (lf 548871) (lf 548871)) (node (lf 4228128799) (lf 9150395794262824747036) (lf 4228128799) (lf 4228128799)) (node (lf 104466155454634) (lf 9150593983432754987092) (lf 104466155454634) (lf 104466155454634)) (node (lf 122610245066907) (lf 891813890684928012) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 614411) (lf 1035913685262712860) (lf 614411) (lf 614411)) (node (lf 29140078338053) (lf 8043735273822407524396) (lf 29140078338053) (lf 29140078338053)) (node (lf 46734412161093) (lf 1103464382010146836) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007363) (lf 6494001593950499291158) (lf 15504007363) (lf 15504007363))) (node (node (lf 1812127763) (lf 1080976068271767563) (lf 1812127763) (lf 1812127763)) (node (lf 24741897609229) (lf 9150611980239078457396) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410282221763) (lf 1103503967650562116) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856929839) (lf 891813892027105312) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 101715631349911) (lf 9150395792063801491480) (lf 101715631349911) (lf 101715631349911)) (node (lf 132504104607889) (lf 9150611986836148224064) (lf 132504104607889) (lf 132504104607889)) (node (lf 1080987069697294480) (lf 828755799051681800) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 140753462083774) (lf 999907981276201030) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 1597587) (lf 3342661) (lf 1597587) (lf 1597587)) (node (lf 14966579351) (lf 8855337961075482624028) (lf 14966579351) (lf 14966579351)) (node (lf 12953575583) (lf 8855464095949909688410) (lf 12953575583) (lf 12953575583)) (node (lf 14832738461) (lf 8781325800401094754324) (lf 14832738461) (lf 14832738461))) (node (node (lf 918820095555379332) (lf 918833285130780683) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 99517413499013) (lf 7379535397975390371892) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907571875973) (lf 134700241584150) (lf 125907571875973) (lf 125907571875973)) (node (lf 1099008066820014244) (lf 7453277321781414592534) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 46731190509573) (lf 1080983764853276679) (lf 46731190509573) (lf 46731190509573)) (node (lf 1062944631225090188) (lf 8412616119798322495546) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13758980237) (lf 6272523563778688778248) (lf 13758980237) (lf 13758980237)) (node (lf 7584153648) (lf 7453376408669798318116) (lf 7584153648) (lf 7584153648))) (node (node (lf 1269787) (lf 8855301930079440338968) (lf 1269787) (lf 1269787)) (node (lf 29140413874196) (lf 8486457146985404858440) (lf 29140413874196) (lf 29140413874196)) (node (lf 14698569875) (lf 882780300735184904) (lf 14698569875) (lf 14698569875)) (node (lf 3252619) (lf 999907975907491910) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074084997) (lf 3309929) (lf 11074084997) (lf 11074084997)) (node (lf 106113677910169) (lf 8486529180390187106332) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362469408) (lf 1080989262411546724) (lf 4362469408) (lf 4362469408)) (node (lf 1827035) (lf 7453250299084138692628) (lf 1827035) (lf 1827035))) (node (node (lf 1302673) (lf 1035930175722176523) (lf 1302673) (lf 1302673)) (node (lf 12416508041) (lf 8265042163909842763828) (lf 12416508041) (lf 12416508041)) (node (lf 12027736546106338197510) (lf 1103490771363348516) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1071983720075411622) (lf 891795196571336726) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 117110136316053) (lf 1117018060974129252) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040468655) (lf 8855464078357723643962) (lf 16040468655) (lf 16040468655)) (node (lf 7449731143) (lf 5903633718300100444168) (lf 7449731143) (lf 7449731143)) (node (lf 2007267) (lf 7305793449980110340134) (lf 2007267) (lf 2007267))) (node (node (lf 120409073901723) (lf 8486457120597125791768) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416508055) (lf 1026930673317609544) (lf 12416508055) (lf 12416508055)) (node (lf 1630359) (lf 828743704692031500) (lf 1630359) (lf 1630359)) (lf 3293453))) (node (node (node (lf 1630343) (lf 864774700399067160) (lf 1630343) (lf 1630343)) (node (lf 2617548835) (lf 7379535393577343860780) (lf 2617548835) (lf 2617548835)) (node (lf 5033730115) (lf 1103489669972656136) (lf 5033730115) (lf 5033730115)) (node (lf 15101321377) (lf 1071938082557460500) (lf 15101321377) (lf 15101321377))) (node (node (lf 3288604689) (lf 918844284206678088) (lf 3288604689) (lf 3288604689)) (node (lf 58827831894059) (lf 954862084163272756) (lf 58827831894059) (lf 58827831894059)) (node (lf 13490512009) (lf 1103490772168654896) (lf 13490512009) (lf 13490512009)) (node (lf 61030076801099) (lf 891813891624452122) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1252017190627065862) (lf 9150287705672744402968) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 11216124835161333678096) (lf 8486421113790339317824) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16174932169) (lf 7453205256490795139080) (lf 16174932169) (lf 16174932169)) (node (lf 991350) (lf 8781541985277836836906) (lf 991350) (lf 991350))) (node (node (lf 88521223397517) (lf 1035911484293300248) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115288703129) (lf 8486529206778466173004) (lf 106115288703129) (lf 106115288703129)) (node (lf 16711950549) (lf 7453160222693544607756) (lf 16711950549) (lf 16711950549)) (lf 3244315)))) (node (node (node (node (lf 286739) (lf 3178801) (lf 286739) (lf 286739)) (node (lf 6375596059) (lf 7379562406379015110684) (lf 6375596059) (lf 6375596059)) (node (lf 855786745484361882) (lf 1035944469642133588) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999920078253801626) (lf 7305793435686459179020) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 81000833945388945089052676) (lf 1116978477548142603) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10773348927598900822020) (lf 8855392013067104190508) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 46734412128261) (lf 134702523645972) (lf 46734412128261) (lf 46734412128261)) (node (lf 57731139018789) (lf 747680008495218710) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 14161191059) (lf 1035944471588290644) (lf 14161191059) (lf 14161191059)) (node (lf 24741830492172) (lf 1080962874132480052) (lf 24741830492172) (lf 24741830492172)) (node (lf 119860593524939) (lf 1103503967784779846) (lf 119860593524939) (lf 119860593524939)) (node (lf 132507192058063) (lf 855771897110446112) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12416393367) (lf 7822257240352062128152) (lf 12416393367) (lf 12416393367)) (node (lf 3557187619) (lf 9150666030031676768320) (lf 3557187619) (lf 3557187619)) (node (lf 5704933443) (lf 7231916385199915925512) (lf 5704933443) (lf 5704933443)) (node (lf 2105569) (lf 130854232637544) (lf 2105569) (lf 2105569)))) (node (node (node (lf 872488965) (lf 3260743) (lf 872488965) (lf 872488965)) (node (lf 53330676293663) (lf 8043735265026314502172) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819325103) (lf 1117012562409242714) (lf 12819325103) (lf 12819325103)) (node (lf 12913153249393756454942) (lf 828750302298767380) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 139275) (lf 1008905281637974068) (lf 139275) (lf 139275)) (node (lf 10847144907794593103878) (lf 7379562419573154644020) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125908377182341) (lf 1103489671180615706) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731273252903) (lf 882806692101259286) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 83418980732527781374738436) (lf 1117012563415990362) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719399) (lf 9150485882748046737466) (lf 3288719399) (lf 3288719399)) (node (lf 15906480325) (lf 7305541231908302716936) (lf 15906480325) (lf 15906480325)) (node (lf 141303419363505) (lf 828755801064947750) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 50031738740763) (lf 8043681219631762702360) (lf 50031738740763) (lf 50031738740763)) (node (lf 3557064724) (lf 8265123239698251857992) (lf 3557064724) (lf 3557064724)) (node (lf 46734747664404) (lf 891787499989942280) (lf 46734747664404) (lf 46734747664404)) (lf 3318163))) (node (node (node (lf 13221601413) (lf 3342703) (lf 13221601413) (lf 13221601413)) (node (lf 106113677893777) (lf 9150620974244193681436) (lf 106113677893777) (lf 106113677893777)) (node (lf 141300197744801) (lf 1117019159479009382) (lf 141300197744801) (lf 141300197744801)) (node (lf 1827023) (lf 7453277320681902964756) (lf 1827023) (lf 1827023))) (node (node (lf 1433735) (lf 918839882200645643) (lf 1433735) (lf 1433735)) (node (lf 12416589961) (lf 8855337974269622157364) (lf 12416589961) (lf 12416589961)) (node (lf 15503794375) (lf 134702523793446) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642343) (lf 8781559988681230073878) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 117110136283269) (lf 1117019159478976523) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819226791) (lf 1116994970223198266) (lf 12819226791) (lf 12819226791)) (node (lf 1827023) (lf 7305586267904576503816) (lf 1827023) (lf 1827023)) (node (lf 1859763) (lf 8781541983078813581350) (lf 1859763) (lf 1859763))) (node (node (lf 981886983952629915) (lf 8265123213309972791320) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 104465954128038) (lf 8855473093253559795784) (lf 104465954128038) (lf 104465954128038)) (node (lf 122059885166742) (lf 7453151215494289850380) (lf 122059885166742) (lf 122059885166742)) (lf 3260687))) (node (node (node (lf 9740205138888510980100) (lf 1008889888475185176) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11476967587) (lf 9150449846254446313516) (lf 11476967587) (lf 11476967587)) (node (lf 14161584323) (lf 134699302060040) (lf 14161584323) (lf 14161584323)) (node (lf 1843361) (lf 6493974572352735019030) (lf 1843361) (lf 1843361))) (node (node (lf 1187981) (lf 1008916276754251848) (lf 1187981) (lf 1187981)) (node (lf 90068884532267569981440010) (lf 8486484157588052852788) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13490495625) (lf 134703329247300) (lf 13490495625) (lf 13490495625)) (node (lf 60480320782378) (lf 7453376403172240179226) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1237139) (lf 7822194189957278826520) (lf 1237139) (lf 1237139)) (node (lf 12953460911) (lf 8412670166292385923136) (lf 12953460911) (lf 12953460911)) (node (lf 13758963857) (lf 828752500516749320) (lf 13758963857) (lf 13758963857)) (node (lf 2105589) (lf 1071957878195994672) (lf 2105589) (lf 2105589))) (node (node (lf 88521223348365) (lf 9150666008041444212760) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711688377) (lf 8855473095452583051340) (lf 16711688377) (lf 16711688377)) (node (lf 16711950537) (lf 7305604284502109274124) (lf 16711950537) (lf 16711950537)) (lf 3211553)))) (node (node (node (node (lf 1106053) (lf 3309873) (lf 1106053) (lf 1106053)) (node (lf 10805829787) (lf 9150449837458353291292) (lf 10805829787) (lf 10805829787)) (node (lf 11732417495893935505438) (lf 1117009263874359380) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14832853205) (lf 8781541968785162420236) (lf 14832853205) (lf 14832853205))) (node (node (lf 95118293082253) (lf 94565113888779) (lf 95118293082253) (lf 95118293082253)) (node (lf 99517413499043) (lf 8486511174787770613804) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111478853827) (lf 1103469879702585366) (lf 117111478853827) (lf 117111478853827)) (node (lf 57181383196708) (lf 7231889371298733047830) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 12013756563) (lf 1117009264881107028) (lf 12013756563) (lf 12013756563)) (node (lf 95119232770189) (lf 7527136375461634375738) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 134705073422430) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911055) (lf 7453376406470775062560) (lf 16040911055) (lf 16040911055))) (node (node (lf 101715094446217) (lf 8486340027006813945880) (lf 101715094446217) (lf 101715094446217)) (node (lf 12148170899) (lf 8412634141893413404744) (lf 12148170899) (lf 12148170899)) (node (lf 1745107) (lf 855785093397463048) (lf 1745107) (lf 1745107)) (node (lf 17248952545) (lf 8191246189211708604484) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1409392645) (lf 3195211) (lf 1409392645) (lf 1409392645)) (node (lf 53328528744465) (lf 8855392004271011168284) (lf 53328528744465) (lf 53328528744465)) (node (lf 12819325087) (lf 8855464099248444571744) (lf 12819325087) (lf 12819325087)) (node (lf 123710025195727) (lf 6272631656766815633428) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 253963) (lf 1116991671687872519) (lf 253963) (lf 253963)) (node (lf 15503515811) (lf 8412580087702768582708) (lf 15503515811) (lf 15503515811)) (node (lf 8412670170696942895236) (lf 1103489671583268896) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143526599) (lf 1071957876451164182) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 99516339626131) (lf 1035951066443415563) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243499) (lf 9150539925943575281722) (lf 4228243499) (lf 4228243499)) (node (lf 121509793800333) (lf 5682263782215928414216) (lf 121509793800333) (lf 121509793800333)) (node (lf 1153054011731837104) (lf 8781442903887011250214) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 85232590957989897410068490) (lf 8855337958876459368472) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1098979476296319140) (lf 8855419050058031251528) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14832804037) (lf 1071931485487693832) (lf 14832804037) (lf 14832804037)) (lf 3227913))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 123708011454617) (lf 7527082324569524437036) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197630113) (lf 1103463281693196296) (lf 141300197630113) (lf 141300197630113)) (node (lf 6510329888) (lf 7305793440084505690132) (lf 6510329888) (lf 6510329888))) (node (node (lf 1695919) (lf 981890277923356683) (lf 1695919) (lf 1695919)) (node (lf 101166211170440) (lf 8486421107193269551156) (lf 101166211170440) (lf 101166211170440)) (node (lf 1646665) (lf 1103512761730449446) (lf 1646665) (lf 1646665)) (node (lf 62129454227529) (lf 7305631313796454940698) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7822230218758660702340) (lf 6346382606463792283672) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737416622125) (lf 8043681241621995257920) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040714443) (lf 7453178234893030866952) (lf 16040714443) (lf 16040714443)) (node (lf 2007269) (lf 891813892698193962) (lf 2007269) (lf 2007269))) (node (node (lf 18143888236557) (lf 9150566928849641881624) (lf 18143888236557) (lf 18143888236557)) (node (lf 104465551376534) (lf 9150666034429723279432) (lf 104465551376534) (lf 104465551376534)) (node (lf 1745049) (lf 5903633720499123699724) (lf 1745049) (lf 1745049)) (lf 3227925))) (node (node (node (lf 13490004101) (lf 1116976279532273688) (lf 13490004101) (lf 13490004101)) (node (lf 12013854883) (lf 8265042159511796252716) (lf 12013854883) (lf 12013854883)) (node (lf 15235342531) (lf 1103472078054785036) (lf 15235342531) (lf 15235342531)) (node (lf 6913040483) (lf 720658410730946582) (lf 6913040483) (lf 6913040483))) (node (node (lf 11879587985) (lf 1035937874518523976) (lf 11879587985) (lf 11879587985)) (node (lf 837765199746654370) (lf 8412724202890844700724) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 58829040083011) (lf 16443179112) (lf 58829040083011) (lf 58829040083011)) (node (lf 16175177901) (lf 828753601639006240) (lf 16175177901) (lf 16175177901))) (node (node (lf 13745439023113) (lf 7379508360984463310872) (lf 13745439023113) (lf 13745439023113)) (node (lf 11879686289) (lf 9150539929242110165056) (lf 11879686289) (lf 11879686289)) (node (lf 16175079625) (lf 738665112659066888) (lf 16175079625) (lf 16175079625)) (node (lf 2007261) (lf 891809490222497840) (lf 2007261) (lf 2007261))) (node (node (lf 720662262378037388) (lf 8412490002516081475612) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 32439015923739) (lf 9150666036628746534988) (lf 32439015923739) (lf 32439015923739)) (node (lf 1794139) (lf 8191075021639542636556) (lf 1794139) (lf 1794139)) (lf 3227941))))) (node (node (node (node (node (lf 155653) (lf 3260711) (lf 155653) (lf 155653)) (node (lf 1302559) (lf 8486313007608072929308) (lf 1302559) (lf 1302559)) (node (lf 105015911276699) (lf 8486511196778003169364) (lf 105015911276699) (lf 105015911276699)) (node (lf 51683154018330) (lf 828755799320117260) (lf 51683154018330) (lf 51683154018330))) (node (node (lf 106507) (lf 954848888546885643) (lf 106507) (lf 106507)) (node (lf 1351717) (lf 9150485875051465343020) (lf 1351717) (lf 1351717)) (node (lf 42336097181763) (lf 1103490769752735756) (lf 42336097181763) (lf 42336097181763)) (node (lf 15504023779) (lf 7305649325995941199894) (lf 15504023779) (lf 15504023779))) (node (node (lf 1812111379) (lf 1035940071326973963) (lf 1812111379) (lf 1812111379)) (node (lf 1417261) (lf 8486529193584326639668) (lf 1417261) (lf 1417261)) (node (lf 99740291233317385855918090) (lf 134702925938750) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1957999) (lf 765699904562872352) (lf 1957999) (lf 1957999))) (node (node (lf 84122774184073) (lf 8486313005409049673752) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953460881) (lf 9150593972437638709312) (lf 12953460881) (lf 12953460881)) (node (lf 1008919579920498832) (lf 7453232278088559411208) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 17181819102) (lf 891820490707484740) (lf 17181819102) (lf 17181819102)))) (node (node (node (lf 1335431) (lf 3350935) (lf 1335431) (lf 1335431)) (node (lf 12819095707) (lf 8412616103305648078876) (lf 12819095707) (lf 12819095707)) (node (lf 106115691405487) (lf 8855446081551400173658) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101304989) (lf 828744804740546580) (lf 15101304989) (lf 15101304989))) (node (node (lf 112711552835717) (lf 864790093561856052) (lf 112711552835717) (lf 112711552835717)) (node (lf 12148056197) (lf 9150620983040286703660) (lf 12148056197) (lf 12148056197)) (node (lf 125907840344261) (lf 1103490770423824406) (lf 125907840344261) (lf 125907840344261)) (node (lf 1099008066820260004) (lf 828759098526138390) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 29139004497941) (lf 1035947770123173978) (lf 29139004497941) (lf 29139004497941)) (node (lf 792728653582860428) (lf 7822320309438543102010) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13758980293) (lf 5903588682303826657288) (lf 13758980293) (lf 13758980293)) (node (lf 7584202856) (lf 7305676355290286866468) (lf 7584202856) (lf 7584202856))) (node (node (lf 12416458905) (lf 8043645190834743672856) (lf 12416458905) (lf 12416458905)) (node (lf 12550824083) (lf 8043735289215570313288) (lf 12550824083) (lf 12550824083)) (node (lf 1728707) (lf 7305793433487435923464) (lf 1728707) (lf 1728707)) (node (lf 3195139) (lf 8191264204709729747014) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630814725) (lf 3342687) (lf 4630814725) (lf 4630814725)) (node (lf 88521357631641) (lf 8412724189696705167388) (lf 88521357631641) (lf 88521357631641)) (node (lf 4362584112) (lf 9150666047623862812768) (lf 4362584112) (lf 4362584112)) (node (lf 15101321423) (lf 747678908983590932) (lf 15101321423) (lf 15101321423))) (node (node (lf 647215) (lf 954865381221548043) (lf 647215) (lf 647215)) (node (lf 12416508069) (lf 7527172400960118521908) (lf 12416508069) (lf 12416508069)) (node (lf 98531217785703672605851654) (lf 1103478676735262756) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130857387704486) (lf 8781532967083465801750) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 117108525703317) (lf 1035953265466703883) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702699) (lf 8855446063959214129210) (lf 11879702699) (lf 11879702699)) (node (lf 6375989323) (lf 7453151213295266594824) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 999900283486847014) (lf 811059) (lf 811059))) (node (node (lf 120407060603027) (lf 9150503878454858579992) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416606359) (lf 8855446071655795523656) (lf 12416606359) (lf 12416606359)) (node (lf 1728663) (lf 6124985642184786214924) (lf 1728663) (lf 1728663)) (lf 3195149))) (node (node (node (lf 1122439) (lf 136348502523915) (lf 1122439) (lf 1122439)) (node (lf 8265006124671624741008) (lf 810742498040643628) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1153027619828400288) (lf 1103478674856214536) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1843423) (lf 8781541973183208931348) (lf 1843423) (lf 1843423))) (node (node (lf 3288473613) (lf 1080969472745799744) (lf 3288473613) (lf 3288473613)) (node (lf 32438747504683) (lf 8265096207105371308084) (lf 32438747504683) (lf 32438747504683)) (node (lf 13490512069) (lf 134702523875376) (lf 13490512069) (lf 13490512069)) (node (lf 13282196222757368004680) (lf 828755800259641370) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 10256524826167014998022) (lf 8486204919017992585240) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 62126769446929) (lf 8855337980866691924032) (lf 62126769446929) (lf 62126769446929)) (node (lf 15101190349) (lf 7010483398720960593928) (lf 15101190349) (lf 15101190349)) (node (lf 2039929) (lf 7305793452179133595690) (lf 2039929) (lf 2039929))) (node (node (lf 15944663597068) (lf 1026904285038542872) (lf 15944663597068) (lf 15944663597068)) (node (lf 12953526425) (lf 9150566957436944203852) (lf 12953526425) (lf 12953526425)) (node (lf 1646745) (lf 828744804203675660) (lf 1646745) (lf 1646745)) (lf 3293463)))) (node (node (node (node (lf 155659) (lf 3195179) (lf 155659) (lf 155659)) (node (lf 6375612447) (lf 7379535384781250838556) (lf 6375612447) (lf 6375612447)) (node (lf 104466155454618) (lf 8486529211176512684116) (lf 104466155454618) (lf 104466155454618)) (node (lf 122610245001371) (lf 909828289194442764) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1155085) (lf 1035913683047514123) (lf 1155085) (lf 1155085)) (node (lf 55528894341157) (lf 8265096202707324796972) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530505183301) (lf 1103472078591655956) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007331) (lf 828753600967917590) (lf 15504007331) (lf 15504007331))) (node (node (lf 10134659219) (lf 1117004865827602439) (lf 10134659219) (lf 10134659219)) (node (lf 26941055082509) (lf 1035926877456089140) (lf 26941055082509) (lf 26941055082509)) (node (lf 120410416439491) (lf 134703328591940) (lf 120410416439491) (lf 120410416439491)) (node (lf 110620845065368920025317422) (lf 999900283084193824) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10805780631) (lf 7084387477402337886232) (lf 10805780631) (lf 10805780631)) (node (lf 8855301943827497320592) (lf 1035933474525855808) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1080987069563076752) (lf 7305676339897124077576) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 15973728446) (lf 108864000032838) (lf 15973728446) (lf 15973728446)))) (node (node (node (lf 1597603) (lf 3162439) (lf 1597603) (lf 1597603)) (node (lf 14966841503) (lf 9150485866255372320796) (lf 14966841503) (lf 14966841503)) (node (lf 1581247) (lf 9150612001129799385178) (lf 1581247) (lf 1581247)) (node (lf 8265136760400524181660) (lf 5903651739295679725588) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 918828891648401540) (lf 954862086109429812) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 125905692565637) (lf 8264979113515059462196) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377247941) (lf 1103512760656707606) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 792716004769005590) (lf 1892455) (lf 1892455))) (node (node (lf 46732801187861) (lf 1080983766396960858) (lf 46732801187861) (lf 46732801187861)) (node (lf 1062946280693858444) (lf 8486403096093294919738) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 112713566560397) (lf 6493884492663606050824) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194349) (lf 8191246171619522560036) (lf 16175194349) (lf 16175194349))) (node (node (lf 32437673631771) (lf 9150449835259330035736) (lf 32437673631771) (lf 32437673631771)) (node (lf 3557179428) (lf 954873079279550536) (lf 3557179428) (lf 3557179428)) (node (lf 1744981) (lf 8781532959386884407304) (lf 1744981) (lf 1744981)) (node (lf 3260675) (lf 8781650087062056714310) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221568645) (lf 3342697) (lf 13221568645) (lf 13221568645)) (node (lf 88521223381137) (lf 1026906484061798428) (lf 88521223381137) (lf 88521223381137)) (node (lf 106115691389105) (lf 1117018059967381604) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967070879) (lf 765693307493105684) (lf 14967070879) (lf 14967070879))) (node (node (lf 1433745) (lf 1080966174210916410) (lf 1433745) (lf 1433745)) (node (lf 12416589989) (lf 8412616116499787612212) (lf 12416589989) (lf 12416589989)) (node (lf 13490512067) (lf 1103503965503078436) (lf 13490512067) (lf 13490512067)) (node (lf 62129454243941) (lf 8781541974282720559126) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 99516339626117) (lf 1117018059967332363) (lf 99516339626117) (lf 99516339626117)) (node (lf 11745452199) (lf 9150611983537613340730) (lf 11745452199) (lf 11745452199)) (node (lf 7449862223) (lf 6124994647185017716744) (lf 7449862223) (lf 7449862223)) (node (lf 2007251) (lf 882796793409601574) (lf 2007251) (lf 2007251))) (node (node (lf 120409073868947) (lf 954846691000483864) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819259543) (lf 8855464086054305038408) (lf 12819259543) (lf 12819259543)) (node (lf 14967005383) (lf 7010429357724455305228) (lf 14967005383) (lf 14967005383)) (lf 3162383))) (node (node (node (lf 1122313) (lf 900803497418096664) (lf 1122313) (lf 1122313)) (node (lf 2885984291) (lf 9150422824656682041388) (lf 2885984291) (lf 2885984291)) (node (lf 5033746499) (lf 1103490769484300296) (lf 5033746499) (lf 5033746499)) (node (lf 1843421) (lf 828747003898052630) (lf 1843421) (lf 1843421))) (node (node (lf 9731940489) (lf 954873077803057159) (lf 9731940489) (lf 9731940489)) (node (lf 58827831861283) (lf 8855392017465150701620) (lf 58827831861283) (lf 58827831861283)) (node (lf 13490512009) (lf 1103503966308384816) (lf 13490512009) (lf 13490512009)) (node (lf 61030076604459) (lf 909828290133966874) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10268893331) (lf 6641602569237720039448) (lf 10268893331) (lf 10268893331)) (node (lf 11879702701) (lf 9150503900445091135552) (lf 11879702701) (lf 11879702701)) (node (lf 16175079631) (lf 720650714149552136) (lf 16175079631) (lf 16175079631)) (node (lf 991336) (lf 891813893100847152) (lf 991336) (lf 991336))) (node (node (lf 86322065875085) (lf 8855473066865280729112) (lf 86322065875085) (lf 86322065875085)) (node (lf 12416622745) (lf 8855464088253328293964) (lf 12416622745) (lf 12416622745)) (node (lf 15101239449) (lf 675616916899020812) (lf 15101239449) (lf 15101239449)) (lf 3277083)))) (node (node (node (node (lf 548883) (lf 3211569) (lf 548883) (lf 548883)) (node (lf 4228112407) (lf 8043645193033766928412) (lf 4228112407) (lf 4228112407)) (node (lf 1564735) (lf 8855473099850629562452) (lf 1564735) (lf 1564735)) (node (lf 990912328639266970) (lf 882782499758440460) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 81000834017446539126980612) (lf 900814488306286599) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11611185315) (lf 9150539918246993887276) (lf 11611185315) (lf 11611185315)) (node (lf 55530505150469) (lf 1103489670777962516) (lf 55530505150469) (lf 55530505150469)) (node (lf 57181383442500) (lf 8781397859094644441110) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 10403111059) (lf 1035944469373550603) (lf 10403111059) (lf 10403111059)) (node (lf 26391299260428) (lf 1116991671688314932) (lf 26391299260428) (lf 26391299260428)) (node (lf 119860459299010) (lf 134703462809670) (lf 119860459299010) (lf 119860459299010)) (node (lf 132507192058031) (lf 7305793446681575456800) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 88520954912905) (lf 8043618169236979400728) (lf 88520954912905) (lf 88520954912905)) (node (lf 1482931) (lf 7822338331533634011208) (lf 1482931) (lf 1482931)) (node (lf 5704933395) (lf 7305703361494888349704) (lf 5704933395) (lf 5704933395)) (node (lf 2105537) (lf 7453376422963449479230) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1409359877) (lf 3293511) (lf 1409359877) (lf 1409359877)) (node (lf 35736342732825) (lf 8412670146501176623132) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819325087) (lf 9150666044325327929434) (lf 12819325087) (lf 12819325087)) (node (lf 1576312652513787934) (lf 7231844334202947633172) (lf 1576312652513787934) (lf 1576312652513787934))) (node (node (lf 253969) (lf 1026919677798285323) (lf 253969) (lf 253969)) (node (lf 1324114368157466630) (lf 7527136372163099492404) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8412670172896167502018) (lf 1103490770692259866) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029808136231) (lf 891813891356016662) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 83418980840616371656237060) (lf 1117012562409111563) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4228259887) (lf 8855355991966666555450) (lf 4228259887) (lf 4228259887)) (node (lf 13758931085) (lf 7453115184498247565320) (lf 13758931085) (lf 13758931085)) (node (lf 16175194289) (lf 7305676356389798494246) (lf 16175194289) (lf 16175194289))) (node (node (lf 50031738707987) (lf 8265042148516679974936) (lf 50031738707987) (lf 50031738707987)) (node (lf 101716973740181) (lf 8412697192288196706376) (lf 101716973740181) (lf 101716973740181)) (node (lf 5704810516) (lf 8781541966586139164680) (lf 5704810516) (lf 5704810516)) (lf 3350935))) (node (node (node (lf 11074183301) (lf 3162487) (lf 11074183301) (lf 11074183301)) (node (lf 123705863938193) (lf 1116978477548781596) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115288670369) (lf 9150666050922397696102) (lf 106115288670369) (lf 106115288670369)) (node (lf 1826975) (lf 792714905257377812) (lf 1826975) (lf 1826975))) (node (node (lf 1695879) (lf 954868683179196480) (lf 1695879) (lf 1695879)) (node (lf 828759099600830600) (lf 9150485879449511854132) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15503777987) (lf 1103489671985922086) (lf 15503777987) (lf 15503777987)) (node (lf 62129454243913) (lf 999881587628425238) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 6641530511650192507012) (lf 131950455947370) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452263) (lf 9150666026733141884986) (lf 16040452263) (lf 16040452263)) (node (lf 1958095) (lf 675614717875765256) (lf 1958095) (lf 1958095)) (node (lf 1728691) (lf 1071947978162110502) (lf 1728691) (lf 1728691))) (node (node (lf 981886983952621714) (lf 8412697165899917639704) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 104465954128022) (lf 9150620998433449492552) (lf 104465954128022) (lf 104465954128022)) (node (lf 1843413) (lf 8191020978444014092300) (lf 1843413) (lf 1843413)) (lf 3293455))) (node (node (node (lf 9740205143286557491204) (lf 1026904286984699928) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12013838499) (lf 7527172396562072010796) (lf 12013838499) (lf 12013838499)) (node (lf 15235326147) (lf 1103463281961631756) (lf 15235326147) (lf 15235326147)) (node (lf 17248821409) (lf 828750302432985110) (lf 17248821409) (lf 17248821409))) (node (node (lf 10805715081) (lf 1026930672914726919) (lf 10805715081) (lf 10805715081)) (node (lf 102816082665643) (lf 981883681927544884) (lf 102816082665643) (lf 102816082665643)) (node (lf 1646729) (lf 134703463465030) (lf 1646729) (lf 1646729)) (node (lf 58830449360938) (lf 828752502127362080) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1302679) (lf 8043555118842196099096) (lf 1302679) (lf 1302679)) (node (lf 16174686383) (lf 8486457142587358347328) (lf 16174686383) (lf 16174686383)) (node (lf 16175079629) (lf 7231862342004387381256) (lf 16175079629) (lf 16175079629)) (node (lf 2105581) (lf 7305793455477668479024) (lf 2105581) (lf 2105581))) (node (node (lf 121506840682645) (lf 6641602571436743295004) (lf 121506840682645) (lf 121506840682645)) (node (lf 16711622809) (lf 9150621000632472748108) (lf 16711622809) (lf 16711622809)) (node (lf 16711950489) (lf 6493974566855176880140) (lf 16711950489) (lf 16711950489)) (lf 3244321)))) (node (node (node (node (lf 1204357) (lf 3162431) (lf 1204357) (lf 1204357)) (node (lf 10805829783) (lf 7527172387765978988572) (lf 10805829783) (lf 10805829783)) (node (lf 11732417495893935505438) (lf 9150666041026793046100) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14832853197) (lf 6051207677487115059220) (lf 14832853197) (lf 14832853197))) (node (node (lf 112710479126669) (lf 1080958477629521964) (lf 112710479126669) (lf 112710479126669)) (node (lf 125905692565667) (lf 8855446056262632734764) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907571876035) (lf 1103472078725873686) (lf 125907571876035) (lf 125907571876035)) (node (lf 130307497681093) (lf 7305676347593705472022) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 14161240211) (lf 1117009263874179083) (lf 14161240211) (lf 14161240211)) (node (lf 130303739125901) (lf 8043645209526441345082) (lf 130303739125901) (lf 130303739125901)) (node (lf 5167988804) (lf 134706147213416) (lf 5167988804) (lf 5167988804)) (node (lf 16040911023) (lf 891800694129475616) (lf 16040911023) (lf 16040911023))) (node (node (lf 10268876937) (lf 837753100688637976) (lf 10268876937) (lf 10268876937)) (node (lf 1532083) (lf 8486421118188385828936) (lf 1532083) (lf 1532083)) (node (lf 14698586323) (lf 882806691161735176) (lf 14698586323) (lf 14698586323)) (node (lf 17248952513) (lf 891820485338775620) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2483134469) (lf 3260747) (lf 2483134469) (lf 2483134469)) (node (lf 53330676293657) (lf 9150539909450900865052) (lf 53330676293657) (lf 53330676293657)) (node (lf 1564847) (lf 9150612004428334268512) (lf 1564847) (lf 1564847)) (node (lf 15101321435) (lf 6493992585651732906004) (lf 15101321435) (lf 15101321435))) (node (node (lf 385035) (lf 1116991672695062580) (lf 385035) (lf 385035)) (node (lf 1433767) (lf 8486367063997741006900) (lf 1433767) (lf 1433767)) (node (lf 8412670172895966150788) (lf 1103490771094913056) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143526567) (lf 7305793441184017317910) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 117108525670547) (lf 1117015860944044039) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468971) (lf 9150566947541339553850) (lf 7449468971) (lf 7449468971)) (node (lf 130305886822541) (lf 6124985639985762959368) (lf 130305886822541) (lf 130305886822541)) (node (lf 974947) (lf 855785095410728998) (lf 974947) (lf 974947))) (node (node (lf 87421711769747) (lf 9150485864056349065240) (lf 87421711769747) (lf 87421711769747)) (node (lf 1098979476296319124) (lf 9150566955237920948296) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14832803989) (lf 5534689831825006821388) (lf 14832803989) (lf 14832803989)) (lf 3260681))) (node (node (node (lf 73735) (lf 83571943604235) (lf 73735) (lf 73735)) (node (lf 7084274890716363292816) (lf 7822230229749414133804) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 869299194036617376) (lf 1103464381204840456) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6510329888) (lf 882786897804951572) (lf 6510329888) (lf 6510329888))) (node (node (lf 927837191354318982) (lf 1026926277217255488) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 101166882275464) (lf 918833287144243252) (lf 101166882275464) (lf 101166882275464)) (node (lf 57729259987013) (lf 1103478677137915946) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500738633) (lf 720660609754202138) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7822230220957683957892) (lf 6862891440528599253016) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62126769446959) (lf 8265042170506912530496) (lf 62126769446959) (lf 62126769446959)) (node (lf 14966972615) (lf 6125039683181291503624) (lf 14966972615) (lf 14966972615)) (node (lf 2007253) (lf 909828291207708714) (lf 2007253) (lf 2007253))) (node (node (lf 15944730714125) (lf 8412724187497681911832) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526453) (lf 8265096220299510841420) (lf 12953526453) (lf 12953526453)) (node (lf 1843401) (lf 6051207673089068548108) (lf 1843401) (lf 1843401)) (lf 3162391))) (node (node (node (lf 10268844169) (lf 1116976278524854283) (lf 10268844169) (lf 10268844169)) (node (lf 15235080355) (lf 8412616112101741101100) (lf 15235080355) (lf 15235080355)) (node (lf 14161633475) (lf 1103475376589717516) (lf 14161633475) (lf 14161633475)) (node (lf 7181475939) (lf 8781370837496880168982) (lf 7181475939) (lf 7181475939))) (node (node (lf 1319057) (lf 1117002667811340360) (lf 1319057) (lf 1319057)) (node (lf 95669055742114) (lf 8486511179185817124916) (lf 95669055742114) (lf 95669055742114)) (node (lf 58829979623499) (lf 134706147819630) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906676941) (lf 7305658338692754096160) (lf 15906676941) (lf 15906676941))) (node (node (lf 18143619768329) (lf 7527082313574408159256) (lf 18143619768329) (lf 18143619768329)) (node (lf 16174686381) (lf 8855419045659984740416) (lf 16174686381) (lf 16174686381)) (node (lf 15101141137) (lf 828753600028393480) (lf 15101141137) (lf 15101141137)) (node (lf 1941725) (lf 8781541988576371720240) (lf 1941725) (lf 1941725))) (node (node (lf 990879889489084564) (lf 9150359765465805717532) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 34088820293674) (lf 8265123246295321624660) (lf 34088820293674) (lf 34088820293674)) (node (lf 52232909905947) (lf 720652913172807692) (lf 52232909905947) (lf 52232909905947)) (lf 3309861))))) (node (node (node (node (node (lf 286725) (lf 3309863) (lf 286725) (lf 286725)) (node (lf 2214846491) (lf 810733701947621404) (lf 2214846491) (lf 2214846491)) (node (lf 105015911211163) (lf 1008922871877861460) (lf 105015911211163) (lf 105015911211163)) (node (lf 50033282596890) (lf 7305676342096147333132) (lf 50033282596890) (lf 50033282596890))) (node (node (lf 221195) (lf 981870486713761803) (lf 221195) (lf 221195)) (node (lf 29140078338083) (lf 7822338316140471222316) (lf 29140078338083) (lf 29140078338083)) (node (lf 46734143692867) (lf 1103503963892465676) (lf 46734143692867) (lf 46734143692867)) (node (lf 15369789635) (lf 7453223278585886048278) (lf 15369789635) (lf 15369789635))) (node (node (lf 3422724115) (lf 112157300195339) (lf 3422724115) (lf 3422724115)) (node (lf 26941055131685) (lf 1026919678201331764) (lf 26941055131685) (lf 26941055131685)) (node (lf 99740291233317385788735498) (lf 1103490773510832196) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856929895) (lf 7305703374689027883040) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10268893333) (lf 810731502924365848) (lf 10268893333) (lf 10268893333)) (node (lf 16174817457) (lf 8486529200181396406336) (lf 16174817457) (lf 16174817457)) (node (lf 1080977173958426768) (lf 747672311913824264) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 17181819070) (lf 107764488405060) (lf 17181819070) (lf 17181819070)))) (node (node (node (lf 1597575) (lf 3178821) (lf 1597575) (lf 1597575)) (node (lf 14966579355) (lf 8486403079600620503068) (lf 14966579355) (lf 14966579355)) (node (lf 106115691405471) (lf 9150593986731289870426) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832804045) (lf 7305586274501646270484) (lf 14832804045) (lf 14832804045))) (node (node (lf 112711552966797) (lf 864790088797028363) (lf 112711552966797) (lf 112711552966797)) (node (lf 15369412773) (lf 1116987273641803820) (lf 15369412773) (lf 15369412773)) (node (lf 125908377215173) (lf 1103492969447112726) (lf 125908377215173) (lf 125908377215173)) (node (lf 1099004218327990436) (lf 7231916392896497319958) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 46731190542357) (lf 1035947767908483083) (lf 46731190542357) (lf 46731190542357)) (node (lf 1062946280693907620) (lf 8043681238323460374586) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14832738507) (lf 6051162634893771505672) (lf 14832738507) (lf 14832738507)) (node (lf 62129789796400) (lf 891813892295540772) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 12416393353) (lf 8412580072309605793816) (lf 12416393353) (lf 12416393353)) (node (lf 1482805) (lf 8265096218100487585864) (lf 1482805) (lf 1482805)) (node (lf 1728659) (lf 7453367386077380771848) (lf 1728659) (lf 1728659)) (node (lf 3219847) (lf 909835983359918150) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9463472261) (lf 3162467) (lf 9463472261) (lf 9463472261)) (node (lf 106113677910173) (lf 8486511165991677591580) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362584096) (lf 8855473108646722584676) (lf 4362584096) (lf 4362584096)) (node (lf 15101321375) (lf 6494019607249497178132) (lf 15101321375) (lf 15101321375))) (node (node (lf 81605370723245044590002182) (lf 981886979388424203) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11208532105) (lf 7822320306140008218676) (lf 11208532105) (lf 11208532105)) (node (lf 12027736542807803314182) (lf 134702523777060) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 127008761233574) (lf 7453376400973216923670) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 99516071190661) (lf 125351439925259) (lf 99516071190661) (lf 99516071190661)) (node (lf 11879702695) (lf 9150593969139103825978) (lf 11879702695) (lf 11879702695)) (node (lf 7449731147) (lf 8191020976244990836744) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 101166210678822) (lf 679987) (lf 679987))) (node (node (lf 120409073885339) (lf 8043735262827291246616) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819308711) (lf 9150593976835685220424) (lf 12819308711) (lf 12819308711)) (node (lf 1827015) (lf 6272559594774731063308) (lf 1827015) (lf 1827015)) (lf 3244301))) (node (node (node (lf 1237127) (lf 702645113813434392) (lf 1237127) (lf 1237127)) (node (lf 8265006124671490523280) (lf 8855247897879028072492) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1597507) (lf 134702523547656) (lf 1597507) (lf 1597507)) (node (lf 15101321377) (lf 909808495569223700) (lf 15101321377) (lf 15101321377))) (node (node (lf 2214731785) (lf 1116998269764829248) (lf 2214731785) (lf 2214731785)) (node (lf 58826892337187) (lf 8412670159695316156468) (lf 58826892337187) (lf 58826892337187)) (node (lf 13490512069) (lf 1103486374122078256) (lf 13490512069) (lf 13490512069)) (node (lf 13282196226605860044872) (lf 7453250302382673575962) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1252013892092182534) (lf 702645111867277336) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 11215908654132681342992) (lf 9150485886046581620800) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16174932173) (lf 7231844327605877866504) (lf 16174932173) (lf 16174932173)) (node (lf 8121139304) (lf 7453376411968333201450) (lf 8121139304) (lf 8121139304))) (node (node (lf 17594132365324) (lf 8855464059666025971736) (lf 17594132365324) (lf 17594132365324)) (node (lf 1515673) (lf 8486511192379956658252) (lf 1515673) (lf 1515673)) (node (lf 2039961) (lf 7231799293808627335180) (lf 2039961) (lf 2039961)) (lf 3326231)))) (node (node (node (node (lf 286731) (lf 3244331) (lf 286731) (lf 286731)) (node (lf 2080595991) (lf 8412553052910864777244) (lf 2080595991) (lf 2080595991)) (node (lf 104466155389082) (lf 8855464092651374805076) (lf 104466155389082) (lf 104466155389082)) (node (lf 999920078253867210) (lf 101164465848332) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 42334217805837) (lf 1080949681536499740) (lf 42334217805837) (lf 42334217805837)) (node (lf 55528894275589) (lf 8486457131592242069548) (lf 55528894275589) (lf 55528894275589)) (node (lf 55531042054213) (lf 1103473178103300116) (lf 55531042054213) (lf 55531042054213)) (node (lf 1035953273856082082) (lf 7305658333195195957270) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 10403094675) (lf 1008922873824018516) (lf 10403094675) (lf 10403094675)) (node (lf 26391299309604) (lf 8855473082258443518004) (lf 26391299309604) (lf 26391299309604)) (node (lf 981897982156300482) (lf 1103512763743715396) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 13503521126143398363182) (lf 101165808025632) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 101715094462601) (lf 7379535382582227583000) (lf 101715094462601) (lf 101715094462601)) (node (lf 1466419) (lf 9150620994035402981440) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 7453250292487068925960) (lf 1728595) (lf 1728595)) (node (lf 2105593) (lf 1071965575314260038) (lf 2105593) (lf 2105593)))) (node (node (node (lf 873787397950718084) (lf 3211591) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8191210140627843104918) (lf 8855355975473992138780) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575599) (lf 8855473103149164445786) (lf 12953575599) (lf 12953575599)) (node (lf 1826911) (lf 828747003763834900) (lf 1826911) (lf 1826911))) (node (node (lf 918828892453732493) (lf 954862082686615563) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8412526040113556504708) (lf 8486340042399976734772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747289221) (lf 1103478676064174106) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029942616135) (lf 8781442895090918227990) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 46732801122309) (lf 1080983764853276683) (lf 46732801122309) (lf 46732801122309)) (node (lf 1433647) (lf 900822187169611834) (lf 1433647) (lf 1433647)) (node (lf 130305886871693) (lf 828739306377019400) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192107185) (lf 8781541981979301953572) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 32437539397651) (lf 7527172385566955733016) (lf 32437539397651) (lf 32437539397651)) (node (lf 3557179412) (lf 8855392028460266979400) (lf 3557179412) (lf 3557179412)) (node (lf 5704925252) (lf 7453376393276635529224) (lf 5704925252) (lf 5704925252)) (node (lf 3285391) (lf 1071965570348154950) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000375941) (lf 3285391) (lf 10000375941) (lf 10000375941)) (node (lf 106113677893785) (lf 8855464061865049227292) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115691389089) (lf 9150666049822886068324) (lf 106115691389089) (lf 106115691389089)) (node (lf 14967070927) (lf 828759098391920660) (lf 14967070927) (lf 14967070927))) (node (node (lf 1695889) (lf 1116994970222805003) (lf 1695889) (lf 1695889)) (node (lf 11879620745) (lf 8486403092794760036404) (lf 11879620745) (lf 11879620745)) (node (lf 127007083520195) (lf 134701181108260) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500755045) (lf 8191264178321450680342) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 117108525670533) (lf 126450951569419) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819226795) (lf 8855473085556978401338) (lf 12819226795) (lf 12819226795)) (node (lf 1695947) (lf 828744803935240200) (lf 1695947) (lf 1695947)) (node (lf 2007219) (lf 8781532975879558823974) (lf 2007219) (lf 2007219))) (node (node (lf 837756402579759250) (lf 8855392002071987912728) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12013854871) (lf 9150611991234194735176) (lf 12013854871) (lf 12013854871)) (node (lf 14967005335) (lf 7231790286609372577804) (lf 14967005335) (lf 14967005335)) (lf 3211535))) (node (node (node (lf 9739988966106397196292) (lf 954846689523597323) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 2886000675) (lf 7379562415175108132908) (lf 2886000675) (lf 2886000675)) (node (lf 13356277955) (lf 1103492968507588616) (lf 13356277955) (lf 13356277955)) (node (lf 15101304993) (lf 6125039690877872898070) (lf 15101304993) (lf 15101304993))) (node (node (lf 10805715085) (lf 954873081225707592) (lf 10805715085) (lf 10805715085)) (node (lf 90067113590792198824411146) (lf 9150539922645040398388) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1646789) (lf 134701986414640) (lf 1646789) (lf 1646789)) (node (lf 60480320979018) (lf 101165405372442) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 10671562903) (lf 6862963498122637312024) (lf 10671562903) (lf 10671562903)) (node (lf 106114751783085) (lf 8043735284817523802176) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101173961) (lf 6272631650169745866760) (lf 15101173961) (lf 15101173961)) (node (lf 17249018041) (lf 909828291610361904) (lf 17249018041) (lf 17249018041))) (node (node (lf 121506572230805) (lf 9150620972045170425880) (lf 121506572230805) (lf 121506572230805)) (node (lf 16711622837) (lf 9150611993433217990732) (lf 16711622837) (lf 16711622837)) (node (lf 14295834777) (lf 8781325796003048243212) (lf 14295834777) (lf 14295834777)) (lf 3293467)))) (node (node (node (node (lf 548899) (lf 3244337) (lf 548899) (lf 548899)) (node (lf 6375596055) (lf 8412580074508629049372) (lf 6375596055) (lf 6375596055)) (node (lf 35738356244527) (lf 9150621005030519259220) (lf 35738356244527) (lf 35738356244527)) (node (lf 999919527894007962) (lf 7453376395475658784780) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 81000834017453136196747268) (lf 918828887084204043) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12148056227) (lf 9150566939844758159404) (lf 12148056227) (lf 12148056227)) (node (lf 97926090784102505085681668) (lf 1103490770289606676) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57181383442468) (lf 6494019608349008805910) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 12013723795) (lf 116555346771979) (lf 12013723795) (lf 12013723795)) (node (lf 97318390292645) (lf 9150666023434607001652) (lf 97318390292645) (lf 97318390292645)) (node (lf 119860593516738) (lf 1103512763877933126) (lf 119860593516738) (lf 119860593516738)) (node (lf 16175194319) (lf 8191237162221244547104) (lf 16175194319) (lf 16175194319))) (node (node (lf 101715631349909) (lf 8264979098121896673304) (lf 101715631349909) (lf 101715631349909)) (node (lf 12550840499) (lf 8043699260418551283784) (lf 12550840499) (lf 12550840499)) (node (lf 6107586627) (lf 7453277314084833198088) (lf 6107586627) (lf 6107586627)) (node (lf 17249018097) (lf 8781541996272953114686) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2483101701) (lf 3342663) (lf 2483101701) (lf 2483101701)) (node (lf 53328528777241) (lf 8486457122796149047324) (lf 53328528777241) (lf 53328528777241)) (node (lf 1564859) (lf 8486529217773582450784) (lf 1564859) (lf 1564859)) (node (lf 1576312102422429726) (lf 7305631310497920057364) (lf 1576312102422429726) (lf 1576312102422429726))) (node (node (lf 385041) (lf 98965107064884) (lf 385041) (lf 385041)) (node (lf 1324114368627269638) (lf 7822284277342989189172) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 7822338331541218279556) (lf 1103478676466827296) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 4058752127208773959718) (lf 909828289865531414) (lf 4058752127208773959718) (lf 4058752127208773959718))) (node (node (lf 86321931657363) (lf 1026943869403299936) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449485359) (lf 9150503897146556252218) (lf 7449485359) (lf 7449485359)) (node (lf 14832738445) (lf 8190984947447971807240) (lf 14832738445) (lf 14832738445)) (node (lf 16175177905) (lf 828759099599880230) (lf 16175177905) (lf 16175177905))) (node (node (lf 85231410240267290920763402) (lf 8412616101106624823320) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 99517816152213) (lf 8486484168583169130568) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295916741) (lf 909801898499457032) (lf 14295916741) (lf 14295916741)) (lf 3178761))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (node (lf 123708011454621) (lf 9150666010240467468316) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197695665) (lf 1117024657037197418) (lf 141300197695665) (lf 141300197695665)) (node (lf 1843297) (lf 891813891221798932) (lf 1843297) (lf 1843297))) (node (node (lf 1433759) (lf 954868679756480523) (lf 1433759) (lf 1433759)) (node (lf 101166882275492) (lf 7822338320538517733428) (lf 101166882275492) (lf 101166882275492)) (node (lf 15503843527) (lf 1103490771497566246) (lf 15503843527) (lf 15503843527)) (node (lf 66527500755017) (lf 1071939182069088278) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7822122132367603810436) (lf 136347495776267) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040583343) (lf 7527172407557188288576) (lf 16040583343) (lf 16040583343)) (node (lf 13893198023) (lf 5903651732698609958920) (lf 13893198023) (lf 13893198023)) (node (lf 134155586912434) (lf 828759099868315690) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 1286173) (lf 981868288764755992) (lf 1286173) (lf 1286173)) (node (lf 101167016493206) (lf 1080973869248757832) (lf 101167016493206) (lf 101167016493206)) (node (lf 1745097) (lf 666609717644263436) (lf 1745097) (lf 1745097)) (lf 3326223))) (node (node (node (lf 9740205143287027277830) (lf 1035911486239457304) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15235063971) (lf 7822320301741961707564) (lf 15235063971) (lf 15235063971)) (node (lf 13624729795) (lf 1103464381473275916) (lf 13624729795) (lf 13624729795)) (node (lf 17248821409) (lf 7231844335302459260950) (lf 17248821409) (lf 17248821409))) (node (node (lf 11879456905) (lf 1026930675263766600) (lf 11879456905) (lf 11879456905)) (node (lf 102815948431523) (lf 8855419039062914973748) (lf 102815948431523) (lf 102815948431523)) (node (lf 1663051) (lf 134703731900490) (lf 1663051) (lf 1663051)) (node (lf 16175177957) (lf 7305649331493499338784) (lf 16175177957) (lf 16175177957))) (node (node (lf 1253401) (lf 8264916047727113371672) (lf 1253401) (lf 1253401)) (node (lf 132504104607919) (lf 954868681233039424) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101173905) (lf 7305649318299359805448) (lf 15101173905) (lf 15101173905)) (node (lf 2105565) (lf 882802290967740464) (lf 2105565) (lf 2105565))) (node (node (lf 121506840682637) (lf 7379472334386467536924) (lf 121506840682637) (lf 121506840682637)) (node (lf 1531963) (lf 1080976068272013388) (lf 1531963) (lf 1531963)) (node (lf 16711753881) (lf 828750301761896460) (lf 16711753881) (lf 16711753881)) (lf 3277089)))) (node (node (node (node (lf 1335429) (lf 3244351) (lf 1335429) (lf 1335429)) (node (lf 12819112095) (lf 7822320292945868685340) (lf 12819112095) (lf 12819112095)) (node (lf 1432179870104141854) (lf 8412724223781565628506) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 14832853149) (lf 6124994653782087483412) (lf 14832853149) (lf 14832853149))) (node (node (lf 112711552868493) (lf 1116987273641295879) (lf 112711552868493) (lf 112711552868493)) (node (lf 12148121765) (lf 9150593961442522431532) (lf 12148121765) (lf 12148121765)) (node (lf 117111747289283) (lf 1103475377260806166) (lf 117111747289283) (lf 117111747289283)) (node (lf 130307497681061) (lf 7453250300183650320406) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 7748434236364146507923) (lf 1008926169741606923) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318390243469) (lf 8412580091001303466042) (lf 97318390243469) (lf 97318390243469)) (node (lf 5167988748) (lf 5460866824533992112136) (lf 5167988748) (lf 5167988748)) (node (lf 1080995317645164718) (lf 8781541979780278698016) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 12416393365) (lf 8855274908481676066840) (lf 12416393365) (lf 12416393365)) (node (lf 1466531) (lf 918844282260521032) (lf 1466531) (lf 1466531)) (node (lf 14295916739) (lf 891813890416492552) (lf 14295916739) (lf 14295916739)) (node (lf 17248821441) (lf 8781541999571487998020) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630618117) (lf 3211615) (lf 4630618117) (lf 4630618117)) (node (lf 53330676293649) (lf 8265123215508996046876) (lf 53330676293649) (lf 53330676293649)) (node (lf 1564831) (lf 9150621011627589025888) (lf 1564831) (lf 1564831)) (node (lf 123710025195679) (lf 7453223277486374420500) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 385031) (lf 1116991671687872523) (lf 385031) (lf 385031)) (node (lf 15503581351) (lf 864790091615698996) (lf 15503581351) (lf 15503581351)) (node (lf 8412670172896167501956) (lf 1103503965234642976) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 127008828350631) (lf 7453367393773962166294) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 117110136283283) (lf 1117015861950873696) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243495) (lf 8412724206189379584058) (lf 4228243495) (lf 4228243495)) (node (lf 8707854107422429315212) (lf 828743704423596040) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974931) (lf 882806693175001126) (lf 974931) (lf 974931))) (node (node (lf 102815008792731) (lf 7822338305145354944536) (lf 102815008792731) (lf 102815008792731)) (node (lf 9002839869819446395028) (lf 8412724213885960978504) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295802005) (lf 5682263784414951669772) (lf 14295802005) (lf 14295802005)) (lf 3293449))) (node (node (node (lf 188423) (lf 112159246352395) (lf 188423) (lf 188423)) (node (lf 8264866511433774596240) (lf 8043591158634331406380) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1153027620231119024) (lf 1103469878763061256) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 794656) (lf 7453376399873705295892) (lf 794656) (lf 794656))) (node (node (lf 1187857) (lf 1026926274868150283) (lf 1187857) (lf 1187857)) (node (lf 101166882259080) (lf 8855355988668131672116) (lf 101166882259080) (lf 101166882259080)) (node (lf 40136939708425) (lf 134702523826218) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 828752501724708890) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7822230220957885309060) (lf 7379400274593406222360) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737416605713) (lf 8412616123096857378880) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040714439) (lf 6272613635771236352008) (lf 16040714439) (lf 16040714439)) (node (lf 2007221) (lf 101166479114282) (lf 2007221) (lf 2007221))) (node (node (lf 18143888187405) (lf 8486511163792654336024) (lf 18143888187405) (lf 18143888187405)) (node (lf 1515701) (lf 8855392030659290234956) (lf 1515701) (lf 1515701)) (node (lf 2040033) (lf 6124994649384040972300) (lf 2040033) (lf 2040033)) (lf 3211543))) (node (node (node (lf 13490069641) (lf 810733698323546123) (lf 13490069641) (lf 13490069641)) (node (lf 12013887651) (lf 8486403088396713525292) (lf 12013887651) (lf 12013887651)) (node (lf 15235375299) (lf 1103478675124649996) (lf 15235375299) (lf 15235375299)) (node (lf 7181492323) (lf 6272631657866327261206) (lf 7181492323) (lf 7181492323))) (node (node (lf 1450129) (lf 954875280248963148) (lf 1450129) (lf 1450129)) (node (lf 102266259734699) (lf 1008905279691817012) (lf 102266259734699) (lf 102266259734699)) (node (lf 58829979639883) (lf 1103489673596534846) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676909) (lf 747685506053357600) (lf 15906676909) (lf 15906676909))) (node (node (lf 18143619751945) (lf 7822230218754297856024) (lf 18143619751945) (lf 18143619751945)) (node (lf 106114751766673) (lf 9150566950839874437184) (lf 106114751766673) (lf 106114751766673)) (node (lf 16174882961) (lf 7010510420318724866056) (lf 16174882961) (lf 16174882961)) (node (lf 140753864851676) (lf 891817192172601406) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 990879889489084556) (lf 7379508363183486566428) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 34088820293658) (lf 8855419056655101018196) (lf 34088820293658) (lf 34088820293658)) (node (lf 52232909840411) (lf 828752500785184780) (lf 52232909840411) (lf 52232909840411)) (lf 3162407))))) (node (node (node (node (node (lf 548869) (lf 3326247) (lf 548869) (lf 548869)) (node (lf 2214846487) (lf 8855247889082935050268) (lf 2214846487) (lf 2214846487)) (node (lf 102816351084699) (lf 8855446078252865290324) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610379350171) (lf 7305703363693911605260) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 352267) (lf 1026906486007955484) (lf 352267) (lf 352267)) (node (lf 55528894275619) (lf 9150503889449974857772) (lf 55528894275619) (lf 55528894275619)) (node (lf 46734412128323) (lf 134699570495500) (lf 46734412128323) (lf 46734412128323)) (node (lf 15369789603) (lf 8781388851895389683734) (lf 15369789603) (lf 15369789603))) (node (node (lf 5570207763) (lf 1080976069815566412) (lf 5570207763) (lf 5570207763)) (node (lf 26941055131661) (lf 8855464075059188760628) (lf 26941055131661) (lf 26941055131661)) (node (lf 120410416455883) (lf 1103492972534120516) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856929871) (lf 792721502327144480) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 88520954929289) (lf 8855247886883911794712) (lf 88520954929289) (lf 88520954929289)) (node (lf 16174686353) (lf 8855464081656258527296) (lf 16174686353) (lf 16174686353)) (node (lf 1080987069697327248) (lf 6494019600652427411464) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 17181687998) (lf 909835988728627270) (lf 17181687998) (lf 17181687998)))) (node (node (node (lf 1335443) (lf 3195205) (lf 1335443) (lf 1335443)) (node (lf 12819095703) (lf 900805694495195164) (lf 12819095703) (lf 12819095703)) (node (lf 12953575611) (lf 8486529214475047567450) (lf 12953575611) (lf 12953575611)) (node (lf 14832803997) (lf 675621314945531924) (lf 14832803997) (lf 14832803997))) (node (node (lf 774704907479523460) (lf 918833289090400308) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15369281669) (lf 9150666019036560490540) (lf 15369281669) (lf 15369281669)) (node (lf 117111478853765) (lf 1103503964563554326) (lf 117111478853765) (lf 117111478853765)) (node (lf 9003074083391570215076) (lf 7305703369191469744150) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 46732801155093) (lf 119853881704459) (lf 46732801155093) (lf 46732801155093)) (node (lf 1062946280693907596) (lf 8265042167208377647162) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 15906480331) (lf 6124949611188743929864) (lf 15906480331) (lf 15906480331)) (node (lf 7584202800) (lf 7305766427282834440228) (lf 7584202800) (lf 7584202800))) (node (node (lf 6789122479188201341064) (lf 8486367048604578218008) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 29140480991253) (lf 8412670170690432434248) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698569923) (lf 8191237149027105013768) (lf 14698569923) (lf 14698569923)) (node (lf 3227907) (lf 8781560015069509140550) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000343173) (lf 3228009) (lf 10000343173) (lf 10000343173)) (node (lf 123705863954589) (lf 9150593952646429409308) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738289045536) (lf 9150621013826612281444) (lf 35738289045536) (lf 35738289045536)) (node (lf 14967070927) (lf 7305676346494193844244) (lf 14967070927) (lf 14967070927))) (node (node (lf 1187975) (lf 1026922976333217803) (lf 1187975) (lf 1187975)) (node (lf 12416589991) (lf 8043681235024925491252) (lf 12416589991) (lf 12416589991)) (node (lf 12027736546106405347334) (lf 1103489671851704356) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 130857387475110) (lf 8191246163922941165590) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 117108257235077) (lf 1080989262411497483) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819243183) (lf 8486529196882861523002) (lf 12819243183) (lf 12819243183)) (node (lf 6375989319) (lf 666607518621007880) (lf 6375989319) (lf 6375989319)) (node (lf 64877763379250) (lf 1071957877524906022) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 102815008776339) (lf 8412670144302153367576) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819308695) (lf 8486529204579442917448) (lf 12819308695) (lf 12819308695)) (node (lf 1826967) (lf 6493920523659648335884) (lf 1826967) (lf 1826967)) (lf 3260685))) (node (node (node (lf 1368199) (lf 837753097467133963) (lf 1368199) (lf 1368199)) (node (lf 1335331) (lf 9150395803058917769260) (lf 1335331) (lf 1335331)) (node (lf 4765294659) (lf 1103486371437723656) (lf 4765294659) (lf 4765294659)) (node (lf 17248821471) (lf 999880488116797460) (lf 17248821471) (lf 17248821471))) (node (node (lf 3288473609) (lf 1116998268757737483) (lf 3288473609) (lf 3288473609)) (node (lf 58827831877675) (lf 8486457135990288580660) (lf 58827831877675) (lf 58827831877675)) (node (lf 1646791) (lf 1103489672657010736) (lf 1646791) (lf 1646791)) (node (lf 13282196226605860028488) (lf 7453277323980437848090) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 1252017190694215686) (lf 8855139800492854706200) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 11216124826914795126800) (lf 7822338327135587500096) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15101190345) (lf 7305631303900850290696) (lf 15101190345) (lf 15101190345)) (node (lf 8121139304) (lf 891806191687614506) (lf 8121139304) (lf 8121139304))) (node (node (lf 88521223397525) (lf 9150611964845915668504) (lf 88521223397525) (lf 88521223397525)) (node (lf 2039993) (lf 9150593979034708475980) (lf 2039993) (lf 2039993)) (node (lf 15101239497) (lf 7305586270103599759372) (lf 15101239497) (lf 15101239497)) (lf 3195163)))) (node (node (node (node (lf 548875) (lf 3309867) (lf 548875) (lf 548875)) (node (lf 4228112411) (lf 9150422815860589019164) (lf 4228112411) (lf 4228112411)) (node (lf 102816283967642) (lf 9150611997831264501844) (lf 102816283967642) (lf 102816283967642)) (node (lf 999920078253867162) (lf 7305766414088694906892) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 80999653353768227677749252) (lf 1116978477548142599) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10773348923200854310916) (lf 954857686116761644) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55531042086981) (lf 1103478675661520916) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 7453232285785140805654) (lf 1876069) (lf 1876069))) (node (node (lf 12013707411) (lf 1026937272333533268) (lf 12013707411) (lf 12013707411)) (node (lf 26391299309580) (lf 9150620987438333214772) (lf 26391299309580) (lf 26391299309580)) (node (lf 113263389532354) (lf 1103492972668338246) (lf 113263389532354) (lf 113263389532354)) (node (lf 16175194343) (lf 7305766425083811184672) (lf 16175194343) (lf 16175194343))) (node (node (lf 10268893321) (lf 7527109335172172431384) (lf 10268893321) (lf 10268893321)) (node (lf 3959857203) (lf 1116998268758081600) (lf 3959857203) (lf 3959857203)) (node (lf 6107603027) (lf 765686710423339016) (lf 6107603027) (lf 6107603027)) (node (lf 2105585) (lf 111063023288394) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1089541) (lf 3227975) (lf 1089541) (lf 1089541)) (node (lf 1318945) (lf 9150503880653881835548) (lf 1318945) (lf 1318945)) (node (lf 12953575583) (lf 9150621008329054142554) (lf 12953575583) (lf 12953575583)) (node (lf 53332690034767) (lf 6125039689778361270292) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 918828892453707908) (lf 981883680853491723) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1324083581831888902) (lf 9150422829054728552500) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 125907840311429) (lf 134702523695130) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029942616103) (lf 855785094336987158) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 83417800140907063963435012) (lf 1117012562409111559) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719403) (lf 8855337977568157040698) (lf 3288719403) (lf 3288719403)) (node (lf 14832738501) (lf 7231754255613330292744) (lf 14832738501) (lf 14832738501)) (node (lf 17248952559) (lf 6494019617145101828134) (lf 17248952559) (lf 17248952559))) (node (node (lf 50031738724379) (lf 7822320290746845429784) (lf 50031738724379) (lf 50031738724379)) (node (lf 29140413874196) (lf 9150539933640156676168) (lf 29140413874196) (lf 29140413874196)) (node (lf 5704925204) (lf 8191246156226359771144) (lf 5704925204) (lf 5704925204)) (lf 3293443))) (node (node (node (lf 11074117765) (lf 3309935) (lf 11074117765) (lf 11074117765)) (node (lf 123705863938201) (lf 9150611967044938924060) (lf 123705863938201) (lf 123705863938201)) (node (lf 141300197744825) (lf 1080990361923174502) (lf 141300197744825) (lf 141300197744825)) (node (lf 14967070879) (lf 7305703368091958116372) (lf 14967070879) (lf 14967070879))) (node (node (lf 1302663) (lf 900825487650652224) (lf 1302663) (lf 1302663)) (node (lf 12416491657) (lf 900818888634728500) (lf 12416491657) (lf 12416491657)) (node (lf 127007486189767) (lf 1103478676869480486) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731273498697) (lf 909809595080851478) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 117110136348821) (lf 1117019160485757030) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452267) (lf 9150620990736868098106) (lf 16040452267) (lf 16040452267)) (node (lf 1695943) (lf 7231799291609604079624) (lf 1695943) (lf 1695943)) (node (lf 1859795) (lf 891803992664358950) (lf 1859795) (lf 1859795))) (node (node (lf 981871590655615122) (lf 9150539907251877609496) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819161239) (lf 1035937872572366920) (lf 12819161239) (lf 12819161239)) (node (lf 14966907031) (lf 7305577262904345001996) (lf 14966907031) (lf 14966907031)) (lf 3244303))) (node (node (node (lf 79791760533807327459983364) (lf 981868287690473483) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11208532131) (lf 7822284272944942678060) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 1103503963624030216) (lf 13624713411) (lf 13624713411)) (node (lf 2105569) (lf 6272613643467817746454) (lf 2105569) (lf 2105569))) (node (node (lf 11879456909) (lf 954873077803057163) (lf 11879456909) (lf 11879456909)) (node (lf 90068884478223274941366282) (lf 8265123228703135580212) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13490495625) (lf 134702926594110) (lf 13490495625) (lf 13490495625)) (node (lf 60480320978986) (lf 7305793443383040573466) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1253527) (lf 7379472332187444281368) (lf 1253527) (lf 1253527)) (node (lf 132503030849709) (lf 8265096213702441074752) (lf 132503030849709) (lf 132503030849709)) (node (lf 16174915785) (lf 6493992579054663139336) (lf 16174915785) (lf 16174915785)) (node (lf 140754200461496) (lf 101166881767472) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 121506572230797) (lf 1116976278525526040) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953526425) (lf 1035940071595622476) (lf 12953526425) (lf 12953526425)) (node (lf 16711852185) (lf 828747003226963980) (lf 16711852185) (lf 16711852185)) (lf 3178785)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260721) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6375858207) (lf 8486367050803601473564) (lf 6375858207) (lf 6375858207)) (node (lf 35738356244511) (lf 1080980466318524500) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101305051) (lf 891789699013197836) (lf 15101305051) (lf 15101305051))) (node (node (lf 95117487743109) (lf 1026915279751708683) (lf 95117487743109) (lf 95117487743109)) (node (lf 15369281699) (lf 8412724198492798189612) (lf 15369281699) (lf 15369281699)) (node (lf 97926681115941660810297348) (lf 134700107366420) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 55531914428452) (lf 828755799991205910) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 14161207443) (lf 1080980467862077524) (lf 14161207443) (lf 14161207443)) (node (lf 97318390292621) (lf 7379562422871689527354) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 134703731245130) (lf 1679437) (lf 1679437)) (node (lf 16175194287) (lf 882793494874718240) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805780629) (lf 8412553050711841521688) (lf 10805780629) (lf 10805780629)) (node (lf 12148170915) (lf 8265060189303468556360) (lf 12148170915) (lf 12148170915)) (node (lf 6107586579) (lf 792708308187611144) (lf 6107586579) (lf 6107586579)) (node (lf 17249018049) (lf 7453376426261984362564) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4630585349) (lf 3162443) (lf 4630585349) (lf 4630585349)) (node (lf 53330676293661) (lf 954848890023739420) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819325103) (lf 1026943867457142880) (lf 12819325103) (lf 12819325103)) (node (lf 15101321435) (lf 720657311219318804) (lf 15101321435) (lf 15101321435))) (node (node (lf 647185) (lf 98963160465419) (lf 647185) (lf 647185)) (node (lf 1368227) (lf 8043645206227906461748) (lf 1368227) (lf 1368227)) (node (lf 8412634141899923931268) (lf 134702523744288) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 4353927054535982366758) (lf 101165136936982) (lf 4353927054535982366758) (lf 4353927054535982366758))) (node (node (lf 117108257235091) (lf 1035951068658057312) (lf 117108257235091) (lf 117108257235091)) (node (lf 3154468903) (lf 8855392020763685584954) (lf 3154468903) (lf 3154468903)) (node (lf 15906480269) (lf 630578721601978376) (lf 15906480269) (lf 15906480269)) (node (lf 17248952497) (lf 7305703377987562766374) (lf 17248952497) (lf 17248952497))) (node (node (lf 85232590831888008332066826) (lf 8486403077401597247512) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 101716973625493) (lf 981894677043822664) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916693) (lf 999873891047030792) (lf 14295916693) (lf 14295916693)) (lf 3211529))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (node (lf 106113677861009) (lf 7379508371979579588652) (lf 106113677861009) (lf 106113677861009)) (node (lf 141300197695649) (lf 1103458883646619656) (lf 141300197695649) (lf 141300197695649)) (node (lf 794718) (lf 101165002719252) (lf 794718) (lf 794718))) (node (node (lf 1695903) (lf 981890280943468608) (lf 1695903) (lf 1695903)) (node (lf 96768164659336) (lf 8265060178308352278580) (lf 96768164659336) (lf 96768164659336)) (node (lf 8486430125394151096454) (lf 134701315325990) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642341) (lf 828750302701420570) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7822230220957885309074) (lf 1117024657037197323) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1450033) (lf 7822320312737077985344) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 828747002958528520) (lf 14966972619) (lf 14966972619)) (node (lf 2040053) (lf 7305703380186586021930) (lf 2040053) (lf 2040053))) (node (node (lf 18143888236565) (lf 8855419023669752184856) (lf 18143888236565) (lf 18143888236565)) (node (lf 104465954029718) (lf 1117002666804592712) (lf 104465954029718) (lf 104465954029718)) (node (lf 2040021) (lf 8781316788803793485836) (lf 2040021) (lf 2040021)) (lf 3195157))) (node (node (node (lf 10268778629) (lf 1080947482513244184) (lf 10268778629) (lf 10268778629)) (node (lf 11476983971) (lf 8043681230626878980140) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 1103469879031496716) (lf 14161600707) (lf 14161600707)) (node (lf 1859683) (lf 7305631311597431685142) (lf 1859683) (lf 1859683))) (node (node (lf 1187977) (lf 1026930672914726923) (lf 1187977) (lf 1187977)) (node (lf 102816082649251) (lf 9150566944242804670516) (lf 102816082649251) (lf 102816082649251)) (node (lf 58829174317131) (lf 134705074077790) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175177933) (lf 738678306798600224) (lf 16175177933) (lf 16175177933))) (node (node (lf 18143619768341) (lf 9150359763266782461976) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953460909) (lf 8855392024062220468288) (lf 12953460909) (lf 12953460909)) (node (lf 16174915729) (lf 7453223270889304653832) (lf 16174915729) (lf 16174915729)) (node (lf 2007277) (lf 7453376415266868084784) (lf 2007277) (lf 2007277))) (node (node (lf 121506572181645) (lf 7822194192156302082076) (lf 121506572181645) (lf 121506572181645)) (node (lf 34638576050203) (lf 1117004865827848268) (lf 34638576050203) (lf 34638576050203)) (node (lf 1117015867118911640) (lf 7305631306099873546252) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3195173)))) (node (node (node (node (lf 1597573) (lf 3277119) (lf 1597573) (lf 1597573)) (node (lf 14966595743) (lf 8043681221830785957916) (lf 14966595743) (lf 14966595743)) (node (lf 1432179320012783646) (lf 8486511200076538052698) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 15101305045) (lf 6272568606372032331796) (lf 15101305045) (lf 15101305045))) (node (node (lf 95118293049477) (lf 1116987274648551468) (lf 95118293049477) (lf 95118293049477)) (node (lf 11611185285) (lf 8486529189186280128556) (lf 11611185285) (lf 11611185285)) (node (lf 125907840311491) (lf 134702523662358) (lf 125907840311491) (lf 125907840311491)) (node (lf 125909316706469) (lf 765694407004733462) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1220629) (lf 1026940570868416602) (lf 1220629) (lf 1220629)) (node (lf 130304007577741) (lf 9150449853951027707962) (lf 130304007577741) (lf 130304007577741)) (node (lf 42336164282380) (lf 5534653800828964536328) (lf 42336164282380) (lf 42336164282380)) (node (lf 1974385) (lf 909815092638990368) (lf 1974385) (lf 1974385))) (node (node (lf 101715631349897) (lf 9150422813661565763608) (lf 101715631349897) (lf 101715631349897)) (node (lf 1466515) (lf 8855355999663247949896) (lf 1466515) (lf 1466515)) (node (lf 14295916691) (lf 999900281473581064) (lf 14295916691) (lf 14295916691)) (node (lf 3162371) (lf 999906876395864132) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483200005) (lf 3277151) (lf 2483200005) (lf 2483200005)) (node (lf 87045020344130017658339344) (lf 8855419025868775440412) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1581121) (lf 1080987063388291168) (lf 1581121) (lf 1581121)) (node (lf 15101321423) (lf 828753600833699860) (lf 15101321423) (lf 15101321423))) (node (node (lf 385055) (lf 864793387331960843) (lf 385055) (lf 385055)) (node (lf 1892519) (lf 8855301945472603127860) (lf 1892519) (lf 1892519)) (node (lf 56629748359235) (lf 134700912672800) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407143297191) (lf 8191237156723686408214) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 86321931657349) (lf 1117015860944044043) (lf 86321931657349) (lf 86321931657349)) (node (lf 7449468967) (lf 8486511182484352008250) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 7231790284410349322248) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 891813892429758502) (lf 974899) (lf 974899))) (node (node (lf 120407194837147) (lf 8486421091800106762264) (lf 120407194837147) (lf 120407194837147)) (node (lf 1098977826827436180) (lf 8486511190180933402696) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9003002017000365523092) (lf 5903624713299868942348) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326217))) (node (node (node (lf 319495) (lf 116557292929035) (lf 319495) (lf 319495)) (node (lf 8265006124671624773784) (lf 8264952087519248678956) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1153027620231119008) (lf 1103472077786349576) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15101321437) (lf 8191246162823429537812) (lf 15101321437) (lf 15101321437))) (node (node (lf 1140957193) (lf 1035933476472012864) (lf 1140957193) (lf 1140957193)) (node (lf 1400875) (lf 9150503893848021368884) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 1103490771766001706) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196226605860044900) (lf 7453223280784909303834) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1237015) (lf 8043483061248158040088) (lf 1237015) (lf 1237015)) (node (lf 62126769446957) (lf 8486403099391829803072) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040845519) (lf 6493974564656153624584) (lf 16040845519) (lf 16040845519)) (node (lf 8121147495) (lf 1071957877793341482) (lf 8121147495) (lf 8121147495))) (node (node (lf 17594132414484) (lf 9150593950447406153752) (lf 17594132414484) (lf 17594132414484)) (node (lf 12416622745) (lf 9150539935839179931724) (lf 12416622745) (lf 12416622745)) (node (lf 1843353) (lf 6272568601973985820684) (lf 1843353) (lf 1843353)) (lf 3227927))) (node (node (node (lf 13490135177) (lf 837755296490422283) (lf 13490135177) (lf 13490135177)) (node (lf 15235113123) (lf 900814490588217388) (lf 15235113123) (lf 15235113123)) (node (lf 8338874188302428700867) (lf 134702523580428) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181459523) (lf 6493992586751244533782) (lf 7181459523) (lf 7181459523))) (node (node (lf 1204243) (lf 1026932874287022156) (lf 1204243) (lf 1204243)) (node (lf 102266125508770) (lf 8855446060660679245876) (lf 102266125508770) (lf 102266125508770)) (node (lf 99739700883462732043010058) (lf 1103490773108179006) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906480301) (lf 828755800662294560) (lf 15906480301) (lf 15906480301))) (node (node (lf 17593863946260) (lf 8043591147639215128600) (lf 17593863946260) (lf 17593863946260)) (node (lf 132504104607917) (lf 8412724209487914467392) (lf 132504104607917) (lf 132504104607917)) (node (lf 16175079569) (lf 7231871349203642138632) (lf 16175079569) (lf 16175079569)) (node (lf 17248805055) (lf 909831590682116158) (lf 17248805055) (lf 17248805055))) (node (node (lf 990878240020267148) (lf 8043591149838238384156) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 34088820228122) (lf 9150566961834990714964) (lf 34088820228122) (lf 34088820228122)) (node (lf 51683154083914) (lf 828753600296828940) (lf 51683154083914) (lf 51683154083914)) (lf 3211559))))))
set_option maxRecDepth 524288 in
private def p35602 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2012889c10102ee0582888c2252205443e10d80daa21b05ac08e4fd580963f52158c05f056108b60b9822ca21708a41ec510980c644223e8c0451fd503163e880c4a213177c2ed8080a10f017c843510781fa44162a780daa20703f4880c55101b541f683e8092a1ff157406d50fd86e2036a87dc37301b543e6220823ea1ef171c1ec50f5810e1ea2879c82b0f6943c61f283d0a1df03c405347cd818a20e43e650d188d64342876c337207143ae07e90e6a1d320b441cc8591071439e1a180da8f97016c06287cb10ae1ed40388005207943961c080da905f014405447cf818a1f2c3e7885710aa1ed4417806f000e1302870c0c50f961f3c42b88550f6a20bc87084c0a1c7019c1a280daa1c3001c03850df8a9a145286ec0310125436e3dc880ca0f3039c2a09078a1b3039c2a386b120f1435e2bb80daa1ab0d3c18047d58faa0312869c0c50f96215c3da807082c7016c0bd8162a1a31bac282507989be016c83c43f987f21d1a502c17b1409433e3e580c4a19b0fdc20f503da07a0ac2863c05b218d432e19e904aa1931ee440a407580b601d2863c03500d943160bd80e50662412a861c05b2065430602d803709c201ba85fc44106d1412e02d9069108220141578011000a412a834c05b0f7a1f8c83450bd80b605ec0b3481f909a207a3d2c017018a1e943d1480f9082203a85dc20f010a42ea41ac823106942ee20c81b5104221043f6507da0fa031285cc7cd01891eb61fb80c50f5a06d285bd091047d42d602d80df011e01bc859c7b90f8942c6084816085db0fdc17650af810e0bb2502c05b01ca081c11f816120c21fca3e4c80f10821f224e5c27706960c024b2c965130a2ba40928a0492cb25940918127146d25964e5812b12c942b642087aea157163c2d747d38fa603127fdc38f075920264048ffb06c942a61c78400a14f0f8422e50a585820f42851c2c707b1428612a8460a13f09c417f509d821a074a84dc2c307b140c60769030a133037484bc55301b51ece07587b2a12b215c404509390aa2002848c7f30f7321543dc508b80be422a847c17b047d1ea602e87a88fbf0e3c1d547a9818a1f3c3d487df02d14236405881306cd064e0238192a11700cc03647c390b21f0a844c0f1009e029a843c0c50f9e1ea440082b4a0e7021c02f826d20e60bbc3ff908590b2202a841c25508c5420602f9072a0ff08140ec80c5012241f63e588570f81417e078853300a202aa3fec0e306160d9a3d9c045014d1ec641a80c50f661f523d0c7fd100a1e843d887b51066417a83dc7cf018941e606287cb0f9e1e843d487b5105e417e82f8070a0ef21544175075900a2104419507384da0ac2838c46b099141be1a68300a0db03ec3388262a0d71994131506980da000c0b05067811e0d94832c7c31027216440950638a9a036a830c8550fbd20663d88818a0bf001c261503183e240c23edc8570fb5413e02e904ea06701b406290330f691fae42687eaa0bb138c25b4ffd9ffa0d92821d0430189411e82387fca0b708340b0505986a20f5282bc8570ff941561f084628fcf21643f3505384e20c02415c857105520ee06287ad8fce1e9642c87cc801306dc3f387eb0f4a1eb43e6883b018a002427f50518fde0902821d0430fa5413e084904d818a1f3c3d487df02c51f863f0884d1005412e0b0806d20931f6c823c8570f691f5e42c87d6a08b14a42885043855e41063d88804a07f19ec376503d900a03143d887d2a0770d3417e503984da0aba81bc11303a540d61b280c5102240ce42b87caa0630134053427b8f1e1c3c3c2427984f209ec3aa500f8c52403a1d4c11f05060ea2817c2350cb140b60b783d4a0571d7c36a8764a05306bc0ef50258eba4092813c357088540961c983baa0471d5c3ca876ea04309cc016501f8b1e180280ec23b0889406e11b84449b330fac3ad839502920eea6c4cd991b120fdc6ab5019881610341d082faa02f40543aa437587120dd406d5015804e00a4346501384fe40461a782faa01f094404d81fc904b0d3417c459786960bea2c5c58f0b2e125400b882510ae1e7a2c0c581019a162a806c78d0edd402e00d802909694026205840f04e2401e1a682fa8b97173c2e5811c876b0ed408781529fbf11d47ef50058aaa11d428a500383024006085815297d72fac80086cb0dae2fca800cbf90d9a2fc25f5cbed17d61b445f44fff86ce3ff63fe8ffb90ae204240dc85710353fe63c9877c9fef033406b825c8327018c079819301013fd64188ff3909a1f827f8c395077109d6069802c84e709cc13a87549fdf155c28a4fed834617da7f5c06301f6068427980809fd3157c06d4fd381e6018c0d08fd29fcf065c2fb4265818e033c130425f84ca032412f4fe58cd23f8e2a885889fc303e41c54fdf8aaa143233ac6750cda1df2333c6670cbe1df27eec75d054a1aa2330c21f04b609743ce86610ef93f462378fd09fb7153c7ecc06909c611b426b4fcd8a9e3f327ebc0630a9e13a426b4fd580c603dc7e9c4ef01013f462918fcf8a9a14327e6c4e90b113f2e37f874b1f9318a43be4fc789f617fa7e2c34f05f93f0e13b82f89f8313ec3784fbf8e963ef637f8fbb8c421df27dcc2bf07a915ee27d86048acf159c2bd80da9f6f046c0e74fb58b3a167c0164fb38ed21cfc1d54fb186be1ca27d7c35f0619) (ReplayFast.packedGroup 6 0x181449249038f061c5c38a91e0911747cc44589390c82240c4308913124a183c2b5857f0f0e1e0c11191fd8e2e036a123c253048e036a8fdc35f061d47ce445893912262494846888b127218ec8f951f98256078a8f9c7830ab247ca8fbc2a5077147ce38e91ef86aa1e1a4a6c88b127218ec3c189438e06022404386f11299244e4458939010a02248ee85d31225240e04280890c2e187c8f748e188261112445c94d010a022404389030de21bcc38187410f0a18148f9892511c218744454903929a240c8f489430eb21df2445d1e5111547d63248786a3e70214043841307fe109c46451f1810a022430151ef9226477449251ed84e20bea481d1eb12061bec4a691e9128547ae04480830a3947a6044808723bd479e1bb845ca3cb021404191e3846e07828f0c57f01b5477e33d86f2a3bb163c30251db80be20cc83b904120f6003415851d98112151442451d781da036a8eac7c31059474e23584df23a3130c8e7d0f300e1473610f80fb2201472e02e88571fea05a28e4c7db0f81471e0ee808e88330ccc2208418a38b00dc07391c389c201c28e0c33308821f4c4108418a37f188c10051bda1e601ba8ddc045015146e61a48733236f154c38e51b58c8e46ce2d0860ca363088408981cca35f1bfc29e46098c123eda8b9c08f22e609028d6c5c30c1946962208209216d45e61098160a11b168430b86370c19046e0e681d102361832818c30504d6423218fd1a5206207c4026831f063a097c8bc875b0ce946ae35c8754a353014c16c51a78d1a1d528d2c45301f240c40f8804d063e0c7405491790c4a1d6c22c51a38c4e1df28d0c47908ee1d523d6c08706721eb2823d047056142c685887e1055d116622c877ca33f153c26b519d89e616220c0c1f10301450e18f9142a3371c543c151998b1e17fa8b5d16b0565465e1c983b8a32b019411380daa3271e443208786a32342cc048518f8312096a828c7db20a106060c0825aa21f0194887518d8e660e2a8c5c7370e6a1df28c4c0df006201b28c3c0d90b0546163348260a3071e4c3c251818c4a1df28bfc3f7041e06d28bec42501b545ee1a3822b2205449637b8fc89fd308ac7f442ef84d60bbc892828ea2f305540ae810f077145de23384c0a237089c032911aa2eb090404891738f861fc28b8d12b097145be1e58754a2db0cc435787210e153fa61aa8fe8a2d741d426351698fb21f128b3c7e1056945962e48f86a12342441205163871e0fea8b0c1611fe61eaa8afc54f0b0545763da908aa2b703c40fb85350151456675e9157806e13848a4444f889e1df28aac02b096d3ffe19886af0e423ffc1585153900e20d42625151909241428a7c0270559453609c82950059452e13982aca29301c48a3d04721d945162ae846d09ad450e29b80aaa2830d5487f508d865e4234177513f804e04541dd82aca27b04241029131a2621f1289dc7b900d944e610281d7006642da89bc46d097144d603691338f6a1f6c0b150dba1b601b2898d06102c12026043830504d62022897c0fb04b944b6824806ca25711cc2388754a25301b4824905aa24f1e443208782a24b1fe4406512381c600ec1859066a24303ec2c1511f81f6444e3388582a20f1a1401650dd8b1e436624485aca1a3200c7f98168a19f05ec82d50c5856a41d426150bf821205a27fec05f1ff90026044800890130cbc40450678106419a83ec08320f940f602f903ca0ff038483f458b8b2a162a83cc08920f142d619890d88f4301843d0480180be2002176c08705d941ce19990bea0e3022486848598a9618d242bc54320e1215604190b490a7081c889485180d2441a0b1c20702c5213e10390c4909b020c86e484b866e41ca038c05b00e101b602d806c80e7016c039406f80b601ba0dac08503690abe02f82ae8127020c049409581060252177c08705dd06de04281b6837302140dc44c580c21312261c0610985023e041808e8a03022428044c180c21302264c0610991131e03084c68567017c15942b580be0ad20b4c05d02d1059602e816482cf01740b3416180ba058227fc08909fd140e04485028123020c04842f1810e0bc2282c0890a091e9e42a87a6908f215442347f990aa1fe23ecc8550fb11d8642b87608d03215c340484990ae433a3cfc8570f3d20de42b88369047208c42848459046212a421c823108520a6411882890832104427483f908221223fdc8410ff5209e426883e8feb21343fa47a390b21e8a3fbc859104d1ebe42c87f68ec3214c3b04681908a1a0200bc7af002d1eae3d580168f4f1e9c00b47a38f46005a3cfc79f002d42de072805b216d43b602f90eca0b7042402e905aa22f081488b500d8eae40321dac05307693f3607b8fcc9fcb03ec7f246a38eb21a8a1dec75d07790efe3ae83be89af01a426b408180c60202350c7590d411aa63ac86a88d4b1d6435246a78eb21a9a2dfc75b0b7d0eee3ae83ba87831d741e043b98eba0ee23b7c7570edd3fc63ae8ff09fa7012c7e9511d8f221df288dc355212d202640482eea2331bec3be50b7a16e01b288bc0850206075c0da508b81ce422a88ac6ff0649204e19980e908820d92405c813101542c6107805f216142b63388588a0d3087c332825ca07341a4410c8411041200619e820f07ee40e420f880110aa20727fed03905ce3ff2402c017215a)) (q (ReplayFast.packedGroup 6 0x4c6637b850ea3a3005400291d0a62f1bd4350530d80ca018c98653158f6a20ac26053138dfa1df2988c1270b6543268648366a61b4c2c9868d3d00ca018c987c1771a994c36032930b00c63582985d30b02f605f4711530b9c6205e473950d1a1a20ac2984cfc911114c1e06980c70b121bdc2c1530587da0562981c61d038a07ea97fc3e720193876034806700ca05ec0be8e1d1c4a1ac4713529591e221ac11d88cea337040492850d980d2019c38786c6a17f2f844394fcb884e1182715c61d0ef9313e0338065086a0e6c1ec4bf580d201940318eb31b3a05ec7844bf180ce01941c983d497c301a40338b4d8d061b1259bc06700ca10ac1eb4b3384ee0dec17d44198412106251fd04902cd254e198903c8f431e84158492d8e9e1d4c140492b84d224a619f82b0922f01140758080901f157426b47ed8f1e466a3f5c0d7019a062c13147c98206076c0db42ed87ee0c1c17681b5000600443e442ed8fda1fac40787c705da001404749078bfa06e2465c2170682107a3e4c32f0f91226e10690be911b017410a87d29097168c23e87548e1707ac0ae4361842605a20d6c0890dd609b481e82b11096201c1b088230e1504a63af9193224e0d5409485d303562d344658b370e3210f406d85db165e06b42ba8b32835b1cf486c41ab886a464a094c75f0252313c8c98129087a464c89383550e32254c06d873d0ba6305c2ed857517aa43645fa4129a606464c89383550e06104c3af873f0e7a1cec21e888d0c3e18843118a3f120e226c48b8719125624a44968be101b603741fd83fd0dda0bac17481ab035a13e427b907b0f4e124409485b092571884311889b0e7e4a5248bcc2d25fe2fc2446d1270aa61e448c98641224e0d54981843d0ba610ac39f8413251e0fd44469193224e0d5438189070ba628fc7158916920f241c97f892a9c57036c12380f1145928fe5fe92ff17b928b60fe909d237d245e89387030bbe245c39e889b138304942d7491793ae4bfc4e0489b947e4bfc516488d87ea15d406d919500320084034891711c6226c49581d30ba23f2c2ef867102aa223443b81af046638aa981d1930826190439f8617129a06a41fe53018ab211f428752ff8e764ac297ec3e108bd2b9632092ea94672b9497d8961024e28ca97dc1230256271a572c9811402049457252f98e1e1e0a3b2c75f0ec94bde2cc8754a5eb1e743be52f3891a4bc633d8692a5df05bc2f192e8a5db0f7c81252eb88564a92974c5a10c1a48ac2e852e78d2a4b9639d8766a1431dcc85052e3843a497295ec3f125794b863bd92df83fa07ec02680aaa5bb1a0c35052db8d9e4b6633c8692a5af023429052d58e0a19f437652d38dfe029419352d1893612a401652cf9af63cf426e8f3ea59b3cc47a086eb1e8d4b2e26886c4a08f411c03852c98c5a196a963c07f05b94b16209827aa587104c3c252c188264a3a95fc74f0ba14af63cb876e9c570494715425984b2118a95dc48f0d254ae637a877c9c5b38c471681d91b914ade2099192a56b1dec19352b38cf61a52958c4fb0dd94abe33d82e709f61bca956c58f2557049c2d752a98b36184a953c77b03f94a963c98786a54718b430052a185ce100294fc03123a715048e9529d8d061d5294dc67d05ce1bba94cc5a10c92185294bc75d0ef94a560d783fca5271684309529186ae1c9a947c2e707f54a363b89206a1d31d5413f840e8a0b150423584c921d21412945c0fd0b0d4a2602f82690f3d4a1e2a2846b0d661322942c6b3098d4a0e28785150c362532940c0890a86212293fc33d042e41ea93ec0e301d2348a93dc223080a073293cc0f924a549de07c9275843e036a939c343062a09c417c527180920202937c6db0dae2f4247fc6d10daa1b345e548f58cf61a5a474c8f511d2123447f48f5891e122447a526d86be110a8ded1bd098149ae2ae8782a4d317f427f52678b8a1b023e4c3070f91499602981588f93023c3e490aea4c7083408481b4a4c3163c7e34e93858e3a4a92fd0b3011d49761a680daa4b704040848dbca4b314dc05586f90b0d495e08c81d2a4ab1e8c3db5253843a036a928c05d2099493e183826d215d493602b802ca4971e443c1524981e6068404052478d121d52405c32f06ca202c85752458a921ab4261522b8aaa48aa412c4051049490e2e985db0969490607780aaa47f108491ec39b081148ee31480a5040148e633c8694a46f0ddc231523582820eea919c29d077148c63cb877ca45f187c3be415d821a07320abc15d0036055a916c0f10b0d48ae23a84d6a4531e543be52278106021c912c28b062112f63a18696896712cc00f84bca4471b64394522181e202aa90fc59b0b7d48760e281fea43712ac2df521982de174290bc79b070a1ce290ac7990ef911c63a786a30d42015c23884b4a42712ac353521182de0f4a907c39b081548363ce825508bd482630e9208a4171a143505209838a183a903c27d04fe1d52902c6870059480e042808923b948063cd838508c547c63ac9118a20f1e6c3be49518b5e250e39e8768924b08ec32e48c98d0e441a445c88b1192192449248c9911618b48f8488b91161e344a89201119210d44a1878aa403021404384010e7e1da28ffc22f0cb947ce2cd860ca1cb07144a6c5a10c1d24e6381878292270dbc872488b810a0224445858d129a) (q (ReplayFast.packedGroup 6 0x215c42d80691f35216e26f84dd10ae34e426e885709be23f4338885b02f63c5a47ec85b02ea137c26e885709b201946cf8e5b11fa05ec76048fd91fa034c0638589260e3c5c0cac1952679367e034894890b7215c034894910ae137426f885b033a396a42dc10910ae137426f8d39042a151c70e885b00d2019c02c8f4b1f123dd439986c71b3e3e8270ec4df01a6031c26c85890bba4c9a69cc0651d81215e42b890f89b2009400c80d3018e490c2c1485789b23ea442b819d0b7a008400c8159076e009425c890f021218b472e48638ed6218a42bc4d9126a215c3108e4090af04247128fa909b2215c26f8d389a8700443d44d3b88aa1df269cc8570a2e151c49a80d3018e019c0328e431c4e36dc29785230a66162410a8e651baa0224235803101be34e426492871cd21ccc72983311c3a4cf471b4d3981be02240338e4301a20164011882d20ee1f0c83d884d066e0c0c17d8e4a90af018c28b8547126a034c06780c700ce01640108d3b1b6e14bc29185330b12350c2358d470d62215c416883909fe17e42fe8d39039e4cf41004ebf84d20aba72ec6a31c9f01a403292be9c4b1364712866b126a39066db911c9c4b13640348fa90212034c06380650b06148c75f8e251cba08542a18e410b6a01a4032862d0ba1390603480d3018e160c75f85331b9e020c2978db7126a1df403480651c4a019c72080631a82034c063858900b21db439b85f71c9e05d47c44ebf833a4c8c3b68ebe9f53136449a80d3018e019c0318fa91b6e4474815d32f0b113ea626c8025003216e429784b49f3308dc32e4195819e031c0f9819504b93e260738331109249443da800300d93cae136903c9e2b0a2c1d84f0b866e42026dbc0d3018e14c499285849b5f188425a4d9f8d6621d26a2c01924422fd637c877c926b009400c875b0eb212e2084c1091a8a13640348063004a006449a86630cde367c6d7819d1b6e136c5fa8da69d7f16f49a2890f8b7a36e247ec02100321d743ad815891d323a447e848b121d24d6084893509ba138403486631f5124d60848d450cae198c49a4db9804a006425c86fb096924d626c8025003224d43378db91d7e2fd62de84b917ea12d275fc19d032e3c2a6dcc6711e292fd637d9344926b24d40348065004200640728db91f323e2476385bd033a081c0ac8155076e07545fa8f2a9b73136426f866b0cde174c7cf8025003212e48f884b497eb4244863493589b20094010801902ea24d42de84b9096a05543ac86fb0cde3f2249ac0650cc619c475f817b1e29042632b92ff127a042481589368213042432b8d4517ea4bfc26c80d3018e01a403380630d8e24d46cd819d0bee16ec6dc85889b37368426d8d9a926b24f426c8063264624d46d04bf589b201a40128019266e25242de8be1097104266a28bf525fe136403480631fce17dc0ba819d021236725facbf50cae4bfc49e8d4500d24ce499886d512924cdc49b5331a67235142dd875b0cae176499884d901a6031c2c4887109b201a40328ec902f63c6c983933ca673195c97f893d00d2018c49a8db097eb4bfc6a284d900d2018c99c93231fce36745fa8108a67316f46a24e5f8e7e0eb26a2cd450cae397a99ac6251ccf16642df4e5f80d2397c730866325fe24f449ac6d51269351632b84d901a6031c0338d4509ba137c99a8e5b1c86399c33185890b064c1c29790d9126e1acc99c8e68a6a344cc8634d45a5fe018c0338d3b1a8a195c9a885df127a351c35889358db624dc5f08934a6a3198c9a85353906241dc7f9907b001605829a8c4d901a6031c2c185890bee486c03180671a7601a46a08d4721b21ac49a7c941129d4d3611d88dea6971c0c03480670d5a1b1c43a823b242e237a6dcd307269536ae6dc84db1b554d2e3ad9338a17f21e4815876b10ea1b6c85f53498d061a8a9a3c5bb0ef9250636a86db12814d16010801902b205549a1c75d1f91410e1988059208541fe042907ea67747643da5337a66e019c03486c709b24bfc06980c700ca4c8c0ce85f70eb616ec9a184dd26763d2c2c493070e664cf47ba884f1e2d4d0e97f85f70eb6019c03486c701a6031c0328f4f1d9216249838733267a3de44278f1aa67f081c825533780d2136497f806509c2137c99f9323033a3aec0bd8be1266d4d06131852f220d4cfe97f80d3018e01a4991819d1a0a3c4c2fb8589260e16ec99ed10726414cee9918ec09c3b016470e820720654ce6397877ca66f21e436d8872a643033c0639320a66b009400c875b0eb212e46495333806240ca998c4d925fe01a42fb85bd1293252427084dd1f1525267c184df1f09042606980c700d201947598f090b0603944a48ee90212058c7f987bb00da00c401b8e090a663e0a4a4d30701a6031c2c1858900d233cc4a480d3018e160c2c4806900ce33cc031861b265f462c16d51699eb20c1c7b54ed983ba45a26f8cdf11db2076c6fb4df183ba075c6f8532d80d23982995c06900ca39dc0bc8e34a65300cc0809134a4371664312921aa64f1dac43c49498f1e2522992c02500321bdc37a84b6a64706742de85f6a643068c131531f81a6009498c531d88d613fa827c20d209d252606780211f92073a45dc58f0b59227e44f88bb05162522690cd211a46076c6aa4d2183ba075c690531b819e031c0ba8263261945a604891690261) (ReplayFast.packedGroup 6 0x39401984d901a6031c2c185171d92138475d806d0a661edc6f387c311f9221e431810902fa039401984d901a6033c0638069004232cc2c193070b12145c6a08d31110e351c314861b0a5e073c6a784e11aea1f1447e8e169aeb05f40728d51806644ea6a7c06900ca384475d8eef227a23f26a3c51702fa0394019806900b21df48c5872f1a8e138403687b50f6e1f0c47e8e071c323844198852323b238526a3c17d0066385c7bc88fd2166422a443c11f09b201a403287590ef224d46518d051906080408081dd1db212344434d3181a6031c26c8589260e160c03485330a5214d46988d459a0a13846894d3182fa0394019806900b21df48c5872f1a620cfc6a284e11f2e4cec0364d45867e05f4072806900b23e947bc91d922b9350606980c709b2160c43180690212019c6a08e010a663d242708f4e9a83019403480671d1a040406980c70b06145c01988fd0f8a41840b14d319f3a13847d64cb390c604240be80e5006634c4659444b8cd6112a698d13b0fe532ce32a8863021205f40728241019e075401080690212218c6598df1039e185c0ee84d91a6236dc70884e11c2d34c60348c83223932ce0eb81d5019e031c0108019015218842948cb3211a073a659c06909b232cc225486380d2018c08484d900ca31ac6ce8d510202218c6b38177040e058483087f31a8219ac6a280e11a613516335865500c601a40328d51040e05dc635824103ba34c62258d309a83018c03480651aa204246ce88631ace081c080817702c21f8c40c87dd09b2018c0348d6701a6031c2c185890e3e35046a28039008234c42998da29a8b145c3e1806300d201946a8810100ce360402c88fd1a6214cc6d185291a8a36b46c584691a7d35160638019014e0c0c033806900c6360418b8d93066203a41b348fd83ba23f26a0c5170f86018c03480651aa2359c08080671b02047c06880590046075491d89371a6214cc2948da31b5a01042348d3f05f6362a69fc08704da1e8a49bc03911fb0384048486380d2018c63584d910b7034c063885b0ce24c8422b8583260e3f2242dc1a3019e031c42bc67104b918ce01c81db026116de01280190c3e36ba0d6c1dd22e906563a785be8213136406980c700d2018c08488570b6e06b42c18589260e18cc713885b1a82018c03481951ace36c40ce80671b02218c47e872f1b661abc49b48fd833a23f249bc06900ce1b1c39c893710ea1e6c9a64863833a1cdc47e485b9c4e136498380d3018e1624034806700ca018c2a3885b1a7e35fc6a78da9033a065410a86b11aca218c6c887330d8e36ac9a5893690c71ac419880e923b61324007801512a5216e26c85471c4e034c0638583260e1624033806500c6119c26d8d471aa606740ca82151ad6361442d872f11f9216e034806700c61b1c6d58059067e1acc49b887510c2132483b823920f5210e99a85f68c6716dc42b83b380d2018c1d941ad8b6e215c0348063035a18cc3388d668c67018c31986711ac918ce03184db0ce235aa0d6c5b710ae01a403181ad0767366c6ce41ad90b616dc42b810900d2018c713866b0766368c0d68db0889719bc22541ad80d2018c26c866f035a34c4225c44b0ef906b6337820b09b2038401e877d01a201a403180230c661cd437c872b263e364c17d8db31b5a0cc46c5854b0d5e06b2319c0d301a2031c034806300b2008c2c285170dfe149c17d8dad1b16150c19b907d060e0c246c982cb1ae90ece2e983b288971dcc06980c70a6e35142c243b390ae16dc3358e5300c60ecc69f84db1cb214dc6c78d1c8767216c42b81090c5a008400c819d02b20edc1d986b107da393c352934f00d2019c36243b390ae16dc0318da9033a16dc084885b0bba008400c815907660554117866b1ca6151c10580d1019e031c0118e590ae61bfc29b852710c60bec0fe908d03a61024319884308960e2a421c22f00c6016442187d524fa038469548438662392a319c5470416195442186329cb3136406980c70b0a1bd44744e538b6e389c88e48e989b223a2713c063004200643ae875b18b206740ac4d8f8b6e018c01080191b1e17cc2f483ed02b2351a6c7c8570b6e018c6d480e10106042442b85b710b6082c6cf854700c6363c1658d970662350c8214d8f807a03842a3820b09b2034c06880c700ce018c02c802318e2351c16b8d79033a389c337918b0efa161428b86ff05f6363c19b830920f9392e19b8d869b3f019403188779a9e136c6a9485b8b6e215c034806700c636046bf84db1b0916de43b84e110b6367c2db866f0cd601a4689877c8b6f13646cf887709c2216c42b810900d225240348e6101a6031c2c1862d033a16dc3b685d7268916de0ce806900ca17dc2db85d09c8742440364e27804200642dd81550c4617da6cfc87709c2216c6cf8e272659367e42b8d9e9c831ed40364e2790ee00dc270885b021213640348065004200640ce8ec9042a4c1c70e86551e3603940bd806d0f761fd412081d50ba60552712c30b01253876338930690ef01a442b885b1f0639640328ebb1a0a136406980c710ee160c2c493071c3a05ec0ca8f129c3b01a47cd819d1a0a21cc43c876d11fb4d1c9a2487780d2215c42d8f831cb206740328ebb004200643388f1302f623f443988790bd24c12439c6d50dba1b6c43a887710e634e637a92dc91fb)))) (q (q (ReplayFast.packedGroup 6 0x16605381090766024c05f844b100a136449a8481034605d46c785170a5e209401c810100ce018c02c8d5b1b06038447e854108d63b643e08837117613fa02cc0390116040403189491abe35a493e83310a8211ac42f820d042635546b18059105a13243588d6a80b3018c02c80210f8634fc0488d5d03aa49ea42fc059010604048264805834605d408084d900ce018c25f8d331a46349c044854110be2014695485f89b2363c2978935104b462c698444b89b2112c05f48058662243a225c5231b1d02fe04983b3034605d40848101014e136406980c700c6201441280bf040e112c2c185170a52217c69781dd226224da42fc4d901a6031c2c185290a2e081c08080630082136c43087c311fa34da42ec74b0ba1112e0ba81a3089602fc08086550cc617ac42e804110be23a43ac8e5904c9217e10380630a2e14a442f80b70a8e06b469a485f80c6217c4a48d2a90bf081c080806700c603a40d68d271ae634d242ec20700ce018c6bf8d911b4e0cc4074854724a120960538093089620141d981a302ea0424080806700c60164412885d0a82217c6bf8d651b220cc410380e92099217e03184db1ad6136c0318d970202019c031885f1afa0ccc487485f81d2081c08080590662413242ec06310b920960538093089620141d981a302ea042408080d100ce018c02c802310be35a46c18da51b2a081c233804101d221843f387c30f4634fc1348d8d1aee35d441282f91ab20fd40eb92629aeb0c0c18c91c71a65243e103890e90bf029c1d98093089620140d181750212040442f4d73842a35d242fc54100c6217c6bc82071b0a35cc0748d969b0b019c0318d97066236126bcc0631ad535ce2a0925090bf019c03184db1afe35946c886b1040e03a41989086889735cc0448063089614a442ecda509b636d2225c4d901a6031c031858310ba17ac225885f091231a26b9c08300c634bc26d8d36913f1e3c3c148618fba0582402c0930766029c08480631a621ccc6d5806700d21b1c39a83f300c60404033805906f60b2c1f586a9113e36146d48d790d66119c020826910c22014495489f80c6136c4a0889f1ae534c626c80d3018e177c2c440bf80c6359426d8d6a81270ecc0d180a709b2137426f8d31012612fc78b40939a62029c26f83b30346019c77e8d31014e042401983b30202024c26f81a302ea37ec05f82cb1ded024e69883b30346029c0848d8b0126037c0738df2812713646c78517034605d408080d3018e366c84587b50fb6353c0498d931bf21c7c6cec6630b11363e06980c7004a00642c185eb0969024e84587b70f8600cc6c780929b37137c7834d9389be422c19887bd10320d9c6fd8d8f8606040484587b50fb645e43db87c309be00cc0118091060e076c76d8f11104a3c0a6c5cd31014e137c26e83b303463c5a698c10902ea34c22dbc207020216dc83087f3048207747094d8181ca12fc89685b79a9e3e7a25fc9350b6d02fe134808301be431c3da87db20ae4a240b084bf017e0ac2698c1011a6135d6198890f81d24942431c78f0ef90ece084811f10c64c340ba8063014e136403283b31a9a327c26e890f1d610ece084886302f20ecc0318863021205e426c8175023e4c34632890f81a6033c0638e1d0ce2160c9a0858890c7018c43180a71b36018c431806718ca136406980c7121e14bc6ba902a929300e408089489aeb243c28b810900c6218c26c8c650b6e34b401c80651a9a04043388d611293081c89888fc8b6f36dc06980c70a66160c2c287990b6e1df2431c0a709b2034c063806909be218c06f80e51292383478685332225218e084803300da029c26f81090066136406980d1018e01a4033806500b2008c3db87c312923d1475b88630ce204042c185170a4614cc7c78e0d08d6024c69f830305f63d726a8c10102c1218e0318109023e01940d38483a5fe42fa132c66f0cd61df2053c06910c6120c4a488630212019403484831d6605e467980a70066136406980c71b6e19c42c185890a2e14bc2998e0901be01b43db87c30122075488382649a9f08540b04483814e218c26c848310b535163138e66910f0d7c224448389b201a449a8d4486cb138468240a790c6042403488871e12029c7828365090601a465d84d901a6031c2258582890701a46a78f1a86cb01a40328e770202019c77d811f265600cc26c8059004a00646fb808301be0d946a887c50122145c1658ef5218e09a43db87a30fae120c0988f130b5612d26a8c0691bee037c08f932b1aa10d960348df701be019473b80671df6047c995803303aa37c41b28f0f1a8f084c86543658042033c0e683f500d249ec780836506120b2c77a436580ce01a477d826d066e037c86d90ae814f04240348065110e39dc08080671df6047c431932b019e008484583310f6a42543ed91791e1e351c0ea80a71bee37c493d81cd1e020fd492740a78212218c44380691a8e07540328e770202047c99580671df6422c3da87db22f21ef440c833101ce031c00c80a7060611141b24d4f89c214cc7894d4780d2019473b8101023e4cac0338efb21161edc3eb87c301ce00cc26c81310b56351c78984e11e35351e0348025003212d428b8533012237da6a0c10102fa34c60728033226932ce0809132910f221c103806500d2082c76388630212198c032806902fa) (ReplayFast.packedGroup 6 0x19726fdcdfb142944d636d876aa2671b5c36c8bd6a2630f841eb512d821a054a889c78d0f0d439602c88fa919f016446750db823e3fea866c1a92151432e014801f02b115c62b880daa17f168c01650b18352477284ac37b0655090e07d824301b5424615f86c6a11712042d6508188fa145283ec0fb03f941ce3c98782a0e3104c3c5506782563fea4a3c9470de53e8623e8fa09b730d0c6dc504d84fe09c43514f4b871a3d2a3b2c6d10ec9410e1e9902b8442044c0e74fc38e8a16ba7d4c0fb0b113e8623786a09f3f109c9524f9b835237c27c1c4350f153dd621a87869e9f128c7134f4b8352102a7a4c12b1e2308dc0f24f0f8cf21b2c3494f038b1e16c277ec58f1d213bee3ab839b10953bde01683a31deb16943aa4eef8b4a05c42e84edb846e196276cc75724513b4e3c787869d931d5c9184ec181aa098a75dc78f0f113ade13886a69d630ddc1954e91825616ba746c2ab0d4d39a63a183ac9ccb1d042d64e6194aa04ac60d4e5d8432036a72dc2830761396609583ac9ca71c0c39c4e4b8cee1bca721c12b0761389e15086a89c4b28ac36b8a289c3b123447a4e1385420caa6fdc235134937e609585b291db01644764df38db24bca6f8c23703bd36e61a787389b6f139c3634db586f20caa6d9c22f082611826d8c5af1b5f1d141d64a2d8c4628b2176c33305d936b607091729b570a8c8a647ad841e1eb26d4c10b227d369e07190669b4b15649414da38d9a1d92049c0e10125367e24592da9b37017c93f4d97842a472a6cac3392199364e19e90b08c67040c3194d918076389269fc05f1a7d2cce1a58b32920f08444834d8f8eb64bda6c6c0f124b1362e2a492849b0b1b349374d83868e49e26c0c039238d35fe0be91389afb03a48394d798a8241c242cc21710b12156018885491fb00e447e4d778d9648e26bac61d21c935ce078914290a70174429484d81be2132697c7931a5d35a61ca8408828305049764d638f1e4be26afc2250c113576026915a9ab31e343c24d5586963f0a6a9c04f0559352e288850f0b3611bc2df4d378d661e824a3c7410c09242600f89018a9a143a46ec1c50c1e1d4c20748d1810a021c85448c78abe0d3c06d48c185f60d0c16b48a98cfa1bca44cc37708c1225644a88a8912f047c1d84895a3d61dcc0448083010e225c37e86f50df6241448488950de21bcc38187430f0a0c3c209835f11a24a3c460489791321dcc041808712021bfc37b8897128e2514187835f11ba021404480870de21bcc38187430f0a100421388c69133489c44c86ff1a6d35261cd83d0913347a444c4d37a3d22412460c427118122a68f588a8916f1b5c3b548b38c921e0a454c8a90df622dc8f488b29a6b1dcc699c3e70edd34c621387849a5f10ac3c247cf8f9e000400791bc9a4f1d443624d2382f6432a690c0e70f41347e3a983d4968f41240374949872a102a409c305102525062ac834f0e391e868e887a0926f19244a649358f221e1a494c05302b5244636b86d1168d23fe24788f491d31b6436986dd188d222660a848f17e521de36586d90dae2f4a439cbcd11fe2f1a1d9c031076521963f0816690c3063c42fc4f3122d216e07591ba900b166c30745b7844a05722cbc755225612fe345802c889709dc2cb43b381be497c0364181a40e0c02084c21b01da060205fc6230f322fd2053c6b312510166032806300b20ecc05384d9017e042462d885b1a91042626c84dd0b6e137c032885b1cf102fe05f8059014e042408f84d9045e112c26e84df0b6e201425f876d10be019406980c700d2019c98385890efa1cbc6f58e911daa1b1c0ee86b31111217e032852f1d8112fe26c84dd09be019425f8ec0900b136406980c70b05112e05f84d901a6031c2c1810900b20194031844b1a3e077411780bf014e047c26c80d3018e1db49838589100a14bc43b480580c601940338d4b18b601a43be872f1aa61b1c35888888edb18a4100444b80b2029c031806509b212fc43b40bf80b2029c084844b017d16de03289351941112e26f86630ce2019422585b704163b4a2dbc0651cf1112e26f867100ca39e426f84dd09b201942258ec100ca12fc6f5444b82fa0394019865503ba390a05fc06500c601640538c5b04ca13646db8d9e80b301641d984d9017e216c338875b0eae17da05fc059021202fc08f84d901a6031c225876c89ff18942df444b8212112c0bc80a709be137401980bf0202136432a86631e2e03946c085b6889702fc02c81090766029c26c806309fe05dc402867118ba112a412c1e90151112e22584db1ac9201608f84d901a6031c3b6d2ff0bee16642df86250b0513fe05f80590212136427f876d25fe17da3b6c11f019e031c0318021003216642df86270c4a186412e8865039e02a469044ff80b213fc2ee887889ff016405f88730ed5120e37d8759035b188488e40bf89b224d402c83b3014e042406980c700ce018c0d680bf02f2112c24185d709fe1db46ad86b1129e250425585d30b051db626c893510b513fe26c806900ce1b1c3b68db709fd1db606980c70cde1cbc2c444ff82f2136424185b9126a1df2241c935004a006425c84b51b7213fc5f0848289ff1db433785f68907019c031844b09061ac442d8d5a8907244409293088897018c42d8d6a835b04240bb80bf80b2120a049c0390359)) (q (ReplayFast.packedGroup 6 0x4e749fd8af506be1d9439389d515e122ae90589bd1d6e4ff49e693f1182e22aa49cc4fb274a4772455cad51156296c55a84fb12722bac1af92d50e4e2b9c4eac7030d061b0249cc4fb0f1e27540d4857b0c061d043168938a7e34f3460b8ae893ab1bd49f8933107420e8c96849bda41626f44ea8c2527fa10d49ce8b7d0896352432e823b07ca27629e0d3a3035215ec4e192cb82de4f1a5b6c3e52059275660b93cd280126f64de8b6d073610d49ce82df0896397c09389d50ed21cec39e873f0dde16b41d5870309020a0c3c287730d51275687889d497f709c49e54b6d97f64f345448759086a4f1c9ce93fd27f6112c5b68bfd1a920d7c224823b07ca27125fdd3cd17f64f1c0b7934b13a126f69058eb7137a305e3ac93a3035222ec240901f0c5a4f049e24bdba74a15ea360c4d10d812d9e3168786950b1bd49a449bd950a26f2547c6f50d512a169e6875927464f1c9ce81a905be112c9fd93fd27ee305c5478683259526f65ed93cd150a1d649e3939d27fa4fec5b38bdd02de0d7c4de940d847611225edd3cd27464e740d482df17b54f5e9eb85fea81718b46b1540995ae2b2486e8aeea80f18b432b540583f607fc07680aaa8071bd49f8540197fe30645ef84fb27634e8c9d8939ca7ff163c2bd53fda47e0e6c3ac93c725d634bc9fd86510b9a0d3c94e871c9d6f482c3ac93c7273a4fec21a844b279a3adc3b98f750f0a173c809855f069e1b1438e53fb886a0e6c3c78f750f0a4fe680985cd0ea93ade9ce844b07361d64238904d0eaa0bec34283431d6e0a9c3548c0580960b5a5edcbdb17f630149fbc4fb128d4fd63b4873d0b594fc69f890090d454a763ac929ca7ab0a9c35453838d0e1a149ea520b81a2034e3248d7481a31bec06984a324164eb49f980d10d421d44343840927aa1dfc72740d381a64e8a627c49f0d4d034e37d81c527e6034c24f8c4f073610d49ea904d0811034e0e293f30df618a443180d32706482c9ea53f38c521bec00f80a1095e437a9f8c7510d0e401a9f7cc250b1e3022435c05910d53ade8268eb6a7c74f4c2044eb7a7c64f52069c0c701a61622068ceb701a20bdc9ea53ed811614829f5c51127d3155c2ac938ca7cf0a941df53e58cfa1c1437753e381a20bea9f0d3d1081608740fd53df8dba2b329eecb110dba2b3a9edc0ab04014f669e9840aa7af18b47cf53d5a7a600b40e09006a7a70e841d1802ca7a307ec0ff80ed04c54f3e2098786a1bf437c29e53cd873610d420493cd05f61a1c9bb53cd886a0e6c20493c7069e171c7c153cb86860bea80cc793084e406420693c9869e1e129e3c39b086a4dfc1ec53c587363e0c21a93c38812404c3aa53c18ea63e0c21a8409069e1d4c3c384090ee63ada431c7590dea218a9dfc46f0a1d4ef63ac83a10d0e1d529ddc4fb0a354ee636e876aa76f094423053b5857e1a0c36153b3a5221182998c6a126621aa29d8c1a905be251a9a6d34d07554ebe08f8e5aa75b1d649d5c6fb1f9118160d48604a7531d0c1d5530d88424c3491f533b86be4cea9d3c08b03fd4e960d493a3873610d420553a19f5e4e7e16f939d873610d4204539b823e16ca9ccc08d1e214e461af9336a4c71bec0959262951f2a3c5ba939118214e5e1cd9006a72b1a0c352539386be1c9a9c8c35f0da21ca29c7c30b07614e363c687829893312436b86dd1791312662486db17a94dee3bd937aa71712ac9c4c6fb0d414e1e11a81dea70b1bdc76c53838d0e1a829c0c68b0ea94dfe2258408a00f103c803840aa6fb1d6c37b8625220d4dee2df9379823e397a9bbc39b1b1d4dd634382970d45397e72f876882ff08ec0bf53738d0e0a6c3515371890223d29b7c08d23c54db61f29354a6d70e6c2188408a6d317644f353678c32166c02b80530b7d3e8637a8fa087e30fc41c282d49d6f3adc17d5365874610229b1c35726114d8624586929df73bec289535f891e12345ce4eb78d0e3ada25ec4bd07554d762c7935b891e16b29acc05709714d5e0d4927ea6ab0afc6a4534f85163eca9a6c38d08114d2e0938950a68f009c17d534585164aca9a0c83f10654cf621c8786a677112499d8312a40b1aa435184af24094cee0ee83b0a6730e1422e5337846e1122998c75120114cb614186a2a4c716bc2d987450902498c1d7532b81aa096a993c08b06254c96093895ca63f0a2c72147958f2a34ca986c44b26191d9e1d883ad0e8a1cfc2d886910ecd4c361f08d48a61308bc22444118ea6104287dc38721f54c1e15f90f0a60b08dc8f18307088d4be627a851ca5ef40fc38190909ccb399434b52f38ebe1da2976c48f23be147c18488fe91bb187446e52db85064d22952c12b1b614a267d08900a50b1d2c3be527f873610842054db99b720bea93ec04f015149ee045851c927324e43765279857e1b12937c01f0151498e14186a8a4b30dec8b9524f846e103c20481a90826478c223808b06ae0c9a8e3c12b238d48c6247851aa45311f43464e4b9c961a9a913c413088547c614183aaa3b3022c19551cb8f1e3dd26d7cdaf0b61471e24785b2a37b04ac4a851bb88ea155428751758ea6102a8b9c2a106494576381903ea2b710cc2044927844e1742478c05911e1245649391dd122945362a68588a28708dc11989daa27f07040ff513d8dae1b6c568513b8dae1b6c5145139846a) (q (ReplayFast.packedGroup 6 0x1fc16c4a57893a16fa455c6cd2471034645580d093c70f843cd933891571d6c455497585160ec41d5811f0e862dd42df4973886a3522455d3c70b32171c9e246e9852a0a8c01644cd857e1a2426686c482ff0fbc90040d182fe034445586e9180225cc57c80d3183a4b2c95689da92e7034461b80d3183a163c3b4873b086a25ca455d30d0dd203440bf89752806034c4558b0512a2049c96589e2915710d49d193c7273a35240d483c905be1da439d873d0ebe1bbc4558703184e1e2c2e786c692eb2dc49658925138d252622582d68dd305fc56d80d1181e034456d86e91612034c61592ad2596279a374c0d115b60e543749019084e07146b48c2b14ae09c41df8767823e42aa374c75d01a22b6c5508c4b18762e240698c2b0b1e1d9c4a48d6903520b7c9ff91dd11562fb4374940112634e4c6264767872a104c222823b246a279a0bfd30d151629940bf8a8d1262297c3b38127259625d2498c17f151a2a2c53280d3086a24c49a78afc926319ec9a78aef0b1e24c2546ca6502fe1d7454693c7273a4fec45b8a9a951b2a2c53280d302fe10d44a481a9151a2b5c610858f0c0218b43c3878b0f1e1c0c61f86d7281d2b5e33d8d6905be1bbc38187850f1e2b5c611858f12e52b5e36b8fb0951b35a43ae93c727f622dc5c04a8ba61a05fc5458a6516de500c571828b086a4e7416f8faf180e09ec6d18c0294cb034c0bf8adb184a4fbc21a8adb188219ec498d3a312624e724b9c9491ad224c60d482df11571804a0c86ee82ff034c455940302fe24c421a8a6512a2049c4d192cb12e529966d1876b14c21b5c13d8a6493473ecc45d86910ed524c6455817f280610d49868931269e034c4d193a3273a06a416f901f116e18b454687870f1e2c424d1cda315e209ec45b8af49263500c06989311346368c95692cb134e09ec45b89a89347500c6d1876b15761b5c13d8abe92632adc965934b134505fe455940301a62b6c0bf8a67152a4ab4965897682ff10d456d88ab280605fc2c78ad712624a8c9768ae9279a0a2c95688f5091a4b2c9e089f10ade26ea9e6cb1515be1e3ca0087870e9a18b4a0f840aa5472c4c95692cb13dd2ba69bf92ed06be2b7c224835f0b1e08bc5748fb095af22ac21a817f0b1e40649518f9e926305fc56d940315824ab496589aa82ff2b6c069940315ee24c45be92cb278e27640af812702fd24c6069893120321e4c7cf9183037a18b43288703279a2b5c61953278f1e1c3c6b1917b0e712ba62d785ad023e1a44993876c952320dc3e04a8d95aa1c0c3c587850c5a1e3c32c901f04764b2c4eb4a8985be2b5248cd2b30e4a0c1456a48ab81a6034448c9403261a10d44558da3151a09ec45b8a90915722ac96593a3273a06a416f8a890e062b549a78ae895131e2c3c2862d0f1e506c54448ab91561b3436b8b7304f62ddaa0dc9430c01506631694098e061e2a48cc0d315b62a4c60c891917fe500c576940920321e4c2138f9f037a1e1431686510e064f3456b8c1aa8130a2c5bc88f509024e749d882df09ea13ec9128faf17be022c60d86290dee14f2a01c43507ba3522a00c78f22494fe616f87030ddd4f9e9368c1aa79b1c5c1ba93b3a76e036a9d0c48f091a2e7a5cbc48f091a2e5a9bfc28b274135261cd937f1a914e160d481faa7070e8c803514f80a6453a9afc62927093d2e2098f4aa5db13ec976533189a24242954d1a11096168c895868908fd499e0938db0a1ff104c93650e9824e0ec2858c38d075d305e1af940c96eb120434b4af3a1d2401a56dc75727f12b5e32d822f27652b5633d86ee915722ac5ba45718abe1e1a2b0c5610ae12ad603490fe95670a2c1d54a6f8d9e48e252cc627038a4aa24bed35f117522ae5b88ab5268a29ba453c3ed20190fce24792f083db07ec0fe804d02b10346a0080d1072a071460b40d181a207b445592bd03da0fcca0c86f5279a229c57e8aef15ae296457148a783da22aca0c93cd114e2b6c5748af3157a22ec2448acf124a17d44c248a783da22ac1f99419279a229c4be4a5d81ae160a4becab5124a17944be48a7a836297437a88a71176120435093d52705297637a8a5989f622ec24090b1266107b61f98863072a500c0f693e694af109c6b4942f05f50fce9e69419285a22ac1f98ae30bc250221f9d2bd07e6298c5888abd272617ee381940727190fce1f98ae115d62b5455a8a5b286a50542fd865687e70fcc52e8af5156e4e4c3818705271a2bc44bdc68324cd0fcea188a57156629641af900d07e6112411d897a94af163c86e9437286a178452b54378bc22ac2a1ad3931f8e50ce381862d271950c656e90dd0bc22b42a17c34f230550b615283dd1fe150ae3818784a54706a4951542981f6098ca13c0d70b0d509615f83dd1a9148d61f59234a847155c28854218b461d52a0fc1a9203d507611d8658a8372adc49285e512fd50661d29401a80222aa5fec41322252a264e2940d17fa0d7c5445405a80a505e02881fea82b13ec2bd86030e8218b437687032719504e96886a0a8230b0c362540f86be1c92a00c75927f31e341cd8435278e4e747ba93f91ab14ff62c6861286bb0d741ac80c4a7e30e348f8520b824e0eb275bc77308c522ae45581c50736305e80385a1277927562d08754937b155c28748ab9d6e26f44558af727fa29743ac8ab7278e) (ReplayFast.packedGroup 6 0x18643be5545a71a45ec6ac40eb808a03aaa9dc04f2441531637e94c49bdf5514a9d8deeaa9f1bec354554d8a520134910554b8c4e16faaa4c3dd232d551e1a794b4aa8b07746f75543867a0ad2862c6b1067a431269bc5491a6d550606f80708ae315c438e553f8f2652a43c3553d8dae4bc26f7cdf503ae37baa9dc1db1dad4bd630f875b25e954e60138152aa6f481c17c55358f021b22a99c77d0a62462c07e8584aa630cf4424552f88d61504261552d806201baa95c0c901ae1612a94c54d277d549e0468976aa47006ca9155258fce1fc2405c26b060a202a404cdc71b8220246e25523805212daa90c1771b91547e0ec803b0121291637e86a0942f29144b1823b142d40060239000aa3b011c0ac551b81e6098aa8cc6af1256201c42286e0aa2f476c2619515801e544e00a903caa235404309860f0d4a543e23789bca42f1bd490b550d8ee60c92a85c91705a5542637c8324aa0f185c31d860eaa0b186449b550389a6511c81652798d061a26268927889a71a2426986c4aa031d3c307861308fa26f2286c5570a1918c631881b70fce20f2a7fcea1061237b2214c2df22c50926124842908b50a2614487dea9fb0f6c8cb54cf8cf6533c34a54fb86fe53e63cd8460a45b14a491654f78c9251225fec6590c5a2ff42224d2186623482a7ac2f301a153ce10c80fb20c553c60fa877ca1a7016c86954ef8066040c0eb80e5036e522c03754ed842a3542a75c34b01b553a62a0846b0981539e0818205036d062610d818904b95396228877ca9c708540b451c991fa472442954e189e603dc3319444a9bf03c42a685290152007c28648058c322012a6ec6f91ff12d9e2098b66a9b7039c03854d9882a110a5a3c0e510a600cc5a35175838a45d2a6bc28305ad24f65fa80d0921b0e3c1fe48f180d20194458c5a129b121c6a6b88710baa23c2438c90d11624bfc49e88f10bc64d2c43854d98c921742a6bc3dd17e153560bc81771ad5534e03380650ea20f5292ad25500e153463c78784a99f2b5414182df0649533637c879b06fe1ce2a65c06900ce0194362875107b136561078d9496df1e3c5b75435814a50d29e0c61d2781532637a93d49c4f1bf471352138df6484a6c8c0e31b2136060708d80a3df1e348f7530b8c2e4c2aa0fc61d283d4dce37e9372a38308248e04ffd85d23ff29a9c05d26a541d683a82b4a98f200c3dd806d000a0ac2827c085209d4e3e2b9850e86fb4e3c224436d86fa0db406d51efa3de1e0aa62c2a12691530e0238080a9830a7419554bf8e361e12a5ed1b90f1152ee37a932704f552e6350937525a152de02a84b4a96b03ec84b54b38f0a0d3c56b840d0232073aa58c38f295f048c1d651fd8e2a47f2a56c8e1232552ae283860ca4ef0d2493b54a9885e10b406d54a782e20f5284dd09b07a552962a185fd2639528ea238ef4a94305ac1ea549f8ea60f4aa4ec6f5095e4f52577d49d00ce0f94577549da7a600b409a81c10b4a4432075c0eb0155526e34284a10d410bb607182eca8631874a1854998d521a8c34284b4a92f1bd4a4ac4b127a9524e1eb82c129231a8ca47c75107a552360d18fd305b1522e3f387b6a91309548df5487833a066c16d5431a862184c8da822501b552162a68582a907485406853e1a7a64f82a40c0f705b54f863138fb527c200b2760c0cb1d8151fe10081fd021a4992a3ec05502b151ee18091878196461aa3cc02d03824f6223fc5a308fd2bbe1cd902c95c72b8c45d8aeea8ef0ca4195836f06014c3e17390a8a61718dc4a64d3da61635849878d3ca8eb0b7c0d483fea8e712842ce85bea8e33554361546f8dea1a8aa36c1d303f951ae115840aa83f070ca0f4a5d81922972a34c3950775519e173830ca8cb088c0e9546388de00b2a30c79b06fe0c948378460a89f513c5334a8b86720fdc545455b8ab6135a0ddc1bb03f6086c08e545f87261d5213ac61d04e951762d2811c84eb16a40e18275137a184a13ac61d2862183c28781c304e9516e0df860ea7c304ec0e0811d03f6062c9f0545996721f7c5765457a88e1d52a2ac03300dd514e1c7928ea8a30f5408b8754a89f2abc1738b12873304e40164397872e0e640165447873a511aa26c3c30ea9512e2e18754a8931684a185447873e00b2a22c5510b053e2602f8f88a86f50dc9e8504da09a0c02a21c5a5073e1d5290ac623242951060b783d6a87f48642fb47cf80c21f3aa1ec10f02221d52a1dc0cd01ae098aa1cc225286f087c0fd54358c5246baa18c61d0c1950be08681fca85b02640fe541f8b52183aa0dc1730ba1500e04c8326a2fb108c8be53fb8c464bd29e6c09906fa0c9a9e4c5a70a1d4f1e293877ca78b1b3436b8b0c925b0adc496533985be4ce29e0c1c50c254ce627a86f2a6132a8c1458b0e8a7714ec0ff52fd962a1b6456952ed85b649c416a52cb8d9e314a951c0d124731e7412a842125f948d621a827aa4031ba41dc515d82521da25bac48f16e942ee21391929aeb45748934d698c6e35d26a4caa705162c5261fc1ab01a130863208f7497030d7c98441bd887206f42054b75891a2e8256dc48f15b52dbe21b87170f092ba6321878895b712345ca49038f22240a48cc6cb0e0a246256bc4372792102254dc5750ac6036a546c67d0ddd2a2e08190ba82ff09340bf4a658eaa12fe34484be94bf))))) (q (q (q (ReplayFast.packedGroup 6 0x1aac7ed50339a3a372c1a090391b7e086410f8dbd1ba6152c81980351b820b0487180e71b8d40ce10f8dd30a960d0402e82032066039cae0d3411b8d5466159822b1ba6152c1118dbd1a3a0394720904ea0734d0481c535fa19e36f281ccd1d1b96080c6e3833320714d468638dc0a6830b1c6e4503981ca110481c841ca2db0b1c6e3844122cf1c841b450e3810a080c87190c2a283087411382231b7e36ec6de80e502f6413a720c0d70192033c68e80b506760d0419a8dc51b96371c9718227044636fc6dd925b02f60b049a88dc09047016c19f86af207a21240028e408aab01a406d925d065a0d441a38dc51b86371c13691410562039c403882322da1bac2aa8dd0a1c700d4b0f492b86660d046e38dd701fa154c871489b81f2443a422c3530dbf157438e42d19b9a119c9a0404980920ace1648dc8809337540798dc3009206847e982b31b9e13ac44d924924e2371400f802f1b8256fc13682d085674d7c6e98fd31b9a01246e18dd500c61ac426d84670a8e130c41990411e1637141a782b31b76086ca5a42b39b8637543588fd31b9a136c233935f1ba6151c2618833208220c47f982b30022538a168c80f0d563c2c3ff87af1b920a3c16895c080933f4c6eb95191b9a37546e186af01e606840248dc12b7e459c49584d909b6201c6e788450a9e19c436f85830ec6210a024c0491fd554666ea87212c15459e6e095bf2a31059e8b38166ac2f136427084d708da373244dc55d01e6018c971834f1b96036c887833d043236ec6de889b0fc6410475f961ca2831ac43578dcf2282375a868c21300ba434483d87a92126585a868c00b001a4342b11c5490a96373cb10c5c51ba528fe01a8a3f00d9587e6e482c31b815876afc8dc0ac37004c00a81610fc20ac2b0cc83110663fcc82081612c2f0044158561587ea07540e6561384120ccc4245611810e0ce483d50eb86620cdc6e390eb1b894936895924ca6bf03cc0d08fd30cca41a4a7084f31fc64d7c42155fd840e57f2b07c6b11ba958362298dc8ac17371cb04c2d11b91581e1828366ac0b0f246e453418d5a3734adf84db248a4d043705603831e3f52b00c2191b7d57fe1e28dc89e57021c79555fd8b8e36eaafdc1a51b9154a62919528a08f148c6e647cb8d5e411c3e545558aaa01a4357925d1b8a09b47858fff20ae0c143da8dc12376148c6e691c51a3a57e61678dc8abef36ec2e78dd2abeb0f1c6e450478002003482355f385863722af8c0a71b9d57be0c68dc8abdb1acc2338549099155ce18e905ea5c30264100508f8dee4b8273fd58f01b538b61c380f705b937be1dc902500a605526f0c43d2bd5376e2cc9572993737bc7164a5b99360c2463a49f781ca423a4f9c9f306120c146f049f39bb60c1c73f497196f228640958ac092d7511c1e9495992b225ac4fb812713e525ae091812514b525664b88959025625aaa2dc61d28b539367268def1c6139362208def1c9957ae3c7946aabd3119c92255e79112311aacccd1b1a261acc66b558980ae12ea66cc0510eb21d6c66c415b80aa056a66cc46f2b311f2e19f87ca99ab335435786b11a29335666c86ad19a928d602895889407004c260466d8cda44824b1c963146a049c50155e5844a181c0e8453581e214d4a2255e382320732af0c0f72985577e01584b8abbb19f495855db846e40a28f8d1f12691576615f82daabaf18a40fe55d585065522ae9c9512ba3047cae455cf8c3a4a4aae6c2bf2881572e11981deab930f7481255c78246397aae2c6232239570e31692eaa3ef0b9c56a4e3b86120c1c71d4fc98dfe3f228b4c3dd072647da6b7c03121e65502695c283064534a68b48e089a4b34a46b78d25060a34aa6b7c307061235baae0c3051b8d56fe6e086911b9956f60ec82409b0f0afc3628d6d8ea20f42694cd291ada0c2c6c355bb8b421852902c6fb2409484e3138862832b18942558195242536d604e86ff1b6956e6adb82f527c556de01681cb27b156d628386390c193a3637e84b11d1956ce19480ef015156c6343829b242542ce2038754909b42cc42655a9ab522bb2ad7c28305b956b682b8f0aab574f1458186d1160d56a62478adeab4f438c36155a5820205929d9c36d2765568e03995a1a1e653a2acfc52901e215342c2559d813a0caaacdd0f300e5566629584ba905f14cc417559784263542acac0f90655564e0958a2aab2347f4893558f8ca21fb2ac6cd511951533ea678a74ab17012c89b55898eb21d6c89b55878eb21d5c3ad957eab0b1b444f2558393120a2c4f355819476049c504557f981e306c3658c14aafb1d24344557b8e2e1ce2abcc7590eb655e436886d7181555e63ac875b181a1b34609557781de0802abac7130e7155ce2e885d5101d551637a878d2a8a1ce2ab8c21f1f3d55be2038d5f278555b63818ad4aad7026419555698b8a1b1aab3c357299d468e3ad91a2aacb0b9c7d751e78f2610ac8f345b78b6e1832ab1d20705f54b0e38192c2a5cf0a2c973556185ea103aaafc7030e4555761c983bea2ab00748aa555b81ce431aaacc6fd0655555e15095558dfa1a8a4bdc97b2719528ea51802ca4ef157c93b546b8ca61e1a556c22528d529865308aad05ce2c2aaa9c05b01ce0cbc062512388820ccc89140238056008c00e93e284930924215878508b6095c8fe55518eb6) (ReplayFast.packedGroup 6 0xb146eb83531b86017c0898dbd06aa372c1a78dc507ee0d246e3925b218a03640428e4101fe00a43ff90930fce365483d42c585e21ffc3e582c51b8e0d146e183431b8a09b4af887cb058a371c0898347022a1c0c2e5878a85e3044c6de87cb058a371c1a38dcb068637141fb83451b8609b486280d91c8203fc01490850fce0bc40dc86eb102d0b1644690c71b860b1468e805b022636f43e583511b960d2c6e2925b218a032c0428e4101fe0ad42a487d30f5a20640ea90e3087e11046df918f1b91438e92d91671ba90b160898dbd0f96431c6e183511b960d2c6e283f71b9601246df844124b6202c1628dc0a18f496c2e38dd30a96431402f81131b7a021472090c6a18b044c6de821120ef171c6e95049a0ee53a23e5c7cb2bea372a6cac1b90a82205e2fc85151ba11f2e0898dbd022a1f2c40f8413004e41246ca8dc48f9700a408a81170f96044c6de820f010a3904b028dc300be42640628021056a14fc06d90c51ba6205c4018413004e03ec8818dbf1b8e11041b4871f0e3a1aac78590e2a18b31cc2a38dcf2356139c407509980420ad484c47cb822636f4b028dc300420ad46eb90c501ba036c2a785510a9a373c6e98dd10bfa1f2a871d0491b891f2e94387cb10b143166eb81131b7a083cb028dc300be021472090c5218f41ec83b85c91b9e1acca8984c8a18b0454089854b0a92374c2e58dcea093102c1804fd78d5a375235ec6bd0ea939067eb93411b8e0ccc7205041804203dc882503d8d761d527ebc0211b860cfc6eb82b50aa643aa495c217078e372a40ec8511b9d10766df820701ba371c15a817b1b920f146e5892b0882107440e87b905864d420c6cdc304d2373c0538803100e3fcc41a85490d6605d426480131fae06346e94fd782ea353c7eb50398692425a819c80720ae20d43da84c3000e01ca691c18b20d90636b058dd50b8a373c6918dd70d5a1524031855101ee0ad406d832d29c201246df95fd06ae03a40c684db1b9a148c2e38dd11b7611ac9a984c89a47018c2a880f7056a036c0248dbf2bfa17146e78353069e370c6e286b11e16171c691418d9baa373c6eb86ad1b8e018c07b82b501b60cb40c694eb058a0af46e283231b820c1453e418d9baa373c6eb86ad0a9201246df8dc701d2370c36395f92a2e26dc16a8207031a36ea7ebd5ef1b75219643295429b27410478548418b8a373a411c01f01010cde8848588856b0ad46e383372c12347215acdd5066e34740248dbf1082370c101833101d2208c26c84e909de373c6e686b108ce545c8a982b490470cdc68e95fb1045348e4328dba904703244208dc30662375419b8d1d01aa3f5404092712b7e007400f802f1b8209a441182b10ffe1ebc1478303060a0bec6e248238d561ac47eb8dce866f0cdc6ea470d84ca162219bc8411b860cdc0728dbf0436086410e8dbb1b7a372c38690e31b261f8c7f9800520821eec8a086ab2a851c364208dc320720cdc0728dbf043a372c4118dcf01ce371c06b80c90e1a375c273867112a71ccc2c448238d62137c862801522d50cde81c88411b86080c19b8dcf0d62137ca8b833d1b96208c8b6904900e90cde4208dc31a46374c81c820326be374404483371046372c6cd909312a6350e2e48dba92a70cf46a182ae904708741138dbf02f636ea19bd35f1ba202244208dc31a46374c81c8203019e31cc4118dd720664304863806d1b9a3704017800508da3f6c2e086ab0d721d5481e895327a60cdc6e392731b8940ce04488411b861ed43dc87db1b3640cc6e5535f89ce11d44208dc31a46035c06a8c7324561aac9218dcd006e138403887b520ae3c2c6e29005250616840e48180a487148c8dd503981ae032405b8d231ba6151c2a18dcf1ba211d481c84d909c237342918a5d271e161281cc0b71a46374c2a38dcf20721ed42a18dd108ea01c4017803709ce3734291924314b9348e4208dc3040608a4115821f1b76348c6e542b5818621046e186b1056940e682b80c31082370c81c86ab056940e63ed80b71082370c10190331b9640e46e98229043e36ec691cd231b7d40e62a195191ba121061019039108236fc0248219043e087468e8dbd1ba6372c38680851bae372416382c31baa371c6e080e7066600d49af90d30a8e150c6e78dd10d7e5466273922aa6bf138426f8dcd1b9e1afc7ed4841908240e4101817b01ca36ec6e48227044208a416182c71b9636f46e98dd51b82371c1998085006a17246e784df0a8e434a92dc0e901ce36fc0248d1ca2db080c11382231b76496c0b05167866a459a81cd5f32071450603984e109be37347ed8dcea073370481c95c0a1c7086c10c8dbb20b636f281cc2b31a3a00d4073806d0f6a1f6c8198dc9079236ec89490392c0236f2819c21d044e088c6df935f1b753906aff8dca8f97209c418470dac4637543868dc3067e1abc3e58dbb02f636fc10c821f24b6374c15a88031fe6538a3e5c33f0406086c6df80e520661f2a386c05b00d6080c3868e41228236ec6e58221043636f46df808501ca21246e4881122d940ce26f888d8b92373a386c70d043a36fca8c817b10830acc68e470d8566347438680851b7a08646df817b20711c3668e8dcb0682080c819817b1b9236fc16382c3043e371c6ea8dc11ba6039c39080350a962234869884109be13843868dcf1b9a)) (q (ReplayFast.packedGroup 6 0x4412134c067056a09a48808dd284d3019c6ea80730092347415a80db0aa6375c356833520f209a46e442b1865e581a134c92b042a36ea039cdc71baa0bc403982b50d5e1ac46eb8dcf06922ad2039c0491a3a0b14032806700d201cc6e18dcf09be37241658dc104d200d403887b51056415c15880c3098d0b161628dd700920ad428286651b861b1c16890e701b637141a28347010e3c2c6e590930b8a588c6cd8dd28ccb0afc282c2f1058a375c0248d1d056a0cfc16890e701b637141a28f0b20ae1ed42828dcf0a921062282c0491a3a585c0248d1d00e200dc7ec8dcc85a30cfc0248d1d056a036429f82d1103a106626f87a085a3012468e90750a090b1615a841c831b0cd483d4049ac1657e41688dd700c603dc15a818d0a9e036c6e082c51baa1c84196925b009236fc357826905623ffc8498305102a37146be834d1b950b4603180f7056a06342a780db24b60d5c0248dbf06a60d3c1aa8dc31b8a372c22095f91b8220247fe880a856710640e6418d81ee01246df8063056a373c332818d1bae154c06d8353069e0d546e18dc51b963c2c8498815102658720c6cdcf1baa1c84afc8dc105a23f5427782b30319199607b8dd500c60ad435886ad1b86375c1a9909688330fd420c45cb8b865132229c5850c421622039c4531b76496c6e382b500d60d144288dcf09be02dc05980b500e6374c88180671b861ac4b0d9619098501ce2298dbb24b6371c15a806b068a21446e784df016e01cc28284c700ce1ac46e1407389be20c441a8ff30f7e353c001807288a703946df925b1b8e0ad40ba960d20d90d1668e925b1b8e0d241a283431bae370c6e286af1e16201c41a84531b9e137c6c544539a3a496c6e383451b860d246eb86af068637147858803104e207c1a38dcb08a6003c15a85cf1ba6232c42c880107ea17e42e5445381ca36fc92d8dc7056a36ec6e484530cca05d48364665a4b6371c1a28dc3068e372c1a48dd70d5e02cc4324505856a037492d8dc72072375c42880db1b9e1534282846b1ba1172e0e98dbc8a0b137c92244eb84164a0220ec0fd207109b66df8d1d02f602dc06080c304da019c8258dc284db0ad41368349220509b66df8d1d1b8e059c29f82b501b6213c20e8dc282d357fc6e1416786a6213c6e1400f8052059c6e784eb1b7a003c29f85470a82374c6e8860b0a29003e2758dbd04da36ec72080ff00420ad40078dd302d214146eb87d30abe036c07d911101ee36fc6e38d1d02f6243a282c1671b9e19946e186b3001e374c0b485cb04da36ec72080210f96081c8e68dbe82d319946e181671b9e09b46dd8e410a0a05a43d48dd70d6643446e5834d1b8a3c2c4038835250e57b46e88fd11b9905a63328dc302ce373c1368dbb01fe02cc92d8dc706920d0c0b48dd71b8a1f8c3598d928f5309b46dd8e4101fe0d541a78dcb1b8a084c87a4505801e374c2758dbd04da36ec72080ff0c16374404487ad0a0a375c1aa8dcb04261ea2282c7ad09d636f40078dd30c1637442fc86651b86059c6e7826d1b76390435990d10a0a372c375834d1b891eb60078dd304da36ec07f80b324b6371c1a4834302d2375c6e287dd10721f3a332c7ad069637140438e41068a371c92d826d1b7601741a88dcb042641ec83080ff0cca36fc92881632a420b2468e47cf89d636f40b38dcf0bf2182c6bc8dd08ccb1eb41a28dc724b609b46dd83511b96084c1a58dc5010e0d4c065800f1ba6390407f82b524a205d4332918304c51eb60078dd30b9609b46dd8021056a47342a88dbf01b6081c07b8d1d02f6003c6e984eb1b7a059c6e7826d1b76390407f92510f9e022426e8dd11b9a182c7e845cb80420ad406e9100801f1eb46e1800f06a209b46dd821509d636f472080ff0b961ea40438dc5080a272a2e5c1671b9e42646eb8fd70b95003e007826d09d636f408c83d2801f059c6e780ff04da36eca7187e5106a1eb46e182151c820b1c3ff8dc70982496c00787a88fff0b246ea84df1a391eb640b8dc702ce373c4838dd70d661ffc1368dbb01fe0d0c6e287ad29c51ffe2e587fe920f205c6e3826d1b76085472080ff069242643d487d389d636f40148027010e02246e287d31ba120ee35987ca902f496c3ffc26d1b7608540b38dcf1c821f86b0787ca8fa7156418081cb0a291f2e8ed95150991172e0b38dcf04da36ec07f8021056a037406d85510a9a374c6cb8dd089d706a4136839f28b90b161598dc2857b3fcc3dd807282cf153c1368dbb1c8200a400d82b5058a135c35584eb1a3a012482080f71b7e020410382bd02ea059c6e144eb8b96371c01482c50b4a135c1368dbb01fe0ad463985c51ba608540b48ff309d605d40bd8dc91b7e03ec338906d0b12160c12e8457224913ae92d86ab04da36ec7208c73298e370c35e86bf0232375c6de854b209d0b163e58ff30f7613ac68e85cb1b8e13941628dcc8f9709b46dd87cb042a58823e5c26d1b7603fc0b445cb84da36ec07f80290b960d141a383431b86372c6e284e709ae1aac1b087ad8fc23c2a2e5c2b510a10bc69a08dc2858b47146ea426d9c8203fc01481131b7a02143e590c5058a375c1a48355069e0d4c6e38dcb1b8a370c92d83f700be09b46e785cf1ba636946e889070a8620ea136c7cb058a375c1a98dc3069e37141368e4105e2583c15842f18f96) (q (ReplayFast.packedGroup 6 0x1e4c5f04dd39b262bf46e8d40725d5373e3ac92b88fdb19343f64dcd85760afc38e4dcba7460e6c21a90429b9306bc3004dc78b1e42ac3008dc5823e4e126e1c3e1241936ee58882b50dae36ea6e0c2bf226136fea3f832a9b371d649894d939b26366c2ed93dd0ed536f62a981609b7753145824d9b9b26198c6b192f31615365e9e78444930b179432e823b130920063ad88009b2b120496b4d938bba2c4a6c5c6fd06ee45ca6c2c0572bbe0ab26bcc12b03bd350e041805b01be4cca4a9c55312a527ce325945a920f16f448348e991d227cc6ef40f981f2098a690c0550b7a402c0ac4d1d9df23a2c0bd8d7a98e73cc41fb8f3a983b10ac2aa4be192121e1a5eec42107364842575c6490c364bba570c70325921e2a55ad3a90d291ec603087b0947f35b43614a3186ea53e2503c4f1096528169d08bad09162f724ffc20704811cc6398872d0ef927de0be94ee92c713143469015003a054a495d4a92bd647f2321c64312471c643c1491f8946553a484c79308be117493b8784920f015486584b891d3022c4f98e7d06163a52465c01d004e0552446c0cb265504e60a58139097d21de1db926490e7258c43981250256260a439c9c902462b9a432c4dd108121662a19268909307f402681fa9083473ca74483b856e40b2413c2e727c9044608890be903f1be4aa845b78b6e4a4a40ec10d039d205e076880b809a02a2005c00b11d2202c36d86d51889202e474880b189918f631e945a90171a3c47492ca8f6357a42a487b09013066caf048078df2423a401c8c90d49144e23e851290031e649174505829614123ffc6f9053e42523f7c78f06e655ea3f0d4b926ea232496893d48fa712b427f414587260f7c0a283bc8f9f0e4c1ef921082531f2c094875f183e4ed460e9331226a2ec23e5c129224d1eb61bc82d68f530e4c1ef902c853b0a74aa446658dfe0caa2aac39329fa0f6c852845c8a0b0aa401241298ed61d7c28281290e1e1c5c38a8c1f1246464c21e91e08a0b1d7c36b86dd0a0a15545d892791839155636b86650aaa1e86322843d126919965f0891e8aab1c6c36e86d70c8224d420987910e7e3dd42b38bb7164a2ecca62928f14ed141660f85db176904a60948c22898f194ca0d44c58052007c0a9444d889a04940938a06889b28e40918aea88331064518812315c11066092812713fd0d862a690448697155c93a43458ee61172178d49f0ba10b4611281d2858b1be437f8584856b2c2c3688b1085670e3c145930f05ce48940ed83ae84db1c14369872284d31bf4353418d89020a0c47a4169805a3ed424e954a82cf1dd43b990ef0a7905861aa925281bb03a40c640b983ba448a039c775040101261a4918c801f14a44849220801721cc6c2887717b1001e29480ac8007001c00182f0800f371c00383331b960cc40b440078016003c6e18003800e36ec00180491a3a03ec07e8dbf109e371a007c0c1000e36ec00180dd00923474af98dc101f636fc0bd8a3e8017003c6e195ff001500961ca83be801f001c6dd800300923474007817b0049003e0038dbb000601cc00782070049003e0078dc7000e36ec0248f891a3901ce0038dbb000603740248d1d0172412a007c0071b76000c06e80491a3a03e499f8dbe8017372c001800b01fa371a005c073010a36f400580071b76084c00180491a3a003c15a80fb1b7e05ec2208161140a1f8c0ea8821056501ce0038dbb0426000c06e80491a3a016c424907b0fde41840038dbb0426000c06e80491a3a016c00782b501f603f46df8dc7219e11048e08dbd2c2a27da003c00301fa22346e396051b8641dc19880030a8e001c105802581f636fa003c00301ba1f82001c0070006373c034807304d2370c19880491a3a496c02d82b50a9e00946ea80db069e3714043816720f63cac3dc86ab238a3f6c6e64167804a000c6e780690a9e0ad406d835502cd00966ea80251ba202246eb80031b9e153c003807304d2370c19880491a3a496c15a86af0aaa421c0b3cdcb0426085cafb40258006373ca8c86ab04d2000c6e780731bae00946e580071b860cc492d90d11a8500960018dcf0a9e001c0248d1d056a15546ea4007800e36ec29f80031b9e01a403980491a3a0ad4b118dd7004a374c2a18dd109ce418c91581670e2642b46df402580062102003c88d0007001c0608002800f012468e807324b609a46e183312c1e10646ea40038006019401285410a8e37440038dd2804b01cc1348dc30662496c3f040078aa2012468e82b520c6001c26c84dd0cc6411c2c1400780e609a46e183310092347492d8d371bae37541a786b11b8a3c2c4039057106a1ed4262800729b5000e03982691b860cc40248d1d24b636ec6e480250d560b146eb8dd509be10642a38dd304da19a40018dcb1fd211349904003aa86200c82b8ff30f6a0d8400194da858b01cc1348dc30662496c162402580e609a46e1833124b600946eb82c58a9220ea012cdbb00e609a46e183310092347415a8dd50aa61ac426f888b1a4241e485a8dd11ba609b433480251b8a3c2c82b87b5238a373427685230b050096aa38941004a23e42b789bc8563016c870426984d20d2c6e283531bae01cc92d80491a3a375439095f31b8240c415886eb102a37443dc9529238a3732134c067056a418c6e882c504d2373a162c067056a) (ReplayFast.packedGroup 6 0x2f2c5e384fb25a9316697292ba97e34d745dc4b758cee1a4a59bd1752781253e3a993c0804b0a0c08f802491f71c3c45948f9975e2dd45e648f192f20a2c4da48ed886a4db2472c2371365237eac98bae91bb18ec92548db8032480243ccd63165521d6324911290e30b7c187486b8032237490482f50b4d21a63c387830733104c38183fb0e861bba067c01902960e6200cc01907c22cdc00c40c788ce1252034c6f71e65019e3ce908280cb23b41df406382f605dc62c40598c32487a010c7991b9d006601088db003223949798874804301642ed8869124a21c200cc0590baa236c472805910d6237c43c8869019e031c034806700c6006401088f104c601940bc8d671ab61ac4a6a48f18bb60162435c5e1129d006602c85e10032016446d886910f2008611d80208033016400c80218bb621c200cc0cf11b6031c32a826310d6019c010801911f223c471748f991b6033c063865504c621ac0348021003223e44788e3491f3033c46d80c70caa098c435802100321ac471b88f187ba0562032c06900ce01947368e770d6239e2476c7530b7d0166472805911f24bfc02c92f311f5239603380690d8e1b1472787812995238e27a908c91bf0f9c43548db87ca21aa469c0a50cc902ce059806e919f1e443c2486b91a621ac80685e300d2019c0328879119e1da43af887507ae534ca9a48d784160902469cbf102ea21ac010801911a605642ed931a91a7175443548cf80d2019c0328d1f0ba121ae469886b023e403487288cf12a223b2467c86900b2174c2ec9295119d234e434822f119f019403388e107ad21ae0328063034e34f443548a38df24a5a434c8cf0bc6175443488d3263a238c46785e111ca23c446b88bb255a1204451932721b2237c36688db0dea3f72993c8cf0bc21dac47253218e0a1c8a98ed2ff11ca1dac36888df00d2019c36b8b4d11b54c4e128942ca6170154a0b52fd8eaa101ca9b52ef978a1b6462152d797924a3c53d43e987d240960a49024a597159486b4ef78eb24ef477b52b9873e4192495c92b2952534261bcc3705ce2cf2899c9cb064931266248c4b22663152943c1d9041d49d60468002a4e707e406881d2a4d712e425a86fb2691307e60f88bb180549a63b4873d0c023b6c09452659f6a16fa766c48f0a413b1ea1094a29d8b20b43fb84969d5f3abc76285431d8d3abe2a385411d993a8e75784411d4516a63c894be8b4f16a42d3802ca24b1d3c89245fb8bf61c9a92dc773086a4e749fc8784a4b3413ca4591f2a4a701c483a8033000535566aa903b07a148b62ac850ea41b088c20195e2a193039c86491c4a417032406b8588a3031b349784f338eb646024b3c28b0fbd113622689670256261a71dce3b000538067008f37060e3cca8f9c03301ca05f403651db89ba476a8f3c087065e41ea8f0c0fd0b11476e8bb80372b353f2e3c98fca87b74bac21583db1211271637e89c526e64b428e0c0a50dfe437a8c7c63b126946360d48613100a155c6a5516d8c5a3f1a886c39f221945ae1f38e30a2cf08940e8509988da426426b4d2b811634aa832c16f07ca0f4a3fecd9120ca1ff28a0c6772281454e11d901d16cf2d9c32c5141890209a289ec2a106f62a3c417832a938b2714350513b82e2047282cc1af1af1271646482ab0d5125aea23896a92ff0a4c14f802c92d741644b5441988322714095897ea26344c4ac0812502462bb2898c9cf12d204ac4c45125823a12fa891cb430da22cfa882d02d22031d4436150f5a27a4bf2875c38f2415438eaf19017039943863a8839f282543462468df8a19f548c2df50c792ba284411d8a20a18b0a8454750bf929a4ba285eca4d160e30348de8c4c929b171c8d8894ca16b16843249505209646c48dd85d0a15b1d343a98180a14b44ec52650998ca249aa09bc137028e00b26c9c2051b2536f607d8dbc93ef08144fb509788fa369284ac2072179424e0439552a0d70384a8f407581ce01d2810c21f20d509d6013827485db408413d420f841e0bb27a7c5412639374e2738dd292a703f44a948458dfe3d3a40fc79b103d1f2e32a87ca8cbf1afc42245358cbe14d2024c0fd0091348e10d8d2294af189452b508f8c2e56d2800c1832001421e1f091e6a10b55e4ac3507981be54b283bc37f2a1141d60189540a0bb1534916504f83ae539a321c7910c85412e30c91f2902f07c440b480989e6202281bc221206d20be078882ea08f10dca5950458df25182821c27128f541062d09430a0730e7ca2850318df251da388c711271d09d600d8274a04343649934fff81ce474a6d4c01b1b513ff63ae945e9fb3193c99e4fd78dfa49627c4c39d270111de23684770b7d374e2a7911e904b03b44124dbb80a640826c9c0e12b792c4e028846f0a5612da588c22324b92c2e3058fee960b0d3c8f64acf89ce3f7c985915e957b136caf44a63829a04ec25f498588da417245ac74507f90ad645a8b05056a2c444c28b1314c62b3c6c986cd16161c3c9984a63916a2c144c29135162522d615a8b11116a298ca5d8b0a94c726149798b12856b364c38f898516261b5c5828dbb14c60ad46e98abd2726375638193b49b2726146ea4afd86ae1ca249ec61d127926166c98afd1ba6261455e4f2b8df2468a73ecfc901a139063249113078e4ba26ebc3e117c137563b58b1297c3)))) (q (q (ReplayFast.packedGroup 6 0x419c9a58a23136a53dc2d08649145b46ec90c439987322ef432e8f990476288c0a089b487332f2c31d8a1f00160e649254a1f91ba1c0ca0785fb853a29ea2d8c65728661c8a115c22b1646229c55492670bf508ae59481b1166208ac2d88a0b885609ec6d18b2a916b18ec97545b196622c8c58b85b1164215cc5938a2d155246f45058dd7269e29a22d8c78f1646316436688fb16550fe60d883638c924baa0d8c1b10f2a0d8a0d8c8ef03620d8c37b878f0b622e8c5918ba7175e287c53a8967158a4d0c50e83f9035e358c13d862d082622d43004a1f83620d8c2d88b2316ae375c50e8ba3035e287a55ac6590c5a2a066d18d631751287e5d792f324d2502c5d445b186c606c45408ab50b622b0c5978bb317762d645d88d87143d2cbe2c78b2f17262d945088b9d1b912e4e5c990ab11be2e545694b938b1e368c5c9889f0c5a3b6c4d18b9513f9227e6b1889f14fa2f3c38191f6972728845df940b1b912cbe3c78a7b144606bc80f862d1ac62f1c3c1870325362f22561c5b103620d8c37b878f26862b0c5d98bbb158e4d3c53b4ac383620d8c54085b1156a2b0c37b878f26862cbc569896715052cbe6d189a30dee1e3c9a18ac917262b32561c6f7179a4bcc1768bc68b632ad4540836303622cbc2d88dd715862eec56391bd143d375e3c7837b11a64b4c138834d860243541a687849587163c6eb86291585375e2c788bb0b5e120408f8ac30c0b0294a1a81ff09ea18122d8cb2f06061e3c1d28b9517762d645d885b11b0f08dc32c862d1b46358c5da4b958f1e1bdc9a18b9516ca356e5158bd19f322f125cac78f0dee4d0c5ca8a11035e407c5cec62d1ac6368c5af4b958b1e1bdc3c793431b462e546e48f990c5a358c5df4b95944228945c9d40b0cad2cbe37b8bcd053a2b2c8de89511446047c31480a506f607fc1938b2d83520b7c85447cb8f961da2561cac31dfa28ac7d9876b15b71a442d64ac38b1e2b4c4fe8dc90c5a368c6b18acc950306c41b18b2916622a0458b4ab5836215cc1b14a81964a15cc5938a2d13462aa2516c6f70f1e4d0c505823710f319643168da310f10f4e2e383d286c74bfc1b1497d85162ad22fdc5e513190d8e1b185fb175a2e9c5d783db12fa2b124d6c37711a525f636b908725ce29d22fdc3630bf6002c484c42b25d60f846c385cf1b8123be00c842b1bad1d9e59486d7165d17ee1b185fb0ece0f6c569908715064d145eb476780320d8c2fd83db116e2ee4568842b25d624241f192ad137116c653b8ac70b62287a2fdc3631796557c69745b18eba3f221b1c3630b2b2eb45d383bf916e2eba1b1c3630bf62eca1b1c22b0362163c47783631892002c249867b0b2a2f6415f876715060d7c17394670dde0a0c348828b0e0616c45699101023e0efa3b3c2bf0b1e0a7487a87672202499c5b689ba8ecf006438c871b0fbe1a442d8811f024e237c91d82431375165600c800b0cf61b5c15f89a321ea0e4c1ee829d07a22a0420982e707fe1bbc0d787030b2a42921b1c1b1045623bc3b58bd725660a0c97884810ece2b4c9a28a8305061d9c569858f0b5e4aac08f836311be26ec127923a8ecf1d9caae48f78dfe029419448f3aace1c92477c58f179a2f2c5ae8bc90bfe002c15f867f220216bc08f88eb15964d2c5b689b491d70a741ee83c114f60a0cab2467f80320afc38c871b07322b2c1c7934b0fbe39641d689b50506288c08f83e504860b5416c923b01ea0e2a1ccc2bf17920e4c14e83dd14f60f4417383988bff1dac5e6422b84562ca22fdcbb9116e2eea249cb630dae2d921b1c283023e5574569828b11be2a0ca1a88d301fa4532115cb2f116e2cc20d8c22b0f2a06c2115c1b106c62e4c00c8b950b1e2e6459084930e1e358c13d862d082608ac5ce867b1b92286c2fd873f07f64a3c16f8a730876563c37c89132806036a2fdc0190e8e0e3c56182bf0b2b572409c86c289272e845cc8da317351246829832687f3368c5d4436386c62ecc5d18bbb15b64fd21b1cb2d03620d8c9ae8bab175e13ec33d86f305ce29d46d186f905da2ea21f6c4fb207d0d8e59681b1174e2f342c78bc909f615ec7e3862d1ac62f1c3af867d07f222a20d9c0190f0a45ec3c141b197a206c45ca8b930b1e40342f289ad07da4aac56141b197a212440d88ba315b640342f283ed0b6626c40938ac6836312445e88b2d0cfe4d745d681b1257a2d5a0d8d35d11d623bc27d903f23be1c0c38382eb282a4e340d881b30c5a17fc2ca9127174a146c2fd849306c61e9c8f3467f892225f45d5449197a22cb45d38bc9176613ec2c78bcb11ee23cc3c6857b1f8e06bc0d881b30c5a4b54511938d178e1c0c4348a2d0dda0bac1748bbd0cfe146c317851d0bf6124407187a4965b2cb45948b23164a13ec9184bd197a22e845cf88b71731347eae1901e87b700641ed4bd197a22e8c5d58ba709f640fc38191270b012fc683883fc97a32f4468f8d5b17e22f4468f8d5b091e38bc5dd953d176d38be5e88d1f1ab6123c71793bb189138be24792f118b22f5a6adcbc9176613ec2c7857b1f8e06a40d7862d144628b45de90ab0cba147408f822f011607e2516c0192496190c49a8355048e54ac2c280f11459347e5968b29165e2cc436b83f297a3347c2478d5b17aa2f648c08bd09ab7123c7878bcf2a7a2f4a68fcbb31792) (q (ReplayFast.packedGroup 6 0x231a72ec0191cb9418e00c92ca8b4f00642d3504180324492763c0191d8d3bde00c8ef69b7700646dd497f803225fa09bc019026d271600c89c492d700644b54ff980324382531c01914c536f600c8dbc962300645884be180322f827f4c01921f5200e00c8802869700641a541118032044225fc019097d299600c8a649f8f0064a814a31803228c2495c01912553ed600c90629e1f0064926441d803210720b0c01902c105a600c81689cff006473f4efd80324eca76dc0192b7139de00c94569c9f0064adb48c98032232271bc01921f9092600c82489c6b0064a9f4e2f803252ea6ebc0192a89374600c95469b5700649f14d97803256421b6c01906d9361e00c94a89b070064a5a4d5b803253ca610c01923f92fc600c92768fc300643f04bdb803251e2121c01904852f5600c9040979700649f04bab8032518a5d1c01922f90e5e00c83969537006454d4b9f8032511a2b0c0190ac11ba600c86e8972f00649e94b9580324f625c9c0192409165e00c859696c700649684b2f80324b8a595c01921cd2c8e00c925c964300646c149138032244a562c01923ad091e00c8246956b00648e64a81803236aa539c0191fd1281600c911091bf0064881437580320dd206dc01901b5159e00c8566805b006401645fb80323ed2223c44707a60efc3c781390bf62f1456988df143a28ac11b8a0491bf04e447c85b31176237c0698bba8bf70efc1e985fa943b00645b7958f0f1e39f43a681bd21ad17ee09c85fb143a034c6d191cb0c5a10d49d1827b0352407c5da45fb977a195c31691ca888f111c1df878f0eba04e41e98e7d0bf62f145158a69846e287e32c862d1b2d17ee09c83bf07a61d743c784471cfa1bdc3be861b0bf628766d191cb0c5a286c76d92351449286e91a8bbe8c7b0bb451245fb9766472c31693a5203d111e1e983bf0272111c2fd875d0f1e472c3168649143618ac45d85ad0efa2edc3a0925a8bf704e45de8a23046e165696491ca888f0f4c09c80d100320efc09c8395037a563c48986f916de036c04c94c087d7047c1f543d3877e1e3c31e43bf87a62d5c22383bf0b29111e22383d30b29111e2fd813887a70f4c2234a058cb218b47ba43d38f1a04e41cd84351eea0f9c1e948eb825604944bc4605846652b22fdc78d1841111e2fd89a3088e23ac3028d5a920710d490847cf8c3624da302c4470272181451491bd15a210d49d187cf035226e409295ca8c0b22dc2fdcb5d179a111c51188eb177a46f456582371796221c2fd44478272034c2238629143e111c31489030272034c45b8a0511762ee2223c605088e268e5b188b716c9111e30288eb143a268c5ec8447178914161cd843520c9111e09c80d31776163c223850515a5268e3028139143a034c45b8bb914d2268c5684a698272034c282cc3f0eba0e542829171286a212c8e0460591d604e450e80d31766163c09c88bb0b5e120408f860501a1287609c80d31206287450fcba111f22eec28d84fb17ad287609c80d3116e2e7c5dc8c591346002c56884352849240e09c80d317322ecc2c78bdb179123ae3c8863d984204e21f5c3eb28d1111e2d7811f11d64dfc541422b87ca372a0d8c63b2a0e4f24308413982721e540d8822b0c3604e4223864914d1111e0d881390c7a168432494f71ac60fe6915943e8457006409c878f045606c41fc8ba7175e240c2238bab0c92563c459953f1ac61c0c1c48ba9217e2b54366877b05ce533a481cbaf16ae111c50e8903174a08dc55a49038c762a02223c78f175622cc22394f687f30fe409c878f045606c450f8a73158a168432488b31ac61c0c38b90bf0ef61de40c0890306f60c9495a927d0192438ca1f91bb0c29240e6b18903164247dc5eb4b219b46227a50dc48f172e3b6c50d4ac596ba2ef4561cf99144529ce50f8139036218ec30b8a699ac642fa50fc1b1143e168432494f7237650fa45ac8b5261d287e09c81b10c7b006431d85a10c79240e5418a7314fe29f424791808c7b18f44814139a5fe04e2471c6b90ba10ffe98283fe8cff046c30843bf974a2ff42f2823b135d04e611581b102720efc33f88e30c92186c5348a1f14eb1bfc7fc4a698c361d2c3069073088e2f5a471cb650e7e19245e288e3143f2a0c30d85a10c1a2f5c27a82e723bd238e5d7861b0b4224dc3068bd7035213d433d86ed0e061e2c20983fd0e8a16b42d7848111c523ae8ff923a91c7047c209843b11c6406c51548e38032029491d943529e607fa45ac1a9126d1cfe00c863b11ba24d41aa843d153519fe0d88649045619fc0d883bf0c3604e43b4873f0b4224dc3068bd5035213d481f870317e1111e38184468ecb1c0c838467f916e04e2223c4f5207d0efe1fc8139088e0efc5d644478272111c33f876517b228149fa4765836222dc5d088f9178a146c27a94f71f3228aa33fcb5516ca124c62c4447888e45745ec4447827222dc0d88ba111f2238c28d413983620d8c09c43998032190ca9f413987322e9c115813915962f349a589b50bfe002c15f83e50cfe441209ccb5d036208ac45a8bbd00322f345e583930eba1d945e3829d07ba0afc53d83d107aa16841af841322de2f2422388eb046e04e451148b583620e645d3822b179618ec5ae8bcd143e002c33f924a87332e9c11581b107322d7445a8dd117790e665e683991596) (ReplayFast.packedGroup 6 0x9440f86f906fe3cac5d98f33144606bc85482df07fa41dc193841324fa03b423043df87b60aa61ef82a9179a0a643c784350f0a1c0c5618bd687bf0aa45e68299004a27041ef8ad316622e943c78f2b16ca2f1451582370f1e228a1efc3ff05520f7c4dd42a98552124c1ff89a116ba368c4768b5e87db3cac06842a989260ffc4e0859f05520a64012859507da18f46d185ef1436406c209827b14fa0a2c1d5838d20c918f6012829907da03446d188ed14490fb63c786f91e5655447998da30c7a286c80d841304f62ed45cd94d10e060fb45e745ef959217bc5664595936622dc0688594916f1e3c79585958b2a2572154c4930b3e27041ff80251b320a644d985950551167e4e0849305321e3c5de859f01a229a451148a396ce406a3b3d2c90f0d167e14c878f004a1be479595511e66288c5d98b992036104c13d94d1178e2f2438195dc89270a64249859f16ba2ac458b838f1b462d7c13d841305da1be45b0928f14d917be962901a8b3f2e9c24983ff053200944da898d0bde25bc3c78f2b12ba174c2cf45ef92f223c43ef449387be124c4e0829907fe26844da859f9366165680d8da3082609ec4db449387fe270415483df804a0f7c81242a985320094154895c87ff0a64012849313820ffc2ca8b65178a167c2f78ad286fb0df40f2459f978a08cc3ad83950b321d5433b859f088a104c9e194d08b3f1e3c37c95511e662eec5d0859f17ad16561ff849313820a643b38b5b046a16523b3c9c109260a6411988b7092608cc4e082990f1e287c5de459f89f61bcc16f924e87ff124c3b38b310b3e124c4e08767178a2d9411981d502ea097c14c878f004a0a7454188a32b1e2cc40ea8bbb035e40a48f1811f011637841ee81d11fd239341ff47678926270414c876714422844ae38ab09443124c59494b11595284611988b78f1e11142098da304f61e1c9648bbe8ecf1d9c24989c1053222dc5ad8235173a196245bc2990f1e1d9c24989c1046611142098da304f61e1c5df862d205d1d9e24981d502ea270412f82990f1e00945ae823307ba37843b388a380d242d23b3cb2903aa2ecc0e881af1dad124e14c89c109261d9c5088a21113f1e3c8a94767804a0a643c78f2b0ece30fc3c78f2b0c4e166445b88a312ea2b4c6d1889e916f29b44ba8ab0913f1e3c7958627114625d45648aa904761964316889e9147454c53c476785321e3c5ae91531779124e4e08299004a0aa45158a230ed61b3451283bf8e1e358c15f956885531e3c3ad8627029e228c3be80d10dee31642cc85bf2a46352ca024299804a175c14c89b909260aa45ec8a290ece438c56842a985520a641df8767116e26ec56981230762421c4d745718ae21e12154c2a9053226e621583e317c10aa62498a23179a1d9c15449a3ab8e26d23b3c3db053117be091901d075a3d2c6f845e98b3229922cfd4b115a50a66012829916ba175c4d14299804a0a643b389b90bd217bc2cf85ff136608cc22284131ab21c0c5e08ac3a73e2b522cfc025137217a424985ef0b3d26e601285d9077e1d9c14c89c1158626e45e18bd92036571c3b5841315a250940054ac3916e2f423b3c9c1177a124c5614299804a175c14c45ff846e2ff22cfca21218e2ff214cc0250bb231244e083bf004a166414c90d90b3e17fc00582bf17a21b5c8728bc30ece2b422ffc3bf0ed626ec1198f0c8b3f124c1df80250b322ef42ff800b057e167c3b3cffd2036104c6b643bf89260efc511429987ce0f944e0849305321d9c1ee859f1c4a43d487294b11375439636b90e3ab8e26e22cfcbcd14460aa64da95c715950a662ff89a3092617fc1df876b17a101962df80650b3e16741548299005942fe32490bea1c30dac1bc80daa1b3124c01289c121af176412f425b819a035c12d50a58ca2036a841c3771f9541ce6f18e8106123a5a491c6511245352ea32946b03a5124e477849298b3053c31394f7116615646a54c4993462d725abc11f1c6d124e24985d7004916a621d85a8892727040128b5718b231242ec8492974b26bc3ef4493892618b48398ba525dd41ce36b89b9178608ec9648bc2989300942ec8bbd16ba26d411d92c917792e96a0e89ba96af2704012862718b2002c15f8c490b3241cc249908302860f942df848111ea0a0c16a82d901ea063c5ab83d5174a11dc6935083a1061b5c4dc89251785420e9778925137541ce0128b5d0bb22ef449289b498b32e9c62c4e37a4764d8c4694c5993821dac5b289bb124a2f125d3c5d900492e96a4682d9247601dc25b49af935e2b4a5abc38b068e0d243c54ae985b22ba416a4b5585b20b540258ae981ea02023b3c767166128760a795c89383174c01249af85162a0a123c24701b603c48df492b91d64c921e9c3890f260f4a223d58f12550f4e1ba8c2115d10096477802487070e0c71b43bf945622dc51441398c763e7a012c02516ae0f4c5d28139077e1e3c8a985e5135d0fae07780ac827304e41df8025174e2ebc6d1923517510096839844716ca009455883eb237a28421f5c3bf088e04e41e98b5d16ca0fac50e8b5487d73164366923516bd009622383d316ba0efc3c781390eba00945aa86f71cfa1df430d8b590b1e28444e085af07d62682012c48f16c219ec0124447888e41ce3ca83be804b16cc01286968033006493248c78032))) (q (ReplayFast.packedGroup 6 0x1b342f189eb2696574c9e2444d82c21b6c22685db0049113648481610db600942af81610dae178c2ea863d089a301c51c91391399113636b844d12a1157e2af81610db600922afc2bf0b46058436b84d11a4e2db42af8aff157e24944c3455f82c21b5c15f84d11a4e2db42ea855f139a301c4928b768abf05843b4873d15b63eca1d3d2eb0abe34ba0b0c76302c219b42cf8161074e177c4f28a4d057e1d8c2e9919308562e1c119860321790e9e2cf81610b46174c5838c0d074e279409390ab21d630a46b48b48874f0f9412783a68b3f167c36e80248cdb176c0054639aba22c0a2cfc5db02c104f609e802c85330e7ca50416b8c721834847850b120105860b581611872167c3688c35057e168c57c86890baa1d446008b6d2696276a0b0c16b053205843ae83932b92552408f8a81029e30348558c29109653da2d1d5c92a920afc2698a808497157c77e416185322c1c3b181610016178c4f2876300164d2c2ea8c0c82c323bc14c816b170e058449289e482c30afc1f283a7288240b412591011a4e15740b045958e361c6406d429982d60a641c9875d0da25724aa4811f1502053c2c58c0b0b4616bc2c78657184e18b430e884b0c19162e15f84d2853323bc14c44cf8eb64d9c8a543a7857e05bc7e3813f00ee069a14cc58b0da21d8c14c800b12222c0c26789e11ff6049c1d344cf8ec6178c00542998dba05ac15f8299099e16543368ab9134a1a2426893310e9e1d4438d84c701b61cc41ec87810ba11cc603e86890d161d443a7957d099a0afc0b8873101fa0b5a398c2831e1e36ec874954b16e119b6336892513011ba609d80188cdb1b7414c84cf057e1a2426893310e9e1c6c26380db00fa17bc20e82d68bdf0a0c7d945958dba178c14c458b8b2a1b443b183e50bde002c2c58b028bdf05ac1cd86dd057e0a64267939d274606f426680d129ea07044bf80db00fa1eb22cac6d10ec617bc0058b030fda162e4f0934b074f1754605416b8b160e9c61c859f0da230d42aa859502d5155621083e126a905ae57c86d1186a05ac1f28a432b8e276a0b5cb7f15f20afc2668a4307364d541ea841302d6276c12f8233024638c408590012352054a0b5c07f02d60b644bf926d152d0e9e1d38a4d0b1615543368b070b2b0f742ca466d8cda0f94ae389e48cdb4d54209842120362e1a1d3c58b0da219b452485ef07ba1b745118a011f66397c1d386e88cdb162c368873107ba0a742ca866c8e6323bc2c586d10e622c0c43c83e5103d21e63f6881fab8e27823f6c39b12051cc639883e51f322ae4ae389a48e63162c2f7c43526a916567f882a3053a1d741cd82bf07aa36a446d84bf23421b122c5c58b149a28345218a4b0dba1b445118a49099a0afc2ca8a150e620e4c1ee829d07aa27e46aa85ef05ce097c4b0823b1dfd1cc6500838f0dd328041d685e30baa28ca2cac58b149a1b444848a488b17162c2ca8c390da230d22cac7630b16002c2aa86d112221654581829d0cdb2a7c1ed9391170916567fd81230bc627822c5c2bf1212165461c8b87046e180c2c58b072b8e17644f2460387260f7447083d08b2b1b740128909057e13343018b3d16fe165457c839307ba0a741ea8a971aaa17bc61b825f13b608cc77f4595871e0eb42ca812307ca276a2cac38f0fbe0eb414181230b29180e301863d87ba0afc1c983d5099a18f416c81710dd1180e484866d0c060f943988f9915711cc67fd85d525f519b67cc8b1c8c07180c31ec4cf099a0afc03c807d173e0f441ea843b2329180e15f95d905b20d5c14193370fbe2ae2267c4cf0e3242422f7c07f028a17bc0b5802c8bdf0adc14a82d8828b0a8c0a2459f977a1b7461c459594be276a2c5ca4d181a46f45834555a5e6311212cc3ef04b1124e72c8bae87ff0294aeb43fd8dee4d0a159c3772a163ac212cc79d04b10aa690382fe84930e6c112840a827340ac1ec4025804a175c14c80250eb60aa412482b302720fa606883dfa032109c97583df1a5d092612483fd14560acc5418b31179a0a643c7802500d22e841f489af17ae0234173831087d309241598a8307fa28ac5d0808d13822f1459882a9004a0fa44dd90b5046a2eec0d781e087fb0ffc15442b3a10e0aa2124c2a905321e3c012875b0492109c159813907da4bac697927f07bf55bc91f4139a6fa109c3ad861f223a04e480c83df07a642847db81cf103a433a1efc4270f1e1914ab887890e621182159c2a904920a6421394fb004a1d6ca6e937d2b1e19b2124c3df05520a643c789c107fa10ac97590870aaa0ffc2c582490926192456382b3176d124e975864914ed092659282490925162e14c82a9085609ec6d18a2489272c9c4c6823510f10ff61ef82a905321e3c1fe842b25d634bc13d862d0e06421c2498c1d035e37243a28603080202242c592a1056a2f3c14588aa8b171d044498a7f14fa0bac95886cd25b2162c021869489270aa48438d2f0e060ffc4fa91f7144d0ffe14c8d2f08561e3c012875b0c4e1cc485343fd87be0aa4505829887bf2ca4154829907be2b2c1fe8a7b07fe288c4d18493176609263c792eb07c61fb432783750491124e0d7930f17910ffe1fe8a7b071e0a643c780250eb6189c3be86f717922e6417390a925ae06a4209827b178e1d7c454867d09ea13ec3a393fd17650ff61c782990f1e) (q (ReplayFast.packedGroup 6 0x4264a1f862d0c92195c571411b82c21d6434182bf276a5314a21868909a501de03b85d500ee058408d85e30bb6200c254849b173e17342f784cf02e20f3c4d28872899f173421a843b02c201dc08d84cf0bb6200c254849b173e1d644c184e50ee61bf434d86df207624b476344e58fc2139477749838236133c03b85e30b9a10ac21e843b0826194406d807d12d60d5c2218769134e1d7c9a58b728b9b058403b85db100612a424d8b9f13061d640b887e111921dcc3aa85cd0f0d260e0b080770236133c2ed88030952126c5cf89b707b21dcc3f089830f16197c777498380ee046c2ed8803090218b4324898290e70e9472f92f310e5260e3b4875f0cae307a401c07702c2133c08d85ef00f3144c4c18171078e0f3c401807905b1269e4d386d11351260e289843d08761a94aa786a90e9e1dcc36f865101b601f4945896b85ba0f1416b46df8f061b7c2e845138a2605c43f087730e7b171c3c345138a260a9c14b909b0ea23fe45cf93890ee6132c3c3847f0b3f1924a1145138d4a1aa43a88773136d133e03b83a79bc2563c31e84ce8237260c03bc1610b3e01dc2cc896b096212845cf8d8f119205c445985bd023a06a44f1859f02c201dc4b584ab0e7a046c25884a1173e363c34f85d9074e166446481710b7a04740d4869b0902174c6ed878b1f0610ec82683290116104c48685212246263c4928b18823701dc39e816112d612c42508b9f1b1e1a7c2cf85d9074e12ac2cc88c902e216f408e81a91166144c2dc811b13c718b4300411b8ba6376c40f878b1f06135c21e811b019a50ec9ed49b787b20aec2b8473d80ee05844b585b910c518063b486570e7a1804094496b80ee16649bd89e29167192430c92e887f3276c98088b280ef167c03b87912326449c1fc843b0b4646da03bc76300ee17da1d3c3e1074e10ac8c18dcd16a901de2f7896b00ee12042cf89e915d626da4f4c16f090205844f4877b0dfa23bc4f9846f13b626da4f9c3e5096a52dc02581a705b20b7415d8fe093d305bc1f287590d465264238948f00aa012c028842b087610d40d382dd03020ca47f048b78df622da4b5c7630bee563c6f0863d01b6058437a897908e21d8c2cf80770f1e4264a1f8fe90e721e0489080f707ca05bc0d38e2d2422047c14190b080ef167c03b802913d2167c03b80290b4a278c0b0875928861a740b8801b11de1bf43b989dd0ec627d42fb86530ca20f944b580db00f627ca03bc1610b3e277403b9193224e10ec8db49f9878e0b7203bc76313f201dc2fb49f982c21d6400f868528424fc440149f58f0e50fc3c1843b0dbd01de0b089b510060584352875113c623bc2cf89dd0dfa0f940b78b6d00ee0aec4f9c2dd1fc24de40d349e9a24e19044078eee93c705842f786a893bb1bd43c78de12b1e2a3c98b94c91fd21d4434288c90e72467c0b88eef0f02426a31ec43b0e2e53422cfc1610eb21a0ca2189dd0b323e242c5c63d272a162c2cf463d894218f24eec1610eb21a0ca2182bf276a5314269c4d3136a4e5493588ef0092157a4edc64923651b5636a86d127bd1b5656886d5161927360d4930e931b189c37d921b2a9e04ec4c649c98b4e18324e0c3e106ee019a4dfcadd056a13ec57a49b7936e1b4436e8bb511762ea24dbc9b7177222ec5d649b78daa304c45d8c2c936b0a9c14b802c93674d249ba82a7005926be2d093c0934b12a45b188c926e60a04068903a9347032c06c85868b3f1d64350877b0b3d18f634184b10c792636a4d87590d421d3c2cf498780fe0f9416e40cf819e57224c1d27902c10ef69ba83dd07260a947ee86a3077a1a1409e94b692a3285c119823713b916d62da8754928726f48e54903a4fa0c9a45bc6a9093e2e4a130c0cd01ae098243cd01528790fe621e86450f0d05861fc81610c7337842d1c57f1b2d0fe62d181610f1e22dc1fc8639143a3cac1f689870d9a2bec54c8967167d18e61fc898d02c20fe42d186cd180625e45f2894326b50fe61fc85d525e6168c43c8c0b07f2178c4f0934b0c72254243cc6cd07f205842d189790bc621e44818c1113d22fbc9a5848f056a4e6cae449038b461b340b0878f1346454c4e489bf1206260a4d1c6cd22a63ecc4e4869127e921e60b083f90bc6168c366897910f22dcc5c58b69134e123c47f85b30506049caa48aba87f321e42d180250db61b545c283f90bb224944f043f98b46009436d81610daa22dc3b18c0b004a25e45f490dd184e53dc32485a107f1260638194d0916f260445b898d8b46261e9798c3493034bcc45b88790b462e147cc8a4892f31bdc3f7896f9bc2418a481d5d511fd22de45b86db11c3175401248b78b461b3445b88e112061d741ee8911872623c46f7490395ce21cc4a848f1a02a510a470c3a510e6397a45bc6db0bc60092455c6170ef9228e21089e29127006c055487982c221e469783e1070a1e6c6de846290f3278c0b0481f8b3217423f6c8050aae16da0dfc2450c3a06fc96f47ad8b4227ca17cc02b05f116de2cd86190b6d0dd63cd83752aea036a398d449236256ea38cc25103f519b63ad859b0ea918f63ad85fb1ced10c62b484ce82a310c421980da827b054409e46038afe036a2d1c3bf02c1167e6dd85be8abf015c60244cf8afa036a226c59b099d058622681610ec6002c36686d70abe1754609455f8dae) (ReplayFast.packedGroup 6 0x4f4ac78903114e37847f483dd07260f4406d8149165e23845928ad100f656bc537435186a21732537ca6f0049238631c813c829304f459788e10726363c33b83db0ba657240a48903027a229c08f8b19165e2c945ad8b490d9e249461e4b5b971a367c5b54b49a6c22f9c5178b352bb62f8a597d58f07ba0a9437a8e2d0fde2b662e683c1887a036a09ec3dd201a240c09e91692baa23d209ec5d512062b641ee83931b1e19dc09e8b25004a002c9b08bf917e64c845fb413d854a1a14343813d078123d659488f52bce35dc62a8bf911fe306a594cc4b189a311c57393e4964b2fb46258b4b149e30ac57381af27ed2b9e5738c4a963b16642ea90ce91eb1a5c47a867918a12c664d58977138625a49cc89de962f4554895868c961b3f1481d8784960f437c02690ee960738ec71c49118eba244255fc479157d27762f189dc88671a5421943d188760aec1e84aff93aa48a4a7b4ad98c32175485f4a1995b2286411d8a46903b401c57d881c943326ac56c8a1895f7035417d915a95f32f5c5d084fb17752bd6046830e95e323a40bc8d2495df099433185270c192bae4f8926d135526864d0896895cf2d2c1738aa084c309847d44a77983229dc59c48f38d9623ca56ed5b306492b6e56d8add181d2b8e5ff81af147529be56d8a6f11ea314256ec489091a2fb256dc48b091a2f7a540c60f1502185256cc23504662e0a4f2c6cb13e126864ef823713550eee1dd86dd0db62792472c8e513412b4681185f6959b07c429e4acb985642ac607450b8f5a142c5ea4ac981ca00dc4204ac78aa64a2a562c1410bed2b0e0738864957f06142e84abb84ca160255cc02909712ac62318dbd08b91d8e6c387628a17142c06d43bb93e21b644f34397872e0eea554c6250a791abe55486af0d623e32554cf3f0d5a3d1a54fc055097119d633a912e95331494a424a9781be03946fa4a818a4a240253fc0cb01aa097218ac31517f529f62a791e094f7032c0c04a79806600c400143bb827a0eea0d8c617036129de1738a9294db0d2438e4a69891a29862d687410d25295e30e8d9a949b23245cf8d8e8cff11044298e888033065425586250df651cc86f804f003256c487741cd8f42185c526863b11ba19fc2ac850f036200a40e64a4d886a463a254c6f90951292e46988f714930d0c0c04a4393b624dc28481c3005912a61bd82bf09520caa51cc4810a4128ce30b911c945318740e29500944f065425595b105560062512c35722e5090e37e958f0b6a2dbc51182ab05361d64489824301b62bbc04c8685284207e420383269447244cab580da94431b7ca4c4a1f8956016250dc4812669285e3148862942b09d40e281ec94233fbc8e54a0d829a04ec464487995fa234a0aac87902a90ff63c783fc94171e3c5fa49fd8ca64292495d5e109ba3682475c8eb125627f2446c88d158928063c78f2a92c312acaa7443392c2450c6fd8b7e849310cc12449f58c3a48724f9c0fb204109d6014827482371a1408d459d8b3a295a4f4c19703e616ec0ab49e380b649524eec3931bdd26fe06a90468c63084431849a98912146a432c03710c9269e0749612867f0cfc69b49a591ee4ce4a1a498d8c5a1d924b0ca1512c208ec52147ed803e028c02a90de8b6f0cac194836b060105762db850f01ae05743f644bb80aa12ea4c1c5a114c9236e0b888da886f10dc06d492d88722ab43c3490380ee1daa459c2550c4650bca44428185720a02439c62703f5200e03582d8837f03240df47eb863a4902140c2f505011d8ea5e8460838f2e8c0e3425986ee0962252c4a51c4d1cb60e0802c8dbf027c3ff46d583921b44308875315591b460e486128d3b44cc16b469b8df2240c83b46898872071e014801b1b562e5417981c701b519ce2be84468c031e3c064842f048a201c23082250e5a3aea2f7c6ed0dde13ec1738b1a8bd34afc98b45cd8f1e51ac61094d08b6b10e4af541cb83964e0a2d1d20d044605741dd411d83822f6c0ff840f03f6047404c867308a21fac597459f895626322c5c6f92279144e481832489cb1c0c90b44d381da0c9a267c6ff1e65132e341938a897f1d6c2f444a9922e0b5a24dc0f124f90f3e2cc86190c1a184c336864b2bc50f2e2098be0877b055c00142a7897e1b0a14bc7590d3e16d20b0cab508b5046e24f938880f3013c029820080ef01dc2ea811b02c201dc03c83ce8237058403b80790b321bd43c78de12b1e18f4a4b8fe929364dd406d8b9f005a1ce42be817113ba22cc6ed85bd0c5a04740d4860080f316643ac86831f12510c2c5407780ee05843ac811b077a01e415282970daa0a9c34f944316c50a9e1de811b02c201dc03c82a50daa0a5c153851309361d640b883cb005a2324a10449b82c20ef408d807700f20a9436a851308760a5c15387590952126c3b9869d28863b1c0168753099611fc2cf86de893712a40b083bd023601dc03c82a50daa144c21a843b05421f8435085a50cee126c27a84cf0c92276c3ba86de899f0ad44df86d115b213ec57844a982c20ef408d807700f20a9436a8513087a10ec2b0449b856a1bcc9798a6080f305848b48077077a058424d811b0bb601e424087690ebe4fd4573449b877a046c0b083cf80ee45a436a43bd8236058403b87630dea1e3c6f0958f0c7a25e42d180db0afa27741de84710902)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbcc1934b9d87c248da5c9c07b161e2c0e1c78a51075a2e94464c1230bb227b2286ce690ddd0d7603d8b0e828701447ea84ef0a6620bc82f8135028612cc464955685c3182c286423f8f8e150c04480e11b02031411f828505c20d741864a9188d2146442c8a9101212bc62de947c8d672e4c58440a795e22e745814015803a54e2002c5490d6640cc0538015000a566c2614c4591924e22318c5fd0c6128c6518825101b52f669f98bd898731d643c993aa986f120c21a93a3273a034c0e093f317b20bd40684c35854203425ecc6fb1192313c5ed4a6da5fe240c5ec4661884e1bf43c28f9f0ae229b4065834f08c20c9ca78866082c30f840b04c2d824608d481445a98c861e842d480da98530aac14d802c984f29e40374c1f8ea2428ca474c1d81da49f2609c0610112150483d4c11840207f4086951c8223015c08840799822188c3cc8dcf181a19c403c4c1181a2427a5f7cbef09b613846b34c0d84e201ec15649a5a5e24acc240828313492a2647f8283299a41dc3818a8898171d342074c078dd61c9a479c70511e53016866929298071e745f04c01a65a0c325f0c75917c1199e4bb82e7133d0c86a9d83210ccd2ff626f86e297f700cc8e944038806495a501c7db1056151c5018d4e97eb14949e34bef9e26137c6b24bbd84022ef40ff4ab980362ae25f4d43b1f512f9657d81cf200d2f8637d8fba97ab0e7c80b4bd186ee0a844694bcfab0625da545cf811eba395c5458eec979b21443644bc99e7e151c7a14bc385820c9a5dfcbbf178505260a4938c978f186c291929297871bf42db4bc1a6e600b415588b6977f1bf4343829b0d4d144e3a78e8d0bf5134e2698512977b086407c4bb985be4f925dbcc4b0d2a4b525dac7570f1a3f222d2c39f0b492ece56f8b35150e4c3c5fb40ad815a25da5d6d3bb185d02b64e18157226202b493a896893030e3c173928f0dde104c4c04b4d8dea4dd4a4e811b0059058631e838508560584975476f8ede1dcc96e93490d061d5c15f8b4d207211b44da46a38d421a8c02b8ec69753127c2578b9e974f294c0958c18974b30540958a5097472a4c09589fa973b000c71d830b1c892e6e1cf94a685e305cc10f82f0973313142ce4a6f864e0cac1388a6e972b0e7c0858fb897272c543658b0e971741bca20445f8eea117a5c3d20715b92aa68778aa8970b18a40ff4b7f80a60ab21fdc30507f520ee1ce883a96ef0e6c53242bb85b20b7415d838b1fc255da2d2c5a522752dce17a802285330afc14c84cd12fe297a453c7a1114d2dc63a68fc88ec70294314923b0ec607f25b6c1c1081d2da6139802c8dd30a4c14f86e912fd2d9e2cd864d29552d8e1c1846084971e4c21381bd15ae3e7c125878488c70ddc2314763821a51f22bad0cb28fa437a1ccc2550f3a15d41cc85630ec52b167fd8dc51219114622881ec91272b1444981d296c30a2c1864b5f8052073a5aec4131da5244648885b696b70afc34649598bc625625a4c3ef06ee4b1a52fc2bf14bd0a063458280965f01ec8a547b189b61ec234dc37f0d350a061d0828092a310fc4a8441983aa106250ac61d14292ca69ff82b4964b1e6c1f649c99756272258cc4ef0d392b6631e8ad8845710d476d822a922301344884aff87364192231c3e3049a118a506c74f141a552a565c7930ae129366e69440916712c42508a4c9127224c4594ac584aa188c96f4abf82de069a0aec15d00b129be210906e9167095431188b328d9287e3c991a2823b2e5c31385fb005a16f408e4a1d845e022c03949dd8c923e7a07ac0f506550576262815c909b21348c4497386163822495c1910ba1244656e880b01960c0209cc139081523e63cc88aa91eb0324a1348e3813241f2470d12b0b4d236e59a84fb16751c3e06a843d0ae11b0638786c0914f198c54d843b126920764ec84fb13851fae3a788e30f151ea62a985510f111a565f68c2b09f6312a2e6cb6b171e13ec5be45a784e6469a2d1c2e7251e4b0c37743dd809e1faa1eac6f914450f463a890408033287c00c43b99876293c11b8b88856f03f42c142a39812123c5f3407b80f60e4c3ae83dd057e0f5495488da852b1234732414b8c5247020a2c6d914d1044602885b680f7229c03d40cf8196162203dc07b07ba0a8a03dc90300f605141fe82b70eba0f741c983d12b9245a4aa4811f02960a0c14a8aff019e3b1c08891a10cee131c56586950ac2002a15bca1d028b01ec0a283dd07260f444b7429d909614f20a2c29d07ba240c3ae85a307261ea40a282b722d23b1c33b8b290772178c141800b0d29168e1ee91690b462442116c0db13fa10f411645a3920645a41c985d50ba655246c7800b050619dc34a8a4f13ce44e461d43979f1624ac7c2439586ae4762152cfd505ad01ee1ee807b05470e54919897280f70a741ee900d00f505268f7871c80f701ec1ee890307260f448b48a1d2a920a0c47a814902ab3784218414980f6052450e8ac4829301ec3ae95c522d218e4380407b87ba01ec7f882a3052a05242d382a528d20e543ae83970eaa19240aa8abf0d190e5e0a483dd00f63fc41518295072a1d7430c83971096276a0a4c3dd00f651a41ca92331fe20a5440e413d95b623e203dc29d07ba04f43c7958f00f619242d087870b4656ec941847d1ff901ee3ae813d07ba2cbc0a488f113ba) (ReplayFast.packedGroup 6 0xf742c185810a9a154c8c58f411e8e3d1479a86ad1ffd0f7642f8ae907ba0b62574c8331df21f340f88e3f10be35ec6e98f3f09da3cf42338f4509b205e474585c7179207a47708a91043600cc04281031e6a039c4f190d323a20cb46c186ae954720cc42bc6711df11f364198ef902ea24f442b885f1af6016c4178f3d10663be40ba82030432087c10e821b1dc23d0c79d8e8b010a05e471f831f102e3cd428b852901ce0ccc7a084690a861f3442c485f82ea217a548c2110b8e3d0a372c0770dc9042602681f102120f6c801493996420b6a475c10b15e120ce49c8d7b10663a2c0bb88091c7d20ce7a2817511d6088449c8d7b127a01dc2e484f10b8e3cfc79e8bc909b645dc279883324e24bb441f8f21083a1a4435786e291d724e46bd8175152213cc71f893d09e208bc938891700f607e47a28f210b8e3cf434880410b923cfc5e4846709b645dc4758ec489e313c40258ae9059a4bb2548c10b02ea24e46bd8047127a01eca8e85d5010124e6117806b1a3a172449c4a6f80f6055a49cc06b045e24e45e48f3f02fa38fc68e810b01ca05d403d8af11e7a4b3c01b91cf22ed29665488f4082b301ec0ac4a5188ce35bc2604a3383ba41444294a259e7a288e2708f4493db35ec79f895189be3d1249ec0fd290124e62e38d1c919317147a14897880a3cc2444c20b040e3d0c422c5c71d15200664b877c8a731d5c3c68e7c895f29bc22e44a3965a07fa24fc11b136a22da115c2a112c221145f0822b1a6617da115c6fd0542553c3ac877d0a724dcc2db84af023601cc115439582f22132121ce61162901ce03983ff2476043415088b680e701cc12180a50c521bf41509373178216dc09a913e8487127c3428a4480e719c450b8bd1287601cc08d824280e703ec039424397822f44a1d851517a227cca0f4073a86a128c2c4402191de2e340398b4f004229444008c15048630f411b807b112e2c3a1bec23708920e54788424384860df437e8759100230540398b4f035a28cc5f98c2f127231421bec02110023054623837d00f62c3c5d28daf091a22242b68bd2912f406c6bc8849882606a4907437d91de2e34010837d14a120060108a5111de2e347cc85d318790fb60d1825e86fb3e6461e4243804229441218c1500f62c3c5d28fc31cb1090e4778b8d1546090c1af8c5300f62c3c0108a5110020fb42b985d912a20df21f6caa300f62c3c4778b8d04860d7c62983ed188e525c37a93751002526c0108a5117e602bc0468003026e079411989ec900300844648a5087db01ec587802114a24c2446483b0848723bc5c6802114a2112411b8233187a17ac4f6402180e62d3c01088ef171a090c6298aa306be2004623807b161e4c245b0844306bb0b7c209934c804301ec5878073169e00845f9884918a2148428d808b09f60fb46178c1513ea047c6d7423b89ea146a010c07b161e00841ae8c14804331444008c470cf623bc1218021187a2e344d2865d001608ec2f689ec909320046238bf31112122c2ea8bd280cb189c0a780649003008444b8bf3109201cc5a780d110020b7c628893d01a630ba49ec4fb277645043794897909201cc61b8b4e909301cc5a78021186920064778849171a489c400484980e62d3c01080d10dfa2892400c073247a2d3a1f6c073169e13d427d8a59185d0d764778073169e2e345c9926708262bfc4f64243804201cc5a7807b0f1e2c3c1f68c1506ba311c3ac86f5275a38ac5f98c2f01a243749338bd313da271409a824286bb01cc5a7835d037a00843c783ed182a314406886f915ae39fc066843114462f4c1418e1c86bb00840398b4f0f1e0fb460a874d1cfa222449e88bb185d00861ae92b711de2e343118073169e2d5c61781c50042314c9368aa3088a08bc424863b10d500865ab8c2f0c4601cc5a788ef171a20040108aa3188e0a2c222822f112e4c0a5abcb5717e62eb46238c5118b313ec6ba4bad91de2e3431187590042314c9368aa30dfa57125abc8ef171a2d5c629926d15462e4e2228443045e0d5c91d93af11a52d5e0398b4f100230fa38ac62305772eb4222407397260aec03d8b0f071e23bc5c680730fbe0eb41418b5680e723bc5c682bb00f62c3c3ef828300e611142219163045e0d5c16f8ac50ef60c92039c41323261c544d1807281af104c3c387850c5a1c0c32d84410e4d01ce38a8c5317e60aec628807b161e0e3c1d6811f0826035c3ef82830ae21dcc3ba870f01b6349c03981fb011606a428e90a90dd60b7c62c4d27987a104c117865b0c5a154c3c5470f8eea1dcc04c959525c1035e06a80d70e1e1c743ba94390f151c5615d807b161e23bc5c6863d0fbe0a0c692841329a21c546f083d49a4b1f7c141844322c60d5c16f950898b30aec03d8b0f16071f7c141929106490aee03d8b0f0576311c98487de8577316415d8aa311de2e346298981a56e49b215dcaa300f62c3c1c788ef171a30f469287df075a0a0c08f898118a62c0c936888708264e4c117823b0e0627b43c283e50eea01cc07582ba930301ec587946f13023142692caa31a4a314c62ccaa300f631645874d2591de30f403d8b0f171a49b43ef84130506221c11d89ed257222da62ccc51189f1f7c141946f130319dc4c04bad845e2b12400c6f9100215e42b98c1517a62fcc244851b09ea31448468bac9893)) (q (ReplayFast.packedGroup 6 0x90419687f31f6a41841108d511d15060e01e8e3f0072020c2a380610caa0024081821103b619c477c80e11b2636b48a887f106060cb43f381b7222e17e41fa82e31f9e0be47984159927a29cc7a1803d1c7e00246de85531df22c44074820b1dc2075c2fe82412a4a413a0a1d4ed1d15043e2fe87c8814301ec0a9405584463cea01ec03d00aa177c2e98a6e80ab028479e80551bfe07c477c81eb1dc2081401e81d50caa00244048d7b01ca043a050c0551bfe07c477c81eb1dc2081402681d5007a24f429981b90142050c6bd40a18caa002466880e504821fcc3fa87b901423c84aad8f351ae60992050d05f0a663344ab9831906423cd47988bc9212501560c18ef902b235ec06f80a11e7a015401e862303aa1954004893d19a216f427686630cde09947a18531041606e425982411e7e1a3c6e787f30b0a3d1403b88470aa61abc5fe41b98c46138c2a7898510c616120c1c671007905660508f3d127a06e2063cf47066a3cd2050c0a101be0b62050c03d01423a2c40481d50caa00246bd86711df2031c4ff40a1807a075432a8009127a171c7a180a11af619c477c820b021f0904063c7970fe5028628185e702b100f6087800909b202840ea80c70a2e07dc2948dff03063cf401e81f305b320246bd41f3a0f2037c8c840c79e8a07dc2a6893d0b0e031c6ff80a103aa060c79e810f09b200242738f3f08ce20246bd907910aa1ed4181882b248a3d1c3998f3506160c1c79080791e61031e38f80a103ee15340c18f3d021e33440268d5d2a9a07c40f58d8d06063be43be918b1dc208147a2872f1e6a02147a380e9066a43243d881f2814307dc49e80a10a52202a050c10f0142031c6bd807f14dd031e08784d91bfe002483c87b50fb60b64085810d018d0b66050880300f624a20fbcf4103063cf408780091012139c6bd8f3f0a82476a0c1c4ed021d0566085804703060562063c0c71d15043e16c80a103ee3be40cb810f1e7a24f42818d7b006e334424a8f3f063e1ed4415917729d214fc5e48f410b06079c5fa431f80120c7a24ac54f15a2162216cc93d0a0612520fbc93d0a0635ec0878f3d144600240fb87cd07b6201c2f282d8900f23944ae47cd83ee0b6405085e502ad140e0cd94c283ef08bc16c893d101235ec07287cd1dc2140c0fb88290f6a20dc4038fe30b02162482e8f430a9e3d0479f85172949201e4038ed89053043c79e88091af600242ad4503821e3cf44048d7b006e075400485028f9b043c79e88091af600dc0ea800903d6140e6ff850301221f143cbc7b90ab743047a24503927a145c28c8a5d230e3ed47a042d9821e3cf405080090bee3f9c0cd81851df235ec74580e5006e0b6405085f7033612566bd810f14490c065e4917685b301bc3da87db2129043e49e81b9021e1e5a0dcc19b09e1043e0878f3f001235ec29985231bfe3d040adc9510929043e02a80a119a244dc23684b50a2e20a477082d902b6009c07f810f02163a2c0dc86831de906e6106846d001248ac26b855b228a3d0406c853f1e86416c2fe87dd0fce20e40dc850307ea0c04966415b80f6056a16cc0a100aa44dc66887cd05b21a7ca1e42d9927a04d4a6182d88f9b028402a87cd226d20a60508055226e04343e6c46d096a1bec4d9919e8d9b1b34ac289e68d9b1b344f240a1927a02842ea87978b02563c2c1452fa9d23cfa0f9cf3f09d235ea0b1c30b1099031e82d8ee08143028428b85ab001220242de8d7b1e7a00dc2ec816303e63cfc96780c710521efc18fd07900de37fc073831f1e6907ce273854f00d23ea20b1cf3d101235ec0b18ef88143145c050819703e512562358541262a41e2050c517014207ce77c85ab101216f46bd8f3d02c7288c0728037001201bc3da87b70fb61fdc06384951e7e004c2e481631d1502862ea86250b7a02820f3c9f30f363f92050d5e10ee63344050932f1f5102862a68acd1fed00260048dff014235ec4198ef902ea24f40f3906903e6136427384ed1e7e2f245288f3c83e702846bd88331df224f40ba867103ce097410d8e8b02f238fc12f8cd114ba482c1ed86f713d2441a0f3c1d510663be433880091bfe02846bd803101be05d4668852f03ce07cc77087971e7a4cbc3e684d909ce41d47a282db1e7e1ed43db846710561f0c92280911e8e145c56347cd801237fc0508d7b0062037c49e8fe30b123d0c2a68a588f2f01ec33884ed0b7a241c6908fe715a21bec7648be88a5f20cc77c8671014235ec6688e3f02f23a2c691879709da1f348908fa90a5e1bdc88347cd814235ec0048dff0062037c2a7854d1e7e3d044a888408f2f20cc77c80a11af638fc0bc8e8b0436348c0048dff02ea24f46688f3d07ba136427390751e8a0b6c79f87b5083a0e0c233882b0d5e14fc26143dd8ce20fc481183dd0b02044c5c240a1801220cc77c8175127a33447ea84f3101219c47f59271003602841ee83f19a8a17da1eec67120462fa47f18589241616043cb854d0c5207fc73e944903a50286338825d04be297490583f1108500264198ef90f9a0f7405080091fd635ea004c3dd0a523d0429b851710663be43e681e91dc207c471f810303ea075466881791d16348c54885c729ca11647a18f3b1e6a150c2fe833301ce00221eecaa310663be43e681f11c7e07d449e8cd110be35ec0198dd31e7e) (q (ReplayFast.packedGroup 6 0x20bc0fa8fd309da19c4997858080df3f4c6bd4045817e082c02a8f41007a38fc00480c71e7a010405a804509b213cc2738d7b1e7e039403787b9182501160638f3d017e01547a0803d1c7e01146ff851911fa1f143e190610306050c79f4045816a031c05f820b00aa3d0401e8e3f008a3cfc05e8c13036e41840ac92ce808b02d402a8f41018e3cf4234803d1c7e010405f854304160224004893d0a9e17240a18e8b1fe6017408080c50f56243c0728f351af6076c0228373066d06de05a80bf041601547a080bd2092304a054c54f036e457c2c29215015106de29b82c52441060e05a80551e8202fc2a1820b0112018405e90b882b321840c140bd818e3cf402a8f41017e150c01e8e3f001203840728dff1af621847458f450202136c16c40b5816a00f471f80c71e7a010402a8f41001202f474581591af6172479f92cf0451056627980bd1d1602fc3168055007a38fc0ac81031dc2088411f9037289246c20acc0bd1d16056479a832d018e3cf402a8f41007a38fc0db8f4706823cec11388511e7e21846ff85191e8a23f48ea8abc836f01547a080bf0a8600f471f841d12a6088432a8ee103ae18c20acc93d06660cd479d911b1e8d02f605e832d00aa3d040638f3d08d200f471f8041017e082c04480090202214c8b081b71af606e46ff81db1e6a0cbc0ac8f3105aa0c6403c87b283b7099c1668f2104d63cc418b82fa82b301547a0893d06660cbc19a8f3b1e623d1c0ac85530caa46720dbcff30f7606da063c03d1c7e084474588531fe61eec06391f31af5031e1088e8b007a38fc42990610fe6081c00482e1016a27fc32a81db09b201547a0893d037237fc299905f0b02160c1bd8553018d0b8605f82111d1600f471f810103b6136402a8f410a86082c044800919a2494448780e101ca3cd46ff8d7b008a14cc82f8d7306f62aea11fc93d065a036c2a98f4706820cec44b8f3a8423076cb018d7b1e8a137c2e48f3e83b7084477081db044208fcb018d7a847f01547a080bf007a38fc004893d00b600cc072806f0f6a20ac275832d01b6153c29741db807a38fc0048e8b03b62d1c6bd41db84223b8427680551e8224f40258fd503b637fc417853303de17648848a0710c61602108c0bf00aa3d0401e8e3f0bfa27dc8278d7b0fd23f54830818f0305081e01e8e3f03aa07744178dfe83e735f44d38810817f02fc7a185c51e7e07cc79e84db1e8907ce7a1855103e6198c49e8583017e01547a085c51e7e14cc6ff8207042213c2103c9511af502fe7a185c51e7e01547a0803d017e38fa0f9c5c51e7e01547a0803d1c7e136405fc5c729d20c7c745405580aa0b8c4644055847e37fc1708ef9007a38fc0ee854d040e3cf4020800900aa145c05f8d7b259e07ca171c2e11df2082c11f8dff007a38fc2a680e1001224f427385c902863a2c3ee8a330f8619541718582847f14a411f431f9fea214a11fc2e11df224f4668854d00aa11d42738fdf2b3e08fc8af42e1807a38fc1038f3d008224f466882e11bfe153429486711ba6447c2c38f3f09b213cc7a283211e8e0c7c55e43218a521534397872b29e249bc287431f9af60024acd43018bf21452170c207007a0b840d0854d0ce213cc7d4911f05f34cd456842e18116081c79e80091af6037c17085c51e86050c7f987bb0ab50b866bd82071e7a00f471f80091e7e4b3c61387b510561f6c8bb80c11792354442242d99a9e1f9441a9176847f4c6447c4229ab4201ba108c18f03b5050e01e8e3f001217240a1420789da490c2a6852300aa447c77c42058d5e3d120fbc083007a38fc004893d020208549288d51065a1f7472e87c311fa3be20edce8b0373081c01e8e3f020201740ee80e100720224004893d10a628cc3ee90611fe619543e187d70fe623f4098812f0a2e14642d58f3d009613bc25a944508ca3d0c11f87aa817f13cc01e8e3f127a14a41718dff0f8a1f1c3e1808301c207743ec90610fea08142c481b91dc202fc2e481828373038401e8e3f03ba081427980090c6616ac82d8e8b031e2b4205fc03d1c7e02fc2e3818390a63a2a05fcf3f00c200f471f8009127a3d0c5e4820b217235441968e8b04423ed202acf3f0a9a24f4668818300aa35ec27994e10b0a160c7a181b91bfe011405580bf10b501560c18f3f007a38fc03580e5036e1ed43dd882b0fea01540ea81dd1bfe537c417860b1e7a4b3c18040558a9a002449e81f71e7a08142c38f45157a3d1c399888904223cd47da81db00a9081600486550cc609041058f4283ef1534004893d08de13b417085831e86195446b41b7807a47cc71f41839e7e08bc01e8e3f00123b8408181d7040a060c6bd803301ca08a43f987f10f721f9c03781b703ee4b3a114c22f1e7e060c6bd80e5007a38fc0198ee1040a075c2a68009127a090432a858309b213b40378f3d0f6a1ee441587db05b2416c8bb8e8b04522f220c1cee10a9a00f449e84f329c2160c7a1866b030637fc02281fb01510b8e01e8e3f0a2e14a447e8dfe85b324f47da854d007a38fc3f4911705b23cd4595834718e50b6601e8e3f020608143f481b70bf224f47da82111e8e0b648028f3e85b3081404280610a920372108c00906920d5479a81db1e7507de2fc8fd083b703a487c41b98caa215c041854700c200f471f8009127a082c07081dd22a2) (ReplayFast.packedGroup 6 0xa2c99d43bd9abe42ca1a2d1f725864a3a076c37724fe10841f0834508ba116c758879d03d203b410c8bdd04b90dce5c88c431f3229521a3c3f104bd091e3388be8839b240c5a285e1039a091c5a2807b1f662aaa19bc78f09ae42643429316848f01ec55581cd048e02542f290e9132907360e68b2705060d1c5a183370dba1b4c5a28b3f1a6a4d221a3c283039a2a1459f879525e62d1219bc28316860cdc59f81cd12064d2469a8b44866f4c845a0432f8c4a289a123c5d712062d120e6cb3d039a2d1489a8b26839b2c9c59e879516861b642eb8a69012906c6903832880df1cfc0e688a700de0cbc46e871b0c761e443c386430362088c123432f80de237438d87a11536174c2ef807b0643432c480908c80df0c842b9856300de1c7446e432191ba154c0d8863b0f221e1c03788dd0446180c38e431f98e20be668984dd1a150bde06f925f24a50b964bb8a67024e2a4a171c0772afd0b860f4888c85b33c6c78b84dd1ad50b563828c41124a2e3a166d4af14810b160598a10857b240c97f898884e3166c307805926ce44b211fca570b1508a63c88d32844f34ac8f142158d521a8434289b4842308442a1854b1f4d08467d185451f55083640e89ee840f01ec56942058dea1d6413241f79e3a11047ca4139873604e20ebc8db16a1072e0298152836f270ca938968830f109423041839f023bb47868f5d1ede4a1c70640b38306059c00e839b200e075c0b3801d0166060c1cd8afb0c361e640db80d10dee14f439b90630f66013c4a4936a82cf06dc0c180b30f3203440c38166836f072c24e84ad172e472c5568183036e00b483182f726d5072e0e5861b03ee1b549b590628397060c0db8b4d040a15bc5e384b9080e11cc0e542058896007402b804b118107de0c18509030e472c00e8b0b272d072e059877113a906de01381ca830f02cc3b88183239616842848b0b172e2bca059c1830dee061c059861b038a1df43a690088167472c10281870306186c37b929703ee02cc58581b704e236e2102c18303ee061c30d86f7252e02cc22686f70ade4d64844853c83ef186c6e741f5830a23aa0f5c5c72359061e0f5861b030e0dcc36a9062830f060c37b818703ea186c0f5873903ee0814831835305aa0b5c3d9853d07ca0a92102c1c908221b420fbc5770c3629cc1aa86110392418a0fac1c51816520a0f5c1870c361bdc8e5860b036f302c3be4187830e06dc0ebc60b239506de0c181870c361bdc28481b71b720bdc3259062836f4a1454041878dee186c3be874b0c36183436885650aee2cac46386f70e71060e0db86f70c36060c3be86d52396061c1bd874d0dee0c9c204809d037329cc39c418383721dc40db861b03061b540eb809d26d6036a0edc5d91731075e0db861b236906e60db861b0ee2060c36a809d05e646d406d41b7a3961bdc30d860b0a0e06dc0dc877c836f1d3455681b7081506e61bd81b90a121bdc4bf832b2a1a028c17a802c8373472c28485070c16009c00d83a31c9e2ab40dbc40f0aee2c8a0c3c2f320c5060e30d86d50dee462c624906282b7253c2074159a2620ef20a1c0eb1821043e48b8c1081c708f432e40c785e6108c20640c58826370a05ec04d021a07ac0a940b58c52029425188f6816700ac00f82ac815356ac3594095812a1e34699809592063022037c63b11ba0d5449a40558f2634c2022d14720e900f606583492b4d002600484e700dd002604a8d7b008a3cf451180551e8600f471f80951af600cc0378009057a050a02ac5c500dd011604a8d7b00de011477c80551e8200f471f893d19a2153c0598e8b015237fc06f85c51ba63d0c28b8543042a050c0fb87dd1dc21f9c08740a98a66014405440b380de3f6c2a7803d1c7e02546bd8033008a3be402a8f410112002449e821b0b9e443c7a1832d0a8602cc79d8217147e107479a80e7218502ce037854f012a011449c8ef8812b01bc0228ef9007a13a433881a11fa6374c17c8fcc80df011477c803d127a334403780950166061c7ea84f310c20f72059cf3f1af6254401e8e3f006601547a08f3f0012568a04ac0451df219c40228ef900de086c49e818b04b901be059806f007a38fc745810100aa3d0479f846b0a8201840228ef9011202d4a7480bd0fba20e43e18f4f0a0217e40628f430bfa3b8406381d503d237fc01c809101c602543d18f350606099c17293cb1e61031e0228ef9043213640e7801b2491031679f80551e823a2c03780bd0fba20e47a785f90fc620843e187e7008a3be449e821f018e231c7988159018a1e0479d815b1dc2073c9b2916682b70ce421f820d07ee106a0acc1d502b60564770415b83aa011477c803d1c7e07a45f88dff1e6a00e4071809082b3011477c821f127a231c798803d1c7e04048bf87811e75031e79f80551e8211ac2a08e8b016a081426440c5808a3be410f893d230902fe202906e817b01547a08f3f1d1602d42358541099200f471f8101001224f46a795971e863cec5398204816b00f471f800910623fccad240b39d163cfc02a8f41007a38fc0048d7b006627b405994e880df00f471f8e8b00aa3d0479f8541001201bc79e85191bfe02d46bd92cf008245dc059c831106a3fcc3df80b31aa102d602287d11df101be79f80451df202d46ff806f00aa3d04004815a816b145c0228ef919a2)))) (q (q (ReplayFast.packedGroup 6 0xf3c4e4821d8132511210cc1db073a0e7c016846d012e16641388873105e03520ddcb89187624949b440d58ba6076c2de80d50b3a2e7a06ac5b90baa17642eb80970b7a08041ce839b01aa06ec0f381f186f60a6a0f3c5d50b0106ee141809707260e343b98b9d1206066c32e81ba81ab03542db41db873a0e6c2e98057094e014408880d5a06214c204bc1db07360e7406a80a30bae17642ea85d30df204443ff804d012e027c1a38a7f215a1a6a0edc39b073a035405185d501f1028e2cc86ff01461f4c02985b681f3174c2c040d58ba6035447780f90df21764267942881f323bc06a91a321ad03562e98b9f0eea1dcc1cd83930eb6176406a845901f2076c53f90ad09a503e63ba87730eb60354a7284590f36175c21f85d903ce0e6c0ea85d504a203e42ce947303e20f5c4e58327104a37040058a8a83e30f3497640f98eb61dd43b980d508b217543cd839b0b3207c4193818101b23ea206ac5d903ce1dcc1cd825f0432087c0f880f901aa05cc10e90ad17860f5a10fc7750bb2097c0f38773073616642ce8477052e0bc441280f984c603e406582d484331dd41ce85d904be1dcc1cd85990eb608620f3c7750ee60e7c1ce839b0b321d6c22b802d0bb2079c12f82198b6e292c40b821908ee0a5a0f3c45707861dd43b9839b0b321d6c2ec825f03ce0b442ce84770ba20a5c165821f104a0c9c53d826285a316f41cd84570bb2097c0f885d50ee650d4165829ba0860c9a0f3c5d90baa0f0c2cc847503ce174214bd43728364f42138c39f07360b44a0d81d281eb245c07a808083770eac20241698b3248ec0b481bb20d9083e5dd84ef15a62cc45e28c2d1455075e3ef82bc833728644d04137826e16f4537419787c22e520b2c3bb09dd04de0138029026e178c8058ab903ae05940ba810d02e20f947408edd032e066c7798d7101ca44a4018882f1bf9075e00d802703ad05961f28171004e00a409b8175021a03fc2f181970336402c28b820f1a9a35846ab81650fba1f0c835882f1a59083e28b810d02e203fc01a882f152e01b43da87b70fb61f0c0b28e731cd641ac6f141d78eb22ea434f8ec68307192403d93670bb2124c13840a780fa1e3cac78de10dea38bc7f483370e72029c98b8a8f042a1d440b883a72135029e284878f2b1e37847f480f10dea4dd414d8db9273a563c6f08fe90f1e1bd49ba850901e20a6c6dc8979251203dc39c870300fa38bc19b8d3300f61d641a68563030622cc2ec839f2886348414b86770b4a240c0d48bb303ae029c4f792b113b1075e55292b11529060e03e958f1c5e0cdc6f08fe90dea25e43c79289069a4dd428480f1053636e407d80f70e7205846998471201650fc23f8d4b0f0207549399323030601dc10781d715f217346c484df1ed63df42208f08841f3d6c7bf8f6d1c16083c775456380fa563c71783371bc23fa437a89790f1e4a241a6850901e20a6c07d807b02de05c4459847f28fa49ca1a6c6490e6222c214dc7592ab2366c14d92b50d3e1a8c1cd834c88ff1e3c3158dce87f31a1423f43a78f0217a216ad0ad064d050e34186c080fb01f4215856280fb178c27683a7151e17849ca807b1c4e240c48f86a50d52008433b87730ef60fe42ea8563082610d416a8443088a0d5c117896b00fa050c50c80ac85ab2e4453889ab171e2dac16a85ee8ac70e9c27686a90ee61a943a89395151e1cf44db43a7874e178c2ea84ed0bc201ec47782831c4e158c15e8405096a240c5608c1714cd158e2b180d11f6616ae89883b08ac73ecca2c87df21d2267a230cb7301a1091612284608ab732443be454d8fbe052225cc4b3097201443324545857a3fec0a4405f80be54c2298c5310b0114be19189cb05ad140e03d84b48a033fec0e64407811628e2171c40700f602a409382e30baa002a203c6cd13d627841fec6d7004109b673a8d6502f238ca0adc1c502b5096e6f0865e81bb082c2a580dc843308640f4825a829305240e685dd0a0d05260a4895b0a0e09b42ff898a84db4af42834149933609b40a4899884db141c1368407132e14045da83fd12d9140620389970a0e1e34136898f0bae26449ae85b1132623ec4ce44078a0e09b44bd8e2f0e061c8c4ce43fda56601ec14582bc829305244c986ab0a0e0ff42f084ef080e26746eb85d7132243744c7811b27e6203c45d8657090218b47778c44880f09b499043fd8a0e265c1fe898f26ba14020a4c6ab0a0e18744ed864927d205242f08e4120450ff62838bb512da09b448c9345133a0ff415e426d8a0e140c4cb899b0a5e267420385e1133209b427745038a0e14bc4ce86d90a0514be3ca85068a13563c56c45079206267a281c5e109dd14062eb899089e302cc3128b99003212ac583442988861f7c1ab828308520c92277d2ff120626ea0e5c3b703950b863118d9a85b32fbc16c421984320b82162c2c512850bc610e82f089d30f9452f416b8c2e05aa003c0f1000d1326341955487c70f9441d429387c62f72140c293050112d64818b148807088c20144a3925617da1cbc4d9072d12563108aee8927186c521447386163c42235c123270d1136396900688472a34010442196ca0d7c541441b871e174c24941c98c4a2d9c9d1939d03920bcc6da80da88232ee4204440787ce1dba202d2ff12062c021f8c43507364f0c30493a287bb) (ReplayFast.packedGroup 6 0x6ee6e18172836323440c04173811202140b992bd126606c48ee891a83634af40d885d910f506c60b992bd1266480c48d807b036205cc95e8933112a22f43ad8a1f002a224461683df119906c60b9893f123a175c9018094832f42a4456418380f622520c0c07b117905ce03d92bd117a27740b4c8d11199057644a8e2a82131c8ca0c865681f30ec43ef899f024e2ce207ac79b048a28c206ac75b0bed02f648180208147186c53a40a1945e2dac11b8be6813b4c4c063850a812f1e4c7cf86490ca619444df836d13fa095c7e540658e060a9a026cdab16be1032023c02d172e558200ac5d500ca005410780470b321d6c470804d0eb6189c02380150dd2212ca1a80a2809b01942ec8015041e175c02385990eb601346c782730b4e238491484790ba6028404b80f724e1025e12f809d1e1a36847c58f8f012e3e12050c04d0bb21d6c2cc8047041e005403285d711c2174c6c785a708f209cc9148677059e097c14182cb013a10cc78f8d6b1e2e3c6c5618f06813b097c03b819b05b20092026c06507b6176400a820f008e16643ad8d8f11c2258c00a85990b7e4cd43bd87750099019600a829f057e1664023875b002a09cc05e86250dfe03540b88b9b07b2113c07a80a100ca027426a86511ddd02763ad804702e20f6437f86251736113c2ec85d304be00542cc810d248e09cc37f8625002a060c21d90df013a08b2050c0471b1e1d6c00a859904e602f406a82bf02e20f6437f86251736113c07a820f0b7e0f4405080f913b62c4c165832681f3088c9ce81d081eb18942ec8047027605a206ac047097d02f62cc80470eb6491c00a820f096e02f42df8dbb008e174c15f85d90bae04ec0cb817107b2104c48180d4817b16ec3138015093600542cc80470eb6491c15f8273017a0b2c95a80a1005902f602382bf173612fa026cb9d07c20ddc60e84ae802b17642ea8599002a013405e80f50b7e1dec15f83e1056503d605e804d057e0f845aa40bd809a083c2eb8047002a174c2cc875b017a1dec37f86f91b1e491c2df8677096e120402882bf0abe2ef448180f50336197497781ba817b01343ad8599002a03e47c485d72a964cd448185d30336016415f82190272104c05e40f98b72013402380150b321d6c07c8325065601443be928d0b2e0afc05040f981f201341078051008e16643ad92470a6612da07cc599002a0134023875b06520d0c6c792470efa060407c93a3086a2c2c3f58f8302e64c046da859481f30d0c0c08f8901f20afc36385c9021103e635c86bb0142131c2ca93a313b61c3c0e740f592061a4c0dd40d5833602f6222865d170502860b885a5017e0f62026c04d002a4cd437f85990eb6167410780471b1e1a3490385330651013602380150ba6083c2eb85990eb603e437c804d2a96016448180251b1e23c406a801f08f2461c52e867501ea2b740e7818124fe066c16c404d841e011c3ad8b171b1d005600a86ff0df203e200ac20f008e16643ad80150142007400f804d065616dc9bb868d017a1af4084c4d507b20de40a840bd8142007402685b706560ca41798015103e092446f40a1841e011c2cc875b1b1e028405e827916b502f605080471b1e03d410780bd02121a3425485d314fa0b5a084c0bd008e363c050868b233d02f600a804707b21d6c40f85bb0efe1df2050c0471b1e00543ad8479103e16ec3be80a10efe0f62050c75b008e00546c78479103e212c2de85d300f61314a1a821d02120ca204bc0e510c901962cc875b1b1e29945318136802b16f403281710b321d6c00a80970c4a253410f80a0812f025c4884015808e363c0328171041e02f48cb801502a6258c02683290b8e372c40280bf26a902f60238d8f041e16643ad83c9078e04e4204861903d6481c2e4884b24521b1c0e4922c80cb174c0b8820f0bae011c2cc875b00ca05342e485c70362098ca1a8a65017a076c195410986562ccc2c040bd81ea50d408480bd02ba09c4207840b062e27e2138c2711f160e5c7c28da11f1e2b24786415d878e102c0ae858084e30574005426386c205c410785990eb60ca41958a4926ee2ddc17a922883630534313817302e2083c02385990eb619b443589830c1a2014914870b0361087e31287ec841f1bf4150820f02e222cc354420f808e363c25286870ba6087c90d8e271166169410780bf1fae1602107c20f008e1bf46c78687094a17641508e2707c212c407a85d30d0a307caac869d179620ba10fc4a50ba61bf4150820f0bae4c8c354420f894a1bf4a4a86fd0542174c2ec80f5041e0dec4b08580841f0a8416e41f18a02101206ac68d0b4e025e00e8b86808f1d4406a8a450bae17542ec80471402025c06580d90ba61622051c5d3043d025e02386270146025c2e981f1029a0e741cf802d041e0e6c85692d3043f28042c0420f87360b2c160831d06d60de40fe850b080640dc1eb40a383e2011c0a6839b0146057637c837b01ea1a72051c39b008e1d6c2cc8a4b01f1011e0f8839301aa174c1cf839d0736054c1da80a3009a011c481815d206214bc107835706ee0dcc91181ba83e303542e9839d07361664aa585d9266a16fc3bd8219093607c42c042198b6e245c34e81db86f6160206ac1db073a0e7c01684990bb222cc1c98907073e03542e981db073a00b424c849d17560e6c3a882190c32)) (q (ReplayFast.packedGroup 6 0x30fc0eb415d850601ec15e854d02ba01a498689aa82bb04943ac8069135601ec37e93fb25ea44c2092c28301f301ec1d882bc80d306c44f8878f00f60af44f781eb13ce03e40ed843f024a01a45c984130cf626940528629036227c437c8b710ade15dc2b284ef0d9e00841bd84a9002a36fc84d8ec1221d03e60d889f101f215cc4e140f993de07ac4f381db01f2276427d80152462273a034c1eb13ce076c03d82bd12d201a44e191c7030101a60d889f102ba1e6407c89d9043242ac03489ce843301ec107c5d3226105760ed801502b907be0f783b082bb10fc03d82bd03d625a40ae819b08920ccc092851713be06c44e791311c8607be3fe8f1083d706c404189f083b703e40f589c3041a076c0db851c83b730fc07c81eb041a27bc0d889f100f60af40a4866703b61f7c45489e705062a1401041eb93de25dc0d889f100f60af437b81eb13ce1d640f79483189e05220f7c07b057a06c44f881eb13ce1bdc4b49263139e13c490d811f0a8907ae4f7897700f60af433d828b03b630fc4b4931f07621a5c4e7811f1435076e4bb807b057a075e4b38148836327bc03d82bd0362279c0ed81d712ee2f3c1af83dd28ce25a40f1cc3f0a0d076e0d889e713de03e403d82bd087e04941068d7483af01ec15e81d7023e076c0a487df050638dc00a913083b7075c08f807b13de1bfc0d889e70e3e076c898875b0baa05949788481035a210a0edc1b113ce01ec15e89ef0dfe23cc010828103ae047c33d871f134a2e4c71b816508260a7c2668bda83af06c44f380f900f60af44f786ff0a8a0ec41d68283071a23cc01082bf086a04e42058629014a38dc0e080150ae906c603d82bd0362075c039896903b60ec414186fd0eb20df40d689de83b701cc08f832f2261075e0d889ef01f208340e4d2d502e506c64f780f912ee0d7c0d881490cce519c0e4820d27ca1bc46ea8020836325dc1af871f00f60af421f81b113860724575835d0619072637d89ef05064d2448f802109de1c14369940e836325dc4f780f913b213ec96a802103620a0c9ca81bb8902146a0d8c07b057a1c7c21f8aeb06ba3eba0c0c015139d05a60a4807b03ad03e607c89cf0302141c03d82bd01a64a944b440f98302141c07c80b313e201bc069801502d225da07cc06f13be060428381b101f228a47cc8968836306041cd850681f303e44f3875913a9060607c89e700f60af40c090db0361060603d82bd03023fea0d8c61900b2120425589c30476276a0c0c07b2262187403780f913ce277c03d82bd13de06044bb86fd14ae1e3c21489f1032f104c32e8657088218b4a048726830301ec45a82bc81f301bc03d82bd087e1a3c092807b057a186c07c859b12ea00544bb40f98d1e01ec15e818101a6052407c854505062f3c0c1c11f0169060603d806f087e25a40cd913103be4e942a24173a98a00820b4c43f0336221a0aec9ab03361112092c9c313ce27bc1d28125139e471c24788ff12d236bc1418bcf023e146c766820d011618743d68bbd040227d4a8d852e824b279c4f789c3074a19ec00a8bcf0d2e02c624585d5137502260458ecc810f2b7c504808d14cd02162678157014a51fa041c205014d00367d082c48003240c00685d7010600343c6808702e600040588085012a479446a4085a406247446c915310dd00060438001010a022444291dd1105020e03d8895010600343c68757245d020e03d8125000205cc0428083110222948fc88d4824b01ec0008085010605740b481e1024a08cc436416980f621f446881ab10fd05762f9800c810f021c000817300f601bc43e88a523ca1012043c087001a01bc0ae81cd086a21d20aec00d0f1a021c0b9815d117e454c2f2886682bb0e9444a800d0f1a1d5c3be80bba746181c7ba40b18bca0032043c001010e01ec468887c810f021c03d806f11a21012043d1e502e601ec058400d82e6239c0008891010a020c0f091e5046624fc43d85eb123647e40c04001800202ec450800d02e6239c041808723f6255c102894b244a060205dc00d00de0004499800102b9003600080bb12660034450815d810a02248ee8015123502ee00080bb01a6233205dc00103610036000807b117a05a418180d08003177400080d1001902c646888a4813f14a4910400d801a000404f8087010a0f9c771409f8f1a2c32006c78d00022c340c18083010e0f9c7014001813e00042eb807b0019000629c80b10002020c04483e71c1502c677d809f8eae01ec3c6815c80031d5c03d878d02ba00043c6807b030602940428089010e00348d1831b27d63b92006c085010e003490188c5215222ba006c085010e065c46140018f1a060c05283030eae02c40068001017602140448087013e4fac7728319062e06ec76f84c91dce1a3c445828f0ff220541b393e523d624120ddc75703061e3404f80850112021c0dd8921128e251204fc099013e3f64715886b0636193421b840c83771e3405280850112021c9f58ee50636468c0428089010e477c48a41838f1a07bc3ab81830ef905ce0b985dd03750496042808323f2078c09282bc8377060c0b981bb0ba6246a0ddc1bb112205cc3ce80850112020c8fc91dd117a24cc3ae88aa837725540dd91e9129506ee0dd81730f3a0214044808714ae251c49941bb914225540dd807b117a021498784271199) (q (ReplayFast.packedGroup 6 0xc2c1ac84eb031a26a428d8487036204bc4f18391075506c632a80ff024206c403d85e3057906c62408581004a1cac10a418d826204cc08283aa82bb082c0ee83b3007242dc21f83030886104c6a0815d001201247518f6f09be05ae2e48f6a82bb00e40ee820b216e110c0ae81dd07660c0c1058039216e10fc0244169920602b20aec20b01c247cc3db87c311fa145c3da87db0f7205740b485470a86214c0b54181878627520b5c17302d64c042e48f7682e73aa48dd8ea682d300043ed805b00be584479794ed07923a520aec00103ba0ecc181901323e61edc3e188fd0a2e082c07087b500b6057419e805f1a8e13ac2a3816902d7172c2e48ce882d33aa475384752459057610581dd23e61ed43ed83b3007242dc181901302ba0c0c225415d8cfe333c2e541599e6e0f2475340dd8002082c0ee91f3007242dc3dc805b0a9603740ae8d428013082c0ee83b3007242dc0ac8359001205761a0844280130c0c1ac815d08860cf419c800908963d520aec359087e0c0c0248443067a0ce4004844b1ebd0566000820b03ba03848f987bb0fea09043db87c311fa1ed43ed8039216e0ecc02d822f023e430c275854b0a8e18bc429925900d605742e48f870a2e10fc0ac415d834e3acc27384ee82b30c0c04585c90b8633cc7c68ee900924c04694834f25f9052613f827d2895049606582fb05fa0e8413f944a81f3467c07b882281df01bc61d404d83a2073c00d804c815f501c82540ad81da02c405781e7015902c605680ef0c32276c27a80b081df02bc10680b181de279c05789c3015a01a44d58015088e03e4058851e81f325dc4f780af015a03b403489ab00f60af404581b7164a189c1288149139a07f2077c0ad00d226ac07c801501dd03e637a8a1e81df25a44bb80af138627bc077867d0042365469c40ef815e27bc37a806913561e6c0569551041a139437640af815a18943ad806913561e4c88c807b00d226ac05686250eb629d44f380af057a25dc4f793450baa0592057c06913564df4056c07b011225a44e792a50579022605689ef01da0344333814900f60af404484f5139e42a40d480af0c524a4c4ec85fd01de08bc6e340ef80f60af407689ef015a03440a4866713be42a404484f5035202bc314929313b203362fe8658815f01ec15e80ed13de02b406881490cce42a40d4808909ea573c10640ad80d226ac04484f500f602b4039820d14ae187413a8d8b05be033428381c508a22cda056c0ad00f60294314808909ea46bc3b1822f01da19744ef40ad815a27c44f3830300d2022427a89cf13de01ec15e89c3041a123c30e80af019a26bc28340cd811213d403d8c05057902be33d81d509ea0b7c375815b02920ba434b8521051a369c39340ad93ce01a44d5837f011213d44e789ef1512270c31480a511a606348d7408981120b7c05689ef015e27c4066858b01dd033605680af13e2022416f89cf13de03bc03489ab06fe1be43cd8a5700e627644e190dd137615f44e280270e7215a40e390d4815f022416f80ad13de477c9f2817313cd022603489ab015a273c0578283019a279c1bb9115064602244e140cd80d226ac6c580ac815f02b405780691b1626aa057c069135602b44f3837713de273c03d82bd11fe270c1d892d3226102b607689ef00f60af44bb80ad019a199c18480ae819b27bc03d89cf01f203345e786f30e8219f4010908b2729033603d82bd019a153207cc07b057a03b414180af050605a2077d1df13cd02b64bb89ef015a0a0c0778667062103be14180cd80f60af407680af81a216aa056c07b057a25dc07689ef00d226ac05680d10cce02bc9128c3913cd02be28e89c2815b25dc03d913102ae056407780f9015a02bc1f580cd003e143c71e83051ca103e603d9131024a14ac07c954f179d03be03d815912ee03bc092852d0a560c444f7807b1c962f3a092c07b02ae44c40768e3d179e247c2fb40ef80f6055c89880ad015e032c066801d003e0bec2878e4881db01ec092815d02d601bc10680ed12ee06dc2e9913102ae02b40ac80cb019a02bc0778511003a394471e82fb060a3922076c01502d601ec898812500d226ac15e8ffb01da141a0b5c15d024a01a44d5879d0c4609540c081b114ae09d44bb81bf03ae166c0b5951100f60af44bb89ef00d226ac0e28149071e4a3c2098b6283af01ec15e89ef03da06a40e2930f029106c60c0820513e2057409289ef041a06c496a81bba72a00820d8c15d041a06ec4e141818ba6060408f89e702ba270c4e7848f0362057403d8321030106c678189d8830327bc03489ab04aa188c0ae89c303f606a40d892e1030200544e781d727fe27620ebc069135609540ae81250b4242340b589010bb616140159044830301a44d5862304aa07ec0d4815d138627bc98189d927fe06020d8c0691356188c12a81fb035227bc03d82bd12ee4c3c0f1415d824a01a44d5807b057a05744d6897703ae06c44f341d780d226ac0ae879d2759057609280691356057428380ed00d226ac601821900f60af45e783b082bb086403d8ffb0579049603489ab03ae049408f81db02ba0294a44415d80f601a44d5879d03ae076c7df8125023e27bc0ae89e7050644c49b884fe83b705744f389ef0506270c47f85d3139d075e141807b057a0ec403d815d12ee279c15e820f0363) (ReplayFast.packedGroup 6 0x14fc2a5854700f2004418185c91f1a0494029850f0072149c386405388fa172a01cc54b0a8e003c70c8031016e136403887b70f863e340c881250a7e145428785170ada02440ea81891e3a027c0048e630396060445b81492451004600880338b923452008c303089600cc28a85a10606112c0199207002100ce23a847d0d91004618182fb0196112c28785271b6e1c32003c5430a8e152c29f8303000e3b4475c8cab1d96139c2e0800f200a46ec29380330022481c17d8265019d00460088dec806737b4655830301660aa4008cea129fe0c1c0298e86800f150c05b853f0c5a001c75a8eaf0606139c0198ea91d9e00441a783531d3a3a3c1838de920be4562008c30309ce00cc75480391d9e47b474e83071bd203c482f801101b63af438f825b238a1c7474787b50d5656b201cc4e706063a1418583051bd23a7482f813280673294024873301fa115422982cb2a6646e435c8130800f151c181800719463acc0198ea700921074399845505962fd4980952b11ea13b413286a50e0100ce1818106800f546429f862d09ce1704003867101f63ea454c8713200a356c30740078606004c31680390d7e1aac0608033000e39e2019c03300260304181862d000e326473680c300be39ba061c0b70a7e0c0c78590570f6a01c42708e7520be376406183071ce1001e0be803323e6002485b87b503aa415c0038c751bba3c2c02f8dde80731ae423a83030072327c711943d2a9a17046dd805f20e5030e181804901fa38d201cc47509ce00e464481590cde1c44acf80030186388420e8bf52a5505664a98e210186000c078852922bd030e18183070616387c5828e1a8073139c2e086b908ea0c0caa680390eb6174ca1e8dbb12a623a402fc34f2ac500e6181954d033a139c23a805f237614942939389025e030c1a78fc51b4a401401c82fa825f21dc1db914e81870c0c47480491a76296c64e405f8a4652da01cc1c51195004e0098039087e151c2a580b70186348c02f84d909ce13b47c68f9d006e01c43da9057078e07dc7bd82c71ea23afc08dc2cb1e59027e2a3862d0422152c00d810b013e398c0048e1880bf151c316805f00f31724108405f8a8e152c18185c900be003c70c405f8a96151c2e48f8d087e348c78e80091cc60f1c02f81f705963dea02fc3031e5a0c2c1848f7b1ed203f41a1838b00f61cd40fa8f9d1f5a1aa408d40398026150c2a3854b1da23b2c273922b007254a476a8ec3272a046a01cc5470a963b2c2a18ed109ce170423a922b1d7200e4029c2cb1d5900e676a830301ba37b421f835f060e3a8401c8c0d0d063bdca3840399d72015c0298ec31c5213840048a6d1cf601e433883ec8027150c2a3862d002600e405b830300be3aa475384e724561aac35f8eab1d1204bc5828e951e16415c3da81591d4a00dc8e141599d52148c0b9412f9d4e3aa491586bf00d60b5a02fc53f06060d7c02f8eaf09ce04bc6f4905f00223a141828e9d0267404c098cebd0d4a3b3c08dc4e10049004682f8ebd09ce54ec767801109ae00ac08d807b1aa504be181830b060e3a145828e9c80bf0c0c02f8107820e3a6c582800f1d060c2c6f3410786060c1c1828de701ba3a0a02fc4e708ea467c35f835f00d60c0c007952905ae2c1402f80111d3e0c1c6f5405f9bca0c1c74c4039802601ac2a1854700be05ac1818039160a112c1694039807217246944039887e348c078911b0b9200e478440dd809e027a004c17d0011017e009843f0a86151c691805f0b920374082404589c20112082c30320263c0478c8f05060e4c042948df681bb1724181901301ba4c042918529078e00e47ab8f731c0e056402284e11ef103767bb83c70071017e02f85c9087e348c2a38cbb0b9500e622080391f25017e2e483c70a86151c02f8f7708823e4a02fc3c70a8e00e467485ca807311041818039001e383a01cc30306160c1c7938b051ec100468e284e10f7a29b441f8010802710fc181804880231c7c35586e48013077401c83b323e61edc3e187d711fa002400985431352063418480108027000400484d902ba037410581dd01c247cc3dd87f5048219543db87c311fa145c1d98039216e1ed46a183590886350402f80131ee20adc2a78f9109be3e32009c6550362136415b854f058e3d4426f8f52802347cc3db87c30416077407087bb0fea090447e83b3007242dc00487d70f6a206c02d80c30a8618bc4d49259026642a40db841f0885002600080dd0416077407091f30f6e1f0c47e87bd107e1ebc3eb87b5076600e485b87b9001204bc09980130022041c08285ad26b64e4c28c82910262110c18383590de2430c2a39057055e06fa098c20b216e4e4c82b881b00b6469418696110a8e04c417390ed037f06fc0e387690dce1ada0e3c73b0ebe1b9c35a41bf8dc21a043b587610e8d04c619c841e8013082c0ee80e123e600240ae80dd0f6e1f0c47e87d70fee1ed440d83b3007242dc02d81b7088635040df813106120ce43ef841e82632d841868285026106fe28d84eb067a06c47498191079213bc2768f4c83633ab41e48f38826304c40098121092d04c600081b1026106de00080e103ba00e41858359031a0eac27581210722146c0d8c4870f3d0576000820b03ba03848f987bb0fea09043db87c311fa145c3eb87b5076600e485b805b02ba))))) (q (q (q (ReplayFast.packedGroup 6 0x35e49d28b5083af244c37c94031cfd072e37c863d0a12563c6f08381013212441ea41c7809e3f2a0dfc6790cfa312a027d0bb009e06de00a804c809f4af44818427045e1e4c03d91f51f3e18b40278659080a291c04a93ef1d21013e027804c83672d2c1458aae836307f484e820081370944807809b213a1db20d3d35909710636895829c830311cc1d841118d0a4dcc37e8c29005a044435440498092054637e878f0302555c3a886852b1e06340d387870872054448980f11c25069e3ac8a0b0dfa017c9b98205155a1e04218891320c6005429a862b06560aac5ed418d8f1e06cc39c41818f1e08fa0b9c43d22161e1a0a4c3812b3903d63cd86fd01ea468c2c540f58b1605241bf879b02e61ea407a4173942e052437e842f08620a84510416b835235e20b3d2ff12062de20aec41315890566329892728d5052621687172305050e0ac8143029202545bc807b15da0c0c60c80d1167229dc1c787df251e3fec145811f181e029c60d91fb110e287406b41599476050c5bc8149012a08dc9c884451836104c3c78766829305642ef814882b3449c38191930826050c5bc830302b2303c10293e682b3306433d8c3f14ee1bba0a4c9cf00de2ffc0a18b7900f628ec8988233205206ac59c414395ca050c1818c19009a2ce403d8aed071e111c06480cb2b1e1e4c947930f082647d45188ae2828701ec1818c1b009a050c0a4404d8f263e7c80c842713ba03444df8653039e4d1c026414998321e4c03d8aed06062ce453b838f251e0d144138413181e00848c191f526921c0c5ff86fb1f822f7a0a1c28328b104ce3a89554800300040f941318002466a092c0010561046e00090c2822f00043d241158002434a089c0010f45041e00087d4820b000485c40dd800241ea00bc001002d033e00087a68187000481a40b79a7a069c05640b3802a17da034c12b075d00e611485e513ae1e3461192bd22a62dea008c011120600e46198a6d0be24af4611878d16f617d48a989d68073240c01c802500d21784615807b15ee1be454a828b0dee2f8c61885d511fe2ffa034c903007201a40124079984a4cdc5be40698fde055201cc205007201a45dd8b5917621e3c8a985e509dd01a6102807b00f2050c3c785e115ee30940108a9518622df433e80b300d217b45ff80c1167603442b78a41016e2f8a060c38f0b4502de0468f488167081444f8c2480f31bd402f8569138a10c402480c90d11017e3c7871706de1ce2024c6f51fae1fbc82640398ce64af45dd401f81060092008c90300720044024801f167606ac2138c250f263e7c3c280538c5a1c0c32d822f0e4e0d5c7e5404f8736092a00fc011003e2eec1c787df0506013c1668b490159013e1c783ad0f2617545ff812708c602b2024c011177600e400f805300921f7c02740499862012461585d517fe23fc7218be314821f7c1d58b3b071a0bcc0de856080a70044618801f17760124615867b16fa24bc146828700a60b7c56a93e50de6008402f8be309f201e404fc01517fd01e600087090e0e0fcc24787211b5e148422184490242082407087a480bf30c433d828300be269471b86910baa047c6d78bfe80bf29042ea8bff20ce2cec21a82bf0271014e008801f17760124615828318622df49ce8b3b071e0eb402980210d964c82029c4e900d2049c02240499862531401093e505be0124027d39d16750126a62802118624f9416f87050dfa2c0a022c5d517fd00e600888ef0072240c5be8a9513022a5461280d12722290201cc011003e00e44818045152a2cec5be838f0baa30c45ff82e7075a4f94093802109d201a2022c28312062a5459d8b7d06be519c61840398022240c5dd402b83560fa200fc07b0022004e4818af6802317843c680110bca26c48a985dd1761004695e8b58801f003c184830b19b5003e66083071985001e2a185470a7e18b400980070022003c00f916501fa0c0c1a4807b009217247da889b22360884784845f1dd235fc72a81852a9a07f42628157100a145200fc30307c20122007c5470a86007c2e48039079214fc2a38543003e172401c83030056003c02785cb0a8e14fc2a1801f0b920c0c015800f1c0254a405b805f00a63d5c7bc80451ee5017e70b8e0522ae3842029c62d0a7e151c2a1801f212e088408993010a2e11f43a785c900720c0c015800f009e54a40c880b700620c2c1838f231ece3d8c6dd91c51c8e1edc00480530f86041404880fb03aa0972029c5470a7e150c00f85c921024c043a783030056003c24a804f9906337c1838ce880571724809834f1f8a0bec225801d0056145491681670d8a250201cc3031ed600e4582800f12e63c9201ccf6b06063d64694830501ba3c9200fd1650b923ddc00f801b01fe045408b81131de2343c181875520263d941838e1501e2417c877911b1f2e07547c9917f1f4a1fa43dc91c4803f17247bb801f0b923ddc68783030b8600e47b28307060a3854794804f16d100e62e48d0f0071007e2e48d0f0606170c00f8f650073404c2e5401f803e343c1818307060a3854794905f07f22cba019c21b1ba1004600385c9000e0044181862d0a96151c03c800f1f1a38647b483070612046c7bd40118c5a152c2a38079006614fc181801100723e3402985150a1e02cc0a482fe80730c0c80291bb0166168415440118c5a) (ReplayFast.packedGroup 6 0x31c40158ced01ce018c08d40058ee200bc00282c30e92015c0f386c50eae240c01080250aa61c741aa8787019613b46ce402599aa5662002c00507ca00ba002c02f0e920094a08802f000a009403a87570eb61d741618077004204bc43b81570216021203ac7590eae01d417141798d620082097cc950d623232042c0770ef21d643a4874d0eae1d6c1618877025e1b141ec810d11c6008466a855306aa0f02012c4e70049001601284e7004a136401787790ee21ddc6388d0b1a2600dc2338085100200146548191058600ac67680e71a26335c19f8d1b02f2452467041798eae00cc4818cbf02fa02b2042c02b19da039c3ac875b0eba0b0c0ce812f02ae335c43b830303aa536c07f87b71a7e1f0c670808f0632321a002cd13000a0b0c66b400582f200ac67680e728aa1ed45018d190fb6040400291791a361e0468140758e925042012c01f032e00bc03a802518e20b0c66b8037005633b43ab875b0b9232a404285f70ce2213c65f4085805633b407387790ee21ddc0ba9487034601b44008cb3197d00962a7802f0b920f9400f802f0ef21d643b887570eb61d741dd85f70ce2009443b812f02ae021408688e30b0901d6017801f0eb21d5c3ad8c691a1601d42e483ef19420eec2fb817b0ce232e203ac01f0eb21d5c685800b05861aac2e48ca100ea0eec123817b197101d60158ce719a60cc40738175290e068ca638c9319723fcc429402f805e31946788057039233e40f38cf300ea1aac3568cfb0aa60d4c38e407599e2015c0f38cf309be00ac67180e70ef21d643b8875b0eee1d740f5958908de33d45fd952f0ab620d486587bf02ea01d20f5c02b19c6039c678852303824a7c67a41e78eb21d6c2719136839300ac16d402f805e00ac6718c6519f633e48e284e10f6a007c4158abd09ce33ca017c02b05b607242a98353005e079c0f5871c83cf567c2ed905c805f0d4c13781c9090200ac3bc87590ee21d6c3bb875d03ce07b41568b0516fe00bc6718c6518fe33742ad806b060e007c17b81d512b107d60158771156107b6015874d0ee21ddc193894121aa240c355892d19f2120401587570eb605cc00f85610ace48b42328ce318ca33cc8e287b50f7a20ac41f84c30dc6151c32b82a283d71aac67c802b19c631946798cf5006e3ffa0f3c4810ef21ddc29e87590eae0afc67c8c7f19ea14645f541c980561d643ab82db0d7e33e4273800a838333c42998c7e80d701ac0b982f8837700dc01a8cc6832f0c7c0b9c17306ca31aa0b9c4db09be31a206ccc871906137c62b40638ef21dc43bb875d18e232fc0be817b100207d4654403d906a041a012c03d09c2009201ec26d18d205f4649402b807a00ac3a68771057e05ca01ec02b0e92018c06c803c80c700ac15f8749083a2f32015c02b0eb21d5c0cb806307c233e20cbc00b0bc642143ae87590eae02a41718db080c7018c8c99127087a1072031c7571206008401587590ee2018c00581bb1876065c5c441bb8eae1dc43658c431722065e8a9814b8bc602b2031ccf90eae00ac481877115fa310c5c8915307ca02b2015c3870a11009662d806318b9008e0c6814a803f4bfc4818207004a007c53681e7145600ac5b2875903761bf40118b31085257140cb8bc48047007c53681bb00462f5c0e08af9039107060f380d3145506ee00f8a6d00562d945418b811506007c53681e714562f5c0dd81f3166106ee015801f14da2a0c01184210382047c0f5828317ae079c5158ba1260603448df8af90116147c96a8481037507ae00f8a6d00562d943ef926d061a0d7459841c183da079c515802317420eb43a280d327462eec0d4857b17ad008e00f8a6d03ce28ac0158b6503d62cc40128073150610849368887082608bc011811f07620a0c61b40238c5208040fd9303011607048fd831305be0a0c0118bd883d7009437d81eb25b61f7a0f5c02117ae079c515802500e62a0c00f882714d9079e0f3838f00562d9400f8a6d1cb22ebc0f58bc52722005454141eb8836079e00f8a6d16624e745eb82df03ce4f9401041e7803e29b40ea8b31004a079c54193a3086a4e745eb81eb05ea0b7c1cd929d0a262ebc095850c83d71d6438187050f16008434183bc83cf00ac5b2801f14da4e440d58bc480570f6c56981e7145607ac5d780250eb204ac7fd802b166107ae01283db15a607dc59881eb1506079c515820d174202341078af90a39083e5eb83db15a607dc598838f03d62a0c30c859b075a4c3c08f918c841b436c00c41f78eb600ae0f5802a83db3fec59841eb97ae007c53681eb0049079e01281ed1662079c06880730dfa07dc0f689dd166107de0f68b3117762be450f93d70b1e2eba0f6c01f14da0f6c56981ed150600945eb81f3871e0eb498787df023e06a4141882700424d249ca877b0df650120f6c3db15a60e3c00f81e7075a1f7c08f8283016a16020f5d4c51b162ee401041e787b62b4c91c8b3104aa1e745eb80c5173a2a0a062c38f018a4a3a0f1c1eb03ce271c04a8903181e1e340f141eb9206177460741e79206179460741e3a2a64af40b341dd80f60ad448181dd174e076c1d8828b210e2a920eed2bd03b7076c0ee807b03b6059c4818c19146e025411b815712ca097c8b541dd9206179460c41db80f60ad448192ff18822e3c5298ba7046e01ec15a89031ff6)) (q (ReplayFast.packedGroup 6 0x20247e9818f140e156c65b8c9f0a2e47240e04007800a1d5c06a802b19c600043bc87710eee15740038cf1101217140d0818f01ee3f342ad8cf7196e327c2c1871f008203a4105805d0202214c28b87dd0fc6418441c87c3103223f463f852919ea35f4234854319de044c42c91e704ce32bc05f8cdc800f00043ac875b2b15001600084f30eb21ddc3bc800101ee154c00285850a2e19543a487710eae33e4005800719e207040258fd503ce05d4362835301b6202402b82030ab6024c65b40078eae00143ac8cf90016000407b801f0056136c67986bf0bbe4bb2002c7590eae1d6c2bc8573003e33e42598cf100ee2b6a000c0090002001c002802b0ee21ddc2be81b880131d3400490f7000d002600280010afa00c43b8874b02b20d442184001801200c400f80a900121d6c3ac8777096600c463580610056318c00380050e3e1dc439c85230aee31b4539854118ce0004632806318b9002600480318b8a001a004c009003e1d643ad84b300d5002600f806b0a2e001c01587590eae1d6c3ae800919d2198c29985f7190605d44268303061636146644009800a15cc3ab875b0eee007c26f85f702ea001c2e3800500561dc42bb85230a6600d439c8ced01b232a468b8a730062150468183330426046a003c0070eb61d6400481070e961d5c00284b30ae6128c23693590a66148c89b801d0056069c55c87790c1a1d34031932304022f9417f800f00ea29e42fb81750b9200d428b8033006e082c036884d0f6a31d400187db1aa100de4268c768013041c003803300ea001400480370eb61d643ab801f0ae6240c56d4037800e007c03a8005020e00cc00484e100c632fc08380070eae1d6c2fb819d003e01d40028033001213843bc87710eee2004019820b000e1d5c3ad85f702ea041c3a584a30b92007c03a8005001213848f987b50fb65632004c06300561d5c3ad874b19ce32e407380090ae6128c2fb85c902ea06746509329192500260318cb90eae1d6c3a58037094617dc8af819d01e2324c0048c80806f00dc01e85432376341a01ec063197200dc2e48ca102f615ac2bf802b19ce007c02d871f0ef21d643ab874b007a3434685800119fa0d5406d82230c1e32c45678d070bfa4964649819d015a1b6c4e9403d80561dc43bb8e52806f01ac00f4033800e007c0838075000a1d643ab875b0e9600cc65385c9094602e468840339a3200ac675801f0eb21d6c26f84e11a2234240318a3508da12cc65e8c8526b2145c0bd80fa800f041c03a80050e3e00ac3b887770afa139c2768739000e33ac6848d1901ce47143de881910ba00ac675911b1a020ccc6be8369197a10fc691400780561ddc3b8873909da139c2b785790afa136438f885d02be446c0038ce719d2339401b84670a8e085c260882d106a1f9c3df807101ca00d465a81890066205c0ea81e919b6323c65683f7020606d2003c05b01ce001c2a380dd1a16340c8bb8217066600f206ec54701ba33f48bb90f3238903762a380e7042e0ccc092400781ce016c6828d1319fe471410b83330f72432400380dc820f01d4002810719ee042c65b81150afa00ac671805b0e3e1dc43bb84e70e7233cc2a3911b000233ba08ac10b196e33dc0838075000a1d643ad801f022a15cc2598cf109ba17246794115803e082c0158ce301ce016c3bc87590ee21d5c3ad877701aa06142e4816d0ab633cc26e8cf10966148c28b81c120c633d447e832d25021f02085c005020e348c01587710eee07d439c410790ba139c00f8075020e138467c410790ba139c03a802b0ef21d643b8875b0eee327c6718cf1146a11b4259935918fe2a7c28b8cc50ab60c2c1ca40fb82c6332a05cc4dd0ae612cc684407580ea00143ac87570eb6217427380b90ae612cc63480df920604f205cc4e70eae1d6c2fb83e518c901d6637802b18c600143b887570eb61ddc03a85c918d601842a380b90bee13642be856909da1ce46388c6922ee446c41a8c670666085c08380e918ba348c10d8d8306ea0d4c03b817918c102e600287590eb615e42b9801f096602a60b98c7080eb0644632402f92062e42012c6cb07f90016012800500561d643ab802f00ea002a042c7590eae0afc005400f8056003c63e8c79060a31ea017c00509ce00bc01582dd010a1d2c1e485d0810b00bc002802b010a0b741e287710f0902160178353010900be002802e810b178c3c086630c5a1dc4a358757004a1d643ae856100ee55f405680a9210a2fac32b9311091e30ea012c025000a00ac4b540578eae1d6c3388057031617da031c7570eb6018a012c025000a00ac03ac2bf05ad018e3388fec80af03ec7f286710b12153c42e40438eae1d6c2fb866310b900963b880250f0d00d601580e701be31f2017c02b05ad00962a88005005600940178d0b18e233b466680e7006a03ec7f286690b0e136428b80710f6e1f0c6c88c8720ba345c27388651a2500d66388005199a340c012802f197e1714104802b19da0ccc0738d1300d601c408a87bd0a92150440c8d1b1a2e204c4a08ce0805f06ec634804318bd00967ed8005005631c46768ccd1a06344c0738035004a3f9455a866909b2268c03885170a661edc64387c31b2100966388035005633b419987790eb21dc43ad8777197e082401285411a2e33642378523190e12ec05c8800804b) (q (ReplayFast.packedGroup 6 0x2744de4031849a18741bb83ef08b63adc209890d006206a404592f90c25031e2d080ad161200546078127014618740e292092782031c989834b1429039e07380d11695039e05c8c3a81cb005460740c5887e2e244e08b8900f62a845848c4b254603145a540dd981e195407780dd17120024975862d04aa188c6e340dd887e4adc03d8b090e2a2e2205cc8ef0172279c06cc925171102e655081d517120504584838f0fbe02e41fd844281ab466460740a79712029c12a80610e02180406c80d51695036621383d31f9503565c480a700c21c04300806f00f62c243c98c4b15420fd44498389276e104ca2940a781aa287c05389b913cd03560688b4b00f62c243c9877b0e02111c7fd811f0e3205fc4f38363014e2c746a540bf823e053c7fd8b08815f2fb405f80d509ea02ba06ac07b1612146c24090db00b102fe5f68009035e02fc04680c3802a2a8205fc1e1046a4da205ccb89149e2a8403d8b091ff6047c05c878f0f22313461d8887045e1dd405f40b995422e2420983f50f0a1c0c498827b18962b9c21140b1954201ec5848c4d014e279c32a80b1149e18a40688b4b1ff6047c05c8b89110e08bc05fcc4d15422e241af865501a208040458ae7061d02e612683ef07962b12058c07b1612303c32a81d5025602c41dc930d0f262d2c85580090c92312c57388688163303c03d8b090256077c0d490ab01531f3c00440a7981e01ec9338b0881473fec5a540939ff6024a04fc427009e2262049c07b1611022604485d503c5022603d8b0924ce178c4f340858dfe3ccc312839b014a008c00084ad023902064818c1a80f31f7c7fd82830305001e32b87230e52152c19a800680ef01bc00440018002063203ac001014501c600083f080db0004330406b80022f52031c0011415018600095c480bb00049fd405b8002537202bc0010359012e0008a74808b000481e4043800246aa020c0011f9100f6000877c807300043aa402380020e6c06880a501a6008a01bcb53039a2c7c60b8a6a806b186c00440078cae1974003820b018500c60fe9475064d0046369801e80134bfc004400d8f860412004c903006a00440188009185630cc36c800d17c6122c9788c30806300345f180091856122c14180310df20dec9f6832a806b30c40048c2b006200345f188ff013d00c603d8af7001a2f8c0048c2b152a0a2c1d587430d2e122c2478045003d0026018800902a230cc01a8c30801330c401882a10dfa002400680371866484c36f90c506f62c64a4c4037806200d6a62802105421bf43828a8d05be0c941ab87250da60042018c00900f62bdc54a80311676020c61981f3186100c661f8008801b00c40068c32806300c401c8011006a30ac36c807b12fa2bda01ac0310b3e0022018c00900f62bdc018808924ce2ffa018c5df002230940068c3317fe00240a28c2b00e630e454a8b7d24da4e4c4c68656801b0004a0080098012177c0064019852a007a004c009120600342ee80ec8027123400f400f9092077a004c013002a003c01880091856006401a81231e2a2a52004c019006a048c72d80010012003c018800d00322df411980350246004c30f807b02ea00dc5f181e5011a2a5437e911c806f187c5cc84ab0df60654583866f045500d603d800f15ee00c63e5800c8027003c03d801302ea006403d8419001e240c6d88bfe8033003c0068655148204a43b4400f8bba00360068795001d003600480350062003c00c86f51206290401b8b3b00f62bdc0048151152a01e40c0811f0256048c9ba8bff0162526c006949717c617ec016936f0352443200cc90300f62bdc5208009001e1c7c615807920360ccc00c8bff0256471c0f7401980f6240c5208009185601e457b800f007a2a5400c8180807b290480d84130f1e09ec00884cf0042367c5f14039802a2a5200cc1230bb202c2006c151001a1bd427884ab0032051c554403780f6004c3ef8903148200dc615828b152a004400a90d117fd00de053800e806718b45ae400f801e00e44818c32801f00cc004800f006b240c5be400f8012003c03d80331636284c55b838f1cb2175c0b3403380663e6400880352772290201ac0331f321e342f2915312bd00ce00780350066274201ac07b080a28f409181f080671794018c903184900ae204840d071a06a411383aa801f240c00792ff1849003e481800f1b963e641f38a40801f002497f8b7c801700047de4009a57a240c00481611865002600889091a5e1c0c0018722800f08e432e4005941a1a1434384b10899000e36986dd004100060038005000600043ab875b031e449c2fb4005800600043a48009000a13cc02182c90d8603e2002c00500130004004807f000600ac3bb87710e721d643a4875719f2002c04286c28013000c01587770ee21ce400087790eb21d5c67c8c9f09e6202402b81650ab605dc65b40038006001e2798000800b06940004003800a0f940048903000a000401587790eae1d6c3ae82cf122e043c898800705920a94001400992060014000802b0eae1d6c3bb875d01e6067c16781930102245c00e804b0656000c1729011001d000e3bb802b06561de43ac87710eae20046458c8f1926000c348830b1541001e000875b0eba06640ab4005800213cc67c80050eae035400f80010ef21d643b8875b0eee001c67984db19e2) (ReplayFast.packedGroup 6 0x21a05bc903016d028648180a08273240c172412f9206066a094c90304850496481944e823b240c6a4411b92062e8a08ac9031cc1044e48195a88223240c151410f92064bba085c9032261041e4818970820b240c45c41039206223a080c903113903ee481893a81f3240c58f40f592062e0a079c90317bd03be4818a8681db240c56f40e992062daa073c90317f103964818be681bb240c48540d9920628ba06ac903148d033e4818a54819b240c4fd40cb92062b02064c903155d03164818aec8187240c54940c192062a9a05fc903153902ee4818a708173240c62140b192062cd2057c90314d502b64818b52812f240c59c40719206283a036c90314cd01ae4818a08809b240c51d4049920601ac5c780af015a2d44026890300d62e3c0568b51084e1e4c3d4807101ea0124a62806c8093240c0358b8f015a2d440248096815b240c05880ad0bb202e2058c90300f60ad402480af188201ac5c78a53185a031a057c5d3120601ac5c780b921762d42038c90300d62e3c3c9804914a601ec15a800f015e0a2c552837700e2096403780b1015a00245a88123035e40a46d9890c815f240c05780b1017e2d42058c90300d642ec5c740af9206003c0358b8f0092077405781b716a102be03d87df056901c64818049001e00540ee406b920601ec15a80af086a0e6c20581a90092294c0588c41046e01ac6bc8c1880d70054481806b18aa012452980b118824e44552406b809202bc21a94d11da609240388063886a3b4c124827b0f1e0e6c205815100c6357c05d806b039d02c60d580ae808b10d446787a10f2201bc1cd840b137e04e47db80450ae102be4818b510182240c5a8807b056a012452980b1120602bc06180151549030e481804914a64e440418c54815f240c03d82b516a20e3c00780af15662a92057c90316a202bc060cc41017f174c05cc90300f60ad40248a530163419c60c40af887e012432a801503b50126481807b056a02e45a8838f11de2e3c0578049001e2acc0e58aa4815f240c0578aa511de2e3c03d82b501722d441c783ab0516012400740af920631544778b8f00f60ad400a8c190092499c007814b015d0126058800901720122058c90300f60ad4069861d16a202c420980bf154a020c62a8ffb023e221c11780c10f0a4ed43b981fb03861f84001c01f00063ec2060c90318aa1c0c9c940bf80e609d40889556809317e40608049120617e4060807317ee0c0c5a880bf01621054620868f00f60ad41c78c5507563fec01f811f0066030c17790a8818706a40ff81fb011608bc066851c8183240c5a880bf0162104c620807b056a0e3c552808318aa0d7c1d58ffb0506047ca068887015a08bc1f280c10ee61dd40fd9037292103061f287850f52293205fc9030f220b841028aa51302315205cc903086a01ec15a919301a2005460c92670a0a02b2058c3f500f60ad4058890300f60ad469287df154a020c145800e8163240c5a88c5524da1114552822f08521dec56240af828a007a053c385014e49e41b88aca814f0f841c285810df6524c0b8849e81471924004409fa83e002204ec59b0011026e1cd8038802f1fec00b400d801a0242003c925000d016602c80088127272c1f283e31715022627a80698c1a002202dc805001100f61ad94d88063033c40640218912007a007c021015a01ec584803d149e048c0188b890466003c01e8021015a01ec5848a4f0246028a01ec03d169630fc01080ad00f62c2493380e4807b00f42e980dc807b00840568c3b00620362010c5d90bbe00c403d8b09181e008452783b9025635e47fd81a927462d2a010cc0f00422fb404e800921ba022400f40338ef61dd406b84288043177c0188c3b004202741dc803d013a293c0188b890066313499b835f018500ce0188b890cb200cc222403d981e00c404e83b9149e186c03d8b0902d624da010c505001200c403d8b091696008452783b920b217646074021969630ec03d8b091896176403c8aa101621e3c37b80c105da06fc0104031813e1e4c0498a4f0c5200f4018809b00b609541cc85370c8a06c202dc09b00d2027c3c98093149e18a4573803d1696016c03d8b09187602c485480bf035214ec733409381362d2c0538c3b0ba6024a053c09f00d2016c058913926d1027e04d8b4b00d22a8421f807b16122fb462580a7149e023428e930f09ea1a540d4929881374c34034c06900eb013c841406980ea30ec0628a4f04b201a2049c07b01362c2203ac07b16122d2c1c78093013a01d452780af0171024e5a58093149e01ec58480150137419c60740938012016c6268b4b00f62c243c9804117da312c5db86950042147404580151246303c06a92ad27fe18b44f381a910d238d412b92a705be4f32034c07b015a2c24091806900f62c2498680a280d302b403d8b0902461e4c049809f1695016e625843f2b1e111c06580c906c6228c5a5805b0136029c0eb905307a9016e03d8b09149e0d8c0048447071e06bc9758641261e2a8400a805b0df2303c315806905060522063c3630011003e007844481733964607409d8f5a00c45c4807b161218740698649126e53dc0778b4b035202e415d87df2152104c14182df23ea1e2ca86855921c100c606280e7013a01ec018409d8c3a012a018c61d16122fb406385a100622d2c0e292092782)))) (q (q (ReplayFast.packedGroup 6 0x5405980a916ea026a054c00f019202a407685210e520c2c34c40b38b3202ca068c015001e166406080d1002a030431381550c4a033c073808d0a3a13ec024413382aa05ea068c07b01a102de25a806d016e02a407684b500da0d7c09984050e5205cc0249467050650340a8c4e902d104ce03b92af009102a603683f5001a02a457280ca815301b41fa800d0c820fd400684b5015247dc02440f180da0fd4241800c813f019c0628039014612d4025809f26b6003c4e2806d24da1d949c94067818a00842d6405580f600cc040812900f612d401980cf01ce1dd43bd8df91ff6120424780ad001e4b741d6838d15ae10d402a404780e204ac04b40338c46189c03d87750072011c07880c502ce025404080d70066019a078c15701e204cc9308048808f188c3bd804701e2195c0e641338c52188c072865701e318b43bd80470c521dd403d80390f0e104c07880ed016203a4073926d085203ba078c7750c5a189c3c3841300f600e40ab80f10266178c0b4814b203a059a0a5c16900f64ab402980ca826701ec3138157026603ac3bd80470c4e025c062842902cd04ce075802281e3188c3bd804701ea073420280b924da10a405f40eb804222ea002c7510009036e07a8887017102ae2cc80aa81a325d425a40b786be009439440ab8baa25d425a80cb06be05cc39440999b62030a042c009187d019e93680c280bb0024068404f8b1e008a023c00900c20342011c1410185002602493a3035205649ce82df0012011c3818f830c5a005402e4009a73a0bd417982df073606f421a80090dfe02943148057004602142b08001009e069a02ed01f27ee03ca027c009001e0124027956d0f15013e55a8a0507fd011e004800f15aa0122004c6fd0012011c150939d1f060b7c02793490179013e3818a8d0091011e7138047028a05443168049009e13ec96a92610101013e024815100e6039c38280aa808f011c37e8061234612c4250877f08c22f2a023c793084e071c02787a906da092c02e8132801301ec028807302b2055c6cd800902be05843bf840d08160bcc3a9838d0ea2036c0b280992a1e07fc1d482688013055c0ac8067013e00243a7847b008d02ae03981510dfa039ca6282a1017a4f9416f814b064a27141ab80110e49011e37e804718524c2c353406782b2055c0b5405d884a08940c383150819006e2ee801b0ba601ec2ef810a8037047ca4489c10c46095403380f102e2017429b85db0bba03ac055959f2a56006c0fd83e1254602dc0b685c300d1019e08f82550c4607ec11283e100ce18fc1c141718f3a09541c29054824703b409180d8829f19ec34b92f102e60472063c15500d1012e01d806d007212d4936804b082624d2054c7910e0643fc3c4404b809600e4281404b880a01ac01d939100d900ee035804b01da0ad40548051019206bc9ff803a815301ac05480cb00ee053a054c0c700a2032403581af009603b400a8b290189012e02880c900d61bfc054879300963ccc01a80c5035e347a054c05702e205e4054417b81a6028c00441798196101401c8051019201acaed81af023e478c00a808b0216178c1f28261193505c6028817902ee101403b87a102e105e63c9804b006a57940b8842f0f0d05de0358f990195007e242801e82e71b6400f41718bf207420b6c5f903a50026307800882d7184400441658c2600220b1c61500110586327800882bf191c004415b8c6e00220acc1c50011055e30e800882ab186400440d38b42002202ac0390ae1014e492816880a3034c035805100ae101401c84b51f32032c02a80531f3d034e00a80c500a2015c2028039096a18a402580cb009201cc0078df3003e2494037c5e302d10146028800f00de005407680490012044c9dd406f82aa1c0c02a80cb00de034c202415580920144007903f01da01bc202804909f6002403a80cb01a73e64069806a80df03b4024806f001213ec02880fd9aea003a028c1450dfa03b401c84b500921c1400a80c50542577400492d527ca13d416f815b15ba0ca4028808b01f90416382806f2bba002201dc015018900360aa87031a5e055425a80490e121c1c18181250192101428b810501960d7c186830f007649b49c88887082e08f400641558606049402484b50192055c0658ad5001e1bec0aa4157880a1e4ca03886882ab0d7c37786771801053e7cc840480570e94083823720361124209835700560b7c02493e5017a53140078ae115a903f67668e27001d018e07480e501b23e6c03140b392ea003a050c29302d1018e90784130141017e245801e80731e5401c8083001e018c31e80b312de017a059c083001e0efc05e863d1b3e055400f40639bc2020c0078049077e02f431e90630862007c00a814e80bf01ec07780b112ce03b201cc3bf0c721e3c02f8083086a0e6c7ba840b01a209248fa803880bf018c37c805f01fa18e4ac785b508620f5416190230a0a02ca07ec5b516de1e5407e4039839e3edc08c803881fb055c218801f077e02f40248e7f01fa020c00786cf29ae4aca0abc63920c610c43c780f7184251143c14039a02a00e20a7c0df0d9e4bc202bc6ff00ad052e1d18b6c829302540b3901b00990286050844501d1051e079926701d90516a6280bc801f240c0074037920600da0a1c903036505064818142827b240c0f940879206) (q (ReplayFast.packedGroup 6 0x10461f803921d602b401380ae800f05a4933816900f602540a080c3000e042c0268ffb012e4e942354007801201cc007800900f6017404b8ffb0fbe047c1418007016a030a004c8ef000a002200bc65d045e11045624009801201ec0a38036801300a400483f500421f7c1418017003a006c0a080c300924eec27d84810a3a4b5404580bd177e134497b800e8053002401087df0506005c00e8049277613ec240848f25aa00a400740178012008400d801702ce43ac0374017801200841c7801b00f6005c022803f009a0eb43ef933702160a0c1ab8986808b028c019800900420e3c01f83ad023e01140d4816b09ea4e9c28e40458012005c01087df0506007448690a90826035c16f878b0e064e4c39380c306ae543201fc02124ce00de0b485e30035008603d80210226003c00b865500fa006a010c07b01da146c27a802127760122010c01700f600dc01980cb01da028c04f858d00d1006e03d8017003603b401b80c500ce00cc07580210b1a028c044401b803a012400d800f01be05cc978401b8012005c00e8049003600fc1c783ad023e059c32e8f99045e0134019804501861bf40fd8201085206a404584412152301c28e4045860604f201fc0eb0042197432b85b31bf2146c29085ad04160384316812d09ea13dc31a858d107a058c3e181a9261e023a00dc38f01d203cc1d6801b007e011400880bd298a04f407740459f624c840a280ee807f003c06f817314c1007603d8039096a007401f808100aa499c0b480a301a628b4034403f802e501c00e807b007212d4004838f075a047c02c809d00b6031c0d493bf121a1564838401d802e00e40738005010203ac2f1814a802f002401c807b002e12d405c80050102177c0228ffa802f013c843804f0092005c03b801d001e316401f8033001201ec076803f1ff6047c02885a9017a0094990405184a64b8201fc07b01da00fc004401d8f22002403d82e1003a03b401fcffb000a006a00ec049020a051200bc07b0012013c1818049080a039407d8ffb0fbe00fc141801d00a2003c37e9349017a4f94008801725a9014600e807b080a00243ef82830072043c01285d5012a43ac0a8401d80f6101400487df1ff600fc0278049003a4bc40028110803b0a0c07d80e50606003c37e9349017a1c149f292d5003a005e17584f9138a0a3c07f8016809f0124004807b11de013c20280e501ea02fc028835f05ce003c57a813d01a9013e004804900c601940778ffb000a047c03b84fb00f6013c09c811b0af6093c0d4927b03f1019603180770f22012400482e72152514c209942b1f821bc406e80e909fa10548fd8887051241fa031c07b019601dc02480ed09f600241fa812500da1e4437892c324d901462028967017d012e01c807b016e032a00ec0110e4500260048015003900de03d8176803b23bc00480b10072012c05680af039a007407c926d06be4e4c209940d0e0605a402880eb006d017e1c6930680a317b4027804922da1e2a025c009015e00e40568ae5004f260407c401d801202bc01c80ad11de03e493693930826012a004c0090162421c01c8049015a007405e93e50e0a4c8416f8727004a0d5c00782a11c4e101c191401d8072012407c8051039a02b4a62800f00be035c3b9801d091e00da00ec67b0a421a5c0458283065616dc1ab801d004e0ae4032872680bf0124a62800f0cf640740b4805f0a424bc434b808b02e60a0c03f90270a5d017e247805f0bda025a028c039015a01dc27d92d5017a531407e4045824e05a2004c075000a002403d8049007201149ce82df00a204a408593e511da02f2028d39d05be10d403d80510a1a012e38180a30f15011603d80510012012402293b109f6006c0314045801200e40224037800a025a014d3950179005661f800d074a001400a81410a0a042c6d8401b81e604ac06c4015800a003408d8098801b01ec00a800d00d6006c20282350141006e572800c802b0034035801500364d5c0ef40158cba1012006c0050196012c31680c500d601b41cd800d096a4e441af926d110e1014209815b203e06a40ec887108190036035800d002a08dc2ef8404802b11142099064801b0014025862d00d605a40858233283a07942028573010d001e01c828b001900162eb80050ba6001c1f0842b0f26029c22e4005800e005400285d30bb200a40a6812f292e02ca014c007000a174c90d85d5292e1602002c0070baa00142e9921b01061602002c005027600a42ec81370ba6001c08f85d500f616040b48a8f05060ec40464029800a04ec09b8007021a175400a86fb1552132c014919f1dde155c1808132800b1764003807b02a600542cc8037000a026a01bc0070106047c2e980150bb205a403d8037011b032c4928404800f01ec2eb8007001e17640b480150c3e02a40469139017d023605486270bb205a4312808d01da048c78a40a98c4e0054312806b019a036414580aa811b02340548520815702a425e40078bae001a01bcffb006d001e00a80d1001e001c08f88ef01b601b401c80aa81b73c547fd80ae81a3174c04285990136001c01c85d912c602142aa8015025e02ce32e80db017d0226044851a800f175c01c80068153175402f400781a2174c00a800f0baa17640b981690152040400380be815316642df84810baa003c068817300f6) (ReplayFast.packedGroup 4 0x49b444380130506050c9a4891f0005004e10483b1061a0c4c096833901c2024420f881b0f81004607c80c90dfe1bec02480af001e050c9368919082602f402f83aa800301ec01c80010dfe1bec0248017001e001c4b380c30bc6004a000c07b003a00cc01c80110196005c030840500a6029400c828311a623dc71b835705be04d409f84430892104c11783ff035210041c6800121e209dc016401980e6003c6bb80bd00320f9414c40198032031200bc07b009603c400740118fbe01e400e803300c2004401080bf0cae005c393862d0eca110a010cffb023e221c11781fb03524c3c024401180c201e4141801d006602ec07a828b001e247c9a480bd0cba0044117815d0211007601c807b001212d404280ad00f200e403d84b50fbe00e403d84b5071e030400380090506047400783e5123e177c05c8ffb023e197432b822f0c5a2afc07b85890aa60124960878a8027004c0a7401b8fbe011c1d8400b800e177c00480350146034c0bd80692362178c2e8922b001601c40e68f9901f1002e0518009006a034c03484f502f606a4024890d08261e2c3818043207e046424f800e800f001c57280070f22002400d800b0029006e03d801b0216001c0b4801d21d601c430280f8803b3fec04b401b800e1e440b4800900822b9401180090f22))) (q (ReplayFast.packedGroup 3 0x6c16f83f7044d001e2ef80068023001c7fd8011012d002e02480130b1a1d142c785910b260eb40048035000204ac09681030756002c05183f5002a01a418184f50de61bb419d80188027001c2d78505002500661358031215d004e000812b024204b400380030036002c038803d0bbe0354081816f02ea0f942f180930b5a038c32e8657003e08c43178131022e09ac74b4011886a0e6c02488ed082202f2001c00300f6032c2828006800701ec00080cb020e3fec07c40018012021400e81d500f6000406480f9000e00440018b9308260f94ae68073001e02f40128d77050621e2001c07b012e02bc1af80c90a2e) (q (ReplayFast.packedGroup 2 0x1c00080390006033c01781151ff602b4004805701724e946f84007807200040018503022a3fec00a80ac8007000401c807b0012000c01d8017001a0322001c0090092000c33d800f0df619f405e874323e1000e00080490006002c0268011000e02540a482372722104c22480c306ae2b8401586ef012e) (ReplayFast.packedGroup 0 0x183e70001000e8068001800a23bc01c80030a06)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35602 : (runProg 6 (evenMask 217) (s35602,get4 s35602 0) p35602).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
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
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h69 h84 h91 h94 h104 h107 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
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
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s35602 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z704 u94 94),Z4946,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5768,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6964,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩⟩,⟨⟨Z189,Z4071,Z189,Z189⟩,⟨Z859,Z5255,Z859,Z859⟩,⟨Z1712,Z6070,Z1712,Z1712⟩,⟨Z2530,(R Z7205 u28 28),Z2530,Z2530⟩⟩,⟨⟨(R u1 Z389 1),Z4531,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5401,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z1894,Z6590,Z1894,Z1894⟩,⟨(R Z2821 u117 117),Z7427,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z573,Z4793,Z573,Z573⟩,⟨Z1224,Z5635,Z1224,Z1224⟩,⟨(R u104 Z2077 104),Z6811,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u127 Z3257 127),(R (R Z7739 u28 28) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3611,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z742 71),Z4995,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u91 Z1580 91),(R Z5819 u117 117),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u126 Z2388 126),Z7042,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨Z291,Z4247,Z291,Z291⟩,⟨(R u84 Z903 84),Z5301,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1746,Z6202,Z1746,Z1746⟩,⟨(R Z2607 u116 116),Z7237,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z450,Z4627,Z450,Z450⟩,⟨Z1121,Z5521,Z1121,Z1121⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6715,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z2885,(R Z7491 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u108 Z590 108),Z4826,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u121 Z1279 121),Z5661,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z6846 u28 28) u116 116),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3318,(R Z7817 u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z780,Z5034,Z780,Z780⟩,⟨Z1614,(R Z5848 u117 117),Z1614,Z1614⟩,⟨(R u127 (R u107 Z2433 107) 127),Z7100,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩⟩,⟨⟨(R u7 Z315 7),Z4379,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z997 84),Z5350,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1787 u43 43),Z6354,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z7270 u116 116),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨Z478,Z4674,Z478,Z478⟩,⟨(R u7 Z1149 7),(R Z5568 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1990 7),Z6741,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),(R Z7591 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z631,Z4856,Z631,Z631⟩,⟨(R Z1340 u94 94),(R Z5689 u117 117),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6887,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3372⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3955,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z808,Z5203,Z808,Z808⟩,⟨(R Z1656 u94 94),Z5978,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2484,(R Z7156 u116 116),Z2484,Z2484⟩⟩,⟨⟨(R u7 Z336 7),Z4451,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1024,Z5374,Z1024,Z1024⟩,⟨Z1834,(R Z6486 u116 116),Z1834,Z1834⟩,⟨(R Z2689 u20 20),(R Z7322 u28 28),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R Z514 u27 27),Z4745,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1198,(R Z5594 u117 117),Z1198,Z1198⟩,⟨(R u104 Z2057 104),(R Z6783 u28 28),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R (R (R Z3043 u27 27) u43 43) u63 63),Z7653,(R (R (R Z3043 u27 27) u43 43) u63 63),(R (R (R Z3043 u27 27) u43 43) u63 63)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4889,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u91 (R u84 Z1425 84) 91),Z5729,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6906,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3517,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u7 Z713 7),Z4950,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5772,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2334,(R Z6994 u28 28),Z2334,Z2334⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4102,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z881,Z5269,Z881,Z881⟩,⟨Z1723,Z6102,Z1723,Z1723⟩,⟨(R u121 Z2547 121),Z7216,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4543,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1082,Z5406,Z1082,Z1082⟩,⟨Z1902,Z6618,Z1902,Z1902⟩,⟨Z2829,(R Z7446 u28 28),Z2829,Z2829⟩⟩,⟨⟨Z578,Z4797,Z578,Z578⟩,⟨Z1228,Z5641,Z1228,Z1228⟩,⟨(R u104 Z2081 104),(R Z6819 u28 28),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7751 u28 28),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z749 71),Z4999,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u91 Z1585 91),Z5825,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u126 Z2394 126),Z7052,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R Z295 u69 69),Z4271,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z907,Z5328,Z907,Z907⟩,⟨Z1754,(R Z6226 u116 116),Z1754,Z1754⟩,⟨(R Z2612 u116 116),Z7242,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z458,Z4637,Z458,Z458⟩,⟨(R Z1127 u94 94),Z5526,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u104 Z1954 104),Z6719,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z7546,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z599,Z4835,Z599,Z599⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),Z5667,(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,⟨(R u121 Z2128 121),(R Z6861 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3322,(R Z7830 u116 116),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3799,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z790,Z5042,Z790,Z790⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5857 u117 117),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z7112,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩⟩,⟨⟨(R u71 Z320 71),Z4403,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1004 84),Z5356,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1791 u43 43),Z6374,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2665 u123 123),(R Z7276 u116 116),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z482,Z4686,Z482,Z482⟩,⟨(R u71 Z1165 71),Z5574,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1996 7),Z6749,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2951 121),Z7605,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z641,Z4863,Z641,Z641⟩,⟨(R u91 Z1375 91),(R Z5694 u117 117),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z6891 u28 28),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3378⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3998,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z814 1),Z5223,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1666 1),Z5998,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u104 Z2489 104),(R Z7172 u116 116),(R u104 Z2489 104),(R u104 Z2489 104)⟩⟩,⟨⟨(R u7 Z342 7),Z4470,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1038,(R Z5378 u117 117),Z1038,Z1038⟩,⟨(R u104 Z1851 104),Z6506,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2731,(R Z7355 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z4749,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R Z1207 u20 20),Z5603,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u104 Z2062 104),Z6787,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),Z7672,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z680,(R Z4894 u117 117),Z680,Z680⟩,⟨Z1432,Z5738,Z1432,Z1432⟩,⟨(R u108 Z2280 108),Z6911,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3545,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z720 7),Z4979,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1499 u125 125),(R Z5779 u117 117),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2345 u125 125),Z7009,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨Z269,Z4115,Z269,Z269⟩,⟨(R Z888 u20 20),Z5274,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1730,(R Z6130 u28 28),Z1730,Z1730⟩,⟨Z2576,(R Z7225 u116 116),Z2576,Z2576⟩⟩,⟨⟨(R u65 Z422 65),Z4570,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5412 u117 117),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1921 u69 69) u117 117),Z6642,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨Z2857,(R Z7459 u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u108 Z582 108),Z4816,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u57 Z1244 57),Z5650,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2091 57),Z6831,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R (R Z7768 u28 28) u116 116),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3647,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z768,Z5013,Z768,Z768⟩,⟨(R u91 Z1590 91),(R Z5833 u117 117),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2423 u43 43),(R Z7072 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩⟩,⟨⟨(R u7 Z302 7),Z4286,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z940 u20 20),Z5340,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1758,Z6262,Z1758,Z1758⟩,⟨Z2623,(R Z7249 u28 28),Z2623,Z2623⟩⟩,⟨⟨Z462,Z4642,Z462,Z462⟩,⟨(R u7 Z1135 7),Z5530,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z1962 104),Z6724,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2913,(R Z7568 u28 28),Z2913,Z2913⟩⟩,⟨⟨Z615,Z4841,Z615,Z615⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5680,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6867 u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3825,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z798,Z5049,Z798,Z798⟩,⟨Z1642,(R Z5864 u117 117),Z1642,Z1642⟩,⟨(R u127 (R u107 Z2444 107) 127),Z7122,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4427,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1013 84),Z5360,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u107 Z1799 107),(R Z6410 u28 28),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2671,Z7282,Z2671,Z2671⟩⟩,⟨⟨Z486,Z4703,Z486,Z486⟩,⟨(R u71 Z1172 71),(R Z5582 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6757,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2962 121),Z7617,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z649 u69 69),Z4876,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R u91 Z1389 91) u123 123),Z5699,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R (R u107 Z2241 107) u123 123),Z6895,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3386⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4022,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u65 Z843 65),Z5245,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),(R Z6022 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u108 (R u104 Z2498 104) 108),Z7191,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4486,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1049,Z5392,Z1049,Z1049⟩,⟨(R u108 Z1859 108),(R Z6538 u28 28),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7377,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u107 (R u91 Z535 91) 107),Z4774,(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R u84 Z1213 84),Z5611,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u104 Z2069 104),(R Z6796 u28 28),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u126 Z3200 126),(R Z7696 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z689,Z4901,Z689,Z689⟩,⟨(R u84 Z1438 84),Z5744,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u108 Z2285 108),Z6925,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3550,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z733 71),Z4989,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1574 u27 27),(R Z5784 u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u126 Z2380 126),Z7021,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨Z287,(R Z4239 u117 117),Z287,Z287⟩,⟨Z895,Z5293,Z895,Z895⟩,⟨Z1740,Z6174,Z1740,Z1740⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7230,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u65 Z430 65),Z4582,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1108,Z5510,Z1108,Z1108⟩,⟨Z1931,(R Z6702 u116 116),Z1931,Z1931⟩,⟨(R u127 Z2868 127),Z7468,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z586,Z4821,Z586,Z586⟩,⟨(R u121 Z1271 121),Z5657,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6839 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3304 126),Z7800,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3663,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z776,Z5018,Z776,Z776⟩,⟨(R u127 Z1595 127),Z5840,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2429,Z7083,Z2429,Z2429⟩⟩,⟨⟨(R u7 Z308 7),Z4305,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z947 84),Z5346,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1762,Z6318,Z1762,Z1762⟩,⟨Z2651,(R Z7256 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z472,Z4655,Z472,Z472⟩,⟨(R u7 Z1143 7),Z5549,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1968,Z6732,Z1968,Z1968⟩,⟨(R Z2926 u116 116),Z7587,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z625,Z4846,Z625,Z625⟩,⟨(R Z1336 u94 94),Z5684,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u108 Z2173 108),(R Z6883 u116 116),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3353⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨Z803,Z5197,Z803,Z803⟩,⟨Z1652,Z5958,Z1652,Z1652⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),Z7145,(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u71 Z332 71),Z4439,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5368,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1818,Z6446,Z1818,Z1818⟩,⟨Z2678,Z7300,Z2678,Z2678⟩⟩,⟨⟨Z490,Z4734,Z490,Z490⟩,⟨Z1184,Z5590,Z1184,Z1184⟩,⟨(R u71 Z2019 71),Z6773,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7645 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z654,Z4881,Z654,Z654⟩,⟨(R (R u91 Z1393 91) u123 123),Z5705,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6902,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3415⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4042,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u65 Z851 65),Z5251,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1701 65),Z6046,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2509 57),(R Z7200 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4494,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1070 u69 69),Z5397,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1877,(R (R Z6562 u28 28) u116 116),Z1877,Z1877⟩,⟨(R u126 Z2813 126),(R Z7413 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z548,Z4787,Z548,Z548⟩,⟨(R u84 Z1220 84),Z5615,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u104 Z2073 104),(R Z6804 u116 116),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u126 Z3205 126),(R Z7716 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z699 u94 94),Z4931,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1464,Z5750,Z1464,Z1464⟩,⟨Z2295,Z6943,Z2295,Z2295⟩,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3503,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z705,Z4947,Z705,Z705⟩,⟨Z1485,Z5769,Z1485,Z1485⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6972 u28 28),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4083,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z864,Z5256,Z864,Z864⟩,⟨Z1713,Z6074,Z1713,Z1713⟩,⟨(R u121 Z2535 121),Z7208,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4535,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1076,Z5403,Z1076,Z1076⟩,⟨Z1895,(R Z6594 u116 116),Z1895,Z1895⟩,⟨Z2825,(R Z7432 u116 116),Z2825,Z2825⟩⟩,⟨⟨Z574,Z4794,Z574,Z574⟩,⟨(R u84 Z1225 84),Z5636,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u104 Z2078 104),Z6812,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),(R Z7741 u28 28),(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3613,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z745 71),Z4996,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1581,Z5820,Z1581,Z1581⟩,⟨(R u126 Z2390 126),(R Z7043 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨Z292,Z4262,Z292,Z292⟩,⟨(R u84 Z904 84),Z5305,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1750,Z6206,Z1750,Z1750⟩,⟨(R Z2608 u116 116),(R Z7238 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z452,Z4630,Z452,Z452⟩,⟨(R Z1123 u94 94),Z5522,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 Z1951 104),Z6716,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),Z7505,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u108 Z591 108),Z4830,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u121 Z1280 121),Z5664,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6856,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3319,Z7820,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3757,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z785,Z5036,Z785,Z785⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5850,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u127 Z2435 127),(R Z7105 u116 116),(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u7 Z316 7),Z4383,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z998 84),Z5352,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1788,Z6358,Z1788,Z1788⟩,⟨(R (R Z2661 u116 116) u123 123),Z7271,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨Z479,Z4675,Z479,Z479⟩,⟨(R u71 Z1158 71),Z5569,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1992 7),Z6742,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),(R Z7594 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z632,Z4857,Z632,Z632⟩,⟨(R u91 Z1370 91),Z5690,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6888,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3373⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3967,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z809,(R Z5204 u117 117),Z809,Z809⟩,⟨(R Z1658 u94 94),Z5986,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u108 (R u104 Z2485 104) 108),Z7157,(R u108 (R u104 Z2485 104) 108),(R u108 (R u104 Z2485 104) 108)⟩⟩,⟨⟨(R u7 Z337 7),Z4458,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1025,Z5375,Z1025,Z1025⟩,⟨(R u104 Z1845 104),(R Z6494 u28 28),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2690 u20 20),(R Z7333 u28 28),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R Z515 u43 43),Z4746,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1202,Z5595,Z1202,Z1202⟩,⟨(R u104 Z2058 104),Z6784,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3071,Z7660,Z3071,Z3071⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z4890 u117 117),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u91 Z1426 91),Z5730,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z6907 u28 28),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3519,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z714 7),Z4967,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5774,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2336,(R Z6995 u28 28),Z2336,Z2336⟩⟩,⟨⟨Z247,Z4103,Z247,Z247⟩,⟨Z882,Z5270,Z882,Z882⟩,⟨Z1724,Z6114,Z1724,Z1724⟩,⟨(R u121 Z2548 121),(R Z7217 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4545,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1088,(R Z5408 u117 117),Z1088,Z1088⟩,⟨Z1908,(R Z6622 u116 116),Z1908,Z1908⟩,⟨Z2848,(R Z7450 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u108 Z579 108),Z4813,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1232,(R Z5643 u117 117),Z1232,Z1232⟩,⟨(R u104 Z2082 104),Z6822,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R (R Z7752 u28 28) u116 116),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3642,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z751 71),Z5000,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u127 (R u91 Z1586 91) 127),Z5826,(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,⟨Z2396,Z7053,Z2396,Z2396⟩⟩,⟨⟨(R Z296 u69 69),Z4274,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z909,Z5333,Z909,Z909⟩,⟨Z1755,Z6230,Z1755,Z1755⟩,⟨Z2613,(R Z7246 u116 116),Z2613,Z2613⟩⟩,⟨⟨Z459,Z4638,Z459,Z459⟩,⟨(R Z1128 u94 94),Z5527,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1957,Z6720,Z1957,Z1957⟩,⟨(R u104 Z2907 104),Z7549,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨Z602,Z4836,Z602,Z602⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5668 u117 117),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2136,Z6862,Z2136,Z2136⟩,⟨Z3323,Z7831,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3800,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z795,(R Z5043 u117 117),Z795,Z795⟩,⟨Z1637,(R Z5858 u117 117),Z1637,Z1637⟩,⟨(R u107 Z2440 107),(R Z7116 u116 116),(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨(R u71 Z321 71),Z4410,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1007 84),Z5357,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u107 Z1793 107),Z6390,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2667,Z7277,Z2667,Z2667⟩⟩,⟨⟨Z483,Z4687,Z483,Z483⟩,⟨(R u71 Z1167 71),Z5575,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1997 7),Z6751,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2952 121),(R Z7610 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z644,(R Z4864 u117 117),Z644,Z644⟩,⟨(R u91 Z1379 91),Z5695,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u107 Z2226 107),Z6892,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3382⟩⟩,⟨⟨⟨Z141,Z4002,Z141,Z141⟩,⟨(R u1 Z817 1),Z5233,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1672 1),Z6002,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z7178 u28 28),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩⟩,⟨⟨(R u71 Z361 71),Z4473,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1041,Z5379,Z1041,Z1041⟩,⟨(R u108 Z1853 108),Z6522,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2735,(R Z7356 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u91 Z522 91),Z4768,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u84 Z1209 84),Z5606,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u104 Z2064 104),(R Z6791 u116 116),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),(R Z7690 u28 28),(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z683,Z4895,Z683,Z683⟩,⟨(R u84 Z1434 84),Z5740,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u108 Z2281 108),(R Z6915 u116 116),(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3546,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z722 7),Z4983,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1553,Z5780,Z1553,Z1553⟩,⟨(R Z2346 u125 125),(R Z7014 u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨Z270,Z4205,Z270,Z270⟩,⟨(R u84 Z891 84),Z5275,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1731,Z6138,Z1731,Z1731⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7226,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u65 Z424 65),Z4571,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5413 u117 117),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6646 u116 116),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2858,Z7461,Z2858,Z2858⟩⟩,⟨⟨Z583,Z4818,Z583,Z583⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5653,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u57 Z2093 57),Z6832,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7776,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3649,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z770,Z5015,Z770,Z770⟩,⟨(R u91 Z1591 91),Z5835,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2426 u43 43) u63 63),Z7074,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩⟩,⟨⟨(R u7 Z304 7),Z4291,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z941 u20 20) u27 27),Z5341,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1759,Z6266,Z1759,Z1759⟩,⟨Z2632,(R Z7250 u28 28),Z2632,Z2632⟩⟩,⟨⟨Z466,Z4643,Z466,Z466⟩,⟨(R u7 Z1137 7),Z5539,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z1963 104),Z6725,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u104 Z2914 104),Z7571,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z618,Z4842,Z618,Z618⟩,⟨Z1317,Z5681,Z1317,Z1317⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),Z6868,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3850,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z799,(R Z5052 u117 117),Z799,Z799⟩,⟨Z1649,Z5866,Z1649,Z1649⟩,⟨(R u127 (R u107 Z2446 107) 127),(R Z7126 u116 116),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩⟩,⟨⟨(R u71 Z329 71),Z4430,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1017 84),Z5361,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u107 Z1805 107),Z6418,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2672,(R Z7290 u116 116),Z2672,Z2672⟩⟩,⟨⟨Z487,(R Z4710 u117 117),Z487,Z487⟩,⟨(R u71 Z1174 71),Z5584,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6762 u116 116),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2963 121),(R Z7632 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z651 u69 69),Z4877,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5700,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6898,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3388⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4026,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u65 Z845 65),Z5247,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1695 65),Z6030,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u108 Z2499 108),(R Z7192 u28 28),(R u108 Z2499 108),(R u108 Z2499 108)⟩⟩,⟨⟨(R u71 Z365 71),Z4489,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1051,(R Z5393 u117 117),Z1051,Z1051⟩,⟨(R u108 (R u104 Z1862 104) 108),(R Z6542 u28 28),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7401 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u107 (R u91 Z538 91) 107),Z4776,(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R u84 Z1215 84),Z5612,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u104 Z2070 104),Z6798,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u126 Z3201 126),Z7705,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z691,Z4921,Z691,Z691⟩,⟨(R u84 Z1440 84),Z5745,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u108 Z2287 108),Z6935,(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3606,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z736 71),Z4991,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1577 u63 63),Z5786,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 Z2382 126),Z7039,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨Z288,Z4242,Z288,Z288⟩,⟨Z897,Z5295,Z897,Z897⟩,⟨Z1741,Z6178,Z1741,Z1741⟩,⟨Z2592,Z7231,Z2592,Z2592⟩⟩,⟨⟨(R u65 Z431 65),Z4583,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1112,Z5513,Z1112,Z1112⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R Z6710 u116 116),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u127 Z2869 127),(R Z7472 u116 116),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u108 Z587 108),(R Z4822 u117 117),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5658,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2115 121),(R Z6840 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3305 126),(R Z7801 u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3666,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z777,Z5019,Z777,Z777⟩,⟨(R u127 (R u91 Z1597 91) 127),Z5841,(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩,⟨(R u127 Z2430 127),Z7084,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R u7 Z309 7),Z4306,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u91 (R u84 Z948 84) 91),Z5347,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1763,Z6322,Z1763,Z1763⟩,⟨Z2652,Z7265,Z2652,Z2652⟩⟩,⟨⟨Z473,Z4665,Z473,Z473⟩,⟨(R u7 Z1145 7),Z5564,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1969,Z6735,Z1969,Z1969⟩,⟨(R u57 Z2939 57),(R Z7588 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z626,Z4847,Z626,Z626⟩,⟨(R Z1337 u94 94),Z5685,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u108 Z2175 108),Z6884,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3355⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3895,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z805,Z5198,Z805,Z805⟩,⟨(R Z1653 u94 94),Z5962,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R Z7150 u116 116),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4446,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5369 u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1821,Z6450,Z1821,Z1821⟩,⟨Z2680,(R Z7305 u116 116),Z2680,Z2680⟩⟩,⟨⟨Z491,Z4737,Z491,Z491⟩,⟨Z1191,Z5591,Z1191,Z1191⟩,⟨(R u71 Z2021 71),Z6780,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7646 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z657,Z4883,Z657,Z657⟩,⟨(R u91 Z1421 91),Z5710,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6903,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3422⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4043,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u65 Z853 65),Z5252,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1703 65),Z6054,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2512 57),Z7201,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4506,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5398,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1879,(R Z6566 u28 28),Z1879,Z1879⟩,⟨(R u126 Z2815 126),Z7416,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z551,Z4788,Z551,Z551⟩,⟨(R u84 Z1221 84),Z5629,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u104 Z2074 104),(R Z6808 u28 28),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u126 Z3207 126),Z7717,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z701 u94 94),Z4935,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5761,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2308,(R Z6944 u116 116),Z2308,Z2308⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3505,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z707 7),(R Z4948 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1487,(R Z5770 u117 117),Z1487,Z1487⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6975,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4091,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z869,Z5258,Z869,Z869⟩,⟨Z1714,Z6090,Z1714,Z1714⟩,⟨(R u121 Z2541 121),Z7209,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4539 u117 117),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1077,(R Z5404 u117 117),Z1077,Z1077⟩,⟨Z1897,Z6602,Z1897,Z1897⟩,⟨Z2826,Z7437,Z2826,Z2826⟩⟩,⟨⟨(R u108 Z576 108),(R Z4795 u117 117),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u84 Z1226 84),Z5638,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u104 Z2079 104),(R Z6816 u116 116),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),(R (R Z7746 u28 28) u116 116),(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3632,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z746 71),Z4997,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1582,Z5821,Z1582,Z1582⟩,⟨(R u126 Z2391 126),Z7046,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z293,Z4263,Z293,Z293⟩,⟨(R u84 Z905 84),(R Z5308 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1752,Z6210,Z1752,Z1752⟩,⟨(R Z2610 u116 116),Z7240,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z453,Z4631,Z453,Z453⟩,⟨(R Z1124 u94 94),Z5524,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u104 Z1952 104),Z6717,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7524 u28 28),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u108 Z592 108),Z4832,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1288,Z5665,Z1288,Z1288⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6857,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3320,(R Z7821 u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3765,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z787,Z5037,Z787,Z787⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5854,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u127 Z2437 127),Z7107,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u7 Z317 7),Z4391,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z999 84),Z5353,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1789 u43 43),(R Z6362 u28 28),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2663 u116 116) u123 123),Z7272,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨Z480,(R Z4679 u117 117),Z480,Z480⟩,⟨(R u71 Z1161 71),Z5570,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1993 7),Z6745,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),(R (R Z7595 u28 28) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z635,Z4860,Z635,Z635⟩,⟨(R u91 Z1372 91),Z5691,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6889,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3375⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3974,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z810,Z5205,Z810,Z810⟩,⟨Z1659,(R Z5990 u28 28),Z1659,Z1659⟩,⟨(R u108 Z2487 108),(R Z7161 u116 116),(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨(R u7 Z339 7),Z4462,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1030,Z5376,Z1030,Z1030⟩,⟨(R u108 Z1846 108),Z6498,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2691 u20 20),Z7337,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R Z4747 u117 117),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨(R Z1203 u20 20),Z5596,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u104 Z2059 104),Z6785,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),Z7667,(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4891,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u91 (R u84 Z1428 84) 91),Z5733,(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6909,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3521,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z716 7),Z4973,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5776,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2342 u125 125),(R (R Z6999 u28 28) u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨Z267,Z4110,Z267,Z267⟩,⟨Z884,Z5272,Z884,Z884⟩,⟨Z1726,Z6118,Z1726,Z1726⟩,⟨(R Z2556 u117 117),Z7220,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4562,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5409,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R Z1919 u69 69),Z6626,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2850 u63 63),(R (R Z7451 u28 28) u116 116),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z580,Z4814,Z580,Z580⟩,⟨Z1235,Z5645,Z1235,Z1235⟩,⟨Z2083,Z6823,Z2083,Z2083⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7753 u28 28),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3644,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z754,Z5009,Z754,Z754⟩,⟨(R u127 Z1588 127),Z5829,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2401,(R Z7058 u28 28),Z2401,Z2401⟩⟩,⟨⟨(R Z297 u69 69),Z4275,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z915,Z5335,Z915,Z915⟩,⟨Z1756,Z6250,Z1756,Z1756⟩,⟨Z2619,Z7247,Z2619,Z2619⟩⟩,⟨⟨Z460,Z4639,Z460,Z460⟩,⟨Z1129,(R Z5528 u117 117),Z1129,Z1129⟩,⟨Z1960,(R Z6721 u28 28),Z1960,Z1960⟩,⟨Z2908,Z7551,Z2908,Z2908⟩⟩,⟨⟨Z605,Z4838,Z605,Z605⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5669,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),Z6863,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3324,(R Z7832 u116 116),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z796,Z5044,Z796,Z796⟩,⟨Z1638,Z5860,Z1638,Z1638⟩,⟨(R u127 Z2441 127),(R Z7118 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u71 Z322 71),Z4415,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1008 84),Z5358,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1794,(R Z6394 u116 116),Z1794,Z1794⟩,⟨Z2668,Z7280,Z2668,Z2668⟩⟩,⟨⟨Z484,(R Z4695 u117 117),Z484,Z484⟩,⟨(R u71 Z1169 71),Z5578,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6754 u28 28),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2953 121),Z7611,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z646 u69 69),Z4865,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u91 Z1381 91),Z5696,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u107 Z2228 107),Z6893,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3384⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4011,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u1 Z823 1),Z5235,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1689 65),Z6006,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u104 Z2495 104),Z7189,(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨(R u71 Z362 71),Z4474,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1044,Z5380,Z1044,Z1044⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z6526 u116 116),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z7360 u28 28) u116 116),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u107 Z526 107),Z4770,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1210,Z5609,Z1210,Z1210⟩,⟨(R u104 Z2067 104),Z6794,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u108 Z3116 108),(R Z7691 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z685,Z4896,Z685,Z685⟩,⟨(R u84 Z1435 84),Z5741,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 Z2283 108),Z6916,(R u108 Z2283 108),(R u108 Z2283 108)⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3547,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z723 7),Z4985,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1555,Z5781,Z1555,Z1555⟩,⟨(R Z2347 u125 125),Z7016,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨Z272,Z4211,Z272,Z272⟩,⟨(R u84 Z892 84),Z5290,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1734,Z6142,Z1734,Z1734⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7227,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4575 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1103,Z5415,Z1103,Z1103⟩,⟨(R (R Z1923 u69 69) u117 117),Z6650,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u127 Z2859 127),Z7465,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z584,Z4819,Z584,Z584⟩,⟨(R u121 Z1268 121),Z5655,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2100 57),Z6833,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3301 126),Z7781,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3651,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z771,Z5016,Z771,Z771⟩,⟨(R u127 (R u91 Z1592 91) 127),Z5838,(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,⟨(R (R Z2427 u43 43) u63 63),Z7075,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4298 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z942 u20 20) u27 27),Z5342,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1760,Z6306,Z1760,Z1760⟩,⟨(R Z2636 u179 179),(R Z7251 u28 28),(R Z2636 u179 179),(R Z2636 u179 179)⟩⟩,⟨⟨Z467,Z4650,Z467,Z467⟩,⟨(R u7 Z1139 7),Z5540,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z1965 104),Z6728,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u104 Z2920 104),(R Z7578 u28 28),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z620,Z4843,Z620,Z620⟩,⟨Z1322,Z5682,Z1322,Z1322⟩,⟨(R u108 Z2164 108),(R Z6872 u116 116),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z800,Z5054,Z800,Z800⟩,⟨Z1650,(R Z5869 u117 117),Z1650,Z1650⟩,⟨Z2454,(R Z7130 u28 28),Z2454,Z2454⟩⟩,⟨⟨(R u71 Z330 71),Z4431,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5363,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u107 Z1808 107),Z6422,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2674,(R Z7292 u116 116),Z2674,Z2674⟩⟩,⟨⟨Z488,(R Z4715 u117 117),Z488,Z488⟩,⟨(R u71 Z1175 71),Z5587,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2016 71),Z6764,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7633 u28 28),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨Z652,(R Z4879 u117 117),Z652,Z652⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z5702 u117 117),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z6899 u116 116),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3390⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4030,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u65 Z847 65),Z5248,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1698 65),Z6034,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u104 Z2500 104),Z7194,(R u104 Z2500 104),(R u104 Z2500 104)⟩⟩,⟨⟨(R u71 Z366 71),Z4490,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1054,Z5394,Z1054,Z1054⟩,⟨Z1871,(R Z6546 u28 28),Z1871,Z1871⟩,⟨(R u126 Z2809 126),Z7404,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z546,Z4777,Z546,Z546⟩,⟨Z1217,(R Z5613 u117 117),Z1217,Z1217⟩,⟨(R u104 Z2071 104),Z6799,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u126 Z3202 126),(R Z7710 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z693,Z4925,Z693,Z693⟩,⟨Z1447,(R Z5747 u117 117),Z1447,Z1447⟩,⟨(R u108 Z2288 108),(R Z6936 u28 28),(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3609,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z739 71),Z4992,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1578 u27 27) u63 63),Z5817,(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨(R u126 Z2384 126),Z7040,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨Z289,Z4245,Z289,Z289⟩,⟨(R u84 Z901 84),Z5296,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1743,Z6186,Z1743,Z1743⟩,⟨Z2593,Z7232,Z2593,Z2593⟩⟩,⟨⟨Z436,Z4623,Z436,Z436⟩,⟨Z1114,Z5515,Z1114,Z1114⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6713,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R Z2874 u117 117),Z7473,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u108 Z588 108),Z4823,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5659 u117 117),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 Z2117 121),(R Z6841 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3306 126),Z7802,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3752,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z778,Z5029,Z778,Z778⟩,⟨(R u127 (R u91 Z1598 91) 127),Z5845,(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,⟨Z2431,Z7089,Z2431,Z2431⟩⟩,⟨⟨(R u7 Z312 7),Z4307,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z950 84),(R Z5348 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1764,Z6338,Z1764,Z1764⟩,⟨Z2655,Z7266,Z2655,Z2655⟩⟩,⟨⟨Z476,Z4666,Z476,Z476⟩,⟨(R u7 Z1146 7),Z5566,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1975,(R Z6738 u28 28),Z1975,Z1975⟩,⟨(R u57 Z2940 57),(R Z7589 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z628,Z4849,Z628,Z628⟩,⟨Z1338,Z5687,Z1338,Z1338⟩,⟨(R u108 Z2177 108),Z6885,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3357⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3931,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z806,Z5200,Z806,Z806⟩,⟨(R Z1654 u94 94),Z5970,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64) u176 176),Z7152,(R (R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64) u176 176),(R (R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z334,Z4447,Z334,Z334⟩,⟨(R (R u84 Z1022 84) u116 116),Z5370,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1822,(R Z6454 u28 28),Z1822,Z1822⟩,⟨Z2683,(R Z7310 u28 28),Z2683,Z2683⟩⟩,⟨⟨Z492,Z4739,Z492,Z492⟩,⟨Z1196,Z5592,Z1196,Z1196⟩,⟨(R u71 Z2022 71),Z6781,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7650 u28 28) u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z663,Z4884,Z663,Z663⟩,⟨(R u91 (R u84 Z1422 84) 91),Z5714,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6904,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3424⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4059,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u65 Z854 65),Z5253,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1704 65),Z6058,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2518 57),Z7203,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4514,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z5399 u117 117),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z1885,Z6570,Z1885,Z1885⟩,⟨(R u126 Z2816 126),(R Z7421 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z557,Z4789,Z557,Z557⟩,⟨Z1222,Z5630,Z1222,Z1222⟩,⟨(R u104 Z2075 104),Z6809,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),(R Z7734 u28 28),(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩,⟨⟨(R Z702 u94 94),Z4940,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5765,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2310,(R Z6949 u28 28),Z2310,Z2310⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3506,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z710 7),Z4949,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1490,Z5771,Z1490,Z1490⟩,⟨Z2325,Z6985,Z2325,Z2325⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4098,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z873,Z5266,Z873,Z873⟩,⟨Z1717,(R Z6094 u116 116),Z1717,Z1717⟩,⟨(R u121 Z2542 121),Z7214,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4542,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1079,Z5405,Z1079,Z1079⟩,⟨Z1899,Z6606,Z1899,Z1899⟩,⟨Z2828,(R Z7442 u116 116),Z2828,Z2828⟩⟩,⟨⟨Z577,Z4796,Z577,Z577⟩,⟨(R u84 Z1227 84),Z5640,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u104 Z2080 104),Z6818,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),(R Z7748 u28 28),(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z748 71),(R Z4998 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u127 Z1583 127),Z5823,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u126 Z2393 126),(R Z7051 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R Z294 u69 69),Z4270,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z906 84),Z5310,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1753,Z6222,Z1753,Z1753⟩,⟨Z2611,Z7241,Z2611,Z2611⟩⟩,⟨⟨Z456,(R Z4635 u117 117),Z456,Z456⟩,⟨(R Z1126 u94 94),Z5525,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 Z1953 104),Z6718,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z7532,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z593,Z4833,Z593,Z593⟩,⟨Z1296,Z5666,Z1296,Z1296⟩,⟨(R u121 Z2126 121),Z6860,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3321,Z7822,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3795,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z788,Z5040,Z788,Z788⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5855,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u107 Z2438 107),Z7111,(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨(R u71 Z319 71),Z4399,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1001 84),Z5355,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1790 u43 43),Z6370,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2664 u116 116) u123 123),Z7275,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨Z481,Z4683,Z481,Z481⟩,⟨(R u71 Z1163 71),Z5572,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1995 7),(R Z6746 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7596 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z637,Z4862,Z637,Z637⟩,⟨(R u91 Z1373 91),Z5693,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6890,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3376⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3995,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z811,Z5206,Z811,Z811⟩,⟨(R u1 Z1663 1),Z5994,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u104 Z2488 104),(R Z7170 u116 116),(R u104 Z2488 104),(R u104 Z2488 104)⟩⟩,⟨⟨(R u7 Z340 7),Z4463,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1032,Z5377,Z1032,Z1032⟩,⟨(R u108 (R u104 Z1849 104) 108),Z6502,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R Z2692 u20 20),Z7347,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z4748,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R Z1205 u20 20),Z5598,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u104 Z2061 104),Z6786,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7671 u116 116),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z679,Z4892,Z679,Z679⟩,⟨(R u91 (R u84 Z1429 84) 91),Z5736,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R u108 Z2279 108),Z6910,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3524,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z719 7),Z4977,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5777,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2344 u125 125),Z7002,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨Z268,Z4113,Z268,Z268⟩,⟨(R Z887 u20 20),(R Z5273 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1729,Z6126,Z1729,Z1729⟩,⟨Z2560,Z7221,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z421 65),Z4566,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5410,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6630,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u127 Z2856 127),Z7454,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u108 Z581 108),Z4815,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u57 Z1242 57),(R Z5648 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2089 57),(R Z6827 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 (R u126 Z3292 126) 127),(R (R Z7757 u28 28) u116 116),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩⟩,⟨⟨⟨Z35,Z3645,Z35,Z35⟩,⟨Z758,Z5010,Z758,Z758⟩,⟨(R u127 Z1589 127),Z5830,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2403,Z7069,Z2403,Z2403⟩⟩,⟨⟨(R Z298 u69 69),Z4283,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z938 u20 20) u27 27),Z5338,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1757,(R Z6254 u28 28),Z1757,Z1757⟩,⟨Z2620,(R Z7248 u28 28),Z2620,Z2620⟩⟩,⟨⟨Z461,Z4641,Z461,Z461⟩,⟨(R u7 Z1132 7),Z5529,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z1961 104),Z6723,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u104 Z2912 104),Z7567,(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨Z609,Z4839,Z609,Z609⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5670,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),Z6866,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3824,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z797,Z5045,Z797,Z797⟩,⟨Z1639,(R Z5863 u117 117),Z1639,Z1639⟩,⟨(R u127 Z2443 127),Z7121,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u71 Z327 71),Z4422,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1010 84),(R Z5359 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1797,Z6406,Z1797,Z1797⟩,⟨Z2669,(R Z7281 u116 116),Z2669,Z2669⟩⟩,⟨⟨Z485,Z4702,Z485,Z485⟩,⟨(R u71 Z1171 71),Z5579,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6756,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2961 121),(R Z7616 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z647 u69 69),Z4866,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u91 Z1384 91),(R Z5698 u117 117),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u107 Z2233 107),Z6894,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3385⟩⟩,⟨⟨⟨Z163,Z4019,Z163,Z163⟩,⟨(R u65 Z840 65),Z5237,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),Z6018,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u108 (R u104 Z2497 104) 108),Z7190,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩⟩,⟨⟨(R u71 Z363 71),Z4475,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1046,Z5390,Z1046,Z1046⟩,⟨(R u104 Z1857 104),(R Z6534 u28 28),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7370,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u107 (R u91 Z529 91) 107),Z4772,(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨Z1212,Z5610,Z1212,Z1212⟩,⟨(R u104 Z2068 104),Z6795,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R (R Z3119 u116 116) u123 123),(R (R Z7695 u28 28) u116 116),(R (R Z3119 u116 116) u123 123),(R (R Z3119 u116 116) u123 123)⟩⟩,⟨⟨Z687,(R Z4899 u117 117),Z687,Z687⟩,⟨(R u84 Z1437 84),(R Z5743 u117 117),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u108 Z2284 108),(R Z6922 u28 28),(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3548,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z725 7),Z4986,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1556,(R Z5783 u117 117),Z1556,Z1556⟩,⟨(R u126 Z2377 126),(R Z7020 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨Z285,Z4231,Z285,Z285⟩,⟨(R u84 Z894 84),Z5292,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1736,(R Z6162 u116 116),Z1736,Z1736⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7228 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u65 Z428 65),Z4578,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1105,Z5509,Z1105,Z1105⟩,⟨Z1924,(R Z6666 u116 116),Z1924,Z1924⟩,⟨(R u127 Z2860 127),(R Z7466 u116 116),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u108 Z585 108),Z4820,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u121 Z1270 121),Z5656,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2102 57),(R Z6837 u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3303 126),Z7797,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z774,(R Z5017 u117 117),Z774,Z774⟩,⟨(R u127 Z1594 127),(R Z5839 u117 117),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u107 Z2428 107),(R Z7080 u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4299 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u91 (R u84 Z945 84) 91),Z5344,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1761,(R Z6310 u28 28),Z1761,Z1761⟩,⟨(R Z2638 u179 179),(R (R Z7255 u28 28) u116 116),(R Z2638 u179 179),(R Z2638 u179 179)⟩⟩,⟨⟨Z470,Z4654,Z470,Z470⟩,⟨(R u7 Z1141 7),Z5548,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z1966 104),(R Z6729 u116 116),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u104 Z2924 104),Z7581,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨Z621,Z4844,Z621,Z621⟩,⟨Z1328,(R Z5683 u117 117),Z1328,Z1328⟩,⟨(R u108 Z2166 108),(R Z6881 u116 116),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z801,Z5196,Z801,Z801⟩,⟨Z1651,Z5954,Z1651,Z1651⟩,⟨(R (R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64) u176 176),(R (R Z7135 u28 28) u116 116),(R (R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64) u176 176),(R (R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u71 Z331 71),Z4438,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5366,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1814,(R Z6442 u116 116),Z1814,Z1814⟩,⟨Z2677,(R Z7297 u28 28),Z2677,Z2677⟩⟩,⟨⟨Z489,Z4723,Z489,Z489⟩,⟨Z1182,Z5588,Z1182,Z1182⟩,⟨(R u71 Z2018 71),(R Z6769 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7636,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z653,Z4880,Z653,Z653⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5703 u117 117),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6900,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3413⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4038,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u65 Z849 65),Z5250,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),Z6042,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2507,Z7195,Z2507,Z2507⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4491,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1060,Z5395,Z1060,Z1060⟩,⟨Z1874,(R Z6558 u28 28),Z1874,Z1874⟩,⟨(R u126 Z2812 126),(R Z7409 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z547,Z4782,Z547,Z547⟩,⟨(R u84 Z1219 84),Z5614,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u104 Z2072 104),Z6800,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u126 Z3204 126),Z7712,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z696,Z4927,Z696,Z696⟩,⟨Z1461,(R Z5748 u117 117),Z1461,Z1461⟩,⟨(R u108 Z2294 108),Z6939,(R u108 Z2294 108),(R u108 Z2294 108)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3610,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z740 71),Z4994,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1579 u27 27) u63 63),Z5818,(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨(R u126 Z2386 126),Z7041,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨Z290,Z4246,Z290,Z290⟩,⟨(R u84 Z902 84),Z5298,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1744,(R Z6194 u28 28),Z1744,Z1744⟩,⟨Z2596,(R Z7236 u116 116),Z2596,Z2596⟩⟩,⟨⟨Z440,Z4626,Z440,Z440⟩,⟨Z1118,Z5519,Z1118,Z1118⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6714,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2878,(R Z7477 u116 116),Z2878,Z2878⟩⟩,⟨⟨Z589,Z4824,Z589,Z589⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5660,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 Z2119 121),(R Z6845 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3317,(R Z7815 u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3754,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z779,Z5033,Z779,Z779⟩,⟨Z1606,(R Z5847 u117 117),Z1606,Z1606⟩,⟨(R u107 Z2432 107),(R Z7097 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩⟩,⟨⟨(R u7 Z314 7),Z4371,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u91 (R u84 Z952 84) 91),Z5349,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1768,(R Z6342 u116 116),Z1768,Z1768⟩,⟨Z2658,Z7269,Z2658,Z2658⟩⟩,⟨⟨Z477,Z4667,Z477,Z477⟩,⟨(R u7 Z1148 7),Z5567,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1977,Z6740,Z1977,Z1977⟩,⟨(R u57 Z2941 57),(R Z7590 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z629,Z4854,Z629,Z629⟩,⟨(R Z1339 u94 94),Z5688,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2187,Z6886,Z2187,Z2187⟩,Z3359⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3935,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z807,Z5201,Z807,Z807⟩,⟨(R Z1655 u94 94),Z5974,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u104 Z2482 104),Z7155,(R u104 Z2482 104),(R u104 Z2482 104)⟩⟩,⟨⟨(R u7 Z335 7),Z4450,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1023,Z5371,Z1023,Z1023⟩,⟨Z1828,Z6466,Z1828,Z1828⟩,⟨(R Z2688 u20 20),Z7314,(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨Z493,Z4743,Z493,Z493⟩,⟨Z1197,Z5593,Z1197,Z1197⟩,⟨(R u71 Z2023 71),Z6782,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3020 57),(R Z7651 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4887,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u91 Z1423 91),Z5715,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6905,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3425⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4067,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u65 Z856 65),(R Z5254 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1706,(R Z6062 u28 28),Z1706,Z1706⟩,⟨(R u57 Z2524 57),Z7204,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z387,Z4530,Z387,Z387⟩,⟨(R (R Z1074 u69 69) u117 117),Z5400,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1893,Z6574,Z1893,Z1893⟩,⟨(R u126 Z2818 126),(R Z7424 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4791,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z1223,Z5632,Z1223,Z1223⟩,⟨(R u104 Z2076 104),Z6810,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z3247 127),(R Z7735 u28 28),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R Z703 u94 94),Z4944,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5766,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6961 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3500⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35602 ok35602)
