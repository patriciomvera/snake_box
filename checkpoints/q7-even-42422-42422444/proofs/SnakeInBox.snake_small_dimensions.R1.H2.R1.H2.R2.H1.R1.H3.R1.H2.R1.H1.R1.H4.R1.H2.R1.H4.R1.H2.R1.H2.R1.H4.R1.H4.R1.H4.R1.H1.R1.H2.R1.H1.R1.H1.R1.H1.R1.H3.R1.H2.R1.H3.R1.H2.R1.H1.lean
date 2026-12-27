import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s33335 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539325) (lf 7674737337554715590692) (lf 155653)) (node (lf 123708011454623) (lf 9150404808059149271080) (lf 123708011454623) (lf 123708011454623)) (node (lf 118211393151171) (lf 12885721152) (lf 118211393151171) (lf 118211393151171)) (node (lf 136904835915945) (lf 7453151215494289850380) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 614411) (lf 864791193073483830) (lf 1071984266072408106) (lf 614411)) (node (lf 2751782949) (lf 954868685662060588) (lf 2751782949) (lf 2751782949)) (node (lf 7449731143) (lf 9150621006130030886998) (lf 7449731143) (lf 7449731143)) (node (lf 958517) (lf 7674755338759085572108) (lf 958517) (lf 958517))) (node (node (lf 14161207443) (lf 1080981567642140758) (lf 1071984269562069086) (lf 14161207443)) (node (lf 3691421747) (lf 1080980470881976372) (lf 3691421747) (lf 3691421747)) (node (lf 122610110881943) (lf 972881981371777086) (lf 122610110881943) (lf 122610110881943)) (node (lf 3277079) (lf 7010510428015306260502) (lf 3277079) (lf 3277079))) (node (node (lf 6862900449933387776138) (lf 7527091322972686172188) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911211163) (lf 136351656640566) (lf 105015911211163) (lf 105015911211163)) (node (lf 8265145767599913156766) (lf 8191093033839028895752) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3293515) (lf 1044939577489866778) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1204359) (lf 10470121500) (lf 1044928583178731558) (lf 1204359)) (node (lf 12013838499) (lf 9150503887250951602216) (lf 12013838499) (lf 12013838499)) (node (lf 5436383241) (lf 119860458373196) (lf 5436383241) (lf 5436383241)) (node (lf 130857656139946) (lf 6125012663782550487052) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 7527046286980976582794) (lf 1080963975456096310) (lf 1044946176975650878) (lf 7527046286980976582794)) (node (lf 32438747504683) (lf 1117009267364134956) (lf 32438747504683) (lf 32438747504683)) (node (lf 6510223439) (lf 1080987063388242016) (lf 6510223439) (lf 6510223439)) (node (lf 1693419988264583256) (lf 7453178241490100633620) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14295474325) (lf 1080990363735162982) (lf 14295474325) (lf 14295474325)) (node (lf 3557072917) (lf 9150666023434607001652) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769431) (lf 1044912088490803208) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293473) (lf 7674728322658879438870) (lf 3293473) (lf 3293473))) (node (node (lf 10478020865789331144716) (lf 8265006121918684200988) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564735) (lf 981901279482298426) (lf 1564735) (lf 1564735)) (node (lf 123710025179297) (lf 7969759126551875895304) (lf 123710025179297) (lf 123710025179297)) (node (lf 3318163) (lf 7453223284083444187168) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 1116985075625295912) (lf 8191246172719034187814) (lf 2483134469)) (node (lf 95119098552483) (lf 1116985074618499112) (lf 95119098552483) (lf 95119098552483)) (node (lf 129207314768067) (lf 1080981572541087830) (lf 129207314768067) (lf 129207314768067)) (node (lf 1080995317913796814) (lf 1044923083875680268) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1695883) (lf 116561118552128) (lf 8191291225207982391364) (lf 1695883)) (node (lf 33538124898341) (lf 7084369478396991160372) (lf 33538124898341) (lf 33538124898341)) (node (lf 1080987069898653840) (lf 131956831289446) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3219847) (lf 7305793440084505690132) (lf 3219847) (lf 3219847))) (node (node (lf 100615985488019) (lf 7084306414808068325404) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642742935) (lf 105565330604086) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765696389844703002650) (lf 7305586267904576503816) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3309867) (lf 1044949472826228758) (lf 3309867) (lf 3309867))) (node (node (lf 6375612447) (lf 117658213859356) (lf 6375612447) (lf 6375612447)) (node (lf 4362575905) (lf 9150593969139103825978) (lf 4362575905) (lf 4362575905)) (node (lf 15772442787) (lf 1044942874816839688) (lf 15772442787) (lf 15772442787)) (node (lf 3391851) (lf 7453367399271520305184) (lf 3391851) (lf 3391851)))) (node (node (node (lf 188423) (lf 819754097556504628) (lf 1044939578563608618) (lf 188423)) (node (lf 56628540203047) (lf 6863008545114027376684) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027432139) (lf 1736804) (lf 14027432139) (lf 14027432139)) (node (lf 974947) (lf 7674611223571009454092) (lf 974947) (lf 974947))) (node (node (lf 10805715081) (lf 117661972357206) (lf 8781623065464292442182) (lf 10805715081)) (node (lf 7449600047) (lf 102266661453876) (lf 7449600047) (lf 7449600047)) (node (lf 14295916693) (lf 127552745070604) (lf 14295916693) (lf 14295916693)) (node (lf 3244301) (lf 7305604289999667413014) (lf 3244301) (lf 3244301))) (node (node (lf 118757994446996) (lf 9150359765465805717532) (lf 118757994446996) (lf 118757994446996)) (node (lf 8120705065) (lf 8265105215404137693238) (lf 8120705065) (lf 8120705065)) (node (lf 1745101) (lf 8781343808202534502408) (lf 1745101) (lf 1745101)) (node (lf 3244351) (lf 1044925283838492698) (lf 3244351) (lf 3244351))) (node (node (lf 14966841503) (lf 9150359772062875484200) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 1008922877649223744) (lf 1613893) (lf 1613893)) (node (lf 135805324288199) (lf 8781587002582412951560) (lf 135805324288199) (lf 135805324288199)) (node (lf 3539315) (lf 7453232293481722200100) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 155659) (lf 810733704162213916) (lf 8191264186018032074788) (lf 155659)) (node (lf 106113677893777) (lf 8264979106917989695528) (lf 106113677893777) (lf 106113677893777)) (node (lf 963883583311200390) (lf 128655746220096) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131957033582760) (lf 1044916486805815308) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 1663115) (lf 116560447463478) (lf 7969876249829001691198) (lf 1663115)) (node (lf 1333088032240467976) (lf 8633941012189639344172) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14966989007) (lf 131955757547606) (lf 14966989007) (lf 14966989007)) (node (lf 8121147447) (lf 8781559983183671934988) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 1008926172627337306) (lf 1220629) (lf 1220629)) (node (lf 12550840499) (lf 8486466143189543338036) (lf 12550840499) (lf 12550840499)) (node (lf 122609976631495) (lf 127557845344344) (lf 122609976631495) (lf 122609976631495)) (node (lf 3195163) (lf 8191102048734865047574) (lf 3195163) (lf 3195163))) (node (node (lf 8043618172539877081226) (lf 9150404801462079504412) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 102816283967642) (lf 8486367067296275890234) (lf 102816283967642) (lf 102816283967642)) (node (lf 1004422578034032798) (lf 7231871349203642138632) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3457357) (lf 7453376403172240179226) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1335435) (lf 819747500486737960) (lf 7969849215037097885734) (lf 1335435)) (node (lf 15235080355) (lf 1008922876038610984) (lf 15235080355) (lf 15235080355)) (node (lf 1477229061658427400) (lf 13691027532) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 1957999) (lf 7453178237092054122508) (lf 1957999) (lf 1957999))) (node (node (lf 385041) (lf 12214951990) (lf 8781587032269226901566) (lf 385041)) (node (lf 90068884532267570048622602) (lf 119858310889516) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7584096337) (lf 9150621011627589025888) (lf 7584096337) (lf 7584096337)) (node (lf 16712122584) (lf 6125039689778361270292) (lf 16712122584) (lf 16712122584))) (node (node (lf 99516339626117) (lf 1117021359777448042) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148162708) (lf 7527109351664846848054) (lf 12148162708) (lf 12148162708)) (node (lf 14564384981) (lf 7231790284410349322248) (lf 14564384981) (lf 14564384981)) (node (lf 3309861) (lf 7453376400973216923670) (lf 3309861) (lf 3309861))) (node (node (lf 86322065875085) (lf 9150449837458353291292) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732417495893667069982) (lf 1080980471284629562) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101206689) (lf 7305766411889671651336) (lf 15101206689) (lf 15101206689)) (node (lf 3440993) (lf 7305658338692754096160) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9463472261) (lf 11275427880) (lf 8191264187117543702566) (lf 9463472261)) (node (lf 95119098552453) (lf 128654135607336) (lf 95119098552453) (lf 95119098552453)) (node (lf 8634058123378647646346) (lf 1035947775290556506) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1974385) (lf 7305649320498383061004) (lf 1974385) (lf 1974385))) (node (node (lf 927828394321723526) (lf 1008911878976176192) (lf 8781623064364780814404) (lf 927828394321723526)) (node (lf 1351112876580225036) (lf 819754094939258932) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 14430150867) (lf 136355548954736) (lf 14430150867) (lf 14430150867)) (node (lf 3318163) (lf 7674737328758622568468) (lf 3318163) (lf 3318163))) (node (node (lf 10805764245) (lf 8855193845887406506012) (lf 10805764245) (lf 10805764245)) (node (lf 1107989974220161174) (lf 8633995060882726027318) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14698569883) (lf 8191029983444245594120) (lf 14698569883) (lf 14698569883)) (node (lf 3391797) (lf 8781623039076013375510) (lf 3391797) (lf 3391797))) (node (node (lf 4228112407) (lf 1035913683048103964) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 12483067962) (lf 4765294659) (lf 4765294659)) (node (lf 1603345245797105700) (lf 7969885227341442498568) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3285391) (lf 7674737335355692335136) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1237127) (lf 116560313245748) (lf 7453376411968333201450) (lf 1237127)) (node (lf 88859811120685952419553286) (lf 8264961094718503436332) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027432077) (lf 15436775526) (lf 14027432077) (lf 14027432077)) (node (lf 811091) (lf 7674701295563557027852) (lf 811091) (lf 811091))) (node (node (lf 14027071633) (lf 14228185188) (lf 1044949476315889738) (lf 14027071633)) (node (lf 12953428113) (lf 8265006135112823734324) (lf 12953428113) (lf 12953428113)) (node (lf 14295802005) (lf 936836691678330912) (lf 14295802005) (lf 14295802005)) (node (lf 3211535) (lf 6272613643467817746454) (lf 3211535) (lf 3211535))) (node (node (lf 1269787) (lf 7084360458003596869660) (lf 1269787) (lf 1269787)) (node (lf 1405189058732671016) (lf 981884781036519478) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 1826911) (lf 7305631303900850290696) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 7305658335394219212826) (lf 3547567) (lf 3547567))) (node (node (lf 35736342732817) (lf 7527082322370501181480) (lf 35736342732817) (lf 35736342732817)) (node (lf 954875284410613892) (lf 14228652096) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 127008828350631) (lf 1044957168468213768) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424633) (lf 8781397866791225835556) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548883) (lf 116558702632988) (lf 8191291207615796346916) (lf 548883)) (node (lf 15101075617) (lf 954868685393625128) (lf 15101075617) (lf 15101075617)) (node (lf 8486466157489704943750) (lf 1035944476218802252) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 6051207673089068548108) (lf 1925227) (lf 1925227))) (node (node (lf 81000833945388945089052676) (lf 981884783385329718) (lf 7453376422963449479230) (lf 81000833945388945089052676)) (node (lf 15637749927) (lf 954875282731925548) (lf 15637749927) (lf 15637749927)) (node (lf 16040714443) (lf 14630551642) (lf 16040714443) (lf 16040714443)) (node (lf 16712130791) (lf 1044957168736649228) (lf 16712130791) (lf 16712130791))) (node (node (lf 1243022085866012676) (lf 14630838362) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12282388643) (lf 9150593965840568942644) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061571270) (lf 5903588682303826657288) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326235) (lf 7969759134248457289750) (lf 3326235) (lf 3326235))) (node (node (lf 33537319477275) (lf 8264979100320919928860) (lf 33537319477275) (lf 33537319477275)) (node (lf 4094124077) (lf 105565599039546) (lf 4094124077) (lf 4094124077)) (node (lf 53332689952801) (lf 7969741112153366380552) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473751) (lf 1044946174559731738) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1597603) (lf 116559507972136) (lf 7305793449980110340134) (lf 1597603)) (node (lf 1351717) (lf 1080980470076669992) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 9150639015030982262860) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110620845065368920025317422) (lf 6051252709085342334988) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 647199) (lf 116560715931706) (lf 1071984267414585406) (lf 647199)) (node (lf 129205167038635) (lf 1116987273641754668) (lf 129205167038635) (lf 129205167038635)) (node (lf 132506252353743) (lf 9150666047623862812768) (lf 132506252353743) (lf 132506252353743)) (node (lf 1007707) (lf 1044925283435839508) (lf 1007707) (lf 1007707))) (node (node (lf 10256632915856606773254) (lf 16107266160) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4228309031) (lf 837769592960401462) (lf 4228309031) (lf 4228309031)) (node (lf 15101272277) (lf 1044916486537379848) (lf 15101272277) (lf 15101272277)) (node (lf 3260711) (lf 1044943975268007958) (lf 3260711) (lf 3260711))) (node (node (lf 10805813397) (lf 112160655638556) (lf 10805813397) (lf 10805813397)) (node (lf 105015911309471) (lf 9150548933142830039098) (lf 105015911309471) (lf 105015911309471)) (node (lf 6913040483) (lf 8191210127429340741640) (lf 6913040483) (lf 6913040483)) (node (lf 3375461) (lf 8781397864592202580000) (lf 3375461) (lf 3375461)))) (node (node (node (lf 10000375941) (lf 116559776374828) (lf 8191291208715307974694) (lf 10000375941)) (node (lf 810742502202319010) (lf 6862999537914772619308) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 44535388921869) (lf 1035951073825439840) (lf 44535388921869) (lf 44535388921869)) (node (lf 202317723713616) (lf 1044925282898968588) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 5435957261) (lf 12886040640) (lf 8191264204709729747014) (lf 5435957261)) (node (lf 11611234445) (lf 7084387492795500675124) (lf 11611234445) (lf 11611234445)) (node (lf 14698602707) (lf 972852294557827080) (lf 14698602707) (lf 14698602707)) (node (lf 3383707) (lf 8191291198819703324692) (lf 3383707) (lf 3383707))) (node (node (lf 14563942551) (lf 6715389547731715719196) (lf 14563942551) (lf 14563942551)) (node (lf 3691421737) (lf 981901279213862966) (lf 3691421737) (lf 3691421737)) (node (lf 999919527894007962) (lf 6051225685288554807304) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211577) (lf 7010483408616565243930) (lf 3211577) (lf 3211577))) (node (node (lf 10805829783) (lf 126454307012636) (lf 10805829783) (lf 10805829783)) (node (lf 14161584323) (lf 128655343566906) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 7674755336560062316552) (lf 61029808136231) (lf 61029808136231)) (node (lf 3441009) (lf 1044946174962384928) (lf 3441009) (lf 3441009)))) (node (node (node (lf 2751602697) (lf 1008905281906409524) (lf 7674755355251759988778) (lf 2751602697)) (node (lf 127005875314855) (lf 954865387127128108) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436465227) (lf 16107864176) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 7453367388276404027404) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 131955623518320) (lf 1044957172897398858) (lf 1812127763)) (node (lf 16174620817) (lf 105565196386356) (lf 16174620817) (lf 16174620817)) (node (lf 52232775720983) (lf 909818392448942118) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326223) (lf 1044923084546768918) (lf 3326223) (lf 3326223))) (node (node (lf 50031738740763) (lf 8264952078723155656732) (lf 50031738740763) (lf 50031738740763)) (node (lf 33539064422427) (lf 123157516910646) (lf 33539064422427) (lf 33539064422427)) (node (lf 105784551419033653416149022) (lf 8781370829800298774536) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3342663) (lf 1044926383350136858) (lf 3342663) (lf 3342663))) (node (node (lf 10625756967207516225564) (lf 98967321215016) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 116561924366468) (lf 8265123235300205346880) (lf 116561924366468) (lf 116561924366468)) (node (lf 9076870068535266394310) (lf 5682263784414951669772) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3187075) (lf 7969849213937586257956) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 1053928084040663068) (lf 1044957170347261988) (lf 1138821)) (node (lf 2885984291) (lf 954875282463490088) (lf 2885984291) (lf 2885984291)) (node (lf 5973352519) (lf 14228750412) (lf 5973352519) (lf 5973352519)) (node (lf 13355992207350703931434) (lf 7453160222693544607756) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 112711552835717) (lf 100064887078966) (lf 1044943977952362558) (lf 112711552835717)) (node (lf 128104447385737) (lf 1008922876307046444) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092566125297862) (lf 9150666044325327929434) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577781943) (lf 7453160227091591118868) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516339626131) (lf 15033491552) (lf 99516339626131) (lf 99516339626131)) (node (lf 6863008549520194945170) (lf 12080414772) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798002144061472918) (lf 7305541231908302716936) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178785) (lf 8191210135125922136086) (lf 3178785) (lf 3178785))) (node (node (lf 33537319477261) (lf 9150422815860589019164) (lf 33537319477261) (lf 33537319477261)) (node (lf 4362575901) (lf 918836585276473402) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401457250336) (lf 7231889363602151653384) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3440987) (lf 1044953871141240858) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1409359877) (lf 1035920282332479528) (lf 1044942876830105638) (lf 1409359877)) (node (lf 55528894341157) (lf 119858042454056) (lf 55528894341157) (lf 55528894341157)) (node (lf 129206509478091) (lf 136353133035596) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507192090831) (lf 7231844329804901122060) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1187975) (lf 1116994971229945914) (lf 1044943978355015748) (lf 1187975)) (node (lf 1053944578930204810) (lf 128654404042796) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1008921229322190992) (lf 15435874404) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 208915397509180) (lf 7453250299084138692628) (lf 208915397509180) (lf 208915397509180))) (node (node (lf 12282159251) (lf 6346436651858344083484) (lf 12282159251) (lf 12282159251)) (node (lf 34638307581975) (lf 8265006136212335362102) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 6124994647185017716744) (lf 1794139) (lf 1794139)) (node (lf 3162411) (lf 1044946174291296278) (lf 3162411) (lf 3162411))) (node (node (lf 1302559) (lf 1053958871507091484) (lf 1302559) (lf 1302559)) (node (lf 105565935550622) (lf 9150566947541339553850) (lf 105565935550622) (lf 105565935550622)) (node (lf 15772475619) (lf 7453367386077380771848) (lf 15772475619) (lf 15772475619)) (node (lf 3506533) (lf 7674701306558673305632) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221666949) (lf 1116987274648551468) (lf 1044957170481479718) (lf 13221666949)) (node (lf 810742502202318980) (lf 8264952087519248678956) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1495239061920104460) (lf 15034122336) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16175194321) (lf 7674593209172499939340) (lf 16175194321) (lf 16175194321))) (node (node (lf 9731940489) (lf 1008918476045942860) (lf 8191291226307494019142) (lf 9731940489)) (node (lf 4228243499) (lf 837768493448773684) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 765688910319009804) (lf 14698569875) (lf 14698569875)) (node (lf 3260681) (lf 5903651740395191353366) (lf 3260681) (lf 3260681))) (node (node (lf 14563844233) (lf 954857689471877148) (lf 14563844233) (lf 14563844233)) (node (lf 8120623145) (lf 1053958873251921974) (lf 8120623145) (lf 8120623145)) (node (lf 1794205) (lf 7453178234893030866952) (lf 1794205) (lf 1794205)) (node (lf 3359035) (lf 8781370839695903424538) (lf 3359035) (lf 3359035))) (node (node (lf 12819095707) (lf 136349911810076) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 954875284074102848) (lf 15235342531) (lf 15235342531)) (node (lf 128108608643239) (lf 8781559980984648679432) (lf 128108608643239) (lf 128108608643239)) (node (lf 3359091) (lf 1044957170078826528) (lf 3359091) (lf 3359091)))) (node (node (node (lf 756683911430455428) (lf 12080701492) (lf 8781559999676346351658) (lf 756683911430455428)) (node (lf 8486322021408760414342) (lf 8633913990591875072044) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5302214727) (lf 123159664394326) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 8781532961585907662860) (lf 1728691) (lf 1728691))) (node (node (lf 12013707411) (lf 1736839) (lf 8781650092559614853200) (lf 12013707411)) (node (lf 131952939434128) (lf 963886880570130484) (lf 131952939434128) (lf 131952939434128)) (node (lf 119311441748167) (lf 909820591069544490) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293461) (lf 7674584207470803320854) (lf 3293461) (lf 3293461))) (node (node (lf 102814874558611) (lf 9150395794262824747036) (lf 102814874558611) (lf 102814874558611)) (node (lf 94905178124558541550665754) (lf 9150620988537844842550) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025162911) (lf 7305649318299359805448) (lf 123710025162911) (lf 123710025162911)) (node (lf 3490121) (lf 8781415875692177211418) (lf 3490121) (lf 3490121))) (node (node (lf 10805829789) (lf 954863187835404328) (lf 10805829789) (lf 10805829789)) (node (lf 6912925767) (lf 9150593972437638709312) (lf 6912925767) (lf 6912925767)) (node (lf 9076870068535266164902) (lf 6272559594774731063308) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3416479) (lf 7674728330355460833316) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 7969885242734605287460) (lf 286725)) (node (lf 10805813393) (lf 100066832859176) (lf 10805813393) (lf 10805813393)) (node (lf 127007486173379) (lf 9150620994035402981440) (lf 127007486173379) (lf 127007486173379)) (node (lf 136905372803241) (lf 7674512144379207122956) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1155211) (lf 864791188308672523) (lf 7305793463174249873470) (lf 1155211)) (node (lf 22542605918217) (lf 8265006130714777223212) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449862223) (lf 126458199326806) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 7969903243938975268876) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 1117010364661170262) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 1117009267901005876) (lf 3959857203) (lf 3959857203)) (node (lf 135804250415303) (lf 127556100513854) (lf 135804250415303) (lf 135804250415303)) (node (lf 3293463) (lf 7453232285785140805654) (lf 3293463) (lf 3293463))) (node (node (lf 8043492070650799079562) (lf 954863187030097948) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 104466155454634) (lf 954868686601584698) (lf 104466155454634) (lf 104466155454634)) (node (lf 1008928926708973726) (lf 1044925282630533128) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3342667) (lf 7453367395972985421850) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335431) (lf 810740300963545128) (lf 8781415882289246978086) (lf 1335431)) (node (lf 15235063971) (lf 112161460944936) (lf 15235063971) (lf 15235063971)) (node (lf 5973254153) (lf 9150593979034708475980) (lf 5973254153) (lf 5973254153)) (node (lf 130857655943338) (lf 6272586616372495335436) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 7527046286980775231620) (lf 1116992772475125814) (lf 7969930293024530235454) (lf 7527046286980775231620)) (node (lf 58827831877675) (lf 14228488236) (lf 58827831877675) (lf 58827831877675)) (node (lf 6510223437) (lf 1117015860944076896) (lf 6510223437) (lf 6510223437)) (node (lf 136905775456473) (lf 8191048004439824875540) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12147925125) (lf 1117019160754192486) (lf 12147925125) (lf 12147925125)) (node (lf 93091568025196665124454420) (lf 131953475846196) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8120901719) (lf 8781280757807751200776) (lf 8120901719) (lf 8120901719)) (node (lf 3326241) (lf 8191237156723686408214) (lf 3326241) (lf 3326241))) (node (node (lf 10478020867438799912972) (lf 864776897073512476) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 35738356244535) (lf 1008922877246570554) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025113761) (lf 1044928581165465608) (lf 123710025113761) (lf 123710025113761)) (node (lf 3342687) (lf 7674584212968361459744) (lf 3342687) (lf 3342687)))) (node (node (node (lf 4630618117) (lf 1116985075893731368) (lf 1044943976341749798) (lf 4630618117)) (node (lf 99517145063587) (lf 11275108392) (lf 99517145063587) (lf 99517145063587)) (node (lf 8043708269824413548682) (lf 1117010369560117334) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131957436268750) (lf 6125057699778824273932) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 1302663) (lf 116561118584896) (lf 1044949475913236548) (lf 1302663)) (node (lf 24741897609229) (lf 7527091336166825705524) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 136354877866086) (lf 1728595) (lf 1728595)) (node (lf 3227907) (lf 7674728321559367811092) (lf 3227907) (lf 3227907))) (node (node (lf 118209782145171) (lf 7527028272577902870556) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322647) (lf 954875283403014198) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765696389844702937114) (lf 7453160220494521352200) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3326251) (lf 8781587010278994346006) (lf 3326251) (lf 3326251))) (node (node (lf 2080595991) (lf 119857237147676) (lf 2080595991) (lf 2080595991)) (node (lf 12953575585) (lf 123157785346106) (lf 12953575585) (lf 12953575585)) (node (lf 1053968771877191842) (lf 8781532959386884407304) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3441003) (lf 7674728328156437577760) (lf 3441003) (lf 3441003)))) (node (node (node (lf 319495) (lf 837768496066019380) (lf 8781505956480817807402) (lf 319495)) (node (lf 88858040197222780681601030) (lf 7084369473998944649260) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758980237) (lf 1053968770869837926) (lf 13758980237) (lf 13758980237)) (node (lf 974931) (lf 8191120057635816423436) (lf 974931) (lf 974931))) (node (node (lf 1187977) (lf 119860995645530) (lf 1044957172628963398) (lf 1187977)) (node (lf 12953428137) (lf 7527136372163099492404) (lf 12953428137) (lf 12953428137)) (node (lf 14564368581) (lf 765696606900404250) (lf 14564368581) (lf 14564368581)) (node (lf 3260685) (lf 7453178242589612261398) (lf 3260685) (lf 3260685))) (node (node (lf 118757323341960) (lf 94568469331996) (lf 118757323341960) (lf 118757323341960)) (node (lf 1405158271735988264) (lf 963870382527004726) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 1745053) (lf 6051252706886319079432) (lf 1745053) (lf 1745053)) (node (lf 3277119) (lf 6272640667264605274138) (lf 3277119) (lf 3277119))) (node (node (lf 8191210140627843104918) (lf 94569274638376) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6778560579) (lf 116561118265408) (lf 6778560579) (lf 6778560579)) (node (lf 135805324288167) (lf 8191327221019652587528) (lf 135805324288167) (lf 135805324288167)) (node (lf 3252619) (lf 7674593222366639472676) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286731) (lf 819740903416971292) (lf 1044946175230820388) (lf 286731)) (node (lf 123708011454621) (lf 837761896379007016) (lf 123708011454621) (lf 123708011454621)) (node (lf 1035941177349128326) (lf 9150666030031676768320) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355080093864) (lf 8781316788803793485836) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 1155085) (lf 116560447496246) (lf 8191237178713918963774) (lf 1155085)) (node (lf 11342766245) (lf 8855301941074556616748) (lf 11342766245) (lf 11342766245)) (node (lf 16040730831) (lf 136353804124246) (lf 16040730831) (lf 16040730831)) (node (lf 7986798679) (lf 1044949472155140108) (lf 7986798679) (lf 7986798679))) (node (node (lf 29139004465157) (lf 1053962168901124186) (lf 29139004465157) (lf 29139004465157)) (node (lf 12148170915) (lf 117659824472116) (lf 12148170915) (lf 12148170915)) (node (lf 118211661586583) (lf 5460866824533992112136) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244315) (lf 1044926383081701398) (lf 3244315) (lf 3244315))) (node (node (lf 1286173) (lf 100066027552796) (lf 1286173) (lf 1286173)) (node (lf 855786745484361882) (lf 8633941019886220738618) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1843297) (lf 7305658325498614562824) (lf 1843297) (lf 1843297)) (node (lf 3490125) (lf 7674755346455666966554) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597579) (lf 837761898996252712) (lf 8191210143922015158310) (lf 1597579)) (node (lf 12013887651) (lf 116559507652648) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 8634112166567665778764) (lf 1663051) (lf 1663051)) (node (lf 62129856929895) (lf 7674539165976971395084) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 647185) (lf 864793392365174842) (lf 8191327250706466537534) (lf 647185)) (node (lf 90068884532266470469812234) (lf 8634085127377715462188) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7583965201) (lf 126458870415456) (lf 7583965201) (lf 7583965201)) (node (lf 136905708339416) (lf 7010483405318030360596) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 117110136283269) (lf 15704612970) (lf 117110136283269) (lf 117110136283269)) (node (lf 99517749035156) (lf 954865387798216758) (lf 99517749035156) (lf 99517749035156)) (node (lf 136904298930391) (lf 7305577260705321746440) (lf 136904298930391) (lf 136904298930391)) (node (lf 3162407) (lf 7674737329858134196246) (lf 3162407) (lf 3162407))) (node (node (lf 10537361557) (lf 105563585773596) (lf 10537361557) (lf 10537361557)) (node (lf 106115691405495) (lf 1117009268303659066) (lf 106115691405495) (lf 106115691405495)) (node (lf 123709622460577) (lf 7453340364479616499720) (lf 123709622460577) (lf 123709622460577)) (node (lf 3473761) (lf 7453232291282698944544) (lf 3473761) (lf 3473761)))) (node (node (node (lf 10000343173) (lf 810742500255236140) (lf 1044946175365038118) (lf 10000343173)) (node (lf 99517145063557) (lf 131952670539816) (lf 99517145063557) (lf 99517145063557)) (node (lf 8634058124478159274122) (lf 1080983771564343386) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 202317723713616) (lf 7453223273088327909388) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1187857) (lf 1116998270033264704) (lf 1044957172494745668) (lf 1187857)) (node (lf 11068316684945203691532) (lf 8486322028001467220020) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14698586323) (lf 855758703843328008) (lf 14698586323) (lf 14698586323)) (node (lf 3350935) (lf 7969885233938512265236) (lf 3350935) (lf 3350935))) (node (node (lf 10134659209) (lf 9150341751067296202780) (lf 10134659209) (lf 10134659209)) (node (lf 1107986125593821334) (lf 9150503894947532996662) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122610245066907) (lf 1044917586049024008) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424565) (lf 1071984264730230806) (lf 3424565) (lf 3424565))) (node (node (lf 6375596055) (lf 1053928081826021404) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 9150620990736868098106) (lf 5033746499) (lf 5033746499)) (node (lf 13134604253569890156580) (lf 8191246156226359771144) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3309935) (lf 1044943975939096608) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1368199) (lf 116560313278516) (lf 7674737340853250474026) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 819749696892747820) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758931085) (lf 1117021364676395114) (lf 13758931085) (lf 13758931085)) (node (lf 811059) (lf 7969849200743446724620) (lf 811059) (lf 811059))) (node (node (lf 1712273) (lf 14228217956) (lf 8781587038866296668234) (lf 1712273)) (node (lf 16174817453) (lf 864790091213045812) (lf 16174817453) (lf 16174817453)) (node (lf 972894631594852500) (lf 936838890701586468) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3244303) (lf 7010483406417541988374) (lf 3244303) (lf 3244303))) (node (node (lf 32437673631771) (lf 7527082315773431414812) (lf 32437673631771) (lf 32437673631771)) (node (lf 1405189058732654632) (lf 119858981978166) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 53332690034775) (lf 7453205256490795139080) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162439) (lf 7453232287984164061210) (lf 3162439) (lf 3162439))) (node (node (lf 53330676293661) (lf 954862088323760168) (lf 53330676293661) (lf 53330676293661)) (node (lf 112163408068740) (lf 8265105220901695832128) (lf 112163408068740) (lf 112163408068740)) (node (lf 135805726941383) (lf 8781650052977196253192) (lf 135805726941383) (lf 135805726941383)) (node (lf 3449251) (lf 7453250307880231714852) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548899) (lf 116558702665756) (lf 1044949473765752868) (lf 548899)) (node (lf 8265006124671624773776) (lf 864783494143279144) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5436399685) (lf 1053958874728317004) (lf 5436399685) (lf 5436399685)) (node (lf 61030076604459) (lf 6272568601973985820684) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000834017446539126980612) (lf 981884783653765174) (lf 7674737351848366751806) (lf 81000834017446539126980612)) (node (lf 128104447402121) (lf 9150503889449974857772) (lf 128104447402121) (lf 128104447402121)) (node (lf 14966972615) (lf 9150621008329054142554) (lf 14966972615) (lf 14966972615)) (node (lf 16712130775) (lf 8781650055176219508748) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537312403) (lf 14630871130) (lf 10537312403) (lf 10537312403)) (node (lf 12282388627) (lf 123157382692916) (lf 12282388627) (lf 12282388627)) (node (lf 8191327264458147414166) (lf 6051162634893771505672) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3473693) (lf 7231979443291280621590) (lf 3473693) (lf 3473693))) (node (node (lf 15944730714125) (lf 837755299309240348) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094124061) (lf 954875283671449658) (lf 4094124061) (lf 4094124061)) (node (lf 53332287299617) (lf 8191102041038283653128) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490135) (lf 8781559990880253329434) (lf 3490135) (lf 3490135)))) (node (node (node (lf 7158066364012550996100) (lf 963862688294420520) (lf 7453367402570055188518) (lf 7158066364012550996100)) (node (lf 29140078370853) (lf 1117009267095699496) (lf 29140078370853) (lf 29140078370853)) (node (lf 99740291179273090748661770) (lf 128656551526476) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503521126143398363182) (lf 6125039685380314759180) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 647215) (lf 981886982677020730) (lf 7674737355146901635140) (lf 647215)) (node (lf 129205167022243) (lf 11543543852) (lf 129205167022243) (lf 129205167022243)) (node (lf 132505178579089) (lf 131956428636256) (lf 132505178579089) (lf 132505178579089)) (node (lf 1007675) (lf 7305658332095684329492) (lf 1007675) (lf 1007675))) (node (node (lf 10256777031044682629126) (lf 16644104312) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4228309015) (lf 9150422830154240180278) (lf 4228309015) (lf 4228309015)) (node (lf 16711885013) (lf 5682272789415183171592) (lf 16711885013) (lf 16711885013)) (node (lf 3309863) (lf 7674755344256643710998) (lf 3309863) (lf 3309863))) (node (node (lf 10805813389) (lf 1008922875233304604) (lf 10805813389) (lf 10805813389)) (node (lf 864796144299327646) (lf 8265123232001670463546) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7181475939) (lf 1044939576281907208) (lf 7181475939) (lf 7181475939)) (node (lf 3391845) (lf 7453250305681208459296) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074117765) (lf 116559776407596) (lf 1044949473899970598) (lf 11074117765)) (node (lf 774711505958748292) (lf 7084360466799689891884) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 42336231399437) (lf 1053965472334954592) (lf 42336231399437) (lf 42336231399437)) (node (lf 24696987728) (lf 7231871351402665394188) (lf 24696987728) (lf 24696987728))) (node (node (lf 2214731785) (lf 116561923858508) (lf 1044946177512521798) (lf 2214731785)) (node (lf 11611185293) (lf 954865387663999028) (lf 11611185293) (lf 11611185293)) (node (lf 14430134467) (lf 666609718516678668) (lf 14430134467) (lf 14430134467)) (node (lf 3178761) (lf 1044949472692011028) (lf 3178761) (lf 3178761))) (node (node (lf 14563860617) (lf 6862963500321660567580) (lf 14563860617) (lf 14563860617)) (node (lf 8120623157) (lf 1008922876978135094) (lf 8120623157) (lf 8120623157)) (node (lf 1843419) (lf 6125012661583527231496) (lf 1843419) (lf 1843419)) (node (lf 3227961) (lf 7231844337501482516506) (lf 3227961) (lf 3227961))) (node (node (lf 12819112095) (lf 128653330300956) (lf 12819112095) (lf 12819112095)) (node (lf 15235326147) (lf 9150666026733141884986) (lf 15235326147) (lf 15235326147)) (node (lf 13208400238163494748198) (lf 7969903241739952013320) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3457393) (lf 8781559994178788212768) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9740061023700435124228) (lf 98962757812235) (lf 7969903260431649685546) (lf 9740061023700435124228)) (node (lf 127005875298467) (lf 8264979109117012951084) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465223) (lf 16644735096) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 7674728317161321299980) (lf 2023603) (lf 2023603))) (node (node (lf 5570256915) (lf 131955623551088) (lf 8191327260602071187536) (lf 5570256915)) (node (lf 16174817425) (lf 954875283268796468) (lf 16174817425) (lf 16174817425)) (node (lf 48934106488855) (lf 127554489851942) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178773) (lf 7231862349700968775702) (lf 3178773) (lf 3178773))) (node (node (lf 85231410240267290920763402) (lf 810733701544968220) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576050203) (lf 1080963973644058678) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913153249393488019486) (lf 6125057697579801018376) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3408201) (lf 7010528444612839030810) (lf 3408201) (lf 3408201))) (node (node (lf 87046201075363972919820304) (lf 6863008542915004121128) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1630279) (lf 119859653066816) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 5903624713299868942348) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3219847) (lf 1044939578160955428) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 1116978478555529244) (lf 1071984265669754916) (lf 1204357)) (node (lf 2886000675) (lf 8265060171711282511912) (lf 2886000675) (lf 2886000675)) (node (lf 5436399625) (lf 9150548943038434689100) (lf 5436399625) (lf 5436399625)) (node (lf 131407411765419) (lf 7674521151578461880332) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 6346382602072256233604) (lf 1035927978913873974) (lf 8781541996272953114686) (lf 6346382602072256233604)) (node (lf 15637749897) (lf 116559776088108) (lf 15637749897) (lf 15637749897)) (node (lf 1712209) (lf 131956025983066) (lf 1712209) (lf 1712209)) (node (lf 16577650871) (lf 6051225691885624573972) (lf 16577650871) (lf 16577650871))) (node (node (lf 117110136283283) (lf 15033524320) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 9150620987438333214772) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 7453115184498247565320) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211553) (lf 1044939577221431318) (lf 3211553) (lf 3211553))) (node (node (lf 33537050976269) (lf 102265050841116) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094074925) (lf 8855355991966666555450) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401054597152) (lf 7305676339897124077576) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3473755) (lf 8781623041275036631066) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483101701) (lf 1035920282600914984) (lf 7453376409769309945894) (lf 2483101701)) (node (lf 88253503491431971867082756) (lf 8855446054063609479208) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 129206375243971) (lf 1008923978503028822) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507192058063) (lf 7305631306099873546252) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1302673) (lf 1116994971498381370) (lf 8781541999571487998020) (lf 1302673)) (node (lf 8633913990596238000266) (lf 9150666019036560490540) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1080978823360118928) (lf 15704342628) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3162371) (lf 7453340371076686266388) (lf 3162371) (lf 3162371))) (node (node (lf 12282224791) (lf 6641584557038233780252) (lf 12282224791) (lf 12282224791)) (node (lf 105015642841255) (lf 864791190724673590) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909840411) (lf 6272568599774962565128) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195179) (lf 8781559988681230073878) (lf 3195179) (lf 3195179))) (node (node (lf 2214846491) (lf 1080980469271363612) (lf 2214846491) (lf 2214846491)) (node (lf 105015844192414) (lf 119859250413626) (lf 105015844192414) (lf 105015844192414)) (node (lf 15504007363) (lf 7674728314962298044424) (lf 15504007363) (lf 15504007363)) (node (lf 3539301) (lf 7969849211738563002400) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221798021) (lf 1116987274916986924) (lf 1071984265803972646) (lf 13221798021)) (node (lf 1368103) (lf 810742497637990444) (lf 1368103) (lf 1368103)) (node (lf 1495237412451287052) (lf 128657088397412) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175145169) (lf 1044926382410612748) (lf 16175145169) (lf 16175145169))) (node (node (lf 10805715085) (lf 1053954472319729740) (lf 1044949476047454278) (lf 10805715085)) (node (lf 7449468971) (lf 8486340042399976734772) (lf 7449468971) (lf 7449468971)) (node (lf 8043744303020015894674) (lf 855760903269236748) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3293449) (lf 6051225692985136201750) (lf 3293449) (lf 3293449))) (node (node (lf 14563942537) (lf 7895981168451274506268) (lf 14563942537) (lf 14563942537)) (node (lf 4362510377) (lf 1080980471016194102) (lf 4362510377) (lf 4362510377)) (node (lf 1843413) (lf 7674539163777948139528) (lf 1843413) (lf 1843413)) (node (lf 3522875) (lf 6125057707475405668378) (lf 3522875) (lf 3522875))) (node (node (lf 14966579355) (lf 6715389554328785485864) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 9150503900445091135552) (lf 14161633475) (lf 14161633475)) (node (lf 135805726957799) (lf 7969930263337716285448) (lf 135805726957799) (lf 135805726957799)) (node (lf 3391859) (lf 6272640672762163413028) (lf 3391859) (lf 3391859)))) (node (node (node (lf 106507) (lf 12080021515) (lf 8191291210914331230250) (lf 106507)) (node (lf 1035927981128999046) (lf 8855274919476792344620) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 6375989323) (lf 1053959967663226966) (lf 6375989323) (lf 6375989323)) (node (lf 135255098540210) (lf 7453376395475658784780) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14161191059) (lf 1736715) (lf 1071984268622544976) (lf 14161191059)) (node (lf 131954281644176) (lf 1008922876843917364) (lf 131954281644176) (lf 131954281644176)) (node (lf 119311441748119) (lf 909820591472197674) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162391) (lf 8191093041535610290198) (lf 3162391) (lf 3162391))) (node (node (lf 120409073885339) (lf 98966515908636) (lf 120409073885339) (lf 120409073885339)) (node (lf 94905178115550791936065562) (lf 126456051843126) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610245099727) (lf 7453223270889304653832) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162443) (lf 7453340374375221149722) (lf 3162443) (lf 3162443))) (node (node (lf 106113677910173) (lf 8264961092519480180776) (lf 106113677910173) (lf 106113677910173)) (node (lf 56630151012419) (lf 123158187999296) (lf 56630151012419) (lf 56630151012419)) (node (lf 9076870067985174806694) (lf 7010429357724455305228) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3441021) (lf 8191237164420267802660) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 548869) (lf 756690508365234204) (lf 1044943976207532068) (lf 548869)) (node (lf 12953329821) (lf 7084387486198430908456) (lf 12953329821) (lf 12953329821)) (node (lf 127008023044291) (lf 126456722931776) (lf 127008023044291) (lf 127008023044291)) (node (lf 136355549880550) (lf 7969660049559096819724) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1269899) (lf 864791193341919286) (lf 7453367415764194721854) (lf 1269899)) (node (lf 2751782921) (lf 864785693166534700) (lf 2751782921) (lf 2751782921)) (node (lf 14027448523) (lf 128657222615126) (lf 14027448523) (lf 14027448523)) (node (lf 8121147495) (lf 8191264172823892541452) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161240211) (lf 14362402902) (lf 14161240211) (lf 14161240211)) (node (lf 3959873587) (lf 14228553780) (lf 3959873587) (lf 3959873587)) (node (lf 119311441649815) (lf 936856482887630916) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326231) (lf 7674593214670058078230) (lf 3326231) (lf 3326231))) (node (node (lf 8043618172539944263818) (lf 7896026204447548293148) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 104466155454618) (lf 8265006138411358617658) (lf 104466155454618) (lf 104466155454618)) (node (lf 1008928926708908190) (lf 8781388844198808289288) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375437) (lf 7674728324857902694426) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1597575) (lf 819747500218302504) (lf 7305766428382346068006) (lf 1597575)) (node (lf 11476983971) (lf 963886879764824104) (lf 11476983971) (lf 11476983971)) (node (lf 5973352457) (lf 123158993305676) (lf 5973352457) (lf 5973352457)) (node (lf 129207784521898) (lf 7010456379322219577356) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 139275) (lf 12214919222) (lf 8191291221909447508030) (lf 139275)) (node (lf 90067113590792198824411146) (lf 963864884968865836) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7583965261) (lf 15033204832) (lf 7583965261) (lf 7583965261)) (node (lf 136905708339416) (lf 8781343814799604269076) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 14295408773) (lf 15436144742) (lf 14295408773) (lf 14295408773)) (node (lf 99517816152213) (lf 136351522422836) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120967257) (lf 5682263782215928414216) (lf 8120967257) (lf 8120967257)) (node (lf 3195173) (lf 1044942875756363798) (lf 3195173) (lf 3195173))) (node (node (lf 88521223397525) (lf 8486367050803601473564) (lf 88521223397525) (lf 88521223397525)) (node (lf 34638576148511) (lf 116560715612218) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101272273) (lf 8781415865796572561416) (lf 15101272273) (lf 15101272273)) (node (lf 3375457) (lf 1044925284241145888) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2483200005) (lf 11275395112) (lf 7674755353052736733222) (lf 2483200005)) (node (lf 99517413499043) (lf 8634112146776456478760) (lf 99517413499043) (lf 99517413499043)) (node (lf 8634004080183119200394) (lf 14363033686) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131957436235982) (lf 6272631652368769122316) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1695879) (lf 963875882702389312) (lf 8191327254005001420868) (lf 1695879)) (node (lf 33538124898317) (lf 954863188640710708) (lf 33538124898317) (lf 33538124898317)) (node (lf 6107619411) (lf 9150666053121420951658) (lf 6107619411) (lf 6107619411)) (node (lf 3252619) (lf 8191237155624174780436) (lf 3252619) (lf 3252619))) (node (node (lf 118209782210711) (lf 756690506016423964) (lf 118209782210711) (lf 118209782210711)) (node (lf 855784546461073558) (lf 7896125297933001785398) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12765696388194831515674) (lf 7674521149379438624776) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3457325) (lf 8191327228716233981974) (lf 3457325) (lf 3457325))) (node (node (lf 4228112411) (lf 9150593952646429409308) (lf 4228112411) (lf 4228112411)) (node (lf 12953567392) (lf 1053944574500438074) (lf 12953567392) (lf 12953567392)) (node (lf 55531981545509) (lf 7453376393276635529224) (lf 55531981545509) (lf 55531981545509)) (node (lf 3457387) (lf 1044942876427452448) (lf 3457387) (lf 3457387)))) (node (node (node (lf 581639) (lf 864790088797028363) (lf 7674728333653995716650) (lf 581639)) (node (lf 88859811084653856798556166) (lf 954863188103839788) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027432133) (lf 1080990368634110054) (lf 14027432133) (lf 14027432133)) (node (lf 974899) (lf 1044928581433901068) (lf 974899) (lf 974899))) (node (node (lf 14026940553) (lf 123159530496096) (lf 1071984267951456326) (lf 14026940553)) (node (lf 11611218065) (lf 954868686198931508) (lf 11611218065) (lf 11611218065)) (node (lf 14564368533) (lf 909811794976522266) (lf 14564368533) (lf 14564368533)) (node (lf 3293453) (lf 8191048005539336503318) (lf 3293453) (lf 3293453))) (node (node (lf 118757994446984) (lf 6715425576528734748700) (lf 118757994446984) (lf 118757994446984)) (node (lf 1405189058732671028) (lf 8634040096878999814198) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 1679517) (lf 6125039683181291503624) (lf 1679517) (lf 1679517)) (node (lf 3309887) (lf 7010510430214329516058) (lf 3309887) (lf 3309887))) (node (node (lf 1318945) (lf 6715425583125804515368) (lf 1318945) (lf 1318945)) (node (lf 6778626117) (lf 1035944475413495872) (lf 6778626117) (lf 6778626117)) (node (lf 128108608413863) (lf 1044953869933281288) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375481) (lf 8191102056431446442020) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548875) (lf 837755301926486044) (lf 8781559996377811468324) (lf 548875)) (node (lf 12953329809) (lf 8855274917277769089064) (lf 12953329809) (lf 12953329809)) (node (lf 1035945575395639430) (lf 131954281152576) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1117024664621465768) (lf 5682272791614206427148) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 42334217805837) (lf 963870384875814966) (lf 1044942878440718398) (lf 42334217805837)) (node (lf 128104447402149) (lf 9150449846254446313516) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893198023) (lf 123159932829786) (lf 13893198023) (lf 13893198023)) (node (lf 7986798647) (lf 8781587004781436207116) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182836931262867980292) (lf 1080983766665396314) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12148170899) (lf 119858847760436) (lf 12148170899) (lf 12148170899)) (node (lf 122609976533143) (lf 5534653800828964536328) (lf 122609976533143) (lf 122609976533143)) (node (lf 3277083) (lf 8781397859094644441110) (lf 3277083) (lf 3277083))) (node (node (lf 18143888236565) (lf 7084387479601361141788) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362575931) (lf 8855301948771138011194) (lf 4362575931) (lf 4362575931)) (node (lf 53332690018385) (lf 7453232278088559411208) (lf 53332690018385) (lf 53332690018385)) (node (lf 3342673) (lf 7969903251635556663322) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1335443) (lf 864783491727163403) (lf 1044939578295173158) (lf 1335443)) (node (lf 15235113123) (lf 1035944473802883112) (lf 15235113123) (lf 15235113123)) (node (lf 58829979623499) (lf 9150621000632472748108) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856929839) (lf 7969687071156861091852) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 385035) (lf 918836587625283642) (lf 1044953873557159998) (lf 385035)) (node (lf 90068884532267569981440010) (lf 9150593961442522431532) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 101553901350691461298487312) (lf 9150639026026098540640) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16712007896) (lf 7453205263087864905748) (lf 16712007896) (lf 16712007896))) (node (node (lf 7822230220957683957892) (lf 1117024658043895920) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148048020) (lf 7896044233139708969014) (lf 12148048020) (lf 12148048020)) (node (lf 15101272279) (lf 7453151213295266594824) (lf 15101272279) (lf 15101272279)) (node (lf 3211559) (lf 7969885235038023893014) (lf 3211559) (lf 3211559))) (node (node (lf 10537361549) (lf 8633995046589074866204) (lf 10537361549) (lf 10537361549)) (node (lf 106115691405471) (lf 14228602938) (lf 106115691405471) (lf 106115691405471)) (node (lf 1013431976446263456) (lf 7674701293364533772296) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3490145) (lf 7674593220167616217120) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074084997) (lf 819749699509993516) (lf 8781559997477323096102) (lf 11074084997)) (node (lf 99517413499013) (lf 136350717116456) (lf 99517413499013) (lf 99517413499013)) (node (lf 1679437) (lf 14631469146) (lf 1679437) (lf 1679437)) (node (lf 24696987758) (lf 7674584201973245181964) (lf 24696987758) (lf 24696987758))) (node (node (lf 1140957193) (lf 12886007872) (lf 1071984267817238596) (lf 1140957193)) (node (lf 1351112876580175884) (lf 9150404814656219037748) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 14295916739) (lf 909801899371872264) (lf 14295916739) (lf 14295916739)) (node (lf 3416479) (lf 7674755343157132083220) (lf 3416479) (lf 3416479))) (node (node (lf 14563860629) (lf 92369446043676) (lf 14563860629) (lf 14563860629)) (node (lf 1107989974220062870) (lf 112162400469046) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122610245001371) (lf 8781325793804024987656) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522869) (lf 6051252716781923729434) (lf 3522869) (lf 3522869))) (node (node (lf 6375858207) (lf 1116978477548732444) (lf 6375858207) (lf 6375858207)) (node (lf 13356277955) (lf 126456320278586) (lf 13356277955) (lf 13356277955)) (node (lf 1603345245796859940) (lf 1044943974328483848) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3342703) (lf 7674755349754201849888) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1630343) (lf 963869285632622644) (lf 1044943976610185258) (lf 1630343)) (node (lf 100616656707747) (lf 100067101294636) (lf 100616656707747) (lf 100616656707747)) (node (lf 936861435992506508) (lf 15705210986) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 111830139851395718072385586) (lf 8191210129628363997196) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1543675923) (lf 126458065379430) (lf 8191327257303536304202) (lf 1543675923)) (node (lf 12953395345) (lf 8486367063997741006900) (lf 12953395345) (lf 12953395345)) (node (lf 1761367) (lf 127554355683364) (lf 1761367) (lf 1761367)) (node (lf 3260687) (lf 7231844335302459260950) (lf 3260687) (lf 3260687))) (node (node (lf 50031738724379) (lf 954862087518453788) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 1008906378800791606) (lf 1531963) (lf 1531963)) (node (lf 53332690034767) (lf 7674566185375712411656) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211591) (lf 7674593216869081333786) (lf 3211591) (lf 3211591))) (node (node (lf 10625612834976808796176) (lf 810740298614734888) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 116561454579844) (lf 8486466149786613104704) (lf 116561454579844) (lf 116561454579844)) (node (lf 131407143297191) (lf 1071984263790706696) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473785) (lf 7453340379872779288612) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 77978150488493595035746308) (lf 981870490002604060) (lf 8781587017975575740452) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 9150449844055423057960) (lf 1335331) (lf 1335331)) (node (lf 5973270597) (lf 1080980472492589132) (lf 5973270597) (lf 5973270597)) (node (lf 13355992209000575549514) (lf 7231799293808627335180) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 81000834017453136398098442) (lf 1008906381418037302) (lf 7969885257028256448574) (lf 81000834017453136398098442)) (node (lf 11342749833) (lf 112161729380396) (lf 11342749833) (lf 11342749833)) (node (lf 16040714439) (lf 126458467762266) (lf 16040714439) (lf 16040714439)) (node (lf 16712130743) (lf 6272568606372032331796) (lf 16712130743) (lf 16712130743))) (node (node (lf 12147925139) (lf 1080987065200279648) (lf 12147925139) (lf 12147925139)) (node (lf 12550824099) (lf 1080962874132430900) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061571222) (lf 6124949611188743929864) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3490077) (lf 7305766419586253045782) (lf 3490077) (lf 3490077))) (node (node (lf 33537051025421) (lf 8633913981795782049820) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362575925) (lf 7896125300132025040954) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401457315920) (lf 1044926382142177288) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3359067) (lf 1044949473094664218) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1089541) (lf 92368037249064) (lf 7674728331454972461094) (lf 1089541)) (node (lf 55528357437477) (lf 14228455464) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291233317385855918090) (lf 9150666036628746534988) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13503516619794991923246) (lf 6272613637970259607564) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 81605370723245044590002182) (lf 102263910334522) (lf 7969885260326791331908) (lf 81605370723245044590002182)) (node (lf 837764100167843978) (lf 9150620983040286703660) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 132506252353681) (lf 136354475212896) (lf 132506252353681) (lf 132506252353681)) (node (lf 1007677) (lf 7453232284685629177876) (lf 1007677) (lf 1007677))) (node (node (lf 10256777044239291965446) (lf 16643981323) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 3691307031) (lf 7527136373262611120182) (lf 3691307031) (lf 3691307031)) (node (lf 16711950553) (lf 5903633718300100444168) (lf 16711950553) (lf 16711950553)) (node (lf 3326247) (lf 7969903249436533407766) (lf 3326247) (lf 3326247))) (node (node (lf 10537312397) (lf 116558702346268) (lf 10537312397) (lf 10537312397)) (node (lf 105565935583414) (lf 981886980059775034) (lf 105565935583414) (lf 105565935583414)) (node (lf 7181492323) (lf 8781505937789120135176) (lf 7181492323) (lf 7181492323)) (node (lf 3424613) (lf 7231979448788838760480) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221601413) (lf 94567328940076) (lf 8191327237512327004198) (lf 13221601413)) (node (lf 810740302977712260) (lf 954862088592195628) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 44535388872717) (lf 1080987070099226720) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192074449) (lf 7305658327697637818380) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5435957257) (lf 116561923891276) (lf 8781560015069509140550) (lf 5435957257)) (node (lf 95119165653132) (lf 7896044232040197341236) (lf 95119165653132) (lf 95119165653132)) (node (lf 14430134419) (lf 666609718919331852) (lf 14430134419) (lf 14430134419)) (node (lf 3211529) (lf 1044953870738587668) (lf 3211529) (lf 3211529))) (node (node (lf 10805747849) (lf 7084324429206577840156) (lf 10805747849) (lf 10805747849)) (node (lf 4362526761) (lf 116560447176758) (lf 4362526761) (lf 4362526761)) (node (lf 1794261) (lf 6272586614173472079880) (lf 1794261) (lf 1794261)) (node (lf 3277113) (lf 7453205266386399789082) (lf 3277113) (lf 3277113))) (node (node (lf 14966595743) (lf 9150666010240467468316) (lf 14966595743) (lf 14966595743)) (node (lf 13624729795) (lf 131953878499386) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777123) (lf 8191264170624869285896) (lf 131407277777123) (lf 131407277777123)) (node (lf 3482023) (lf 1044949473497317408) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11342520453) (lf 1080962875944468532) (lf 8191264189316566958122) (lf 11342520453)) (node (lf 819747502366670982) (lf 837764095402262572) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 6376005711) (lf 119861129461846) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 8191237151226128269324) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 136353670029432) (lf 1044953874765119568) (lf 10134659219)) (node (lf 105564660367504) (lf 9150503893848021368884) (lf 105564660367504) (lf 105564660367504)) (node (lf 52232641372183) (lf 127554489901094) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195157) (lf 7305649325995941199894) (lf 3195157) (lf 3195157))) (node (node (lf 85232590831888008332066826) (lf 8486313007608072929308) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 32439015923739) (lf 1116992771199893558) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025195735) (lf 6272631650169745866760) (lf 123710025195735) (lf 123710025195735)) (node (lf 3424585) (lf 7453250302382673575962) (lf 3424585) (lf 3424585))) (node (node (lf 10625756967207516225552) (lf 7084369471799921393704) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 6912794691) (lf 1008911876358930496) (lf 6912794691) (lf 6912794691)) (node (lf 8781695141208057757862) (lf 6051198665889813790732) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375485) (lf 7305793448880598712356) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1335429) (lf 1116978478823964700) (lf 7305676356389798494246) (lf 1335429)) (node (lf 11208532131) (lf 8633995053186144632872) (lf 11208532131) (lf 11208532131)) (node (lf 5973270537) (lf 117661435084876) (lf 5973270537) (lf 5973270537)) (node (lf 129207851638955) (lf 1044917586317459468) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7526974222789667537028) (lf 1035927979182309430) (lf 7674755366246876266558) (lf 7526974222789667537028)) (node (lf 1044928033423917192) (lf 1035944474071318572) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5436465229) (lf 136354072559706) (lf 5436465229) (lf 5436465229)) (node (lf 1117028512710705334) (lf 6125012668180596998164) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10537312389) (lf 136348502524004) (lf 10537312389) (lf 10537312389)) (node (lf 4094074917) (lf 126455917625396) (lf 4094074917) (lf 4094074917)) (node (lf 1777753) (lf 7674476113383164837896) (lf 1777753) (lf 1777753)) (node (lf 3244321) (lf 7305793441184017317910) (lf 3244321) (lf 3244321))) (node (node (lf 10478020867438799962132) (lf 7527136358968959959068) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4094074909) (lf 9150503897146556252218) (lf 4094074909) (lf 4094074909)) (node (lf 15101321433) (lf 7453250292487068925960) (lf 15101321433) (lf 15101321433)) (node (lf 3490139) (lf 8781650062872800903194) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630585349) (lf 1053934681110429736) (lf 7674737338654227218470) (lf 4630585349)) (node (lf 88255274414891845003001860) (lf 9150593959243499175976) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 120410416439491) (lf 117661972070486) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407411994831) (lf 7453205258689818394636) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695889) (lf 12483354682) (lf 1044946177378304068) (lf 1695889)) (node (lf 1053944578863022218) (lf 131952938975276) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8855446076609906966672) (lf 16107044964) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3187075) (lf 8191210134026410508308) (lf 3187075) (lf 3187075))) (node (node (lf 14429708439) (lf 6715371533333206204444) (lf 14429708439) (lf 14429708439)) (node (lf 105015642841239) (lf 8486367065097252634678) (lf 105015642841239) (lf 105015642841239)) (node (lf 50033349713947) (lf 7010438362724686807048) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244331) (lf 7969930271034297679894) (lf 3244331) (lf 3244331))) (node (node (lf 2214846487) (lf 1117009266290393116) (lf 2214846487) (lf 2214846487)) (node (lf 1581121) (lf 1008908577824047162) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 7969876220142187741192) (lf 15504007331) (lf 15504007331)) (node (lf 3359079) (lf 1044939577892519968) (lf 3359079) (lf 3359079)))) (node (node (node (lf 7231862348606289805445) (lf 11543863340) (lf 7453340383171314171946) (lf 7231862348606289805445)) (node (lf 30239724216359) (lf 9150395803058917769260) (lf 30239724216359) (lf 30239724216359)) (node (lf 1495239061920055308) (lf 131955623329892) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507124957392) (lf 7231889365801174908940) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1187981) (lf 1117004866834595916) (lf 8191327255104513048646) (lf 1187981)) (node (lf 4228243495) (lf 8633913994989921583156) (lf 4228243495) (lf 4228243495)) (node (lf 14564368595) (lf 909804098395127820) (lf 14564368595) (lf 14564368595)) (node (lf 3178765) (lf 6125012669280108625942) (lf 3178765) (lf 3178765))) (node (node (lf 87970997764232) (lf 774704904525938716) (lf 87970997764232) (lf 87970997764232)) (node (lf 8120705077) (lf 1117009268035223606) (lf 8120705077) (lf 8120705077)) (node (lf 1843405) (lf 8191047997842755108872) (lf 1843405) (lf 1843405)) (node (lf 3162431) (lf 7453223280784909303834) (lf 3162431) (lf 3162431))) (node (node (lf 12819095703) (lf 6862963506918730334248) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 112163071557696) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777095) (lf 8191291192222633558024) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424627) (lf 7231871364596804927524) (lf 3424627) (lf 3424627)))) (node (node (node (lf 221195) (lf 12080734260) (lf 1044953872214982698) (lf 221195)) (node (lf 1035927981061849222) (lf 9150422824656682041388) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449731147) (lf 1117010363385938006) (lf 7449731147) (lf 7449731147)) (node (lf 991349) (lf 7674737324360576057356) (lf 991349) (lf 991349))) (node (node (lf 10403111059) (lf 1736843) (lf 1044957173836922968) (lf 10403111059)) (node (lf 131954281611408) (lf 116560312959028) (lf 131954281611408) (lf 131954281611408)) (node (lf 122610110881991) (lf 882809988421550142) (lf 122610110881991) (lf 122610110881991)) (node (lf 3211543) (lf 1044925283570057238) (lf 3211543) (lf 3211543))) (node (node (lf 120409073901723) (lf 6863008536317934354460) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911276715) (lf 128655075131446) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245099679) (lf 7674584199774221926408) (lf 122610245099679) (lf 122610245099679)) (node (lf 3195211) (lf 7969849208440028119066) (lf 3195211) (lf 3195211))) (node (node (lf 12953329823) (lf 819747497869492264) (lf 12953329823) (lf 12953329823)) (node (lf 56630687948871) (lf 1035933474257403968) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803303) (lf 7231790286609372577804) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473789) (lf 8781532974780047196196) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 548871) (lf 756690508633669660) (lf 7674755351953225105444) (lf 548871)) (node (lf 15100813469) (lf 7527109343968265453608) (lf 15100813469) (lf 15100813469)) (node (lf 127008023109831) (lf 9150639008433912496192) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117024664621465768) (lf 8191020978444014092300) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 1400971) (lf 918834388870463542) (lf 7674728344649111994430) (lf 1400971)) (node (lf 2751766537) (lf 8486367059599694495788) (lf 2751766537) (lf 2751766537)) (node (lf 14027448519) (lf 9150666042126304673878) (lf 14027448519) (lf 14027448519)) (node (lf 8121147479) (lf 1044946173620207628) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 14362435670) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 8265105214304626065460) (lf 12282405043) (lf 12282405043)) (node (lf 135804250415255) (lf 127557308473424) (lf 135804250415255) (lf 135804250415255)) (node (lf 3162395) (lf 7969741119849947774998) (lf 3162395) (lf 3162395))) (node (node (lf 8043618171440365453450) (lf 819740900799725596) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 104466155389082) (lf 864793389747929146) (lf 104466155389082) (lf 104466155389082)) (node (lf 1008928926440472734) (lf 6272640657369000624136) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3440973) (lf 1044942876024799258) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1204363) (lf 819747494782369803) (lf 7453340380972290916390) (lf 1204363)) (node (lf 12013854883) (lf 981901278274338856) (lf 12013854883) (lf 12013854883)) (node (lf 1477229061658427460) (lf 1117004865827799116) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 1071985919098699946) (lf 7231817308207136849932) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 253969) (lf 12214255627) (lf 1044949475510583358) (lf 253969)) (node (lf 90068884478223274941366282) (lf 117659287601196) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192781) (lf 8634112177562782056544) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712122600) (lf 6051252713483388846100) (lf 16712122600) (lf 16712122600))) (node (node (lf 14295670933) (lf 15436177510) (lf 14295670933) (lf 14295670933)) (node (lf 12148162724) (lf 7084387493895012302902) (lf 12148162724) (lf 12148162724)) (node (lf 136903762043093) (lf 5903624711100845686792) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227941) (lf 8781532967083465801750) (lf 3227941) (lf 3227941))) (node (node (lf 10805813403) (lf 8855301932278463594524) (lf 10805813403) (lf 10805813403)) (node (lf 96111964126363120197550110) (lf 1035944475010842682) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101272225) (lf 7231979435594699227144) (lf 15101272225) (lf 15101272225)) (node (lf 3408225) (lf 7231871362397781671968) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630814725) (lf 11274616843) (lf 7969903258232626429990) (lf 4630814725)) (node (lf 99517413531813) (lf 126455112319016) (lf 99517413531813) (lf 99517413531813)) (node (lf 8634058124478226456714) (lf 1008926177526284378) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407344877774) (lf 7231862344203410636812) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1695903) (lf 981890281211904064) (lf 1044953873959813188) (lf 1695903)) (node (lf 1351112876580225060) (lf 8264961099116549947444) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 6107586627) (lf 136355146301546) (lf 6107586627) (lf 6107586627)) (node (lf 3293443) (lf 7453376399873705295892) (lf 3293443) (lf 3293443))) (node (node (lf 7896026205551422750854) (lf 8633832917002489233436) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1107989974220161190) (lf 918834386253217846) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14967070875) (lf 7969669054559328321544) (lf 14967070875) (lf 14967070875)) (node (lf 3522861) (lf 1044953870872805398) (lf 3522861) (lf 3522861))) (node (node (lf 6375596059) (lf 123155772080156) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 1116994970223149114) (lf 1597507) (lf 1597507)) (node (lf 1603345245797105732) (lf 7674737322161552801800) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3162479) (lf 7453376406470775062560) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1122439) (lf 864790093830291508) (lf 1044942877098541098) (lf 1122439)) (node (lf 88859811120682653817520134) (lf 7896026213243641315372) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912724033677) (lf 1117019165653139558) (lf 114912724033677) (lf 114912724033677)) (node (lf 1007715) (lf 7453340366678639755276) (lf 1007715) (lf 1007715))) (node (node (lf 1319057) (lf 123159530528864) (lf 8191291228506517274698) (lf 1319057)) (node (lf 16174653609) (lf 7896071253637961613364) (lf 16174653609) (lf 16174653609)) (node (lf 119311307415701) (lf 909811795379175450) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162383) (lf 6125039690877872898070) (lf 3162383) (lf 3162383))) (node (node (lf 118757994430600) (lf 6862999529118679597084) (lf 118757994430600) (lf 118757994430600)) (node (lf 1405189058061565992) (lf 117659958689846) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 1008926177527169180) (lf 7231844327605877866504) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 3350935) (lf 7231871359099246788634) (lf 3350935) (lf 3350935))) (node (node (lf 53328528793629) (lf 7084360464600666636328) (lf 53328528793629) (lf 53328528793629)) (node (lf 116561924366530) (lf 1117009268706312256) (lf 116561924366530) (lf 116561924366530)) (node (lf 131407143526599) (lf 8781623031379431981064) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408249) (lf 1044926384021225508) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 286739) (lf 918820095219302428) (lf 7969930278730879074340) (lf 286739)) (node (lf 15100813457) (lf 102265856147496) (lf 15100813457) (lf 15100813457)) (node (lf 1035945575865442438) (lf 136352327729216) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 136355549880488) (lf 5903633720499123699724) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 80999653353768227677749252) (lf 963870385144250422) (lf 8781532989073698357310) (lf 80999653353768227677749252)) (node (lf 11342766217) (lf 105564659515436) (lf 11342766217) (lf 11342766217)) (node (lf 14966972619) (lf 1117012562409193562) (lf 14966972619) (lf 14966972619)) (node (lf 7986667575) (lf 1044953870201716748) (lf 7986667575) (lf 7986667575))) (node (node (lf 1243008891726479364) (lf 1117012563684425818) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12550856883) (lf 8855446060660679245876) (lf 12550856883) (lf 12550856883)) (node (lf 135804116066455) (lf 5682227753418909384712) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293467) (lf 7453250300183650320406) (lf 3293467) (lf 3293467))) (node (node (lf 18143888236557) (lf 954865386053386268) (lf 18143888236557) (lf 18143888236557)) (node (lf 4094124085) (lf 9150449853951027707962) (lf 4094124085) (lf 4094124085)) (node (lf 53332690018337) (lf 7674593206973476683784) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359063) (lf 8191264180520473935898) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597587) (lf 116559507939368) (lf 8781505954281794551846) (lf 1597587)) (node (lf 8338730055520019054755) (lf 1053958872312397864) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979639883) (lf 126457528238156) (lf 58829979639883) (lf 58829979639883)) (node (lf 13503521126143666995278) (lf 8781343810401557757964) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 385055) (lf 116560715898938) (lf 1044957172092092478) (lf 385055)) (node (lf 102815948431523) (lf 123156845821996) (lf 102815948431523) (lf 102815948431523)) (node (lf 132505178595533) (lf 128657893703776) (lf 132505178595533) (lf 132505178595533)) (node (lf 1007723) (lf 7453223277486374420500) (lf 1007723) (lf 1007723))) (node (node (lf 1237015) (lf 1117024658312331376) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 8264979114614571089974) (lf 1499191) (lf 1499191)) (node (lf 16711885015) (lf 7674512142180183867400) (lf 16711885015) (lf 16711885015)) (node (lf 3227943) (lf 8191246163922941165590) (lf 3227943) (lf 3227943))) (node (node (lf 88521223348365) (lf 9150503880653881835548) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691372703) (lf 963872581550260282) (lf 106115691372703) (lf 106115691372703)) (node (lf 1859683) (lf 7969849198544423469064) (lf 1859683) (lf 1859683)) (node (lf 3514795) (lf 1044926383752790048) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 837764098019508268) (lf 7969930279830390702118) (lf 13221568645)) (node (lf 6641602578041397330052) (lf 6715425585324827770924) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535388921925) (lf 123159530209376) (lf 44535388921925) (lf 44535388921925)) (node (lf 202317723713616) (lf 8191093036038052151308) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 2214731789) (lf 12885426187) (lf 7674755370644922777670) (lf 2214731789)) (node (lf 11611234469) (lf 100067638165556) (lf 11611234469) (lf 11611234469)) (node (lf 14295916691) (lf 909801899774525448) (lf 14295916691) (lf 14295916691)) (node (lf 3482023) (lf 8781559987581718446100) (lf 3482023) (lf 3482023))) (node (node (lf 10805764233) (lf 6641602571436743295004) (lf 10805764233) (lf 10805764233)) (node (lf 4362526773) (lf 963886880704348214) (lf 4362526773) (lf 4362526773)) (node (lf 120410684874907) (lf 5903651732698609958920) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178809) (lf 6125039693076896153626) (lf 3178809) (lf 3178809))) (node (node (lf 10805829787) (lf 10469802012) (lf 10805829787) (lf 10805829787)) (node (lf 13624713411) (lf 9150639005135377612858) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 8781541966586139164680) (lf 1892455) (lf 1892455)) (node (lf 3408241) (lf 8191264183819008819232) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1122313) (lf 981883684142137396) (lf 8781541985277836836906) (lf 1122313)) (node (lf 127004935774371) (lf 7084387488397454164012) (lf 127004935774371) (lf 127004935774371)) (node (lf 1695823) (lf 1117024663211278448) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 1044939576550342668) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 128657088667754) (lf 1044953874362466378) (lf 1812111379)) (node (lf 16174817449) (lf 9150449850652492824628) (lf 16174817449) (lf 16174817449)) (node (lf 52232775721031) (lf 909818392046288934) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293455) (lf 7453205264187376533526) (lf 3293455) (lf 3293455))) (node (node (lf 32437673615379) (lf 7896017197248293535772) (lf 32437673615379) (lf 32437673615379)) (node (lf 34638710399003) (lf 9150593966940080570422) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332690001999) (lf 1044923083607244808) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260743) (lf 8191102050933888303130) (lf 3260743) (lf 3260743))) (node (node (lf 10625756950164884652048) (lf 9150395800859894513704) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 954875284410613892) (lf 117660629778496) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 135805189808295) (lf 5534689831825006821388) (lf 135805189808295) (lf 135805189808295)) (node (lf 3506553) (lf 7674701308757696561188) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1106053) (lf 1008892087766876188) (lf 1044953871812329508) (lf 1106053)) (node (lf 2617548835) (lf 105564391079976) (lf 2617548835) (lf 2617548835)) (node (lf 4765294601) (lf 1117009269511618636) (lf 4765294601) (lf 4765294601)) (node (lf 13355992209000575549482) (lf 7305586270103599759372) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 95118293049477) (lf 100062269456395) (lf 8191246185913173721150) (lf 95118293049477)) (node (lf 15637749925) (lf 963886880033259564) (lf 15637749925) (lf 15637749925)) (node (lf 16040845519) (lf 128657491050586) (lf 16040845519) (lf 16040845519)) (node (lf 16577781975) (lf 7231799298206673846292) (lf 16577781975) (lf 16577781975))) (node (node (lf 14295408787) (lf 1117015862219309152) (lf 14295408787) (lf 14295408787)) (node (lf 12550824083) (lf 1116991671688265780) (lf 12550824083) (lf 12550824083)) (node (lf 9076770979996205891734) (lf 7231754255613330292744) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3522845) (lf 7453340372176197894166) (lf 3522845) (lf 3522845))) (node (node (lf 18143888187405) (lf 8855274910680699322396) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362575917) (lf 8043699252721969889338) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457315872) (lf 8781397851398063046664) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3391835) (lf 8191327230915257237530) (lf 3391835) (lf 3391835)))) (node (node (node (lf 872488965) (lf 92368305684520) (lf 7969876236634862157862) (lf 872488965)) (node (lf 55528894308389) (lf 117659019165736) (lf 55528894308389) (lf 55528894308389)) (node (lf 99740291233317385788735498) (lf 131955086458956) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192090855) (lf 7010483400919983849484) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1187979) (lf 1080966174479351866) (lf 8191246189211708604484) (lf 1187979)) (node (lf 1053936882281627786) (lf 126455380754476) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1080987069898670284) (lf 1080990361923141732) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 958525) (lf 1044926382947483668) (lf 958525) (lf 958525))) (node (node (lf 84023517546408279781031942) (lf 16644137080) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7986405415) (lf 954868686333149238) (lf 7986405415) (lf 7986405415)) (node (lf 1117015867454570708) (lf 6051207670890045292552) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3408169) (lf 8191264178321450680342) (lf 3408169) (lf 3408169))) (node (node (lf 720662262378037388) (lf 1035944472997576732) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105565935583390) (lf 8634058113476532584506) (lf 105565935583390) (lf 105565935583390)) (node (lf 6913024067) (lf 7305793433487435923464) (lf 6913024067) (lf 6913024067)) (node (lf 3457381) (lf 7453340377673756033056) (lf 3457381) (lf 3457381)))) (node (node (node (lf 11074183301) (lf 1053936880133685292) (lf 1044953871946547238) (lf 11074183301)) (node (lf 810742502000967812) (lf 7896017206044386557996) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1495239061920104516) (lf 1117015867118256224) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16175194345) (lf 7453232280287582666764) (lf 16175194345) (lf 16175194345))) (node (node (lf 5436088337) (lf 981896878281670732) (lf 7969930297422576746566) (lf 5436088337)) (node (lf 3154468903) (lf 8264979113515059462196) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 738667312957390860) (lf 14698569923) (lf 14698569923)) (node (lf 3227913) (lf 1044957169273520148) (lf 3227913) (lf 3227913))) (node (node (lf 14563942549) (lf 7527046286976412385308) (lf 14563942549) (lf 14563942549)) (node (lf 8120705079) (lf 1035944474742407222) (lf 8120705079) (lf 8120705079)) (node (lf 1794253) (lf 7305604282303086018568) (lf 1794253) (lf 1794253)) (node (lf 3309881) (lf 7674566195271317061658) (lf 3309881) (lf 3309881))) (node (node (lf 10671579287) (lf 131951865233436) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 136351925076026) (lf 14161600707) (lf 14161600707)) (node (lf 128108608643271) (lf 1044946173351772168) (lf 128108608643271) (lf 128108608643271)) (node (lf 3506545) (lf 1044953871543894048) (lf 3506545) (lf 3506545)))) (node (node (node (lf 11342585993) (lf 1116991672963498036) (lf 1044946175633473578) (lf 11342585993)) (node (lf 1035920284480454790) (lf 8486340038001930223660) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7449747535) (lf 8634085150467459645526) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 1044942875085275148) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 136353670062200) (lf 1044957173300052048) (lf 10403094675)) (node (lf 131954281644200) (lf 112162266251316) (lf 131954281644200) (lf 131954281644200)) (node (lf 103367511432038939215151174) (lf 855777395541000234) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227925) (lf 7453223278585886048278) (lf 3227925) (lf 3227925))) (node (node (lf 85232590957989897477251082) (lf 8633886960198017777692) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 94905178124558541550665770) (lf 12214632502) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123710025162959) (lf 7231862342004387381256) (lf 123710025162959) (lf 123710025162959)) (node (lf 3457353) (lf 1044928582373425178) (lf 3457353) (lf 3457353))) (node (node (lf 10625756967207516209168) (lf 7527091329569755938856) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 6912860231) (lf 8634085138372831739968) (lf 6912860231) (lf 6912860231)) (node (lf 9076843046387410583718) (lf 6124985642184786214924) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391869) (lf 7453367401470543560740) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1597573) (lf 10470088732) (lf 7453250308979743342630) (lf 1597573)) (node (lf 11476967587) (lf 8855355982071061905448) (lf 11476967587) (lf 11476967587)) (node (lf 5973352517) (lf 9150566957436944203852) (lf 5973352517) (lf 5973352517)) (node (lf 130857656139978) (lf 6051225687487578062860) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 7527046280383705464964) (lf 1053942377691824182) (lf 7969903271426765963326) (lf 7527046280383705464964)) (node (lf 1400875) (lf 1053958872580833324) (lf 1400875) (lf 1400875)) (node (lf 53331750412365) (lf 1035951066443448416) (lf 53331750412365) (lf 53331750412365)) (node (lf 2039929) (lf 7010456383720266088468) (lf 2039929) (lf 2039929))) (node (node (lf 12147990677) (lf 1138788) (lf 12147990677) (lf 12147990677)) (node (lf 4094074901) (lf 128654940913716) (lf 4094074901) (lf 4094074901)) (node (lf 6510288983) (lf 8190984947447971807240) (lf 6510288983) (lf 6510288983)) (node (lf 3277089) (lf 7453367393773962166294) (lf 3277089) (lf 3277089))) (node (node (lf 10478020867438799962124) (lf 954868684588318748) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4094009373) (lf 112162668904506) (lf 4094009373) (lf 4094009373)) (node (lf 123710025179345) (lf 7674611221371986198536) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277151) (lf 1071984264998666266) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1409392645) (lf 1080956278874701864) (lf 7969885243834116915238) (lf 1409392645)) (node (lf 88255274414894044227608580) (lf 123156577386536) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 129206509461699) (lf 1053959974776815702) (lf 129206509461699) (lf 129206509461699)) (node (lf 131957436268774) (lf 7674566187574735667212) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1302667) (lf 12483387450) (lf 7969930296323065118788) (lf 1302667)) (node (lf 1417261) (lf 136350985551916) (lf 1417261) (lf 1417261)) (node (lf 1080987069898670224) (lf 16643981412) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3195139) (lf 1044939577087213588) (lf 3195139) (lf 3195139))) (node (node (lf 14429905047) (lf 6862945485923151052828) (lf 14429905047) (lf 14429905047)) (node (lf 100617327796375) (lf 9150449851752004452406) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765696389844703002698) (lf 7231799291609604079624) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3260715) (lf 8191291199919214952470) (lf 3260715) (lf 3260715))) (node (node (lf 4228128799) (lf 14228357148) (lf 4228128799) (lf 4228128799)) (node (lf 4362592289) (lf 8634085135074296856634) (lf 4362592289) (lf 4362592289)) (node (lf 15772442819) (lf 8191237149027105013768) (lf 15772442819) (lf 15772442819)) (node (lf 3457383) (lf 7305793446681575456800) (lf 3457383) (lf 3457383)))) (node (node (node (lf 73735) (lf 819754091852234763) (lf 7674701312056231444522) (lf 73735)) (node (lf 56628540153895) (lf 98967589650476) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912724082885) (lf 136353669906532) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007735) (lf 7453250294686092181516) (lf 1007735) (lf 1007735))) (node (node (lf 14026940557) (lf 1117004867103031372) (lf 1044953874094030918) (lf 14026940557)) (node (lf 7449468967) (lf 9150422829054728552500) (lf 7449468967) (lf 7449468967)) (node (lf 14295916741) (lf 972854493581082636) (lf 14295916741) (lf 14295916741)) (node (lf 3195149) (lf 7010456384819777716246) (lf 3195149) (lf 3195149))) (node (node (lf 972865490509791368) (lf 8633850931400998748188) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 8120606761) (lf 14228570166) (lf 8120606761) (lf 8120606761)) (node (lf 1843357) (lf 1044919785072312328) (lf 1843357) (lf 1843357)) (node (lf 3211583) (lf 8191093043734633545754) (lf 3211583) (lf 3211583))) (node (node (lf 14966579351) (lf 8633850937998068514856) (lf 14966579351) (lf 14966579351)) (node (lf 8338874188302428700867) (lf 963886881375436864) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777063) (lf 1044949471886704648) (lf 131407277777063) (lf 131407277777063)) (node (lf 3506547) (lf 7305658340891777351716) (lf 3506547) (lf 3506547)))) (node (node (node (lf 352267) (lf 837769595577647158) (lf 1044957170749915178) (lf 352267)) (node (lf 1384489) (lf 102266124582956) (lf 1384489) (lf 1384489)) (node (lf 6375989319) (lf 14362116182) (lf 6375989319) (lf 6375989319)) (node (lf 958565) (lf 1044943974596919308) (lf 958565) (lf 958565))) (node (node (lf 12013723795) (lf 1053959969877868630) (lf 1071984269159415896) (lf 12013723795)) (node (lf 1466419) (lf 1035944474608189492) (lf 1466419) (lf 1466419)) (node (lf 135804653084887) (lf 972881980969123902) (lf 135804653084887) (lf 135804653084887)) (node (lf 3227927) (lf 6272640665065582018582) (lf 3227927) (lf 3227927))) (node (node (lf 120409073868947) (lf 7084369465202851627036) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911276699) (lf 131953610063926) (lf 105015911276699) (lf 105015911276699)) (node (lf 1008928926708973774) (lf 7969732104954111623176) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3260747) (lf 8191210137324945391642) (lf 3260747) (lf 3260747))) (node (node (lf 15100813471) (lf 8633895973994342301736) (lf 15100813471) (lf 15100813471)) (node (lf 98531217821735768159698950) (lf 1116998268758032448) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132506789404841) (lf 7305577262904345001996) (lf 132506789404841) (lf 132506789404841)) (node (lf 3506557) (lf 7453376408669798318116) (lf 3506557) (lf 3506557)))))))
set_option maxRecDepth 524288 in
private def p33335 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f428b473b8cb6038c14783c505f91bb639d82a8816b1bb405a527386b22e3a4d6c18f135948f6031923ca4e3038c011801d24d149be0758487019149b6075926b891203228f9d1f3012549a614d8078a4cf0a6c932c65b0c11498e2d085168dd302d43be86e8a4c3489c0fa51dfa3be02d292fc2d7236d1db63b6877d8fe61df292ec0870191111e0448446a3c302d48f08132a4b7037492c444b8112112a92cc06b0191495e32b85f6a4ab0afc1295253855a003c0b95251865e0eea927c0370125493604480c881b7036c06446c780be00ec10c86c70559492e02f81328dcf1b9c05a425984b209923fcc72f0fc61d841d447db8ff21f6c33652498cb60bf2923c05f050600ec039524586e60e9a8f5c1b9017618cc1d48649238f0ef417e473380be47ac3d0873304c6003c00191c6a3d7017c36d870323d5477e8ef82688ec71f243b1524385a6196c17c46c1816a1b040fa5241877a48fe15f82f4a47b03c40e1807f06e60ce40b9922d24771bfc38552398f421d0291bc1c500fa48da3b8c7670ee148de1d381730eca1e8438751f3a3e602d291ac6e9016948ce90481eca46302ec17a522f8dae1b82916c0f102610a961b982a4a45713142b58540a453017c06981bd03da04c4913c6ff0e3948963e4873ea353019c02591a8a4471d043d086e4a443037416982f4a43f020c06e82d323f91b2e365878c8d8f1d0400a87a10d8d487628d81510a21486e0a483c48f2f1fe43cb52198dfe1cf23f4c7eb0fd11bbe37780b4a42f09c41a3521583b20eea8edc0db23b51d661bc86d18da21d62909c48b01914846190823aa41f125c2c2520d81b21bc28d9c0bb017e46ca8e7c2a70e7702d48e7873a8e731fc439c520b8fc61cba904c71d0daf1f8c36b520780c202d48f08136a40b200c3ac5123818e0eea36fc7f30dbd1f6633686b922461f62901c5c9237f19b48df87b0a40314ec64b51ffa2b217223fdc7fb0d7147f6029809aa3e301fc031821b23e20a9c39691fb8fe61cea8efd1df0e5d47e603191f0a3ef0f948ad51f58376063c05a809123e71b9c3f886dc8de3020c024809a8d9702d436586f08dd71bac05a51f1843609928f7c3cb09ea0ffa8f6c037019a46d28eec06123b947ae0398001026147a6026913ca3cf03c48ee51e58112121406451e3a3c202d28eed1dd01691bfe3f186fea3c31bfc8efc7e30dd5477637691630261476e04181af23651bee3f886fa8d7b018435e51b580e602d48da86d2a3b31f2438651d7877a07b28e1c32f07691cae8e1872aa3ab070c09851d38fe21caa8e8c7f30e111dae3f8876aa39f1fcc37451cd8e3207ba8e5c46f239307b4362c0b50d8346d438c4185810a061235ec0f1016a1b9c37486eb0d7a1b0436287190e121bfc0f781750ad604ca380c7010f921cc28e3c13100e6471637d91c38fe21b4a8e0c1ed021a1c6c37ac7f30de946fe40187d88573021c15c51bd80c204c28ddc321008a08ea364c6c90e651f063fc87c0a373035c0f642598e6602d436486ee84a3094400e8258831302140c451b78436098a0c4c0fd031146d63f886e6a367014404d51b181760eea8d7c06b043a09d28d6c067235146ae035821d04ed1f4e32686cf8d9e1f4a8d4c0e300f144ce0279132a34f038c17c51a5810a06228d1c525095245ca293c5270d51468611382290cf5467e29986a8a33b01dc0b2519b827e0d2a894c6850d411fde0b6819c8d9b1b343fb9128a3331a8433e9197a3121f9a3a4c7f90e91465608f918e8da31b443fac7f50d71464e8c58594a3231a2c1fc84f6a31f0c1c194518183c20eda2ccc6b90b3246043fb518d8d2a1aa28c5c7a723131b343fb86b8a30f455c0195185823e460e1848328a3031fe43d3517f861245f60938328a2f71a4c29786a88fbb1f7433651798bfa45de34886a68f2b200c3ca46a58bfa1a923ccc66d0f321fac3ee478f90061e3a3a5c7eb0e9545d617980c8a2e71a842ca84c18fd21fac3d444b7896e02f426051718442087c1c4516f871245b6043821f056d14661ea8518a2d7022424683d5089545a624981df0a1a16023aec7f10eb9459e20c8dcca2cb01b4205869708111dbe3b791638f921c028b0c40b0bae178433d515f86120c9a8aec0c1018a00ca8adc67f0b9a456635c87b50fd61fea8abc221044619ea8aac06d091a10228a9c6930afd454624b80c8a29f19bc33a8514a29b12240ea8580a2971a44355514988e212b28a3c489097d451630791438c12450634886a8a27f019c071829500f144f6033829900f144ee08a824500651466044848d0885144e28c86710a2544e624484bf01761612896c089079e44b289bc4870b0701b41e6840a8aff160c063857ea26b121c25f513380ce039403c513189121612897c067090e102a896c45f090a110a895c487081144a633e86b8a24f1ac421691258a7e1ae43ca912390061fd2890c2250569447e3f387b38ff21eca88ec6b122370b1c88cc6b90e8a1f543fe51178cf219c4138834aa22b19e433881d703b20d22889c6b1085a1512888c5ed2219269e0828182932f269c1c68399132d269e4d383931719133e26684cf0065443e359830507460e341bb510d844a09f2885c6b10ad6131429f51098a3e128c8814beb8a4614945f551078a4614945b046a18cfa1a82882c4a50952308a881c3f9084d) (ReplayFast.packedGroup 6 0x1a4909531983de024498bc6df0e354c560268078a6270b0c8f55311808a0c84086530f87a20fb2986c037031e48ca985c425029a41ca984c6d106ed4c1e24b8644a60b0f342045303806a014402980731d723fac980c6d501de0c8497fc6f502214bf619092fb811e043437b86e0a5f316e42fb52f7866a47543808268a5eb053c78752f38e7a0cd48b352f1829e3b8a94ec14b25113cd678f8f29253a3cd2977c6d323a61ce492f82ad065e0db41dd52c1a582497a976c6ff259f0cd48ea529785864a5a911c037019a488a1fec21b00c601cc36986fb23a61b9c35d87cd23f211bc1e384ed07fa4b3a975c45501214ba62c981eea5cf121c25c52e581be06d4234809ca5330afc94c52e3877a4b5436952e1879a13f420452df879a0fa296ec03107d54b6e8ab8252a44f163c27881ef244e04ca336c75b0cd94b662b7856d026648ec0ba52a7865e4a9a96bce4b23d23a1a96ac21b23a61ce4969c263055a4b46197836d0765139e27383eca59f173c2088e7a8e1b05cc38682aca59b455c12b52cb892a160a964d1670e794b1e0a792bea58b052470052c3a5623cca960c7310eaa0d8a95fd2b11c314af601f8193011d4aee01f808ea57305249588d42a56f4ac477752b5805a03fc1948256a5673a64958c335255f497c38091d4a55b053c74c46c38f261b0a955c6fb23a94aa607881bb0dc21b7437186ff0e0e1c7c8de817303da0cbc1b692a7877a0eca952c7950ada14fa951c1bb031a00e491952a188ce027a94fc4250836411c81d929d89ce4a6e1e683eca53348e415351f1843200ec8f8529780820864911c08f24460a9a94ac2bf24df4834934c565013d493e15f818b2419492e8ea835102194916781834f23a947168e283d3865e0ee21e8c3d307a219ea8fac32f03a6019c0a78f0300c2070c8ea9163016a47ce23780c8a38b01cc8e291d4a3e30a9c39e86d700e547be02291eb84320c84153823b0e4e1cf28efc193069946de07484b8a2cf482c92f5161857e093a1a6c0ef0fd50d161a2867306990e9e39f8763074d44ee24191ea8d7b071c35e474185b21d02401c01f2489200603d91f284b3018c12c47ff80c6477a3fec0cf23e91fce03691608d8f01fc36347f1824644ea3f5c2d9236d0a9603f82a48fc711ec8f74131837a04c23eec06d24d11f56036926e8f9b06f492547cb80f6493a3e4c2d723e11f1e212916680e7017c03946198d5e186230bc6af0c2d185635786148a871ac42a1453f8d6214fa2e5c67f0b9505ce03e817284c7018c131409380f6024a155c07f05550a9e03f82a682eb01f40ba408f80f6023a219c08108650ffe03283fe82ef01f40bb426780c6099a135c06304d50996031826484d3018c134413780c204da099c061026504d60308134886302042184435810210d2048c07b0121025603d809486471a0419142ad80fe0ab221bc081086d0dde35983768a8b1ac42a245418d6215021bdc6b306f50de63598378855301fc15445cd8cfe17322e3c67f0b8d172633f85c88f6b1fac3ee47758fd61dd23d7c7eb0f6900563f180148ea71f8c3a947278fc61c9a37bc7e30ded1b9e3f886e68d771fc435d477b8fe21f1a3b4c7f10ef51d6e3b4875a8e9b1da43a647478ed21d1a38bc7690e2d1eb63d787ac8f3b1ebc3ce47938f5e1e4a3c5c7af0f151de63d787788e2b1ebc38a47c58faa1f123dfc7d50f7d1e263ea87888eef1f543bb47b78faa1eda3dec8030f791d9e3b387cc8f471d9c3d1478d8ece1e323d0c7a10f951d5e3d087568e531e84394479f8f921e7a3aac7c90ea91c7e3e4871e8d7f1fcc35f47258fe61c9235cc8010d711f863ff86b88fbf1ff435c466d8fc219b2361c7df0cd9005636180148d7f1afc00a46bb8d760052919c0d300be48ca949c373038a0b641d3525f80c6497a8eac0f100c24752947c1bb251d48ae358922a8a4f1a4c293513d80b644f2895c06d225544d607291348887022422140a38106028a04fc083013d4446035911084eb01ac13a444581121112224c089089109f6035827c84f301ac13c427780d609da13dc06b04f50af604382bc856b021c15a42b7810e0ada890c08722410aee04382ba881701b4205414780d2051a04ec0830139026e041809a8143020c05049a7810a269a0c1c085030506060428180830f02140c3440d80da1032207c06d081d102603684088d4b1a44352515587aa45528f4c0e523d14436035910ca46748cc03952919a5a064c68d528f80fa03bc0c68172a51b16fc01947458faa1d12945c14b036d4a26944818f031a3802944ce3d03263ab23a0c07f06e60ab43a087a10dca46dc000808e8e5f0cc439751b780fe07141b991b702e54a1e38481eca4a71644824470980fe1c7c38d87c90fe61cfc3849252a50b07148a69283a44e07b2916c1551d691bc603f80d90e3a1cf40f682a703160afc378514d838a018c19c922c8b47168c8a652458062095a8fec07f01060ab41548219057e47f47f052258b5612fa208c06d082146de156870da44a1c323b2c7a10ec91cbe16e8063038a491439791b68ec3070c399c3350e651cbe39787e30ec14a0619883331e051e0e3b387828e0f1fc4383413181da04c293fc08503b649b293ec02f00360fb203cc06700f144fe026913ea4f7074406443ef80620fba93cc14b0a2d49de10e8252a4eb)) (q (ReplayFast.packedGroup 6 0x9fc17a82bf011e1b8436e86ff0e720aa41b683b3065e4754781875d02a2411a813c6d30daa1c1c36f81730542023a3e6c6d50dbe023c15f87cc8ebf033401b818f03263eac75a80e70786074c0ab8149208e3c0c3ae86d30df60f4c8ea475d80e609fc21282fd22c2412a378c0b31b1a08f472b80cd006e407c7b5902705b20dcc3ae92970e4e289c7f086dd04fe023c15f875f1d6a471482286f101d63eac91683bd05e91bc60598d8d203e409c16c823d1cae03343ae92971fc200dc7b58727144e09fc36e8091011e0afc3af8eb5238a411422681c500be01f407391c308de0bd405a87630de1470e07391c2a38b015c210929f20651d7e39386f301de043a3aecf6b204e071480f837305b202cc6c6823d1cae033401b805f00fa063c7d580e70eba01cc13f82871fc21d7c17a82bf055247ec91c92350dca11bc3e5844d093a41148e1c5a909711d7e7b58e5703263ad402b827f031e3eac80f902706e60b64378875f23f60ab4154821524a91d760c78fab01ce064c75a902706e60b6436987390eba0ab41548219057e3f8437887cda6020bd2378c3bd25260524940423d8166363406e823d050e3f8490f80530de10aae32d84be847b037404180b31b1a3dac80f823d1f56034c1558a27204e1f3401d80391fc23ad40da921e8f9b034c0dd805f00fa48cc03983bd0da61b6436b86fb0e0e1c7c0f791c31e0603c43e691d502e605d42b5832f06da41240f083b2a38701a40ee80c908de1bac16d904d263645449299044944f1c9c36980730002000c3f5472786e60b64383873923fa003c15642ab81a603740c5818d243e3ad47f08051043200ec04d809d00e60afc36991f10df61ce416c82ab204e0db40b68727076e077478191c323a91c9e17186c78ac2155c513423d81ba020c0598d8d203e3dac8e2823d204e0f0c0e9870b1fc200ec36380a901aa41143ea903b0e4e06bc75a91eb057e0bd417d865b05391c9e10985ab0e4d1c2e0d9921e847b363411e81af1d6a03bc01c87eb23fa085410c870b1fc21bdc02982d3021a0c6c1279301852e412a8fec373038a05ca8e2c0dd010602cc6c6901f1ed6062c90f8fe1047a409c1e181d304261b1c06a90450faa16ac81d8727883a411a363c1d3007601cc9808eb502924714781423d9b1a487c7f0803b01ba0b641b991fd0e7a1b5c03980d5208a08f475a83e380a24b9211ed1fd0e7a1c9c01d821901de0c848f586c7047a0afc1f1809b00aa40ca8e3c3b70e1f0ee418783888167407c07180b32656395c7b5870f1f5606ec0c791c7264d4cd637086e30dee1c7c086835b03d9471e067827f00820b0c94b808f20960b6c371904d0e3e195c8e381eca4970b641b983bf24591c3e72b827f203e055475a80ef007e064c38790270786074c0a78f030386492c385933382e64cc61b683b6a49703bc37b86ff2495458632d90448e1f064c01f80ef05b20dcc0e291df02e6085410c870b0e1e3f8437b9239009a0434154831b22c14cae059827f2643038c0248078a46f0eb406451f58c4a19dc111832904a902ce7b5901f23ea3eac0598e57246e4c9a922c029100e047c12a5237819e063c0dd821900820b0c94b808f26421b843718eb50dfe1c9c38f814b047649140f640b39ed6407c8fa8fab246e409c02480b30152035c82292e525fa3f8402480e31d6a4a56022929523d513c60f0926c81674bf47f080830376038c03380b309e20b6c82693211d6a052c0ac8f03208e03c4913932aa6430864077804506424c4437986f90e0e1ca494782a104754bf602480e3249f487c378c2d324d113c605980830376038c033821909e23ad40a581591e06411c078924f244e11bc97e44f1843206ec07180ef008a4c448f586f7057e1bc41de82f50536412a059c0830376038c033807d03160634906921f1d6a0afc7f0814b02b20864781904701e24c8405982db209a13c4995d049264707848a844f181e206ec278858f02661bf438291fb0f460aac0b68570a6430184153873d23f61bfc91a813308de13c497ed32301914a9e3228643250f16e4312524f837601f403080f10d7a1b9c05a870d20921c648b1836d03c207b495391d4a46f0b641b983bf246e395c0c780cf245948de1df837305b2038c943924f1d6a052c781928101e248da927c04906e603bc947924f0fd61c2c7f0821500061bdc14a9320a50f0efc1b982d9031606348fe8eb50e7e052c3b19281252548b60dd9286a3eb407c7b5922d078647d472b814f02aa3c0c75a92fd01524c9c989c03f26254bf60c980f101c64cac16d904d25fa3f8414a932f85fa195c825532d8c72032297ec03f05864bf2995d297264f44fc7f051f58786038c0aa8eb523ea02a49938fe126530a549105327808a47ac992c2bf036648328fac15b208e019c0e98083019247d416d904d091612548228419207547d67b5814f1e0603c40e1806100ce074c04180c908de01f405a91f50dde47641d9923906da4c948fe522da03e3dac8138373264e395c9168fe1052a053c1a29281070e27ca916c21923be48b2993cf6b204e071480f8373029e055478192811d6a03c48de924f0dfa3f848e8921f264b062c0b9524f84320b6407780450fd6493c8f5532383c24122990c10d05a60c6c127531f81ea051a31ac5d123f21cd43b38634a63b016c1f4531b83ba) (ReplayFast.packedGroup 6 0xa047d0516985ae01fc03180c908de4bb4375504d85ae086c0c582a1243e0afc153873d0dfe4b3c79dc2811ded3ca60418ccf00ce0b5c10d807f00c641349588eef22c23ca437586ef016a482c91c871f24be0ab40f6832f06da0ef41da4f2983c23cdc063848308fe11d479d8f292586196489a855d0975458616b807f00c603242378727077a4722826c049199e0b5c10d807f00c6062c150809d07520afc0f082a723f648d49588f3708ea411623492c2999f06ec0e18eee8e13053c384472785ae086c03f80630dd61bbc905923925a51c260e983c305ae1c240c586f11c3206bc3858e991dee03bc140931125aa1bca378c1d307860b5c10d81c301e21c341b683b3065e4abc37891d48e13074c1e182d702aa1c2470c8e99243e483477b82bf050247ba384c2d70436018c0e183a9257e4b3c378c27f0dfa0bd48fd83fb857e0a9a1d4c06700fe020c90680c902630afc23791ce81e702cc16b821b00fe018c07980e301ba039c0758d591b5635ac68d82a91ba20dcc0c787090e1a0ab439381ef000247ec36e9235093e0242079c0b305ae03cc7bd8d5907f63d540df86f11c5204c47718ccf075140ee32b8644999f065c666c14b1d4104c63788e2907f63d540318339199a3a8401f8197026203b437e86f5021d333619c86f11c520fec7aa81bf05ae01fc031804b0e423d740ac8f8d077e3e448f487dd1f163e242c984730d811d0692f873122c61c7c3aa813503ea14841b4472185ae086c16182a70e7a482c75a925e8de30fec7aa81bf05ae05dc0c583a9877e0cc40f687210eca0ea21fdc6f103660fea378c17707f738a4978833903920b1616283a782aa3a82162c2d7043601fc031803f01da46f437e870322c61afc36480b5078e09ac23783fb0b9e102c7c4417785ae086c90f920d1eba0afc14082a706624b22079c0b305ae086c03f8063074e1bc4154875d207633346678dab1ad60dcc3f587410e120ab407982c503de1cfc8fd91d9246a1fd49528176a0770b5c94b903b227e3fb281dc21b23be48f481d475d81160b5c10d818f251235ac7db8373055a1cf437f914d02963bba378c21b208e1bc46d591df247a1d72378c2d7252e1bc47f6804d2089412632b82f88de3086c8ef923d0de1411e04582d70436064c8198dab25220dcc156873d0dfe45340a48d42a06740cc0aa8ebaa0670b5c10d8373055a1cf437f914d0de3053c0aa8e988adb4a0492f43a781660b5c10d807f00c60e9c37882a9206636ac68d8d6b06e648f40418709055a350c0f7873f23f601a48ec923502ee11bc2b68dd503be0322819d0331cce492c71e50338166411c024903300f1411e10d87eb247a03bc81dd03b0296492c756503ba4963bba378c3a70166086c3788dab0fd648f4077875d9a86052469646f1874e02cc3788e67247a1d72378c3a701660b5c10d86f1035e1f34678873d054e0afc81d808300ce0b5c03f806303864ac4375827f08de0bd40fe80c8a08b409c81dc14f1e2d40ce14d90a0a04f4ac475ac27f00f133c637f814f09391f3610d87eb247a03bc95643a781660b5c10d807f00c61f3415483a71b56346c1b98083055a1cf48fd86ff246a45342378d4300d203240ef8dd508ea120c6e88dd90cb24a9a1d3c2d704360e9c0c582d70436483415f82a70e7a1bfc6788fb7031a3aec72bc14b093933c60c5920d057e012403c821b05ae0a9c39e920b04fe33be198925e8f9b062c05982d7043601fc03186f11b56346c1b981c501060ab439e91fb0dfe48d48a6846f1a861d7e034927a8de302cc16b821b0de2399c1b982ad0e7a1bfc8a6875d829e3862378c2d70436487c90682bf054e1cf437f920b029e12748a692811dee0a0492f449da59e3c5a1d3ce6725120dcc156873d0dfe45340a58e18855307140dd8fb68543062c906809b1ad601440c68d2c847b0dcc0e28331074e0ab2059cf6b203e02cc6c6823d1cae1bc43af82a91f5612743ae82db209a0a8405e80eb208a108420d904b206640ec1e685dd08150a8616d904d0376033401b8cf119de1f3436986d50db21c1c36f871f011e07bc15f82c505420bec0b981770fea19640798795208a164429f475d9ed6407c0598d8d047a395c37882a91f5612740dd875f019a4a5c7f09027017603ac82280cd006e4714210841b1d6a40cc81d80ef00b60f343ae83eb0dba11340485027a03e3dac0598d8d047a395c378875f019a0aa47d581bb006e017c03e90270da61b5436c86e70dbe1c7c237809103de11342c5849f09724112813c49d03761d7c066803700be01f403987cd04fe413417a82bf2446023c00786dd0dc61c1c373871f02ea120c24081ef0a72412481d858b03c245a49548f02893b06ec3af80cd006e017c03e83bd246607b413f871b0e3e0a1c36f91d120963f840478091057e127405a82db0542413494786571d6a0be48e280eb20891276226846f093a4114075865b09750aa67b5901f0166363411e8e570de21d7c066803701ce0f0c81382a9015e0b6c82687cd0da61b5438386df011e0a840b980f1208d0aa680f80b3047a395c15486f0a08f052478150278786039c7b58d8d0ebe033401b8eb501de0aa405782db209a409c3e6c07304fe4cba154cf6b1b1a0f0c073875f019a00dc94b8fe10f9a0aa23aec70726650aa63af80cd03a60f0c073803700e6))) (q (q (ReplayFast.packedGroup 6 0xe94156416b9ef605ac7aa828501ba0b5c10d83bf0662497c39687310d9247ec38f86db054e07b403982bf031600d404d416b9ef60b5c10d82850662497c39686c923f61b6c1538073057e00e48ed8ea08163022c05980b101ba039c075816b1f6e427414292b10d7a109478b8ebb029a427a0b5c2a905ae086c1b982ad050a0fda058c08b01660a1405840f39c32477c74c40b1811602cc16b821b058a02c40e282a901e6399c01b80730da61b5439c86f5055a05ac0b78149021e3aea079c1c505520b5c10d80f323b63aec077803900e61b4c36a87390dea0ab40b5810e816302cc04582c505ae086c03f806301620fdc15683731cce00dc03986d30daa1b6437386df0dea1c7c23783d31d7605247db818f012207bc226858b093e427425e865b21410fde16b807f00c61cf48fd86d7241648d403991f908de00f401b83f70b9e39c42c18e7a816302cc04582c505ae0fec079856f1f6e1af40588eba8d7b03bc9518039031a01cc36986d523a61bd492f834f021915be041806905ae01fc03181d123b63aec01c80730da647cc37343fb85ae086c03f806306e6289c156818b0e7a47ec90f86d7241648d4923807323f211bc01e83f70b9e3fdc2c18ffe87a703bc0c9810e8753081490f42c585ae086c1d48f1706e6289c156818b0e7a1b5c92380731dee00dc16243a985ae1d82162d21f1c3103ce15f82d323e23fb2058c051036a026a045c0b301e6022c6ac856f058a3b8c1d480b103ba0b5c10d83fb07a6497a058c0b103ba038c03382d707863d540e08f8f0d7a052c38480c922a2124c7c98f890ba21f248fc82bf0e6a1bf417c46bd85363e421d4c0e303ba019c16b83a90e4e11bc06480831c521af47ae8295029e052c38443a983ba038c03382d70436018c1e18f550dca052c750870922c2062c0cb83a91c511c267508f55010638a40db8197100d1b961e18f5501c6077403382d7043601fc03182951eba1b94064916108de062c91a83a923f638a416182a68dcb020c71486bda6263332162c2c50adf0a0489f8f5c858b0b5c10d82c5037206f47aa83c30d7a0fee384872c858b038c03382d7043601fc03183fb0dca0b147aa833524be1cb439886c923f6458c38f86ef054e04d40f782bf0ade0bd47c7829503c23d748b082c3010638a2162c6e501c6019c0e9872708de03240418e29066a0b12372c3bd07863d540f6833522ce1c721fdc0e305ae086c0c586e51c521d0439081d31eaa065c750804b07f51c863a0818b0dca38a4071806705ae086c393846f019200641fdc33524be1c843968f5d23f60a541fd474183161b9471483bd07863d540cb83351d421d040ac8f8c8dcb0b5c10d920d057e4bcc15346bd866a497a045c2d7043601fc031808b017602f407180dd01ce03ac68d8d6b1ba2063c0dd86bd1bae1b9491a8709a3f64cc415646e588ee11cc6ec8dc50bba40ea35ec0e301d637440738d6b017a0b5c03f8063077a0bcc0f687190dce375c23b84731bb237142ee86448263494492f408b85ae086c03f806301161b946a1806903ba1c246b581bb026209fc1408d7b1bae1d9c68d818f0d7a07b41de82f505fa0afc32b865b054e37646e887fda3f611dc91a46bd80fe1c6c38c91fb0d7a1b9a3b3c0832442487c06483bd0316472a098c08b0e1235ac0dd82d70dca350c0ee80690262346c0c7929722c235ec00c91cf052e375a098c1bb05ae086c03f806301064584064813105411c2604583c30dca350c0ee91c68dfb1d9c324863082230f0c0ee82d703160524696929101de487c6bd8281008a0c8496a86f302211b9616b821b00fe018c0e192cf25621bf48b1827f1bae47ec05a86bd854e0afc17c86570cb6376423b8dd087f70fec17a408b85ae1c2404586e50d7a1ff494b8f37029644f40dd913f1f4144f616b9297227e09fc16b807f00c63e8475780ef007e402c99a808f057e0be417a86570cb60ef4806900703da11dc3624f37a04e3e840dd8f36a04f0a54026814b036e47d44a34f3783ba019c7d09161029606dc403829b20151ff6045929c8d7b1b9416b807f00c6333c813929722d2078435e8eef1dee3cdc79c913d23d23c7c799804308aa11d43fe46bda27e03c416b807f1f42402496786bd25b21bec8e651698dca0b5c813929723a209fc033916923af006403c5169999e0b5c10d807f00c6032423786e7246a1c648fd82a7057e45a417a91d71ddd474689f904ca39f201c92281b6a09b4ac477b50278116063c9448eef0096409a372c14f07860b5c10d904d04fe055417a82bf054e1cf491c86ff0dca4af48e4d2cf1d3141360e983c305ae4b5436e8f29252e1bc477b829502aa0bd474c82bf25753ca60c9815525651c263848f292392413438491c91c7a06ec0ee8067253a45840a581b7100e0a6c74351c983ba019c16b821b00fe018c04180c908de473c13f91c903760ea437780b5031648e438f81ed24820a9a8e7c06703ba020c064846f05ae473c0dd81c71f9e45442498fd31f8e17443e491f9057e1cd43b386310c920be414d8fd0a39f019c0ee8083019211bc02482d7043601fc03183a90dde48e415382bf24d13ca679492bf209b0a0489f8e4a9e53333c794904d239e4bf479d51cfa392020c03382d700fe45a40f091cf0d7a03c496c81ef25da1c728e7c28125fa40228e4d2fd238b) (ReplayFast.packedGroup 6 0x22c0c5904701620dbc0a78d1a86df487c0a782811af502c610d810d0162086c90f920d057e0a9c39e86ff093a453479d40b19cce02c470c410d843636ac6a180b186e6453490c82ac8117062c15480b1208e022c90f92c68163086c127810c81170aa40c590470116053c05842a9843636ac127c37306624b2415640b1a09a02c495f8045241a04c615f91ea821b3aec0c68fb6816336ac6a18339255d022e8198d2c800702cc0458cfb19f23dd40588285021a3ae412781311cbe00dc03986d30daa1bec36f92cf011e3c3c001823102923ecc0dd930d0782446a001c08b016602c4001810d1d723dd414281311cbe00dc03986d30df64b3c787824f0daa1b7c04782bf00de05247d981bb261a0ef415480eb261641c2154c6d30ef60aa417d82f500560304324829d0bfe195c32d840b20f241c483482df08ee17443184131821a3ae40da8130855306ec03e80630da61b6436b86fb0e3e4b3c0f78f0f00d207741e9846f0dd60b7c83c931b22a241c42c89074849f043475c82851eea062c0988e5f006e063c0398fb30da61bec0a487268263043475c82851eea0374981921f013602747f582bf042e00ec92386d30daa1bec39292cf04763c3c18d80f50ac204b2086c2851eea03bc01c80730daa1bd40878285007201cc36a87250316064c72f80dd2606487c04d8feb057e085c90840038162022c7ba8cf90166417416e81c5050a0cc43b081311e1e3fac83b829700060b74142833102623fac0e28cf901de00e403986d30daa1c1c8e986df04c608540868e5f03260dba086c285007201cc36a86f501de4c0c169921f049e062c18d810c80073ae40018e5f006e01cc36986d50e0e474c36f8263001e0aa41b7c08f02e605d41b7911c8553063c0a48fb280070b74142833102623fac169921f23b6062c7d983bf246607b4001871d2416098a098c217248e1cac13140b1811602cc6ce81310552367407180671eea127c72f83fd0e120bd439082d5009a1d040aa814b02b249147d98ccf1e1e41cc07892cf244e1bec83a871909e202c23a0c04d1eea397c39082bf1d7247d401f8947011e06dc370814f0dfe1c9e9678f0e8e43064c0c78eb902aa3eca384cf751cbe0ef41e18fb30376063c0f6871d0dee1bfc9678f0f0296409c75c82c51fd51bf624a840a893f127c9908d9c8dcb0c1c193449f9b3a0ff614d90768263022c6ce80b302620aa614083a88263022c82e8d9d1eea02cc19882a91cbe04c47f5829507fa127c35ec04d052a053c0aa834523ea27fa1fec08b01663dd482e81311fd60a5472f8331077a0ff47d9818f250a409c787413186620b7410b82630e62458c8a68f0f02620efc0a78fb2893f3ecc0c783bf250a25049458f0e87fb08140a78155068a3ae40c9893c8553367482e80e31eea0aa41fe93291fd50ff60418331038a0b74033807d00c6085c0988263077e1cc43648fb322c61bbc8a6846f24f63c3a1d4d13f1fd50b160779310855341747ba83bd02623fac1d483c482630cc416e821704c61cc48b18755229a0d8c787832102963ae2058d2e920e1022e059808b016204c41548e29050a0b121fdc0eb24910b1601b8ce719ca0e8416b821b00e61b4c8e9873924be0ab41538391060a1d62154c28502620aa416286d3248e01cc7ae8039243e06d475042c58372037404182d723a64b5492f91f907860cd47aa8ee303820f4c7c7849709263e4c2e88f888553037404182a90da61c649238f5d0e16487c7aa818b03da0ef491082971f210aa616b807f00c6474c373925f08de0cd41e98ee282630a1409881bb03720b5c10d82a9058a38f401b92ef00e50b161fe82a98262070c0e381b905ae020c15482c507864b543698073006a00f401c816f00d21af4278849f07f51af63859008893f0374041841b084a127c1e9870b2012124c7ff449f9e6a3a621fdc70b200d0b1606e8083038e06ec6678fcf00d20f4c27884931f9a106c7e342a983720b5c10d92ef248d04c6142813082d711dc744413182d6127c15480bb01d60b14098803700723a047008425029a3a0a1fbc4750dcd04c610d82d707ee0ab41b680730da6474c09842c585ae4afc1fd8037261a4b8c03942a984360b5c1fb82a7057e0ab41b682a90da6474c92f832f058a07741dd42c585ae0afc95f83fb058a4c3482683bd05ea0a5c2b7d2b11e710aa603982a9006a00f401b80391ce23804743829704a600c427483ec893f05ac1fec2d70786074c96a86d300e600dc01c92c5257d0b1616b807f00760b0c70c8e3d01e20ff2154d24700e600dc725416b82d60a1404180dd05ae018c03f82a90da61b9c23783d304361ce415382bf055a0db436c871f23a61bec92f832f07f60b1435e91c8858b0374028809b031607b41de82c507650fee3b08eee87a701a40ee80c8858b06d48d942a9850a491c06e8073006a493c04182d7043601fc031904d1f4201a40ee80c922c211bc0c586ef2532026a0b5c2d70786074c15486d325aa0a0c0b542a983a60f0c06e8083248e05ac393846f019201a40b7c70b209905ae06e82d7043601fc031827f24420bd417e900b057e196c32b82a7200e1ff480640b1811602c4059816b1ef60a14714803700e61b4c8e98cee82d73dec0b58285037e3d540b786d3248e01cc7ae8039243e06bc750416f85ae086c8e9873924be)) (q (ReplayFast.packedGroup 6 0x11600a8003014a029c05480b301163ecc02280d720e2033c72f804925c901167d98f7519f233ec0318eb9227e03bc0c68feb042e011416283210de61be438391d30d761ca49478175098e0a0410b826304ca16dc11d830507220cc419b866d06ed022e0aa80b3000600540458e5f01a241c40b78f75014e02a475c819302620f0c0e983a902e703bc10b82c50de61c1c8e9817325a2098a0b7c2811fd647a483b4131802a3dd400180a901664bd482e8339229a1c0c3648263042e1af47f5408b82aa02cc00a81311eea3ae497e8feb008a0c84045818b058a1bcc37d92cf25e9022e10b814f241a3c3c15f808b259d04c6140810d8e163faa045c23b0e521c0a00ac003014e02a406580b30116034c06a80cd002a3d547c58e29021a0f8c750410d850a020c08681d30faa3e2420b841d1f223e0c7c6865b08ce16ac25b410d9ef6086c0868ee30662497c39691fb054e0afc0d9809b02a201547c684231f05043619c80ed24be1c048de40158006022c06680d501a602a406580b3002a38f40868e8082231e7c2b9410f850a497a086c10d1cce0f0c087827f07f63a1a087c10d1cce4afc1e181511d063a1c211841d0cb639c473d82fb226e0afc2e787c8821b0a141fe40158006022c06a80d3019602cc00a8051050a04349728fcc821b01440d78149208a027200ac003011602cc00a828501060354069821b014a02a40658063021a3ab47e680ef00724adc0ee931b0faa3f4c7e385d123f21f2439682bf0d7e0f247e08055254104361e181d3238d02ae1e883e8802b000c04580d501a602cc10d80a5014e02a403180ab1f6e3ab47e6837301de00e4156870d0e7a062c9058015243e0f1c7d0828323f20fd42e780f31f8d02ae04580b3050a000c04580d50152032c05980ab021a00e41fe811100a63fb48f582bf0366043a088c0a9019606cc90f809b02623fb2087c4690141043610d824f1d7503ce243840a8157086c127909c8117000c05380b3011635640558f7b021a38a406880cf1f163d541e1810f01e60e9a087c27f07f63e42079c0f3066a4bc2086c049021a05547aa80d725ca3e2a086c049021a4bf47ae8ea1008a02a406591eb057e0aa2055c0ab021e38a406781551ea9043e05581b502ed02ae0538ea1015638a406880cf1f163d5419880f305023d748f48f9081e7497c3989163029e3b8c07691bc81573a840558f55227e3d7419883bf06420a0496040ab836605da045c0030166022c05580f3021e346c06880cf1ba235ac1e181e9015603cc0878d1b019e4ae46b5410f821e0554088410f82aa052c08740f38156032c079834d02de0a046e88d7b01ae1c2c6b5434d80a24ac46a181491ad6035c9728dd081e70144086814b01e504360658eb481e7032c0798051256e035c97292c281e706bc07940ab8436029c05480ab021a34b49488d1b01de033c3868d6b06da0a861e1823d83a60eda0f4c27f07f6375a086c21b014a029c0548063021a4a2424e80ef0e1a1acc1ba83710222043c81381e9019e33747258045058a1bcc38391d30d7605d492f91f9098e1a342db87d883d338f49898fa0822304440f480cf05024b5a0f4c2811f4247a47e841118222033c06b8e80822338f40688fcc821f4afc06792b6821b053c1e1821b0152032c086827f05ea0afc153873d0dee1bfc8e480ef0222064c01f810e82234b3c70c410d8152032c95f8f290de23a64989913f1ded02ae05580a90196020c0868d2d022235ac06b8dd102de4ac46a181dd26361f546ec86351b8905be13f82811af6490c6eb41118786074c3858d7b05024b5495886f31a860444162410d8196012475a80cb01520434041821b02de07740f480d705424c6c3ea82a9057e0a9c3e4873d0e7e482c8ec925f065e0d341d9836d251e08f21a6c04905c601e2154c04924dd0a8602480a901963b3497e9295200d08f676785d11d8d07a60248ead25fa4a547d0416f8092032c03c829b0add04361e180f303161bc4086827f029e488479d410d81e6062c37883c303a64b54379814f02de0b1474c40f383a60f0c02482130aba0272058c29b00f1022e00180b3011602c407981e9093e043468d80cf1ad507a607980b1011602cc10d8003015207a46d58d6b06e60ab437a873e83d30144065810d1d6a4ac40a58f16821b086c0548373247a0ab439f876302963bbc94083bf252503ce04580b3000602a40aa8149021902c604581090166086c00180a901e61d740588e3d1cce07a411e40b18166000c054808b0316487c0588d7b05020aa2058c21b0152032c08480f305420afc153873d0dfe395c10d82a70e7a482c08480f30eba062c0a580b10ad903ce0c590472066346c086836f0551022e059821b0006029405480cb01160d3407986310e123aec7db80ef01ae427489f8fed0502012410d8063008a47ac98882bf0de6027c8e986bb08ce47e41e390850b9e44bc1e490908e13086c1b987eb055a03bc39f8ead0deb1d8c1df8331252518c624e80ef0fd6127e73380cf1f6d127675680cf1c0103ce059821b000602a4045834d093a053c07943fd8436093a079c3fd01e6034478b909d25620a0485091e91fd9127610d87cd19e21cf499282a6869b36ac1a68d2c81e7086c91e80f287fb399c91e8e188117062c04583fd2512487c24e818d238912761408eae87fb) (q (ReplayFast.packedGroup 6 0x9c05f8147076614bc49b43b3817e009c0a383a50765150e3598087010a0dec67186d0885f1f4c3ef43b38cda24da1d2c80d0ed20ecc41083a50a863a1c4108393085d21363ef87b70b8d10be1d0867d0d6603040448087254e10bc311921b1256399c35c875b06f60a8c42e4543874a1da440683b310420e4c1d085432436399c1778e87109a0d64424484d8cfa1acc0448087109a20a43ef86b90f6e1d6c1bd82a3125618942dc8899113a1e7611a87088a871da421783b2874b0ecc3b483a505d610be46888a8874b021c3b4880d076620841c9867d0d6603040448085254e188c74c8dab122624ac71483a51d561f843ce854311fa156c2b0891b1a5a16347c543a58106021c16a82bf07260e8433e86b3016e02240428f93085e10b43ef86cf074a3a9490d8866874b021c0428f7905b2020c7178197007e3d640a78d6100be0334400864d074a2282714c393010602147148ead1f3638bc0a681511d4a065c7ac4e298112020c0428f8d1c5205340a88ea1032e3d52756c67d1d571acc30986b90eb60dec18288a89d331da440688211d0f05b44898dab8aaa23f2433c2fd048e219a1d9c80d07662082485d2a70c45215635983911b550ece1d98769017e0eec42a464f8fbe1b3c327485782da242a42ad21b10aa0e4c33e86b31cce1ae43ad837902da215c1a9887c90af224c2aa888a90ab0e4c33e86b30112021c1e2814906520cb473386770462189442a82470fbe1edc42b85c90b663a1a42bc89906b220da42ac231072619f435980190052094c14b87df0d721edc3a2875b06f23a6442b88551d3f16cc2e44e9987260b340c98ebe9d0f227c1ac883c918f091c16a43b38ed202fc1d98e87101a202c43383930cfa1acc05b86b90eb63a6471b832904260bfc2a9837902da231a74cce8710ce049c4454e3781060214712ce371c49399e17f830506060ca44304e379cce3aac0c98e3691a30e8c4684e259c4a3d42746d13f06593a263ad83789d0f0d5c46848c791260d5c46348859efa3eec0c78e6a901b2034442880d017e158c0418085076608140db811f111639ee1a9886a910b2214455c205078922162b1888b06ae230a433c867110a0d74430486786ae0d4c433480d804e02fc73d81470ac619b447b4769804e02fc0a38769101a39ec455866d117522ae3b4880d1156047c431835310fd22ae3b4880d1cf621fc0418085036e08144558e8706520d3c4314e878ce61aa41ab88ba9cf7020c042814d02a206da3b4c027017e051c3b4852911611da605f83bb0ed1395e33e86a10fce22d63d991890cce17223b4c87f017e009c0a38e5722f622ec73d835310c60f141718149109e0cb41cf88b5046222c42aa856d11660f843b44e7b90fe02fc013814722f622ec1ac882a9c4b3a7c0cb8e249ccf06340c78dfa9caf009c05f81471cae45ec45d4e5791560d5c43f4e4b844a09da71ec28b24ed376610e828b04ed28ae51583e5143136ae1519308845708ac116867a9ad719ec11683888edb08741468276879711e41e583ff0eda10da2d0c5a10b0d34b607584bc99f711f41e585d107fd201e078880699f311142ab844a99e33dac2298f6684770a0c10b823a99df048c1964ce781ce074c0644ce581ce07540644cdd892a103a667c2cf043e0ad23b4c6b122b510d603484348dbb16cc2e5443580da144a0b5c16b1d1a11f474041718a7610c20b5c47102d5004e2f6827c800f11f430982db01a2114404886dd0e721da42198435000e004c1b781710559023e917808e999b03b40788df0944f040c8d249ff9a9a184c6a1480780c247823fec05b00651fe62dd86990cf51fae16c821b06721fe413547cd817a190a3e4c0bd0f7b09dc3bdc01d00f11d9e0eb80fd028d1d8e27e87618926103a1f8c48d07e11d760de91e302691d661c082b486e30a3c17c41a1873e023422e837103411d0606e809e8e7f0eac18783828e7b2b841cd8a7e8e4f0e744cd47218a6a1ab2389c04b00f11c364c7839917051c2e1998f068e1316c42e447078f7a1ec237cc6b70d6a16c490146f7823e0ca237ac67322f91bce33983288de303dc0c043f187aa102a1f3c3e7003e0fc235fc4a90d7b1f7c35dc6cf0ca5037e06f809e8cdb1a4c354463586120e22318c3090655186609f85b78d36146a2b7c307093d15b626484ea89cf446416544c78fbe1f1430c449f8d3604fc1a4449d85620e22105c20b078911a63d3859488cf1a6c09f85290a290ff638b86b887eb091c37243e3856218821d4c7890f350e9e1848382833f07ac0cf4375870248521b8c7890e250dbe040847d0dcd036e04180da869b07b498b808e866f157422341cd839a070c19b41cd839a3b7c0e58f7e839b07240e281cd1dc90cde0e381c51e310b162dc861e8553012404e424f8cb2122c32041ef8a96269a0f4c333237906ce047931703dd06be0818309030102c6071804f016105de0a3850102cd05ce07b81cf034a06020b7c25104a60c2c194413180b2139a086c49507bd02ce2e0928c814b029423a847f219d0296873847321a101162f385eb0cf500561ec83d70cf5000e0598003019602a40538015008a367406980d5019a3ecc8388e5f07c63dd40868eb9050602941e181d302e616a40c58212814b0a0c10b8eb9007203bc82e83210662098c97f872c81170ce48a6870104c5) (ReplayFast.packedGroup 6 0x1b4289869511de109427948ef911a10646d5489b8d2a249a41cc0c5018601b403485871c5a1612419c0c501861a4c2c344f380da01a40338de31a9213cc6e542ab91fe01b4035806900ce384c28982ab1bc635246c98dcb066a13cc8c6888c855723fc35488ff1c2601a40368513018a02e434886950d5a0aac4198603097e38a4477889a906720cc412883907f236aa155c0c5017201ac14282ab20a138b626885169c270314061866d0b0d04de1358701026d383606280b90aae12e247fc52f1c26383406280c300d6161c71488ff0cb6414247fce0d1c26030c06285871c52180c32d806d00ce377486c828511fd38a62e780c5017201b403584bf0c8a414486c85d121f1384e70680c5018602e40368067004a005c299852f0b0e384c25f8ddd21b20fb420b90c09c2717f447648ef80d601a44774e0d8a6634b444480c3018a14bc2c38dab0d4e1a4449283f9120936ae036806b00d23cbc19a90409a5b1a543534ce387f2350266cc2cf05e924c61758252924f01ac0348307069524261fc904291ff0fe441946c38d161b0c8c848efa0a20cd479f48eb803a09d230ec61b0c3a17c2471c6750cf208ba46dc21711ab0b7c13248a9a2ba102a450c5e50ed9227e31e85b90be122761e784428a97152c8d24899a34209d244ac06103961bba3e2c4d307ba19ea3cdc7c50f35224e035827700520322445c7e70f66171a443c5b30b8d21fe1f285c6907f0e7c41f486f8b8e115c430c78b0f7120fe04688378fbe1e2422e482b80aa028a414c089010e4a1a320c8490592190444e88991052020c043870904620b52414c2c91056190444e883f10171ecc385c7cf0c991906493825f0592202c41b882905920bac06086411042202c415802904ea0e9405f802b010e1a4c20883bb10c21a8c437892b0e1618ac811486f9e0240bc81290290c5613cc47f470b810a0dcc38589071dba13cc7b44861810e02148108f7106e640b2414c2eb105120de1758853105120ae175893090531824353480b85920bac30382c905d620ac014827505920bac1d280890106021c43f880b105221bc312883705aa188c2d782310c52193443085c890df20ec060883d0c8218ac7a5833520b5202e40583591139202e410886f06b2202c44c48618f5e1f4241fc089010e18a43158623113d202e4438393071e202c41f8860910f19f4359828122b21c22437c02904ea208405f8087010a21ba43fc02904ea208405f8087010a248c451884304be21be8108f7106e60eec816483f823e1602415c92f11420d6441f4821859221fc410886305c60d4441548219042049c458485d8106021c16a4821859221fc194832d0ce6091c41588b1233e0d6445d481987c213aa2c0c083010a08140db45438cf20c9a164c8bf1152150c164885d0abe20842c080bf103205b429a86a910a60eec43782a3125521be04380851ec60cc47b948538112021c33786249033154c48942c9859224da3ecc68d0b6a1f622a1c2c90a8624da40acef3066a3f722a1c54322f6241a325c4a50c95204e2d8867f0fb11b463688e1b089e3852368c45108a63c822a1c6d10a85203e0dd930c8da302fc1dd88aa8b0300a413e86d122ed150e27688a9074a030405f8029010a150c2c088130d2209f44078815122605b441048179e320cd481548138d5214cc35386d109da030405f85430b0222a41d280851026239c471856b02da205677283351edd203e48d856b12251b4601482750c0209f22a1c55511ce1554454885309da150c354851d0aaa0e940448083010e205440786750c4a204c477808d0546336436848158aae155446a480f810a02242a8856907221aa42aa86b3101e19fc475480f8a3a1f843d68809894616522a1c0c1017e022404286710b0e154229ec5350d5114ae295866c859322a442e8887074a222c16488090aaa19f41a9853d1212203c437453d860a0e443598083003202140b686b90a861d6c29e837905860cc41998edd1c7a3b6a404c3a5102e0d4c404880f8a6208440938160901b08441e2453d860a3834199837885930c141d2885d110e222c33e8089010e239c2a9855d0a7a0a8c1648815101e10b44498f0e85930c1433e82a307221acc35c85430e8e0b2440c453d90ba221c1d2888b11ce15742a98813060a0e4433e86b30106021429e88db101a023470686b906663a2229ec6890cfa022404180870052021431285af0b7209f400188d5011a1f6444a853d11c5225670683351c41224e1998854911f08c48ad488b8abe22542b1888e910f2174443888b0d120e4433e86b323121f9c29286a0911f020c0428205036e047c73d488b9016158c445488790ba0e4433e86b319c6222c3fa85550f2a224c0b6922b111e149404180850a5238b40468561110d338e47e85551a5a1554489885d19c60e4433e86b30fea1e5491589070aaa162c1d280c1017e022404385850a52453c3124ce38cfa0c14671855512560e4418282a30a8634b60b6891299c70e4435986b90e8e23bc151854302da238c2ab88d50593023416446d187221acc368830507220a8c42a837b0666384c788818f03263ba40ab8e9491af0844468c3bb0789219e0b6837890af3a9c0c78df49033203c0b688d6901b215c40c453f885a14fa3e9c2a3085a41747878339203d1da601b80728767175433d43a5874a))))) (q (q (q (ReplayFast.packedGroup 6 0xc3c1c5496994a6253c1cb8968a49f0e541ce839b12a9492e0d682d4a4930d4c5bb524582d20a7c1c451db875609c48ed49ed93da0d64564524386a629b2920c56515ed47ae1cd91eaa47b0d844f8518b861e0e248c581828e1f060c3878386859b02343ef87450599278e11b89e29dcb0c3c39f83ab0d2a3b941a3523984be3f9a916c30f244f1a641a5454f8a9e19ea911c3531315484639f83ab2421488634d813f0a29486634a91eea42b0bc406452119dca3dd2901c35715d547e602980a2a3e70d744d151f18ce61a9a8f7c6030d4d47ae11c9166a3c716cc357884ca3c30e7c52f4a53873e0e6452951df861e0eac1c251db8d323dd28e2c5af0cf5139e04684e6a19f41d458191c517cd41d68679074a3a316cc43f4b6f869e2dba5f7c68717dd473e1a78b4a93cf0d644f351cd8f5e21fa8e5c35316f9472618787f8a38f0f542468444a38b0d3c5ae4acd93de0d54566470f83061c3a8c5c30f07620e0a8b4c38303b2060a8b3c6af0b6647fa8b0c6910bf54546343868916cd13062cb84c10d412fd65fa835716d91f0e3e187af110d453633e867f162d31de292852318ed44f609e8512a26f07641db44698f2e11a288cc36113d5443e1ae835f142d43e600f8254a1a300b48d250cf86ba0d4c59b509f86ba2fca7cdc35d1f3542761af8a34a1230524289508589a600ca83cc35d180141de1ab8aeca0eb2b941ab8ac49f8f3f1c5755047a08e2ba2839c1f901913ece33086a08e4f0e3c39349779f6625da838c6970a2141be34c8346a0d725d41cc8aeca0d30d24832c1d701fa060a82ec35d17c9413607484bea08f0d5c56350458f5a166a820c39d072a26a281dc97907322bba819c39d13b140be2968510a057124432150298f8a112a0d1c3fd0345409e2d8884ca04b12a475d502387620d2280fc2cf0539403634885f0a0170d6c1a78a02a01307f41e2500789aa19ea7ffc4d5028616da7fbc05b07d91e963ca87a49e733ce40b24fed80460af27f5c2e901913f763158c689fa71a843438b0a9fa310242fd4cad995a30027e7c97b07322bc27e3c357159132b61ae8cbe97ef32b41ae8bf69f830e3c1ce89908ebb01843ae4fb783d63aea7d9c38f073a26527c6c39d072a26aa568cf8d15a20e4c4b44fa19f420e741ca899e9f4325b41cc8ae4833b07ac0ce4f9b86a62cea7c9c2250579131e35785b3098d3e461c7839d072a26327c7c689159d3e361cc838d12cd2b761ab8ace92ef2b741c989769f131abc58f41b3819e06ca0bbc1df02ed3c5e07a92b48e670a1439947eb83921faa045c2dd011539ee24d8f168fef0e4c3fb4e679cce39ea11dc03b04753e0e06892ea8b4307542d041e9839207a2152c2d905491f8e03287e29e0f016c783454d83b61532757c55b1d5d0dc607183708fbb038c3ee47cb819a1f2a2a5c1db0a9522fe35988be83df076c0f74f7da0d6419420b8d9e9ef7124c9704f7981ba0282165c23905953dd618783469ee718048bb4f6f805a006c12a4f5d843a09e27acc3351e6d3d5633b85f69e9719e41a54f3b851646ba79cd31f02cd3cde10b828104c53cd624b81e10b093cbe02b812c8e1b1c341c68393133d3ca61ce839f14b93c66345868719853c5e20d8eac9c5f038c17e489b87120b3c8b747c79136377c3e38de4913738bc44d4f1187ca30ba615c3e51855023e01b808e9017202c2e6454b820a152a380c70102693b3e078818f019e3b3a787c21705ba098a154c0d905513c1e14b82cf1e03087c1294ef783b61bc2400c0d108ee20021a6c5bd006502be05780a9031e0b0c020834c9ddf0e241dd4ee98bba1bf2772c225056d023e066808f00e53b8e082854f23493b6e06980729d9f06f41df928303d11536247854d0b093b362df843b0c3d24ee49d8ecd129e08dc4ae4ecd846608d44b9493b9272251411c893a9d8f468413b48e5803e1022470c8e50a42238246ac5d111a93afe2098ddc9d77462c2cd4eb9832e3ad6067834c8edf1dbc1ff4eaf80d201b428980c5018615542c24133839613d40994eada172108486d4eab804a005c2ab84e307d13a9616f82d720dd35a66b38d6d082635a2750c06d00ce3a666e68dc10826377a74ac4131a891b2e01080170a6204b2256c6cb09593a26151910e9d0f19e4339851a9cf742e421190de9ccf105c20e90c69c5f107420d90f49c53174446d4dab84360962693c2d723f134966e684151b8123c60de81f491db37442298d1c91a7234c1f288e891833efc20d8fc29137436c21290de8bf319d433785168beb17e433785f4911306f47a748078386201a419c8331a4e342c0c78d24906720cc68881931a9d20ce0cb818d1a1d13ce11c85cc855713cc29988e509e614cc15588331112180c25488f0911313cc4768533105e23042798dab0a660d6c44484f30a66226c4344dab89e614cc476882f06aa2302476c4f30a6623b2419c833055523b615588ed10671a9c4198daa91db38a447685fd11e123b647484f30a5e0aac7148025002e0fb40368067004623b447088f107f2180c175882f04a6214411a8ff5084235e2716c5b10b8d38a615584a911c934a60368d29083610847604d2980da019c69584131a51384e012801707d936ae036806721c623fe20d8de891df1a4c35344f389e60aac03680671c26378c20d90dc89e70aac70986a900d2) (ReplayFast.packedGroup 6 0x4d2e34c933d0cf54d2699f86f6a68f0f3445452c9879a4cfa88cd2c922322b929a2c0bb076d23fe87188ff21ed4d0e34d9006a6830ad43124119823200ca99fc30b061a00ca99ec311267928060358a008a0f077c0b244fb8a0e13ec33d46b58d6a464299ec31300654cee24484b8a673352c27a8dcca66f30942168c8ca47b2464488856b1209443e91e910f149a0d6c6075335a5aa0d749935333a5b231ca998c13f2442144c269840aa65f05640db532b827e0d12994c11f06594c9e96b8be6a0e74b1c35045b7828a16da61bc4a3186d03e607c80fb0cf5080e1019072a47b48f4592500b93e2402c50b4a0986b22822566c4a50d79280603480c3076e0d124fac6851905279e4f38a011599279e4fa89e6a64b2ae45f4509fa13e2c3254bc523152d30fe2918c3ea637148c5ef53178d2e17ca989d16d074d34fe7908d3f08363c725f7c6a106ba2fba948d29116494c462af84c6a60302ec1dc52ff847208dc4f052e58ce61aa295dc3cd0819303695d8c0ca57f1a642f952bb86ba2c8a95ac6af18d94a7688f8326a52308e455f4f9b97d22c141a78b5e8f7f2aec11c8b208a8315043fa47918f7e1e423dac0bd0b110b0631582c08f371e6c88944c7898e3e6c3da830f06124a427cdcf9b255a131c3da86f72523492458c51cb86ba2c627cdcf9b0f6a131c8ca9079a0f22c627e3c68718fd3e6e26387b51dcb30041ab8b7696fb3e6c7e344c796fa3b9494891cb1dca131c66351cb861e472a948cb7d1dca0c2458f4ee59dca158c5be8309160947ae176809e9dcb2df43da830f061247ac77252538d5e4aea922c6970cf60d362dd834ca4872fe40194b078a462c1a920c359147d473e02d83eb224f00c41294b7d8ac62df23dac5630f69447e121824b00653b969218a5e97b727c41a98a0296fb31b437b925316092b7656e835306ba2d025b7cc0906ae2df2588d2b5257d2ae61ae8b0494b30d5c5f449e3964a303c1a78b80885f10bc5ed47d982ae4bfa3e1c69b23351f0626987f88f6b131c639461796de2c42217d1cf15e90b0633f842f0c9a1f3c3d987c11d3e0b0430b47998f86185a3bcc6a1223e3a7a35ac78f0fc9151611c89e287530ea422b44c78d6a329435a8caf22f61ad42ac84c71dca461435785b30cfe32345578b130ef20e6c3fd44c78ab21ad48c287b50aca151418786af0cfe323463c8c25098a1fd42168795098d151635a91850f322fea263c545248a131a3dad29114b11e665b8834f16251de65b88c790f322c4a36ed2e519651ad68bd86dd1dca1ad43bc91850ab24a8463f8c9119762c645bb84c50d020c043ec8cb90d22467c63047798ef21ad436e85590ac63b949508c6d0cfe1fec2d98c4d188a2d7c3ccc4c506021a3c3da47798cfe1ad48c28b0b163e156458692c3098a449c92046b5a2f61ad235bc7790f711ad635a918515660e6c58c46b58dba3b9494e91850aca1adc35a8ab90b664c041cd8aa7152a29b4262842d06021a3c3cc910aa603158c58249e393c6297a94ec559230a2aa41cd8b0c95734a7458f46dda2f615642b286dd157232448c28c29197631fc58c84c50ad61a048934ab98dba4c048c28aeb072e296a36ec67f0ab24a842b2918526264c443ef87b7262e1b7458f8ab907ca13ca36ec6dd0ac62a8a36ec565230a156433f931326224a843ef87b7262e158c36e8b04a62f158c60c53138ac62fa236ec2390db94c461ca92bea61b0a34353530b80ae49da984c4a70d794c0e64d922b1911478e33f91e28c2f16cc30b5301872a0e6c54252ff8292145a6b5cd6b25114bf611c8708a2cf19fc8b352f58a2a145c2498584a5e7129422b52ed818e12e22cad2ed0b294bc6976859aa5df134c33d45418f2a1502976c7ad0fad4bae1a78b6aa5d30ee41c252e58c5632aa971c6af198d0fbe00e83eea5431abc95049e7a5c60d5c4f352e393ca0d8456052e18d121a145ab52d98a4a316296bc52517c14b565818a158a4a2bea500ca01069e0d4450a49f586ba0d7c1a989f4a5930d741af8a10987730ec29292c8a1fb43d47eb859121f90c5618a8382987730ec2918c56a5a710242fa52d180d2019c0b152c98a3e310a963c6890d0a2dea234d22b0ad611a2962c68923314b0e586856b16152b365668aeea57f2bc41cb8a5ea57b037417c523da47a2bc295bc76702b90c5e0428087070d0c5618a831700652cfe21692b6940328041ad8b3e96c31a1c3448b60a5230e5494852bb8fea1e5488952b986a6229295bc56b08d2442a95ac39507362a3a8f3c06123cd485e34c92169eeb0eac7ba52b3891612fa956c3ab11552ce65b7835306ba2ce2954c5f70be64a9624a8408a5470d4c5b552a18d62325a94fc52f229718048a5529d87362ae27fac2390736456a66bc08d19ad3bce7fa84f51de54a661d583c4a52f055c1e252958a66331a949c68916f906960d28182a1b3430486c84171bb94a461cd8a82a51f1d2c946c66b06454a2e1cd896097f31a642de867a96df2dbc5fc518b80a2037404d4ae9861e462c07b838894b329641cb8ae8a5130adc1c4510786ae441a56ecadd15e14a1e2948510a50b1a1465c528386a60d7c4fe52818a4a172493dd11f0d4147368e687faa4df0d4c5a6419f811a067a8f5c68123d51b761f286dca4ab1a5c33d52538d0231848f58aa2a4a30c3c34a867a94a7)) (q (ReplayFast.packedGroup 6 0x19dc2f84e9b81820224043855f05de0b8c164890b098d294e05f8087010a294c1dc838694a7021c042941b14a5215e42b8e9a9d4f38c47a681931d4d50760c98e329eab19cc7aa46f38de61a9aa0dc0bf28320eda8ebc0b723ad5066187937693ff27fc69d54178112021c3124d979b0e184c6cb5415862e5002a09c2e3059118d604380850c6950462688550a81f091c9944fed85aa3fb492e540d8562502e16a940981ba02729f5d15f2306015c9f554078bf6455430f5209a41207daa02c591038207d2917d22f0f95500e2fd8604a8030bac16453ff842214da9fec15106912b162fd860a93d72b141ac89eaa7f7149451453f988ba21842e6493b832e24ea0bdc17b23bd4fde158873ea7eb145c61d486d86ba21b29f9c525189d4fc61028166a7bb4f7432e53ef86060a8c1bd53178c1e4c5a9f6c5b90c414fae15882b304a54fa68aa9160a7cf17ec44c833b0cf54f968d78275044e0c9a8acc67f22b14f8e17f8326858f0e4416353e18c52193a800cd7d083a400296ec01d25b94f7e02880a2a6874d0c01953dd892e33929b9c1db26e54d6e268935a80cb017c03080651a814f6e0e181bb1a6907ce2c881f2a7b313249ebc69b027e145a8b9c6870ad645ca06cc5530abe060a024c04901b1119e26484668a7f131429f454f8a9e0e229eac4970c854de62dc9378a7a718dc16253d1832e0634710426985ba09a27bbc07f00fa3dda97cc487081d3d4e30186ac9c4f389c0c9818d1c71389e71381971ea53a7674e8df69d53190c97c86449d3b3a740c78ea8a79f37f420a8dfea79b00bc0a353cb948227bc11c89e0959308cc11a8b16949f293c564823314d5293e11b8235149d4f2601583eaa78f14e40c153c584560ad2904d20900e54f0e0df8edea78303ac25d53bf847249ea9dec0bb018e12ea9ddc53102cd04060808146a76f006c9db53b9860a0de2711c07f00fa388a9dbc02f07d549860de926123794ed60208090a263077c89853b3844a09d2208c48d07aa10429d8c25124ee4ebe183805706512b0e9d78b3506ba2b0a9d7c35706a62b8a9d6c13f02c9165e2b58596a7574d5c99e87c2a74f016c12b51f1a3e20c9a9bfd33f0066045419453578b7610142fb52b9860e4dfc9ab527b8cfe395c330865f23fd49ae33c86730a2948f6093832ca34349ec2e650eb8b7217ca805c05b26c93e5e23d8475090643aa7bad00b1eea0d441ad8b409eeb2bc41aa8ace96f32de4601834f16353d160e781809d5b468413c410f866a043a750c0e500ce0784935422d85720ad4116861e9103186c321481f80d2019c9d642ab9d421ad40358069055621e41ae8353103e01ac034806725720d141e1815c85573ab4155481f903e2202756c4e511f13aae3f786a09d4324cc15588bd8a6623e240fc34b061e2802155c06900ce058c75589050d6a24641558521233e24ca155ceab10f2031406185870d6a01ac0348ead055641547a28933066a0d7445288cd02423dd49d5881f1d4222f47cb816d12213ab62aa923c9d5701a40338021002e04b40d881648d6b3aac49986b5119a1a5443c834f11493aae35a88cd06ba21e2469c42b0c3d1ad69d78eab274e3ab443c88d3120a244495c84c50d32249435a9128a75f246429288d2a757030c034806700424eac1d58181275b0814090815c9d574e9c75553ab80d601a41a253a982da48aa9d2c303071e0de2756d3a7247a3aae469869f1d42155429b4ea180d2019c010801702c6059410285550259234e9d48933274e0aac9d286a311a648f2706cea11d5a39ec20b90c291a701b475585571c1a3a844698e7b21854e9634a80c300d2019c0108017274a3ce29d4d3a712662464036806b00d21a5434888a5124a24141fc851f0a6640fc19a8f2c9e130ccc1988f08a74f1a4c49988790d364ae29d2c163040a04b29afc06b00d2410633b866f06951c1e38385d2924f1a6449348e191c223d27e7d18f04a93e367c68fce833b0e640ce503ba08240ea927c56926bd25a69278968a29b1a048a6453d8d2a14f289dc2e1227547d616791f49e1f0cc4787480780fa201a9d1c67f231122d633f88b4a7430164055539f848e0c9a9cec05907d14e6e0a3830d06514e66359839323114e5e123915e98a7149462953958c4244842fd53939cce37920a1c1430a2e4d5428a5343a67a4d0a9c8c1390695411e34c82712551036606c809e96732ce482352b7a56e06da9c7c13b076d4e3624284b8a7171a642fb483990722d729c4c63705794d469a88c0ea70f074c0db53858172031425c538389a60f7a977c30f0f853c6634d92ee93eb3c644fa5381857a0b529bfc21d0f854df618387f8858f0a8c1634bd18d661abc5e8537b8d621acc5dd53798c6e1882803c697200d4db6890936ca6ef02140438388a6eb047402e50d1a1a20ad29b2c08926c94dce0f08384a6e312242c3536f816e0bd29b6c5f5262e4552969d31725a54bb605d92eca6d73ef48538591215d3e0e0218f82a6d3087c15d536783b246929b2c3cf00654d8e2928ba2a6c30e441c78a5ea6bf11ec052535da58e4662153c613054d4d6e1ed8442a6b319e419448398a4a2d4a3dac0bb0f6910d641c8434a6af09dc3e153558926102a9a9c4f5100d4d465eb83a317014d3e28e851318754d361b08357140528f651e84a314412e461c883971721) (ReplayFast.packedGroup 6 0x381c7058def054a0b7c00588071bf607646f843bf877e498217ac3bf03e902b60068df705c2380c09780ad03720b741c58dff0672002c3ff84ed04fe0bd2056c2e11c0604bc1c58dff001a37dc063808100fa02b47008df107aa075c0ec8def1bf6002c2768408825f035406b812e8793087c16782b687170b8470183738836512c68542e19c12031c05d865b097e15749de42a588fe37fc241847b1c1638041ea8ee884c7034c39942258cb212fa0d1c22b0579050606380bb097d04be6f981371a1500361e4812f001a342c09d82e0801b050409781d11be6034c02f81df1c0e075c6f881dd1bf600340dc80bb00e61b4c36b8739034609d49d982151bf20b64152848308ea0afc17c8e0b0cb2380a0d1c13b025d050609780c3017e00ec01e8df51bfa087413b82750d320cfc0a087fc825f04bc70482e10346382c6f782630ef6080e2f282768347152c05d801d00f204be6f781a3025e37ba0d1cdf303a637ec0ea8e07039e37c40d1827704ea152c2e7832f1c1647543b28702834737cc0e98dfb039e37c400680c7018602fc6698cd5044e08946fc838b06e6080c0fe893f140a0e640d142f5818e02ec472807885c302ec317400d817609fc1708def001a0bd413d81531c0a3824a1685e5279d0bd6170813b1bdd0b8613f82f505c2003217ac27f04ea007405d807900190b86170827f1c12177c2f28e0b04c737fc24080bb285a37f419784131c06098c2d08dfa85c309fc05d87bc801b342c704800d0eda44ba006ce091a16017c0dc80bb0b9e177c2f285e31c1637fc240800d1bde07740eb81d11bf637c46f982e100fa034c20b92350dde37f48fd87a10c66192417a8275276608546fc82a5057e0be217ac0c3017e09cc143833f02821ff46fa400d9c12177c70585e51bfe12042ec85e31a160bd40068e0703aa498a17acd0b04ea0874897400d9bfe13d470585cf0372031c05d832f026a1c143b8841b0fc60ffc7018e0100e2105c1e3800d002247746fe82e105b6117c6fd8df9088a0ebc17a93e68a97152c13b5263825e37ca8b1c2cf05f104be0f2812f02b944ee0ee81468ecb1d943d0913a8e770d0409b91630e76380a8b1c0b11bfa458c2f29207882637fa8b1c28f24e209da897c2871be91d7e073875e9dc70354a024ea1883637fa3b7c58328990f261488e0881171bac0458dfb026e37cc0de83c91bee1dbc3989163026a46f427684f51dc633323b7c21711aa099c705848b28a50f26147826381ca04dc6f981bd23ae44cc03c8ea11bfa007470383c904ee13d42e782628dd7022c6fd81371be606f413f828123ae38246fb80b101c623ac03c8dfd24c60cbc00e83c904ee173ca248e031d42381c27a82638ede04d2045c08b2896380a004c7312416458c37580092379022e19981371be606f42d08df7042e0a0416e826301161cc46f89163026a13b427a8ee39c0e076c2cf93708b4304dc1d0873b1c1109ae2d0912e826f382413580e1026e37dc14987c90b43007c03c4137853604dc6fd80e102b650b403c8e051bfa053c00f8def1dd20724705841f1c06515c895426b9dc637fa09bc13704d50a0e27e85a084d70a6c03380e100f200646734137890e516c701400b8392018419c800b0dd6481c905800f04d5002e004800b026d086610c82d705060992a2fc0e31a1603aca2ec41b1c05152e2ef8e0886770e042a5806d03c2124c92e80cb01c6342c19d87331bed0cee89082e52766392c34c833b0bd219eaa2dc0b102b637f4a2cc41f1c09515e27682df28ae38248f48f591be9515e3989163066a04d285fc27f01ca4c5485f5455809a42fa3e4c5e50f92102aa29c5cf0c8a195c704545180ce038c064544f81d6513470142d980fe0b64375544d884237f23fec3d10ff9512e7049449882602c46fe544782a63812277c4ef1bde054470243cb89ea0f2a3bdc0e30ef5498e23f92631c0d4e2620a8dfc9dc702c46fe815b082a3812475c28f0c5f23ac03c42f5a7660d0431782f51bdd18be38187a12766392c2e7822501760ec40f082fd1f26381c32493890c22382c241862e85eb0cbc77182f505620edc0ec94469dc70cbc1d783c3075637cc77181bd199a46f2a23d1d51be136ae03f8daaa4c711e42398e011c06022475050bf850237d26edc5d1079212041ff45dba4c6146a1d9c5db076536f66ed8dbd083642fa6edc413082e376a5dbc6af176d51161ca838f170532b66568b18a887063c0208591036530166028bcd07462deaa20cb7718020e8c5e4543f8a0613e433d543d951e29b41d18a7e828b0514a1dc69b0a292ede35886b3176d1c4e3898160a87311fc03f82db26a550de00f840aa86b04fc29b543380a204b2a18c059025950be10b808aa85b013c03c542b879e0fb27dbc3991f6d43ae31b90eaa8533f9c1438d949e133c2440b5427871207641c14ac783fe16b2534cac714d208e45b6418182060602a12c239151d508e5af8bad07462fa2a10c18f03654956340883e9d9f106c2098dc091873e548538f411faa3b3c745486b8a6a14bc2bf47f7803a00c41f641eb83d61fda431c4c924a9213e461886a9097213c4318391109523261ae88c891870d7446148c78106021c46348b38d621acc459541f85d64ddc2638677282d213e1c7839b109d506e0448087010a154433a8624a82718d4a094f4d8ce6))) (q (q (ReplayFast.packedGroup 6 0xa141408d828bc700c415a45d7805a006c12945a19ade16446f4458789921334823458382760c3c8114571a75e1b922a5c30702460caa29fc6870d0a1a243418911191a31d45b58c95122614fc586813f0a5a0d7c51c8271222e488428b87c3068a15dc202933d00ea339c0b2453f8d0624443438c750d122dac3428c95122604fc29684a104e209cc372853f09a6101428b453f89de139a284c5bb080a17c2277c057009a058a273c033022a3f3a250c3070f85120618386e5231e0d1c02b8e3c886b15ac64444318ce219e41a443f79b7a10846e443a98b7218121c5c42d075214fa1b9c4fd092608a217ac0eb228d0b2e181839d04724fbc15182cb03260c8a16cc39f09cd09ae3b3838484d349a40db42658ce61bda114c1e10b0d089e1588624834b073c868918301ee069210cc6770cde0d1a0bac2ab0d6a10d2002c47501a2114429d81750e2247643c186e308620014048420383b24e1a0efc65905f506fe06b83f6822311b42ab916a801b18fc32284910c490026088800d0012039c0ae412f8b2215ca088c00d01d6380c08880091a16109470285051d4104460888dff28be0032088c00d017a00246859305289d02d62908bde80c3474c087400d9c1202d41018e03001a37dc2f281be801b00246858285016a01b4030800d025e37d41138df91a4e1cb48fd811103be493470041df825e37d41138df900c2349c39691fb0222086405a806d1c12003421580c91076175c2ee86271c16184c41e411184360b5c03f82190406380c05a80091a16017c2378493091a12540888e071c02382c6fd81df04d248fa113c2031c0638240048d0b1e0e5132097c2031c0602d403680610012342c006812e8433080c70180b500da018470480091a16003413f8297052237d46fb812f825e1b4c8e9821911b637e4705849524b904be0048d0b025e491a101c0b51c12196c2438338816b382405a82290cb60ce205acdff00c238240048d0b016a080c1fd945c8407080c17583731c06002468584171bfa119425b855b07cd080e03080b51c12002468582f90cb6517209bd3b11e7502d606280c11c120024685800d04fe0a5c1488df51bee00ec05a8e0b11b61cd48e987710da63b6c6f9841b1c0649b42428e071c021f8c2778cfa816b002409b8d0a80c3002468580611bee02d46ff85d11c1604de1c5945c816b38242e780b51c06196c24392f9097e14ac30240b58012342c0308df70b9e04bc05a8493092a381c70582df084237f41e6840d084a381428282f51bdd02d60048d0b0b9e1dba056c7290db5022e03680c90056102a030c5cf1c120a4403092651c0501862e78e09052200344498227037e0b62005c0e504d50026704829b026e37cc0058e03025e02d46f781bd00c2038c0458e0b08ee44fc03c8df5003e02b46ff87c91bee0cd416f80091e6d02b600582648117002c70180ad0901002e05a813702c202d46f7800b1c0e12846ff84f50536022c32d860d23d237d429786eb146d02d6a2382031c0602d4250c487011650dc3ee4203816237f410184810a0a5162240c0b1240e37f2101c20302a602d4702420382a638141018e0301164be2101c0b1083e37f20dfce09052206fc101445f8bba1812074c0e90caa122c91243bf879a3ba21c5ce090677195424580eb067312ec2ae84be85eb072c39942e188fe4d4a16cc4871c050a9e2f485ef0cf50996a248e028453380c113c3731bfd06fe0df8227045250fc7028031003a102c05e84251a160a4c03c41bf80621032088c063025e0a14198925f24160b640df81c91be637bc0a884251c0902b624a800d28a20064056408b826e37cc075829b0016381c0e0800d00ce475c9098e0b090601e400f80b11bfa47a46fa865b0b9e022c6fb821705be0a9c6ff8487226a1024a2a858b09da09940888730854f002c70390bf082a2354702873502a61dc46f784f51bb5022e006806701d60a6c8eb92131c16002c703848300f2007c8f48df50cb6178c47587c90c1e0cbc39d8dff0d52022c6f742a585360a3c2fa4269877a04bc1e18df303821b1477141df85b60a9a005c48901ca002c702859f097e196c704400b9c12002c05acdff01624e22005c00b003e02b63ee8e0880174d540058df70bca3822005c493081214346f7850909da4d542e781371be6019c00680ad1c0602d40978e090bae17743f98e0b05be201c00581df1be237eca2a808506fe4d2c1dd41dfa6aa173c249840909da14346f781bd03be37ec0978dab100e37e419d8df0816b02b470184770169077e19c870104d102b624984090a1a02b405ace0b1dd23822056c1371be637bc0de9456801b06e40068df705c2380c09782a51a1604dc6f980ad1c0e077c0f081db1bde37ec6f88ccd05ba0ce403e91dd09420efa056c2e11c060a9468581371be6164423a812f001a37dc03181b9015a37bc0ee81d71bf637c416e807d016a1c7c17a40ad85c2380c23a82a51a1604dc6f9812f071637fc0068df7018e117c0ec8dfb05ba0ce405685cf081e0fc42768e0101021d7222fc00d1bee0a94685913f1bea085c6f882e11c0604dc6f9859108ea0e2c6ff81b9018e0cd496782810e061c1436487a304ce173c20783f109da380429d8570854b0b84701812f071637fc0068df7018e10942108e051bfa38242c193051ef6173c2ee84ed0a0a) (ReplayFast.packedGroup 6 0x14b4563485790ae3a9c0cb818d1c3d382e9618b1289b7154c2ad84da9c131d1c1634593871e29c2241cfd90b2643da23ec477090611f48734e07836e131c8d24e05a18e437c20990f497cf4c6c5f3407d80fa479a701c085222a2dd422c4e01817e18d41db4dff8cfe317a03fc07f00f6020472f4dfd9e324d0a170c07d05c11e9618383488edf1a1c3b7470381121c0c3d24b758cf6136626c84d70065284e1cc8393164e49cc502498993122dd44fe8361167526264c48a4106aa2ffa4c4c35906ae284a4a0c941131225fc1ac89a893130d541b08988928324f44a583571281339e01f8ce68e070f6c9be46d18da21c0c70c84551e6537ee239847708e243526fcc0f124c137de1438eda9beb039c1e182fa95c71a548cf499d844e12441f1496b92d60e541ce899c92d72b8c1cc896a9be70e4c1c789789a671acc5eb4889a67237a20e1c8890376070c773488991123b720e4d3db1a9e06f469941c5838a070c0de81c91ea107166f981bb038a3baa6f9d3c31db137c6123832c830307641bf81809bdf122c19c49c39386266a6edc5bf0b8225526e4d0cd20ce184c85e45f987e2188a2c7c5f9229d072e0e081cb1de116362c78fd50b1a43f26dec3351e35163e2c790fc92a70e3c4a94dab8a8a34ae4f88235046e297a693c113036d145626885149a170e7c5384cfb83ba07441e2923099cf03bc0c992fa831306240db4cd5836e15649b34cd38aae040a0c4c55903110ff607584be833b0ff40ce4ccd8ce619dc2f9442d898a05b42164c97990a16c48df4c858b6221fa619c6ef0bf51b0e28f84c50ad61b0a610c67f27312fe6253865297bf038498a4bc380324f225ddc4a91f6d2cfe21184151a5505162bc8144967338dc40e4ad7805e007c09645f9a6aa17e256acb4106b2285a4fac05b2535278e12082490065270e4e189aa8ed303343b44093819e024a4e1c3a3131510be561842e834719cc0d149b1873a0e4c56a40ff81fe44ea0d1c679034525c67e089711f820e4c56b41038206061a3c9c38f231113de26286870ad613dc3c98eaa8fc7109c3b987770f661fb43f1438b8ad6128c1c5498d8a52455495281910cee187a4aac117024a00ca0c8c5630321244e10893ba844b03ac112453f8b1614fa488c2d12579142634b850891d7038c475428389260a0a0efc0eb03bd23962af941e91b7020c92d48938a524f62440c69726ad21be2488880907b0a04787483b8d3e27d20ebc07b1c4506260eb8188833f0e5c0cf48098d223f42160c6af0581151618d8544900f006c78b47ff86222fe23fec61f092a03223f9c057230d1fbe02b82568fcb19c47a543f787ee36f420e8419082a36ea1fbc3f70fca108c20f8dc68fcb42cc2128db687ef0fdc85a41998cde19dc0cc47a98cfa1fec8cc87af0cc221fa3d3c52510121e9c3d487b30fd21f8e7d9887e8d6f1adc88445d38d1e0fe42d8825f0ba51f76139822e8a8305b42a047c98cfe16c48e643f787ee435a3decc9b02da275a3dccadd13c50ffe6618cc90c56331a130c07b00be47b2112c48b04490046066803700e61b4c37d876b00f6017c0e5847f026613d48da8011026a09841ff41e983d248ec8fe47ab8d2e145a3d2c57126fd0b361cf82cc8f4716e42de82bc8f43191430f45ab8b5646da3cdc2b3045d1e3e0ec83b88c2b4b94193442d885a1e6c30a478782da4ee23c2c3ab061e127a3bdc23126511dc68c786e5024649da3a4c2390f661d2494685c88edf14843bc476d816618923b2c3e518290de61bc93a50722297a39dc5590abe3cd239cc1bd24651cd628f856b23251ca63948955071a254a394c39707222632388c06d25911c166dd84511b711c0e3688f1e8e0300dc02080431aed1bbe00a84088dd7016498746db8c0234b2225c557089611b2364c47f09ea0ffa362ce211ec60b0c7ad417188f605c235ac0b7017e084a331c7fb0cce171a32ad0f5218e10846f240fb81f64212319c28f0689165e106919c89cb15dc2d684870a25116e183937d2485116607b8182832b3f347c5818f1d010276028809c832306440ca85330a52322a0cac1910ac206542998c38833300542064195832a06442aa855b0a3a066429984a3167e32720ccc5331969065694a81918322155464b85611866156c657851d0a5232142519172832319540c885610aaa4a840ca855b09ca138c99b8c210a3a14a42bf8c1d0d0e15ac26291730d421f9c3f287ef0f2e1e3c3d6922b09ee165c0c684131d8906562aa851d085a14a463a868723320e741c98b0d22fe2eea0c8c6550aaa4a840c8855b0ac23094272851d185216cc0ca9281233208c41ce839315ee18c45cf41958d0e14a460e41918aaa4a842728195094606443198c90832b156c0ca84a5196632942d983e510fe1ee43c5845b011a2abc17382eb147e0d845fd41958ab6065422b83e51949065633e87890fbe0e741cf839316262abc5e1918f0c622dc4123924083231554950851d094619f40c88459032a198c35091990fde06648224195832a3aec0c79252832b06640ca859b0f4a444a0c8c67d0f0e1e143c487e90f2a1eac3ef86a10b36064433191128cab274c2b089b10ab6271c2518555138610b44e7863387ca16cc437462fa67e19ea30bc69704e2466c995813f25de19e428a8517268a124c0f080c88bdf2ce430b45e9a852)) (q (ReplayFast.packedGroup 6 0x207e0ab86ca82eb2d840ba46cb80d2019c010801702ba1b2c096880597620aaa1c5c06700d2058c28e8879103e0aac196918f071608c44ab8825100a0e4c72b8834904b244c43c4823824e0aaa0f8c06700d205740f281630a3a20941a98823065207c42b484c10d12229246ec87900d2019c108815c911b01b40338d291d923b0c20b8d2e817309fc05c888d0cb624c2446cbb3123222345da84a311ba158447a4bb590f202e4175827f00d6019c00b8023176a363c14082531af92ed613f806b002e008c143828504a63f8a05ccbb31232223413f80c5017201ac25f892d09522ed4142860f20a52ed6446892d17662464254827f0172031425f80670c1e377a5d9c88d0ab623d2448c60b165d223647c889116c62ec41558359024e463c4464bb18a523aba448cb631232148434384ed00d2019c1558359024e05748c781e5098215ac4484b9b850e0a147f24b999b2607de1408d8083e301b40348e86814f07dc05381f0972f105c7e44a0190f201a40338205140124c643c806b00ce005c01189310bd11e661518798972b14d45b04b638a622d8643c806900ce08440b24b2d8a72110a387c70f076d22462aa88909403047c0ae4925a2fe23d2466c92522521f9c3d982310e1223a243cc879119a2804504d17f11f1233650488cd12660d5c45248799412233443c835d126528265b088a5141223341aa834f108a21e414b923d11f1282606183b90d4e1a44349892514122cb44524a0980da282484c83f911192d86061806b00d20d143f2935f24a20eda5a2d02512312cce06280b924492cb6035806916530ccc1988f0a941301ac03489cd9b7a40b23a3c67f204d0b2e3d887bb240a1d1c3a682ca922711a403392d1122614a415549578d0e1a2444644698ac2158c27185290a6614c428e838b12ae28246518c2718fa27342518555191e05b42344a09871637c42718533065a15842b18a090d6608c48fb8c3894e70f945394a0987220e4c4b049579be215842b184e30a5214c41c586b3231e19f44ab86870d122d845b18b4514ce261425183e5107d281e322862092af0cb46f885610ac6138c28e838b0d6608c48cc8a0707220e4c4ab83e512b9281e359919907220e4c8d0895c8d1f1a3c271812722fa19e433986771c460cb48bf85610aaa094c00f81910b46110c2488991856a18824c6c05b02dd22b67b283351dbd1e9e89f82a102b91a3e093917d061a1a3c711832d049a00cc3d383d51be2138c8fa819090570ffc8584821a0420a146d147a7824e0cb48be867709c61e9c8bf8ccf0c4206423d3c127231e0cb46f8917d0ce6467c3d3824d0fc63d7433982eb1d5218fc24891f48fc719dc3398679113217da3d3c2eb0c1d1a3e271917d0ce6467c33b8679024e463c8bf802b28260b244c688990c820bac27bc60f0bed138e093918f065a45fc27180b728260e9498a816289c7049c196917d0cf213ac02d87110ac2156c339919f1c46138c25b868f1be213da347c4b700b61a3c0b74797851a500a347c297052a1f1a2d1d3c50c4913de307913f0f8d138e02d82ef12610e2e2ad917d0ce6467c1868679024e0cb48bf899109c613ac2b185610a5215540c3838b1be2092c05184f7178e2e744cc8bb1177229f41f284a30ad602347398e750012168c71344f7824e0cb41c5917d09c626448bf918f104245fc1188679024e1584275851d0a521554347830d0f2e22b45ca84f7223d1e5e251882a8d1f2ed45cb84a30fc513de34386a10fce1e5c33b867909ee442c1f9842b07bd0e2e8be8679024e138c2aa84eb0a5214742b089910ce6467c196823105fe463c8bf8a090f4e126c4158bc716662e745d88bb90cfe0f9434786b1098a0e2c2e68c97179e1ec45e5879527a610ac885482b8fc62ed48b98bae8fc720ac5968b950d121f8a415c68722e62e5c3f1c3e523411e9e8bf917d0cf2049c2718563061a15540c38561132219cc8cf832d04622e6c09384eb0a3a15848c7917f0fc61e9c598835914151f8e25187e316511e9e093918f22fe1e9c5cc83e50fc70d6450347a790562ca43d383f30fc52e6e5e38b9d1332128c1f293f91f0a064c7614b2f965e39ec7678dcc965f377c861841721b528268c784b70c1e282459790c317320d6450583e5140d2e6659483e516612cbe25184a9173528265e38b9d07ca128c86144e3932245fc093917d0ce6467c196823107c2138c2b08a09178e2e7425185cd0f661f3c175865317a528264c8917f024e0cb48c7917d0cf219cc410805b09c637c42b0871107c208c4292882b0f4f14945948b3123421e9c3438569250e2cb2415c68906b2468450544e3932228241f0917d0ce6467c8bf85611732158c53a8bc70946264c41585250cfa023441f84e319bd2826093832d07c226448bf917d0ce6467c1188a0914fa15842b18b9d133229ce251808d27f12826093832d22fe463c1f082310ac6149433f85cd23421edc32f86890fbe29841cf897c932345fc093832d0462397c5de8a0914e60f842aa856317662644358839f22b52826093917f22fa463c339919f178228245974e5fa2fe45f4093918f165e19cc8cf8bc11cbe28266f88a089cbf45fc093832d22fa19e4339919f178213ac2b189910a3a29cc1cf8bbd1c6f08c493d4e23861645f2710d0b12142184c8304e1f9bae43a420d90d29c33) (q (ReplayFast.packedGroup 6 0x29de5438397071a29da5e7c94713be023450e4a059d3a4f44a0e8f4e93e728144f941fb878a07ec4114b899c4e2e2259ecba516aa316c54d8e8917c52a165e78a8513452b2e565835320ed2b2e59e835d159524668af830912313a1e0f083c48e7b06040ec86f18de20ca2094d3610e7901a6094824b048601a2740c0d7095939ee67d83c503c2146a094c327065a04a44284e1383c207742894ad99e7617d252dce1315b20e4452d406990a201a41944a619cf60e5c1c68a609cf72c9c1c88a6297ab0e645ea4ad5a69a2b525eac39712c51e3e184915f17aa1e3c8b74bd58612457c8b68382940b0d641ab8a04971b0adc5284a8b83fa0592528c3ad074d0dee1cf839314a10c1618282a302da0dea3dec7bd17a904ae428812b06512a161cf8a8494f72a2c1c6839714f52a2e54583911719280650088389ceb0eb49894e5f873e0e6c4b3493987260e4449c4c3d8a4630f2713c38d072e29d2711c3532405384e1c7839b14e938361a685f29c130eb44114e038c76101c2fa423f878a07f4411414389aa050a056c0ad047d37f605d82f89bb71abc5244dcd8d0a2ada2dac7cd256510b651c8a491446291c51b894d141e16d421644b5896a12c41e943b182760ec41a24dbd8d662eb2672c3af184d2f861d78ce4816b02d45f041438d36050a5efc16317be0582259c4b3095e03226c0c0bd018e084a5e7c397073225725c4ca8507222e1a543ca8707222e22584c4d90aa129be1ae8b088e531ca45e78393073e29ba67cc55119f20c9c694c031003e094a5cac6b31729349e2188ec6845b08b43114ce583f60f122dbc4cf0cf515f6268857d0b6d325e05d80bd0b09132e265867a991f290c63ec35f163128a65128521145130ce1c68ad2984f04ec1a2433f8cf20cfc28d4bbd8e1a4622095c12b17792f3e1cc87289797006c04b8cd4978f169432e4bc581ee061a5e0c30f075641a48ef4bbd823600ca5dcc69904e20c4c2a5845a86270c4c9c84bb5a3e625ca575c399073a2baa5d9c6af19752ec62b48466972b1abc5e24b75827200ca2a5c24b0a952d8e183918f0fe20c9a5b0d18306120c9c121824b168b03ec08a88d696674b541a988389413134c46b457590b20c5228ac5750a2928061ab932693c70d5c98d495787ce0f7a4aac63d0191227e31e889f091a0b12115c22b0575213633f884c923324648b7493387c204242b6468f85da0322234c12708d21a3a498c4c911ad24b6093918e91db02cc3134023804623b422784551a35249e2b5859883f3059c0b181f9028d161e33a8586924b514414e491d8cea19e46194919830611642eb8630802f005c7014913802e2dd226cc01709b1241600b8dfc8e07005c38148f9802e376a347c0170d1d1fce00b87f291eb005c4f148e9802e25523fec0170ff9238600b93dc91bb005c90a476d802e1db2273c01709cd03ee00b80fa869b005c1a648d7802e491230bc0170c2d233600b93aa8c5f005c317445b802e116a45ec017265922e600b91e4915f005c80548a5802e4d2a18ac0170629223600b8fea9117005c9a44879802e4dfa434c01726c9216600b923690a3005c99f4845802e4cf2420c017223d20d600b8ce481b7005c06d482f802e4c8a278c01709e1209600b927e9047005c8ba47f1802e1fc2064c017019100ce00b8032899f005c26744f59d823b1427a8e9687c702cc1f1481f8462459a40dd1c70aa120461188e9e900b0c1c377477b8b724e52382c7051d3d1d2613884a08e0b38243dd46cb8ef63a7a2d5c3910e8d138e86590bd0a763e1a1c5c0dd05f50aae333888b225102ce00b80b283e304540bac0172539046608a80c5802e090c88f85bf16e9030e1098f38817305e4693406d8d624492035c381030901a600b81290231019e13992be80471c1468b4017802e2e548bd80230555009620b90348047005c45e887909c623e2010c03b0e71005e03580250172005c0108823105d0086499806b004a02e40348067071614dc0b1401780d600944998023052e031401080170185008643c806b004a147447084e30555005e03687e70cfa208c0108017102204b48af8174818b01ac0128a010555030e19682aa80d7008c43c80c300d60a5c06286e522be235a0bad399115d0316499802516c2147403687e710f201ac17188dd02122d8c434885107361d24474406d8d421a1c482406b81722d8c4174025976223e2011c02510f202e442082e300d6019c14e80170046247412b806d0a3a280433f806900ce249445c86b3018a057409388f4818b21e405c884105c6216440d839f05de24b40f28211168901b643c80b9004a210403382ef018a01b45b083fd0f8d009643c806d00ce009400b81f102ea138c5b089190a4a0fb49c9417582ea07c643c85ab0a3a02e4062806d00ce009400b86cb100a14b42948919103e04240f882ef07da0ff4597481f900a14b448c85290a3a16ac3658879017203140128017103e07c417783ed07fa223240fc8050a5a02e44228879018a01b4033802505de0ff40988b2e900b16ac43c881f100a203240fc0b90a6e049c1c548058a3a16ac36580c314120eea365d18f0dca249c09388cc8b5716ac3658b631c2601b470646cb900a23e22d5c8250172207c43c80c500d601a43658b330b5623741e182ef0ac2246429b834503e120962d285652709) (ReplayFast.packedGroup 6 0x67c0b6855516d11bc68b3823124791b36357867d0fbe1edc59a91d116751b2e0938df1247a207c4c445ef8bde45fc4a88a8e8d13238c53145ef966e0e644c142c78c620c14357867d023e17bc34487df0e8a0d8499491830462459c59889fd1be20b1c5354689860a17bc318811f071a198ca078361230627ca331c4c714c118c635783050cfa198c31889650fbe1edc56191d116f9198e1828b3516762b042f7897f073a0f948f145ef8ac62cda2bbc7e70fd2130e3d98662860b0d5c1824347816e0bf2182cc0906ae0c142b08be8835f06bc378430586ae0c142ad8be8860b0d5c261869f264e0d1c34484c30aee14944d08a830d5e1a7c33e86b90bde1d6c8bf8555060915de1ab85768d130d5c261856325ad0d1e1ab86890d960d1c261869f264e147434f81271be215b41f091e313111a26365868906ae1b341ac870d272e2842366c69f024e37c44a0917f14251b2e261869f0a4a17ba344c3570c62503c2b18359142118c62b1907489870d5c35786890fb6130c31891991d562a12318c6890d961b3439487790462267c09386308d971a2436544c38d121b344b583470fb61a7c2618b87272e2622261c6890d421f9c3bc82310986457c38644c38a52130a4b5c6af0d1246643ed811f0d1229e4365c6a10fce1ecc36547dba0ea1a2436685630d121a843f387b30fb50d1e1ab8346898719f409393e30985206657c852115f5204605b82fa868f2044344896b068e204440c496b8fce4c6c35048198aba1ecc54f48118ab60d1e408868910320d641a386af142225ac4cf8bb892d71abc4b58bb8868f20645f588110d1245fc357867d0d421f9c1a3872923110d1e093869f1be248f41a3898892d74e5c38648198d122fac71186a10fce1ecc34f91d1085e158486747db92d62b42261c5b30d5e1ecc3ed888709862062565c389284e1162408c55f10212a7e5658be290231a242b180b50d421f9c3d98a9f0d3e433c5f1881106592b2e8e88bd8953f047c1a98ae48d9b1a843f386af0d9929e634f8eab1c4637c44c44a6790a20c9a4b2c399072a25924dccc63190a304a182cbf1060a2e124b5d1d112d525f61cc839712b125461cc838d12f9238e1cc839712a10abe26782af11c507c618481f0867f19cc19f412f88ea04ba09bc2eb026d07ce06b81f2936b0e4472f40678b7a019a035c1d900d526562bc8e18930b00ec6fb437d8cfa37fa19ec37d034503fe19e80fe8a831acc2a044e789ce0952331c67f0cc51cd63588734919b1a6c466431780be46d20f4c0d32411071e07881e8837f07040df412f838204ba002c1c7000904de14b813683e707040f9431595962de20fcc3170629005e00b8a7108d207e41fa919523b6263a0fcc01714e211a40fc89851766265463d93630722149454c498583f229c42348ea683f329c40fc898526520a5c9948967282605d479d8880930b29c40fc8bb3002e11a44da41f994e2259ca098175005e11a434f8985023e4ca42af8537052a07e24c2ca71002e11a44c289b5931e26561718a70930b4e5c8af8985046226d43bc89b9073e2a7a4c7c98f0726342a4c7c98f072225624c2c6870d12299c1cf898492bf257c1cf83911329257e53c839312bd29c600b8b27169e1ca42b18a70952f4c6c1cb8a96969f2d3c00b83090dee26aa5a7c017164f091ca079397247a1c32538ca7115020e445c14a71872e0e345384a6392fe0e7c5314a8f964e0e4c4bf4a89951e2a241c88b8a951f0e5c1c68a78933f2a041cf899e93572f542bbc9ab073e2a3a00bc01705c6005c6f88123118e05d412382e5273e19cc33c9397247a0fd45a7840517ea40bc2bc857701912d3e00b83f522a24e5c5e88247247a46644f1c9e30a462d3a75dc3e518253a8686590e3082e37a249cc6970cee24e44284e138cee19cc33c83df205617ea5dccea123312e4e1f28b92954b0ce456348fda2ce30fa1a3c2310ef1005e47e8699060e09c41a383a10f86005c37291db08d208c47538aa4802f0c1c34c8271068e0d2c0ee801722be0eda00bc69904e20c1c1a38e01231e090c183869904e20d1c1a581dd0626152c8ca8bb9069a005c94483b6927310142fd48fd91fa454449c8bd11c2611a4757cea7233124e68bf915f046224e4753c5231889384e8a88b950a463a842ad8c44972b2f448cc48fd91fa2e5263dc52d1766504c63d48fd8ab614b45d988fd16be0d5c5f48c7b92ce20340ba83bb080a384a5cacbb317a22e545facbd125b22ebe8cc868916bd2e562948469024e0cb42b6823107c2456c5fa8b770a4a4b12552c67d24f62e548cc86650d0e2ebc552885518f53a868838bea976718d45b04a7586124c3c375824b0c61277683e92c120ad05d64288174927349ec5d991988173081405c4593927224fc1cf89dc84df09bc52a839115a509be1cd8592845f09bc11749938aca3a824aec95d13260e7c53a495d87220e4c4ae49b595360e7c4da4b879d4e264c1cc8b869d57131c5c44ea7871a0e4c4d14ea1840a47ac95b4e8998da2eb45f48e89154505d643c802d02e93a760f083ba8e830b4c3a041f183e2460a74bc211101a389e79c81dd02c9259e1258cee929f32242628c9a845f0abc117437b86f6253c1c88966976b08440b349a5a0d60e741ca89a49613059c07a816495a32bac5da4a879f222b420bec17d1611)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcb430a8157064e19e40b886e50ce64a5c19e814d02461fe433b915f27ce4a6c0fb866285070a1c1428fe91fb6184c7f0423b80760a1c05441f7864e19cc33b867927ce45541f986e51132060430a851d22be0ef418d82bf22460ff4404802b111a3a740dc8551047610d45188b9b03ee29e211dc23b1312096e2548c588477096c141803b050e0dac3a887550e4a1b6411d8edb1f610a0e7fe84212029096e23e862d18b212a432987d10fae1dd43d684270b3600f4069825b050e211c18b425b9df21ccc7f140e985c21a44354823102e21fe412d9009078a4a5c073815123060ca48c781af0cf219dc186830b1e7603a414185dd209209340f286910d52147432186290cf2124424b915d0aa2384c1f085d506ca12a43d845d5937610d462a8f090e8a2dca1b2c65125e21ec2141d21f0d2217ec8aa89f5050611b42a8856684b70f0c23b8123022a0b840b8825b016e02f4174834d24ee094c01887cd10110a266c484131b15096e17086910d520f0c23b814d064a05c48b182f9048a093412d85d50bbe0d2c33d86430182031c48989a71ddd096e0b882f9049a09148b183bd078611dc08a82e10d221aa40a68325243e08c418d86e7065e0d2c1d783650bb222843a886df04b60afc3fc8691261e1c0c14483fd24b211b447987db094a12a446c42898182244c2bf85670932113424d8a2f0e6e0a243e587db086a3a1474986131cc50a261448800945f1ecc74f87db18b920063ed8a308dcf0be41268245235e1a4437386ef22c20d3405f86350775010e0328a990392298c53c89890046104c0218ea51002373a373c0c122ba0d3400a854288ef0ca407f815c85c305c430441c79a4635346b08de11b9e37ac06882e08013071c0048473945e07361428025804a108420d9030804b009481e40399cb210847294009807200dc00441c7839a01940eb8a831532071c19980d106ca1d3c3ab86e708e611dc6e7433386660cc419a84131e29071e7be8d451ab636b46978193038d2a6668b8d1d08263462541cd151b1e03445414a8f9b42379c3098dd2950734e46a98d8b05c2364a53ccd971b1928467b992f90ff2259c50884b707fa1aa406084850ce219bc0ba846507bd05c63fc817094eb034c0fa40a986d61d3c3aa91d30db23b6c0398769015238c47078f591c6529ae19a8d6494c736646e186131b7129865098d3e866734fc1998da6945f0dac3aa86d900e61da406a8e7d082e39ca509c421082e3caa0cac36b0eaa1b6476d8769032927ce0e4836b0e9e1bec4b289871343033c0fa46c58db21d541b5443d80b2016c196417182e23dcc13f83bd0636259c176836b0ea21d3c3a987550dbe1bec8e9871d0db210f469686ad0d4e0b8ca09863f0ce219cc337809b02ea0c9c194815922da1b140a092f911720f7a362c68912d6455474c46898ed23a2c2108e76887b10f414c84ab8c2a0564196443d89560bb44b38f7304fe0ef4171809b142227cc14b8291064e1b948af832d0cf219dc18581a32826055c0a6929710f206042b3868922aa10f432180c9037226844c389650d8a033c0fa81ed0946063c6ad46898d121542508c141052e1b948af832d07764a5a4f9c44d12ce0bb4171809b04fe11b4044915502ea00c431f829705220c9c8af832d056e334c0ab814d0d8a26863b481951db6261444ac03d1c8d1b164c389650e02033c0498091031e1b146b08d571c523542239c41308e634fc44a8dbe930f343468a92cf1a1d05c67b992bb07ce09fc1de831b12ce0bb4171836b01360fb43a8874f0ea61d5401883cf0efa1bec38e86d9130e05c428e84aa931337846e886131b3d261e1718f7304fe1ab4353863f0ce60ca40ac82b708ca25ac3b4897f903e106c745496b9bae368c3098dec82e30a6c1f3855708ca12ac4b383ed079e0f1c01883e705c60bb404d8f73257609fc35183d114ea0c1c669817089570a5c30a4171852e0cb40ab814d04fa05c43b48195130a393420d8e48832b38fc20d8e3a82e30f9c22683bd039225940b889bb086a15fc6ae818f1a3d05c625581f503da12a42ca819502e2356a255c4ab019e34724b2cd351aca4b3c6a74595895216524a8ce671a49250607582f891c7440483f861321e1221e8728839883643ea40fd0e521a6184c8364435886a32ca405c67707bd0a8e5d282a315351fe629e85350c2a44fc74b47db8ca61f3c3d98e9f18c11ec64058c4e886b10d464d45438bf64f9c79d85428b2b165432947999532313c3cc8ba28e8b221c3d8879518822ea49d48c4a8e2b2d64517825f18c51bc637286cda27e4eb2074c14123d2051c0ae80e9209a121c44c85fa8d9712dc97c846107bd1a263b183de8cc70f146fe83ba8a2b1a6c296813f0a2918c63fc834d114917be342868717d9113e343852123310c1622784551d05067e5b7819f060a2d7a0cfc55b15ba198c18286af033e18c433e91890fce1a7c59b83610bde20e4350419f8cc62b740cf83050d121abc33e8b3716a60d844fc87e11be2503c9cb87150212260c59581eb0aae2d42344cb3707320d844c1940f13f1198e2b0819e8c63198c34445ef860a1b2a163d2e12331067e3188305033e2cdc1b086af058e17bc34f8839060a4664365d2e114e227e20cfc67d0d5e0c1431882c70bde1f8438a869f22fe1b2c36686f1130e2db45a38a6b1662) (ReplayFast.packedGroup 6 0xb5c16f8da485bb07243a787530df61c744d08964815f0094142862d258203340698e3480c3196c175869911e222841fb4009802e0ef418d85fd00121b94193915f065a185433c8673061a0c2ca00812302ae4a5c0a68ead00660bac19e818105e6195c32d809b02de018438a83bd1d3a29240578287062d01860b7869f00c105be891840e80c305bc1e782dd00c227fc1708335050227e216ec06114f105be012806105060a0410b8a2d144a1f5c67140439ed23d9c20b8d528013010c00b85fd077a0c6c17586570cb6487c6ec85d722da0ccc8c18329231e05bc44a94010ce6263400f8035047e0f14354840d02a23d1434f802505ba0024435848f0aae1b14239802316910cce00b82eb008617f402b825311e200c420682eb0bfa376432d83f7004a1a8c45087148087005c02186a90ce60ca402b82eb04a623c401885fd081a0cca382c7451b210cce32d83f68087005c2fe89a7008605bc00f840d00a626348c193690d462284a008f3b0bae0ef418d86570cb6225411f83c502a23d1419946c5866a0cc47898d3d050a28aa199c69f004a0b74004848f0d8a26241998b5e85bb0b5c16f82dd20c5010e00b86a30bfa269c4508f3b04621a7c02b8157064a4a5c0a6825311e23c0401882230cae196c90f80431cea45bc48c85498a9219ea021c3bd0e7a103418d91230896111401286c514c6010c4dd870517251b162398037007a1b124ddc9ff00460cd45a349a785d6005a364ccdd07bd175689f85d483ef09fc1de831b065e0d8c3aa86d9243e1b22012c02503ed263e635929323311f463e88de492ff4e6c0b14913987e331a478d12707d9236610682f89143463c18393b1029a0d2a44ad13b0f4d005e00b8c6c907b431c6f2939308424be487a48018c2643fa3f5c421225643d23f4c7e9131e1fea3b5cda11b22351c3f58dae8e8b40dc20b903e81d305041dd401781d2005c3b5913f065a048c372915f01c601e413f815902961a7c1de831b051e0b8c15c87370e8a30ea1e4c3351e8d005e07483c9064e1b94185876b1002005c404c27d05392006074869f07921b948af832d064e0c2c3b58801100b08440ab8173029230ec7cc8f471bca405c14383c304ea42b4a17905690030cb4091832706161b9434f83bd04ea20042f486d307ce5024515880d1f8a39dc6e08181101e3e1a400c32706161b9434f82750aba1b4e61d85371bca3f5c80b90571c4e261485686d323a620f23b5c76b01d11f6e1b192c10e9e34ec9558d54815f02bc6b947d7866a0d8c960874f1b4a366c8e988d48fa30cbc8b6834120ae0a144ee462d839a18b41b146c59cba39c43098e788c5b29843a9871d0e9e1bec47891d5118210847ab43c981d21a7c1de831b0ed60f240fe820d042230ec29b859f04fe005c1258243048e026c36486d90eaa0d8c197941302ea00bc0a38f47066a09f482b459f8422083417c8537049a18b41f683e708ca0f343e343c981d21dac18d86c50b3e05947538de51fae09fc1de921f05163a3c1e4880f13ba3e6419787668b3f1b141238243049603a434f8537101a487c23b916d064a1ccc34f8537101a11dc08a82ed002e09fc3b5859f0d3a166c32847cb92d61c0e6e48417103d167e34f8537101a11dc0a6876b077a0c6c19783af0c7e167c597836322aa1d544b586d90d11167e1b187550db21d4c38e858b0b3e22e447181cb0e051b1607486c502ca059c584832500ae1f2c4068e9706864c3c3e882530062136c8ab47d19d2e1dac12284271d4e4e4a3e5c6c502ce015c584816501d21dac34f83bd063630ec6f287cb1e0249dc83e9057050a4b041978331227642b23e5cb0902ce0594074876b0d3e30ec02b8325059e41f431683ed261e50ac1e690ef0f96184c3e3824f21fd1f2e34c87ada276486a362c0e90ed61a7c29b880d08ee0c9402b81150f5a094c17c9277006203ac36283ed081a2cba3d6c69f0a6e09142ae85a507921dac3d68dd907ce18fc59791550f951eb61f387ad1e762cbc8aa859b0bd61f2e0b887b1945637223d6c3e70d32109c597476b8d3e181400b860e8e8b20341dd912303c22a9239bcf4720ae0cd44ee47038e0625aa399c55d07cd1c0e3b48a751c8103a60748c728ddf0a2c06484030bea08943e346e78b3617da364cde50ed23a3a362c25305f200c411180bd0f9a4b4a328c5a5165d18b661d8537218e379421090f51cce121e24383fc8bb3389c1e245d5a3520cb22cdc01522ba1bba213c307100a00548ae436582ca33ec79c41718b3625aa074c3bd02e20d9407486a70ce60c9c19480571a5a45dc7ae863f0d5a1fe40ab9297243e109c2ea85d928560f244b545d9965e455420780bd22c625aa2eac0570c7e0c6c2ec916d0ba9177e14290430836414a2ecc31b059e17562ea92bb07da0f3c4bf859b006e06522eacb2f22aa166c36286888b370a14410905b0c26412a255c28520b5109e25b81410776226c2ab845886cb44fc25540e982e203a430442e19af636143098d74850735e46be84131aed018614483cf050606541b5803700761d3c7088e4500c2390a144c1cd032a00dc01d889483ef0a246c740e981d20cb430a915f0dca4a5c17081f6815f2a0c6a98d871a2a02bc6b2423b84760c5c142836b032a1d3c01b876b1c2239243648e4e862f3f7c20d8fe285c3448c32141f781d2)) (q (ReplayFast.packedGroup 6 0x5c8bb93eb03df0034310410187ce03e625b8b2e802f093c18480030c220ef418d860f0c121a7c2e785b90d22460c9f586a90cf6015c07c86eb14a20e2439f810103de060c8d785570ff2055c00b85390a9e135c05184b70c4e4a9403f8025066e008c54c8d69085a0cf41e58a2a885b36fc75f8dca879701940e0924f1686097419a83170b22351219ecd3f1b6e0f2c6dc4337804a11cc1b18037007a0cd470a433381ce0be2127c337049e0ccc2cf4337866e093c0018ccf02ce015c584842d06ca49dc12980310b820cf40068340885b333c02b824505d210b4238c3410c8a00342df915c885b015c1a08325002e18f402283390f8d0cde12783330a6e019c08a8057199e000c2ae83e7066e0f9c29b85a50682337459743418c42188c04480b2866f019c02b8ccf0b720cdc93b82530062198c19ec69925510cde19293ed002e16940228b2e8667000c35686a722ee34b4339866f0652055c1e29123199e281a127c24f0006333c30780e703fa0ccc0ab91428667463c1948f3b0cee0ccc824862727d21822199c24d23ea188430480890c7a2232127d1450c1e333c00186a300ce182419285b90cf6005c4508662802f16e441487f107b61892003cd7f201e106c8014003802e0024003801700fa000c09186e5064e19cc18586a7049e0bbc15cc327061601f4372915f0ce61a9c402424f877a0bac17783c506ca0bcc13a81810a6e026c2f4855d07ce071e51581c39f8a3e1c73b880f1b81000e00b800700fa0bbc001407d865219cc353806703fa084429b813680cf11dc1e24003800e005c02b800303fa08440ab81490d5a30ec17580671c7a01f4478883c80fb0d14a0a88230c7617d43ea865c80cf0f0c001c325022a015c0038017077a0bac1e2916d05e6000c356816506ca33ec033807d1876070c1278647092e16b20e1c6ad0cba4be448988b9103e10744b5407d86361f42033c3430682019c32c82b90f8d019e2fa80670b35000e00b921f05d645b400187f9022a05340e3807d03ae0c948b781c319ba18a4003930b0b4a015c597942b0aba16742a980a50859071e00b8003000e2f1a0e1c017000e000c1928bc70572071a052c1c3249e029423890f685734a942f58014838f005c1758003000e015c2d280388007053400185368387177c0b541958cb205c4087c4612719000e00b800722ee3764696869f243e0bcc1e282eb22da015c1de831b00060764087803919ba19720b5cd951b4635bc6908d4b11120b5c06783350eb904ce2ef819506d6000401b874f0df623fc70e81331cfd043e22c8539010a03242378659104a4be425788b900ca010c9ce83c7021e36544b58d4b11120cd45b2410f80e20a141b5874f0eaa474c36c87691c3a043c732407180fe396c82c8faf2096408482d80cd0382184c21b82db0dd1010e021896b0e2a3652021c043050a28ac6e490b9219a17445224043a072105c8214003802e001c8bb8dd91a5a1a7c90f83c505d645b4192805722de3bbc0b78003007323c45974003878a448c3238e9d077a0c6c976855708c2119401c804312d6000c75092011abd010e1428703149100e6021803912d6364c9008d8c807300e41b587550db21da472d4039904201c47508f0b20b650e48214007802e001c004d13f065a012c17791ac800f005c177803922be005c3729401065a048c193830b10f20c3433b86730012195c13a87ad000e05940fe8823158a100c305400780720cb4193830d0dca005c3d6812305e60bac04d915f05720c2c13a865b0cae002432483bd063614dc0ab92970aa6157403e9123066e0f9c0034137a31e25fa068c3350fb500e60048039231e460c194830d112a20341e2853703fa25fa030c05725b500e600b82eb00ae23c408a916d026e196c32b800900c2136c3d6803900fa0f0c1d38f4480fb0f140b283330a6d00e600480170cae196c09b82eb00ae23c4030915509b6487c8b68649077a0c6c00382110786055c61d860b0b9e1dac01c862c800f01fc23681650a6e162c2ce800700c600e40e482e1004601f46888d711ada11f406884ac80fb0b840e4806300fe01f419a8d431a8a352423d8e8080fb01fc03e898102d611f47cb818f1f3900e6236828506c60cd43688a18800f11b40e18007007229e46b28d151aa6008c4d6403980720cf40668a750e3a1c8c36b878d0ed2071c1ac818f1379136e90f915508da0c9408a8057002e0bac8b68649077a0c6c1978ce50e7e06bc2fe814d02920f141a18015084e455c26d8c3b0d820d8c547802318251b066c8862da06e108482745fd865e455403f83bd06960d1434c83c3081e059423785370b16001c1b1807d80c6072417085fd062e34d46a78d6d01a201f22fec1c91a22343c6868d1d01ae01f21b1c28525820d8c3aa86d90ed239742108e60800f001c6b28d151a72354c0678df8800f070c01c8007067b3e9c2108fac800f033401b8a750e3a1c8c37f878d038e47540c78eff1e0a3c340038f02838f3dac7b68cf12291018600b82eb00ae23c41928115026e487c32d865700120c6c1fb8537252e05341998061038d0cce0ec80d8838f00942c5806507860bac8b683bd22de075ca0080af03922a641708d69062e11bc41181e10aa60ccc0e340af804a02bc19a8a6080c3015c00b800900c2182a199c33708f90c5e06786c085c3) (ReplayFast.packedGroup 6 0x39fc0e0826085c3184c5e78e8e855b3a9416f821b883a43fa0cac2f3097211bc242865b044a0bac7bc82ef0c5e06546d18d9505c2086c15687430f0610dc6eb462f9a4225ac5e7409381261b02316d2e72676144a309d0ef100241f22fec0bd05f103be07791c08bef16b42bc80d88beb088ca1f45ed8a76375a2f5cfd508363f2a2efc7c725be136a2cfc95127250a0e2cf8283082e1084849459fa10e369c20d90828b3b16e423f459b8d2e16e4a1f85f688ff401c504803288eb11fc23a8dc68aa3267432240f98c1603e22a7c5b910c5136e32a84d789ae108c20f8dde89af370421290c2895b12b425184a9143d12b651d847b894a286a033c69711020d34317400380063a340334003823e000a23bc6e522be0eea239c11f27e1109e2b183cb8aca0f9a033c003040a047c033436b8cba4bb43ea436592be1de44ae434386124a245c68458867b18dc3bd4337a18e4e4c3f58de485bb252433e939914190a0e6d484131b59000e2348002825710f404483cf025507de19a81cd9a7e284c0e641f58c6a0b220e6ce951a8106fe05b82f8808b07341414005a6b213aa001c003000a01140df832722be0cb4186830b00960bbc0fa81f705130ad423841f7808a00140df832703ee455412dc29b051e3d520fbc1f5037e0c9c33b80030ce6457c33c85a283eb0b8c00241d784b610d20dfd13f008905be044843b02e902be25f80c109163b340ba406b9b1610546c44045800a0bbc0028967008a1b94a09832710a20c2c186867722be000c17682e3056a093c057829d23e209f40358e9705720fdc8aa85ed0c4d01ae29b855d00d64ef459791550bda0b12057c003000a259c02283270cee0c34185915f05c60ad412786e5282621440b78605015e3a5c15c83f722aa177431340af800600144b38045064e0c34185915f05c605bc176809b0cee19cc33c832d0dca055c0a68537101a0604057416f808a05bc30a40af85c60ad40eb855d0b160a4413f83bd0636093c1dd81b9277a07842d1915500ca00940578a991ad210b43ed80cf03ea0cd438c8d3b1a8a0b5c0df416f808a0cb40a68157000a0a44171896705da026c8af832706160ad4372941310a20c3433b867904fe000c18d8a111ee61fe41e2818102de07dc12783df087e1912127c8690c4907de34f83bd1d9a189c1f3843f04520094144836b153235a421687db05ba164419a8d44808b0014177804480d716fc13e80c912aa100c21f85f11d9a19c44ab4045849e00144b3800300d6011419b821103fa30ec0fb941302ea0ae417687c70dde4aec41e4337800a0114584816505da091c121896700060f1471381dd25320ad419b855d067616b42a9834108e218f42c4433b8976122c45c80c111d90cde002804502ce0c940b283c51c4e0d0c375824312ce2c24213806b049e30ec9c94045800a01ac14582ed049e090c4b380030a6e4ffc2ae880d00ce0f9c08a8325029a0cdca098175016601142d28b2f22aa337430f404581661b9c338833b165e455402284030c4e2164667433b89764ef43ea848b0be90cde14582ed048e090c4b3929919ca0d2c3f29227056a19bca0b8175019210fc1ef8cdd0c4d01ae00187f9000a259c1278d2d282605d415c86ad0d4e19cc194814d252e055c1e3866f1ee61a7c145921f05da091c121827f0c220ef418d833707ce50ac95d844d1d9a155c31287a1105e01ac237813306d61d443a787530efa1bec38e843312ca27cc6ea85911ba10cde3088b2f22aa103c66e836b0c4e11bc3a8874f0ea61d543ac877d0df61c7436c868912ca008c4c381c9019e10cc0f6818f1ab10ae625b82251d99093e14b8004841b1d5c3c040938126363c21190348127109420f8d88800b1754002407da20a31ba002c00500060ef4049807d0246083437282b9064e457c8f882eb06ca0f1433c86730cee0c2ca00873d0a6e0bcc13a85a310f2157404d85e9079e071a106c005012601f408a81230006093c10681fd05d6005c45e802904a5093e002809300fa0454091800305d60f1400b86390cb218dc207833b049e0cda19dc0871c12333a19bc6250b82094a127d42b165d08ee6f4828520b1043e32e810f0c3d024e00180050126093a09bc4410acd025615a8340812708ec04a81fd27fe024c09b423b8476093e193915f0cee0c2c1758657132108ee04a820d03fa08ec0ab86a90cde214c45e862127d6333a11dd18f0652460ca008677117a333c310409580ce024e175865700ae045400bcf010681001600b86e5077a0c9c196915f0616048c0028093100a09d42f486d30aba20341f3940914561cf40e140938c1e001600b83270ce61a9c3048017064e19cc3538677000600148aa85dd0c3d00162e78017065a185494b8157064e0c2c372827522be1cf43fc86730d4e1a7c091830d0cee19e400185fb067618f411483bb0cc602fc0dc82bf00660f1c07886250aa224442b3844d064e0c2c372832d04ea05340ab83bd063608ec002836b0ea21d3c36f86fb12ca261c04980cf008202540c78d50800b2e6412782811af634dc6a88d631a2600146be424f9ae6359468a8d532886363a078c86f0876502a00bc017066e093c8c181570d5a167a002c0f1031e001219bc337049e000c8c1830927d60e9c52883890e7e389c22c85530a6d0cde12786350006460c02b81150166))) (q (q (ReplayFast.packedGroup 6 0x4ce2ab8342825f0f1c302844d09da184476687a1260e11bc15687c711fe05340e58e1f002210cc3bf879f0ae604bc2f585a081d3487c79d82ed00061814121823100ae09fc1de8ccf0aae4dec5e28f77026605041fe82f5044a02bc45c80e908de0ab4153844706ca0ffc10d90e486cb4ccc24042a78a3a053407c83ff18d6416c1308dec8267333c90f8f3b0cde0454302823100ae0c6c59787c72856093c28e814d02ae13fc31f801101f237ec099816a843b010c23480ab01420684193832900ae1814001824301f61bac17082f5165d06861848003061a19cc33c896702ea0dac12385e30c0a0c94118855719a60c2c33b827f077a0bb479d81a102820bd411280af077614445db851d01f20ffc82d90811f3e1cbc85841a185da1814123896704fe000c1de8b2f2856093c5db86050f8e147479d82310c7e03443d3844701f20ffc44340f9a58e0d948cc40d1827a140424c80c88157006401580b70182504c31a94010672183c1f68b2e8143000c34b80430142155c17780ab06520c9c02b8f3b01a200b4111925704c502ae00186970cf219dc05587d903fa0b5c1968f3b241e17ea055c7e30cee0f1432b85428143000c34b80ab014203e4194805701a2088c10e84f681f30684055c003008602ac121824b01a20ca414b8f3b1ea903461928b448157000c5d9869706360cb419386790cee0c34185812305c2334c2ab913905c6462c15a80ab165e3d3412793d4815709fc1de82910156093c06840ab85224f5413140a183420c9a021c00322f6000c05086e5015603e495c8003008612dc05086e5231e15c405580f9090a0c1c25082a709f217942ef4485860e1a6c00a84c90236455c3f988a91786183c15392270a0a136a07cc30700061a6c00a85710dca0fd412180f911524d5401384d5100e126ca1d40ab8006028434d83070ae2010c25b846901562cbc021860f0142000c34d83070ae2010c25b80f90c0a11a40558b2e81f31d2400140a1814245ec00140a1808612dc00180f928260bb4050848508d20dac121824b052e12342ef849ba87e0f6443c448d80060c9442884010bbe032428281fd02b90dae302836a890b010c25b846906c602840218604890319f43f4907285c30b8428d40d187ee053406844479b4636546af872f1b650dae193829d061609f2050c0f92826000c050840506d6090c125887886d7504c19681db864e048c42840a181f20b8c17680a1008612dc23481db06c70f9c59741db80062ecc34b82e305da504c13f84b7077a0c6c14b8291065a0c9c1f386790cee0fdc9e285fb024605d40a68e130a3603440ed895481f3010c234836b06c603e48c1864106520654196860d096e000c038824d09b62144282840102ba07f4446436386d6010c234836300ae0c9407c811500e2000c12288a900560054200888d0a06143c54540f987ce03e21b1c60d04ea0d8a1b5c04300061a5c1b5832d23060ca479d86770c1e17cc3f18495088a058c0b383a50ebd111624a80030a0a057407381fd019220a4321443d90660a145024437a20a30d42518cb086d711a402184b70c1e0f9c1b182751e76015c192811506d6000c2038881008612dc2ef943f0b360d342f38445010e05c4495436b8c1e2cba13ac3270bd20c2c13a40718bfa01c2008d0531bbe3a2c7a090db002243da1b1c4b707ce28ac25690c285c3053428841a18c1e1f8a038cd290815010e001917b00060bbc17580430d3612041e1869b0dca22849d6404385d60bbc00181f5008611a403881a1078a0b84203848d092a100413d8363065a460c1948ccf0cee06543128bd10c16135c1b5817112be263a1b5c7b114910d8e0ab939d0c16136a170c07103420f14234800305ae15ec2b342d7855a0ca433c867324390ab60a481570a250686038800305d607d417781a1080e1254305836a8343000c17581f500e2031c1dd918308ee015c18482ad022a0b5c2bd81a108b202cc44d42d785e60bac0fa8071018e0eec8c1846908ee0ab417793e50786010c7bc84990cae22f48b682d7029a1f1a16bc07f014a28d2156c00305d607d403880c70776460c23b805705de4f94234804309220454a15889104c71a5c1a685fa80e30bac0fa82f305de032467d8071035f0cb411f91830f4d01c617581f5047e06bc17982eb03ea0324234800310b207840ec826326b60f540389165278906be17982eb03ea03242348043000608fc0f081d9035e098ea088566835f000c17782eb03ea0bcc064935b00c219cc19380570cde21640f081d9285606bc67c844681a300940e6833506c603420d7cccf0c42195c59741a1818e125c2bd84590c3e226a0cac43d0e2101c68e3937907e1018667d8e7b106a146a021c2f300064bb497384b92676121402183c308d2159ca0881af23064a5c848404385e612e423784850cb6089499d92e725da126c00182eb1ef20bbc1e283bb27ca11dc1b683092306380c02b810908d204542b380170a721344a08916d00c205a433782ad09f6010c1f0939d078e06540328071050a0684130c8e303960b5c1308e4104c6387216bc2df05ae42020d0c94713be068450e41958ace14e497683c507760db40ca42ad8ace14e417984b908de121432d822526764b9c1758f7905de167c9ce83c7032a017c156828500e10ab602f8071055a0b8420e8fcb21c6) (ReplayFast.packedGroup 6 0x4400180090a5a0844171913f06e20a6c378832d064e052ca09926b09ca15e44924039802200e489f86e48073002401c8011227e4ca2004c009002100e6008803905c6175201cc011227e0044001832d009645ec8d681f50072457c13f832700220cb40258851061619dc339867902aa483400183bd0636038c47582b5110211a40ac814b24d6145c39b8ef7260e451c0ca840107e25144236862703c2230c03e841f1b92314a01cc29b002300e48ca8010807300442af803905d6000c8bd80390022000c1028469023e11cca07815d0aca183c282810080ff19cc33c851b0ab2161201cc0110dee034401c82ef1a5207d40088309064a2144029807f224622aa03fc823040607ea01cc01100721bda038d2cb0f8d00e606880e900fe0c944c6830b04a6014c79d8677061a0c2407c8071000645ec01c800281f30044597860f0c124584824820919aa0f12074c32506120044125820502ba06242b2874081a34ca400840ab87ca2a42054c0a91556329c2d58bbe81531b743cc4011802208440548011000614b49d640a9802208440558003002202a417581f5078a0bbc296816702ca0c9402b813d096a03e2055c003002202a417583c505de0c9c23b8cfb0af214b493540a98006004429580a90156091c307824d0aba0b3c2ad855302220f14074918301a214b42ef40e9864a03a2088c5a90b4e177a074c011078a000c2968165027a419477740ab8022000c055852d176902ae054801100060c9402b80e901560f0c17c80bb01d603e678085d70a5a17dc77740e98022156c39980a903ea02ac1e1829700220bb41218057000614b443c816507a610042cf40d1a77a0eea054c01101a21574054832d22be000c29582e9013a02ac39e83c30ab60ef430783e704ea071a068c0a922be02ac1e186628157203400840a98022000c05483c30a5a059409e847681530cb4193801105da504c3398679000614ac1e281490402176c064840706d50046001917b002102965a98c471366010e0b688ac802f00ac1f680608023005c17580110dca005c122804307ea000c34d83070ae211a49878061014a4ae2030c08300c1029618387c109cd005e00180110ae21b9400b801100060286372828b0941018604480b701820ce42364017a4ee1282008c0170022010c17782eb03ea01841f880a1065a0ca490f8195015211b2050c061002e0bac1778043002211a48c580a100ae0294054cd2901e502961f888f108d9028600b82eb23160bbc030827b00220fc40fa80430aae0ef418d915f064e2f149bd86790ce619dc0ca93c50b4611b430584b3044a09d467d81fd0b2629240b281c312d6147401e935d0151018600b82eb03ea0bbc0088003080e208c67d81af002e0bbc17581f50022000c203882319f6010c8c5806100ae0c9412981fd0bea0592030c003080a101c34b82eb03ea0bbc8af83270cf219dc0ca8899278a4de4225865b044a4b4a00bc01108d2010c00184870142005c19683291e76487c33b830d032a11b41ea83f1108200e63079317088a136a00bc04308d2004424380a1002e0fc401c921f00ae0182050c01901060224030d29b08d900e601c860d07e2000c8af832704ea19dc1858195024621e420083fd08da135c48886250c8a28cc52490731b9225ac3f387ed08421aec16e403987e20b8c8c5836b04964a6c23681410fa9005e00884690086000c34b8407080a0ff400b81db243e015c1928039048a1674987811080730c9402b85d7069a235ca1f850b0666059200bc01100061a5c2348017064e1bac121824b052e126c26d401780060044202896710a1004602184690156028400882ef0006005c8c183290cf219cc01c84af22460f1416b860b11c100e617580611045005e23480110086155c05580a105de0bac17980a500ae08c430585d71a523c044788039095e12cc1128461047e15d467d81e1002e4dec9a787cb01f2331a01cc60b00710296001915f065a0c9c33c86730fb20b841e28e7b0341004623480ab014203a430681330022016c12680a4802304cc23480ab014203a4021801123060ca4669855723060ca41858253000619e433988510cee3d74118860d243e0ba416780d102820bd411282b911720b5c28883df0a3a0f840978171087a331c4e592c7234104be5db8a3314924b1c3bc9199128a0e4c50540d180060ca433c8673061a0c2c33b8b2f2856093c3e3851d001a04bc06883ff0a360574963856903ca130436e8cae802304cc23480ab014203a43068043039600441f687f1014b2cbc03fc5fd07f9004669480030cde18347ae83bd243e0ba416781ef001a00440a083fd05ea22e42378557055a116403f8171198e0d645ac407f9492207c4b5841d0c2605341308e5b1ee2203c7d740119a520b3c90f8003165e50ac03f87c7025e05340ab84ff08fa02940b58a490022106c40f41cb88d204cc19280ab014203a408a804300061bac0e587f30fe2134490f85fd07fa11b48148645002d072e37584d30f8a0b8490f82f508d904ce23480ab014203a40218003065a0c9c33c86731d5a048c170813310a106868918584826715a430685e905ea4c1c766812f07fe292c52492c723461b72097d0e5107237b2074c46901560284021821d000619bc0d083270652015c0ba8243273e09fc79d921f01d204cc15c816f025d)) (q (ReplayFast.packedGroup 6 0x259c0309441025614d430a86ad05320f9c0d78cff1996108c67e41af8aa6000c1da80a328820ae439486b90eb62ddc4e78bc90f0e3242095c06100063b9465f4061800a156c001872900c204ac0d78bd103b6185411881c683b7067c63941af8256018400280030e52076c30a82310aa64dec0d741db800a156c09589670146000c39483b503de08c4a1182b90396076c2d88be483df000c0958605000a156c1f3806112ce028c39483b5065a0c9c08a867706160984404937b178a07ec03b8155029604040f7908d083e230a095c061000a156c00187290256452c0cf92e326a20b5c447867f064e0bfc1004061800a156c001852d0a6a093c09580610c0a259c33b85bf03320ca40ba811502b2021c05b80bf06760d8a127c729033e0b5c8f18c6a83b7456c12781da84c319e433982a6849f456c1ab82d6825704ac8a5822b800a156c5af800314b231ca0fdc3e70e520ed4127935105ae4222095c5b900c3000c00285350a6214743948061046204ac359865f1a662e4c8d0412b825604de16b915a80c3000c00285350a6214743948967064e19e433982a7049e31ca002c00500c207ec001944117a21ca41da822b26d204da115d44117a21ca41da83270cf219cc1158137826e089667b82a318b503e607c8cba83f70184001872917a219fc35c875b000a3a245af41c78cfe1fec3d781cb0b6626e20d2cbd1026f1ae4097c75b1679040e5e881cb0b663aec8ad4101a88230148ac81fa80c304040028103025e090c125806102de47bc3379340825f0cb419381230cf219cc33b8260820704040818f53229604dc0d28243049621e40438027025e505a0d7c67f0ff61ebc8ad87091e21040e0818101000a0f9c001852f026e0694121824b10f20304429840923de12dc1da82dc826f001409b41a5865a0c9c08a81230cee0c2ca0b80328207001408141378b7e00c409b93408207000ca114101800a31cc0d2824b04860014001819f020205bc9a086770cde16fc19486eb10f2021c0418623044a11b2080c1010006067c0d792c7034a092c1218231000a1ca41da91f902060ae416c82f50cea19bc2df8879038e0e949fa919885eb092c1219341282e04dc0ba42dda27e0a0a16cc003076a06948fc8729000a08c4080819f035e040c15c851d26b90ae63598cdb13362e7c0468a7e82074b1ca2093331cad040600181a504621ca40808103198e459c65f4103800604049a881a5000a0ed403083e7096e01f484382d718bd040600181a50462001439483b5033e0ae4030810102064ccc6804103896e2804851812b18ba12a462740618496090c0b793410cee19bc2df83290dd6018443c4101800a14dc28e80030e520694118819f05720ed41f384b702020ea42dc8d03058d040600183b502020ca4a1f8159050504060d291f90a3a0014001819f04961ca41da86790ce60c94153937b020604ac080815b1c4a273a080c24b0486000c14185050a32057435a8d8102ea0ad408084050c890ae6a20933324f50ab69bd8bae834b0694193830b0cee19cc17f8679065a048c0018005055a0df415c93510402000c9a88123022a0ed49a08261054e14644348cbf05ae420c844841d187649e46d342d787ca305a15cc0030e52067c0d782a7258e4dec5009198855b0c9c33b867305fe19e41968123000a0ab4001935106fa0804001837d1a664d4439483b504c20f9c25b8cbf00fa462484387cf0ca61d92156c0030e52067c13082a71402093a153c5a3011211040ba427589fa206a0d2c32706160cb433c86730cee001429b827518e60564091811500060ed40cf9341035e0984a0b83f110d205d41708441192e508c0d240ad9f723fbc734905f1b5a261402082c3015909d6002832d02460c9c33c86730cee056413a800326a20bfc1da837d054e0984100c20115410a9e29b832d02ae0564193830b0246000c1f384b7050613f41538405102221e2153c4b70c0a4dac62b42758006067c13084b70006067c29b851d0e520ed41f3824f28460a0c27e941b02ea10141ea84010f41093e9bd824e84c305bc2d1424f98c204ae3d48c18800b000c1da8127247a0ca412586790ce6093c8cf9351054e15842aa91f90206098429480050e22145c288813d2262483c09582970cb90986008857f1efe3af4736819313b104ae1278127065219dc3398679247a092c1218003076a4d4415385610aaa09d4294800504c204ac38882bb198e145c288813d241e1e5c71042758022040c2bf8f7f04ea3af2153c6b5167109d625b91f9214a39b4882819313a9093e093923d0486000c0cf855504c214742948729049d098619486770ce619e4002812b0b45093e8a8937b233103a60748abe847f25f44cf421d9cae318210dc39f072e26a2104c413211908066358855175507ee2d885c7190a2e4c5a183a317b107d68518daf083642520f7d3bd056a0cea0edc3e51685072e33f91fe838f1bf41f8822c835f17fc9bc85b927a618dc9b641a58b7e0f7c141843f0971068605d82fa832b060c974416d9b5e105c84a416b86120e0c1c28767034a0592099c6a10fce1ecc2e68c6081d3327461c80e913b104be2df834122ba1912088c43b0c4904062df862681f318ac65c40e98d620b62068c6b3179100e664a856b1905004665a8c9d0ad6322a004c61d07bd000e00885d50072) (q (ReplayFast.packedGroup 6 0x44fc9e085de81f3154c0ca93bd132903160218061000a0c2431a81f1002a0f549cb800302ae019c01781a10189029600283090c6a07c400a802f22be000c14c85e102ae029429592f901f102960ab869d014a265408841578a5a14d434e4061800a457c89f8060813b0e644b04061800a18d49cb8061008602740ab84b1238623740b28553027a00220abc0050c6a07c40178309000603e607c81118aa6065204ec09d008600148c1917f02b216941b1409d808601840d7800522fe0f9c8af863503e200bc8c193970612000c2ff8299051a027405283f681f34dcc56340a58aa616a40ca816503ba04f4135409d8a3a05342d2809c80c300148bf83e70086460c052863503e200bc184800300c2030c9de80c581b24ba2061ce050186430c20c90b880c305643284043800a18d40f8917f272e000c021806123de180c338866f0d261a441f382f10f1e159c08784410d910186001800522fe010c9cb863503e20c2403080a5018a005434e8503047e4ccc07c410d96862d546428b5681f334241638c72818b0294002917f07ce460c07c8159018a4ccc70240c5800a460c0a5807702b2010c030863503e200bc8af93970612259c00192ed0c5a065434e80c50f1d03e605280050c6a07c4021917f07ce000c9cb82f10f1e167c2df83e70a6e4e0c21f84b9165d0296002829722bd02761f3823f004a073404e833516862d545ab8b5d05561ea2030d15f0c6a07c49cb80030bfe018456c83d500cf4f4c3c740618c6e1e3a021c005272e457c118863503e200c48c1917f0612000c021827d00ce029403083d907e20054349840f017a031c3fe878e80c312dc1b18159029612dc1f38e05018640e4792833500c1030e20f841521b50296001939722be18d40f883090532029400a86930d4602be20780bd018e030a052c4b722fe0f9c1fb917f2306457c118814d014a12dc1f3806103ee0092030ca6500c22d6a052c4b707ce027601281cd066a2d0c1f28b5480cf12dc002863503e200c4184804304fa45fc9cb89670146460c03383e7013a177c0a5933307ce381487a90c720ae0fc418283c9168502760ac853709362cba033c0430c0901865a18b5516a6260c04684a727f1010e002917f230618d40f8830900861804348914b07ce12dc00a8159165d011e551911d1899010e002863516c2457c8bf83e7096e14dc61d8297227e1952004c16b03a6389a002c005048e011c30a8005273e19cc02391ef0086019c4b38009118e05d46f8824700c2155c5e2923d05ca000c1da852f02ae05640a6886b03c6508c31f937b061619dc33c83b5014a1c4497c80f104fa02bc07c867f0e1a1afc04e40af886a205c5ad40a5814a0f3c232846b09323fb2052c6cb0505019e0218967000a002446381751be24e7c123804700c2155c5e2923d000619cc8f783b50c02452c0d1815702b2053443582d5053a078c46d84031e9a16d4a1183b51b66429c20d90988087259c0028009118e05d46f8939f048e011c0308557247a0b94001867323de19dc33c816f022202bc76686291ee6019c3d0910d2536031c6c0849705c24c7c02186ab0162059204ec0a51745010e5e2815928464dec1da809d086a010c33f864d177a1f3a021cb77139e2f240218c90813b36c484b841b214900260028247008e18540018005048e48f46f8939f0ce6011c8f7806100123dcca1184b707ce0c2c1da8159050614bc20780bd013a4e02078cdb5211e108485440618a6a1852004c967000a091ca058df1273e19e43398677247a011c4638175001247bc1f384b700c21aac033861f07aa0a6c1fb40678cee19e430d810d0c8901869cf86770cf214bc2b384410d92187a004c60122964a7c0ac83e7053a00248aa91110c3d011e030855d000a0b9c0028247247a000c0ed8003000a091c91e8df128460f9c030858b273e0c2c1da8967118e05d42a98bc5008e2f140d9942307ce19dc33c83b505ca019c16283d5087e096c25d828280cf5024172940b178a4deca1183e70b160df415f83b50c5203c431e895507be12ec0dc81ff132a117c888829d02b2019c5f38c5f05ae08041e08fb4808f0afc30282e510123fcc7c0908d013a05540a580471cde3ef40e29420836719dc339867903660b141ea85fb05223d320d9d40905ca502ca1183e70b160afc1da80f10c7a25541ef84bb037207fc4ca845f22220a740ac89e300cf42247358ff1110a3eec02381b280c300141738005273e01840018967118e05d41858557048e48f41da942300ce067c0f781d708d64e020ebc30b0cee19e412381d703ea181441541f5918e1424148893883df14dc61d857f002242aa0ebc63f057a0b5423192a708060f7a033c003000a091c91e8df112ce0184a11939f118e05d42ab82e50cee19cc33c83b502de044476680af00ce4a6c0f793070c0a0b8485781d7214d07be314942326f60df43398679076a255412d81fb03ea053429b851b0ad207bc10089970b2a32d2100d1890e1631ba0fdc51d24ea30ea0f7c70d0559019e168846c80c30014123923d0006076c00282e712ce00144638175048e48f49cf86770006159c22086250c3e231c6f8830d0cf20f9c1ef845f092a44443d0901f00ce056461d83b5284642b2002c00500c208ac0d7c5351ea50186002855d00c104ae8b38cc680c300142ad8003076a) (ReplayFast.packedGroup 6 0x7c42df890502822ba414f8a970cfa011a0a0c0e90aa64b62097c11f022a040c12180050a960a2208fd18f000903a6002892d01d1040e372800481d300148ca80e881e3125c3d040e981e2457c0018231135603a2078c005060e000c07880f984e241bc91381dd076d03c607c937b00061ca4002867d0d7246643ad80f10cca20ec342853f0ade2f344e883a110cd03e60018729000a03e441d81018d421f9c33e8dbd231103c60018729000a000c183867d01e21f9c89486a10cc2197c3fd86b90f5e1c5c0808109065608c42e48bfd193e32dc5dd89c8820326dc6248be5174e07ac62840f1a3121acc07840f9800615bc25084d122420edc8c09137018e15f491085570c8a17e413a40f18d622e82062c6b11939027610d809d151902b694480a908b1027610d809c815735a44608421172d02a615b9426814b301c1608a8c812b16f4117407d8706509c1dc406999ba4be432e401380d2004c0b64069a106369c20e908880cf141c79c4013884610546d440058026157c0024013800a46140094043a60632ca009c0050006010c03480870032009c0098341033e231c2b2856311ee019c0ab8f7302020292033c005008601a400185630aca231c0438019004e004c1a0819f11ee030405b84b907d21804080840b00cd010e0028043002601f4001819f0ac6055c639407d85ce007c01780310129019e00183b50189010e002856500fa010c00285630006004c03380a9014b0ed405290b08153000ca07810080cf019c1ec8005023e004c30f407d80ce0f640028563023e004c00183b5080a12dc30f819f1ee630ec29b807c80870014a0780050026019c08f83cd0ac603e40a08031057602a400183b5000a004c30285630202010c5e884b70c2a08c414c80ab0d72071c09740ab815603c2054c0050026019c08f83cd0ac603e400181410c0a00c415d84b7076a0fcc13f851d0d461d8c00a82ff0202010c0548231053203c40558103034902ae53d8a890c5629da054c3b50ac6010c5e8831b065a06c40da80a9171232f465287df09521ddc056806f085102a65e880ab210e422c05485911f6902ae5c983e501562154609410197a204020a0c3d90c3d03e61ec8003076a101430084b7187614dc30f819f00fb4d4403e90a280cf00142138067000a1bdc03fc6791015019e00983dd00fe03e400283cf0ac6000c033940f096e0ed40ba855902d503160a0828280ff00141e783dd018a004c001819f26a20ed425b807f07fe426c8548413211d031600985bf018a187a0bec2650d55031603380130b7e031407c8005079e158c220940f096e000c1da816b02eb426410490a682d74dec080d43d17220402033c0670283001414c932880cf0f3c25b80050ac6000c1da806681f3180480640c5879e0f6c009800501f2158c25b860506c6030c29b81590dee503c33980c481f316fc03fc56301f201fc2f840f98ac601fc3cb932880ff19cc34b83270a6e03e2009c0050aca001403f811f00060ed40b580690052021c00c8027074a004c2ac88c702ea067c0a08f731252243c46f885b11761f4c4514175810e125495393d3081505ae002807f023e125401883d90ac605ac0be817523de1a4432341758006067c9a88495076a05d4202864682fb503c9a0416b80fe05ac24a8f7322f6103a0b5c00500fe158c00183b502d6067c31f9351080a05d62ac81ee82d70014a07807f023e0f641eb86f70ce6168a08fc08907aa01a203fc07f0aca001203fc005023e01fc0abc26523dd05068ae864680ff01fc00289670dee19e433b830b061a158c1f383df1116457404386250c8504ce05e8644823f001403f80030dee19dca07830b2682067c2b18c7281f312dc213800881bf456c65f407f800a01fc08f86f300fe001437b867323de1244300864480ff0014994811f011201a41e7849100fe002425c91b700ee059a03fc0050ac614dc00180050dee19cc08f940f011201a41e7856307b6007c24883b52846031414180df25da46dc0c4807e818b01240ad8153036e153428d4067a8460a0a021c67f044900261fb829901850016002863503e2010c9cb800301f2000c002939700ce010c31a81f100120f341849183005e03140ef846c821b4fcc62f40c5a3660312052cc711fba31b2030c077041e0592004c0090aba010a004c0670086001431a81f10062457c9cb830912ce000c030810d26e605f4052913f001104360178309018903e6766878e814b001403080670c6a07c4018917f0612259c9b9817d014a14dc34886a301f100e601c8caa81f331a46228c59189a0fe42b590e2814b001431a81f1272e010c033917f0612460c8d983d1014a11b2074d27b18c1029629b91ef0281018600180050c6a07c4021802f0612018406293732279018603380050c6a07c40018967272e0184337938307c21a4c341851d014903162ab8194814b00148af823122fe04cc6394067808600149cb8967000605bc3c740618c6a460c01880fb061219ec2df878e8087010c002939712ce18d40f8802f0612000c03083d5002a029406286ad01f203a4033869c81d345fc8af82310c6a1a5c2a9878f0eda0a7c356837d01d208fc08681118d623132086c7df0f6e04341ab8be30e122f9207cc00522fe010c03080a5018a1ab4184863503e200548af802f12ce000c07c869d0806))))) (q (q (q (ReplayFast.packedGroup 6 0x9d465c91db17921acc2279193176231fa13ad12904d71fb43678bf884c30984080828904ea09aa146c28d073a0e6c4b1428da3c225ea144c00504ca0e7429289c684eb0b8c080826104b600141328525155e09d411c866723ed0a0e11c8cd684eb271c1ce8aaf0472072c3588555191909ae2928c2484cb1494589426184c2096c132839d07361c9c4b181f713a60d4c18e898b0ef20eac8ed830f093e20ea132c261000a25ec1cf82e314bd09861718261049e4efc54a4261800a093c57b425b98c2040496c822504b60e744df425b9832093e1f285770d42197c3d4424ba4f608e4551422b9fa625ec5708c210fcd06562a2927a820304042ad909d049504062ad8c61045606542ad824b05c6084494c86e503663a9c08086610cbe1a1c0e58239154d092e11586e51609091e262820c832b0844372869b0a5a06549d6804b051e156c189812c848308442968195275a050c03a812c845708ac120846904350906001824084874a0c4f64241845609041af835313f109064f5822b8ab608aa117ca57073e25ba115c22506a62d7a112c0051609086e10d8bda843b21241af887c84370d7c1ac8ace813716c404d4095848202520a1c02f028506be2de81ae815b02b4966420f8d621b0a106c3930a8108262b4858c84032bdc6428b1c83ff0e741c7893e83f70d7c50741f78562503400d801f0aaa07dc33b9169093907de113899d088507d605e87cd123907c682e8afe83df01240db4097812e4dd20f5c64b25e618a4469415797d60d740ab41df84da1e6a0edc6870d0a29bc2f741d78d3e4cd20e9c69f221d010e3de804282ff14940bf41cd840a07120e3c68706be28da0b7d1df0b0605bc0c141c582ce50d40ae41b386f626d41ce89528363427458241af86221f720d2c47f006619e4202851a83471324294869b027e4bd20cfc13f02c64f5c0279346833b37348cc4195842214b409f816082ff148c63c41758e7e477c7259065068905be187854923bd05b60b6839d073625620b6ca55073e25b20b5c4a9094a30920b4c29b1769055e2928b06823f48bc3b4411b95724c6a08cc16702c607440a34107a85a03840b04103800a28d207dc00301f3001456a40e986aa303a06fc34b029a463a059c4d908b502b600292da815314a42b640a58b72501a029c0530e81026e346825f0e0e1e72023c4c510250016023809b014a0c240028271244e463c8bf814d229631ca052c09b0006001418380f8813b02a44d48393171d026e04d8005023e34b408380fb013702cc00286e501360a2c977409b815a159400280b307ea02b43728243231e0c240ab80ad0aae026c05680b30c6a07c47668639078e0014372824b02de15742b08c3b0c220cbc226804704fe0c6c2bf80110a6e103c87690dd08f210cc1068366813702cc18486f7008e02cc00283f50dca08c48c781090612000c04e809b25c645bc0b4917f01be03a405240df8aba02b204dc0b3000a011c1fa86e5049608c431a80ad000607c40b785bf1d9a1e84099848b0136155c23683e101bd03de1588aca81d30df43fd87af18be26f40ce8709195102ce05980e8815b02b4059d195000902b60028047020602b490c8c72815b040c05980f722be0c249cf811922de460c31a80ad02fe2104002804718e61a549d08015023612dc0044119800a03dc8af824b0c6a02b48c1830902d61a5408c40b38aa602b607b8309230605ac002869522be090c9cf80ad0c6a07c490c824b016614f400a93a1231a046e25b8159029a0d2c1468b2e816718d408d84cf01664944002416b808e31cc081d17f01ed037e062809d01bd03de00280e90d2a047c0b5810281d3011c00283f501d234cc0018729020608c407b416ba61a03ee34a8307069605348c640f786fa1f7c3db8c670e1232fa074c127023d02966058bff014a300a054c399071a2662050c4430c49011e02383f50009011e0018047014217fc53880050d3209c487540a1800a0c1c07480a122be460c1219195015a155c00280a1232a45fc0748005014202a434d918322be0c1c8b780f70c6a092c1218033002a03ec118800327ae147495a89ab2332071c94241578aae02b2054c0a122fe02a2097c6a10fce1ecc2e687790e1230aa054c005232a001405080e9060e457c12180a9230608c4001812f22de03dc06c412f90761a7c61d812f150a0872083c28d0dc90286002892d000a02840029195020d04be35087e70f661de43848c62820f000c074810304621ca4097800301d220ec3948b9481d30014083892d01d1041e18380030ade04fc0ab8e01005e045426a810703e244da074c103000a092c023811f022a05ac074863503e20ec40b6863911b905b605983b10c3e10fc46e40e98006040c121824b056a00148ca8729023e045441d80e926f620ec75740e98d3e154c0748c3b117e46620b5c28b0205055e2a58307000615bc2508e0104da02cc48241418f6a16244178c2681d300cc220876c808f001449680e9000a011c13883070f863a9a023c04701d214740028307232a152c0a0863522be460c0f88243015a13640ab869b002a4f5a0abc0470282457c11880e900062a5c0974141800a000c0a0856f268a0bea0a0c003000a03a40239195187a1ca4081823111f904be47e8c3c808f001418380e9025e18d48af91830486092c1188003232a) (ReplayFast.packedGroup 6 0x2d400a80970132041c42e8157023e127c9959009111a101c7a68497067d047e174878510ba047c09f8699075e0a844468407113e04c40ae932100f200749c04131827e2b5c0ac813102de18647ff87e528663e4c16a416f89122cba0abc85d027e0ba40ab81fd07862234218840727ad055e09f87132759041e05a8097002a04bc04c811f027e08c47b78f2f17be1474167873f24f6041c155411f82ae224c2028529027e3dbc19384ef0066028613988cc813304bc05a8015012e0afc34f867f01420b5c0e380fb089a217429b8d09202e0ba40fd816f01323a3c08f8de500f2012c76a83211fa61f9c8c4819b12f5047e143811e81331a6404c82d1108a06bc5ba834882df1a6401785bb02de06920fdc3ab0349071e05a80a105ae025c34f82cd0a6e3fdc89f83368143055c2b080b5059a04bc34c8015012e0b3c39f8555054e16e444f80a0825f02d409781b0834b155c0e3412f816a04bc2b1889308ce15849aa82cd01f504be2b1812f02af158407d412f816a08c42b18561107600540fd817f025e0bd49fb810786be07fa05ac2e30029005e0838162802b074c17381a50d3209c41898097002a220499592ef002e02fc1db401791ea0cca00ac0150abe00542ae830d0545005600a856305c900560d2869904e20c4c2e78097057e1a7c1978157016a0d9429b8325002e0052192d05704fe0a7480b8075042e04b41338ed50e5a1c948dd401584e21a6404b824911ea0d349c58015061e0c921b2c561016b0c3405a434b89ca4cc42bc80c8834b06942ad932483b721b446241a583b6158c0eb8559034a1a843f387b3069619fc1789189063a2c12199c7c306660a720edc1db264a15841b1c0fb0aaa119c29481a303aa1b321a5c70903e1076e992856303b50d0e17893a283b715840ed4103a6360d84081422ba3560d2a04bc22b231e049c04b800306772fa419cc361146908ae04b822b05d6074a115c0970d3e183a0e3d37b05ae0ce411581c723310ce63938b04864f00a400c8254828b09c4296813f26564bbc88b8145076d025e1718096860b165c1828516812f001404b9324860b101c06440978ac20b9c04b41c59c5a30420d2c68518d1025e0e2813f064e0f9c182869b0d3e18141389227245a4cac189904106220a5c14d8097076e460405f81a4864f158c182c29701f5071617181c505cb001499241c58ac60b8c0e242a781f608c4153927b12e225dc3b789b113810a9e07d823118ee459c2928970838b0ce40e2855d0545071615382710d320c4c0028339023609fc15f869f0a6e02d422682e5053608f410981c528660c147d0867f064e465c7e9423d876204ec1a2823d02c9005e00c801686731584186433380ea2112193c67f232e2fba192c005150e38da186c0050ab63e34185c0fb0462055c93d42a78d3e0b9c30241db82ae03ec11881db0d421f9c3d982a6860b337c08f8cd085eb1a843f387b30e1222d43bc897507262c7c9fb8ada854f1c244d2927a854700147c682a7054502d607d8231016a3e8493d40b5816a0d7440c42f18d62427a170c0cf263103c6078861e85bb30cc57242bd8006086e15e82e304350af607c855f01f2158c15e824a85b31fec94781ca84972a8c582839b04950b5e514835f10310b3601890f885971acc3c940f981f20b1e34f810115a903e600180f90ac20b1c1a98b04858f0b2c166821b159e262c1ce82e3058d0b362928b708597157407c42c7959e4efc53642bd8d3e2cca132c67f0472446a07cc265057a03e2160c9bf07322fa215ec00304c90aee017818284d71ac451c426584d60994937428985963a7a135caf704cb2b74144821b04ca0d4c07d82310cfa0b8c8fc8a6d011a0a5c67082cc84cb0aec15c8f8f16260a341758b2304ca09aa15dc2b901f608c4132927a8573156c58242b1a5ba4e9a144d22312f508065848f2e81f703ec144800504020d8452142898402472c07d426d95d60e544b940fb81f60804600422584da1f0a100c2010dca03ec7c6828904490ab6579835d17b1089607d822505472f741ae8af6844b0804372822481b7360406d4225854608941ae8265049d0a8e11280fb05462fea112c55b044a080407d86e522310896156835d04490ab607d8be8854f046c12742898dca0802130c5b91149096e29c8518840303ec56a80fb0d3e040600287b881f703ec372810118fa096c521810184b6080407d86e5020209841af8af684c327a41ce89428203098407d86e502020a241af82a7055a0eac1878b23093e2c2c343852104d709ac35042ad81f6080414486e506be0ab41c98ae0855b03ec372828906be25ea155c96d07262b4a153c35f0dca2c4a144c0fb0402096c144839d12990a2637289f084c303ec372820105d60a32100c0fb0dca0a241af8af70546040410080fb0dca0a241af8261054e2c3c33e8acc854f1a6435886b30d5e2c7c2dc8b05161a2b8418784ca84c30bac130428984b6288c14482a38a4a093a144c10104b628fa100c25b04c203ec37281fb83f60d7c10086b31f124fdc57042018cfa1fec3d7820083f727c414486b31bb64fdc0fd428994461f24523426184b6040407d82610dca2c4c29282759a5649ea07dc25b01f6086a130c35f032a149451f425b8202098412d8ca5139e14940028b19073a30a4652867d05de32f4253835316ee)) (q (ReplayFast.packedGroup 6 0x3143fa92050ff61d2c34c80a50c7a050408b812502122f1407d8b2504c218c417f83230462502c14f861b00fe117c14e892502aa052c0f183a106ee2f5a03bcc1b184626bc5ce8c1f0ad6091a021c00905ce010a02ec67f0206031433f87f50f2a1f2403b40438ac2158c0218143000a005457184b70cfe40ec30285550afe0314008810321ee3b5c2d8910503960c8459040438012158c00280150cfe1a6413880b5062640ec2aa80c50fbe1b3c021810700ba05140c884ea80bb09c4124807500ba06440b3823d01b5041e00a80b50ac6001481d83e1000a478c6188b1f17ee2fe466240438aaa005405a8563000a40ec34c82710626055c004867f0b72029431e81070276010c0a2c4cd01f623d41574043818a1fd43ca84eb0cf6147418780428277007c124807500ba110c1688624820f09c434c81570012029431e85b90ac6005405a8005207619fc2aa80c50fbe1edc008857f062612dc1f0889d044e061c59285cd06423b4475191050f7900262b08008816b14cc8a540779836308c5ce89af2752307a030c11f11261014474400995c6158c00a8005001202d49ef807700c202fe05f89d9196a2afc61c823114e501864b4804d80c2041c0264077822e0494002869904e2055c2ff834d0b0e43ac82392e30062095c2aa8076816b002400a8563000a02d42aa813b0287047c26485290152050c0cf413b92d219fc0628103020f19fc3ef87b700c21c240d283e51525040e0818ca8817f27645928abf050630e205ac69904e2055c2ff83130b0e43ac971855500ee1ffc05682b7003e411c820821902761c3a03bc0110afe00144b4869904e20c4c13f832f053a01d403b834d1c1a411c9c58495239203240c38abf164a04ec11c82651df63f949578f5e8013158c00a800512d2002408480bf0c0a15540628061016a06840d140b58cfe03143ef86cf0f6e12dc2bf8011016a43dc0d2910502de2c8205fc117024a0424002896902ae155406280bf046205bc59240bf800a15540a2830f09c218c2004c4b70ac6005400289690cfe02fc11882b123f202a42aa857f002203143ef87b7001218142e690f71d221c2422a8c2c801300144b4867f0aaa03143fa879501521a641388107061e48b4832917122de095c2dc80a5003e19ec95284dd0011041e2aa80a90cfe03ec275851d0087031402189d9196a2eec60740bf8ac6005400289690cfe041c302817f0fbe018436783e10152155405f80b482ff4a4467640618cfe01848138ab4820f00542b180050d3209c4189855502ae051418781070b0e0a7403a8630820f00542b185550d3209c40028157028a48b4832830f12d219fc06287df0f6e05fc0ca8675033a077c08341a58472171443f8af4833b133c03a838b00b906561d980a51ad505fe1f084df238a171a0abc5290c2d05164b4867f018a1fd43ca80110afe12dc55f8b250472404488289d51962321c5e993a91931040e6498c2d1902128c39a40fb8cf2445c9c79216817f15fc0088605203208e459240b5955a2a4c5fc8aba80c319fc7fa9027163501361f28c2c802b0054030804d003200a412986e50439013605a801500c200640148005009902d605a92d9016a0054002824a816b018400a80b5017e15540d1808523be155445980051096246c2278906816b00540308005016a0064014804d84ae013205ac061000a213c0308145017e15542b180b50fce040c29080fa828b232443841038aaa02fc350868701f7068c0ed40b5802a25a41a14099926605ba04bc271244d018603080030132025c03081450132156c10880b50a3a157407d8295020504c688b8304820708045da40b5813200542ad824a8133026405a810327f60d7c50a40b5816a05fc081412f847205ba081c0150132051414681568133040c04c92d8820704c404cc099016a05fa04cc015016a05140ca828d01322c4c58581031619026600a8061028a065414681a523b604bc04c86b1033906960a28015032a0a3405a937b01322abc2278aa6832b0a3493d82310aae03ea0b7c67f05b1055e0ca8274828b157c2b192d90ac604c600a824a825f2aa4586809987364efa030c099002a0184250811b800a1dc2030c69f221e005404c80b50cfe01844b4812f0a2a051417887df15721edc08d8ae480c30264097813f0a5a05140308207069504be04c8015016a075c0978b1124f65094582412f813202d455c411f8622089205ac5610ac6156c1b14099823e02648ca812f2636001400a80b5142d04be08f800501320ce205aca81046a02d208fc0992649046e0f892fd1501041e0fa82fa8133158404c41038d62113a050d3d322aa0cf204cc015013202848ca810301f608c405ac23f24f5028604c801502360ab4588824e8133156c49680150ac625a41854015802a000c00a918f024e001419d404d8aba157c07d4015802a013417180978ab606c2026c0990aca025c00a82eb025e028425b80990ac60f9c05a804d11561e1442e8699075e2234203889f020e0b549908b2e820f1e8c7c9938a814302d404b801505d602642b185650d3e14dc16b83e7096e431c87a8a2b0eca0d7c2528af2809b026409780b5002a025c34f8563020e028402680570399028619380a104a9041e00a80b50132158c16682d705d215942b1809705d61a7c98e84b7262a14dc32a4099825e) (ReplayFast.packedGroup 6 0x232c1938877108608dc02e80290ac623da014c2eb10ee02148ef88bb071e1acc4218237005231ca02ec917018202dc497860f097e12a48094011804a00545928009004a443c008855f002208440128015253234cc00480610ab601742ae813680bb08dc5194045917a1972008c009004a443c0128015164a00440128009002a01141028be105d64a6406282f310464bfc0518563025622f41168439026d01160088025001200541758c73008a0eac2aa80f6808b02fc97f8d33005300a405f92ff04a22afc02e8099008a182a008c025002a2c94008856301bd004600880a0805314a401440a1804a0024887401181be005401280a1002234cc9fb92e280230094004801501e240cc33f816f0396456c084866907c215544ec8011075603de0ba869917810046054855500222f5c1068c9c81e300940048015046e2932062cd3302f60312050c0a101bf00540128c72817f3ca494540b38c521882050c015004a2c9400482f7002a002401292ff04a2028405f8563016502fe90886990c0e18fc1ff901a81670eac059860702ea155c21b84b7202502ce18786990b72132c5e040a1802a0094051800904a22afc97f860f013333b40978ff502120f842aa80a90afe004480c40458d320282014c09922b5009634a86a9004a02cc0018695231e053470087a4804b02cc0048327004a21749b7402595c600240598327018202dc0158019005234b48bd807908120fb441880bf22f209dc32d8025008902fe0598ae30a7a00248bd81bf01be239a059c53d001203c48c786e5017e02cc4968c58817f1a548bc86a9029a03da059c6950d5202fc07886e516c600c48c78123022a24b434a8009029a03dc0598c71125a000c8ca84a90cfe0b0408886bc81ef0c1c11540f181f603c417580be81e345ec57180f715c602fc62c80df81be31c45828c45046e03c41ce838f137e4ab45d640f1895219fc39a9167189a31b42ab93f718320f9407840df801228d205fc0bf0d2a1aa418386950236037a05fc0bf01f72b8c07bc009146a2fa41ad8b0481e336f48ad40bf8d2a467c05f8205253203c4001826f1b7a456c1f28565183103c600180091b5502fe00480bf01e24a648c68695233e147407b8c5922f24a640018695233e45ec33f8bad18d22c1462283030b6202941078107183103de62c8dbd000606cc33f8b0503961ae41e2816f0cd61d6c1d08bad06f219fc4df8c71031a4092078c0031b5502fe004918d02a203c41e19179017d03c600488d8817f1a546938344804b0a0401240b59de63fea02ecabf198e2764592805d17ad02961f286b71909011e2b083eb09d500260028009008e506442582e3008e00140049419150e158c05a4047808e14f40048015126d011e023917b00125064004804724320054052800501e203dc47388b10d6612a405f40f795c6011a078c67f10ea24544908901116e16c4181820f121a15544794047801200540528923000a21dca0c88bb008e00ac0138019005222a444988f6808f240c3598303008e243c2aa88f6808f1a2c02340a58db624da04ac27119ca1a6409f852d0261017611c8288809b16c40814009802a0024026853d18e50136004804d00ba02548c68695014a036e18783ab27fa4a62052c2e3000a04a204ac0db002a025405282eb27ee1e14302863f07fe14dc61d90fe814b0014052409581b6001400a80a30f0a0bbc04a40db800a00548ed8f73014b2c0c1c78baa8147028c52e839115bd028e1cd838f14f9017602e82ef0099017602682e30012017407b8005160a31a42d88aa30472072c2ab8110812b14dc61d860518de310c63380db01f5017600a8c731ee612dc1f380050086017457f8afb15e62c042548d050f91017600a8c731ee612dc1f3867f012a01740519026812b12dc1f38a9d18ca028c7fa404d8012013490c80f0809b0024052804d22f60252081c2390395025604a80090206316462284a90cfe1cd4083c5571899040e0048c7081f730ec29b8c571886319c1fc84a9107a437c89a90f480ef04fc07d922100ee4f5a07dc5bf0b1d03de36d804c81e3005463940db87f24aec86f40bf8cfe1af204ac009008600240528094816b511416e40a5800a2fa41ca8b04812b013400486db096e0f9c02e8095014705ac68240958cfe1f7c36787890f6e1d1c8f185c70b5e07140f58c6280bb12dc1f3805d1a0a30dc659405d8cfe1f7c3db8e2d18c9013600a800918e5010e1f28c188013156c00482ef00120b8c2b0856300ba0494051800915c6005413f832f077a0da43aa86d90086001413f84b7086e181405f8e8b009a1da40d98ddf0756052c31940438aaa2b8c25b84370085017600482ef00b901866f98bd680bb158400482e300122b8c25b8015086e155402181430c0a00442bf90f6808709fc19783bd06d21d3c8e985cf04e2476c67281a3002215fc828925f04ce41ec10a82b48013158400482e7002a158c004804300c20174571807f8c7e12dc30283ff086e43ea02ec117024a23e402e889308ce01de1f880f080bb01742a883e280bb0014543855515c60172030c56100120b9c2b180150012010c0928117069a0254030807f00ed025634c830f012a16da03bc0b5002a19fc002903b25c61f7c3db8555198e474403b407f8cfe1554274807f061e03da03fc0b5000a40ec03082710aaa))) (q (q (ReplayFast.packedGroup 6 0x158427593b70c0619b48c680170232053c0684123a28219b48c68b6716f604865bb8b5f0ab615845b880a5169903468c680d10789047e117839b073a256a056c05b0159046e2b0927c822f00243dc411580123dd2040c08103a5044600482c681e303c4590407b80f60c5a086cdb3050a40b2082d31522bd005e8cf8533002e19c42754103894611744308c848203002489d40b7816e288207dc009085d03de52789e513b608e44fe40f39b56290c5598233163103c658a807d80fa303206dccd90045035e33680790036012c068d13b02c102ae05593e513cd02ae8a0827a814f082424190fc812f14e4896408b89a21fca041c00905790206004821b048501f6004821a80e30d44020c009170100ae03884da80470c2403e400f806e00fc698400185de08140048e9b0202003c14d8291078a1cec00080671612059c8bd811d04c61812000c00f0536081417183c503c2002407b815d02423a6c17782ed012e040400083cb0155003e17782ed040a025c00080fb0202003c7e58fd50bd610646b780231fad003e102873b07890006177800105360a3c007802b092e4c1c39d8ea90d2e082c2ac857e80570bbc176809700020a6c007802b084e030a015c00100470bbc176809700ea0a6c00782e301e60a9401180c700561594020406596522732020c159040a01242af8547078a020c020802d005e05e4082822d0b8619ec27f857e8083335470383810c4500ae10280db00560564134402b840a058406181210795008e17782ed040a025c03a829b001e03c401585630b0215941f481590185003e147829b05da081417184931156078439d808a80030814455800109260404015855f1d360dcc9d68408800322ac0f082ef05da025c1718009000203dc2b183cb07ed000645581e100123a6c347846f05da20bc1778205012e03cc0c5827f077a057405381bd001e1ce4000803b006e48a419a8023008201940688f3b2085019614b82911fbd01060da8e7c8047106c0118f3b052e414a011c41b04fe04341488fe2801f0ef410280f305de0bb404b88ab00123a6c41781e10d1e11bc0ae80a702420474089816504fe003c6f08dc71ba202040118d7d0082363c1488b2f0fee20248ae8f730a12157c29b4041837a085c16f85d104b24bdc06781031ab5008e14b8dde801f0ef410280f305de0bb404b88ab00123a6c41781e10d1e11bc0ae80a7037a01940c5827f01ae46e438e87190dfe482c0118041001e044414582911b05003e19a8135237a0fe40078266822335cc14b8d948083373c6e28d7906de0b7c79d8d8a80470ef40c5820501e60bbc17680971156002474d882f03c21a3c237815d014e06f48dc871b0dbe1c7437f80d70242019417181b50082008c08a4041800201048de8d21066a044208ac18b05de157c08a8091094a128c62a41159a1e3484967811185223452011c18b23721c6406b81a90046346c6908d2305220dbc16f8d14804746e438d86df01ae024475a844d08a2008c16183ef0eb23672053c18b04fe04446a68d431a8a350404080d71a960a5c1488d371a72085c16f88d50ba20964396873103921b7c38f81a9014e343425193b48223062c13f80d3022a106c088803b130a48cc0f486d50376128c36f8ee1012206a470b411584fe3d0c7958f41052e0a4477c8f05130a085c39588d48223106c77a82971e610436919803b202503468dc871d0dae261480240978912025c10583fc812f13c42af80d08117022c3478ccd010a3a6c06d8096820706a468e4101840a124c07840f78a0203da07dc0091d3503de0a3931f0036264a079c2050112123c078ce870d1d037e29c857e81b715940a581ee81a303042b284bc818b4f2c0628ac925fe2972062ca4115922ac205fc0bf1e5225e205dc69501b64632003c0072002109420c8d78816f2bd41a88b4a8167002408040a389b603cc2cf40a180120c5204cc21f04ae001478040958bba3372041c37f144d01fe05d82fc802b122c3224009802a002448f4015802a01fc004812718c101de5218077197d01fe8c7801480ef0d84600405da1b210b420d8421216d005600a8009191e0172014caeb04da268a012c6b1124d00560048015004a32b200ac2e3001200a483c8015005200246474015802a01dc2af80950ab6090203bc009005200542ad8c3d04224a6452d80d11f8e4662030c0e3285900a600a853d0051005602e8009191e017400a800905de41e200ac015001232f200ac061002a0d7c0048b1880c300940048ca3002a009400484a904fe19243078251229a2c5c5588ac9073633b435e4015802a002465240158012290c00a805d001241e202ec0250053002465f401580122c6400a8025229a12a4004802923b609c452d80d1023e04fc3e1932b056a410417f83a115662f2442a864f016632ea014c64900121e14014851d021a14942b084c900ee01fa014ccbf19722f2489482cb0fcd00560128009229a31fc00a91db14b60344014401598fe147c3248605002a2acc29b839b1a1200a62278cbe802b12a4559839b0aaa0052013c6b118e90096571800918c1005663f8735192100462528ca0801300940048015231e049c6394009804a002400a8011010a00640138083108621dc193823706b6232c014855f0422207442b855b025900a600a8009004a004443b884306b6) (ReplayFast.packedGroup 6 0x28204ac27f014a001c04a40a5813614cc052800916bd029604d85350a6645ec28e809306a2029457c917906a22c4c2b584c506a22bf457f85d30f224642052c09b0a6a0d44589853322f614740498af90ad61654580409b84fe020404d80a186a22c9204dc27f012b02040204093812628e40048b6b012a0d445864095812628e400180948127001458680930136327400385331899026e0028b0d00124a8a04ac35517e5024e5f9800925d5022600480b6809b06140c1801b0099021e001802881072bd44bc808d14b9019e00480870106019c1ae836110be0014413408780ce0d5c041c0830006002403382bd112e0d4c439408380ce0024041888310ca0d64002882c8107019c00483531105019e041808710f60014423806706aa233a043c08300ce0d3c46740838012229a035c535000d019e49a80070a6623ea02dc0830221011e04380890182242a014c05b0ab6158c00484c90a521554054806702ce0584027813d20ca011c1e68029192e02cca1640298a2241c4339832925d200a407d80a126f61f246564067815214a42ad85630992019c02780e1029e011c10983cd03aa144a033c55b0ac636040548bc30a521d7c0b1405b824e045a026c1f905760e1a014d03b01f200a201cc2eb05c6183a013c39b0099009602d8046802f3e9c71984531f55004e3e392bb09b5001e00180070cda2c2c35680130006180c00389f10026000c0038039231a2b3c58c83f901360bac52f4013800600e4003866d16160fe400991411632005c58984a90a3e029457b85571c1615fc86e92f921e5005e00382b88027000c59180078cda005c009806b0252322401380070a3e31640838066800f004c00b806b0602009c3408039228219b40038761004a31640688130800f005c00980270d5a317401c83f900d60c040038681216a1d940688c590536019a035c017002646345bf4027802e001c00986ad0d5219c4336855b0aaa15fc21a856100d612dc0138de321e610848624027804e108c20f8ddc804f43042128dbe802f1ab400b86031486005c8c6835116ed005e06b86ad007219b48c6801701260d440138b6681270d445b84017812a1a0430183010b6228dc51f80a5041e1b1c511400786361ab4336918d0126001c0098cbc800f004c8c6801716fe0bac00340958c06280a003d18d0cda1ab400b86030162450495d831b04a203dc32d8006802f0c6c356866d231a005c049c603016204ac04a4017860200e42d883e10026005c35486830cda031c2e587bb0e9a0c8c1ce80930df1031e0098351149608e41718abc8127275c2ac894e802719b48c680930bb2024c009831b040a19b48c68095812a04642749430812b046c9db40938d5a02c400940678cda4634012821100cd004e01c866d231a004c0908b66804f02945a6856116bd004e00983010d0200e48a0866d231a024c63f8c450ac215542b18c1d004e27041ce87c881271924254851f07f2024c86b840d081e047c01780c7209e051c19a8f3c8127162c25b856101a101ae2758125053646b2009c31b0d5a0d44009806b020e04d2035c55b053628fa009c6490072005c354866f22821ab4336918d012a024c31580130ec20fc40914013812604bc099806b06621744009913b01ea3b0459f8eca82670a44304412f825e01ac148827a825f0cd42e88f2d1a82108c78e406b8e0a01ac211841d206102568a086ad0cda02540998def07ed024e049812f21c2432420b8de6825f04bc85d841d1b8504be20a84231b9d024e20692f9081e047c01780c70126051c19a8f271e92107c7a14123804a187c657411f881a00c413e410785361ab201cc039002e45048c68123020e0e6c15f8cb9023e3c442b08c68824745045238039231a45041a88b7a823f047c2798ab6823f047c11c8ab6823f1eec3a6832306022dea085c0b10ac219b48c693b709d2046206bc6ad0c0619b48c68211004a019c2a983c50f6a035a083c2e3156d00e600191411639009610891410d5a19b48c685ad24ce176200bc017004a450463440178212005c012914102121aa43398329163a158c012914113a21a0408486a90ce213ac1f080252282156c3368555007215841de810b073a32ac6608c2f192a129c358813b0b31009609186a90ce6042419486ad0cda00940838603023e28941a88af8823f041c0848016820f19b401286a90ce6042419486ad0ce2450462285630aaa13ac01383e10c120b8c08f874718fd009608480250d5219cc1948671228219b41fc8b050ab615542758b130afe382c95d851f21b900960918681060204bc012856118b2034663085b1041e041a012c12f004a04dc62c4025821200948c6866d22821aa433881230d5a13ac95d93b701a204640a7829305320fe41908fdf066a3bd209bcc61014a3062098cc15014a3172097c025021204ba012c1230d5219cc0848329026a04c4354867302120ca433883bd0ab615842aa84eb07c204dc1358a3f13e2288c51c8681063e042c00b8a4b094e009409dc83f106e079c75c4137a31a4504354810904f6156c33685550afe048c339832904be0d445898e0b0a3e4152098c1230d5219cc08483290262158c09aca3506a22c12098c1230d5219cc084832912f60d444a6412f82d21ab2095c66d231a081445585d901c6035a094c3511495005e35686a90ce2)) (q (ReplayFast.packedGroup 6 0x14ec874407d81a201f2019c0ab017d00c6049803e805b00b401885c100660acc1a0862509222cb2023ca530abe239402384c68157158c04540958156129c04a40c1847201da040cde90bda357a03fcfd51f96106c6b7407d810201fc03e92550181039e9e980d281cb1d1c06940cb8a721612049c539089100fe2ac8092806b003c958401d801e032a005c65b01ca002c35386ad0ce6056498a832b02290066a0b88bc8017003c07380070012039403c801d22f209e40058533006a006429a9321262a14bc0a9815b02b20ef401f80eb095e208c15a81b9148e003c51b83f91e6227e419a8e551d6640747d48fdf05863ae2075c15b25da2342073c0070d4e19bc00480e500f200748bc82790a66000c00c8535262a054c0ad803f22660f1432c8859021e12bc988800f1456291c07380e981e6205201fc2eb01ca01e400c801f007e0452073c93d13b627f44fd89f707ca023408140c7818a08e406340e185d600a206dc041022d036600780ac81af1324294907080cb019465f404180ca0102041c0650105034e0328cc281a3019451e40bf80ca02fa04ec065013903360328436819701941b440c780ca2a4a062c06515e90306032894a816701944e240b180ca2582056c065149902ae0328cc88137019461c409580ca32d2045c06518e5022603289d881030194510407f80ca278203ec06513dd01ee0328cc680ef019455f4071964a0196004806480df15540494041800a0102034c5570125019e9bb82c880cb044403282bd2491019600182bd1631018e03e87be80bf0204062405ba2aa1ff42dc819880af455c05687ef09d50106526800f8082003c13f800927c90106020835900b62c9402b800f04fe002405085330155008e89d815c801f003c034827f0c1e01a413f800f004614cc8a14023804601dc02040238046000c050805780b62c1201fc03f14ce091443c403f849a33ba011c00f00d209fc307400f80d201040118331007e015c007913f0219003e0348023008200fc02b833504be0a141ac827f00120bdc6fe85fd037e37d417c9451019603740758d4b1a42003c07a814d263e001c66186971102000c0458094801f008c1428d6f00820d5402d8d31001e065c02f8d5f037603ba02fc023050a377c6b78041066a352c12e806306aa00243b380fd02ee059c11d85a10a0a070423a807a80af09fc8d385e8807f0104011833506620a04034835900b609fc15f803f0bd23fcc77e814f029638bc1968153000e015c99082d480af3ac47d289111ca2033c0cb8ce712f23d84026c381031100fe167804106aa016c01f8af1007e09fc00480b3007e0104011833100d209fc717810c807f000c0208023066a0a1401f913f1a9500fe01f81dd0012013435388ef077619cc3b38388809b00fc00483c305a6010402d802304be0a141ac8cc3227e34846b7804d0ab20252026c87712f2063c0cb8d5f1a6206043b380fd00ae24c4096403f8082008c1988065021a053c1e2402380d201041ac805b04fe002401f806f285233d4679805f00ca019c7d780e703a205248b18eb700460afc1698e5b019a339c7b8876701fa069c7a280d911de01341d38557162603c44bc808903364c22011c03f00de09fca1482510006008a033c05f03ca0f14011405f804600fc037942900d201041aa805b04fe00241e18faf00fe1a9c058809b20a603ac17c82bf00be0b4c72d803700e1017e033803f00d201bc011807f22ee002413f94290d4e016c058809b20a6005425580eb22c6408416d82f9057e162c349867307863ebc069805f11a24dc445c836d26ee216482c817108de0704376409b8b161a4c33983c31f5e026c2c880bd224641648b183890a8e454a058c72100062c4a04dc58b0b2208a482c407f8046000c04d40718372076475a818f1ee1008e034827f001201fc1dc803f00de50a413f806905ee0b3c020835906aa016c004810d00e22bbc011935080e300fc037804100ca09fc034807f05ee0d1ca14835500b602c4578403f80820d5402d803f15e200fc6ca804104fe002403880c1007e365402083590012052c3b3918311de0ed49a8902c818300fc6ca804106b200247b880c1029e052c7d791831d6e0ed40c6902d26a2270c0a9817c818300fc6ca804104fe0024038c065076a4c04082403f80063654020835500b609fc9908e5b00e2001c0a9815b02b23c2c7d78eb7037a03b40678197007e4702038cd9501c609fc6ca93211cb6010402d809506b24c5403c807100963ebc2ac8eb7032e25e2058c009048a093447793cd10f101a60348003016102de8e780a8816302c4020835901d102ce1da930101b502c60208069014a01de1aa8be880d3010402d835515e201a402d827f00ee182c0508b0480ef45e404d40698082016c1ac806922f22c92034c27f001209ec03440718bd201041e1814f00c901a6020805b06b20d5413f806905d602541288071018a48e4661407184fe0bac12885e905e601e40259321000e15640ad8b1d04fe097c1288fe71cb63adc49d8fae80d32bbc57688ef04be2b9c034890880b70d7c03840418012010434f8071159e002402080a516bd010613f804100ee09fc02d40778006020202dc07700b60102052c6f5233d01c603880a506a200240508b5e814b0d441ad8009168102862998006812b0294003809506b2) (q (ReplayFast.packedGroup 6 0xaa000c2050016159402784b7002a00442b28053009e44fc0058009001e45ec0008a4b005e4adc00a8007000a053412880091e76003c0c582bf059e06ac01c808f1c56396470d80351cc1000600a8011227e1594029801b22f6003c004800b000e3dcc17182970002264c3538113029a19bc0c58005007e06ac00980990082003431088030061004e01983bd07de22bc96f807f0102005c0098e7f006e1ce200bc41b1d1600dc0114011802a006400883c522f6005c16881ad036a05740ee80ff0712040409c88d0802f005400383c50022006400e814d001615942af82e30316003c01983e7096e0ef400b401d836e0574026924a8033005400882e905c60f14003815900f200a45e583812495004600a8565078a002c00380110092038c0ac82f90abe06dc1018f73053600fc04280c91a5a01d489183750172131c01684708023002400a800b078a159400c806b22f600444a082f900660f9c0c583bd236202e489d800f002f292c515802f0041004600f800b0aca013c25b83c5003200cc1f38015000245ec0278f7304fe062c0258681000e0ef40048993029a004400b801d007a008c6748e3f1f46023c18e82390d7a32f2011d2330e72070479f401d8012377468e8d7d1a8a35b40e08701019e07b475a871d05861d4c6cf801d221a0cd46c740178012013c00283bd0842005c7c18d111a26348468f8d0d0522164468a833514d1005e37086e30ea61c7c00e80171ade34d41488a6a802f07cc8dc81bd1a91004602583bd0042005c68b8d771b7e359c38081c10b223ad417082390021005e00b803b006e391a00bc0d50836002403986d50db21b7c38f8755003a008c7768fbf1c720cd4208811f002e0242011c7391dc63c8a010cdbb1f863c840108ff8803f15941e280190037005400d83c522f604740ae8cd5017644ea00cc0dd013e006c0288009002a45ec011400b8aca002c00a917b05de003c51b400b85d60054002800b0c060944276803307ce01ac45582f30cb6006402384c7075a00fc02d80df001e28ac022801f00b9011600a804b000e05640a984f5064202d200cc009003100a6990932e8033005400588ab0c0645e413d83bb03ba003c019800504a20f9c51580e91405002e00a8d2d05d61a9c339866f00ce01ac45582f30032448c1e9801500d634b4455820505d61a9c33782f300320bbc8bc827b000a094400585e9006628ac1f383bd02ba047404f80290385006626383ad0032043a005c015040a0bcc4558d2d05de0bac353867300ce001c99081590016080c46880452621013e0358014809700140198b04808302042718421012500e66cf8d8f1a8a00d46ad403381420052017c4a908f500ae0078a34800b0054002800f014a28d2014c1d902e6234200fc56b147d004e798841b1e81000e00a86ad002a1aa4338810b0006156c2b185610026007c00a86a90d5a452c34a829b0051007e00a8f53096d004e0098015000e0fec3564013802a158c2ad80130006007c3488695235a00a600a8007015e0fda00fc6a90029004e00a855b0ac2007c0018007005613ac0258029225610242068013017a1a9430082fc8057005402784e900361aa400a80030d2a0462009c0150d561a440094029802a007c02c83f7096e196c35280a2802b005406d40258ee61dd42614015802a156c0454015802a022c2b08065015600a40128071013601dc04a8089047202341f293f880530bbc06c402588d2022a00ac0db001e0b8c0564003805200cc17180030a5200bc26482cd002a00940544015805e000c16683270a4e00cc175860f00e214a42b1806511d2088c110821f10c644fc05183e1007201ec3108015005500ce0178033000a158409380b68067149c017823100ca1324019852900ae1a5c06985b100aa072a017c55b005d00e603691e2805f149c01c802f0ac20332014c5270ac200a201cd23d00c2156c2b1923d0ac20102017c527005e017c001915f00c6158c093809d01520f8401c40638ac2156c25b405f8ac200bc2ad84b700c2158c020c52701c20194053803300ca01548ad804104fe017a02ac6b100dd0106177807c8073149c03291e300f602a403786b1012e1d1c073402f8ac200bc293856300aa02a4084812700de1ac401c80bf008100e6293803900510106032867f0fc21e2c04383e508ae3fe48f18041010610ac031807b27c20b12043c0c702de0312041cff9008217fc02f40558a4e021c2b180550a4e01c4036c39d011101561f08527005e01948f1807b00da015430280e10081015602a80d680db149c2b183e100ca478c03d93b725ba19fc004856900de1ac48ad884d0e8e19a4069806d0a9e10ac18c93d303ee1af403140618a4e045a02ac3bf00de096c162404180ca034c3a38ceb018201c2017c06f005e096c29490db21ea030c20e83cf07d6013c6ef402f8a4e01048748527013614a487a8055005e404c293806507ca430c1e690db083a377c041802905c60182041c5630a5243d486d841d1bbe0aa474585271a0e019426480bf010608e405880eb1da6052c3d580e480ab14a4293806500aa430c053c3e5013501562b190f50ab6149c27493b707d63b4c02780551bbe3a2c20e90db01d602cc065815f0a1a029a065c0d11f2a14ec87b849303aa032a075c19703263f547ca80d1839e4f1a049cf9521ee) (ReplayFast.packedGroup 2 0x54000853300050006000800500123e6a000c00100160b8c0198aa318c200340198c690096009c02186b100d10006007803318e20054019917b188a005400884a90066002c1718005000205b400680070a3a31a4881802518c10046027803318b1003e177800a801b00547b9800b8066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33335 : (runProg 6 (evenMask 217) (s33335,get4 s33335 0) p33335).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6569 := (m.poolC false [30, 33] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h42 h46 h52 h54 h63 h64 h76 h87 h88 h94 h100 h110 h114 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have good : Claims4 f s33335 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,Z7547,(R u1 Z5 1)⟩,⟨Z794,Z5100,Z794,Z794⟩,⟨Z1802,(R (R (R Z5642 u63 63) u114 114) u127 127),Z1802,Z1802⟩,⟨Z2701,Z6895,Z2701,Z2701⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4318,(R Z7687 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z972 28),(R Z5237 u42 42),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1996 7),Z5809,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7022,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4612,(R Z7852 u52 52),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),(R Z5379 u42 42),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2222,Z6587,Z2222,Z2222⟩,⟨Z3427,Z7218,Z3427,Z3427⟩⟩,⟨⟨Z646,Z4955,Z646,Z646⟩,⟨Z1487,(R (R Z5508 u63 63) u127 127),Z1487,Z1487⟩,⟨Z2449,Z6803,Z2449,Z2449⟩,⟨Z3668,(R Z7368 u52 52),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4120 u63 63) u127 127),(R Z7576 u52 52),(R u65 Z25 65)⟩,⟨(R u65 Z845 65),Z5146,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1831 36),(R (R Z5731 u63 63) u127 127),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6919,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z297,Z4360,(R Z7785 u52 52),Z297⟩,⟨Z1025,(R Z5275 u42 42),Z1025,Z1025⟩,⟨(R u36 Z2035 36),(R Z5840 u114 114),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7062,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z479 76),Z4700,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u28 Z1302 28),Z5415,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2248,(R Z6729 u52 52),Z2248,Z2248⟩,⟨Z3473,Z7267,Z3473,Z3473⟩⟩,⟨⟨(R Z677 u46 46),Z4984,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1553,(R Z5543 u42 42),Z1553,Z1553⟩,⟨Z2487,Z6825,Z2487,Z2487⟩,⟨Z3756,Z7405,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4182,Z7615,(R u1 Z41 1)⟩,⟨Z891,(R Z5181 u114 114),Z891,Z891⟩,⟨Z1914,(R Z5758 u42 42),Z1914,Z1914⟩,⟨(R Z2874 u87 87),(R Z6944 u52 52),(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4430 u42 42),Z7809,(R u71 Z326 71)⟩,⟨Z1081,Z5314,Z1081,Z1081⟩,⟨(R Z2082 u100 100),(R (R Z5867 u63 63) u127 127),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3320,Z7145,Z3320,Z3320⟩⟩,⟨⟨Z531,Z4908,Z531,Z531⟩,⟨Z1384,(R (R Z5442 u63 63) u127 127),Z1384,Z1384⟩,⟨(R Z2318 u46 46),Z6757,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3524,(R Z7285 u52 52),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5028 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u28 Z1618 28),Z5570,(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R u121 Z2551 121),(R Z6861 u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3803,Z7462,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4256,(R Z7658 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨Z935,Z5208,Z935,Z935⟩,⟨(R u110 Z1952 110),(R (R (R (R Z5778 u42 42) u63 63) u114 114) u127 127),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u57 Z2939 57),Z6977,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4554 u42 42),Z7829,(R u71 Z365 71)⟩,⟨(R u7 Z1149 7),(R (R Z5339 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u110 Z2169 110),(R Z6095 u52 52),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z3375,Z7181,Z3375,Z3375⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z4935,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u28 Z1412 28),Z5474,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u126 (R u110 Z2391 110) 126),Z6778,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3609,(R Z7318 u52 52),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z751 71),Z5071,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,(R Z5610 u42 42),Z1712,Z1712⟩,⟨Z2647,Z6877,Z2647,Z2647⟩,⟨Z3841,Z7495,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4060,Z7554,(R u1 Z12 1)⟩,⟨Z798,Z5108,Z798,Z798⟩,⟨(R Z1813 u100 100),(R (R Z5649 u63 63) u127 127),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2715 u100 100) u114 114),(R Z6899 u52 52),(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4330 u42 42),Z7772,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z993 u24 24) u52 52),Z5243,(R (R Z993 u24 24) u52 52),(R (R Z993 u24 24) u52 52)⟩,⟨(R u71 Z2012 71),(R (R Z5815 u63 63) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3022 57),Z7026,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z440,Z4624,Z440,Z440⟩,⟨(R u121 Z1268 121),Z5385,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2226,(R Z6695 u52 52),Z2226,Z2226⟩,⟨Z3443,Z7224,Z3443,Z3443⟩⟩,⟨⟨Z651,Z4964,Z651,Z651⟩,⟨(R (R Z1498 u94 94) u125 125),Z5516,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2453 u127 127),Z6810,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3675,Z7377,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4132,Z7601,(R u65 Z29 65)⟩,⟨(R u65 Z853 65),(R Z5150 u42 42),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R u36 Z1843 36) u52 52),(R (R (R Z5742 u63 63) u114 114) u127 127),(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨Z2825,Z6926,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4368 u63 63) u127 127),Z7790,(R u7 Z305 7)⟩,⟨Z1047,(R (R Z5291 u63 63) u127 127),Z1047,Z1047⟩,⟨(R u36 Z2047 36),Z5845,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7069,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z483,Z4716,Z483,Z483⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5420,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u76 Z2272 76),Z6740,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3495,Z7272,Z3495,Z3495⟩⟩,⟨⟨Z683,Z4989,Z683,Z683⟩,⟨(R Z1578 u63 63),(R Z5548 u42 42),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u110 Z2495 110),Z6849,(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3760,Z7416,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4188 u63 63) u127 127),Z7620,(R u65 Z62 65)⟩,⟨Z902,(R (R Z5189 u63 63) u127 127),Z902,Z902⟩,⟨Z1922,(R Z5763 u42 42),Z1922,Z1922⟩,⟨Z2878,Z6952,Z2878,Z2878⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4444,Z7814,(R (R u71 Z333 71) u87 87)⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z5321 u114 114),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R u121 Z2112 121),(R (R Z5872 u63 63) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3326,Z7153,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z573 76),Z4918,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1390 u92 92),Z5460,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u110 Z2328 110),Z6761,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3564,Z7289,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z722 7),(R Z5042 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),(R (R (R Z5576 u63 63) u114 114) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6865,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3823,Z7469,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4274 u42 42),Z7667,(R u71 (R u65 Z125 65) 71)⟩,⟨Z942,Z5215,Z942,Z942⟩,⟨(R u110 Z1965 110),(R (R (R Z5782 u42 42) u63 63) u127 127),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u57 Z2945 57),Z7004,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4566 u42 42) u114 114),(R Z7835 u52 52),(R u71 Z369 71)⟩,⟨(R u88 Z1222 88),Z5345,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u110 Z2180 110),Z6331,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3384,Z7190,Z3384,Z3384⟩⟩,⟨⟨Z599,Z4939,Z599,Z599⟩,⟨(R u28 (R Z1419 u12 12) 28),(R Z5482 u114 114),(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨Z2401,Z6786,Z2401,Z2401⟩,⟨Z3620,Z7325,Z3620,Z3620⟩⟩,⟨⟨Z772,Z5077,Z772,Z772⟩,⟨(R Z1760 u100 100),(R (R (R Z5616 u42 42) u63 63) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2655,(R Z6881 u52 52),Z2655,Z2655⟩,⟨Z3860,Z7500,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4082 u42 42),Z7558,(R u1 Z16 1)⟩,⟨(R u76 Z803 76),(R Z5117 u42 42),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1817,(R Z5712 u42 42),Z1817,Z1817⟩,⟨Z2719,Z6903,Z2719,Z2719⟩⟩,⟨⟨Z269,Z4338,Z7776,Z269⟩,⟨(R u88 Z1003 88),(R Z5258 u42 42),(R u88 Z1003 88),(R u88 Z1003 88)⟩,⟨(R u71 Z2019 71),(R (R (R Z5827 u63 63) u114 114) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3046 121),(R Z7034 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z464 u12 12) u42 42),(R (R Z4646 u63 63) u127 127),(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,⟨(R u121 Z1276 121),Z5401,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2236,Z6716,Z2236,Z2236⟩,⟨Z3449,Z7234,Z3449,Z3449⟩⟩,⟨⟨Z655,Z4972,Z655,Z655⟩,⟨(R u62 Z1509 62),(R (R Z5520 u63 63) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2463,Z6814,Z2463,Z2463⟩,⟨Z3721,(R Z7386 u52 52),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4152 u42 42),Z7605,(R u65 Z33 65)⟩,⟨Z864,(R Z5154 u42 42),Z864,Z864⟩,⟨Z1893,Z5748,Z1893,Z1893⟩,⟨Z2848,Z6932,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z315 7),(R Z4384 u42 42),(R Z7796 u52 52),(R u7 Z315 7)⟩,⟨Z1058,(R Z5301 u114 114),Z1058,Z1058⟩,⟨Z2064,Z5850,Z2064,Z2064⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7093 u52 52),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4728 u63 63) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u28 Z1346 28),(R Z5425 u114 114),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u76 Z2281 76),(R Z6746 u52 52),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3503,(R Z7276 u52 52),Z3503,Z3503⟩⟩,⟨⟨(R u110 Z691 110),(R (R Z5011 u63 63) u127 127),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨Z1591,Z5557,Z1591,Z1591⟩,⟨(R u57 Z2509 57),Z6853,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3775,Z7422,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4214 u42 42),Z7624,(R u65 Z66 65)⟩,⟨(R Z912 u114 114),Z5194,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1928,(R Z5769 u42 42),Z1928,Z1928⟩,⟨(R (R (R Z2903 u24 24) u52 52) u64 64),(R Z6957 u52 52),(R (R (R Z2903 u24 24) u52 52) u64 64),(R (R (R Z2903 u24 24) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4468 u63 63) u127 127),Z7820,(R u7 Z338 7)⟩,⟨(R u88 Z1105 88),Z5327,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u121 Z2121 121),Z6015,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3341,Z7164,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z579 76),Z4922,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u28 Z1396 28),(R Z5465 u42 42),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R Z2347 u125 125),Z6765,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3582,Z7298,Z3582,Z3582⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5050 u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1694 65),(R (R Z5583 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,Z6869,Z2632,Z2632⟩,⟨Z3828,(R Z7477 u52 52),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4288,Z7673,(R u36 Z160 36)⟩,⟨Z952,(R Z5225 u42 42),Z952,Z952⟩,⟨(R u7 Z1981 7),(R (R (R Z5787 u42 42) u63 63) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),Z7010,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4578 u42 42),(R Z7840 u52 52),(R u1 Z398 1)⟩,⟨(R u88 Z1227 88),(R (R Z5351 u63 63) u127 127),(R u88 Z1227 88),(R u88 Z1227 88)⟩,⟨Z2196,Z6427,Z2196,Z2196⟩,⟨Z3390,(R Z7200 u52 52),Z3390,Z3390⟩⟩,⟨⟨Z615,Z4945,Z615,Z615⟩,⟨Z1455,(R (R Z5493 u63 63) u127 127),Z1455,Z1455⟩,⟨Z2423,Z6792,Z2423,Z2423⟩,⟨Z3651,(R Z7330 u52 52),Z3651,Z3651⟩⟩,⟨⟨(R Z781 u12 12),(R (R Z5087 u63 63) u127 127),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5625,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2660,Z6885,Z2660,Z2660⟩,⟨Z3866,Z7535,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4108,(R Z7564 u52 52),(R u65 Z20 65)⟩,⟨(R u1 Z817 1),(R Z5138 u42 42),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1823 36),(R (R (R Z5716 u42 42) u63 63) u127 127),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R Z2744 u54 54),Z6911,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨Z292,(R Z4348 u114 114),(R Z7780 u52 52),Z292⟩,⟨Z1012,(R Z5270 u42 42),Z1012,Z1012⟩,⟨Z2024,Z5835,Z2024,Z2024⟩,⟨(R u121 Z3059 121),Z7047,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z472,(R (R Z4670 u63 63) u127 127),Z472,Z472⟩,⟨Z1282,(R (R (R Z5407 u63 63) u114 114) u127 127),Z1282,Z1282⟩,⟨Z2240,Z6724,Z2240,Z2240⟩,⟨Z3469,Z7262,Z3469,Z3469⟩⟩,⟨⟨Z666,Z4977,Z666,Z666⟩,⟨(R u62 Z1516 62),(R Z5536 u114 114),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6821,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3737,(R Z7393 u52 52),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4170,(R Z7610 u52 52),(R u1 Z37 1)⟩,⟨Z882,(R (R Z5171 u63 63) u127 127),Z882,Z882⟩,⟨Z1900,(R (R Z5752 u63 63) u127 127),Z1900,Z1900⟩,⟨Z2854,Z6938,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z319 71),Z4414,(R Z7801 u52 52),(R u71 Z319 71)⟩,⟨(R Z1073 u87 87),(R (R Z5309 u63 63) u127 127),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨(R Z2078 u100 100),(R (R (R Z5856 u63 63) u114 114) u127 127),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z7112,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u76 Z522 76),Z4904,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1358,Z5436,Z1358,Z1358⟩,⟨Z2295,Z6751,Z2295,Z2295⟩,⟨Z3517,(R Z7281 u52 52),Z3517,Z3517⟩⟩,⟨⟨Z705,(R Z5017 u42 42),Z705,Z705⟩,⟨(R (R Z1604 u87 87) u127 127),Z5564,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u121 Z2544 121),Z6857,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3782,Z7456,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4246,(R Z7630 u52 52),(R u65 Z70 65)⟩,⟨(R Z916 u114 114),Z5201,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R (R Z5773 u42 42) u63 63) u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u88 Z2914 88),Z6966,(R u88 Z2914 88),(R u88 Z2914 88)⟩⟩,⟨⟨(R u71 Z361 71),Z4528,Z7824,(R u71 Z361 71)⟩,⟨(R u7 Z1143 7),(R Z5334 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),Z6053,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3355,Z7173,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z587 76),(R Z4927 u42 42),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u28 Z1403 28),(R Z5469 u42 42),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u126 (R u110 Z2384 110) 126),Z6773,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3589,Z7306,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5056 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),(R Z5598 u42 42),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2643,Z6873,Z2643,Z2643⟩,⟨Z3833,(R Z7486 u52 52),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4310 u63 63) u127 127),Z7677,(R Z190 u100 100)⟩,⟨Z967,Z5231,Z967,Z967⟩,⟨(R u7 Z1990 7),(R (R Z5801 u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),Z7015,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4586 u42 42) u63 63) u127 127),Z7847,(R u65 Z421 65)⟩,⟨(R u88 (R Z1231 u87 87) 88),(R Z5373 u42 42),(R u88 (R Z1231 u87 87) 88),(R u88 (R Z1231 u87 87) 88)⟩,⟨Z2217,Z6469,Z2217,Z2217⟩,⟨Z3418,Z7210,Z3418,Z3418⟩⟩,⟨⟨Z631,Z4950,Z631,Z631⟩,⟨Z1470,Z5501,Z1470,Z1470⟩,⟨Z2434,Z6799,Z2434,Z2434⟩,⟨Z3658,Z7342,Z3658,Z3658⟩⟩,⟨⟨(R u76 Z785 76),(R Z5092 u42 42),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u36 Z1773 36),Z5636,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2664,Z6889,Z2664,Z2664⟩,⟨Z3875,Z7541,Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,Z7548,(R u1 Z6 1)⟩,⟨(R u76 Z795 76),(R (R Z5101 u63 63) u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1803,Z5645,Z1803,Z1803⟩,⟨Z2710,Z6896,Z2710,Z2710⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4319,Z7769,(R u71 (R u65 Z221 65) 71)⟩,⟨Z973,Z5240,Z973,Z973⟩,⟨(R u7 Z1997 7),(R (R Z5810 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,Z7023,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z430 65),Z4616,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),(R Z5380 u42 42),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2223,(R Z6595 u52 52),Z2223,Z2223⟩,⟨Z3428,Z7221,Z3428,Z3428⟩⟩,⟨⟨Z647,(R Z4956 u42 42),Z647,Z647⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5511 u42 42),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2450 u127 127),(R Z6804 u52 52),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3670,Z7371,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4126,Z7577,(R u65 Z26 65)⟩,⟨(R u65 Z847 65),(R (R Z5147 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1833 36),Z5736,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6920,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z298,Z4364,Z7787,Z298⟩,⟨Z1032,(R (R (R Z5276 u42 42) u63 63) u127 127),Z1032,Z1032⟩,⟨(R u36 Z2041 36),(R Z5841 u114 114),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3105,Z7065,Z3105,Z3105⟩⟩,⟨⟨(R u76 Z480 76),Z4704,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1313,(R (R Z5416 u63 63) u127 127),Z1313,Z1313⟩,⟨(R u36 Z2250 36),Z6730,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3475,Z7269,Z3475,Z3475⟩⟩,⟨⟨(R Z678 u46 46),(R Z4985 u114 114),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1554,(R Z5544 u42 42),Z1554,Z1554⟩,⟨Z2489,(R Z6827 u52 52),Z2489,Z2489⟩,⟨Z3757,Z7406,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4184,(R Z7616 u52 52),(R u1 Z42 1)⟩,⟨Z892,(R (R (R Z5182 u63 63) u114 114) u127 127),Z892,Z892⟩,⟨Z1919,(R Z5759 u42 42),Z1919,Z1919⟩,⟨(R (R Z2875 u87 87) u127 127),Z6946,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4432 u42 42),(R Z7810 u52 52),(R u71 Z327 71)⟩,⟨Z1082,Z5316,Z1082,Z1082⟩,⟨Z2083,(R (R Z5868 u63 63) u127 127),Z2083,Z2083⟩,⟨Z3321,Z7147,Z3321,Z3321⟩⟩,⟨⟨Z535,Z4910,Z535,Z535⟩,⟨Z1386,(R Z5454 u42 42),Z1386,Z1386⟩,⟨(R Z2319 u46 46),Z6758,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3525,Z7286,Z3525,Z3525⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5035 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u88 Z1640 88),(R (R Z5571 u63 63) u127 127),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R Z2556 u114 114),Z6862,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3805,Z7463,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4260,Z7659,(R u7 (R u1 Z100 1) 7)⟩,⟨Z938,Z5209,Z938,Z938⟩,⟨(R u110 Z1959 110),(R Z5779 u42 42),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u57 Z2940 57),Z6979,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R Z4560 u42 42),(R Z7830 u52 52),(R u88 (R u71 Z366 71) 88)⟩,⟨(R u88 Z1219 88),Z5341,(R u88 Z1219 88),(R u88 Z1219 88)⟩,⟨(R u110 Z2173 110),Z6245,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3376,Z7182,Z3376,Z3376⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R Z4936 u63 63) u127 127),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u28 (R Z1415 u12 12) 28),(R Z5475 u114 114),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R u126 (R u110 Z2393 110) 126),Z6779,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3610,Z7320,Z3610,Z3610⟩⟩,⟨⟨Z754,(R (R Z5072 u63 63) u127 127),Z754,Z754⟩,⟨(R u36 Z1715 36),(R (R Z5611 u42 42) u114 114),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2648,Z6878,Z2648,Z2648⟩,⟨Z3854,Z7496,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4064,(R Z7555 u52 52),(R u1 Z13 1)⟩,⟨Z800,(R Z5109 u114 114),Z800,Z800⟩,⟨(R Z1814 u100 100),Z5650,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2716 u100 100) u114 114),Z6900,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩⟩,⟨⟨Z247,(R Z4332 u42 42),Z7773,Z247⟩,⟨(R u88 Z997 88),Z5244,(R u88 Z997 88),(R u88 Z997 88)⟩,⟨(R u71 Z2013 71),(R (R Z5816 u63 63) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3032 57),(R Z7029 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z457,Z4636,Z457,Z457⟩,⟨(R u121 Z1270 121),(R (R Z5389 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2230,Z6713,Z2230,Z2230⟩,⟨Z3445,(R Z7225 u52 52),Z3445,Z3445⟩⟩,⟨⟨Z652,(R (R Z4965 u63 63) u127 127),Z652,Z652⟩,⟨(R Z1499 u125 125),Z5517,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2454,Z6811,Z2454,Z2454⟩,⟨Z3677,Z7383,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4136,Z7602,(R u65 Z30 65)⟩,⟨(R u65 Z854 65),(R (R Z5151 u42 42) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,Z5743,Z1871,Z1871⟩,⟨Z2826,Z6927,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z306 7),Z4372,Z7791,(R u7 Z306 7)⟩,⟨Z1048,Z5294,Z1048,Z1048⟩,⟨(R u36 Z2049 36),(R (R Z5846 u63 63) u127 127),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R (R Z3121 u92 92) u122 122),Z7073,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨Z486,(R (R Z4720 u63 63) u127 127),Z486,Z486⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5421 u42 42),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2274,Z6741,Z2274,Z2274⟩,⟨Z3498,Z7273,Z3498,Z3498⟩⟩,⟨⟨(R u110 Z685 110),(R (R Z4990 u63 63) u127 127),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1580,(R Z5549 u42 42),Z1580,Z1580⟩,⟨Z2498,Z6850,Z2498,Z2498⟩,⟨Z3761,Z7417,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4192,(R Z7621 u52 52),(R u65 Z63 65)⟩,⟨Z904,(R (R Z5191 u63 63) u127 127),Z904,Z904⟩,⟨Z1923,(R Z5765 u42 42),Z1923,Z1923⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6953,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z334,Z4464,(R Z7815 u52 52),Z334⟩,⟨(R Z1101 u54 54),Z5322,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u121 Z2115 121),Z5993,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3328,Z7154,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z574 76),Z4919,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1391 u92 92),Z5462,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2334,(R Z6762 u52 52),Z2334,Z2334⟩,⟨Z3566,(R Z7292 u52 52),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z723 7),(R Z5043 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),Z5579,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2585 u54 54),Z6866,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3824,(R Z7472 u52 52),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4276 u42 42),Z7668,(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,(R Z5216 u114 114),Z943,Z943⟩,⟨(R u110 Z1968 110),(R Z5784 u42 42),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u57 Z2946 57),Z7005,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),(R (R Z4568 u42 42) u114 114),Z7836,(R u88 (R u71 Z370 71) 88)⟩,⟨(R u88 Z1223 88),(R Z5346 u114 114),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R Z2186 u122 122),Z6383,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3385,Z7193,Z3385,Z3385⟩⟩,⟨⟨Z602,Z4941,Z602,Z602⟩,⟨(R u28 (R Z1420 u12 12) 28),(R (R Z5487 u63 63) u127 127),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2402,Z6787,Z2402,Z2402⟩,⟨Z3642,Z7326,Z3642,Z3642⟩⟩,⟨⟨Z774,(R Z5078 u42 42),Z774,Z774⟩,⟨(R (R Z1761 u100 100) u114 114),Z5618,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2656,Z6882,Z2656,Z2656⟩,⟨Z3861,Z7506,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4084 u42 42),(R Z7559 u52 52),(R u1 Z17 1)⟩,⟨Z808,(R Z5121 u114 114),Z808,Z808⟩,⟨(R u36 Z1819 36),(R Z5713 u42 42),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2735,Z6905,Z2735,Z2735⟩⟩,⟨⟨Z270,Z4340,Z7777,Z270⟩,⟨Z1006,Z5266,Z1006,Z1006⟩,⟨(R u71 Z2021 71),Z5830,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3047 121),Z7035,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4648 u63 63) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1277 121),(R (R Z5402 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2237,Z6717,Z2237,Z2237⟩,⟨Z3455,Z7257,Z3455,Z3455⟩⟩,⟨⟨Z657,(R Z4973 u114 114),Z657,Z657⟩,⟨(R u62 Z1510 62),(R Z5532 u42 42),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2472,Z6815,Z2472,Z2472⟩,⟨Z3722,Z7387,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4154,Z7606,(R u65 Z34 65)⟩,⟨Z875,(R Z5155 u42 42),Z875,Z875⟩,⟨Z1894,(R (R Z5749 u63 63) u127 127),Z1894,Z1894⟩,⟨(R Z2850 u63 63),Z6933,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z316 7),Z4392,Z7798,(R u7 Z316 7)⟩,⟨Z1067,(R (R (R Z5302 u63 63) u114 114) u127 127),Z1067,Z1067⟩,⟨Z2072,(R (R Z5851 u63 63) u127 127),Z2072,Z2072⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7100,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4730 u63 63) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u28 Z1347 28),Z5429,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u76 Z2284 76),Z6748,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3505,Z7278,Z3505,Z3505⟩⟩,⟨⟨(R u110 Z693 110),(R Z5014 u42 42),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R Z1600 u87 87),Z5559,(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R u57 Z2512 57),(R Z6854 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3776,Z7428,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4216 u42 42),(R Z7625 u52 52),(R u65 Z67 65)⟩,⟨(R Z913 u114 114),Z5195,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1931,(R Z5770 u42 42),Z1931,Z1931⟩,⟨(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),Z6963,(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4514 u42 42),(R Z7821 u52 52),(R u7 Z339 7)⟩,⟨(R u88 Z1114 88),(R Z5330 u42 42),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u121 Z2123 121),Z6029,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3351,(R Z7165 u52 52),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z581 76),Z4923,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u28 Z1398 28),(R Z5466 u42 42),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u126 (R u110 Z2377 110) 126),Z6766,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3583,Z7299,Z3583,Z3583⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5053 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1695 65),Z5584,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2637 u52 52),Z6870,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3829,Z7478,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4291 u114 114),Z7674,(R Z162 u12 12)⟩,⟨Z958,Z5228,Z958,Z958⟩,⟨(R u7 Z1984 7),(R (R (R Z5788 u42 42) u63 63) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),Z7011,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4580 u42 42),Z7843,(R u1 Z405 1)⟩,⟨(R u88 Z1228 88),(R Z5363 u42 42),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2198,(R Z6441 u52 52),Z2198,Z2198⟩,⟨Z3412,Z7207,Z3412,Z3412⟩⟩,⟨⟨Z620,(R Z4946 u114 114),Z620,Z620⟩,⟨Z1461,(R Z5496 u114 114),Z1461,Z1461⟩,⟨(R Z2426 u63 63),Z6793,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3653,Z7334,Z3653,Z3653⟩⟩,⟨⟨Z782,Z5088,Z782,Z782⟩,⟨Z1765,(R (R Z5631 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2661,Z6886,Z2661,Z2661⟩,⟨Z3868,(R Z7537 u52 52),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4114,(R Z7566 u52 52),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),Z5141,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1825 36),Z5723,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2761,Z6912,Z2761,Z2761⟩⟩,⟨⟨Z294,Z4350,Z7781,Z294⟩,⟨(R u88 Z1015 88),(R (R Z5271 u42 42) u114 114),(R u88 Z1015 88),(R u88 Z1015 88)⟩,⟨Z2030,(R (R Z5836 u63 63) u127 127),Z2030,Z2030⟩,⟨(R u121 Z3060 121),Z7054,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z476,(R (R Z4672 u63 63) u127 127),Z476,Z476⟩,⟨Z1288,Z5410,Z1288,Z1288⟩,⟨Z2241,Z6725,Z2241,Z2241⟩,⟨Z3470,(R Z7263 u52 52),Z3470,Z3470⟩⟩,⟨⟨Z669,(R (R Z4978 u63 63) u127 127),Z669,Z669⟩,⟨(R u62 Z1518 62),Z5539,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6822,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3738,Z7394,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4172,Z7612,(R u1 Z38 1)⟩,⟨Z885,Z5175,Z885,Z885⟩,⟨Z1903,(R Z5754 u42 42),Z1903,Z1903⟩,⟨Z2857,Z6939,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z320 71),Z4416,Z7802,(R u71 Z320 71)⟩,⟨Z1074,Z5310,Z1074,Z1074⟩,⟨(R Z2079 u100 100),(R (R (R Z5859 u63 63) u114 114) u127 127),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3317,Z7139,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z525 76),Z4905,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1378,(R Z5437 u114 114),Z1378,Z1378⟩,⟨Z2310,Z6752,Z2310,Z2310⟩,⟨Z3519,Z7282,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z707 7),(R Z5018 u42 42),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1605 u87 87) u127 127),(R (R Z5565 u63 63) u127 127),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u121 Z2547 121),Z6858,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3783,Z7457,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4248,(R Z7632 u52 52),(R u65 Z71 65)⟩,⟨Z917,(R Z5202 u114 114),Z917,Z917⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5775 u42 42) u114 114),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u88 Z2923 88),(R Z6969 u52 52),(R u88 Z2923 88),(R u88 Z2923 88)⟩⟩,⟨⟨(R u71 Z362 71),Z4540,(R Z7825 u52 52),(R u71 Z362 71)⟩,⟨(R u7 Z1145 7),Z5335,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2131,Z6067,Z2131,Z2131⟩,⟨Z3357,Z7174,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z590 76),Z4928,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u28 Z1405 28),(R Z5470 u42 42),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u126 (R u110 Z2386 110) 126),Z6774,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3596,Z7307,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z746 71),Z5058,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),Z5606,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2644,Z6874,Z2644,Z2644⟩,⟨Z3835,Z7489,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4311 u63 63) u127 127),Z7679,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z968 u87 87),Z5232,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u7 Z1992 7),(R Z5803 u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7016,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4587 u42 42) u63 63) u127 127),(R Z7848 u52 52),(R u65 Z422 65)⟩,⟨(R u88 (R Z1232 u87 87) 88),(R Z5375 u42 42),(R u88 (R Z1232 u87 87) 88),(R u88 (R Z1232 u87 87) 88)⟩,⟨Z2219,Z6471,Z2219,Z2219⟩,⟨Z3422,Z7212,Z3422,Z3422⟩⟩,⟨⟨Z635,(R (R Z4951 u63 63) u127 127),Z635,Z635⟩,⟨Z1472,(R (R Z5502 u63 63) u127 127),Z1472,Z1472⟩,⟨Z2438,Z6800,Z2438,Z2438⟩,⟨Z3661,Z7364,Z3661,Z3661⟩⟩,⟨⟨Z787,Z5095,Z787,Z787⟩,⟨Z1777,(R (R Z5637 u63 63) u127 127),Z1777,Z1777⟩,⟨Z2665,Z6892,Z2665,Z2665⟩,⟨Z3876,Z7543,Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4050,(R Z7550 u52 52),(R u1 Z7 1)⟩,⟨(R u76 Z796 76),Z5102,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1805,(R (R Z5646 u63 63) u127 127),Z1805,Z1805⟩,⟨(R (R Z2713 u100 100) u114 114),Z6897,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4320,Z7770,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z978 28),(R Z5241 u114 114),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2007 71),(R (R Z5813 u63 63) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3020 57),Z7024,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4618 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),(R (R (R Z5381 u42 42) u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2224,Z6611,Z2224,Z2224⟩,⟨Z3430,Z7222,Z3430,Z3430⟩⟩,⟨⟨Z649,Z4957,Z649,Z649⟩,⟨(R (R Z1496 u94 94) u125 125),Z5514,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2451 u127 127),Z6805,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3671,Z7372,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4130,Z7598,(R u65 Z27 65)⟩,⟨(R u65 Z849 65),(R Z5148 u42 42),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1836 36),(R (R Z5737 u63 63) u127 127),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6923,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4366 u63 63) u127 127),Z7788,(R u7 Z302 7)⟩,⟨Z1044,(R Z5279 u114 114),Z1044,Z1044⟩,⟨(R u36 Z2042 36),(R (R (R Z5842 u63 63) u114 114) u127 127),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R Z3118 u122 122) u128 128),Z7067,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4706 u63 63) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1322,(R (R Z5417 u63 63) u127 127),Z1322,Z1322⟩,⟨(R u36 Z2259 36),Z6732,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3489,(R Z7270 u52 52),Z3489,Z3489⟩⟩,⟨⟨Z679,Z4986,Z679,Z679⟩,⟨Z1565,(R (R Z5545 u42 42) u114 114),Z1565,Z1565⟩,⟨(R u110 Z2491 110),Z6828,(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3758,(R Z7409 u52 52),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4186 u63 63) u127 127),Z7618,(R u1 Z43 1)⟩,⟨Z895,Z5183,Z895,Z895⟩,⟨Z1920,(R (R (R Z5760 u42 42) u63 63) u127 127),Z1920,Z1920⟩,⟨(R (R Z2876 u87 87) u127 127),Z6947,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u71 Z329 71),Z4436,Z7812,(R u71 Z329 71)⟩,⟨Z1084,(R Z5317 u42 42),Z1084,Z1084⟩,⟨(R u57 Z2095 57),Z5869,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3322,Z7149,Z3322,Z3322⟩⟩,⟨⟨Z538,(R Z4915 u114 114),Z538,Z538⟩,⟨(R Z1388 u92 92),Z5455,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2320 u46 46),Z6759,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3531,Z7287,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z719 7),Z5040,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5573 u114 114),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2570,Z6863,Z2570,Z2570⟩,⟨Z3806,(R Z7466 u52 52),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4263,Z7662,(R u7 (R u1 Z101 1) 7)⟩,⟨Z940,(R Z5212 u42 42),Z940,Z940⟩,⟨(R u110 Z1961 110),(R Z5780 u42 42),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u57 Z2941 57),(R Z6980 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4562 u42 42),(R Z7832 u52 52),(R u71 Z367 71)⟩,⟨(R u88 Z1220 88),(R Z5342 u42 42),(R u88 Z1220 88),(R u88 Z1220 88)⟩,⟨(R u110 Z2175 110),Z6269,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3378,Z7185,Z3378,Z3378⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4937,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u28 (R Z1417 u12 12) 28),Z5477,(R u28 (R Z1417 u12 12) 28),(R u28 (R Z1417 u12 12) 28)⟩,⟨(R u126 (R u110 Z2394 110) 126),Z6780,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3611,Z7323,Z3611,Z3611⟩⟩,⟨⟨Z758,Z5073,Z758,Z758⟩,⟨(R u36 Z1724 36),(R Z5612 u42 42),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2649,(R Z6879 u52 52),Z2649,Z2649⟩,⟨Z3858,Z7498,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4068,Z7556,(R u1 Z14 1)⟩,⟨(R u76 Z801 76),Z5112,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1815 u100 100),(R (R Z5651 u63 63) u127 127),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2717 u100 100),Z6901,(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨Z267,Z4334,(R Z7774 u52 52),Z267⟩,⟨Z1000,Z5245,Z1000,Z1000⟩,⟨(R u71 Z2016 71),(R (R Z5822 u63 63) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3033 57),Z7030,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z461 u12 12),Z4640,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1271 121),(R (R Z5396 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2233,Z6714,Z2233,Z2233⟩,⟨Z3446,Z7226,Z3446,Z3446⟩⟩,⟨⟨Z653,Z4966,Z653,Z653⟩,⟨(R u62 Z1504 62),Z5518,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2459,Z6812,Z2459,Z2459⟩,⟨Z3696,Z7384,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4139,(R Z7603 u52 52),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),(R Z5152 u42 42),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1879,Z5745,Z1879,Z1879⟩,⟨Z2829,Z6928,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z309 7),Z4378,(R Z7792 u52 52),(R u7 Z309 7)⟩,⟨Z1049,Z5296,Z1049,Z1049⟩,⟨Z2054,Z5848,Z2054,Z2054⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z7076,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z491,Z4722,Z491,Z491⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5422,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u76 Z2275 76),Z6742,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3500,Z7274,Z3500,Z3500⟩⟩,⟨⟨(R u110 Z687 110),Z5008,(R u110 Z687 110),(R u110 Z687 110)⟩,⟨Z1582,(R (R (R Z5550 u42 42) u63 63) u127 127),Z1582,Z1582⟩,⟨(R Z2505 u128 128),Z6851,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3762,Z7418,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4196,Z7622,(R u65 Z64 65)⟩,⟨Z907,(R (R Z5192 u63 63) u127 127),Z907,Z907⟩,⟨Z1924,(R (R (R Z5767 u42 42) u63 63) u127 127),Z1924,Z1924⟩,⟨(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),Z6954,(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4466 u63 63) u127 127),(R Z7817 u52 52),(R u7 Z335 7)⟩,⟨(R (R Z1102 u24 24) u54 54),Z5325,(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨(R u121 Z2117 121),Z6005,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3331,Z7158,Z3331,Z3331⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4920 u63 63) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1392 u92 92),(R (R Z5463 u63 63) u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2336,Z6763,Z2336,Z2336⟩,⟨Z3570,Z7293,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z725 7),(R Z5045 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1689 65),(R (R Z5580 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z6867 u52 52),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3825,Z7474,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4280,(R Z7671 u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨Z945,(R (R Z5221 u63 63) u127 127),Z945,Z945⟩,⟨(R Z1973 u118 118),(R (R (R Z5785 u42 42) u63 63) u127 127),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2948 57),Z7006,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4570 u42 42),Z7837,(R u1 Z389 1)⟩,⟨(R u88 Z1225 88),Z5347,(R u88 Z1225 88),(R u88 Z1225 88)⟩,⟨Z2189,(R Z6395 u52 52),Z2189,Z2189⟩,⟨Z3386,Z7194,Z3386,Z3386⟩⟩,⟨⟨Z609,(R Z4942 u42 42),Z609,Z609⟩,⟨Z1447,(R Z5488 u114 114),Z1447,Z1447⟩,⟨Z2403,Z6788,Z2403,Z2403⟩,⟨Z3644,Z7327,Z3644,Z3644⟩⟩,⟨⟨(R Z779 u12 12),(R Z5082 u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5620,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2658,(R Z6883 u52 52),Z2658,Z2658⟩,⟨Z3862,Z7533,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4092,Z7560,(R u1 Z18 1)⟩,⟨Z811,Z5125,Z811,Z811⟩,⟨(R u36 Z1820 36),(R Z5714 u42 42),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2740 u54 54),Z6909,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨Z271,Z4344,Z7778,Z271⟩,⟨(R u88 Z1008 88),(R (R Z5267 u63 63) u127 127),(R u88 Z1008 88),(R u88 Z1008 88)⟩,⟨(R u71 Z2022 71),(R (R Z5831 u63 63) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3048 121),Z7041,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z469 76),Z4664,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1279 121),(R Z5405 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2238,Z6718,Z2238,Z2238⟩,⟨Z3456,Z7258,Z3456,Z3456⟩⟩,⟨⟨Z660,Z4975,Z660,Z660⟩,⟨(R u62 Z1513 62),Z5533,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6816 u52 52),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3733,(R Z7390 u52 52),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z35,(R Z4166 u114 114),Z7607,Z35⟩,⟨Z877,(R (R (R Z5156 u42 42) u63 63) u127 127),Z877,Z877⟩,⟨Z1895,Z5750,Z1895,Z1895⟩,⟨(R Z2851 u63 63),Z6934,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4400 u114 114),Z7799,(R u7 Z317 7)⟩,⟨(R Z1070 u87 87),Z5305,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2076,(R (R Z5852 u63 63) u127 127),Z2076,Z2076⟩,⟨(R u62 Z3183 62),Z7101,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4731 u63 63) u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u28 Z1349 28),Z5432,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u76 Z2287 76),Z6749,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3506,Z7279,Z3506,Z3506⟩⟩,⟨⟨(R u110 Z696 110),(R (R Z5015 u42 42) u114 114),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z5560 u114 114),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R u57 Z2518 57),Z6855,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3778,Z7453,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4232 u114 114),Z7627,(R u65 Z68 65)⟩,⟨(R Z914 u114 114),(R Z5198 u42 42),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1937,(R Z5771 u42 42),Z1937,Z1937⟩,⟨Z2910,Z6964,Z2910,Z2910⟩⟩,⟨⟨(R u7 Z341 7),(R Z4516 u42 42),Z7822,(R u7 Z341 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5331,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2125 121),Z6031,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3352,(R Z7168 u52 52),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z583 76),Z4924,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u28 Z1399 28),(R (R Z5467 u42 42) u114 114),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u126 (R u110 Z2380 110) 126),Z6767,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3585,Z7301,Z3585,Z3585⟩⟩,⟨⟨(R u71 Z740 71),Z5054,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1698 65),(R (R Z5585 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2640,Z6871,Z2640,Z2640⟩,⟨Z3830,(R Z7481 u52 52),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4304,Z7675,(R u76 Z181 76)⟩,⟨(R Z964 u87 87),(R Z5229 u114 114),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u7 Z1986 7),(R (R Z5795 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),Z7013,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4582 u42 42),(R Z7844 u52 52),(R u65 Z415 65)⟩,⟨(R u88 (R Z1229 u87 87) 88),Z5371,(R u88 (R Z1229 u87 87) 88),(R u88 (R Z1229 u87 87) 88)⟩,⟨Z2207,(R Z6443 u52 52),Z2207,Z2207⟩,⟨Z3413,Z7208,Z3413,Z3413⟩⟩,⟨⟨Z621,Z4947,Z621,Z621⟩,⟨Z1464,(R Z5497 u114 114),Z1464,Z1464⟩,⟨Z2428,Z6794,Z2428,Z2428⟩,⟨Z3654,Z7337,Z3654,Z3654⟩⟩,⟨⟨(R Z783 u12 12),Z5089,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u36 Z1768 36),(R Z5632 u114 114),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2662,Z6887,Z2662,Z2662⟩,⟨Z3873,Z7539,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4116,Z7571,(R u65 Z22 65)⟩,⟨(R u65 Z840 65),Z5144,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1827 36),(R (R Z5724 u63 63) u127 127),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2764,(R Z6915 u52 52),Z2764,Z2764⟩⟩,⟨⟨Z295,Z4352,Z7782,Z295⟩,⟨(R Z1020 u92 92),(R Z5272 u42 42),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u36 Z2031 36),(R (R Z5837 u63 63) u127 127),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R Z3069 u127 127),Z7055,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4686 u114 114),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u28 Z1299 28),(R (R Z5411 u63 63) u127 127),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2242,Z6726,Z2242,Z2242⟩,⟨Z3471,Z7265,Z3471,Z3471⟩⟩,⟨⟨(R Z675 u46 46),Z4980,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u62 Z1519 62),Z5540,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u110 Z2481 110),Z6823,(R u110 Z2481 110),(R u110 Z2481 110)⟩,⟨Z3739,Z7396,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4176,Z7613,(R u1 Z39 1)⟩,⟨Z888,Z5176,Z888,Z888⟩,⟨Z1908,(R (R Z5755 u42 42) u114 114),Z1908,Z1908⟩,⟨Z2863,Z6940,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4418 u63 63) u127 127),(R Z7806 u52 52),(R u71 Z322 71)⟩,⟨(R Z1075 u87 87),(R (R Z5311 u63 63) u127 127),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2080,(R (R (R Z5861 u63 63) u114 114) u127 127),Z2080,Z2080⟩,⟨Z3318,Z7142,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z526 76),Z4906,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1379,Z5438,Z1379,Z1379⟩,⟨Z2313,Z6755,Z2313,Z2313⟩,⟨Z3521,Z7283,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z710 7),(R Z5019 u42 42),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1606,(R Z5566 u114 114),Z1606,Z1606⟩,⟨(R u121 Z2548 121),Z6859,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3784,(R Z7459 u52 52),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4252 u63 63) u127 127),Z7654,Z87⟩,⟨Z922,Z5206,Z922,Z922⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5776 u42 42) u114 114),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2925 u118 118) u128 128),Z6974,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z4546,Z7827,(R u88 (R u71 Z363 71) 88)⟩,⟨(R u7 Z1146 7),Z5336,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u110 Z2163 110),Z6077,(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨Z3372,Z7175,Z3372,Z3372⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z4931 u114 114),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u28 Z1407 28),(R Z5471 u42 42),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u126 (R u110 Z2388 110) 126),Z6776,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3606,Z7314,Z3606,Z3606⟩⟩,⟨⟨(R u71 Z748 71),Z5059,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),(R (R Z5607 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2645,Z6875,Z2645,Z2645⟩,⟨Z3837,Z7493,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4312 u63 63) u127 127),(R Z7683 u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z969 u87 87),Z5233,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u7 Z1993 7),(R Z5805 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7017,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4588 u42 42) u63 63) u127 127),(R Z7849 u52 52),(R u65 Z424 65)⟩,⟨(R u88 (R Z1233 u87 87) 88),(R (R Z5376 u42 42) u114 114),(R u88 (R Z1233 u87 87) 88),(R u88 (R Z1233 u87 87) 88)⟩,⟨Z2220,Z6569,Z2220,Z2220⟩,⟨Z3424,(R Z7213 u52 52),Z3424,Z3424⟩⟩,⟨⟨Z641,Z4952,Z641,Z641⟩,⟨Z1484,(R (R Z5505 u63 63) u127 127),Z1484,Z1484⟩,⟨Z2440,Z6801,Z2440,Z2440⟩,⟨Z3663,Z7366,Z3663,Z3663⟩⟩,⟨⟨(R u76 Z790 76),(R Z5096 u114 114),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1782,(R Z5638 u114 114),Z1782,Z1782⟩,⟨Z2697,Z6893,Z2697,Z2697⟩,⟨Z3877,Z7545,Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4052,Z7552,(R u1 Z11 1)⟩,⟨(R u76 Z797 76),Z5104,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1808,Z5648,Z1808,Z1808⟩,⟨(R Z2714 u114 114),Z6898,(R Z2714 u114 114),(R Z2714 u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4328,Z7771,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z984 28),Z5242,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u71 Z2010 71),Z5814,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3021 57),(R Z7025 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z436,(R (R Z4620 u63 63) u127 127),Z436,Z436⟩,⟨(R u121 Z1265 121),Z5383,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2225,(R Z6683 u52 52),Z2225,Z2225⟩,⟨Z3441,Z7223,Z3441,Z3441⟩⟩,⟨⟨Z650,(R Z4960 u114 114),Z650,Z650⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5515 u114 114),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2452 u127 127),Z6806,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3674,(R Z7375 u52 52),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4131,Z7599,(R u65 Z28 65)⟩,⟨(R u65 Z851 65),(R Z5149 u42 42),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u36 Z1839 36) u52 52),(R Z5741 u114 114),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R Z2771 u125 125),Z6924,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4367 u63 63) u127 127),(R Z7789 u52 52),(R u7 Z304 7)⟩,⟨Z1046,(R (R Z5284 u63 63) u127 127),Z1046,Z1046⟩,⟨Z2044,Z5843,Z2044,Z2044⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z7068,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u76 Z482 76),(R (R Z4708 u63 63) u127 127),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5418,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2271,Z6733,Z2271,Z2271⟩,⟨Z3491,Z7271,Z3491,Z3491⟩⟩,⟨⟨(R u110 Z682 110),Z4988,(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1574,(R Z5546 u42 42),Z1574,Z1574⟩,⟨(R u110 Z2493 110),Z6848,(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3759,Z7415,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4187 u63 63) u127 127),Z7619,(R u1 Z45 1)⟩,⟨Z901,(R (R Z5186 u63 63) u127 127),Z901,Z901⟩,⟨Z1921,(R Z5761 u42 42),Z1921,Z1921⟩,⟨(R (R Z2877 u87 87) u127 127),Z6951,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),Z4440,(R Z7813 u52 52),(R u71 Z331 71)⟩,⟨(R (R Z1098 u24 24) u54 54),Z5320,(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨(R u57 Z2100 57),(R (R Z5871 u63 63) u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3325,Z7152,Z3325,Z3325⟩⟩,⟨⟨Z545,Z4917,Z545,Z545⟩,⟨(R Z1389 u92 92),(R Z5458 u114 114),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u110 Z2325 110),Z6760,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3534,(R Z7288 u52 52),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5041 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,(R Z5575 u114 114),Z1659,Z1659⟩,⟨(R (R Z2581 u52 52) u54 54),Z6864,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3818,Z7468,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4264,(R Z7665 u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨Z941,Z5213,Z941,Z941⟩,⟨Z1963,(R Z5781 u42 42),Z1963,Z1963⟩,⟨(R u57 Z2942 57),Z7003,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R Z4564 u42 42),Z7834,(R u88 (R u71 Z368 71) 88)⟩,⟨(R u88 Z1221 88),Z5343,(R u88 Z1221 88),(R u88 Z1221 88)⟩,⟨Z2177,Z6271,Z2177,Z2177⟩,⟨Z3382,Z7189,Z3382,Z3382⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4938,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u28 (R Z1418 u12 12) 28),(R (R Z5480 u63 63) u127 127),(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨(R u110 Z2396 110),Z6785,(R u110 Z2396 110),(R u110 Z2396 110)⟩,⟨Z3613,Z7324,Z3613,Z3613⟩⟩,⟨⟨Z762,Z5075,Z762,Z762⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5615 u42 42),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2651,Z6880,Z2651,Z2651⟩,⟨Z3859,(R Z7499 u52 52),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4080,Z7557,(R u1 Z15 1)⟩,⟨(R u76 Z802 76),(R (R Z5114 u63 63) u127 127),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1816 u100 100),(R (R Z5652 u63 63) u127 127),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2718 u100 100) u114 114),Z6902,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩⟩,⟨⟨Z268,Z4336,Z7775,Z268⟩,⟨(R u88 Z1002 88),(R (R Z5246 u63 63) u127 127),(R u88 Z1002 88),(R u88 Z1002 88)⟩,⟨(R u71 Z2018 71),(R Z5826 u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3034 57),(R Z7032 u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z4644,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R u121 Z1274 121),Z5400,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2235,Z6715,Z2235,Z2235⟩,⟨Z3447,Z7232,Z3447,Z3447⟩⟩,⟨⟨Z654,(R Z4969 u42 42),Z654,Z654⟩,⟨(R u62 Z1507 62),Z5519,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2461,Z6813,Z2461,Z2461⟩,⟨Z3716,Z7385,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4150 u42 42),Z7604,(R u65 Z32 65)⟩,⟨Z859,(R Z5153 u42 42),Z859,Z859⟩,⟨Z1885,(R (R Z5746 u63 63) u127 127),Z1885,Z1885⟩,⟨(R Z2846 u63 63),Z6931,(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4382 u42 42),(R Z7794 u52 52),(R u7 Z314 7)⟩,⟨Z1054,(R (R Z5297 u63 63) u127 127),Z1054,Z1054⟩,⟨Z2059,(R (R Z5849 u63 63) u127 127),Z2059,Z2059⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7089,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z493,Z4724,Z493,Z493⟩,⟨Z1341,Z5424,Z1341,Z1341⟩,⟨(R u76 Z2278 76),Z6743,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3501,Z7275,Z3501,Z3501⟩⟩,⟨⟨Z689,Z5010,Z689,Z689⟩,⟨Z1585,(R Z5553 u114 114),Z1585,Z1585⟩,⟨Z2507,Z6852,Z2507,Z2507⟩,⟨Z3763,(R Z7421 u52 52),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4200,Z7623,(R u65 Z65 65)⟩,⟨Z911,Z5193,Z911,Z911⟩,⟨Z1925,(R (R Z5768 u42 42) u114 114),Z1925,Z1925⟩,⟨(R (R (R Z2902 u24 24) u54 54) u64 64),Z6956,(R (R (R Z2902 u24 24) u54 54) u64 64),(R (R (R Z2902 u24 24) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4467 u63 63) u127 127),Z7818,(R u7 Z336 7)⟩,⟨(R u88 Z1103 88),(R (R Z5326 u63 63) u127 127),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R u121 Z2119 121),Z6007,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3335,Z7162,Z3335,Z3335⟩⟩,⟨⟨(R u76 Z577 76),Z4921,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u28 Z1395 28),(R Z5464 u42 42),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2339,Z6764,Z2339,Z2339⟩,⟨Z3581,Z7294,Z3581,Z3581⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5046 u63 63) u114 114) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1692 65),Z5582,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z6868,Z2613,Z2613⟩,⟨Z3827,Z7476,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z141,Z4284,Z7672,Z141⟩,⟨Z947,Z5222,Z947,Z947⟩,⟨Z1977,(R Z5786 u42 42),Z1977,Z1977⟩,⟨(R u121 Z2955 121),(R Z7007 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4576 u42 42),(R Z7838 u52 52),(R u1 Z392 1)⟩,⟨(R u88 Z1226 88),Z5350,(R u88 Z1226 88),(R u88 Z1226 88)⟩,⟨Z2194,Z6425,Z2194,Z2194⟩,⟨Z3388,Z7196,Z3388,Z3388⟩⟩,⟨⟨Z611,Z4943,Z611,Z611⟩,⟨Z1450,Z5492,Z1450,Z1450⟩,⟨Z2406,(R Z6791 u52 52),Z2406,Z2406⟩,⟨Z3647,Z7329,Z3647,Z3647⟩⟩,⟨⟨(R Z780 u12 12),Z5086,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1763 u114 114),(R (R Z5624 u63 63) u127 127),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2659,Z6884,Z2659,Z2659⟩,⟨Z3863,Z7534,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4096,(R Z7562 u52 52),(R u65 Z19 65)⟩,⟨(R u1 Z814 1),(R (R Z5126 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1822 36),(R Z5715 u42 42),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2741 u54 54),Z6910,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨Z290,(R Z4347 u114 114),Z7779,Z290⟩,⟨(R u88 Z1009 88),(R Z5268 u42 42),(R u88 Z1009 88),(R u88 Z1009 88)⟩,⟨(R u71 Z2023 71),(R (R Z5834 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3058 121),Z7045,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4668,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1280 121),(R Z5406 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2239,Z6723,Z2239,Z2239⟩,⟨Z3458,Z7259,Z3458,Z3458⟩⟩,⟨⟨Z663,Z4976,Z663,Z663⟩,⟨(R u62 Z1515 62),Z5534,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6817,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3735,Z7392,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4168 u114 114),Z7608,(R u1 Z36 1)⟩,⟨Z879,(R (R Z5164 u63 63) u127 127),Z879,Z879⟩,⟨Z1897,(R (R Z5751 u63 63) u127 127),Z1897,Z1897⟩,⟨Z2852,Z6937,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z318 71),Z4412,Z7800,(R u71 Z318 71)⟩,⟨(R Z1072 u87 87),(R (R Z5306 u63 63) u127 127),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R Z2077 u100 100),(R Z5854 u114 114),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u62 Z3190 62),(R Z7105 u52 52),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z519,(R (R Z4732 u63 63) u127 127),Z519,Z519⟩,⟨(R u28 Z1350 28),(R Z5433 u42 42),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R Z2289 u100 100),Z6750,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3509,Z7280,Z3509,Z3509⟩⟩,⟨⟨(R Z699 u94 94),(R Z5016 u42 42),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1603 u87 87) u127 127),Z5562,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u57 Z2521 57),Z6856,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3780,Z7455,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4240,(R Z7628 u52 52),(R u65 Z69 65)⟩,⟨(R Z915 u114 114),Z5199,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5772 u42 42),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u88 Z2911 88),Z6965,(R u88 Z2911 88),(R u88 Z2911 88)⟩⟩,⟨⟨(R u7 Z343 7),Z4524,Z7823,(R u7 Z343 7)⟩,⟨(R u7 Z1141 7),Z5333,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),Z6047,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3353,(R Z7170 u52 52),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z585 76),Z4926,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u28 Z1401 28),(R Z5468 u42 42),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u126 (R u110 Z2382 110) 126),Z6772,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3586,Z7302,Z3586,Z3586⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5055 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),(R (R Z5586 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2642,(R Z6872 u52 52),Z2642,Z2642⟩,⟨Z3831,(R Z7484 u52 52),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4308,(R Z7676 u52 52),(R u76 Z184 76)⟩,⟨(R Z966 u87 87),Z5230,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u7 Z1987 7),Z5798,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),(R Z7014 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4584 u42 42),(R Z7846 u52 52),(R u65 Z418 65)⟩,⟨(R u88 (R Z1230 u87 87) 88),(R (R Z5372 u63 63) u127 127),(R u88 (R Z1230 u87 87) 88),(R u88 (R Z1230 u87 87) 88)⟩,⟨Z2210,Z6457,Z2210,Z2210⟩,⟨Z3415,Z7209,Z3415,Z3415⟩⟩,⟨⟨Z623,Z4948,Z623,Z623⟩,⟨Z1469,(R (R (R Z5498 u63 63) u114 114) u127 127),Z1469,Z1469⟩,⟨Z2432,Z6798,Z2432,Z2432⟩,⟨Z3656,(R Z7341 u52 52),Z3656,Z3656⟩⟩,⟨⟨(R Z784 u12 12),Z5091,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u36 Z1771 36),Z5634,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2663,Z6888,Z2663,Z2663⟩,⟨Z3874,Z7540,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4118 u63 63) u127 127),Z7572,(R u65 Z23 65)⟩,⟨(R u65 Z843 65),Z5145,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1829 36),Z5730,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6918,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z296,Z4356,Z7783,Z296⟩,⟨Z1023,(R Z5273 u42 42),Z1023,Z1023⟩,⟨Z2032,(R Z5838 u114 114),Z2032,Z2032⟩,⟨Z3071,Z7059,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z478 76),(R (R (R Z4692 u63 63) u114 114) u127 127),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 Z1300 28),(R (R Z5414 u63 63) u127 127),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u36 Z2247 36),Z6728,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3472,Z7266,Z3472,Z3472⟩⟩,⟨⟨(R Z676 u46 46),(R Z4981 u42 42),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u62 Z1520 62),(R (R Z5541 u63 63) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2485,Z6824,Z2485,Z2485⟩,⟨Z3754,(R Z7397 u52 52),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4180,Z7614,(R u1 Z40 1)⟩,⟨Z890,(R (R Z5177 u63 63) u127 127),Z890,Z890⟩,⟨Z1909,(R Z5757 u42 42),Z1909,Z1909⟩,⟨(R (R Z2873 u87 87) u127 127),Z6941,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4420 u63 63) u127 127),Z7808,(R u71 Z324 71)⟩,⟨Z1076,(R (R Z5312 u63 63) u127 127),Z1076,Z1076⟩,⟨(R Z2081 u100 100),(R (R (R Z5862 u63 63) u114 114) u127 127),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3319,(R Z7143 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z529 76),Z4907,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1381,Z5441,Z1381,Z1381⟩,⟨(R Z2316 u46 46),Z6756,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3522,Z7284,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5020 u42 42) u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u28 Z1612 28),Z5568,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u121 Z2550 121),Z6860,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3789,Z7461,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4255,Z7655,(R u7 (R u1 Z89 1) 7)⟩,⟨Z926,(R (R Z5207 u63 63) u127 127),Z926,Z926⟩,⟨Z1951,(R (R Z5777 u42 42) u114 114),Z1951,Z1951⟩,⟨(R u57 Z2938 57),Z6976,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4548,(R Z7828 u52 52),(R u71 Z364 71)⟩,⟨(R u7 Z1148 7),Z5338,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u110 Z2167 110),Z6087,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z3373,Z7179,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z594 76),Z4933,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u28 Z1409 28),(R (R (R Z5472 u42 42) u63 63) u127 127),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u126 (R u110 Z2390 110) 126),(R Z6777 u52 52),(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3608,Z7317,Z3608,Z3608⟩⟩,⟨⟨(R u71 Z749 71),Z5069,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1706,(R Z5608 u42 42),Z1706,Z1706⟩,⟨Z2646,(R Z6876 u52 52),Z2646,Z2646⟩,⟨Z3840,Z7494,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4316,(R Z7685 u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨Z970,(R (R Z5234 u63 63) u127 127),Z970,Z970⟩,⟨(R u7 Z1995 7),(R (R (R Z5806 u63 63) u114 114) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7020 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4608,(R Z7851 u52 52),(R u65 Z427 65)⟩,⟨Z1235,(R Z5377 u42 42),Z1235,Z1235⟩,⟨Z2221,Z6585,Z2221,Z2221⟩,⟨Z3425,Z7215,Z3425,Z3425⟩⟩,⟨⟨Z644,Z4953,Z644,Z644⟩,⟨Z1485,(R (R Z5507 u63 63) u127 127),Z1485,Z1485⟩,⟨(R Z2448 u127 127),Z6802,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3666,Z7367,Z3666,Z3666⟩⟩,⟨⟨(R u76 Z791 76),Z5098,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1791,(R Z5641 u114 114),Z1791,Z1791⟩,⟨Z2699,Z6894,Z2699,Z2699⟩,⟨Z3878,Z7546,Z3878,Z3878⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33335 ok33335)
