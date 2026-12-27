import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s39669 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490125) (lf 90117) (lf 90117)) (node (lf 2214846491) (lf 9150503878454858579992) (lf 2214846491) (lf 2214846491)) (node (lf 117111747289283) (lf 1117015860944126048) (lf 117111747289283) (lf 117111747289283)) (node (lf 8265145767599913156766) (lf 7453151215494289850380) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1155085) (lf 3375481) (lf 1155085) (lf 1155085)) (node (lf 11611185315) (lf 963856089278496796) (lf 11611185315) (lf 11611185315)) (node (lf 44535388872717) (lf 1130517865612050452) (lf 44535388872717) (lf 44535388872717)) (node (lf 127008828350631) (lf 972858890352525332) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1812127763) (lf 981879285827190828) (lf 1812127763) (lf 1812127763)) (node (lf 1062946280693907620) (lf 954865381221548084) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14430150867) (lf 1130507971483648042) (lf 14430150867) (lf 14430150867)) (node (lf 16712130775) (lf 7453340377673756033056) (lf 16712130775) (lf 16712130775))) (node (node (lf 5972959257) (lf 1117012562409111559) (lf 5972959257) (lf 5972959257)) (node (lf 34638576050203) (lf 8043735291414593568844) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287348761) (lf 5534653800828964536328) (lf 53332287348761) (lf 53332287348761)) (lf 3277079))) (node (node (node (lf 1335431) (lf 3277145) (lf 1335431) (lf 1335431)) (node (lf 14966579355) (lf 8486484142194890063896) (lf 14966579355) (lf 14966579355)) (node (lf 12027664488512300269574) (lf 1130500272620437512) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 123710025179297) (lf 1071941383104970764) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 918828891648401540) (lf 3383707) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879637129) (lf 981879282806980652) (lf 11879637129) (lf 11879637129)) (node (lf 936861435992506508) (lf 138004682424342) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 58830516477995) (lf 7969714098252183502870) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 29139004497941) (lf 117656804573236) (lf 29139004497941) (lf 29139004497941)) (node (lf 11745452199) (lf 963886874261880884) (lf 11745452199) (lf 11745452199)) (node (lf 12544308436063486623764) (lf 138004682637360) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056429) (lf 130852621975584) (lf 2056429) (lf 2056429))) (node (node (lf 32437673631771) (lf 136347495776263) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094124077) (lf 1117004865827848268) (lf 4094124077) (lf 4094124077)) (node (lf 16711885015) (lf 7969669054559328321544) (lf 16711885015) (lf 16711885015)) (lf 3211559))) (node (node (node (lf 9463472261) (lf 3391845) (lf 9463472261) (lf 9463472261)) (node (lf 10805829789) (lf 7895981168451274506268) (lf 10805829789) (lf 10805829789)) (node (lf 14027382921) (lf 1130485979237498892) (lf 14027382921) (lf 14027382921)) (node (lf 7181459491) (lf 5903633724897170210836) (lf 7181459491) (lf 7181459491))) (node (node (lf 1302663) (lf 918817891967762443) (lf 1302663) (lf 1302663)) (node (lf 90068884532267570048622602) (lf 8043699245025388494892) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972619) (lf 138004682457114) (lf 14966972619) (lf 14966972619)) (node (lf 24696914000) (lf 7453277321781414592534) (lf 24696914000) (lf 24696914000))) (node (node (lf 954846693886673028) (lf 136348502523956) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1466419) (lf 119853881704500) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 1103503967784779846) (lf 48934106488855) (lf 48934106488855)) (node (lf 3219847) (lf 8191327237512327004198) (lf 3219847) (lf 3219847))) (node (node (lf 102815008776339) (lf 7895981166252251250712) (lf 102815008776339) (lf 102815008776339)) (node (lf 12752126112) (lf 9150611997831264501844) (lf 12752126112) (lf 12752126112)) (node (lf 52232909905947) (lf 1071944681371467784) (lf 52232909905947) (lf 52232909905947)) (lf 3244337))) (node (node (node (lf 1237127) (lf 3457387) (lf 1237127) (lf 1237127)) (node (lf 2886000675) (lf 1116978477548339228) (lf 2886000675) (lf 2886000675)) (node (lf 58829979639883) (lf 1130525561656688652) (lf 58829979639883) (lf 58829979639883)) (node (lf 1099008066820260036) (lf 7969732111551181389844) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 5436088337) (lf 774704900767711243) (lf 5436088337) (lf 5436088337)) (node (lf 33538124898317) (lf 8265123224305089069100) (lf 33538124898317) (lf 33538124898317)) (node (lf 123709085573325) (lf 1130512369127571492) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023635) (lf 1071971070590451734) (lf 2023635) (lf 2023635))) (node (node (lf 18143619768341) (lf 1035944469373550603) (lf 18143619768341) (lf 18143619768341)) (node (lf 417831) (lf 9150539925943575281722) (lf 417831) (lf 417831)) (node (lf 118211661586583) (lf 1103503968455868496) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293449) (lf 8191327257303536304202) (lf 3293449) (lf 3293449))) (node (node (lf 18143888187405) (lf 1116976278525083672) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624729795) (lf 1117010363385987158) (lf 13624729795) (lf 13624729795)) (node (lf 53332690034775) (lf 7969903241739952013320) (lf 53332690034775) (lf 53332690034775)) (lf 3227973)))) (node (node (node (node (lf 548871) (lf 3342673) (lf 548871) (lf 548871)) (node (lf 2080595991) (lf 8412670144302153367576) (lf 2080595991) (lf 2080595991)) (node (lf 15369609413) (lf 138001997799494) (lf 15369609413) (lf 15369609413)) (node (lf 1004422578034032798) (lf 666609717644263436) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 81000833945388945089052676) (lf 3473785) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15369347237) (lf 9150566931048665137180) (lf 15369347237) (lf 15369347237)) (node (lf 1495239061920055308) (lf 1130491477466808342) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 135805189808295) (lf 5903651740395191353366) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10403094675) (lf 1026915279751708683) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 1026922976333217844) (lf 1433647) (lf 1433647)) (node (lf 14698602707) (lf 1130517867088445482) (lf 14698602707) (lf 14698602707)) (node (lf 8121032793) (lf 7969876233336327274528) (lf 8121032793) (lf 8121032793))) (node (node (lf 84122774184073) (lf 1026943867054456843) (lf 84122774184073) (lf 84122774184073)) (node (lf 11584834534455803985946) (lf 8043744298613848326220) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 66526426865689) (lf 5903624711100845686792) (lf 66526426865689) (lf 66526426865689)) (lf 3195163))) (node (node (node (lf 1597603) (lf 3473755) (lf 1597603) (lf 1597603)) (node (lf 8191210140627843104918) (lf 8486511163792654336024) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 98531217821735768159698950) (lf 1130517864806744072) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1013431976446263456) (lf 7969732107153134878732) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 253969) (lf 3506559) (lf 253969) (lf 253969)) (node (lf 96768164659336) (lf 94565113954348) (lf 96768164659336) (lf 96768164659336)) (node (lf 1695823) (lf 1130496975293464602) (lf 1695823) (lf 1695823)) (node (lf 1630361895557480490) (lf 6272631657866327261206) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 46732801122309) (lf 123151745187847) (lf 46732801122309) (lf 46732801122309)) (node (lf 16040452263) (lf 1035944469373550644) (lf 16040452263) (lf 16040452263)) (node (lf 119311307530437) (lf 1130522266477199422) (lf 119311307530437) (lf 119311307530437)) (node (lf 140754267570412) (lf 7010555471708161441828) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 50031738707987) (lf 702645108243398680) (lf 50031738707987) (lf 50031738707987)) (node (lf 4094009373) (lf 963886875604074580) (lf 4094009373) (lf 4094009373)) (node (lf 136904298930389) (lf 6051225685288554807304) (lf 136904298930389) (lf 136904298930389)) (lf 3326247))) (node (node (node (lf 11074117765) (lf 3539301) (lf 11074117765) (lf 11074117765)) (node (lf 10805813401) (lf 8486276978811053899804) (lf 10805813401) (lf 10805813401)) (node (lf 14564237449) (lf 1130494775330652172) (lf 14564237449) (lf 14564237449)) (node (lf 15504007363) (lf 675621314945531924) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695903) (lf 981868290710913048) (lf 1695903) (lf 1695903)) (node (lf 102816082649251) (lf 9150503889449974857772) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040845519) (lf 1130500274231050272) (lf 16040845519) (lf 16040845519)) (node (lf 958563) (lf 7453340372176197894166) (lf 958563) (lf 958563))) (node (node (lf 5838675991) (lf 1116994970222805003) (lf 5838675991) (lf 5838675991)) (node (lf 417827) (lf 123152416636980) (lf 417827) (lf 417827)) (node (lf 12617996333166656897046) (lf 138004682817606) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3285391) (lf 792726999885283370) (lf 3285391) (lf 3285391))) (node (node (lf 837756402579759250) (lf 8486276976612030644248) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 17181311136) (lf 8265123247394833252438) (lf 17181311136) (lf 17181311136)) (node (lf 1558297154224209946) (lf 8191102041038283653128) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3473717))) (node (node (node (lf 9739988966106397196292) (lf 3375473) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15235063971) (lf 9150422815860589019164) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385855918090) (lf 1130488178797658132) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1099008066820014244) (lf 7674611227969055965204) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 11879456909) (lf 1026906483658555403) (lf 11879456909) (lf 11879456909)) (node (lf 33538124849165) (lf 9150566939844758159404) (lf 33538124849165) (lf 33538124849165)) (node (lf 123709085556881) (lf 1130525563267301412) (lf 123709085556881) (lf 123709085556881)) (node (lf 1859795) (lf 1071978767171960854) (lf 1859795) (lf 1859795))) (node (node (lf 2214797335) (lf 1117009263874179083) (lf 2214797335) (lf 2214797335)) (node (lf 319511) (lf 8265123232001670463546) (lf 319511) (lf 319511)) (node (lf 135804116066455) (lf 130855843307600) (lf 135804116066455) (lf 135804116066455)) (node (lf 3244301) (lf 1071978771601145944) (lf 3244301) (lf 3244301))) (node (node (lf 10478020867438799962124) (lf 8043618169236979400728) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1613893) (lf 9150593986731289870426) (lf 1613893) (lf 1613893)) (node (lf 6510338079) (lf 972852293282758664) (lf 6510338079) (lf 6510338079)) (lf 3227975)))) (node (node (node (node (lf 548883) (lf 3473749) (lf 548883) (lf 548883)) (node (lf 6375596055) (lf 8043744270026546003992) (lf 6375596055) (lf 6375596055)) (node (lf 15369543813) (lf 1130480481410842632) (lf 15369543813) (lf 15369543813)) (node (lf 53332689952801) (lf 6124994649384040972300) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 112710479126669) (lf 3375485) (lf 112710479126669) (lf 112710479126669)) (node (lf 1368103) (lf 9150611967044938924060) (lf 1368103) (lf 1368103)) (node (lf 130305886871749) (lf 1130500273559961622) (lf 130305886871749) (lf 130305886871749)) (node (lf 1108012517094375590) (lf 7969687076654419230742) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 12013723795) (lf 1116987274648551468) (lf 12013723795) (lf 12013723795)) (node (lf 3154468903) (lf 954875276826345524) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 1130507971886301232) (lf 14698569875) (lf 14698569875)) (node (lf 1153058410315284696) (lf 7969903254934091546656) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 119307817394325) (lf 1117015861950873696) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015911276699) (lf 9150548943038434689100) (lf 105015911276699) (lf 105015911276699)) (node (lf 12691900407449987481624) (lf 5682272789415183171592) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3490077))) (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (node (lf 53328528777241) (lf 1026904285038542872) (lf 53328528777241) (lf 53328528777241)) (node (lf 15503843527) (lf 1130525561388253192) (lf 15503843527) (lf 15503843527)) (node (lf 1859683) (lf 765688909446594572) (lf 1859683) (lf 1859683))) (node (node (lf 385055) (lf 702645106632753163) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 8043618180232095678508) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 1130512368456482842) (lf 5302214727) (lf 5302214727)) (node (lf 130307430383788) (lf 1071946881334280214) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 117108525670547) (lf 125353386082356) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288702993) (lf 1008923970718318644) (lf 3288702993) (lf 3288702993)) (node (lf 1098997070630109380) (lf 1130512371275055172) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 25636356158) (lf 1071964474460110884) (lf 25636356158) (lf 25636356158))) (node (node (lf 85232590957988797898440714) (lf 8264843990133075312664) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 516127) (lf 981901274113589332) (lf 516127) (lf 516127)) (node (lf 136903762026649) (lf 7305604282303086018568) (lf 136903762026649) (lf 136903762026649)) (lf 3260715))) (node (node (node (lf 13221798021) (lf 3457383) (lf 13221798021) (lf 13221798021)) (node (lf 15100813469) (lf 918820090991247388) (lf 15100813469) (lf 15100813469)) (node (lf 114362498449544) (lf 1130507969470382092) (lf 114362498449544) (lf 114362498449544)) (node (lf 57731139264549) (lf 7969714097152671875092) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1140957193) (lf 1026904284635267079) (lf 1140957193) (lf 1140957193)) (node (lf 102266125508770) (lf 8412670155297269645356) (lf 102266125508770) (lf 102266125508770)) (node (lf 5436465229) (lf 1130514567882424352) (lf 5436465229) (lf 5436465229)) (node (lf 1666395640378834994) (lf 1071961174985654294) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 118208171548823) (lf 1035940071326973963) (lf 118208171548823) (lf 118208171548823)) (node (lf 3557187621) (lf 1117018059967332404) (lf 3557187621) (lf 3557187621)) (node (lf 119311441748167) (lf 1130522267282505802) (lf 119311441748167) (lf 119311441748167)) (node (lf 3416479) (lf 1071971073274806334) (lf 3416479) (lf 3416479))) (node (node (lf 981886983952621714) (lf 918817891967991832) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 5570601027) (lf 9150566962934502342742) (lf 5570601027) (lf 5570601027)) (node (lf 122610245066907) (lf 855758702970912776) (lf 122610245066907) (lf 122610245066907)) (lf 3359035))) (node (node (node (lf 1188963496839159814) (lf 3482023) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 15235113123) (lf 9150503880653881835548) (lf 15235113123) (lf 15235113123)) (node (lf 120410416439491) (lf 1130494775867523092) (lf 120410416439491) (lf 120410416439491)) (node (lf 57731273252903) (lf 7674638249566820237332) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14026940553) (lf 1116978478555529244) (lf 14026940553) (lf 14026940553)) (node (lf 11068316686594672459788) (lf 9150593961442522431532) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5839167571) (lf 1130507971215212582) (lf 5839167571) (lf 5839167571)) (node (lf 991349) (lf 1071944682579427354) (lf 991349) (lf 991349))) (node (node (lf 5972893719) (lf 1035945571099918422) (lf 5972893719) (lf 5972893719)) (node (lf 1396149972701069334) (lf 9150566947541339553850) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 9076770979996205891734) (lf 138003608305758) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3244303)) (node (node (lf 88521223397517) (lf 837753100688637976) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042021381) (lf 1035947768177016922) (lf 55531042021381) (lf 55531042021381)) (node (lf 105784551419033653416149022) (lf 5903624713299868942348) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162443)))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 1204357) (lf 1204357)) (node (lf 12819112095) (lf 963853890255241240) (lf 12819112095) (lf 12819112095)) (node (lf 125908377182341) (lf 1130491476527284232) (lf 125908377182341) (lf 125908377182341)) (node (lf 1585320401457250336) (lf 7969669056758351577100) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 112711552835717) (lf 3473789) (lf 112711552835717) (lf 112711552835717)) (node (lf 15503581351) (lf 837764092583641132) (lf 15503581351) (lf 15503581351)) (node (lf 114912724033677) (lf 1130517865746268182) (lf 114912724033677) (lf 114912724033677)) (node (lf 66527500755045) (lf 7010483406417541988374) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7748434236364146507923) (lf 112159246352436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702699) (lf 1026932871938015284) (lf 11879702699) (lf 11879702699)) (node (lf 48933972369429) (lf 1130514568956166192) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056379) (lf 1071971071261540384) (lf 2056379) (lf 2056379))) (node (node (lf 972861642219094152) (lf 1117018059967332363) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1126004372998078618) (lf 1008918473831350348) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 119311441764505) (lf 7010438362724686807048) (lf 119311441764505) (lf 119311441764505)) (lf 3244321))) (node (node (node (lf 2483134469) (lf 3473761) (lf 2483134469) (lf 2483134469)) (node (lf 10625756950164884652048) (lf 1116976278525526040) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14027382981) (lf 666609718516678668) (lf 14027382981) (lf 14027382981)) (node (lf 6778806307) (lf 972854492306014220) (lf 6778806307) (lf 6778806307))) (node (node (lf 1187975) (lf 83566373568523) (lf 1187975) (lf 1187975)) (node (lf 58827831877675) (lf 837764095804915756) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448519) (lf 1130522264061280282) (lf 14027448519) (lf 14027448519)) (node (lf 16040706222) (lf 1071947980845924374) (lf 16040706222) (lf 16040706222))) (node (node (lf 117108525670533) (lf 7113965575) (lf 117108525670533) (lf 117108525670533)) (node (lf 1450159) (lf 1117010363385823284) (lf 1450159) (lf 1450159)) (node (lf 1098997070629994644) (lf 138004682801220) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2105569) (lf 855775195645329446) (lf 2105569) (lf 2105569))) (node (node (lf 120407194837147) (lf 774702702281457688) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819243169) (lf 1008922871877861460) (lf 12819243169) (lf 12819243169)) (node (lf 16711884953) (lf 6125039683181291503624) (lf 16711884953) (lf 16711884953)) (lf 3522861))) (node (node (node (lf 188423) (lf 3309929) (lf 188423) (lf 188423)) (node (lf 8264866511433774596240) (lf 1008892084880834588) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1663051) (lf 936825696159399948) (lf 1663051) (lf 1663051)) (node (lf 13134604255219359170596) (lf 6493992585651732906004) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 2214731785) (lf 83571944275992) (lf 2214731785) (lf 2214731785)) (node (lf 33538393350187) (lf 8265105209906579554348) (lf 33538393350187) (lf 33538393350187)) (node (lf 5436448785) (lf 130852622082080) (lf 5436448785) (lf 5436448785)) (node (lf 2007251) (lf 8191246163922941165590) (lf 2007251) (lf 2007251))) (node (node (lf 963853893275631750) (lf 963886877550231636) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3557072917) (lf 8043699252721969889338) (lf 3557072917) (lf 3557072917)) (node (lf 135804250415303) (lf 138002266128458) (lf 135804250415303) (lf 135804250415303)) (node (lf 3178761) (lf 8191327255104513048646) (lf 3178761) (lf 3178761))) (node (node (lf 33537319477275) (lf 1008889885857579032) (lf 33537319477275) (lf 33537319477275)) (node (lf 13356277955) (lf 9150593984532266614870) (lf 13356277955) (lf 13356277955)) (node (lf 1126021967331803290) (lf 8191246156226359771144) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3350935))) (node (node (node (lf 106507) (lf 3473779) (lf 106507) (lf 106507)) (node (lf 55528357404677) (lf 8412670146501176623132) (lf 55528357404677) (lf 55528357404677)) (node (lf 119860593516738) (lf 1130511268542185492) (lf 119860593516738) (lf 119860593516738)) (node (lf 1612345848116068390) (lf 891794097059708948) (lf 1612345848116068390) (lf 1612345848116068390))) (node (node (lf 7674638256168252833928) (lf 918828887084204043) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 130303739125901) (lf 1035922479409578028) (lf 130303739125901) (lf 130303739125901)) (node (lf 6107619411) (lf 1130522264866586662) (lf 6107619411) (lf 6107619411)) (node (lf 2040053) (lf 972862188887408666) (lf 2040053) (lf 2040053))) (node (node (lf 48929945329673) (lf 1117010363385823243) (lf 48929945329673) (lf 48929945329673)) (node (lf 8120606745) (lf 9150611983537613340730) (lf 8120606745) (lf 8120606745)) (node (lf 53332287348821) (lf 15972868200) (lf 53332287348821) (lf 53332287348821)) (lf 3195157)) (node (node (lf 87971467575436) (lf 8043699234030272217112) (lf 87971467575436) (lf 87971467575436)) (node (lf 11953940565911115702276) (lf 1026943867457142880) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 123710025162911) (lf 6493920523659648335884) (lf 123710025162911) (lf 123710025162911)) (lf 3375437))))) (node (node (node (node (node (lf 155653) (lf 3539277) (lf 155653) (lf 155653)) (node (lf 2214846487) (lf 7896161310237346398232) (lf 2214846487) (lf 2214846487)) (node (lf 125907840311491) (lf 9150621013826612281444) (lf 125907840311491) (lf 125907840311491)) (node (lf 1008928926708973726) (lf 7674512144379207122956) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 42334217707533) (lf 3408249) (lf 42334217707533) (lf 42334217707533)) (node (lf 15369281699) (lf 9150548916650155622428) (lf 15369281699) (lf 15369281699)) (node (lf 1495239061920104516) (lf 134700107366420) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 135805726941383) (lf 1071975468502810644) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 3422773267) (lf 981879282806915083) (lf 3422773267) (lf 3422773267)) (node (lf 1062946280693907596) (lf 963872580610506804) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698586323) (lf 1130511270018580522) (lf 14698586323) (lf 14698586323)) (node (lf 16577781975) (lf 7674701306558673305632) (lf 16577781975) (lf 16577781975))) (node (node (lf 5972893705) (lf 1117012563415990362) (lf 5972893705) (lf 5972893705)) (node (lf 32439015923739) (lf 8265096220299510841420) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426882073) (lf 630578721601978376) (lf 66526426882073) (lf 66526426882073)) (lf 3375385))) (node (node (node (lf 1597575) (lf 3359067) (lf 1597575) (lf 1597575)) (node (lf 12819095703) (lf 981868288764755992) (lf 12819095703) (lf 12819095703)) (node (lf 12027736546106338197510) (lf 1130507969201946632) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 123710025113761) (lf 1071944681639903244) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 918828892453732493) (lf 3408255) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879620745) (lf 1008900880973856812) (lf 11879620745) (lf 11879620745)) (node (lf 1062963875027697804) (lf 1130491477735243802) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 199018786078794) (lf 8191075027137100775446) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 46731190542357) (lf 117653515960331) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226795) (lf 981901273039798324) (lf 12819226795) (lf 12819226795)) (node (lf 102762974708232082422267924) (lf 1130512370872401982) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2105589) (lf 7674611236765148987428) (lf 2105589) (lf 2105589))) (node (node (lf 50029725442067) (lf 136348502524010) (lf 50029725442067) (lf 50029725442067)) (node (lf 4094124061) (lf 8043744303011894837332) (lf 4094124061) (lf 4094124061)) (node (lf 14564384921) (lf 8191029983444245594120) (lf 14564384921) (lf 14564384921)) (lf 3227943))) (node (node (node (lf 10000343173) (lf 3424613) (lf 10000343173) (lf 10000343173)) (node (lf 10805829785) (lf 8043555121041219354652) (lf 10805829785) (lf 10805829785)) (node (lf 14564253833) (lf 1130488178260787212) (lf 14564253833) (lf 14564253833)) (node (lf 15504023779) (lf 6493929535256949604372) (lf 15504023779) (lf 15504023779))) (node (node (lf 1433735) (lf 954846689523597323) (lf 1433735) (lf 1433735)) (node (lf 90068884532267569981440010) (lf 8265060173910305767468) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714443) (lf 1130493677161185312) (lf 16040714443) (lf 16040714443)) (node (lf 24696913968) (lf 7969786155846221561878) (lf 24696913968) (lf 24696913968))) (node (node (lf 954848892909928580) (lf 136347495333899) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 434227) (lf 1117012562409111604) (lf 434227) (lf 434227)) (node (lf 52232641470535) (lf 1130525565549002822) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227907) (lf 1071978768245702694) (lf 3227907) (lf 3227907))) (node (node (lf 120407194820755) (lf 8043555118842196099096) (lf 120407194820755) (lf 120407194820755)) (node (lf 17181425840) (lf 1035944469642133588) (lf 17181425840) (lf 17181425840)) (node (lf 52232909840411) (lf 7674584199774221926408) (lf 52232909840411) (lf 52232909840411)) (lf 3260721))) (node (node (node (lf 1368199) (lf 3506539) (lf 1368199) (lf 1368199)) (node (lf 11208532131) (lf 8264979100320919928860) (lf 11208532131) (lf 11208532131)) (node (lf 58829979607107) (lf 134699570495500) (lf 58829979607107) (lf 58829979607107)) (node (lf 1099008066820260004) (lf 6494019607249497178132) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 5436219409) (lf 918820090991050759) (lf 5436219409) (lf 5436219409)) (node (lf 33538393350181) (lf 8412697176895033917484) (lf 33538393350181) (lf 33538393350181)) (node (lf 15101206735) (lf 1130514568150859812) (lf 15101206735) (lf 15101206735)) (node (lf 2023603) (lf 8191327228716233981974) (lf 2023603) (lf 2023603))) (node (node (lf 13745439023113) (lf 116557293109332) (lf 13745439023113) (lf 13745439023113)) (node (lf 417815) (lf 8043744288718243676218) (lf 417815) (lf 417815)) (node (lf 135804653068487) (lf 1130525566220091472) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326217) (lf 1071975472529342544) (lf 3326217) (lf 3326217))) (node (node (lf 33537319477269) (lf 7527109335172172431384) (lf 33537319477269) (lf 33537319477269)) (node (lf 14161633475) (lf 8412724223781565628506) (lf 14161633475) (lf 14161633475)) (node (lf 6510338139) (lf 1071967771115995144) (lf 6510338139) (lf 6510338139)) (lf 3342661)))) (node (node (node (node (lf 286731) (lf 3375445) (lf 286731) (lf 286731)) (node (lf 4228112411) (lf 8486457120597125791768) (lf 4228112411) (lf 4228112411)) (node (lf 13758931077) (lf 138002266234954) (lf 13758931077) (lf 13758931077)) (node (lf 1843297) (lf 1071938084570038284) (lf 1843297) (lf 1843297))) (node (node (lf 81000834017446539126980612) (lf 3506553) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15369281669) (lf 1008892085552283676) (lf 15369281669) (lf 15369281669)) (node (lf 114912724082885) (lf 1130493676490096662) (lf 114912724082885) (lf 114912724082885)) (node (lf 1108016365720846534) (lf 7010456384819777716246) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 12013707411) (lf 1035922479140667403) (lf 12013707411) (lf 12013707411)) (node (lf 3288719403) (lf 1035930175722176564) (lf 3288719403) (lf 3288719403)) (node (lf 14430134467) (lf 1130522265135022122) (lf 14430134467) (lf 14430134467)) (node (lf 1693419988130267224) (lf 8191237162221244547104) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 119307280507029) (lf 1035951068658057312) (lf 119307280507029) (lf 119307280507029)) (node (lf 11584825526706189451290) (lf 8265105227498765598796) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 66526963769369) (lf 7305577260705321746440) (lf 66526963769369) (lf 66526963769369)) (lf 3244315))) (node (node (node (lf 873787397950718084) (lf 3490139) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1318945) (lf 1008889886529028120) (lf 1318945) (lf 1318945)) (node (lf 14430036163) (lf 1130522262853320712) (lf 14430036163) (lf 14430036163)) (node (lf 1153045214564909216) (lf 8191093036038052151308) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 385041) (lf 3539327) (lf 385041) (lf 385041)) (node (lf 11141415048) (lf 1116987273641361452) (lf 11141415048) (lf 11141415048)) (node (lf 5436465227) (lf 1130500273828397082) (lf 5436465227) (lf 5436465227)) (node (lf 15906676941) (lf 6493992586751244533782) (lf 15906676941) (lf 15906676941))) (node (node (lf 83418980732527781374738436) (lf 123154362794036) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040583343) (lf 116555346772020) (lf 16040583343) (lf 16040583343)) (node (lf 119311307530389) (lf 1130525565012131902) (lf 119311307530389) (lf 119311307530389)) (node (lf 3129438) (lf 7674638258362913259556) (lf 3129438) (lf 3129438))) (node (node (lf 85231410240267290920763402) (lf 7822122132363240767512) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 9150548947436481200212) (lf 1564735) (lf 1564735)) (node (lf 123709622493337) (lf 6125012661583527231496) (lf 123709622493337) (lf 123709622493337)) (lf 3162411))) (node (node (node (lf 13221601413) (lf 3359079) (lf 13221601413) (lf 13221601413)) (node (lf 123705863938201) (lf 774704904928591900) (lf 123705863938201) (lf 123705863938201)) (node (lf 14564335753) (lf 1130496974353940492) (lf 14564335753) (lf 14564335753)) (node (lf 15504007331) (lf 7969687075554907602964) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695919) (lf 981868287690473483) (lf 1695919) (lf 1695919)) (node (lf 837765199746654370) (lf 7896161321232462676012) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 8781650092566125297862) (lf 1130507970812559392) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 811091) (lf 7674701301061115166742) (lf 811091) (lf 811091))) (node (node (lf 5838659603) (lf 954875276826345483) (lf 5838659603) (lf 5838659603)) (node (lf 12550824099) (lf 1117015860944044084) (lf 12550824099) (lf 12550824099)) (node (lf 12617969311018801217558) (lf 1103496271471706186) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3318163) (lf 1071961176327831594) (lf 3318163) (lf 3318163))) (node (node (lf 981871590655615122) (lf 774702705905336344) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1597507) (lf 8412697199984778100822) (lf 1597507) (lf 1597507)) (node (lf 1558295504352788506) (lf 1071947979906400264) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3522869))) (node (node (node (lf 9739988966106397196292) (lf 3408241) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11476983971) (lf 8043699236229295472668) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385788735498) (lf 1103469879568367636) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1892455) (lf 7969759133148945661972) (lf 1892455) (lf 1892455))) (node (node (lf 14026940557) (lf 1035913683047514123) (lf 14026940557) (lf 14026940557)) (node (lf 11068262641749675245580) (lf 8412724198492798189612) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 15101206673) (lf 138004682539044) (lf 15101206673) (lf 15101206673)) (node (lf 1859763) (lf 130851950886934) (lf 1859763) (lf 1859763))) (node (node (lf 48930482233367) (lf 981902375571374166) (lf 48930482233367) (lf 48930482233367)) (node (lf 4228276263) (lf 8412697184591615311930) (lf 4228276263) (lf 4228276263)) (node (lf 9076798002144061571270) (lf 134706148016208) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326221) (lf 130856380072024) (lf 3326221) (lf 3326221))) (node (node (lf 10478020865789331144716) (lf 8264979098121896673304) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 46734412128323) (lf 8486529214475047567450) (lf 46734412128323) (lf 46734412128323)) (node (lf 6376087639) (lf 130851011362824) (lf 6376087639) (lf 6376087639)) (lf 3260743)))) (node (node (node (node (lf 548899) (lf 3490133) (lf 548899) (lf 548899)) (node (lf 6375858207) (lf 8265105198911463276568) (lf 6375858207) (lf 6375858207)) (node (lf 125908377247941) (lf 1130484879457419272) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332287299617) (lf 6272568601973985820684) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 112711552868493) (lf 3391869) (lf 112711552868493) (lf 112711552868493)) (node (lf 10847144907794593103878) (lf 1035913683316555804) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713566560397) (lf 1130507970141470742) (lf 112713566560397) (lf 112713566560397)) (node (lf 1108016365720617126) (lf 693636812966674454) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 14161207443) (lf 1116987273641295883) (lf 14161207443) (lf 14161207443)) (node (lf 4228243499) (lf 963882476215304244) (lf 4228243499) (lf 4228243499)) (node (lf 8043744303020015894674) (lf 1103490772168654896) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905708437720) (lf 8191264183819008819232) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 720660063086346376) (lf 1117015860944044043) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015911211163) (lf 8265123241897275113548) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709622509781) (lf 5903633718300100444168) (lf 123709622509781) (lf 123709622509781)) (lf 3522845))) (node (node (node (lf 2483101701) (lf 3375457) (lf 2483101701) (lf 2483101701)) (node (lf 53328528777233) (lf 9150611964845915668504) (lf 53328528777233) (lf 53328528777233)) (node (lf 15503909063) (lf 134699302060040) (lf 15503909063) (lf 15503909063)) (node (lf 6913040483) (lf 7010555458514021908492) (lf 6913040483) (lf 6913040483))) (node (node (lf 647199) (lf 774702701744422923) (lf 647199) (lf 647199)) (node (lf 32438747504683) (lf 8264979109117012951084) (lf 32438747504683) (lf 32438747504683)) (node (lf 6375989323) (lf 1130514567479771162) (lf 6375989323) (lf 6375989323)) (node (lf 16040902862) (lf 7674593214670058078230) (lf 16040902862) (lf 16040902862))) (node (node (lf 86321931657349) (lf 125351036878859) (lf 86321931657349) (lf 86321931657349)) (node (lf 1369121227842879504) (lf 1026938369496236084) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1098997070630109332) (lf 1130514570298343492) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 25636356158) (lf 8191291207615796346916) (lf 25636356158) (lf 25636356158))) (node (node (lf 85232590957989897410068490) (lf 8412417942723020161048) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819325103) (lf 9150566961834990714964) (lf 12819325103) (lf 12819325103)) (node (lf 16711950553) (lf 7453178234893030866952) (lf 16711950553) (lf 16711950553)) (lf 3375405))) (node (node (node (lf 7231862348606289805445) (lf 3178857) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10805780625) (lf 954848888547082268) (lf 10805780625) (lf 10805780625)) (node (lf 118760544960648) (lf 1130511268005314572) (lf 118760544960648) (lf 118760544960648)) (node (lf 55531981545509) (lf 8191075026037589147668) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 2214731789) (lf 1026904286984699928) (lf 2214731789) (lf 2214731789)) (node (lf 102266259726498) (lf 954857686116761644) (lf 102266259726498) (lf 102266259726498)) (node (lf 6510223439) (lf 1130517866417356832) (lf 6510223439) (lf 6510223439)) (node (lf 2023669) (lf 8191237156723686408214) (lf 2023669) (lf 2023669))) (node (node (lf 118208171532435) (lf 112157300195339) (lf 118208171532435) (lf 118208171532435)) (node (lf 3557187605) (lf 126450951569460) (lf 3557187605) (lf 3557187605)) (node (lf 122610110881991) (lf 1103503968053215306) (lf 122610110881991) (lf 122610110881991)) (node (lf 3449251) (lf 8191291225207982391364) (lf 3449251) (lf 3449251))) (node (node (lf 1286173) (lf 954846689523826712) (lf 1286173) (lf 1286173)) (node (lf 6644342851) (lf 8412724221582542372950) (lf 6644342851) (lf 6644342851)) (node (lf 122610245001371) (lf 1071961174046130184) (lf 122610245001371) (lf 122610245001371)) (lf 3391803))) (node (node (node (lf 1122437) (lf 3359091) (lf 1122437) (lf 1122437)) (node (lf 8338730055520019054755) (lf 7896161312436369653788) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113263389532354) (lf 1130496974890811412) (lf 113263389532354) (lf 113263389532354)) (node (lf 56631493189671) (lf 7969786154746709934100) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 11879587985) (lf 1116978477548142603) (lf 11879587985) (lf 11879587985)) (node (lf 97318390292645) (lf 8486529189186280128556) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107603027) (lf 1130512369261789222) (lf 6107603027) (lf 6107603027)) (node (lf 958565) (lf 7674593216869081333786) (lf 958565) (lf 958565))) (node (node (lf 18143619751945) (lf 1035945568885194763) (lf 18143619751945) (lf 18143619751945)) (node (lf 434201) (lf 9150593969139103825978) (lf 434201) (lf 434201)) (node (lf 9076798002144061472918) (lf 130856782831710) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3260687)) (node (node (lf 86322065875085) (lf 9150422813661565763608) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953940565911115702338) (lf 9150621008329054142554) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 123710025195735) (lf 6051198665889813790732) (lf 123710025195735) (lf 123710025195735)) (lf 3195211)))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 1335429) (lf 1335429)) (node (lf 14966595743) (lf 9150548914451132366872) (lf 14966595743) (lf 14966595743)) (node (lf 8412670172895966150788) (lf 1130493675550572552) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 12986944728738332016672) (lf 675616916899020812) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 112711552966797) (lf 3506557) (lf 112711552966797) (lf 112711552966797)) (node (lf 1035923583015338118) (lf 918828887084269612) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306155323533) (lf 1130522263792844822) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121032807) (lf 7305631311597431685142) (lf 8121032807) (lf 8121032807))) (node (node (lf 1220629) (lf 112155286732811) (lf 1220629) (lf 1220629)) (node (lf 11879702695) (lf 1035940071326974004) (lf 11879702695) (lf 11879702695)) (node (lf 46734814781461) (lf 1103496269726875696) (lf 46734814781461) (lf 46734814781461)) (node (lf 958525) (lf 8191327234213792120864) (lf 958525) (lf 958525))) (node (node (lf 972865490711134344) (lf 126450951569419) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1126004372998013082) (lf 9150593979034708475980) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101272279) (lf 7231799291609604079624) (lf 15101272279) (lf 15101272279)) (lf 3277089))) (node (node (node (lf 4630618117) (lf 3490145) (lf 4630618117) (lf 4630618117)) (node (lf 10625756950164884619280) (lf 774704901304713244) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14564253893) (lf 1103463281961631756) (lf 14564253893) (lf 14564253893)) (node (lf 7181492323) (lf 1071975467965939724) (lf 7181492323) (lf 7181492323))) (node (node (lf 1302673) (lf 837753097467133959) (lf 1302673) (lf 1302673)) (node (lf 58827831894059) (lf 9150422824656682041388) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966989007) (lf 1103503964831989786) (lf 14966989007) (lf 14966989007)) (node (lf 131407076245678) (lf 6494019608349008805910) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 702645114753925252) (lf 9060565044) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1450157) (lf 1008926169741606964) (lf 1450157) (lf 1450157)) (node (lf 1761367) (lf 1130514570432561222) (lf 1761367) (lf 1761367)) (node (lf 3162371) (lf 1071961176059396134) (lf 3162371) (lf 3162371))) (node (node (lf 102814874558611) (lf 6862963498122637312024) (lf 102814874558611) (lf 102814874558611)) (node (lf 17248542897) (lf 9150593983432754987092) (lf 17248542897) (lf 17248542897)) (node (lf 9150593986187843240088) (lf 7010483398720960593928) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3408175))) (node (node (node (lf 319495) (lf 3359083) (lf 319495) (lf 319495)) (node (lf 1335331) (lf 1026906483658752028) (lf 1335331) (lf 1335331)) (node (lf 50033081294923) (lf 1103496267310956556) (lf 50033081294923) (lf 50033081294923)) (node (lf 13134604253569890156580) (lf 7231862348601457147924) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 3288473609) (lf 83569997447179) (lf 3288473609) (lf 3288473609)) (node (lf 26941055131661) (lf 8412679162496524402732) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510223377) (lf 138004682506272) (lf 6510223377) (lf 6510223377)) (node (lf 2007219) (lf 891795196571336726) (lf 2007219) (lf 2007219))) (node (node (lf 963857191877664902) (lf 1008922873824018516) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 33538661720085) (lf 918836585679126586) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441649815) (lf 138004682850378) (lf 119311441649815) (lf 119311441649815)) (node (lf 3211529) (lf 1071978770393186374) (lf 3211529) (lf 3211529))) (node (node (lf 15944730714125) (lf 1026904284635496472) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624713411) (lf 1026938369899003990) (lf 13624713411) (lf 13624713411)) (node (lf 1126020317460381850) (lf 891787499989942280) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3547567))) (node (node (node (lf 221195) (lf 3506547) (lf 221195) (lf 221195)) (node (lf 55528894275589) (lf 954848890023739420) (lf 55528894275589) (lf 55528894275589)) (node (lf 1679437) (lf 1130512368053829652) (lf 1679437) (lf 1679437)) (node (lf 1612345298024710182) (lf 7969930269934786052116) (lf 1612345298024710182) (lf 1612345298024710182))) (node (node (lf 1204243) (lf 954857684640038923) (lf 1204243) (lf 1204243)) (node (lf 97318390243469) (lf 9150620983040286703660) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839151171) (lf 1130525563401519142) (lf 5839151171) (lf 5839151171)) (node (lf 2007269) (lf 7010510433512864399392) (lf 2007269) (lf 2007269))) (node (node (lf 5972893717) (lf 1008926169741606923) (lf 5972893717) (lf 5972893717)) (node (lf 171531867422744) (lf 1035930175990972474) (lf 171531867422744) (lf 171531867422744)) (node (lf 66526426882133) (lf 16443621480) (lf 66526426882133) (lf 66526426882133)) (lf 3227925)) (node (node (lf 86321998758028) (lf 8265060162915189489688) (lf 86321998758028) (lf 86321998758028)) (node (lf 13758931139) (lf 9150612004428334268512) (lf 13758931139) (lf 13758931139)) (node (lf 122610245099727) (lf 7010429357724455305228) (lf 122610245099727) (lf 122610245099727)) (lf 3391821))))) (node (node (node (node (node (lf 286725) (lf 3178833) (lf 286725) (lf 286725)) (node (lf 4228128799) (lf 8043735262827291246616) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182403) (lf 1117018059967381604) (lf 125908377182403) (lf 125908377182403)) (node (lf 1008928926708908190) (lf 7969660049559096819724) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 42334217805837) (lf 3424633) (lf 42334217805837) (lf 42334217805837)) (node (lf 125905692565667) (lf 8412697168098940895260) (lf 125905692565667) (lf 125905692565667)) (node (lf 1495239061920104460) (lf 138004682407956) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 135805726941351) (lf 1071978767037743124) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 5570256915) (lf 1008900883591462956) (lf 5570256915) (lf 5570256915)) (node (lf 1062944631225090188) (lf 981886979388424244) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14295916739) (lf 1130512369530224682) (lf 14295916739) (lf 14295916739)) (node (lf 136356019618006) (lf 1071961175656742944) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 84628054144109948558278664) (lf 1117012562409111563) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 11584834534455804051498) (lf 954875278302806092) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 66526963769429) (lf 5534689829625983565832) (lf 66526963769429) (lf 66526963769429)) (lf 3522841))) (node (node (node (lf 1335443) (lf 3391835) (lf 1335443) (lf 1335443)) (node (lf 14966579351) (lf 9150566928849641881624) (lf 14966579351) (lf 14966579351)) (node (lf 12027736550504384708614) (lf 1130514566271811592) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 123709622460577) (lf 7010501415318493364236) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 918828892453707908) (lf 3441023) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 96768164659336) (lf 1026915279751774252) (lf 96768164659336) (lf 96768164659336)) (node (lf 1062962225558880396) (lf 1130493676758532122) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 199018786078762) (lf 720658410730946582) (lf 199018786078762) (lf 199018786078762))) (node (node (lf 46732801155093) (lf 119855827861556) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452267) (lf 1008922871206674484) (lf 16040452267) (lf 16040452267)) (node (lf 12544308434414017740820) (lf 1130514569895690302) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2105581) (lf 7969759141945038684196) (lf 2105581) (lf 2105581))) (node (node (lf 50031738724379) (lf 136347495776267) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094074925) (lf 8265105231896812109908) (lf 4094074925) (lf 4094074925)) (node (lf 136903762043033) (lf 675614717875765256) (lf 136903762043033) (lf 136903762043033)) (lf 3260711))) (node (node (node (lf 13221568645) (lf 3457381) (lf 13221568645) (lf 13221568645)) (node (lf 15100813471) (lf 8264916049926136627228) (lf 15100813471) (lf 15100813471)) (node (lf 14564335813) (lf 1130491476795719692) (lf 14564335813) (lf 14564335813)) (node (lf 15369789635) (lf 7674521155976508391444) (lf 15369789635) (lf 15369789635))) (node (node (lf 1695879) (lf 963853888912556039) (lf 1695879) (lf 1695879)) (node (lf 102816082665643) (lf 8486421102795223040044) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972615) (lf 1130494776672829472) (lf 14966972615) (lf 14966972615)) (node (lf 24696717360) (lf 792716004769005590) (lf 24696717360) (lf 24696717360))) (node (node (lf 954848893111279748) (lf 102263641948218) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 3959857203) (lf 1026943867054456884) (lf 3959857203) (lf 3959857203)) (node (lf 47834326425623) (lf 134703462809670) (lf 47834326425623) (lf 47834326425623)) (node (lf 3252619) (lf 130853024628774) (lf 3252619) (lf 3252619))) (node (node (lf 120409073901723) (lf 8264916047727113371672) (lf 120409073901723) (lf 120409073901723)) (node (lf 17181425824) (lf 9150621005030519259220) (lf 17181425824) (lf 17181425824)) (node (lf 1558297154224275530) (lf 1071946880394756104) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3391797))) (node (node (node (lf 1630343) (lf 3539307) (lf 1630343) (lf 1630343)) (node (lf 11476967587) (lf 8412553052910864777244) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 138004682342412) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1099004218327990436) (lf 7231889370199221420052) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 9731940489) (lf 918820090991050763) (lf 9731940489) (lf 9731940489)) (node (lf 26941055082509) (lf 8486484153190006341676) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206733) (lf 1130517866685792292) (lf 15101206733) (lf 15101206733)) (node (lf 2056419) (lf 972859989864153110) (lf 2056419) (lf 2056419))) (node (node (lf 1677910037) (lf 116555346771979) (lf 1677910037) (lf 1677910037)) (node (lf 516135) (lf 8265105217603160948794) (lf 516135) (lf 516135)) (node (lf 122609976533143) (lf 134704133898320) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178765) (lf 1071978771064275024) (lf 3178765) (lf 3178765))) (node (node (lf 10477894764999764770828) (lf 7822257240352062128152) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15235375299) (lf 8486511200076538052698) (lf 15235375299) (lf 15235375299)) (node (lf 6510338135) (lf 1071971069650927624) (lf 6510338135) (lf 6510338135)) (lf 3162439)))) (node (node (node (node (lf 548875) (lf 3391829) (lf 548875) (lf 548875)) (node (lf 6375596059) (lf 954846691000483864) (lf 6375596059) (lf 6375596059)) (node (lf 15369674949) (lf 138002668888144) (lf 15369674949) (lf 15369674949)) (node (lf 53332690018385) (lf 5903633720499123699724) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 95117487743109) (lf 3187075) (lf 95117487743109) (lf 95117487743109)) (node (lf 125905692565637) (lf 9150593952646429409308) (lf 125905692565637) (lf 125905692565637)) (node (lf 130306155323595) (lf 1130494776001740822) (lf 130306155323595) (lf 130306155323595)) (node (lf 1108016365720846502) (lf 7305604289999667413014) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 14161191059) (lf 94567060553772) (lf 14161191059) (lf 14161191059)) (node (lf 3288719399) (lf 102261695397940) (lf 3288719399) (lf 3288719399)) (node (lf 14430134419) (lf 1130525563669954602) (lf 14430134419) (lf 14430134419)) (node (lf 1153058410315284696) (lf 7453376406470775062560) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 88520954929289) (lf 1035951066443415563) (lf 88520954929289) (lf 88520954929289)) (node (lf 11584834533905444192282) (lf 8412679180088710447180) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 12691792317210438565912) (lf 7969660047360073564168) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3277083))) (node (node (node (lf 1089541) (lf 3539291) (lf 1089541) (lf 1089541)) (node (lf 53328528793629) (lf 9150593950447406153752) (lf 53328528793629) (lf 53328528793629)) (node (lf 15503777987) (lf 999873891919446024) (lf 15503777987) (lf 15503777987)) (node (lf 1153045214564843680) (lf 738667311682322444) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 647185) (lf 126452897726475) (lf 647185) (lf 647185)) (node (lf 11812520072) (lf 7822257251347178405932) (lf 11812520072) (lf 11812520072)) (node (lf 5436465223) (lf 1130507970409906202) (lf 5436465223) (lf 5436465223)) (node (lf 15906676909) (lf 7969732112650693017622) (lf 15906676909) (lf 15906676909))) (node (node (lf 86321931657363) (lf 123151745187851) (lf 86321931657363) (lf 86321931657363)) (node (lf 1450033) (lf 1117009263874179124) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 138001460822078) (lf 117112149942421) (lf 117112149942421)) (node (lf 3129406) (lf 7969786163542802956324) (lf 3129406) (lf 3129406))) (node (node (lf 85232590831888008332066826) (lf 7895909108658213191704) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 516155) (lf 8265123246295321624660) (lf 516155) (lf 516155)) (node (lf 16711885013) (lf 6272586614173472079880) (lf 16711885013) (lf 16711885013)) (lf 3195179))) (node (node (node (lf 11074183301) (lf 3408231) (lf 11074183301) (lf 11074183301)) (node (lf 10805813393) (lf 9150359765465805717532) (lf 10805813393) (lf 10805813393)) (node (lf 118761216065732) (lf 1103478675124649996) (lf 118761216065732) (lf 118761216065732)) (node (lf 1876069) (lf 6493974571253223391252) (lf 1876069) (lf 1876069))) (node (node (lf 927837191354318982) (lf 1008889888475185176) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 95669055742114) (lf 8043735273822407524396) (lf 95669055742114) (lf 95669055742114)) (node (lf 1712209) (lf 1103490771094913056) (lf 1712209) (lf 1712209)) (node (lf 811059) (lf 8191210135125922136086) (lf 811059) (lf 811059))) (node (node (lf 84023517438318590189256710) (lf 963882476215304203) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550824083) (lf 1035953265466703924) (lf 12550824083) (lf 12550824083)) (node (lf 12617996333166656798742) (lf 1130517869235929162) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 3326211) (lf 130853293064234) (lf 3326211) (lf 3326211))) (node (node (lf 981886983952629915) (lf 9150359763266782461976) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4765294659) (lf 8486484176279750525014) (lf 4765294659) (lf 4765294659)) (node (lf 12765570287405265141786) (lf 1071950178929688584) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3424567))) (node (node (node (lf 1188959098322862084) (lf 3441009) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12013854883) (lf 8412634117704157593628) (lf 12013854883) (lf 12013854883)) (node (lf 120410416455883) (lf 1130491477332590612) (lf 120410416455883) (lf 120410416455883)) (node (lf 57731273482311) (lf 7231916391796985692180) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 10805715081) (lf 85769020735499) (lf 10805715081) (lf 10805715081)) (node (lf 11068316686594672508940) (lf 8486511174787770613804) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1008921229322190992) (lf 1130496976098770982) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1728691) (lf 7010483408616565243930) (lf 1728691) (lf 1728691))) (node (node (lf 1677910025) (lf 1008923973335646294) (lf 1677910025) (lf 1677910025)) (node (lf 3422871575) (lf 8486484160886587736122) (lf 3422871575) (lf 3422871575)) (node (lf 8191327264458147414166) (lf 138004682899536) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162383) (lf 130856782725214) (lf 3162383) (lf 3162383))) (node (node (lf 10478020867438799912972) (lf 8412553050711841521688) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 55531042086981) (lf 1026940568922259546) (lf 55531042086981) (lf 55531042086981)) (node (lf 6376087631) (lf 5534689831825006821388) (lf 6376087631) (lf 6376087631)) (lf 3293511)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539285) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805829787) (lf 8412679151501408124952) (lf 10805829787) (lf 10805829787)) (node (lf 117111747289221) (lf 1130485978969063432) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401457315920) (lf 6493929530858903093260) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 95118293049477) (lf 3416479) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745419427) (lf 9150620974244193681436) (lf 11745419427) (lf 11745419427)) (node (lf 130305886871693) (lf 1130512368188047382) (lf 130305886871693) (lf 130305886871693)) (node (lf 9076870067985174806694) (lf 1071941383776059414) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12013756563) (lf 102258474123275) (lf 12013756563) (lf 12013756563)) (node (lf 4228243495) (lf 981896874993221684) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 1130512369932877872) (lf 1744981) (lf 1744981)) (node (lf 140754200461528) (lf 1071967772726607904) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 7969714099905612644488) (lf 1035953265466703883) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 102816351084699) (lf 981896876067078220) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564384981) (lf 6051207670890045292552) (lf 14564384981) (lf 14564384981)) (lf 3178785))) (node (node (node (lf 4630585349) (lf 3408225) (lf 4630585349) (lf 4630585349)) (node (lf 10625473221738958618640) (lf 1035911484293300248) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 127008023044291) (lf 137997836943368) (lf 127008023044291) (lf 127008023044291)) (node (lf 7181475939) (lf 7969786150348663422988) (lf 7181475939) (lf 7181475939))) (node (node (lf 647215) (lf 83566373568519) (lf 647215) (lf 647215)) (node (lf 58827026571307) (lf 8412553061706957799468) (lf 58827026571307) (lf 58827026571307)) (node (lf 6375989319) (lf 936833392740794394) (lf 6375989319) (lf 6375989319)) (node (lf 16040902830) (lf 8191102048734865047574) (lf 16040902830) (lf 16040902830))) (node (node (lf 117108525703317) (lf 126452897726516) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702701) (lf 1035945568885194804) (lf 11879702701) (lf 11879702701)) (node (lf 9002984002601856041108) (lf 1130525565414785092) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17249018081) (lf 1071978768111484964) (lf 17249018081) (lf 17249018081))) (node (node (lf 87421711769747) (lf 8486204919017992585240) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819325087) (lf 8412724220483030745172) (lf 12819325087) (lf 12819325087)) (node (lf 15101272217) (lf 7969687068957837836296) (lf 15101272217) (lf 15101272217)) (lf 3391789))) (node (node (node (lf 1105927) (lf 3211625) (lf 1105927) (lf 1105927)) (node (lf 15100813465) (lf 963856087936040988) (lf 15100813465) (lf 15100813465)) (node (lf 118761216065672) (lf 1130512367516958732) (lf 118761216065672) (lf 118761216065672)) (node (lf 57731139018789) (lf 720657311219318804) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 3288473613) (lf 1035911486239457304) (lf 3288473613) (lf 3288473613)) (node (lf 1417261) (lf 9150539918246993887276) (lf 1417261) (lf 1417261)) (node (lf 6510223437) (lf 1130522264463933472) (lf 6510223437) (lf 6510223437)) (node (lf 2056437) (lf 882787997316579350) (lf 2056437) (lf 2056437))) (node (node (lf 711652314142883974) (lf 1117004866834595916) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4094074917) (lf 1117019159478976564) (lf 4094074917) (lf 4094074917)) (node (lf 135804653084887) (lf 1130525565817438282) (lf 135804653084887) (lf 135804653084887)) (node (lf 3482023) (lf 8191327254005001420868) (lf 3482023) (lf 3482023))) (node (node (lf 18143888236565) (lf 963853888912785432) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033746499) (lf 8486511197877514797142) (lf 5033746499) (lf 5033746499)) (node (lf 1126021967331868874) (lf 7674737322161552801800) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3473723))) (node (node (node (lf 1187977) (lf 3391859) (lf 1187977) (lf 1187977)) (node (lf 1351717) (lf 8043735265026314502172) (lf 1351717) (lf 1351717)) (node (lf 119860593524939) (lf 1130500273425743892) (lf 119860593524939) (lf 119860593524939)) (node (lf 1612345848116297798) (lf 7969849205141493235732) (lf 1612345848116297798) (lf 1612345848116297798))) (node (node (lf 14027071633) (lf 94561490010119) (lf 14027071633) (lf 14027071633)) (node (lf 97318390292621) (lf 1026915280154820652) (lf 97318390292621) (lf 97318390292621)) (node (lf 5704933443) (lf 1130514568285077542) (lf 5704933443) (lf 5704933443)) (node (lf 958549) (lf 7453250302382673575962) (lf 958549) (lf 958549))) (node (node (lf 2214797333) (lf 117654858416139) (lf 2214797333) (lf 2214797333)) (node (lf 991285) (lf 8486529196882861523002) (lf 991285) (lf 991285)) (node (lf 9076798001593970114710) (lf 134706148130910) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293455)) (node (node (lf 88521223348365) (lf 7822338305145354944536) (lf 88521223348365) (lf 88521223348365)) (node (lf 11953868503918561476612) (lf 1117012562409242714) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123710025195727) (lf 6124985642184786214924) (lf 123710025195727) (lf 123710025195727)) (lf 3244363)))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 1597573) (lf 1597573)) (node (lf 10671579287) (lf 8265123213309972791320) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 1130496974085505032) (lf 1630279) (lf 1630279)) (node (lf 1585320401054597152) (lf 1071939184081682444) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 774704907479523460) (lf 3539325) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11879637157) (lf 954857684640104492) (lf 11879637157) (lf 11879637157)) (node (lf 130305886822541) (lf 1130525562327777302) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121032805) (lf 7453205264187376533526) (lf 8121032805) (lf 8121032805))) (node (node (lf 46731190509587) (lf 116557292929076) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819243183) (lf 112157300195380) (lf 12819243183) (lf 12819243183)) (node (lf 48933972254741) (lf 1130517867491098672) (lf 48933972254741) (lf 48933972254741)) (node (lf 25502318652) (lf 972865487422292000) (lf 25502318652) (lf 25502318652))) (node (node (lf 972865490711117960) (lf 1117019159478976519) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1126002723126591642) (lf 9150611993433217990732) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 136904298930391) (lf 7453160220494521352200) (lf 136904298930391) (lf 136904298930391)) (lf 3195173))) (node (node (node (lf 4630683653) (lf 3514795) (lf 4630683653) (lf 4630683653)) (node (lf 10625756950164750401552) (lf 6862963500321660567580) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13356277897) (lf 1130484879725854732) (lf 13356277897) (lf 13356277897)) (node (lf 6913024067) (lf 130851279798284) (lf 6913024067) (lf 6913024067))) (node (node (lf 1433745) (lf 837753102634795032) (lf 1433745) (lf 1433745)) (node (lf 90067113590792198824411146) (lf 7822338316140471222316) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040730831) (lf 1130525562596212762) (lf 16040730831) (lf 16040730831)) (node (lf 131407076245678) (lf 7231916392896497319958) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7822122132367603810436) (lf 7113965579) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879686289) (lf 1026940568519524404) (lf 11879686289) (lf 11879686289)) (node (lf 52232775721031) (lf 1103496271203270726) (lf 52232775721031) (lf 52232775721031)) (node (lf 3187075) (lf 8191246172719034187814) (lf 3187075) (lf 3187075))) (node (node (lf 120407060603027) (lf 7527046284777389129752) (lf 120407060603027) (lf 120407060603027)) (node (lf 17248542881) (lf 8486529211176512684116) (lf 17248542881) (lf 17248542881)) (node (lf 1794139) (lf 7969714090555602108424) (lf 1794139) (lf 1794139)) (lf 3178801))) (node (node (node (lf 581639) (lf 3391851) (lf 581639) (lf 581639)) (node (lf 2617548835) (lf 1035913683047710748) (lf 2617548835) (lf 2617548835)) (node (lf 58829174317131) (lf 1130517865075179532) (lf 58829174317131) (lf 58829174317131)) (node (lf 13134604255219358924836) (lf 7453223277486374420500) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 5435957257) (lf 1116976279532273688) (lf 5435957257) (lf 5435957257)) (node (lf 33538124898341) (lf 963864885371519020) (lf 33538124898341) (lf 33538124898341)) (node (lf 12396644407632502292496) (lf 1130496975964553252) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056439) (lf 1071967772055519254) (lf 2056439) (lf 2056439))) (node (node (lf 963857191810515078) (lf 1008922871206674443) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 93091568025196665124454420) (lf 9150503897146556252218) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122609976631495) (lf 1130522267685158992) (lf 122609976631495) (lf 122609976631495)) (node (lf 3227913) (lf 130855172112454) (lf 3227913) (lf 3227913))) (node (node (lf 33537051025429) (lf 1035911484024455192) (lf 33537051025429) (lf 33537051025429)) (node (lf 14161584323) (lf 9150611998930776129622) (lf 14161584323) (lf 14161584323)) (node (lf 9224371956382669815962) (lf 1071965572092706824) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178821))) (node (node (node (lf 352267) (lf 3539315) (lf 352267) (lf 352267)) (node (lf 10773132750418740527108) (lf 9150539909450900865052) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535388921925) (lf 1130514567077117972) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407143526599) (lf 8191291198819703324692) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1543675923) (lf 963864884028997643) (lf 1543675923) (lf 1543675923)) (node (lf 130304007577741) (lf 1116987273641803820) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839151123) (lf 138004682555430) (lf 5839151123) (lf 5839151123)) (node (lf 2007253) (lf 7674593220167616217120) (lf 2007253) (lf 2007253))) (node (node (lf 2214797321) (lf 1035947767908483083) (lf 2214797321) (lf 2214797321)) (node (lf 1531963) (lf 9150620990736868098106) (lf 1531963) (lf 1531963)) (node (lf 48934106603545) (lf 16846274664) (lf 48934106603545) (lf 48934106603545)) (lf 3162391)) (node (node (lf 87971467526284) (lf 8412634115505134338072) (lf 87971467526284) (lf 87971467526284)) (node (lf 14295802051) (lf 1035951066711900256) (lf 14295802051) (lf 14295802051)) (node (lf 122610245099679) (lf 7231790286609372577804) (lf 122610245099679) (lf 122610245099679)) (lf 3440973))))) (node (node (node (node (node (lf 548869) (lf 3211601) (lf 548869) (lf 548869)) (node (lf 6375612447) (lf 8265096191712208519192) (lf 6375612447) (lf 6375612447)) (node (lf 14295867589) (lf 1117019159479009382) (lf 14295867589) (lf 14295867589)) (node (lf 1008928926440472734) (lf 8191020978444014092300) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 80999653353768227677749252) (lf 3449251) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11611185285) (lf 8486484144393913319452) (lf 11611185285) (lf 11611185285)) (node (lf 1495237412451287052) (lf 1130488178931875862) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407143297191) (lf 130851816669204) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10134659219) (lf 1008900880973791243) (lf 10134659219) (lf 10134659219)) (node (lf 1062946280693858444) (lf 1008908577555300404) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14295916691) (lf 1130514568553513002) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 7674728328156437577760) (lf 2039929) (lf 2039929))) (node (node (lf 88520954929301) (lf 1026943869403299936) (lf 88520954929301) (lf 88520954929301)) (node (lf 11584834534455804051482) (lf 9150539935839179931724) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 53332287332377) (lf 5682263782215928414216) (lf 53332287332377) (lf 53332287332377)) (lf 3162395))) (node (node (node (lf 1597587) (lf 3440987) (lf 1597587) (lf 1597587)) (node (lf 14966841503) (lf 8412724187497681911832) (lf 14966841503) (lf 14966841503)) (node (lf 12027736550504854511622) (lf 1103496267042521096) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1153045214564909264) (lf 7674584201973245181964) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 139271) (lf 3473791) (lf 139271) (lf 139271)) (node (lf 11812520100) (lf 1035922479140732972) (lf 11812520100) (lf 11812520100)) (node (lf 1062963875027648652) (lf 1130494776270176282) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 199018785882154) (lf 1071944682310991894) (lf 199018785882154) (lf 199018785882154))) (node (node (lf 46732801187861) (lf 119852807651339) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226791) (lf 1026937269984591924) (lf 12819226791) (lf 12819226791)) (node (lf 12544308436063486509076) (lf 1130517868430622782) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2007277) (lf 765702103586127908) (lf 2007277) (lf 2007277))) (node (node (lf 50031738740763) (lf 6346382606463792283672) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094074909) (lf 8412679184486756958292) (lf 4094074909) (lf 4094074909)) (node (lf 15101272277) (lf 1071939183813246984) (lf 15101272277) (lf 15101272277)) (lf 3309863))) (node (node (node (lf 10000375941) (lf 3506533) (lf 10000375941) (lf 10000375941)) (node (lf 88521223381137) (lf 8412490002516081475612) (lf 88521223381137) (lf 88521223381137)) (node (lf 14027366537) (lf 1130493675819008012) (lf 14027366537) (lf 14027366537)) (node (lf 15369789603) (lf 7969669061156398088212) (lf 15369789603) (lf 15369789603))) (node (node (lf 1433759) (lf 963853892201398296) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 918828889097732140) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714439) (lf 1130496975696117792) (lf 16040714439) (lf 16040714439)) (node (lf 202317119488048) (lf 1071953478404145174) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 1237015) (lf 102261695397899) (lf 1237015) (lf 1237015)) (node (lf 483379) (lf 1035951066443415604) (lf 483379) (lf 483379)) (node (lf 52232641372183) (lf 130855172218950) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260675) (lf 7969786166841337839658) (lf 3260675) (lf 3260675))) (node (node (lf 120409073868947) (lf 8412490000317058220056) (lf 120409073868947) (lf 120409073868947)) (node (lf 140750240481440) (lf 1117009263874359380) (lf 140750240481440) (lf 140750240481440)) (node (lf 1558297154224275482) (lf 7674593206973476683784) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3424565))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (node (lf 12013838499) (lf 837755299711893532) (lf 12013838499) (lf 12013838499)) (node (lf 99740291179273090748661770) (lf 1130485979774369812) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9003074083391570215076) (lf 7453250299084138692628) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10805715085) (lf 963856091224653852) (lf 10805715085) (lf 10805715085)) (node (lf 33538393350157) (lf 981879283881033772) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027432081) (lf 1103503965503078436) (lf 14027432081) (lf 14027432081)) (node (lf 2056403) (lf 999881587628425238) (lf 2056403) (lf 2056403))) (node (node (lf 18143619768329) (lf 1117009264881107028) (lf 18143619768329) (lf 18143619768329)) (node (lf 516119) (lf 9150548933142830039098) (lf 516119) (lf 516119)) (node (lf 135804653068439) (lf 138002668781648) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195149) (lf 130855843201104) (lf 3195149) (lf 3195149))) (node (node (lf 10478020867438799962132) (lf 7896044216647034552344) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 8338874188302428700867) (lf 1008926170412744794) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510338127) (lf 8191327221019652587528) (lf 6510338127) (lf 6510338127)) (lf 3211591)))) (node (node (node (node (lf 286739) (lf 3424597) (lf 286739) (lf 286739)) (node (lf 4228112407) (lf 9150539907251877609496) (lf 4228112407) (lf 4228112407)) (node (lf 14295801989) (lf 16846274677) (lf 14295801989) (lf 14295801989)) (node (lf 53332690018337) (lf 6051207673089068548108) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 95118293082253) (lf 3219847) (lf 95118293082253) (lf 95118293082253)) (node (lf 1026915284114751620) (lf 1026906484061798428) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724082829) (lf 1130496975025029142) (lf 114912724082829) (lf 114912724082829)) (node (lf 1071983720075411622) (lf 7453178242589612261398) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10403111059) (lf 94565113888779) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 1116994970222805044) (lf 4228259887) (lf 4228259887)) (node (lf 14698569923) (lf 138004682588202) (lf 14698569923) (lf 14698569923)) (node (lf 140754200477940) (lf 7674755349754201849888) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 119307817394327) (lf 123152416636939) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015911276715) (lf 963882477557563468) (lf 105015911276715) (lf 105015911276715)) (node (lf 12691900403601495457816) (lf 666607518621007880) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 3391773))) (node (node (node (lf 872488965) (lf 3277151) (lf 872488965) (lf 872488965)) (node (lf 53328528793625) (lf 8486529178191163850776) (lf 53328528793625) (lf 53328528793625)) (node (lf 14430101703) (lf 1103503963624030216) (lf 14430101703) (lf 14430101703)) (node (lf 1153045214162190496) (lf 7969759128750899150860) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 253963) (lf 136348502523915) (lf 253963) (lf 253963)) (node (lf 11812503688) (lf 7896044227642150830124) (lf 11812503688) (lf 11812503688)) (node (lf 6376005711) (lf 1130511268944838682) (lf 6376005711) (lf 6376005711)) (node (lf 15906480301) (lf 738672809240461334) (lf 15906480301) (lf 15906480301))) (node (node (lf 117108257235091) (lf 125351036878855) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719405) (lf 981902372551442484) (lf 3288719405) (lf 3288719405)) (node (lf 119311307415701) (lf 138004682752062) (lf 119311307415701) (lf 119311307415701)) (node (lf 25636356158) (lf 792723701350400036) (lf 25636356158) (lf 25636356158))) (node (node (lf 85232590957989897477251082) (lf 8043483061248158040088) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 516143) (lf 8412697198885266473044) (lf 516143) (lf 516143)) (node (lf 14564368537) (lf 7010456377123196321800) (lf 14564368537) (lf 14564368537)) (lf 3244331))) (node (node (node (lf 13221666949) (lf 3424615) (lf 13221666949) (lf 13221666949)) (node (lf 123705863938193) (lf 837755296490618908) (lf 123705863938193) (lf 123705863938193)) (node (lf 972891882010476680) (lf 1130500272888872972) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 57731139264581) (lf 7674566191972782178324) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1187857) (lf 1008889885857349643) (lf 1187857) (lf 1187857)) (node (lf 102266259734699) (lf 8265096202707324796972) (lf 102266259734699) (lf 102266259734699)) (node (lf 53331750412365) (lf 1130512368859136032) (lf 53331750412365) (lf 53331750412365)) (node (lf 679987) (lf 855766399552307222) (lf 679987) (lf 679987))) (node (node (lf 118207768879251) (lf 1026932871938015243) (lf 118207768879251) (lf 118207768879251)) (node (lf 102266595197074) (lf 125351439925300) (lf 102266595197074) (lf 102266595197074)) (node (lf 122610110882003) (lf 1103500669518282826) (lf 122610110882003) (lf 122610110882003)) (node (lf 3350935) (lf 1071975470381858864) (lf 3350935) (lf 3350935))) (node (node (lf 981886983818403986) (lf 837753097467363352) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 5033730115) (lf 981902373625217110) (lf 5033730115) (lf 5033730115)) (node (lf 122610245066955) (lf 7674701293364533772296) (lf 122610245066955) (lf 122610245066955)) (lf 3227961))) (node (node (node (lf 1188963496369373188) (lf 3457393) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15235080355) (lf 918820093004709916) (lf 15235080355) (lf 15235080355)) (node (lf 120410282221763) (lf 1130493676355878932) (lf 120410282221763) (lf 120410282221763)) (node (lf 57731273482279) (lf 7453277320681902964756) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 11879456905) (lf 1116978477548142599) (lf 11879456905) (lf 11879456905)) (node (lf 11068316684945203691532) (lf 1008900881645305900) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1728595) (lf 1130500274633703462) (lf 1728595) (lf 1728595)) (node (lf 9224480056518695862450) (lf 7453205266386399789082) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 48929945346057) (lf 1008923970718318603) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228177943) (lf 981886980462428218) (lf 4228177943) (lf 4228177943)) (node (lf 9076798002144061571222) (lf 138004682965080) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3211535)) (node (node (lf 88521223397525) (lf 8486340027006813945880) (lf 88521223397525) (lf 88521223397525)) (node (lf 46734412128261) (lf 9150612001129799385178) (lf 46734412128261) (lf 46734412128261)) (node (lf 6376054863) (lf 5682263784414951669772) (lf 6376054863) (lf 6376054863)) (lf 3342663)))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 1106053) (lf 1106053)) (node (lf 10805829783) (lf 8486466127796380549144) (lf 10805829783) (lf 10805829783)) (node (lf 125907840311429) (lf 1130488177992351752) (lf 125907840311429) (lf 125907840311429)) (node (lf 1585320401457315872) (lf 7010438364923710062604) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 112710479093893) (lf 3441021) (lf 112710479093893) (lf 112710479093893)) (node (lf 15503515811) (lf 1116978477548781596) (lf 15503515811) (lf 15503515811)) (node (lf 130306155323589) (lf 1130514567211335702) (lf 130306155323589) (lf 130306155323589)) (node (lf 7047274597) (lf 6125039690877872898070) (lf 7047274597) (lf 7047274597))) (node (node (lf 14161240211) (lf 112155286732807) (lf 14161240211) (lf 14161240211)) (node (lf 11142112670088899674150) (lf 1008918473160097844) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 48933972369477) (lf 1103492971191943216) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056411) (lf 936836690403262496) (lf 2056411) (lf 2056411))) (node (node (lf 972865490711134356) (lf 125351439925259) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1126004372998078634) (lf 9150566957436944203852) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 136903762043093) (lf 6124994647185017716744) (lf 136903762043093) (lf 136903762043093)) (lf 3211553))) (node (node (node (lf 1409392645) (lf 3440993) (lf 1409392645) (lf 1409392645)) (node (lf 87046200935750735069642768) (lf 9150620972045170425880) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8486466157489704943750) (lf 138004682309640) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6778806339) (lf 792710507210866700) (lf 6778806339) (lf 6778806339))) (node (node (lf 81605370723245044590002182) (lf 83571943833624) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 58826892337187) (lf 8486340038001930223660) (lf 58826892337187) (lf 58826892337187)) (node (lf 14027448523) (lf 1130517866014703642) (lf 14027448523) (lf 14027448523)) (node (lf 131407076245678) (lf 747680008495218710) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 117108257235077) (lf 126450682724363) (lf 117108257235077) (lf 117108257235077)) (node (lf 11879702701) (lf 117654858416180) (lf 11879702701) (lf 11879702701)) (node (lf 1098995421161226388) (lf 130855038001220) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2105593) (lf 8191210143922015158310) (lf 2105593) (lf 2105593))) (node (node (lf 102815008792731) (lf 9150287705672744402968) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015844126878) (lf 8486511196778003169364) (lf 105015844126878) (lf 105015844126878)) (node (lf 136904298930329) (lf 6051252706886319079432) (lf 136904298930329) (lf 136904298930329)) (lf 3457325))) (node (node (node (lf 73735) (lf 3228009) (lf 73735) (lf 73735)) (node (lf 15100813457) (lf 981870486713958428) (lf 15100813457) (lf 15100813457)) (node (lf 118761216049288) (lf 1130514566540247052) (lf 118761216049288) (lf 118761216049288)) (node (lf 13134604255219359170628) (lf 6272631656766815633428) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 5435957261) (lf 1035911484024225803) (lf 5435957261) (lf 5435957261)) (node (lf 26941055131685) (lf 8043744281021662281772) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750395921) (lf 1103503965234642976) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007267) (lf 1071964473520586774) (lf 2007267) (lf 2007267))) (node (node (lf 7895918115861830975622) (lf 1117004865827602443) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094074901) (lf 136347495776308) (lf 4094074901) (lf 4094074901)) (node (lf 122610110881943) (lf 134703731245130) (lf 122610110881943) (lf 122610110881943)) (node (lf 3383707) (lf 130855037894724) (lf 3383707) (lf 3383707))) (node (node (lf 18143888236557) (lf 981868287690702872) (lf 18143888236557) (lf 18143888236557)) (node (lf 6644359235) (lf 1008923971389489238) (lf 6644359235) (lf 6644359235)) (node (lf 1126021967331868826) (lf 7969885227341442498568) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3522875))) (node (node (node (lf 1253513) (lf 3424627) (lf 1253513) (lf 1253513)) (node (lf 55528894341157) (lf 8265096193911231774748) (lf 55528894341157) (lf 55528894341157)) (node (lf 119860459299010) (lf 1130507970007253012) (lf 119860459299010) (lf 119860459299010)) (node (lf 1612345848116297766) (lf 7969876226739257507860) (lf 1612345848116297766) (lf 1612345848116297766))) (node (node (lf 14027202705) (lf 94561490010123) (lf 14027202705) (lf 14027202705)) (node (lf 95119232770189) (lf 9150611975841031946284) (lf 95119232770189) (lf 95119232770189)) (node (lf 5704933395) (lf 1130517866820010022) (lf 5704933395) (lf 5704933395)) (node (lf 958517) (lf 7674611231267590848538) (lf 958517) (lf 958517))) (node (node (lf 1677893641) (lf 1117010364392734806) (lf 1677893641) (lf 1677893641)) (node (lf 991257) (lf 1026922976736215098) (lf 991257) (lf 991257)) (node (lf 1777753) (lf 138004683014238) (lf 1777753) (lf 1777753)) (lf 3326223)) (node (node (lf 87971467575444) (lf 7896125281440327368728) (lf 87971467575444) (lf 87971467575444)) (node (lf 11953940561512599404548) (lf 8486529217773582450784) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 123710025162959) (lf 6272559594774731063308) (lf 123710025162959) (lf 123710025162959)) (lf 3260747)))) (node (node (node (node (lf 1204359) (lf 3227993) (lf 1204359) (lf 1204359)) (node (lf 12819095707) (lf 8412697165899917639704) (lf 12819095707) (lf 12819095707)) (node (lf 56630687883331) (lf 1103478674856214536) (lf 56630687883331) (lf 56630687883331)) (node (lf 123710025179345) (lf 693631315408535564) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 918820095555379332) (lf 3359103) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11208532105) (lf 963864884029063212) (lf 11208532105) (lf 11208532105)) (node (lf 1062963875027697860) (lf 137998776467478) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1621361843598311524) (lf 7674566193072293806102) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 46732801122323) (lf 116553870114827) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040468655) (lf 1117004865827602484) (lf 16040468655) (lf 16040468655)) (node (lf 12544308436063486623812) (lf 1130525564072607792) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2105595) (lf 999887085186564128) (lf 2105595) (lf 2105595))) (node (node (lf 1269787) (lf 1117019159478976523) (lf 1269787) (lf 1269787)) (node (lf 4094124085) (lf 9150621000632472748108) (lf 4094124085) (lf 4094124085)) (node (lf 123709622509721) (lf 7674521149379438624776) (lf 123709622509721) (lf 123709622509721)) (lf 3162407))) (node (node (node (lf 4630814725) (lf 3375461) (lf 4630814725) (lf 4630814725)) (node (lf 88521357631641) (lf 7822194192156302082076) (lf 88521357631641) (lf 88521357631641)) (node (lf 14564335815) (lf 675616917771436044) (lf 14564335815) (lf 14564335815)) (node (lf 6913024035) (lf 5682272796012252938260) (lf 6913024035) (lf 6913024035))) (node (node (lf 1695889) (lf 837753097467133963) (lf 1695889) (lf 1695889)) (node (lf 90068884478223274941366282) (lf 7896125292435443646508) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 137999044902938) (lf 13893198023) (lf 13893198023)) (node (lf 7047094321) (lf 7305703369191469744150) (lf 7047094321) (lf 7047094321))) (node (node (lf 954848893111279762) (lf 136347495333895) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1450129) (lf 1035947767908483124) (lf 1450129) (lf 1450129)) (node (lf 52232775720983) (lf 1130517868967493702) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195139) (lf 1071971071664193574) (lf 3195139) (lf 3195139))) (node (node (lf 120409073885339) (lf 7822194189957278826520) (lf 120409073885339) (lf 120409073885339)) (node (lf 17248428193) (lf 1026937270387376212) (lf 17248428193) (lf 17248428193)) (node (lf 52232909905995) (lf 720650714149552136) (lf 52232909905995) (lf 52232909905995)) (lf 3211569))) (node (node (node (lf 1122439) (lf 3441003) (lf 1122439) (lf 1122439)) (node (lf 2885984291) (lf 85769020932124) (lf 2885984291) (lf 2885984291)) (node (lf 58829979623499) (lf 1103503963892465676) (lf 58829979623499) (lf 58829979623499)) (node (lf 130307497435301) (lf 7674584206371291693076) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 3288604689) (lf 774704900767711239) (lf 3288604689) (lf 3288604689)) (node (lf 24741897609229) (lf 9150548925446248644652) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448525) (lf 1130507971080994852) (lf 14027448525) (lf 14027448525)) (node (lf 2023651) (lf 936831192845123606) (lf 2023651) (lf 2023651))) (node (node (lf 1253401) (lf 1035944471588290644) (lf 1253401) (lf 1253401)) (node (lf 516147) (lf 8265096210403906191418) (lf 516147) (lf 516147)) (node (lf 122609976631447) (lf 999913474338046032) (lf 122609976631447) (lf 122609976631447)) (node (lf 3260681) (lf 8191291228506517274698) (lf 3260681) (lf 3260681))) (node (node (lf 33537051025421) (lf 83569997676568) (lf 33537051025421) (lf 33537051025421)) (node (lf 15235326147) (lf 9150621006130030886998) (lf 15235326147) (lf 15235326147)) (node (lf 1826911) (lf 7674755336560062316552) (lf 1826911) (lf 1826911)) (lf 3195205))) (node (node (node (lf 614411) (lf 3252619) (lf 614411) (lf 614411)) (node (lf 10773348923200854310916) (lf 8265105201110486532124) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535388921869) (lf 936830094205911060) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407143526567) (lf 8191327227616722354196) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1812111379) (lf 981879282806915079) (lf 1812111379) (lf 1812111379)) (node (lf 792728653582860428) (lf 918836583665713204) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107586579) (lf 1130500274902138922) (lf 6107586579) (lf 6107586579)) (node (lf 16712130791) (lf 7305766425083811184672) (lf 16712130791) (lf 16712130791))) (node (node (lf 48930482233353) (lf 119853881704459) (lf 48930482233353) (lf 48930482233353)) (node (lf 33539064422427) (lf 1116994970223198266) (lf 33539064422427) (lf 33539064422427)) (node (lf 66526963769431) (lf 5460866824533992112136) (lf 66526963769431) (lf 66526963769431)) (lf 3227927)) (node (node (lf 1302559) (lf 918817893981454360) (lf 1302559) (lf 1302559)) (node (lf 15369543875) (lf 9150621011627589025888) (lf 15369543875) (lf 15369543875)) (node (lf 1008928926708973774) (lf 7305577262904345001996) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3457357))))))
set_option maxRecDepth 524288 in
private def p39669 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1db43b787710e7a1d043a287950f121dfc11b81ad0bc20532480c21f0ea523fe08381548ef31d143ae80708e231df4446875884731e5c447877881531c4411c871711fe02a48188d0f0dce1b7405d82270446087c10c8d771942330408090271ab63f0c81d4239a062343c38b87190e222ac457382bb120223fc054807d0dce1b748208757017a032c18e8d21205208e46b68cdb1f3235dc810902d01b630dc0c6844b02b611042b550418e323284557caaf076d40ee6a485750a8e2b5a557c32706d233f2388d0311a1e40ec054871700fa1c446bb8757017a032c1848327063a33f4690805b20811c4603e8711207602a438c83b720421c5c0658309064e0c7481a8cfd1a42330402d902d0b8640a406a8aaf1ab5410e2478474955f11d46b6848f18c91c463888d771942016481d80a90e2e2abc05e80cb06120c741918d211a1e01f4820c239205240f666d8f991ad92abe81d87578e320eda388cca100b240ec38c90210e2201fc2e18cc1076e1c5c38c81cd015202f40658309063a348411c902d19b603540f88c648ea31d2c3d347118bc617ac2ef903b0ea21c44607871f0e321c5c37386dd1ab63f0c81885751a1e2b645578add0c6a1a8c42d8757112240f466081cd03a2009c23c84b7207f0944316503d86fe1c7281dc71f0e2e1b9c36e80bb0192089c111821f043235dc6608cdb0bd6178c2e190251ab63f0c23a857514822b640fc848f0c5940e6451885d912a217281bc0e104691dd63d380b70e961dd281ac7190e2e40ba818c71906460b3a0d0c1ff0e321c5c1008203206102a638c81ff076e07fc38b80cb064e0c74191903319fa34846878d7704c218140ff80b1015e02a438b9035066633043de82010e7a336c3d58251057a069c0d08a42a06b1c6438b81cd03a209440878cdb04063282819c7190e2e0844106903199423304817c10f03a140b619980b70f7a40ae446876ca0531c5c07183330f7a1cf43b680b7095612b480f42398e321c5c06f83330f7a1f0c39e87490eda1e6c05b90211aee1814305823903a640940e68cc0a04f330466d9025204201ec38c87170b862b9c55882bb148606b40fc81f70f121e3402380a10e821d2423d876f0fee119405b83cf01c234e424c8d6ca04b074c0ea81d7190a3194811c0470139408638b84b50966407e6a48fc31ab5407638c80c101860eda80dc719203302ec05e83b68ea31d4438f86dd0daa1c3a437c6c30eab1d5443750178e5a40567bd870a8ea31d4480b8d7d0daa1c8437286610dba1a6c80a843b0d15405638b8af915ca10241ff90151589405e37286d50e42198438b90168ea31d44390871f0e2e1b9436e86d50cc21c3480bc40907fe2bf45748ac9202b11dc22f8d5a9f2b133424f47538e321c5c0e847519ade1c246be47118ea60eac7ca8af70e2221d43a8901391461cb23a9c71715c62bac2f187531aed1c4638c871715c61c7c38883b7044e09146bb862b0bd6167456d47118e322ad41a3871715c62bd4607871f0dba1b54193901315e618ec36884f315a216a438850138dca1b743464f958e322ad41d5872d113e1d5c44890130e320b3c1db8d0f043e33041bf8f94a0270c7438f83c906ee09544e350118dfa101c298500f8dfa165c388500d84da09bc377500b8df216b4386500984a6401e19f83c8a00b01dc15650038462185a800c1a503cd1f1644a87c49fff032c3034ff58e3a18647fa88929ffb09a40154ffb8c2e1bd42788837101e14827fcc6151fef20347fac89510693fce09a81f69f6b1bf42808599026a14ca3e3c71d1f6a1f1a3a9c75315ee0dd455247538756177c39788a50ea6206c57587371fde2b6c7d185b90b5a271c5688ff189e23f5a7f7c7010b423fb639b8fe490ef21dc368480f910e203a7f5c0f507913fa637c86ff0e1d3f9e40588239142208a7f2c6f90e193f8e128862e9fc3202c40bc8a1102d3f7e38c839907360d2c1664fdd910e1f1a127c091049e07e27edc271064a0b327ecc24d012207e27ebc5811fab05242a444ff8dca1b5c39443d18e3a224444b87570ea6208c42588430b8a195c32c83d1007e19dc12e84fe9fa70c841664fd18d56104c24f44ff89e613fc1fa80150fba223439d4fcf8e561b0444f88a110d13f3638586151f97221444388369f931bec298426784ce09941ce4fc787320e741328fc586460b327e1c4bf07c211e27e0c1871f7f041c09d47158e6a1c521cec7190739180626282250aca18027dec0bf019209627ddc8670f013ee6062802a8cbb1bcc32e8fb78e3a210c7dac887112d09a613382690ddd3ece26084789f631c042ff4faf899203327d6c4bb043618027d5c7370e291c4e37f87129f53178c30c4fa781da085c0c68258827b061c083813c9f4b16cc38a4fa38df21c527d0c42109ba1f9444688048ae70c7c35d456d8ae61b842b64c31984a170c6184f9f84363e7612c8f9b8e721ca2301c4390ad917fe30180c90bfd3e6610d86231f2f12ec3024f958de21c727c9c6e70db21ca27c8c45f1f1f17147c6c71d10463e2e4508890859709ac1654f8988be1a9a7c3c883108322544204f858e3a1edc43888989f071abc3944f8188be172a7bfc6871ee53df627184eb01993dee4408f799142227a7bbc11703953dd6282850700553dce135832105353dc62f08f6f89f21712385c6f10e15) (ReplayFast.packedGroup 6 0x8540e6824913e20dcc5864b7784ee2dda159ccdf0566433286cc251078d32e616187af10fe1e8c8368c698cd61aca159c2d5206242f46548cab05ae0b6c6528c430092002485f8719056602744a2871f079209244f880a10e42086482780cd18d2130c25e817702f6127c60b8449197143562f2872e99bf0eb486a9035217a324c85e82d50e3e1c641b483c5078633c410a8339053a40a41678cdf18a20b7c68050d7843e0eda86ac3ad195a42fc869c719076e032435c8008a18f0eb486350d1868e0e2a867c03500d9433638f83c2a1970b5438f83c506b2413c63450c987561c7c1e1829d06ca329a863c3a1218b0d1c1c35035843a40d2860c7170e324302861c7170e3200bc0188c5118ee430608481f3039d42fe1958008a17b087c38c800921770cac1db50b9868e0eb41c3504f81ce413a85bc16702c631b48148c3c986330c460b50b595d217ac56f50b389921ae2858c6e50dba42be34886bca15b12f406650ab86160c3467650a98d221ad2853c00500d91d26196800906561d22852c3d50029425625a84b32129414e0729052a14702ec81150a1a142428c61e81d51885428e0f081d718d142866368ca303b6311284fc7171a0e3f0c682509d8e2e11d4847847b005e022284dc87f0f4542663cc875d90fe1d72846c05b2119425e0b38234a12b33d47e18cf2a1271c5c29d85470c1233ea3e8c8a10fa1424606483b6a11f1c5c7e1847518aa123c69f508d806201a2845c88f0ecd3e2e368871d1f1621ca844c6f1210f1cbc44fc71d1f16227a842cf79107d420e69f90611ac51e86024809c857f01f402d826120da0afc3d0888f0f59420612883c8a0ff016c8365061898a418283ec20103ae02dc044907b8eda22343b2507980960282829c0410139410e020804303f51d3e25b90428e971fbc05b874f0eed1cf63cf87a70e7a1d2c3ac87ed20a51d163a290778ee202da83ac0b70eda1dc439e87450eb21fa4829d05300d941ce43f87e8a0e30bdc167506f8526096c169506d84c20a4a835c3d50845410e38b9042a0d30f542a38428a0c31c5c8305067804a0b4a832c32305a5418e8148cc8a0c31594304505f9f86350a82eccb11f8632ca82dc08706661d9c3dfc88f0f7d416625b80cca0af21fc3bf50558efe21fc3b85053800e108a828c07b00fa32a2827c1f520454136446877ca097074c0ea809d008e31ba824c05900660364823c167208b01a4815c0b7156340ac3ac478d90ce1e32480c3270e931c7c38c83b704320f22004c7210e3200243a481a1064e2404180826b05a5240619d80088663097c03e8499091e34e46ad803f079e00520d0c74900121c8438c833103fe068466d83b906020c8c1db433180120cc419d8d2086631d2467e800905aa1c8438c832d06020c8c16980251202330403d83311562037c66d8219076d0cc638c832305a6008419884a9204203341138d7695630c3402d902c8e932ac40ff874900120bdc687807d05f6348418582271aee40841118ca100b2086466d80df016e1db439e87bd05aa0cca81dc327076d40a60f8904095631d2400482fb1a4240a461b80db00ae2ac466d82f71a1e0c2c16a8719203a0edc1938cfd06661f043a2875d06d2328481d8155020e3214018817700d140ee02b903382be061c0348031190940a65588cdb0e92002417d8d2105ee343c185807d05aa0a7c67e8261205206341b48ca0a053016c6be90290f3e1e9c39e874b0f7a1fb419980ad01c635b422384411a7235241e69032a053016c02f829306d219c46508d49206a056c2b28441198235dc6b6820d205140ce33884229f4322343cf4ab184561d2400482fb155f1c7c1e447f7911e1e223a4c00906761d06390871906060c1c1918740866300243908719017a0cf41988303060e1d0613282d28663002419e82b38e3e02a607383c8801340c468780a905660ee469082db18ca039c8188d0f05660ee469080a905b6319416b8ceb009202740fa8c8503e2330419881d300110cc6690817b02ee35bc61b844b0e8100260048aaf1941002619880a92062343c15983b91a420b6c63282d719d6012404e80a10616086403e8717001218046ad85c31aee3e643a0cd6d0d7e35f2300c47b0e2e3f0c249848f1a9234e46b6805d095a0f340d88d7709821814304860b0a763e82234c88d0fc906c6256805d041a02dc3b687710e7a1d1440287e909ba178421040099a420b6c63281f5190a03fc185807d0e2e00246ad8fc30926123c6a48d6d00ba12b40d88d77041a06b405b8789056b223c3b741b18e2e3f0c26086050c421132004cd2105b631940fa8c8501fe11ec185807d0e2e0ad46b684ab001240cc6bb84690fee1d243c681b105720924511446980fa1c6438b846908ca0ae41ea89e91a92092c3004009835a1e243c687410e921dbc3fb80b70012119215ac47b0e2e3e6424c8d771a72408410682b486630acc1dc80a906623482557c2b304321c6455742b3815240c4687807d19b6068481d80bb044e088c10f8d77194233048108169204a040415980d301b203846328c371ada0104050847b091e12646ad8d390b860ad61e781ad08ca1e3443387f68567040402c807d0e321c5c55880b705660ad40d58b6f0f0e178c39e8795046d2ac608080591561410638c8717039940ee38f8719204f0edc18e83c89563)) (q (ReplayFast.packedGroup 6 0x45840e9876d111a201405d915d22ce330c6698c45013e11ec26e4cc3a20a44748709051228a07fc02b911b229e411a114d11d21c24414828911b229e45140ff8057016e1dbc44787ad034a2abc3b8887f229245840d181d30efe1c5c11482250bfe14ec6619165191231b48b4c163029945960ea916318cd330e882911d21c241440ff916722c6311466391651985459e6478c4119164596851911f84be447a8b1c05702ce05328b0c1d7198e330c12f82df057908a688d9145220a4474870905103fe015c8a780b721fa06940d181d30ede223c3d6873f0756032406086d50e2e1c84373822922b607540eb8c85020e45748b0915f22c614c420084790056128c12d90a3002a0b541ea82bd1a0d458e0838142a2c3041c0c5915d0275457e06480bb0e2e11d404f8c570b8631828aed11d21c2446c8a79145220a41440ff804f008e444c629515ba236336a8a6c3db08f1452614e911ca1fb4474870911b1a1e446c8aa9105223a4384828914503fe015c8a780b70ede223c3d6838122920af416a90fca293446c882911d21c241448a281ff00ae453c05b876d111a1d6485350fda1fa446c8aa83812097441488e90e120a245140ff80572236453c05b876f111e1e243b6888d0eb22abc05d829d00da000c01780330356330c8258c46a227015c8a450fda2364534882911d21c241448a281ff00ae453c05b877110fe1fa410b821b222643f46bb515980ae00b403650fd80ae34e46ad8ca1079e43f2889c217223645348aa9105223a4384828914503fe015c8a780b70ede223c39f9113005a01446ad8ca119d60f54080825f0029444e10d911b229a4554882911d21c241448a281ff00ae453c05b876f111e1e248898d76a2af0f546ad51138702107438b86dd0e321b9c2ef9113042e15d46508d5b0a8e170c5b15155a20a3302889c1ff22aa074c8898c6503ae336a889c0bb222545561c081af22a7170c6ad5151a23a438488d8d0ea29f0c4c687514da236447487080c90e2e11d4245914d1a1d45268a480b6a29b451488d9105223a438482881ff00ae0c4c8a5c0b71a7245263b6888d0eb2015c8675147a19e34d28a2d11b083a4474870910503fe015c25a84ad2276330468780091aee35b43a78d2f04360894632838119b632840eb911582ce44528a1c4791a0d45061d48f8aa27f0c4c1c08011002606cc23182c2955f032406386b9155d41d602b9074955f2abc88e890119b6085c87dd0fb194144f67e18d54a27735242588d5aa2731db405b51378e9e349289ac05700e144ce883830f1a0144c61308774a0bb1c5c25984b520b944be1c08b68a24b1c5c25984b51a4a3f0c691511d8192031c35c911d04464494894ccfd062a34ba892d129223a085c1119125220a07fc06380570e3233f46608cdb1a5e35dc810807b016e1db44468759225e343c169826519d605f4886512fa20a330403d81ff00ae408405b876f111e1eb43c480c901761c5c1c08261057a0b5481281ab035e004400185c31ab63f0c23a8d4908f641f4632874f036235b282fd05f1aa944b605b912b8eda22343ac806c8a87150c7c55129a23a085c06c8cda8eeb1dd41495127865a0f1a892c225223b447406480c70d72328288ec369223921d644a88750da1448e1328306a24309841c0911f85aa0af288ec0c701921ae467e511b8192031c35c4aaf84562aba88cc2d52145443602b910ca22f1d743e05115820201ec88881aaa05740ac03851138932027a888c7170f161e2443f888f0efe1e5c0a68237221f14ec30585fea21b00cc034510b8cd61af2179cd0f05e633aa884c05700d5441e189830b1a21441610a821f0565440e06480c70962350c6bb91018d0e1af2860c02f006231248608c70a1ff015c01a806aa12b1c5c84a50fd8a8e108287dc3671a5d43e618e90d6a1ef415c3c542b5802a02dc15a873ea1eb43d466042f384ca0bca87ac3811a1d1f8643f87e0a1e7099418150f18fb21fba877c71905ea0b3a83dd07b016d43b63b780b685e71c6417982d0a1d7426411a4c2b983230aa874c381035531d602b80d121d131be017803118de30f43d08c74a1d3021c03590e78eba1da2872c4f90bc2171a871c07d057905e60bc816f18cd438638c90c8a1bf228c3e9c8950fa5437638b8719039a1d4c08481fd010240d485b8c6702e6322286dc7e908451dae3ec876a8f4303a417d87a0a19709240fb50c984d60c84169503184560f1266ac71d110622544494ab1956201aa60ccc19191205fc60a4c1982de05ac60c4c2b993633540b38c2a99bf0f542104ca5886615d2651c8a3104b22544124885910e2212621ccad206a324a5bbc3ab0789203640e883d11510afe44a880c85671c7c1e241a1834243340d090bd0e9232aa0d0c2b316ee42f41598b77077242fc38b871919460edc19d8223044e2b9c8188c87197a32a40b485eb0bc606844e58add15de0a842cf819a8343329c18882bf0cd61ad40d04b77988632b41d68b76988740d45bb87170e3e1c6419d83c5042a0eb40e881cd192604241248c7702ca272a5bbc71906762ae2159cc43217a310c85f82b30e32337c5bb90c904460eda5bbc6d50dca1c8438c829d194a198c5bb8b0ca193321c1b48ca698870acc66f90db195a1c6416a8339059e32a48648ca505be2c348658c42a1b71c6438b871f078a) (q (ReplayFast.packedGroup 6 0x1ae285dc2290e3242ec692505186561ae2623c5c3034e01ec38c838120a2311c870832505a6096c87a8d3b21d212e435c50f58e320c9416980290e2e130c23c50e980ae34ec6a68cf5098e037425783150d7a41f63358774a0a30e042e181a5034e01ec11480570e2e107425a8b5b16d2133407a84bd204a341c22d847501a200bc066847b01120c2483d4b69896a170c03d82290e2e1c8429f84c308ea11e423d802907960f6c2538b6901ce337406683251a1114fe02b87191a0e3534870832501ba14fa5adc4b5083a170c03d80570e2e2d6c26684bd204a341c663845b08ea0364017847b20fa412e18486b8a04b12f437286dd21c20c948574b5b896a170c03d82290e2e1c8438c8b5b098611d423c847b00520f2c1ed84a701022da466e845b19c70c941694cdd80f606c606e81b096d31c64184830f019a0b4c0748cfe96b7015c38c8cd11a0e036487083250a7f0b4c67a8265062a338c198c0b7006644aa114c0c7019208a435c915484530324063833104361ae46bb8cdd0e321c5c5ad80c7019208a406e86b90662085c6508d6d204a2d8c29f85e51ade18945b450258662085c06380c90452037481286b91ada352410d904a96b7454406380c90d720cc410c8b5aa0971b74373843f0add4096198821b0432085c88e90e10e2e1b7438c86e7083a15d488d8cdd1a1e34bc1c08b63203f35dc2a38ca099bb446c11480dd01a2338466e8d5a99c331943a78d6c99bb0cc410d911b0b8635da557cd2b1a4e31442e1913688b734346258d090b861d3c6834331845203648ad4229a23a441406480c704520cc4658910122a90cc61149105223a438482881ff0192031c02b833108b6085c10c821b0e86407c05b876f111e1e2466e91011a1e32845578d2e99bb32546828d23155f04041c081b28ef34384687445b88b62abc112822721f5116e06380c9223a08a455782270e86089487091011a0a116c69183810ef12abe114911d0192031c88d8aaf00121d0a557d11b223a08a480f8331220a438482881ff00ae02dc0048aae9987015c003806a955f1dbc44787ad0f1241440ff8aaf035e343c5adc3811a5d2abe0ff80bb1a1e336c697902507020b540d9800f05791dde3bb80b6866308a4198821b19851e8664e85c3192d0cc6114911d03fe03240638cdd044e089419887a108b6440469783811942336c02b911488b708941138229220a4474870905103fe015c6678c9508b604040b391108f43438468291011a1d1d0e3a183131a4644046974743a1c234046829101229d116e64a8d051a460404874433199ba08940d287a1016a1de466d911d21c208a46878aaf220a414405d805703ae02d40d181a50e32322c8128c650956118422d82d505f635b45ad82c119d60cc43d7887f0e851de61148aaf220a447487090510192031c02b9101199e3254682816719c21de43d747a199ba0894113911d21c2412c3d090a3a29e34ba3d0ccdd044e08948259105223a438482881ff00ae02dc3b6876f0ee22234447887f0f2a1eb43bf8cdb034606940e98225155e441488e90e120a207fc38b81d503ae1e840b391630a7617fc850c60b04751e866338c410f42459a670c1d3199e07540eb8c7b18aa1e84851911f19c1412e0e98229155e441488e90e120a207fc06480c72202333c64a8d051a46075c1898c550f424124670501f8192031c38b86b92042350c881913c99bb08a4661d11b1aee170c645c717203d314e38b8d231a563f0c2e18d24988f427c2e18d0c8453446c0048229223634ba114d14522362abc882911d21c241440ff8057229e02dc3b7888f0f121eb46238229042e31e46298cc30356343c00780ff02020af463382d5053a413c64582df1881330e88e90e1220a43d263cd05121ea06cc0808ca098a7074c882911d21c241448a281ff00ae446c8a780b7188e43f43b7888f0f5a2abc0d28d0f18a631e414e8c6519ba0b546614cdd819202ec38b8721013a028c00e804b08f2127a63cc1db1909314e0ff911d220a43848288aaf228a446c8a78057016e311c114821b1a1e444c87e876f111e1eb406487170e420a7463c915d22be330c16a90a318a645342514cc3a20a44748709051057a097c6754c79805e441488e90e120a245140ff80572236453c8964c47a2364552114d11d21c2446c6878229220a44748709051228a07fc02b911b229e02dc3b7888f0f5a1e241c08c470355311623d84748453441488e90e120a245140ff80572236453c05b876f111e1eb43c480bb03a608a462290a118da0e0488981b3001e03fc15e8c7905aa31be025809c98db331c0ea8c72988b08a4882911d21c241448a281ff00ae446c8a780b70ede223c3d68789188a0e040d98c47801e0af416a904a988b074c87e9105223a4384828914503fe015c88d914f016e1db444688050eb22abc05d8d09198e075c62587a1008e027c66e847b00661374118806a8453074c882911d21c241448a281ff00ae446c8a780b70ede223c3d68aaf065a06948a49161045200140198c6f19ba311c88c82bc845343f4882911d21c241448a281ff00ae446c8a780b70eda22343ac871f045218b41128c4519863224636904782c601aa661c1d51986319a622d0fd0e3e08a431682250c164474870910520a2446c8a7914503fe015c05b876f111e1eb40d28aaf2292) (ReplayFast.packedGroup 6 0x14ec2a9814d02de33e266fc6090a76108266ec7170e3e13143048605019a154c07b80f30c5d314e25d86088f47021c3d182291a1e356c8708cfd18a6337489d4c539a1e438467e83ab2252082c03d822900ae02dc3b68771111a21fc3ac87e918a6352466ed06106de3282629c3d50452015c38b8719084201b429d802f006618246328ceb019641c2179c76d111a1d6468790e119fa08a438c82f306324434169815f004200941b7815519411e8e26487a318170ca435c47a3845213246058c4f0f4633746298d3b1a0a12ac8128d3e98a7107425884ad1a0e40946a64c4f861e0c5467747a384521324105807b00ae02dc3b8887f0fd21e8c6278cdf1a0a314c192910a99bf132466ed06118ae32e66768c6186de323a62bc3250d71314e02b871919e63414192906e989f1c5c11484c90c1214ec02b8cdf0a7f107468390250a7d302e2648b5b863e1ae20d8c0f30199021e04381b11aed1e8618c90ee8ef308a438c845b863a0eda0d8c45b010e06c45ad8757041a01ec605831b0f42302c18d87789817302c1898c4f0ef1311627380cc8ef340841898057016e1dc443f87e90eda223440287650e2e3f0c6a48d210ef21c5c6708d6d05b612dc622866e989f08a43d7902100ae02dc3b8887f0fd21db444688050e2e3f0c6a487791ad92d6e04381b116b61c5c065847907960c247e19021041a01ec02b8c4f181602da627c77110fe1fa481080571a9217ac2104b5b810e2d6c3ab47af8e2e1eba5adc0870362116c106807b07022d6c605c0d101ba33825adccfd04c20c4c38b902100ae02dc3b6876f0ee22234447887f0eb220143d687e9057a2d6c690874505b60f6c632849308ed2d6e38b8fc31a92408411487791ada1ebe25b80f7220611e23bcc0570e2e17ac2f1842109ba0f2c23d847688b7021c22d8757801234ba300c2290ead116e0d8845b01960c2430083190ef21e8606d80dd188e1d3c68e4779810e1c5c0d8847907b64084106807b00ae452a3a2c057219e34e2300c0871a1d116e0d8808708b61de4300445b84521c6406780db01a2037422d82d30042033425b8d1d21de3172300c087075644a40d89021041a01ec02b80b70eda22343b286008cdf00bc045460180f608a438b87191a1e0b3c16982d50052099423b8ceb08f61804019808b18c906c6043915283530d9467a408780f6015c38b8087035206c47e184c321ea11e46a18d0d07b634d401a866f1ac61d3c63080d121d20c2418f83291a3e33ec16d8261057a01b43ae87ae8cdf01ec02b80dd095a1ae4184832b1a56082c89641b18352021c03d80571aaa06c425e866f06120c7c194832b064a347c67d8d2b1a1a036c130820b0e8a350c3d0846119711e8602b80b70eda223421c8759228d1d1625887750ce235c2337d0fb036117b606d84b120e906c60d48d5500f6015c6b180dd095606c4065830906520cac1928cfb1a563434130820b155d06c60d886b88b8312ac02b906a8663015c21141b1835235546b182290e3206c40d484c71a860f5425580dd00f6015c10583311a1a0c4c05b877110fe1fa4211836b8cd61ad2198c0570e3243841698cfb04ca0c541988ce8835301ec10687a106120c7c194832b0352314c6888cf116b634b20d4c1a9099a1e841928329063e0c2406585c10b860834043807b0e2e0dac7e1874f08f20f2c3378c4700ae1acc33587450bda33ca3a2c057096a1d146054c4781b603446274c0b80ae436a337c5c3041a01ec02b845b213e034401784b522590dae1928329063e0c2402b8c0b1a0e346467a80db04c235645ad8d3b087234cc01a806d0eb222343cf87ab20da0af4337836b05b23e2a5adc0db096a19c483a45ed84c21acc33585ed0ee906a63d0832b0612032c2e187170352314c6928d2708ea11e423d83cb19b906a63d08329063e0c2406585c3041a01ec38b81a916b63f0c23a847908f60f2c634820d00f6311c68e8d3f01b642ea623c20d00f6015c06e84af19ba44c46794b5b80ae353467a80dd095e0984557cc690ee91e8635c87a10b8608a438c84c3076e34923d0d0fb21d206a41898c470b860834043807b00ae1e846a6810101ba12bc05b876d0ede22344478759100a1e243d681ab0d72353406e80bf16b62abc15e41a98b86083403d8717034e06a4261802308f1311e87d8061010e06a418990e90d7201ec2e18d4d01ba083402b84af016e1dc443f87e90ede223c3d687890eda2234402875900c208a405f84c71a762d6c15e8aaf035603ec0088003084201ac5b4c53b02be055a5adc057214d2abe0e9872105aa2abc04e80a30096127a557cd4d095e315c04285e309b906a62e1820d00f6069c87a909f16d22d6a0d3cd4d095e14fa043c1a70352021c557832b214a34aa557c2290e3242940d8c3b71a55021e0d281a700f6015c62381b1099a43f4184831f06560c945578d01224a3444068802f05b641ec04351038046033285dc4b520e906c6623807b0e2e1c8485d84c308ea11e423d83cb07b6129c04090fd06120cac55781b118a543f687490bb988e170c85d4c478b861c5c38c8381188e008401180c3018a0b4c8a150a580f61c641c08d0d21c20c9487a82d319f6355412d8265062a33a401990a521f6358a852c05701ba12ac3ba80b70cd61dbc35e888f098e1cfc8528d42a1f712f435c50e98986)))) (q (q (ReplayFast.packedGroup 6 0x1e243f481a306620b0c3b5818f08a91dae062815a8a7f130c10580cb095a01ec02b87190f6202dc18983150a7e33b41ea87a1059e108462482d50fde11fc3b5866e8f63015c3b78771111e21fc3c487e9034610823d1c4c3041612b4266808700f6015c38b871f0e4218b43d180b706260c5429f8cfb19da33143d086110946312423f8b928f47130c06284ad010e08a402b876f0ee2223c43f87890fd2068c21083310a7608dc161c2c30ce233ec2a38c8c858735c42a38c9e846f057410580cb00f61c6401280fb020e0b4c0d981ad070231b20d1c20b010e01ec00883d503660e0429f40878452021c0d18237019e036406d80dd1ab2332418e83b919a612ec4034237846e0b0c480823719d61e8c0d18d2320e234ba161c237203a33ac38b808704521e8c3028609034633bc161846181ee3452161c71f1a7e154c31742378f46068c3ab9051010e068c3d1871704521824302901d16b633ac305853b00f6019c6788d231a4e344483d8d591f86418462b8f99215630641008d25192634046948461020209848b1877d0f02223443387950f6208dc0d282c2a03b068c80e8756a07b02dc82a814ca03b1e8c82581a30f4633ac38b90511a4634a47e184ab1a4934a667580870e2e08a43d18609034601ec02b8d2320c2154c6498d29041205bc8154ceb8f46068c80e81a319d61d5a6acc717207933ae3d1841d1ab241f467584b1010e1c5c11486050346420c1958d271a4a423e2728474a1071074858507d8dca1b7418490aea0f7349c30f8d2899d7356420e80870e2e08a43d186090a7601ec02b907b016e1db43b8888d10fe1d643f48ceb084141ee0d180870e2e0804858832b207b349c7cc8cca9ab31e8c0d18d59203b302c3ab4d598e2e021c11487a30c1214ec0d18757095a015c35c830906560c946808cf104c231a421083cb07aa333c6924c698fda20c43d38c690525354638c8201076e332a68cc59b0c5d33be38b8f990772349a667c71708f1201e80e80cc8f47068c043876989921d5a0d4c02f07aa11fc04487690ece21fc44787e9100e1e8a0d1c08704521c5c0d180cf01b2036c06e8cc9035233bc68a8d191f32333c662906106de322268cc5df1ab20dbc67b4cef8976131469f41a9810e068c06c80dd01b633240678229035233bc68ac06306360332677c41d0e2e0f4481e4cc98e2e33247cc8d1c99a331743d08d088e8b343c3d08c6487a31b9436e8d188353068c06e8ce1010d068e043874506260e040d484590982068c1e887ab9816322a1e8c717010e130423c83db1f8634c460482290796008c23a847b08b2177c03d8cf319a2354468a8261006a015c03687590eb62234447879f0f561f7c14982c3057a0fdc31d82d90d2e0f42668c4591915068e0d18087035213042568cd118161c5c26082290c0a11d42728ce986ca33da668c717010e13041148605100b11d42728d6c83471c5c043822903521304302860b0c1214ec23c83db079611d423d8fc30e8a0c4c105807b00ae02dc3b68771111a21fc3b288050fd21dfc6778d31006a068c67489451a2a137484782db0115251638b847907b6008c23a872106361ebc06680e9094d068e0d48717010e130423c83db1f8608a4302847508f60f2c304853b0e8a0c4c03d820b00ae02dc3b6888d100a1dc443f87e919de34c401a876f111e1cfc3b2860b04c200540d184dd213906a60438229035212a466889451a76418469a8d5b20e30ca48804d35992e0dbc67a4945810e1d140d48cd10e2e08a425486050c1618241c0820b00ce12ac2308945181644ec6b78d6d20c2154c615c77d1f32223466d8c2b0f2a08ea4a2c719128a1c5c11484a90c0a18248388d511a6a41d61b78cfca0e30eac2ef82290e2e1c7c38c90710aa60f1c12a8f9913e235640b78d5ca0e30eac38b871f1a7e41ae7cc83c69aa31b9436e831f0d7a33743484cd18e2e08a425486050c16082c02b84b1095a35347cc861f19a235440bf8071213208ea0d4c1a90e8a0c4c03d820b00ae02dc3b8887f0efe021c6998d6f181641aa6b7c717045234cc304853b00ae352469a8553020205340b78d6ea0df0c6c35c506b810e08a46998745062601ec1058057016e1dc443f877f19d209841b78d35204b350c3594d59a10632626a1c05720f934d66a49061194134ce26284c91a91347e02b8ceb800e01b2160c049014906a604381a90582356c66fc4c9181506a667581a885831d14189807b0416015c05b877110fe1fa43b7888f0f5a1e243b6888d100a1d641c0808704521c5c89f8cdf0f46108423d845f08fe14ec8ac82c10c120b5405f84c90142319268cc31f215d33ae3a2831300f6082c02b80b70ee221fc3f4876f111e1eb43c4876d111a20141c08087227e337c11480570e2e1e8c210845f0a760b0c3048261099233f266fc22900ae1c5c66f8ce1897613246b647a380ae1c5c210910f09b91d16105808700f61c5c38c87a308b2130423a847908f600a41ed8ceb1a3243d416882d5191612b469c8ce10e8a00d4873808a9a331c5c26082290c0a11d422c909f095a13946844ceb8e2e130423c83db0756015c67590e121ea44a48a54cef80ae1082675c717098211e41e5845900ae427c67587e910fe1dc405b830921d2453a675c22900ae1c5c66f4ce98452015c38b8cf320c2131464686090202) (q (ReplayFast.packedGroup 6 0x1c6465882bd1a090dae00782290e2e1c6465382bd19d90bce00782290e2e1c646598d07057b419c0e841b1841e084c64e9035197906461b5808780ae01fc3a585c0801f08a400780cf01b6037404381911a3a002419584bd100d06463bc8087801e036c0c88d2103221d5c0d883810452021c00780dd032235b406782bd0e321c5c68a84b90daa1b9436e871f0e420a743318d7d0d161c3c5b58b6d0d322dc215ec1910eae064411bc36519f906c600780db0322348400780d10e8a06460c884bd16b643320d7c7f70fcd064600780dd01a2036c06c80870daa1c5c36e871f0e3234746938cd319a20e040d7829d19ca1c3c6b38b0516e20d641bc8709190227a40c88d5c835f33a4693400f801e0024007832b0c01003e00790cc83470dbc64b400f845208dc031831b001e12a408181a30d7240841148d7719ba2e4a0d1c10309520c6c20e84b103461ebc5ad913a834725146a64103895212b42558c8b20e2251469d400f846e0c6c1148103001e082c6a883b919de068a0d3cb69097a131c69f400f846e0c6c1148719076e08dc18d8103001e1ae40318229019a03dc6b64105899212f46b1400f820608dc870808700ae003c85181050ead003e03d87170e32130c25e8d4d1a4e30340078d08820708dc18d80630452040c0d3820b036235420d3c237063608a438c83b7020608dc18d807b00ae069c3a180b70ee221fc3bf81af181635bc6bb41a7820608dc870807b00ae06bc0d390a3016e1d5c3b8887f0fd21dbc4478789010e01ec11480570e2e35dc304853b0f4506be11b90e100f6015c0d790a3016e1d5c08182370636018c11481b10bbe1daa0d7c103034f41bc11b4103846e0c6c1148719076e040a09ec5e5179d040e081813d04161d5a09ec1030eae08dc87081032146041603d87a0820708dc870808700f6015c38b87190992130c26381a3027a348c6048d051a76003e1c0831316de02dc350876f111e1e243d681af0366003c082810322820af20d1c20b041a34aa09ec4c9046e438403d8057034602dc179807b00ae068c05b84c3046e0c6c09e83131a4a1ad41ea808700f6015c33585c10fca1f9c446888f0eb21e243f9806d08d6000c15d81b2827b08dc870807b00ae068c05b84c3099a0c6c68081a70d6a438402b866b0b821f94446875900e201b40be816d030605dc016802f006a0f446478d0b18e6312c68181f50a5e04f20d1c4c3046e0c6c1b581a287a3332c1898cc685e734ac1898d0c83471dc443f87e90ede223c3c485c10662068c692423784521c6422d82f3189208dc1798d27097a1d5a179c23704521c5c10582f309522404304860507a2182c4028b9320c2154c03387171ada30ac6b74b938e2e12a411486052276423c69f48058e2e12a41148605083a201489d4901920240846bb490189522d6a179c2f312011da607b87b085e708dc3b4912905e52da66a484b91ad90bce67e820b00f6015c05b876f111e1eb43c480870e2e1c646078d6d05e612dc6ad838104c22dbc0d781b3057a1a84082810322811da6105823700f6015c26184bd098e353467b8d3f07aa0c5405b877110fe1fa4211853f8ce2359a11bc53f046e1da46244765911e1fca29fc237045214fc25484ad09560f44645453f841608dc03d822900ae1c5c3b286090a760f4489480b70ee221fc3f4877f0a7e35ba3d8c319019914fe02b853e87a30f4418f806519b91d9611b84c9225233f403d820b00ae02dc3b7888f0fe61eb43b6888d0eb2132426284c1018a021c3b28d3b0f62347c232476580f6082c02b80b70ee221fc3f4876f111e1e243b6888d0eb2021c1148765070206cc07d801100060404210806b16d232823b2c07b0416015c17980b6846f08dc3b28c19172631265ad875698331c5c25784ab20bd2e4e3b2890196b644a403d820b0f43015c05b876f111e1e243b6888d0eb2082c043807b00ae0bcc1c081b3000601b23b2c2370eca348c26387568ecb12a411b808700f6015c1058765225202dc3d0876f111e1fcc3c4820b095202fc043807b19160bcc232838108f611f423f81af1a7231940e987ef8096027a3d0c76d111a1d6468f4765841612a4065807b0e32130c2638d3b19e60c5405b876d0ede223444787650f121eb43f987b108ca001c89f8d050f420b3c62a82d501151ec618a80bf00f611ec23e847f1a6231543d0804b1a0a44840504237883a08dc1e88757083a08dc1e89129095a021c03d819f0452015c38b820b016e1dbc3b8888f10fe1e243f4853f0a761ec407987ef08f2008c01380cd0632057463c47ef8ee221fc3f484ad22ae0cc467e86711af91ec620e83d10ed7133438f862d010e1c5c38c8d7719b60bcc308912e8a7f10841e583d5199e356a11bc2371a5633c41068757095a021c03d8057098634941ea853f0b8219c4696453f8fce1fa4447887f0fe61dc423280b708fe0c4462887a11a0108de256807b0452015c105853f225202dc3b6876f111a223c3ac87890f6214ec80f823720661daa11bc0c5010e08a411b47b18ee221fc3f4876f111e1e2410584ad010e01ec02b87a3884200440d9838105e514fe10580cb018a12b403d822900ae1c643d1853f0a761ec405b8313062a33ec67685470a7a0b4c6468cf9004a063c0ab47b18a7e14ec3d184c3095a1074266822900ce1dbc3b8888f10fe) (ReplayFast.packedGroup 6 0x328405b877110fe1dfc0bc86090c0a14ec2b8862121ba05320bcd14f00ae01fc05b876d111a1e5481a8ca10e2e1c6411481d1021241040e98ce1035242dc11a82c281a3040c38b87190452074408480fb206a107489d805701a201fc05b877110fe1dfc650901f22d23212068c0571a0e325c63e8d5500fa058c2a3903c815f0bcc043c08718160344043806b001e08a438b8719032240d482081d103a6042435c8325034602bc1078205036211ac6488c67191e32243048553006240a464d8c4102f20b6c63a41a380d6021c0688191206a08a40d387170e32074408486b9064a03ec6278057057a182429d81a319da32346388cf500fa058c0a6877d0f02223443387590ee61b5405b41a3810e1acc043871704520af403580d1032240d40d3871903a2042435c8325189e015c3358c6120da01f413087a71a8620c43b081a30dab01ac38b871f095641ac36a42bd80d6021c0688191206a08a40d387170e32074408486b9064a313c02b82bd19da43046468c7119f601f40b1909520890af6035808701a2064481a81a70d720c946278c610d66068c130807d1a8612cc15e4191989e003c1148717196632c465381910c1215941b78c868323003c62b8ca904c201fc65580db036232f482e902481a3021c6058087083a034481a846b00d6069c8418325032234d2235c00f04521c5c36e86e7041e08140d88c890c1218143108570834f08a406c80db20c6311a0c8c3d5096201fc62787170e3208a40e8810901f640d402b80b70eda1dbc3b8888d111e21fc3ac873f0efe06440d38c8d18e2424c8b441a78e2e1c6411481d1021203ec81a805704c20054018836f18cd064638b871904520744084903518e6323c2358cec81a3021c0078cb318160f54258806b001e32ac1878ca721060c94654826101a21c5c11486090a76015c634842081a3003c6539083064a32a413084b100fe0c3c06d805703622aba043c06b001e08a402b87170e32032c25484bd0992131c06881b1034e40d40e8802502120b4c3b580871a76325463d807f0e85021e035871901961c5c11481a703a20094169876b021240d400784c9036212f40628191053619ac043476ba20e44cc67f4087810e34246a68d1d00fa17b20c8c71901961c5c114806b034e074401282d3021240d400784c9036212f406884a900ae313c65c807d016e1db444687590daa064467a8c9708d631f236ac0d119ee3264640846b82c642320c8c4a900d6313c00784c9036212f406880cb0321069e00784c9036212f406884c70952032c6558cb3196e32c4187819080d701ac3ab806b0452069c3b5831b02061c5c38c86d4834f11ac3b581a70196031403581030e2e1c6411481d1004a0a6c37286dd083a1a2a235c0cb018a01ac11487170dca1b7438c846b1a661dac08181d1004a0a6c3bc8fc30d151de6266843109951dae03582f3820a040a043c0dd0952032c02b808705e61d2e64b8c7d0e8b01f43a1c03102c64112235c6dd00d6040c08280c50e2e1c6411481d1004a1b9420e80cb0d160a6a1b5c20f1941041681a81048587336c8148c64857b0dbc64e4105a0ea3282081c00f198101ae00782290e2e1c6418f83d101a2040c656904103a2007c084846b001e310c65687170e3208a40e8810918ee058c86180570952130c26484c71a4a34ac69183d500d5040e18f86b902060f4400787170dba1c6437384c9098e0af41618cb7020a40d41b58c98857b003c26481b1098e12a41e880d1063e015c15e807d062602dc3b6888d0eb21d0a161c00f0992131c26181030e2e1b7438c86e7058632cc6aa9035192e0dae2ba8547075a2d8a161c2c321c2003c26481b1095203141e880d1063e08a402b87170e320dac81a81d1004a03ec084829b0cd6170404387eb0626219c6868c8f18e61e042a3916886d70b0c870800f099206c425483d101a20c7c654831303210b0e00784c3058633d41b58cb28587003c26481b109520c7c11487170e321d1481a81d1004a0b4c1618313062a33b2161c3d500fe0f440688057010e02dc3b8887f0fd20b0c2104745801e13240d884a907a203446538315010e118e3388cbe82070f44068831f001e08a438b8719020632b482081d1003e0424235800f188632b438b8719045207440848c7702c6430c0d080570952130c26484c71a4a34ac2318d228dab41040e8801f021211ae36a80cc82070c7c1e880d102061ae2068c00f0452036406880dd19a631748148cb68207003c26481b1098e130c2548103062601f41e8831f0452015c38b8719016e1db43b8888d10fe1d643bf874308d632dc082903503a2326407d81090a8e45a46404743801e08a402b87170e3232c481a81d1192a042463d86018062411a235c00f0452015c38b8719032232cc6aa903503a2325c07d81090a8e45a463e436ba06a068a081c3d1063e003c11487170e3211ac1b590e11a1232a4081904103a204243008d150dab03a407981fc8c03003c6549035191e1c5c38c822903a2042463981630062068402b84c30992131c1798d0d057a118e231806b8a8e01ac210853f88d21d621e8c4bd16b50dae18f86b908d60c7c00784c30992131c1b582bd05e606c418a83d088d7034406e8cd087a301fc254831f001e015c05b877110fe1fa40c88cb7020a14fc81a906919310af600782290e2e))) (q (ReplayFast.packedGroup 6 0x2236012828e910f0df41db487f879a108a43ec4b9058521ee111810702a921e6195810490ef3edc32d44ff88121aac27f866090e708d43cc875d226921c63ae910887bb0f7c1ee86ee90cf0ef439448618f5e216e410861490b320043d7485782be44d2038c05700e1214603c905a845301e4114477580b61dd22f6c07f0bd91cf602e873c909f080c82444b3896641a2425c7191f8d021e0658086834701940d148458406458a198c4ad066119be03c866e90871be47d2406d80ae01b2037c05700dd196e379865a835701ec0d5408b80f2022a0d6c07b035906ce03d81b2884b0174212442380ba108a233c07f08cd108602e842088530174214442780ba109a149c05b0525053602c814c88cb01fc232408980f2022241ec4d509050d7637b835c8a471bd429145278dea149a292c6f50a49148637a85208a3f1bd428f46578de6195a32cc6f30cb11c3637c870c9077221c43b4831910e213a40dc88710351f3644387cc905f221c42147ad912a1eb23fdc8950ff51ed644a87b48f1f22543c7482b90fe215a40fc87f103d1f3e43f87ce8ef721fc3bd47f1911a44e239dc88d0e751f6e44687f08faf1f6c3eb47cb8fb61f2a3dcc7db0f711e4e3ed87928f0b1f6c3c24821907a20ea40ec83d1055204e41e881c901320f44094801907a20023c8c83d0f21201e4388860900b21c442847ff90e21ffa3f9c87110891d36450874c8fd3228442d47e59142212a3ecc7d910111f8e3ec87e28fbf20c442c47bf90ce20ba3ddc86710411e6e433879a8e7f223c39f47b7911e1f7a3cec88f0f391c7644e871c8f5f226c38e47ad91261c723d5c8910e391e9e44c871c8f47225c38e46d190fa1b423d0c87b0da11e7e43c86d08e9b21cc36843178f760c5a00ac74d00291d1e3a380148e7f1cfc00a473b8e760052034c0d900ae01a23c4c6ff20151e1e380900e8e2b1be438a47138df21c4a3c0c6f91f55198e37d86628eff018c7bf429b80c60a6a1ccc719073114ce37e85328baf1c5c2eb45d98e2e17622edc7170bb5175638b85d482ab01840aa415d80c205720acc06102b1055e03081568cc31bec33046698df619a2332c6fb0cc9199e37d86668a731bf429c45358dfa14d2298c6fd0a6114de37e85368e1f1be4387439b8e320e6a1cbc719072d177638b85dc85671164159477d80c63dca3bcc00f18491dce0078c208ee3003c60a476f801e30423b6c00f18691dae19590ac8ecf1aac3944069a1d601a20c3c21700c2061c47f475785de1f243a9c8710f6d11ae23582588e97018410b818d02a91d1635783008e1b1684380870c8e870c3c36ac0df066518063df87ac88d71ce47c144638d5e127a21bc6231f5901c606d807087a3086c31082588587019421b42bd8c0a181c28485da856702bc18e90d28353179456b4179911a1e1a057c71f078602bc81a800f02f20a846118367182905e6057819f02f206a46214179a06a05e2081c49f014102be8668103015e003c1508c168207040c05790cd001e0a846114103a19a02bc15982a102050ace057800f05660a8461242b3815e0acc15e82a105850dae10b80cc85e700a420d42c387020b0c14e800f183603cc38b871922360cec68a904f0992304c618835916090b0e00783d1185203cc38b87210e323044251847f16b230c410d84c91a290af605790e1001e0a8460e4237886615c2114c2e501aa40b205bc773016d02be8668229015e1d5a114c237015f446c05741b18b6a18ba0d4c36919e1069e10b83c4834703dc25c80cc832303dc0adc4bb019902be057815b02f30d941b38c8c82c703bc066415b99e20da46494105898e0332057c0af046e1d5a081c00f186d02be030831f056603cc05740d180c2056a057c0cd063e021e37286dd098e42a2035c0cb076d00c62649050801f003c85f871904520edc007c00f04521c5c38c8031195a0744013806b1a4a11e4261875680d7003c0188c43195a1c5c38c822903a2042463b816300d6069c861807f010e33c4870876b0eae02bc068821119be34aa068c057208902be25484b120e2348a043c07f001e00c46218cad0e2e1c6411481d1021231dc0b1904103a601ac0d390c3211a1d6c4478767010e08441018d2b199635648148c5108fe0222043c06b006234440078c43195a1c5c38c822903a2042463b8163034e42343ac888d0efa1db4186807f01f6015c05b814d095212cc29d86091a5500c6035800f0e2e00c47e1808721c21dac057810303621304068846a82071c5c1148719020a040c0e881a7004e042423c84a900ae343c65087451909041600780d1a06a3302057c4c31815021e0358031189e021c0828c4f0206021e38b8fc3001e08a402b84c321ea333c01383db0ea632bc6558cb1194e32a401a80db00da1d64446879f08c641b2018c087020640d41b58087015e438408187170e3208a40e8810900d6069c81a914f01a2015c0bc8c9718fa341c018816300fa064405b84a90f55064602b8ab082f3021c05790e102061c5c38c822903a2042403581a7206a453c02b871f00fe05e405b84b3095635dc8358d6c82f332843b6888d0eb2015c3008c8481a3021c03580af21c2040c81a81a706d6040c38b8719045207440849035229e107489d805701a205e43a58d0682f31c5c38c822903a203ec81a914f083a015c36e86e700fe) (q (ReplayFast.packedGroup 6 0x7ea83ec703046d41ee2c98cc49e531c743c981ea9c670b7c16b8e329c4b389416d8f28a0eb18d432c50718c6a0ae4352506f88be1712836c58720d713cc29050699c7e37b40eb8e40a0cf13c42be8520a0c705242be81230a923f8429050618a06176a82fc5df0b8d41763d3905b8eaa1b0282ac8070fa921be43787a6a097169467a50498f4e1fcc32b5047900e1a92620c4b11881410663c86a4913b0e8444e503d86760c0a81ac255199140ce2f185c6a05314242ed502584920f12810c83b1149407e19d83c8a03b0cb43624c87990e1e8a807ccf70a3d402e3788c609ff71c042d28fec9f8f1eb4809489d857222727d7c6ef04e20e727d6c607017613b27b0c6210c0d3d5607b84ec9e270c5410990769e17011c7d54f099e1218343098f0a9e133d543088f089e233c4c7b086111e213c4e30686131e253eae07482f501413e960798f99843203327bfc0f31ef7086c0664d6780c2359a7b9c509193935f631a865a9aef1df41544d718d8635be3aa8888985330a4210416f9c0a05bc6f64d6d9946171a6b3c0650ad9358e07a80e71c0530d62568c35084d35760178d5b88fe02226acc04d02813556343829a9aa3082408081aa9a9b20843d74d49864603326a1c0fd020237ba69fc49b09d9016602c903c9a770cf435780930605180618583330c02438a69cc21d021e057269ac6a51a670eac698c2b1072d34be17e8d2d81d20282695cf7b0e5d34a604d81fc9a4f16d43154d059a0a0f222b9c4c90ae5349623e86149a473204690c5e5192e202a68fc5b90f0134761d590309a0709546814d0596b618ba659c5791ff532863198658990313c42bc8520933f19dc3f2883e92c313c44b049958af2179486a898d8c2e208445449618af243542908951901e2292475c5b9032d235e1fe802a915b14242eb45b78212072209fc145003204fa176c2ed11d6320465988630b6e32cc43188650f2601ec03c82ed11d607ac08d8801100e25443d386f512c116de3c8807905da23ac03d81e903d632844cf85b7115a26322dbc2ed11d632844cf85a90b6e258409188d692e7102433048ad84622652176c2ed131a32844cf873512e622b4682497d8cc20fa428f42ed80fe01ec176897d192220a44038cb2996f1ba4330495180fe01e429c83e9080e121c4a8497385da25f4650899f00f601fc2bb8737196e26342f18c91103a209445488350c2e08ac68e89610b2e25cc5bb90d49a3b178c2bb807f00f6324441288350c2e209c40d8ca1133e13cc6458d1d0b4225ca68ec5771942267c2a48161132932de650899f05da25f439b807b00fe09442ce85a912e625842f587ed103a22a45bb872e932b16e446b42ed9942267c37c871705da342249bc5032021242e40386a685db01e403e8725126e26543568cb31216219440387b9114e344465b82ec9a230cb4687c3c313370eac396493780fe01f449b86af133625443538863100232844cf807f00f23154243898d07d20fb44b085b31a1b140c2984937921632dc3798f85121601e403e82ef04ee24da685c4e51fc5342639b87289a0f03ac2764d0584a2340e317862b07922d6c1e24d018a621b847f24cff8cae33f6417885e99f71e9c3aa86c699f303ac0504cf790121eba67ac7011fc933ce2f1861699e3140c2994cef84aa1ce43174ced857e210432b86cb0a3d33ae27882bf0a3d33a62818536996701fc03e8cb299cb1bc43d64ce1813633760df81fa99b71eac66ac7e90d4d32ae65586a699a71034668c5010a69333e206853899971ce43134cc980ee0672663c7a7100e1aa2662c5010a6533062d38530997f104c3334cbd8e7232e638c8728996f0e9449b4cb38d4e266a658c3ab195f1ce412883c4995b19143304cab8fd21fe2654c5a30add329e41a861499430dd449b4c9d837e175a64dc40d1f9132664198c979ef21caa64ac5c919272074454872a9923178c2e44c8f8bca1caa646c07708ad322e03d807f0fda13cc644c827190f203c2904c8591461caa640c3a7126d1d9e37d876698fb04e429b4c7b8c8e19140154c798fd21eaa63bc4cd0c2931d628185d498e701fc03e86a698e31b4c3944c6d826a14ca634c12703d5319e34e870a98cb169c313438b8f560d143e8838a98c333543854c5d868a0e2a62ac07f00f23122628c07f00fa311a627c70b110a217a625c33b0785312626a8484988f18d435448ab8fae22ac396438d868e0eb41c647ed89e6172a3a8c3230726435a005c05b0fda41cc3a8907700160a4a621c0e7019931061ea8c37884630d629f806c82b7086c07a815a9863036c0364c2b806a108c614c53f22113096020809e984712f435b4c21821e1d2a60ec5fb183714242ea4c198d5e129260bc5d11eed305605f80bd0d71304e2da8628982314242f985d48aaf05540ae8557033919f6013810b021a0b0c33e86830ddd3036019806e914308044504c0b89e61712604c4c505852e4e3e3835c96df018411180cc96db08940aa436b80c20daa438c8710f312dae017910896d308040344b63876a03325adc31d044e064244cc22711312ac61dd8728955f16542809010928b0f3421049018eb244d247fc10702b91dae11180610ed5228601781d700d12276449838491371324448489986563eba44bc4bb0c0d225640e85c491271f443d5489186561aea447c7250791) (ReplayFast.packedGroup 6 0x23ee7c282ee91671bdc39288f9121e314431a885f10c6201c417880f103a22cc48985cd8d3a1732459d18d11f61c3447e918f116616e47d1518f824a419a8c6c07b00fe44bc27785030b96240a66ac32d079117363d383550cb10bae175919312661bcc2e6891b0d5e23dc49e8c510c6a217c3f4918d105e196417187aa8b9b17348c9893300fe01e424287f90fd2463a2e6d1931266173403f8079232a246c26a892d23221ffc24383e907da335448f519585d61afc379807f00fa1abc47b893d18a218d466d885f05c620bc32c5191914e222417586bf099a1c948c8519385d61c9403f80790d5624f448d8c7310be218c40388851002229c62a8485125a133435f9191924e189c2bb85b30e16250a493c5df0e55173603e89270b9a246c8c88829100e46528c8c927232624b48c8891f0b4e1c9403d807f0b96172427784f90bbe14c429989230c07189c31581870c0517368c9892d124e464448f85a70e4a01ec03f86ab20221394499893d09de189c62885df10c620742e6519180f601fc3f68829100e464403d807f0fda20a4403807d232b3e2449e5193924e01ec03f9193105232428c9c7ff100e31548c8c91b0d5624cc8c7cc51127946262ca853099ab169c68647b38de61eaa175c07f00fa24f435382eb10ba4622175c93d0e4a01fc03c807d231a24cc35686ab11ee246c3d982eb04ea335417691050d36218c4a1880118aa210c4964cd58d56246c03f807900fa190c33283e91956121a3d9c07f00fa33543d9518d8e4a1a5c34e82ed1fd2250a8c5c5ad1a01462643586c2a30f168c2b651858dd61a428c1c3cd0849460606888ff03391cf607580a2800b001439e517f899245f61138604a2f701340a15179866a0a3a5bac69d0d362dd28bbc3ed1af945d62bd84f10a9545ce1d383a9155545c6321868a8ba3045c2e84c2581ca30928b7c5030bad45b611085b6a2d71bbc1ee91698c9600aa80ad0150e55459e2c2900aa2cb0e741db4fd384d63f4a8b1c03f0caa0fda87bc4c10ba6181235ac26305351ace35980cb0d69267e319899f194106ce87b81b292db36340b68e4692b715f42c08583177525664b6895b0afe25624b6c5850af625b28b0c6d90da615d28afc1f1013d4576279851ea2b720d430e4d4d9a9a18728a9c211229b151c0a641db806e076c095507f8cc23f8637485369eb735bc3604ee780ca018437486df0ae919be23d866e9db30c4483f477982d6080c11d42b385661de2720c6430cc5376637486df0ae11a4e31986568d1f1a4c36f868e9b471abc04d84a6986f0f5423240058026001461b48d58456064a45ec8bd0e6e454c38786ff229e3d6c2dc88d492e300d488483f70f6e1d6a4afc06100be390245ec73722a622f4266806500be16842d6845107d2454c2bb80610e1e1bfc8a78dd9229a368c4af867102da3b9a4afc95f12e213c40a48fe09b47018402f83691b453766032806100be37640b68ed8a2b31ab43945157824a149a8a9c8bd099a454a8aac4f10a3d454e032805f08a930ae1e68c2aa2a31c048a8514b818a030403280610c0e452c302515180ca01842808570a29f031406087010c0d379e032806100be379c6d185411bb122f645e8780a29714242b8514782e2364a720c98b1c8205d4751c1691b093906030898b00be36266c981651b11262e0be817702da390245ec8bd018203142d086070b5a15dc030805f1eb6452c4c5895f12e23a8c278822b228d4536031806100be37240b68eb49eb70314061806500c619ac35d8f439e863d6c3388f6c917b16e445e514b818a030c03280630dfe1ae43494f3d80ca018c0308ed906d23cf245ec577018a0304466873721621b8c38088c70c0e22f41d588c98e5e216e42d88a8917b233406080b900c6018476683ad117a0e641e2819f0456096430d81bf106a232441290e4a29306fc0fb51478c3644fe89f8fd69fc315247f0851ea28b1ab4334514380ca018c8a0c6430d2144fe40b8832a27b13c489e8fe11fad44f60928c8099871d7c3f58cc308411cf639e8292a27714c40a045d18ba2074289cc5c3036544de2368c1ca26710640268666a2631e9c40386a294f3201c4144a09a26228244d9812514f128260908127141144c64ed8a5b02462c9a43ec45310fa115a897c5ad202144b631a8656a1b31c9486c512b84323522890c5e322421b2c894c6a3224b40e439551218bc6324c887451b8d96146c32d51158752445288fc1f903ee011c050511d8c86198288cc801108d445604291138f4e1ffc24451118c6a33fc351510f8bc61712883c635107e1fa4351485990b220f2882c63b0d45440e357809b060544061ff8411005543f602580a4a1eb0f0c877c32d0d8543ae417886ca1cf1bfc85850e38e6e16c47f250dd8e6e3cda86dc3a90f59434e03b82aea19f202c40b8548a19b09541e24ed19da20d9475c4f3b9da20da479d50c38246419a860c63b1f1542fe37a90bb868e428a79bc5b91fc93b3676683691e6d0ad61ea82b49d470524751817d1b4542de26a8860a1631cdc38750af9a9a185a67ac5b31fc916762ce8cf4a15709540cb50a984aa0f22853c4e50c5d42967bc872ca1470eb444e509f87da195a84ec7a12133202428f50958b5e14ca849c0770b4610cc229508f80ee066a846c3a3034a1c743eb90b88f931fcc3e450838236))))) (q (q (q (ReplayFast.packedGroup 6 0xd0c1ae52518986033247dc08511f5241e0128027120d493e04287af1002121a926c049013d492e3e4835ca487490c1ae5249896e189a923c4b70c5949161448300a4871b3c29252418f5e20248d1523f855e3094183523d833e22b291dd1010cc148e628881c70bad43de38090f6a46f12dc239523599ee149a919cbfb0af22f72918c3ed22a948be381868a871f0e3c377522d87c212fc239522b8dda0e6253fc57b14fd48a62bd8bd6a44f18d4912cfb70cb1488e04c8302a26318d48985221830e15b290fc6ff0d29487605f8478a4373dd4298853307b64866098802a989f313c88252178bd6421a90ac3791455484e23c84b7094d48462f58bd69f973f2c3854bcb8bca2f2a63ec41518f90bd617a83c0a41f217c417912ca41b042409d520b8de21bcc5a852098de21bdc4a052078e023fec7e1856b0ada142c286847901920552902c025004e0b4c0658478994f20946535203804e00740a051f1804647c2900c275200147fe6848bc6a3fb1ba434551fb8a1600aa8fcc5270a3e0d6428d51f7a39e2d2a11fc23f019947d61238140a3e706dc0fc51f1818a11e2727c3e508f1299e5338e4ea3df1c0c2b551ed8e0215aa665c4e51995464e31d9192a3d7202442351b9964646e459551d589e616148d791d5104d47a6286802aa3cf1a6c38551e58dd21b7c2b551e3900e0eac8cc51e1881244728efc69b202d477610e810f0395476e1f4911ca3b31b3c2904fe79ee23f9c64051d78d3a1b0a8eac80f06ae14828e9d1c517e947468d784f30b0a32228e7d121168547361d591cb833e0e628e4c6432365471e3198697209147167c691aea387067c1d5883b06820e628e0c2311ca946fe42e91bd90d61b028ddc33b05120c1a8dcd121164946de2f0913ca36b1c042d0856aa3671bfc34551b184860f128d7c4f3221d46b6015834d2357143437751a989e61fb47f3851ea34f30042f18bf48a3b147473d51a5904620ca8d1c5850a4d46068c0819a98bb0e7c62e4d098df234228c9d19311f946862bb8fe4a33f435459b519d8d4e466e4039199914e1cb28cbc28d0ccd4656272862ca32720ec42f51918de21bd4596518d842a03328a8c4090ccd298e1cf83a714c544e61ba8c00a1ef15dc7f64c4f8d36313a533c39f074e299a86cc2890cd133f667e8658a0c7220c385503b84560f02800c33b060d3eb63798e529f4b15fc5014f298816129a73dce511cf6184473f438b873e0e2a729c635198d38ce37a83a7024e3ca228ec5771c6618343098f090a3a394a719ce331ea6183c7834f6196120e8c52d4f138b0a15e459c4e7d9042218a727cb0d0746297a719c51d1cfa183c72748518b0a161c4f04557844a155a06ac0d510a1267e34b899e998703746614e259c66389277bc05b1e253bd625d8fac986b037461a467d898e19f26aac3a32001076e07f81da9a7f083489c4c79863a3e9262ac4f120c5305e10d8f60896701742594997844243da4c7c2232075262634b8ca092ff0ca46aa48438e6a210a061c719018603040118717018a11e41db80ae8b9b0e7c2e645d1844217424bac59722a1167639a859c8643088460b42cb86420b2a17ec2fd121e02824b2c3a505de1ee437b871c92bb09341e3494f88ea11cc28183db0a6d243e00d801d120f0b34065847291fb18ec35448e9837e176246dc1bf1167175c401c6ed0739173603d807d18b90bf605e80bf059a00a423942f985d6173403d807f00fa22cc40185df11fa17244bf88db0ff21ffc7bc8839129e0e9448388e9121e06fc17e898f09aa186411581f905f2023c77a8ef7098234fa17ec5df04a207e417e872f075643624a7c8db0ffe253a476c4d50c29236e459807b00fe173437b872500f23154242898f099a236c317822b04a2241c47689478e3a1e4c0f448fd91661734392807b00fe01e4414882d0ffe1e4c62a8485131e133446d862f0456094447e491387561cba481c69d202923a63ff894690070bac45985cd1006263c62a87fd0ff21ffc4078f791046244c4a3895d11d2240c0df8f730bae1bb41cc83ab21aa25d2474c07b00fe23a44b283ed0fda25fc0df8f730bae25d427785790a3d257645985cd18aa1ffc4a389130ff2208c03d807f129632444bf49038dee240c1d287a6920701ec03f8c911205251e4a389538dee0e7c3d3494f8dee1e9a489c8b30dee1e9c483c3a711d9200e17588b30b9a1c9403d807f00f2236c313862b099a08ac128848510061e4c47ec8ed074e07a246dc8b30b6616d44d2837911b523a6356899691671734392807b00fe01e44598913074e241c3568c7310be218c4428801103a3154243848507d213344a788e907da254c4ae88fd0a6213bc28185cb12f523f62bb88fd18ce264a4a9c7250c5a189c12885770b66319c479494f98e6201c4538926929b169c31749078e4a01fc03c807d11c21a9c43188071002229c62a8485120e133412889270c5923a6474903f1311252e0df916e922701fc03e89098d4e1bdc63c48fd8b6626241f685ad12b922ce37b88b291f31e9c3ff84848b9b1bdc03f807d0b9a1ab4355895311f20e9466d45cd8b9a1bdc4a786af1212265c459c3a518f231ca2e6c6f70e4a23f445986af12a6314431a885f100e20bc40789130b9a255a489c70d129a1e042d685b91296463c46048fd8dee01e403e8277074a) (q (ReplayFast.packedGroup 6 0x475496784810dee11645dc8aef1516049c3d187af101e2004908922d1732021424284cd06ea300422685770b4214842788bd6a4231c6435583751a1230028eac481027a169646d89070d5649ba09ec48108b216941ba91d508ea12dc26186f724222e5426a813d074a4b84573413d8f56474c7bc88230e6e46bc386813d0e55484637b8ad322d60e9444f51d58b4a1bec38c86ab0e52116439b8bc724f62fd28b5d2dd176144be1d28ad323aa2b9a2d2cfc30dee11645dc8be715de13cc1d288950f461eac5eb880f10461fb40cf912f06ea3004380856b0aee16942908125145544be37486ed07c6212c23b86ab0ccd3cce38c802b069645aa240c48112964b3c37e86f708b20dd49088f33225e0fa420386b10f5e200441e92a717414aa642c8a6ea54f1cdc65c512f9e660dd4240894b259e140c2eb819f0dee116429b853102364aa424085030a6e046c908837512964b3c89786f715fa301413b92549e670dd4240894b259e140c2eb819f1e65484620684811296140c2eb837524224b3c0cf86f708b214dc298811b254e4aa63d787911002208495f81e704624ba495492d115f94ba65d085b113fd4afe2bb8a6f152e13542cb86150bca2a02953c4810a06252c2eb8375254e484295ec5e520054a9e28185310d5615dc29b811b259e067c37b87af0f22208495381eb0102129c26686150bca2abc8978be0a54f44bc54b5211a59e067c2818f338dee1164600912f254d120638c84591f860dd4799921108ea11dc05f84b7098600a400e83e307b60a3c05086b1257a342424052bd8dee2f9c5778c01074a4afa908c40724214aee37b92bd0f461b2c27c882f17b62b7413b865aa4230dd4799921125d214dc95d912f17e94aee08d8459225e1bdc57e8c05074a09dc3d187ab1fba208c95d835ca5d3116437092e917ea438c1b98a22a5d3140437084ef0dee4af41d28afd15ba438c2f1910f13964b8e413881b1fad48461ba8fc30dee11645f38aef18020e9495f837518021b8487192d29e673ccc20991ed87b611da799cfc324223ccc23a8477096e130c1f186f725c62fd457391ed074a2f3c973c7ab25cb179464b52e38dee4b7c1d28ac709aa4b862f18f64a5bf1eac7bc92dd8bc61caa799d2111f861bdc7998bf515ce0e943d58f790e5617945e792d98a0247b2799d2d90a6e14c408d92dd074a3cca96ec5ad15f93cce37b87ab10461e8c7ee86ab08b2443c367835d04ea3ccc65f52db9036209a96cc6ab196d48467e186f708b22f9c5778c01074a484423b83e3257f47b45eb889589f21ebc2f58894a4232f9c7e186ab0f5a228c65b872b23da484295ec7af103a443a8f8c6ab082647c47998660a3e3104c35591f10dd21bb428285070cce212c23c80c9096e072c95f82831ee93cce20985370d5647c4375864707ca3f1423c8109019212dc95e81ca9e6305542ba448197ea2bf46028ba104ee3cc42f184811e654b5e2f19086a5ab08c40f352d386e628aa968c5b113954b3e1d383a514954b363d787911002079c3098482a54f2e6454592a715dd4abe1d28277255d2f2e2f18bcaa597140c89751ed8b2e47b2964c5e525294b1e7ee92c58d9a0d72961c3a514994b062f585e317b133fe31a91050d3233fa95fc097082a129a95ecc7d00560f6c25381f30a6d3f161ce8fc50731291e1d383a5148d4aee367910ea5733e1c38552b78d9e4a9295ac3ab07354ace2f58bd2a563067c1ce52af8f464a967ee882f06ba4a9432d52a987524aa2956c6470506198a955c3e91af94a9e3d780850f22200495352a9810a4a9e24381eb254b0fa408d8536a5472c640428aa4a54344145ff529f8a0601440268536a39b4734397529da336441294dc6e30d214a6606682cd1c570ed41cb4481890238aa94bd1fd0ad54a568929104a1334264423436386c61522949c3a50f5d47e61bb89da9e6309dc7984b958dea2b1c5cc91f917294a4637a8bed15ea47e45fc5289849207f28fcd1af121f0e947c643538dea2b9c5a08bed17ea2f9c1d282770b0a243c3d787a7251220243f9835323f2146c3278f8aa5132b9c5a08bf517ce0e948b3527b8dea4a2457e83a523a5474608d835c91fb13cc37a863b220a23f442f88a31076474439648fd8c7613cc37a882510ba21d43f6927b11f94a3e158839ca51b13cc807528b87da33b2940c3a525014a2637a91af23aa3e32943c51b1f154a161d2925ca50701dc22a51d187560d041cb4fe788b22b9c5778fe715ba1684903490f8dea474413b87a31fba20bc407835d0d9a1b3c4878658a3a32b9c8e88aeea4f70ac493d528184ee489a93fc0e7013949f636986d70d1549ee0cf8341073949e62a38e06a4ef0ac462342e987da217c431882f100245dc1748486a4eb0d0c3a652738b0a2d1a938c5e5210d49be91c846d037e236c2eb86e90dda212c1cc86670646124c20b82cd03f247d4010912aa4db1bac425526b86ce1522807c6f5201d499e37a92670f5d47d604881f923ea07ea8ecd1d906b949a604081eca4cf20248c74d339a661cb2932c70324c710cc2b55119890e446432d526184aa18aa92fc6e3216149761f686f50f5e1e8c7298801105e121c16f9176a4b715ec2c28bd2921f1c242904907920e243c17e81bf03f207ec1248140a4b315dc3c05257905e45da7edcfdb0d2149561a18b92a4a7) (ReplayFast.packedGroup 6 0x473e5ab8b43163e117c8e751f796ae2d0c58f845f23ed2fc63558bf10cc219a43758645109607cc909529ba4320e62948c9cd0b022b7a944d219005649b60dd8fc4a4832ba48728adea4330d2c1a6802aa427484c252431986320b328fac28b0cc94626158839a827b04f4281894b037e176c2608a8f0c0e47d48c4521186e623728fac413225f0f6c2394f5b8df61c641a586470ddd3cce22f91209a1f14048c44ca78bc2329c7b8413d881a04f2680ca251f6a2f42563c7031e652b167ad870a946318ec4bacd350e5904f61ba8a310e322b1409e83a515d2342439b8ac70d562b5c56085e50e56135445488210c2a15dc680413d958a0dd451886f7027a4b9c37b8975158e2e2426a87a70f561d547bc86c5065a1cdc68749758dee260c5e8871d0a021f2c29b811b02722e64332827524a504f609e86ab094a025c4ba91f5117a44ba8fac983225d25d609e86ab094a025c2f286611732260c4ba896a958b0dd4518813d0dee178c8ff83a5242247d4890845f15922b1c55f84f906861cac45188a510ea206c31d8fd7158a26f437f90e2a3eb32648fa5211874a2bf4903c5ad0f0147fe37b92dea3eb1aac7e884a5099a18542bb85310a721ba437681f3109632fa8f8c5e50afe216e42d872aa3c30de451151d5826a16bc29c51c98e4a01240508d2f12b9471634d8fcea36704d4944512f97321982518ca31081a44ba8b5c72d07560dcc1e28249143944be1ba8be9225e14e42d8910ea25f04d4887c37314393f9e80e83c697331ba43238645243214da518c40d17320dd409e8fe7221e0e945788ac3158e117c518510f8dee1e9c3d588071ef2208c8418b9b158e241c5c5508388be3e2439686a305620eac365839b033e3e027f3c6ab094a3d4c0f98bf09ea71984936866897e31aac83f4be589de14c25edc72507892f5618c83c097332f9c1ba8c01081a2bbc1d286f7158e2f5c5cac5eb15cb325c3d54ac78a02165c2984a938d361b0209ec13d0982265c3028a8f818e089c7ef4a8b8d564782240c6fb0d5632e209ec13d08b2252c7e1848115162a3c96c91f108ea130c8e4912115ae4b245724a8f951612044a5813d151e0dd45744a8f88b24482545c13d12960e9437b84590f4e1c7440387cb23e21a8c23b86310d9a0f8c1ed853702360d7413a866495031eac41187a7100e178c648910f033e1b2c354908714df0ac495a4a4b8d56104c330448192963f0c22c848115c20dd457892d914632b644b1c4f90bd6324c2e2490d88a20a7c3474481929604f47e186f708b20e943d387ab100e3de424092d921ce44145f28bd5120f17ac3954481a3e211dc1f183db0a6e04d41ba835386e628b2114c19f0b9504f611492cf027a120437b8907121a0d4c52581270f46203c6408add06ea2bf41b98ffb13950d4e240813d0452241c48692cf0dee0d4c4b182770f464b3c7ee882f131228c4093925294632a4c8738a970d3a459a4b1c6f7151e049c3d187af101e1e446408bdb0a12175c0cf81e7046228c47fd837518090d4e240813d0452241c48692cf08b20d4a486d2cf0dee2bbc5458bf906ea049c13b8c010f463f74417880f06ba26243678bfd14de1482483d2cf0dee2b4c5df82770f4620bc4c48bc306ea439c5e348f983f607dc17e846d18851d4e37b87a30f4e3f743a9835d05de0204841471382360c8e11581f6845304f42408713120e0c8c11483e307b6327423a88f9096e0e9457a8ac715ce13541f685e31ea523e609e845912c64a441f68b948647120438989070e320c8c1d2890d150206fc46d846d0bae3f6437688f907312a061d28459225e2bf46848fe7092a046c09281fd0492272a191c481150206fc46d923908da175c37683991f8a0c8c00d802123ea2d8a540c459090204f438989070dee0d4c8e28ae686a71bdc94887a30f5609dc4178823131246bc5f890e706a5258e09e8a8112c62b9a540c6f708b24a3495d85770b0a481c8e949639f8611644b184c30d721acc62b847907660ca41f2929b072d258e37b92910f461eac13b882f1046262432d91af17e218c48d98352920f1bdc56983a51502236c4b1890695031eac7bc916a92c7258c0df88db08da48e42eb86ed07323f1400d91f511f30ed46a44713827a12045dc8aef17f20e9413b837518021c4c5cc83ed0cba1a5c44ad0e717f91c4e5778277074a1bdc22c88f917ce22543d18bd7105e16844c4871317f923e60df88f90bae2ff43768989073220fc1d590a494df15dc38948f98dfe06fc46d846d0bae3f4c62b86e90d1904f654092cf027a0f6c1f484810dee11648ea847723fe23e422c86f7259e4aa4093924114dd47fe5778a8b249e2e628eac40902792a0609e83db09021024114c477120e236a09ed1d5259e120437b8459027a484411488f906ea29be91692cf0dee11643d187af101e2004537812723fe32045408a7b15ba14248da4a81971e3fec1b989fe94df1ebc4108a9714de1cdc26a870d150249ee2bc85e50c2947fe57e8ba114f71354042848491f32b4c5c28a7b09aa021447c422da0a61142114c48123aa4b3c09e92110d560dd48ff86f70e321e8c3d7880f0f22342454b812719022f84456819f1c66079c040822d094e133411449a184ea4952114c9a10dee1eb443587ab1ef21cac39692550d8a179c1d78228a3ff1aac38c91fea423))) (q (ReplayFast.packedGroup 6 0x6fc1f785df06ea2a0469a83a515aa2b2426a872b114622a43fd88210c2a18642bc822b17aa2b7a69ac6f715c92f560fc85090102176c22c848495031bdc578897d874a2b92401c5fb08661c0c77345a5898211ca22ec11b03ed0fbe0df85a50bb10fae2ef88e88107144c09e808308ba2c545918b3b1686161426a91f1165e215459f86430e0610cc348922f1fa60ca435c84c907de03241ce88030dda0d341f543ef8c8610cc91784c90e0606dc0dd83ef0e06190c2198691124a1bec38c83910dde142c14b8fb9220247d242aca931ade479a22ec08308ba144c8fb44f58c86464a22ec513010604f48c8845d09ea21542c284f30bc61cac45188a9057e20944108521261a185c08d819f0645215609e8b110a33117c8dc44f596562c7497b84f30b0a135430a91c5106a20cc5a982bf104a3de4321852122ba25f4986872f02360fa40cf83ab0cca47240fd445d827a2c942798b49162e117c977845d260e14641d5929d09ea2d1c8bf91928a332d241cd8fdf07323f4c19283410dc61a3447e8b4689eb2d2494e8b471006168c953445d9692067c0db81bb25d220a440e8c93100e22a42ef91050e5a1a9c5a383ab05621c0c21983ef872e1bb42b583eb8aea168c0aa42b7824a41b2094d30f1ea60d2c1a69100823f1c0c98c40838a260dd45408b970dee2ba41d287a31fba1e9c3aa87af10122fa409e8bb3010615dc2c38579144a2f441a1811f0a2e1464921827500ee0abc19684d50d89047e3d58f7917ea43047c58bf30c621c0c21986911fa61cb439583ab0bbe4c6c1cb408395d2260c5fa86fb0e32047c27784f117a2020c321870308661bbc7ad8691245e0d3488083290cca1ae414592eb1f71020e5fa8ae90dee0e9408f84f117a213dc27a86cb0f561fa43f28f790f5e20244008983130a26049848bf307620ebc69a91050e561a941a5834d08ba177c15b910101060fbc39f87e706ca108433d4083930a260429381250252289439f85a3049243b478480830911047e1a186f7074a1e9c3aa87af101226144c0864d201e14848608f8b07de0fac08f86410e7e215426a869f0d812a0654083a515e22f545644d25886611525eacf3315f92a065408d2517aa15dc27986f70f563de496e813d0f561fa43d7881d17364c5422f8f91033e4a842ef880325812f5637b87ab1ef21ebc40e8c010b0e28e498685e3033e1cbc1d58fdf073609245ea4d2595021bdc3d787ab0fd23de440e8d2525ba420c5cd4d25a51a1ebc4108c011742474c2f18d24950304f437b8a8117751cee39d87dd07ed4c763218664a32710cc91748fd89e623f4158919290074c1c21987030d2215ac7e98802a6371bb42b54d359f8e18ec69a531988661a423a3c7ff102106ae0d5878d0e8d2a065e38a81170d4c5e27985c6a62b2e6c9378be91f023002989c1f703f6039c050531189e63e02987d3071096198a986c4f3206525ce14586688a271aac289890da60e25ca289c6ab0a2606fc986890d12e54c36355801d012e105c909530b86960e5a984c6f715d24a261d28fc6921b06ec0db81bf0c8e19147dc890d25114c1e37586471f8949be5f484f31775144e28981bf027a49bc54786ab0c0e1024982c4bb08da127a937c6ab24de23a2981c4c10c0d144e2048512a60348641cb42c9804209cc16480cca5ff179489e52fd8492065e0fb8d39032d4bee69c819a995b018402f81988a271aac09e8a8b195a144c2dd870525f6017c43e45138d5632b490985131516092438292fb1eb6017c030819303e619843758fc4a5f71aac9098513012e3d6c94445138dd21bb428986670376212a09ec40d02794be64959288a5ef178c5a052f5968615fc59752f38bc2329c30a845f106e206c8a152f186ee275a8a1cb3713be450c96cc4f91fad4a9e1bb89d8a39f15dc29c813525522d2c59c858113c1462e31d86a4a2872d042f08b36827b04f4281894b037e14c42ed8a8f098216543034ee78d221a2c14c86b8827b04f42d6918b196f14c43928cb697e317942f18b2e827b343c09e4b9987560f02486c6051dcd04f609e8bf1254e04d409c91f72552243437592d10cc21c945cc869b0dd61b8c3768bdb25d648625edc37713b92e6697791f7239e1c2c1d5888b10420f14115861d0c2e135458a85e1162524365f892a7027204c48a192d117b60ecc5cc86fb0e321bbc3328705050600ac21683e708ea43a425b890c97b704e4098839903de4b645ed52ef96762cc458b8b4912c7117c4b14a8188be2a02968c05f00ca02e406292d0a5d710b4348868b07ce0a6487452d98c8e19143218b991f720b0c02f92d8a2871ba48a18665033e212a954d2ed13b2160c59851cfa02e47da8a1d2a70dda1ba437084ef027a04d45f892eb239e4bb495491430cc94aa697592a907560e640f78bdb97b61982976c58b0afe2752953cbf10a6e1bb4964819f254d4b267e281f703f6006c12680a0a54f04f429c85370dd213bc2bb8bf10cc2199495392eb239e1b842bb9143a3ce4b248a18934a5d72cec59892e90bd6324a953c8831116209441092e925524a9c1d584d52392187411581fca5d32cec58b8f8116914b86115832d07814a9e58e92a716294b6605c92d189da1142964c28305163dd295fc21903ed4aee69783c8a55322047bc8883104a467c95390d5165d4a9e8728f811625) (q (ReplayFast.packedGroup 6 0x320459349c795c60e941b989c695c72ccc4ed84f917612b7659e83a515c523e639b88490dc21bb428185111e6e06fc7e2802100360e641d983b507560e7439b83ef028208ac7f288f90aee23a42ef898c8353020c0d487370df2272e3588cb8931b2634397488d9a7205640128357869a3f120d4d21f03521c6c39b83570bc6223412483c507561cbc451882513960e9456e84f9068621d431990e715f1272e59b90e5033e3fcc950488d911a0e941b989ca911b178c39b8b372286277c409881b0b0222a441b86171a3a467a1abd21f035217fc04185e3117a347c5c4902506ad1cc6810872a86af223439b8ee921ce1acc2f18f3506ae3a1409c828f0696099c132839703de07cc1d583c9065a1cc2446c88d204b0d542f1872b1146229442e881b0f720b7454f92d9137122362f18ee921ce1acc79a83571d0a3564026888c9dd3178c87386b31e6a3ba439588a31152209441090b10f021b8c2bb884b0c2e067c0b490e513a93fc687186e123e92e2669c815901a23f64012834d018e032494c47318bc6448422c873110061b1445184cd10824aac25041a9a43e06a2566c579246106a60d4872b114a206c903873717120eac8128acc971306a439888a51036347c566c1a91fe20e945c48acc9fe32cbc5918ff113ad06a60d483a517e14aee22c84a0a43f1cdc37c8083037e212465c84ef0dd21bb4281839d07323f1401086b1076a0eac7e982b1037e1c6c7ec8d4908da23a42ef8899098a487c93d92a1074a1cb457c8343114618cc43a52a1966e2cac389c9950e26258293dc7b920721cc293bc4d51a99497e2f192578dea2b9267ec6f325bd0b6631a86c305b20b8c67e87b8a487326430b4f8d9f1a43928fbc2770ea506a62f181a8a3eb04d42d88532a3a7178c2f28a10a393466c3dcc6350d490bbe13b82ef0f7241d27d7c7191f5e3f12424c1bf193a176c54793028f731ee442451b988de48628dbc133012e07ea8d0c1bf0bb632742368a8f0c0d45ae24a81f8a2a30b8c36150478f4e18d4823513f880e4752876c01b004a0502841d2db0a91311626f8c44a0db1fb453cca790d4504160328104a0c306fc830504b88be120a7f4d2570f453e5622f83ed22ba46a4408819f100e49dc1ce4ac18de6489a486c01b004a27fa1f7c1f703f2011c0a0413d89e2433a094c0bf0c0d020e04181bf121a020c09e83ef025206fc98386fb0e323e543808ffb0a1217ec37785db069a2b027cac737037e2a3c30384c10bb61b843874f7192c22b7a7adc6ab22a13d4e08981589e1344fc30a4d6f819213b25e7d2db1ee12c5622c8f9491fb142c21583e6810723f458a8b491ade2c5404188fd168204f447e8b1d1656135439b8d1f0e1a277c59b858725e52c5647e8bcf167635bc5e78083027a23f45918b1509aa1cdc68f870d13ae2fc42c3885a979f35bc5e7808311fa1cdc38692ee979f2f3c6b7c4810e6e020a5e7c08311fa04f439b8d1f0e1a14645f884f32242117c4e88b1317631cac4068fd695cf12dc23a4acb88b20fa424f451996222c8c28c8b2a9503208c2e348fd827a2a0439b848111fa06fc92f8fc52592006c0128d1f02812b06239801d13ff050498948fd827a2a0439b88fd13fe0e945608ae715a6178c3868d1f15ba44f44e54ac193fe0e94560813d15021cdc47e870d1a3e2ec44df8acd1596178c22f84f925c63dc25d8cf3317132b5c97f89c293ff2b0409e8a8111fa2e2439b84810dee1eac3d687a3102e20d44078bcf13fe2ec25e7c6f70f46203c3d688350f56205c39b870d09022f3c4ffc9ff0f012f3e5e784d524f534d6413880f22b92e26560813d150223f437b87ab1ef2208c3f48b89260e42c43c086e310963f141ce866504d62e3e22482aa97131cdc386819f17122e3c22f8c90971f323c5d14b898e6e1c340cf9311191e42c437186ff14622f32560c13d150223f439b84810e1a2e241d28abd15822afc2f1913d1a3e26f25c4c7370e1a120437b87ab1ef247fc6478b889717012c0fd49ff8aee1c342dc89ff171613cc2908125143217844764b8b975228345c2c4f90bc23f5a4ffc9ff17092e0e2ef857493ff2e3c8db89fe8fbf1f7c34f4aed88be441248cc4110cc923f609489190e6e120437b813d17162e0c1d28ac3159e0d0c47e8ae107de177c39588a515da18ec94a883b08b234d247ec7370dee117c47e8aed9fd22bb25c1c12912321bdc5c14d3589de176a5c5c6f715de0e945c1c7ad114642c4371899b07312436355890c92331bdc094813d033e06fc39b84811a6a24645c183a515862b8422f834311fa439c5764b838e6e067c37b87ad114645ac37b87af103a1e8c407873709e63e042e385eb17161c0482591a11705246637b8acf074a1eb43d787ab114620743f489189a6b1cdc37b8bb917ce2bbc27983a50f5e20742e385eb17ae412c9694b8389e63e04290812513f524665d690831705200e64b88688a27102424f4129810606fc09e85131502200c5a58b1f09aa25041f785df0e56229c454875510421b1430c832d0456223c09448039a6a04f404181bf0a262a0498383ef0bbe200c2c2872b1152208430b8615045613540fb81f9123204a402387252575200e2ef8b1109aa47148f88b2910062c8269ac083037e144c540892b06ee04a44ec872504922f561e4833f223d2a06289813d0106) (ReplayFast.packedGroup 6 0xac41cb83ab0e5e228c4128c9108be2abc5644bcd8de60e641ce83ab05621cbc84388a3074a21743dc8afc8ea7178c5ab8753033e33f4158839707561cbc45188251922117c5e64cfd96ae18d45fbc5e31f0d1d4e3a98b56979b2abc58f48f9932a0b240d486f319fa067c47c8bf717c22b7c31a834304ee0e945e687a291f3178c59c8e8507560e5c15888f899fb178c3798399073a0eac158872f114622943d688f9074a2bf456f863509f22bca47cc8f916ad2fde2de84f917ed2f4e36592b6932b0b240d4899504e22d0c29d83731a0109c60df884b1f8a0e747e98270932b0b240d4890d15d22fd45a18277074a18d43798d1d0f45243628188489167165466243239f6a2f8216ecc97107d0b260d4808305922fec57b8bc10dea0b743768b51074a1eb4451832324be2fba191c92719390b7604181a905922f0457b8bfb05ba2fbc5a883a524bd0b7616481a901062fec5e086f515ee06fc1cc839d10963f145a883ab1fa609c41d2927117b90b260d48cfd059230045788b4b05ba0e941a086350de60c8c9378f8a86471bb44c881bf0bb611649428b9b15ae0d4a16ec1a905922bc45a583a5180218d437982dd24de2b7216ec1a915e209dc37981bf11660e62164c1a919fa1bcc16e8aab15fa18d416486ed06462ba42798af31ca50c8e0d48afd0c6a06fc4248c9d0bb6177c54785fb08b2243448883ab07661cbc06688a31fb209343fd8ac903f20fb40408486859306a41648ae909e6178c191819f17a64c32191c39907560d0c17ed0210e5d0b260d481bf07320e744258fc507563f4c17e8271837e0e74138802907320ed47b985090bf6176c1648fd908e50bf67b88adf02360c8c4ca42dd99fa0bf41a086ed03521bcc16e83a504ee1c743d587cb10460d7408d81251f5e3f6c5fa8a39261a09244e34fdb84ee1bcc1d287a70fe61c743e5835d0a3618d47c542dd83521bcc5ab863505ba2d0c279883b1ca7229496e42dd83522d5c31a81bf109232742ed85df151e17ec22c8e53163e0fb416e925c9ca725047ec80cd076624368c48f8685fb33f40d486f305fa24345ab8bf5074a178c3d687ab1146208c8e6930c921b18d4379890d074a09dc38e87a70f961fcc1a1928706b924360d48b430bc63f6c2f187538c6a3e341ce43eb8b46332217ec6f3037e0e641d582fd16ae09dc3a942fd837e0e74158839907561bcc31a82fd074a1eb472988a308b20fac39742fd837e0e747e9839907563f144258ff12592243408d824912c207e459c82fd20513fc60df839d04e20ac41cc83b51fb20b2423688e90bbe3e1a7f4c43308993f6e0cf8c932619328e2f1930d19461cba67ec1a917762b5459683a51fb633f45d94fdb86863ebe13b83a50de606fc459839b056247da459c3ab0ea706fc1a183a50ea6421c15885df11653e361588f878e5640e43524f3786ea2cca79ac69d05b13ba603b84528d53208c98b42e9a516220a170c4331fb61a3a16cc6f305b21eb43d5922710d61fa436182d70f710b7617486a905ba0b8216cc2d910d6210442e907505ba1ee25fcd20f0f712fde3798bf70c6a2bf45fa83a51f192fde56e83a524822f4e5798826979305247724bad8de63fa25cac70b1f0e41d2575c5890af6284a570c81b0a911a560a4869492bb257406649cb8e8e12224c3c4f90d2b420c2e345bfa13245da0d4c083035216fc34a8bb51fe2289c1b98b448d2b261c34a89ca930f1bd42df81a901062fe45758be309e62d141d283432182439c5fb46958352020c2df8b4506861a547fd8373144d1a5604181bf1fb21bd45fc898717a6468427886e10dd21bb41cc839d07560ed47e98d490e5a11b445188e910ea1314264863b0d2a2fda44ad0a510d116fe0d485bf15de2d241d282771129272e39b86f90106272a44ac6f30f4e1fcc4c488948f6302dc3df85f085c30b8488c45bf9fde1ec40d485bf15c12b761a18f8a8b7f2b742df4ae18c6a2cec5708bc91dd209dc5d645bf8c6a1bcc3d58f79172a2cc41a1872b1f1616fc8984bad86861bcc3d18f8b1a3a13c45d64add8c6a1bcc7748add15462cc479a85eb05ba23e647c872a95bb0e9456e8ad89e6b2cc42f5872b114621048738989168d3ba659d83a515c13a1627c85eb1ada1cba571c02524d92b7627c85eb0e6127fe41285c68f631be438c81bf13fe1c047b985091f5e177c2fd85fd057a0d3445e87371ff61ec256bc1bf08de46dc90c49ff837e1be404187371972212435886ed1fb20e641ce8fc507560ed41d982b10042033423688e90bbe49ea47cd0390f711e1e39b878683533fbc04181a913fe23e456b86f717962b9256bcbcb0e6e2cf457182491fe20f1459383ab0dea421a4ffc1a915ba27fc56b4d1d86861bcc5e6caf309de4a925d8c6f325cd2bd64518c8e95af1bcc3d387f30f5a228c67e8c8f15ae09dc873898917992bce1a1883a95bb06a44ff8bf10de62b924ffc1a9010606fc42486ed07320e747e28021076a0eac37c8737197206fc37986b11fb2352423688e90bbe421a4e3c19f03ed1cc61a1873083533fbc0d447b182aa271c7ec80cd07660e6c3d883c2938f1c0491684730ae200742cb89fe83531c6c39b8083035223e45e58add138e09241e283ab0e5e228c15f882517120e9457a8adb09f20d0c43a863b21ce2bca5c4cb3321ca067c0fb811b026a)))) (q (q (ReplayFast.packedGroup 6 0x3354361480d8dfe09c2270c60909c218ba34ac4f90d291c4e2f584e90e56067c45189c3073913a62f584f91ada1caa1f8c2510e6a16cc8534323817e1822127c1bf07320ecc1da824e84e31cd467a424f810606fc7e2824f0042033423685f511d106c627281b0835313cc27c8baa81ff13a427080cc810703fc041827103522fec164c375168909c604181a901fe09c46028375169d09c619182711f6a020c16480ff0c6d09c6191808305921bc407f827107e216145d78ad1164e178c4be43f18c720fc431b85e3101a325c4404271810603fc164827106463dcc2ef86ed037e176c22c92950bf618dc37681bf0bb61bac371837512622d3456b922d1dcd0c8e07f808304e21bb442482c9179618e4389863684e3020c13882c901fe0c8c7da86368647020c13882c901fe18dc09a85af25f909c61918271059203fc041888d0b0a0fc2446c6390bc60fc42798cfd0c6e20362f183750e56479c4518b4d057e168c03b843322ba0fa4229463786ea47e21f8c375164d0c8e07f808307e20b241918bcb0bfe06a431b86390e270dd4124872b11460afc4128b888c730dd459e46378b7622347718375166605244ed43f1810603fc16481bf07320eac1ba8b270e262cca191d25b05c315fc5d342c9810603fc0d48af716a20e9437b83230dda0b8407f808303520b244248fb506a70dcc519432381fe06a40418af716a20e9437b82c9121a0b8696f8bee81ff06a407f82e122722d22170c0ff05c20d341a583410dda0c8c1a985770a6614c408d813907d20fc447c890511ad0fc619182e10dda0d4c2bb8533027214c407f834b07fa4be21a9c3f106ea0d4a1f8c353064603fc72980ff05c20d4c19186ed1e2221221a9c1a901fe0b845a586ed06462bc41a08fae86470b241ba82c901fe3cd455140ff85c20d341a586ed0352203407f83230aee14cc298813502720d4c2c583fd11b248621a9c9a311ad0c8e1f8837507e203fc40682e106821bb437981a915fa0e941a98bf50bc6421c7b887a306ce0dcc365881b147215241914353901a06a457e83a504ee03fc17086ed0de606fc4248c9d0bb617ec1a9811b24a90fc607f880d05c206a45ab86ed17ee06ae09a909481ff203416480ff0b0a0dd459540ff85920dd417082c9101a0d0437981d306fa24f449c8b2b12062d0497b84f30d3a1c2c4418881057e209443a8ced1ef2148498686370c720fc439780ff041606aa481c2e1101a2cac164893b0dda06fc2ed8bf715ae1a7458e82e985d21c2a47cc277074a492c6be480d92220b844068903132a23e41a68fb525e23ed428a83770b2a2b1a47cc80d11f2161479a8a9c91f326544068f3511f22a825f3c37713712f361bb89d0932b06fc17086ed0bb611644818f730bbe18d48944903920624461ba880c92070b84376884917e220340d48995179a240a406cfd912222034164863505c20d0437681a91f5e2ba42f18aaf17ce2b227ecc1a912222d0c40682c90c6a178c5578b1f17cf117c8944bd7886a1a2a488c80d05920b841a583410dda06a44a581bf0bb617ec1a9813917ce3ebc4888bd69f5f18d47b8c6f3255d2f9e4a08bd78b2a486a406c2c90c6a0b841a086ed0de606a44248bd715be2ba42f084f910ea20ec40c88271fae490440689cc97af06a437982e1068218d416486ed10924abc59c8b430bc213e443a883b1032209c7eb90e513c220360cf813521950d4e29b81fb0926253a170c1a905c220347d7835318022f5c7da921497af203417083531f5e1bcc5eb8aef074a24345f38add8bd63f621a9cf7105c206a47d7880d15ba3ed41a94add901a0b840d48af1074a3ebc4868be917b213e431a86f315b93fc638186ef1fb719248b44fd989f21ebc90b881d0756472c2e34faf85923dc61ba880c9ebf192c14b86909ca7394c788cfb5254d394e59d8b310bd6240a486c271121920361708b4905c22a8c79a880c9a3b0eac680c1bf07312f961f48be499ff100429b480d85c206a45a54753901a1522170c75306ea0b8267cc6cf0b8d0d8e11590ae85c31d4c170857f0b1616141b18b3713be3ed459543638ea60b842bf858b0b0a3cd41b14ac793a622dc37e8501198a2abc298813913a20fa41fe845f19fe2b1c4ee4bcd8afe15dc2de8bcd25da473c2ff8249026a44fc1fe840f03fa2c4c23b8cf908be3c447af4cfd910622044128f79239a171a633c9c721c92fde1bb89de97a70ddc4ea49c3856221743dc42e185c21d4c47cc5e312050d8e54f8a9d1f6a26e2170c7530de60d8c13882e11f6a2f4c47c858b1386288c384928091f32f4c17083631f6a09c43a991e117a60d8c13882e11f6a1d4c47c837713852f4e1b1827105c23ed44eb83770ea50b863a9836306ea09c4591858504e22d0431a8bd3072e0ac47e982e10e16220c42e86a485c31a6459f870305c12f4e1d5869d202d0d8e3a981a906c624341ba8995a5ea2fc448143638ea626541ba836291f309dc34e8b9486c72fc45a0863516462cbc27888f90de61cac45188a510ea206c1b149958ea606fc1cc839d06ea06fc15883ab03524a844ca8c67179b15fc7898b2097470cb415349959106220442e8f79188e1cbc22c85df0bb123e62bf858517451d4e0d482c9132a23e428086f30bc61d4c5e6819f17ee09dc1d287a30f5e20745e985c697ef178c57e863517ee) (q (ReplayFast.packedGroup 6 0x453c49889350b720504495895f04b21754684848d092231f2246c06500be114424692d0926b23342f285e312d524c6060806100be007c00b8373125646bc8c0492b8bca231a457c055119a03140608607115e22f4060806300c2017c1b984d711ba3b342d791ab230122be903858f8bca25da26bc06300c2133e1b383651d690156466806100be1c04904892b126225041b988dd0b323ed40cd88f104560e9c46e85991ace177c45785150a7601545578955215e3fd4843858f09ae133c1d883af103e41da498c92b0e060dd406280c1126a32b42cc8d670bbe181468683e900c6018420689310c661a6432b883f1ef21cbc8d8c36706ca3ada656c377116d24ae38088cd00c2017c00f8017125632b44a0891d0b0a46c445b814112d946c6030805f003e005c8d84cad86ea24ac38091b7195a48428dbc06100be007c00b814302822646124819a92571c04495894106e6168c46e492b86ea0ddc2d188b6919b23344958990a363066c8d7d1af033146462d79190a35f09240a1492b86ea24aa8d5c3b9055923368d58d1f119946ae1b9892aa3431ee413a82b10601467e19683c2a32310346864971879a25c28c4c3e9099a11428b5c40d2239256629d895912ce15e44c851698e6e46c28a1c09b183140fe39c903ea1b31ab486c4cbf8d5632fa7d7c6ad1f5d340e37b920a99871bcc8574c298e72340a001c16719863eec4228011000630a289cc4330b461152893c6f30f59446619e83370199432e2d3862aa14f19849569100a13303d485650958b5614ca7bfc31f1efd420e2d592609a5734ac385505f8bc61cba81cc6e10dc60462812c0e50141408634286ee9fd309440fe4fd989e614927eac5d50bb6307411080cc9f7309341e44fb382a2066a7d7c647050a198a6acc1fd03f204246ac4f95809e0502571d2c115c62fa27a3ccf500553cb637286609e4b00ac0dd929a9a6b179443047739a6a46ba1c5c2b9071508e69488af0825708e409547498e921dca1c4c2b1033e0e22202c4050a0a14da71ac7032355014e09980529c5f089c1cc4e299c523d1c71a82df1e5938a671482d705ca38ba714ce2905b63c9244bd029112e17627b8c5df1159243e0de890e9e230ae41c242d184ca0b424b6c96d02ee05946d04e53843a043c0aa41d1843e07426b8c3db00552ace1d2839f156535b62c289e49a9f0184111811323f60572191c0bb0645346637b91909a174c0c2ed41b5836a07dc10b811899fb11bc24f4cf58a2206f463e8c978b4a176a63ec5d50bae11cc0de8fb897a306e42eb4baf96e617945b34ba782261bba5c4cb0f05722d5a2a7c54f0aaa09a25b1c22503352b8e2f28bd095bb06f42ed4ad79eea00ac0988532958f026c2514a8f8dee0e2a540c9d70bd627524e1d1d3143a17ac50949a38372176a123c10b021a1bba11fc247047d26560888570811f023c0fc490f8a22175a389c3b316c51a36047833d060506a604181a90aee1ce468544e1926e243a24bc7030d1906a638c808303521bf439c87290d62020c2d3871901061bf439c872904a218bc315849709361c4c29881f90a06140427049398ae22db42b549038dda31f40df8902922334e40fb490f880e139480885390a0a243c39284a7093e07d47d98628921f18bc31381f51f6612822dfc1bf0bb5138639284e10b7d241657d827716a9240e37691b90bb51e86125862e8b7f16fc0f7862a8e6318d435145bf8a72125c313424f8bd6093a0d4c0830e7209440d4869d202e09c41d5912688bb166c7f442719ae21c2a127c4f91fa906a612782710db6020c38c81a90d623e6a0d4c08312221b6c1a086ed01061c6412887390e5211742df873103522bf45f083a524ce06c451c41a981061ce412886f30c6a240c0d4874d0f42202c40e8521023607f40fb849b033e417c81f490395d2240c5e84731837e45ac2ed45bf810609445d58967178e16fc5d981a90bd61cc22dfc34d0dda06fc2ed8ad707dd117639c82510de62cb45ab8b390c6a13c43d0881309ca06c481f89e10bbe3f52138c0830dc609c2127c6f30106093c4ca845d134616fc4878ba117ea0fb48ae880f15fa24143d1490f8106093c4ca845d134616fc39c82510de6166c31585df1272067c4e184f31f2a171c564890f163d270e5748b9716860e9413b8bac8b7f093c4ca845d0106268c38c8bc7170e2ecc22f85bf0e72166c27186b108ea353c39449a38be63dca4cac24f1222020a49ec8412379244627285bf8e72094468c445d8b3a020a127c24f07e224f4488845d17c22e845fa84f107da17ac28f880b1046171c0cf893888bb020c12886f30c6a11747ca83ed15d22f442df8b4288bb2e5c5c88b1f035217ac22e49118106093c39c8251037e244249ec24f07e21bcc5e38b870c6a24e40cf81bf176606a47c0882715e62cb249cc0830e720944488cfc5073a07e400d8fab079116fe27882770b7d0fc64218082849f0fc41274713836e2a3a127c24f0de61c4c57e8be117ea2b74482c3a516ad1c4e041873904a22b8c379890503521c4c56f84e5207e18bc2ef85b516720fbc1d2819f121b2a043d5445d95e60d0c41387a10b8e20240cf845d0a411cc631a86f30e622cb2482c24f01062ecc5748bd11686240e1d284f1201e499c1f48a2511b3139446bc0770b6a115a446c7530e550fc61f880829093) (ReplayFast.packedGroup 6 0xce414b868f11320f1a4a6cda11bae378410184b10fe121c634e86970b22375c6c38de08f7726cc34e8781136d16366d28de90b1a376a3bdc739045601a4297862f03b7122c8974173848e04ea07ec22b00d21ce41e287390a5e18ac11280610e7214bc317862b07920c740c8406980d205d406990e303c202047f480690a2a182c07e81730456462439c823d0f321dec0ed85a70c5e18ac3dd88711b2105ce30580d300d207840b9823d0f321d745b5406984561ce44a6873921c607840408fe9045646244af802f219601a411587390c3e21c43dd8e471c7e05fc5b440698406059c034495fa0f608ac865861f10e2257c21c8d8a92bf36346c2816b0a8226b2438d07b0c3e0894299850702ad0cce88b83328f7718ac19085328a53081474541e18e7208ac1e4860b01a6438c0f0804f0a5e21c429490f50e7208ac31584bb03ae074c07b895f16d61d7c72587bb045614541e2831d16de3a446da8e929c97042409d83c503360c745b7487183a6057c906887092bf1ce4115862b097603dc818831d1c9604245b7895e9c972dbc6c84529a1ea08ac0f0852f009e074c871860b0a2a051c294810912bd16362a0858c8a53080c0a3804f03ae034c438852904761e643ae881f16d616342a084391b6136d6384859090e3075c0e9815f0276041c43885289b0f0f54258842290e305fc0b58d908a53034c6da8e91005e080c0b38871047507860f085a70a65078611580d321c6462483d81e103ae074c04087390c1614a4283862b0642361c725802f02fe44243af879b0ef208ec83481ff02ad46262d5819ca29f044c0ae512f896e44ba89ec4590ba943d6115873912993a8e04289cc8c0308840e443dd82ea08ac4c58ea28257097c16b860081fb03f409541618052009c1ee412b840605840f08037025608ea1eec34f07b938461b28e10a1c71ce41158447089218ba823c6ad0cc140164ec85e513a93e5e1128f969f7f010c7df44bf808605021f0c4bf07c20b0a7f6c00b08463e8e00680130ee93d661ed85a49e830cec79ec3c31e371c941804eb58bce1caa6f3c10702b1372611180d0958717d492485d4957f175c2ed84c107b61c4c94d45b18b622af65648375153526f62f086168e1f014414745b195361cdc7d1870f157a16c41b989bc8e1f1cdc7d1870f0b662b0a387c7370e1e1c0455f8a9b1f46179489e85b91379359e09185269a0f01dc89c4cad8d3a402a1f2c6e90bae176c1f285a4959f2b3c4e28585137d31f656a8af10b0e2732567c58b0b122b3a636c93d20e926c6650892510820eac43590f493230c9c80249838756467a4b5c96b14b125de4cf8365124925b61d0912692d725ac1ba8a8c92d70dcc68f89b092cf3dd42984959951a0dd452c4955900a229a49ac213075e23c2495c50d0ae12496396908513112486873891d8efa0a9a478c0e3095e40b2473c6350fe6201c8d0865890930f141d5872d114e1d5442448dda37e1a8a466c0511ae1123e2478d06918f1bcc82348bd8af220f43a391548db70e6436d8cb90d5e3f7a457c2c50105005687880148b1f12d44a244d789620f54210448d89aa3fd2062c40d0d5a4472060c75f2211005e2c7848d018a030430388cd002e0dd4031806100be179426b83771d9a22dc8d58192802f163c2468017018a030430388cd06ea179426b811b12c222bc48e458f92d612362468977002e163c2dc88c68b1f12341b98920891b163c45e848d119922f61b989408b1f005c06280c10c0e233446e88e70b1e22f408d88f10b5e259a478c4d712c1163e46e8017119a16e42c748e791ba005c2bb80c50182181c466806100be064c11588e70b1e185c4198f7909ae4352473c5b9002d237646e88cc802f0314060860700462334030805f002e066447388f1124a237646e892b117924962c0896c91e33fb44bb48e780c2017c0cc88e7118e162c4b648e780c2017c0cc80630afe25b44958eb4892306fc9154017803e005c24881410286018402f89908923239c49a88bd18fa239c49a88bd241203140608607119a01846f38491124a260c4aa88dd026a23c41d384d7242d25562c0816d1dc524966e488cc892322f44668063128224942bf84f909223d02473c8cd018a0304303806500c6018447388bd195a25546b3894092ab379c45e85030baa11642eb8d0d119a01846e4895511e2256463681ef1dc623740b38f1a92ab22f4904819f07d2233408d83a71e7a404496689549e7b018c0308eb59e820da47714dc980ca018c0308d678afe3d647a08ee30a8a1242656c8bd18fb25dc4b5c3751241239e4668023003e005c2f2892111ce074c09d90e306ea25da473c5030bca239c636892b06f23fb42c7495f833604ea4acc577119a25642c08c6d11b924c613a82a489fb03f427e8548818706948724055868a0e7c1c3402380aa0dd40114055919a015449080c50182181c2f28f3d119a015449085e5018a030430380230afe018c030805f12623d046e48eb5124215142bf80c302da22da061c9210bca16bc061891c9263018424884f10a8a247477188af8b5e32b2248c4d70e5e0da43a9402380aa23340118941124212362f288bc80472334457802300aa163c4bb896709e22564061c06500be1cac45188a9057e208428f91890c29008e02a86e1119a030c06080b90046007c00b8021117a))) (q (ReplayFast.packedGroup 6 0x19ac3be829b0d6a37dc0128df3061600cc6fc806d0eb211a4210853b0e7e37b42a380031132381a39fc22302b90e3e055838f0e7e37e21c7c3d5016a108c8788763015630f461d830b188244d46fb802d04d61df4342867f02da37b44c78d4f071d1cfe14e92711be5063e705803324ce1d6423484c30992380470385c109ae14f42a38e051bda19ac064803324ce1d7c3cd831b1d22063c6f8858f81ba05f48d7448b8d7e382215ece091d42380c5d3848b053e37cc43c8dfd007e396c6ff83cd1c123a8470182a100ba226c6fd857706ce37b410b818d02aa308406880fb022637bc29d807b057a381c2b5858f0e061f9c3be873f04be37da5d3c44b1c09213e1b38dfa8917382c6fa80ed00be428470184bd0916213c6fb448b9bea382472d8dff0ce2382c8508e0310f237f4076805f0916031c1958dfb174e0dbc76c8ded0f5243c48c1853b01a1396e8508e5a891737d425e848b213142867508e0889170dac10c848b1bd921e6704844710f11a7e384869e9cb711047014ba7831a399244dc327043203b402f8e09019a382c25e88799d42380a427d12b064a37ec1b58e5a8fe319c46ff88791c1515466fa848b86de37ea13fce09017e02ec05e827f1afe03c40b191471c0509fe12f82750d0e37fc704866b019e02fc019806d18821d643ad8e010aa21e746fc82d704fe47d435f83db1c06122c239455181ee380c2a884ad0c2637fa2a8c0f31be203dc70180cf017e02ec019866b00fa30f461d85511bfe30d4933853b0ebe1e6c3f880b11c1619fc342884f1bda059c2a38e072142181a427c15d02222e9a3f8c057109e1fc46f682011a7237ba2a8c0f71c0600cc933866b0eb23e842a887799bea184e3438e0a8aa3097c1888292800703dc70180bd06d237d400192b70535000e1b48df5017a000c6ff85510535000e0798df101de35fc0b3820300ae03dc70180cf0006151c8868e070eba4a1c6fd889b1c15154606780ef1afe03dc70180f31be20da46fa826d04de00a40b380bf187a30ec16185511c0a4434309875f0f361de295bcc3d187612ac25684af1c0237fc703855d07c14abe0af816702aa37b2955c30b05ae0cca952c53b0a8e49ba950c4690efe1df46ff92998cd6109a948c3691be9058e02f81628a7f108c29f9134a50f01f41899076a50b0c341888df90ed237da940c4bd0c3e181a93dc42324f319c4704527180663102937c15d1bd949b644c9278a4cf037403651478d7e37e284bcdfb1d570d9c6f64ea18d7e37e41508df506ca0ee46fd43e389820f8a736c1db1bf939961b48dec9cb70dbc6f6456396c2161c5b945599cb6399416b8e6c8aa315642a886ee8abb15742b1900c9b7b3aac6de816d1d413aae0c191469c2b036484b4e0f9c1e0b7c16b8e149c1f383c16d8eaa98fb1ad41574acf959e31f292fc29d07814976028841aa1c7011c0a14d8980961bec37e8d889d9b013c0a14d8987b6438a179c6fb0dfa006c1794c899f761d7c03744cf899e3b324c5c4f3191217121eec98b07ba3622924c2550781490620491d2903f102440f522789aa187290fc3a5010a049c0f6521b89e215ec2905217881a4c7290ac40d1a1d483e2d38ccea417038c0955209853e114a7c8c3a71f2129e622f8a790b89396616f82db1cb144c63799130a3f71b8c375868a856b12c415a51f78ce237728ddc6ad237546163719184a3eb37cc32a8dfc8967312c3928302835f12cc0d78d3ea3c314242ee51d38d5619828e7c6f709f2117c579885f0d454736097814f0b3206627f0c4131fc232fa8e5c0270a1e18062ed86010ba9465e95c912ca223129c25183e908b24442891c249026a34a20dcc09b0d5e06f40dc802b232e448c88151bfa37e0b1c98051bf8056071c94d51978d5e0cdc88c846d0baa064425144198d5a10648cb51bd860a03a404f51b98c8e0a1465f51b787da44b28d7c611040e08ea8d5c7230791468651684d5140146268c48b2ca33f262433b827505220a928ccc69d0d362d328c4c3ed163d44be06e80db1a35257688c895ca22f026c500510984a218aa87ac53f00dd438e249841aa19712643f7506f951a049c5dd506989921a2a831c6d30db2086c10b856e976f2edc2c58a0aa063278413b8a32a04b16142c48a289eff29f40928a609d230554745c0250535392e36986d9085e15ac25d84549c7f1a5c54a4e2f849206726f0c3ad07463f1a473c72d210a41d22e7c32d11cd0f8e1f185cf08f1376e67690629baf0b1c1ce4db5808e02926d0c2890d5a198a6c6c0ed04b1362e20985309b0b13247bf4b6b844238ba5b4caa716160ae45a94333866644324d9c7170e511d4e3a9872e80830104812495fa0f6164c4a6c04f0a61234e1d683470709234627c906e90e31bd437b89d2903f1aac33447bb821204342eb47958d2e3f3a15ec22509760f043118fa703f60f0c247871f05791dee23783e68b23466440386a30e5a1b2444f41e18562067c1c0839b16c103f637a87ac80d3438c034852f01fa07842c6c16902fa06046d0423d820205320f0c77b0c160784069823d0f321d7407e822b0e7201a4297862f009e438c040807907fa103421c8b6b03361454305823d0f32207c2c6822b20e61e5439c862b0f7607e411085150c16163411587390c5e13ac315887111a6234456b8f7d061225342c8869b145e) (q (ReplayFast.packedGroup 6 0x8ea13fc4c30c250986256887e821f043c1064211898a38248a3820d800634540d9c29d1be603dc70187c11c1506be9558df682df0004001853b0a8249ba0b5c0db0002000c3ae913502be05540b7414d80ca000c70582ad01f703dc2c7402181f6000c010831f032103ee0319290804337c46fc83691bea05346bf80fb004105366f88d7f06d237d425480fb02d605344cb8e01096237fc3438890829b000c07d8d431bde221c0a6416b80063df20a6c0b30952181c8bf853b0b7a06cc42240fb86520cac2a840df8652382a02cc16d226900362648c16800300046f78117022a009461e8c3b001a37d402c83270c4102de1c990c88017002c7d18428800302dc6f680012521007e18d829a800302dc6f68001064e213a000ce8b033e02dc00080df02d6380c0cf8059064e053405b8ded041200046ff80fb003e000c25e9099019a37c413f80f10eb235fc8268167061105ae060816b1c060a741508df31c161f046bf416b833e000405b801f000603dc2c780de829b000405b86bd01bd00860b3802081bf40e48fd868b0dd2046202cc0df1bf500060008779001b02dc7324001816e37b407d8027041a0b0c29d80591c0610fc2208d7f02de000405980ad029a1c440b54001804e083402c8e03088235fc21c8dfd006a10fc05b816f058614ec6f680fb0002381c1088c890299000602c8e03041a02dc6f6801f000600046fc8b5b01ee37ec68a800c8003016470184411afe02dc6f6801f01b60004101820f1be237ec6b188991c15016610680b71bda007c02c8203041e37c46fd8c7901810166013820d058601647038553016e06bc6bf816f088a14ec6f680fb0e7e05320d7ce0b0d3e03062458df880b311142668027041a0b0c286853b016e37b40d780fb0bbe084425780011afe0af422180c11be23824702856f0c520164307870105da1a6c4c94001804e0834161853b016e37b40d780fb04c20534000805884c302dc199420d816e37b401280cb05364a420b5c43f087205bc28e40c1857a110c0b58df080033eec00080c081bf3aac05bc0b71c160ca46fa832b01bd02de70586b9016e37fc087c4c71c1502de35b8df50f16187c6fb82610952016c0878def00f606bc07d8c391c1613242618e071c02083405b90770eea1e3483986731a7e135c1bf83830a851e2e35e8e0a8dab0ee46f8461f821e37bc30f820d1c0e1324705461f89521adc6fa805b021e37bc03d81af016e1e3470580fb004a13242618e070c3e380235ec01f0006033c22280cd097a380a344c3651be91a0634086890ddd1ade61d8c3d02260444012862185361824705461f9a7e0df416943098006454c0a68e070a7615043038e050c42187c19f80f884ff380c6b180f11be235fc0b39134835f382c3c58309004a0a6c0d784c71bfe130c70083d50992381c3c580b501f6009c00c801f187a30ec33584230fce1fdc13f837d243234fc30481171bdd09fe184802500060b4c6fb8313076e37ea0d7c78b0612007c0128003019a06bc1698df7061637e435b827f0da906be184801f0f16009c00c8c3d187648640d786bd0c1319fc81041af804e0df43c5830901f6000c0898511022e14346f684791bde380435e866b0d0e37fc0d786091c0d1e2e1848e0b0d7237d41888df7061200941698e0b098638042638dff07aa132470383111bee0c546fd80b501f60df41c98def1a7e1e2c839927a8f87382c00184bd25091f0600187c1067e34523e0c4c7031e37fa3dec0330dab0a746f9469f898e000c309c31f02c5163e18f90ac8a3b43fc6fe416b82d63812222c0dd01c214721c7d279000900361b78df48007000c6fa800d1bda088c06fc3651bf500369488003800600346f882bd042e0ccc6bf400d800608ac0068d7f054205a46f68223078100360be800383fe00346fc82a1053a38246bf8003071e21e46fd8e070ebe1e6c06f8df101b208ec2c7860b0c1e380c70280c9017613b421f844508f637fc6fe91f512e1037e10b8eaa801b003406dc0df01b614766f882bd1afd000e3de904d03fe088c10f88531bda350c6ff814d1c16000c4bf400d8f7a41340ff800d0f821f0c3ae882b0f3621e46bf82bd053e37c47048df30476184c6ff851d05ae37dc34f877c8c270af46f888531bf6184c703860f0c2238142258e028c270894755451d857a0cb461e8c3b0c260a7c06480c705361df401482ff0586110403b8443087a1574668851d137d003619686d5001a37fc157874384c61ad64bf8e0a801b1b546bf88790eba015c3de904d03fe031c4298dfb061e1d0c35a866b071e381c25a9077001a14fa3a1c32d055d1b563de904d018e0af414f8df11be6382c36a8df704d61dfc6ff88531bf61d0c16a82cc90a707fc111821f044e37b46a1914d1c0d1ef63ac87bd10a621e46bf82bd05420a7c6f88df91be6226c3be8df70dab0c2c16b86d4913738241508df9053e1a7e33586bf1c06112c2238e0523ea1a7a43cc0711bf20a746068df28e7f3eec3af9134871f08941139096866705b46f640219afe37ec18780d9004237cc19982d505ae37dc13582cc804308ac92f400384d637dc1318df30042000c343827f24da37fa001c26b1bee098c6f9853b005200841c78dff0a8e15047038e05099222641138003182e4a0407c438f898e0b0a055c0b501560c2403183d5071e) (ReplayFast.packedGroup 6 0x183439545c18c661b04435886d108220c48cf458f84ee21043e292c50cb116362bf8b948ad30ae462e45618d0a1824806834e882f105c355828d0132129c0e283050ed20c1a1c3c8a30fa6209467c83868aaf0ea41d18aba839f1bd491a41c98392073c11085d48aa702047078ea905ca3aea2a8c0e70145150e0fc804703ed1506026804903f50ad603f82b48a3b0ae48c543858d4a41541c244a58cc21914909448b8212072a222c109042a072a214c0e7084b011c04f43d9903620dc4de42378b4608da1c7c5e324850e2e30b91a50b890e0e0df91491e1607e21bfcc7b0cc90cce26a86c0864b168c774431ba14e4ab463d910112e50c263218918858719245eb42bd8866450213fc027003a04ea11dc23b14ea0484591423b8246049452b421195e21354564418f92b6063c2c4858b1749018e031832924a108368128bb6840f13047bd400b801638dc71682d71c6106ce39283c2831f256c0c78bd8835f1394253418f92b6161c5d5417f842a36320b7c16f145a283c2bc8a1a82df05bc5758a0682df16147d2416b8dee0e2a0b3c45f1929058e34b86330d8243ac32b415d8d362d4a0abc58d1b7905362808d8a821f166466241058752493a07bc3a911f503ce13a91d081df101c29c40df8d5a199a06dc6e1193503061f48459228502e615c8347075a0e841c240b787422c1a05ac911032502c664e85bf16d64c0a055c2270c0d0166357808280af127c252804b81d60272016c6af158d008635682891c81004e1958f98801b017c2248ad68017002c7a482df1e5d002e17282db1e4d00160258d708007124c83c4001800637b44278005067e036c6fa80031bda02c46bf800d1be2059c00080b5000a033c6fc80f90616002c7058df71bfe1df4055866b1c0230ac736400d800200140798df9061637dc705830d1bea02d40018ded001637fc0098759254214ec0b785471c0a00347034013800a02c46bf80031bda033c02c400b80020c2c6fb8e0b061a1dfc6fa4001800637b400280010016004c6b1400b800202c4010800501f237c40058dff029a00040058dff005a1d0c6f9402d800637b40588d7f02ce00846fc8005019e06bc000800b1bfe1dfc70540218002000c6f6800501ee380c009d291001637fc0588d7f095e043a005c0031bda001405884ad096a380c6b18e0b0042381a000c0031bda02c46bf816d000637b4000800b000a358c00980db1bea02dc05c80c08003004c06d8df5016e02e46fc8005019e02c46bf8057208a00b401a8033000237f205bc07d00f637dc05b8dee81b7000c73240b9800637b400280f31be2080c06780b11afe015c81540019be6098c00280bd017202c46bf8001053619ac0158d7107b238042f68dfe802737ec7558003800604146fa4003800600040aa8005002603cc06d80b101de037c2348005002603dc70180db0a7612b493c8426820b00140588d7f0366004a077c19d0ab637fa06fc75901dd004e06d80131bfe156c0588d7f1bf205ac3cc80df0916380a06fc0db002637fc2b28e070ab638146fc80b11afe001407a8df102fe081c307823a802737e406f8df5061a036c29d80ef0eb211a47d092790526004c21240ef816235fc00280cf0002000c42b815481bf0004001815501b630f461d80df1bfe15842b4900d0d69037e0af8005019e02c46bf890108d2036c29d80df1c0e02c400280bd01de19ac63e40ef896a11a421340df81b614ec00280bd0162000461e8c3b0abe159c2ab900d1ac60a6c256929881b70004001815c800b00140828e02816700d493340059c1600146ff80650972000c066832b02ae37ea005c2031be100160008003000a02cc0b1800b0a760572002c0df1bea49e4077830d016235fc06d80048017058c030800b0962063c700400b81de037c6fa830d01b649e4005418f831e380c001905901de037c6fa80b11afe382c70483250ce237dc76c87a91f4243c43ac8425000e30c20b1c0df02c5063e07780df1bea0c340588d7f01b612b41c7415781be1a22087c2111c0d037e06f81051c06018c00182c2820b122c077cdf91c1202c46bf800301de37d4031820d053a37cc0828dff1c1603ec0ab41058162043c6bf40ef81de000c3388e0b1bfe0c7c0824163a52237b2077c0ef00c637d40308e6481df03bc7054157831e380a077c0b11afe000c07d831f1c0603342618e01098e37fc2e090f10ec641cc03f84c91c0e12a422280ef1bea01b405887bd1afd03be0588d7f0002000c77b91351bf64abc36a40b182ae37e4001805f0162111470180fb1c1502c60ab8df9054237d40778e09057a37c402f800100060c240b184a9063602c43e183150622380c7058dfb1bee1a7c13f84c90fe237fc7008e0707aa184421187eb0f7e4a942f885c30ea237ba18dce090006055c6fc830902c612a41508df5057a37c4705869f099237fc7038671040e3fb2184c1571bf20c7c70541578916380c220848b1c0637fc0ab80f11c12017c00186711bea382c19490ac82af37fc1848ded0916380c18d80f100be000400184a9019a382c19483251bea37dc03b84471db2055c6fe87a90a7643c48c1431b857a37c418d8dfb040a0c3c07880db00be000c70584bd019a0ca47f68df4863703c43b58e0a86130cb415e83c10916380c948800300be03c419382c3819a12f4705423b81b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19340d444e18b4e13824dec4b1186d1ade2d786b692bf1ce484149558e724422161c703058506260c48fbe891f12dc247493b8986315a486c59519a510a60fa8428888b07bc22249018a02257a10ec21d205d23ee07590ca91d71bd484e489b8a123f5244ac5ab1851222e00c8cf490ab1bdc57947c5874e31a23dec6f10dee2d0a3c5c5011f6a17540e5476b81ce457a32cc04d1ff918fe09d813f009e343211ec2090479185612183c08ae31aac2728512892f0fb42c28dda882f04d42d78cce84fb1334363425d8bca23220f2c7bf010505763de8b4902ba2cdc44d825d16ae1ef45a4815d166e17944808b1d03ca405212ec15d166e1ef45a485e512aa347c4ef825d1682057459b84f90f7a2d242f2888d02d20e3a12ec15d166e09f4278825c84fb057459b81490e6e1be43de8b490bca1d4c7eb83ad10362c3441b8cb92006016452f425da5962caa0dcc6330c7e1cea0d0c3e92229057612e8b2b037215dc28087bd169209f45ab858b13be1adc7da86f1155e2c7426a893b034249945a9815d238a1a7c82e85e307561dac5338b4118ea46fc1ed8d0c84fb43dc0dc425d83721ef45a485850b0e15c20dcc27d1fde2d5c0dc81e58f8a05720dcc4171fde2d5c37887bd0e16220c47d8fef16ae06840f28a5f04fa1c2c44182bf104a222c410825d168214245e88c1b08de175c89b8615108224ec357809b223206e4881830718ae432413a828d092e2d3c318865884bb1ef45a485e30c2e08ac422825c8c2b3fbc5ab87bd16921c2c4408f790342079430a8a5e882f3fbc5ab81e514be1ef45a4870b11023de420b81a10c2b3dcc96e8b40882f3fbc5ab8b53082e2c322b0c33f1f71105e1d691de84fb2c7413e87bd169213540f28a5f0de2105c441888b104218542ef87ad0bc623ac5a04417882e1bc43de87ad0e161e2c3b54417a3ce2d4c38187bd169213540f28a5f106a18542ef870b0bc61e2c34e8b4108661dac0418b4f0e2e14244879141082e1bec2b047eb8d5e0e549119218882f1c0c37887eb18c107963de8b4903ca3fec5ab81a1082e2c7426a890110aa178c5a98b410f1f1c0c28485a324c5105e0d086f10f7a2d2449d890d1106222444088850eaa3de43bc92dd0e5a2aa45a083ab0f16142489b88ad0baa11bc3c78417075a2c3220bc417237d1e3e35781d3127622543608a67099a46fc2058099094d07960f2827d106e221441a86f10e161e2c86d8aa883cb1ef45a489df0462185c30e85df099a135458e8aaf16563fbc5ab890d110622143c782bf03c925ce14e84390d1d25c62f283ad210d256e1328ce29233178c46445718ae22d5a475c47b183648b47b98b0d0a121ef45a484d50ed646d45ab878b075a1a7a0d0c5df03421ef45a4889b03421ef45a4891916ae23ac4aacb1d127b135430a92e5106523ae3de853b0bfe2d249658b2b09e2323c45188a9111a0afc41081471902185c08d8165045623ac4ef49198f7a06845a48901163a2434972888092230cec1e0490da3ce1c2c3e28b5292031bc43de8b4909aa18547e688350f1623ee3b587ac913715fc2c08b571a3e277a3cec50303551ade09b840f0a69068659b81a1169e3fbc5ab87bd16921adc0ae90150aee1614595850119351ade38184330d17190c8a08cdf0d15068659b81a10d3a09f22b8cffb13bd0b761968b9884fb3fbc5ab425d955e2caa0d0c25d16a62cdc381843304fa18c437981a10f4e1fcc32b83e9064a277c1bb90e716ad068612e8b53166e1c0c219827d0c621ef43b582dd0676068213ed0691dcd06863de86570cb20fa413a8325034216542808d0d089a3e5c2b841a193be1ef43b58b491656427c58e86af060e026c0498a5f034204fc118812319063e7c72a425d8de61ef45a486970e5618cc3ca86b71146229445384d3108220c43aa8ca10cae19dc361803f128a09743f3879d0f5a0b8c13e4895a24e2d3a3dec7bd10862d5a443c6f5190d21fe31886568f7b1ef45fb485782e2060475247bd8b6a1ef442b8b370bf217dc37885df12761ce412a887914be24ec1e283c90756446484383a9155121e639c8d05195d215e42b8b2b04aa21e40a3908e90f31ce42bd84f10f7a177c5bb875290db0ff429848578b5624ec61448538b6a0672427c1a512192116279906b0b8e046c4e347bd8e721ef23c5c15d0d3a1e2a415c7030fe310cc94b47eb8d3a10cc8b88b4e8f870a2440f47bd8f7a1f0c5ab47bd8b661ef43e1c7c317ed1f2621987030a0215aa3e2c69d15162d3a0edcd0d03b631d23e1c2551a4d1f06125862c8f7f1abc65c47bd8f022d5a0f2c6f502461de4290906b0a4e2aa42778b4107d21abc2eb84a7033e02040f247a98df645623c6c4bd00251e2e0108b4e8c07180c298477f87da48c48f5865686ff0a0c1bf477987521e8a0d0ca5f0e321c5c0d08b0d034a2d023bac2570c5d1dae55483a107522c340418a5e8ed31ab419d92448e87188439fc77d072d1c5609381e68e2319643e486728dab18ec33b45fd8bfa2f4235ec3a90d7302147c282f08d6f18cc39589550ce91ad649e912c8d3f225436045538aa6383c70946898ae2041c49c468585222e8a339c345073e0d72338c2a50c430c9c14d461fa14a20fa2d4c5a90e29184e020819283c7207441287af106a078c30b45f18bc6400a28bc5171f1517b61a388748b8b) (ReplayFast.packedGroup 6 0x103403b85af10fa14147e4502189aa49dc97086c49ffb0cec8694ff188a20f8424f4fed867634fa7f5c6ad1f352c2e487831a956f2a9c1d083a91616020c52e4a49874a0e7c1d38ab7010629227edc28b050600aa7ebce41255a0a2c0154fd58bbe44f27e6c25503393efe0868f94909704244254fbb8cca1ba42984b1d8d5a2c727dcc0bd019613b2675cceb0cc93e967aa8feb09d929fe2cd8d2494ef29fc53b4fa3a49a0c0a7ccc59902993e168e6802a9eff4a8c52d4ef7a1fa010422b4887874e049c44348d58b5e33c477b8d0c8ea70ea40f3414789e217943a98961131a046c0a388d49efb0ff456b4f7b8b5e4a0a5f1d2b317c53dde8b784c10c0117f628485fc9eeb253409d4f4f8b56095431746018a06180408485da825302ec0944f49881e115c021853899d70a7c2284bb599d6228a170c2e11769100620a85330a6210044ef44158a0a03e44ef84150a713d1e30382210bb53ce611f8133032525364a685329e5f3cbc4e9858316413cbe2bd858913a93cae22c8c749e4f089c06647759a121dd40664f258b363424066842f25053c8e70383c6909f13e42f5884e9def0ff44ef4eed8b6a21e2774c077026a16bc7174d219a42419a767c5e50de22b923ddc5df0f7509f669588890bbe1d5413e903e9d77142c708425784ae401a755c3e91d53135488a4ea18e2638221c3c3a3075a417c2f181a5070d180e280860295e7164c5794603a0f6164c3014c1188b2304274cc09b03f13a5615c91c89d230eb47bc87d10e5e177c862819f22dd3a2e0ea90b89d130cec736c739215121e6128887912a9253e4a785a49ccb1bcc8244e5b867e0ce40664e59907e1fa43dc4e5581f214ca71bc7bb0c7d310606e8c409bd3085c068416d9bd205b47724e31843e4afa713c6af0b9d31be07480a2802f005c6374e15802e4632294c0170a51318600b8c6098bb005c62e4659802e1962586c0171619277e00b89de9657005c5954b1d802e2c723c6c0170f1921e600b88788fd7005c3f54207802e081a709c0171fb5384600b8ff0800b005c00248cd802e233207dc01701f5004e00b801292bb005c4ae4e0f802e46fa63dc01718f5382e00b91ac92cf005c4b34e09802e4c02703c0172231381600b9098957f005c55f4d85802e361218dc0170635380e00b8f469c03005c792423f802e08fa44dc017113535c600b8d708e27005c3894ad7802e2b5a07fc01701fd240e00b8902988b005c6224dff802e48626fec017253537ee00b91009a93005c6a44c79802e31e244ac0171129310e00b8c4282b7005c0ad4899802e22625adc01716b5064600b8190819b005c0664d09802e3df2015c017005503e600b8f748123024407c47118f7e06a22eec4590bb91aa613b871084531a7417441e38d5e34220eec09b228607ec22c822883b317840ee906b1966202c0ec86a883bb07740f193169bf3020495d4df78d5e026c18245cf8eaa173c3614df5813607ea248c4910b7d37ce37685be9be313541f681629bdf1664678437f802e0dfa6f6c01711b6327416385289bb7005c871802b1eea30a6200853083eb10a40fa89b1827604fc0869010815b21544524017815a005a4a0c697136102b6614878080db108c056806c916f36940be8ea4802f250400b88b69283250400b92109b7b05b40b48dbe9aff0f341fa4d6389e2221a02fc7392199005e02f80169a871d5447886c0916f0ddc1ba88b69a7f1ce4840484f8746213a289c6ab0a2510867088e1680bf16d402f406189e223aa02fc06100be09540cd4065895a1082011c09b0d5e0c1a00bc02300ca018400b85a32296461a614c5a10b66005a31ecc291e7106e631e81b89a4f15ec8aa4d158c661a5c32b408f849a023a5c5c04f1715341637991c6948f291c55283a914b533f62818f7699f30e841d18a4c8c2734e43094cf58d56104c83f4cdf84ea207a65bc40d0b5a32dc7f24cd3986e1b02667c6e10b5a326a662c6bf1e9d30e6864830097e32fc461c8b3a955b0e7c5564cbf97de178c5fd4c95810a0002644c6f30dea2f02641c5a70a7131be7ba8536831f0fb4889416f831e05ba634cbfb180a44845f74c6193be14d2294c5110a51317611b850b23d114a6287802a835f1abc0d7420f87460e7c530420b84160824101820f1dd9082e294820104163a62294c5291d1130f661e8ea704023a5261ec20904063bc208cc1c70a22046261dcf231c4e0b6c7954c398bd62cc261bc47d0d4530c637e872898570fb441e4c2986d23b3a51ec39f14793086022841a982f0dd44e94c0d9cb200025fbc69d0c6d2f5e555837313992ede2fa85d8974f0fec67e47a18e4a1e824a2c945006a43d2595c6ad16563ebc88045d18ba245b42994ba5894631bc24f4ba383b631d42d78473129f09fc4a74b578a0e04ea53ac50714e92d4e6c586e9197d2d3e2d780ee969316bc49b4b4189aa1b1a59bc23b14ad2cae3308c7b051a19a258ecfaf24752c361408287005508ee11d8a05024e275a579c5010a612bae5758f7f024604845964aeb941e26dc09389e08b831a6c2e04ac9829e3762563c72f2172177c91e4aa9a172437c3974a75813204ea533c37502b9298e5318a5914c60e8c5834a5f875a1cba4efc12f026e00aa3c6c0f50f191c561d38714846f1c0c11b49c788de472a4dfc2031c29222e012888a8353)) (q (ReplayFast.packedGroup 6 0x4c7437887ad11460a2c1418be3002e2a9c3dd872a828f0dd40ae80930d3a1a6c08e8b45169a076452384df028e2c6226fc4d51e6647c459e8b330c8242b20ecc6f106ee276c68386651ef62ccc203922d0afe2c6485b85df0bc231d459e4147880e199431b40938d3a1a6c08e837501262d340a38ab70f862e8a0a3c37713ba051c20486ab21bd051e865837713ba01dc3788b29168e2c6c26a92770456438c7bf409386ea1a7434d811d09be16c45458b27168a296c523912b07462c2435785850de2076459e8ba70126102c7078637075601dc0a340938d5e129c24f8099012611b466a45b186ea05746bb86430b62294452c84d51e6647c452b8a550a121c0c21984f51dce1a2c26191468b63137c1d48d770c860dd40ae80210b622a8c26a91710e0610cc27a8f331dce1a2c55084c30a12451a26fc3750d3a137c5458b4506ee276c6ec8ecf1665137e1ba869b023a35dc38484df14a6294452c837709aa26a46838f7e89bf1bc43d1880f0d3600841bb84df164a276458b8aa31a0e2cc48aa83e9263a09d435e86bf1efd137e1bb80211c76341c4e884df137138ee0108e3b09be3b3c58944df8de2137a71dc5b109aa45c226fc4d524ee08ac26f4d7786ea1a7408e8b4516320ddc26a89db1a0e454a66ac7131c1d33262048c8c98e700845d1c28916d346ec3b488fb86761fc66128d768ccb16bc64646418676235414090d289cf16d466444df8c861bc488a83e90cca447413a872519aa1af208ec8fb023a10248e986450c62207c2728a8b09ce137c3f886f105161a6c52487ab0fd20dd40ae86a505623a845b4411d8fe223ec266811d0c821a6c5d18e3b1492460c6394e3ba05623ea639d16d02ba45c41d48a5914a23ccc52b4ba3881a1bc43d58f7906ea343c553c72b20562fc2320c40d0a062e8c66092151de904763f8909909d6138c08e83750c81297652e83a9154d190639c85ef14760e8482c871306ee0f1412a89a88bdf1ce41d483a315321c4c1bb83c504aa26e208ed0990d361fc439e88fb099a1bc41ba87ab0f4e3de43aa811d0b36460c3598b2914ba2a9c58d872d0d8a02141d5832d1c7649242c489dc823b1bc41ba87a70eaa1eac7bc9099099a1cb408e86c507560cb41bb92491351108e2da9034823b1bc43d387550f563de439686c507560cb408e83772492274a08ec15d0d36005637887ab1ef21cb41d587e918e61cac1bb835f06ce005492489d4802b1bc43d788090f56205c2788d27243617bc8ba8f8b007a047402e83cd0846190400a518389ea0af48bfc32921f5426634d88fb0fe213347dc90fb2132292427a916d22e20ea452c91f114a945c654f91f1154545b61d383a5148247c44b550999f7243ec34d88fb0de20dd43d587a71ef21d548b684f5168e432c84c8b1aa2db13348108f7f22b316148a6c57b1661408659291f116413dfe37887a70eaa1ebc40487ab1ef21cb436283ab065a3dfc5988b4722aa06cc8ed4f7f8de21e9c3aa91f120422c4a47dc4cd0d3a23ec7bf84e5155e45327bfc8fb0fe21a7452384cd0de21eac3d78f7910020dd40ae8b191efe1cac24285df08be2e8c59e48fb8d3a1a6c26688fb09ca0dd45a291f1225744ac59948fb8fe21a7452384cd0de21eac3d38f790eaa23ec39686c507560cb49248bf691f71fc434e873d099a3ee487d8375168a2c9c7bf837723e216144ed8e3b0b462cca3f8c8fb0fe23a245fb47f18fe223ee86c88fb23751fc63f891590d361a741ba912b969a18dc6ecc70322551fc6384916c858710cc38182c3245e1fc43478dd909760894230814f161a434a8b6d1590d3a1a6c7dc84cd21f60dd40ae8b4516322d347998433058648bc59e92370dd2451c8afc5df10b5451e2198703228d456626691538d3a45361ba8b45229747c45995147a3c249942ba91418b46394a89ec33b04ea434a895c433064a3d7c1fd840b0056053c62e5119881a4362886c19d020e066a884c6e11ebe03e25d1cc75096e2e8a880c407094d43fe207804d0a712f8e07c886d027600ac1fe801690db16bc29985af10da277a5e5cbcb17c543de0dd802aa1eb2d142c28b26975316142bf8ba896d7071487a85d90dda2daa87ac1c50bb530e661c82a88383009c00c8e091bfa0b140e080cc98fb31f415650eb86960a6a871c5a308ae066c0ce8411029e050a170d25b05c1437e64680770b463fc2866c37517b508b61f0822ca19749cc5944357838e0d5a08cc34d023143167da90ad8e0610cc2ca85010d1222ca798c5fd0a12243c798450b8a1624e2854c227044615b255acab516120e845524b6596ca160c4f550a787520e8c54c50a18dda175215ec70305793bde39e8ef68e8f1d1c243509f8be6180a7d1cfa3060129265248ab6a13b039c1814f2b8bbe3caa84cc72d0756408284bc19f03d53dd63008cf0929f253c7ba8cf098631abc61846139f6a04d412481fd0c2607da847c5f90c05420e2cc85011852277c087494f838e253a840c1a50ad1253e281916f0bb617d44a7507fa2360eda834c13f0001419e2cf8878838714a40e185daa0bf2a8c5508a99070e28ea82cc3a9074a293a55ac39f074a2ad282ac2510105100e20191d2a09348248a05045809201340fe420d8d360832815c40d205540be1d387aca057169c6608fbb0a0a141c7ed50258d5633d4098831a90fb) (q (ReplayFast.packedGroup 6 0x5b40c181711b49349e23880cc9a47301454b8b7f17ea1bcc8464d118542461267fd1f71b9533be12180cc86230c4418a8f4a916f36f445b411d823a0f12675c0bd018e0962195c32b20fd338e883907499ab0ab431083c28e931d241e14cd1a1f61a3a034cdbf00d2360a664cbdd0bd62fba12bc73904ad3316827900701390de61bc8f6a992f03f41614c8985722b52643c0cb212101ae113806b0155317607a84ec8447088c1e244798e2e1ea2075c0eb1fc10c8e191862881d7104c35584052426012400b91b9013a02fc07584791fa12b2e420885d225a2b2c39848cd8a062ab41ed85da80a3008c8818da3005a099402883db119a3804487920497cf15fc80541979f6a065a28bc6f10a2e402a5f2c3e921252f6e1f49112842f067466885350332085c8a743e5837e0f925e9c57b05d10776835915d023607725d3cd4f0ad92e8e1a0928e96ef4564590857f164910568dc84151b152dd631a865717ca1d32584c41319d12b9e1a582c7156f0e74715848a84970eb480b4197849604d42d58196956b37ec06f4aad8a06325c8b74aa793a629fe2c289d894ef104c686491d827204c463d41b59b4635c4016415980420a24356891d0601044613890170e5624d436040d182b2034408881b494e71bdc817458f874a163a527c7391fc526561d090588a5b14b47df488b8e723d3a322c7371895009e013888a8807191420149838de2322249cc50519fd235e38c8e0a856b017415a400d808a00320f0c3ab03c1129635584a490a71bdc93a42ef874a0bba425ca770b0a15fc53947bb8c0211cc06485b71eed1e8614c8335054d1dee34084508d9f338c347404f809e106a324c703086614042ca89388a1f01dc05a450b8e2e142470843e7a02e260c13842fb804e10d428542c390d6228c68886c2841b13343604093a01600561618015041a01dc11f8eed012508fe144833b055d024e10682c3002a092403b809301061a6c5248a8b03b208fc3dd812d06361c9480483c9078a43e488f420d8586265434d82fb0586024c524828921b21da419d840d0efa08341548449088e1acc1bcccc51ec50bee161801507ce0bec1bc44eb84a23fa408481f886f30b0c01083e7002a024c04184eb074a0e7c1bc89ba89d70054041815d06ee13aa261c4c3153a0e8458044c3874a2ab21f3c2c320560f9a161c01505863bb45fb4273852e09ca161cbf7058601dc04984c316ea00540418249067631f41568327078107761f481dc8587024c34e801508ea2fdc03b850f1dd2092419d83c107560ecc16482c3016a0dd408d8b3312c22c9a161c5a31a0e43ec161450f97ee01dc049869d002a11d4774824906760f0486982ad064e0a1c14083b7131e38c462e811b06ea2d145938d23166513d607c81aa89870e7c8cc447581062ad21f3c40d263a00540ec8283002e04c47ed842d0c8603e41f3902508ea11c48b587251f4a114467582a30d1e41441e144758c862b9c23a8ceb09861a3a05ac2490169024e27a8093002a1a7437887ad06ea228c5a28ecf25ba321439683ad16662cf42ef8f73161113d6425809317ed0c26324842d07f6143c3bd42bd875a1cb20d8c59b0361068e39682dd0d89024e18481a3057a0314049808306ea05741ba8417018a1bc43d587d106ee26e405c89ce857b1c2418481a30042024c0418a8b06ea0ddc0ae84eb047e1b3c5928b1109aa408211fc0771516168c68382bd086613d47dc84bd052e0c9411f910d1bf51b3e18481a30042024c04183750de20ddc0ae84eb0f561f443d080770f5e20240ec8021151609243dd811b025a321c640831b0d9e2c0c54f872516ee22723ddc249032634e498947a180422a8c05c8b0689d726e44e990bf139d068e34d83090126068c20b90cc83471bc434d87af1012214c184809306ea2d1c594824903463b3c59a41a380ee168c1f5819b221a046c0a8831b23461c941f483c908a6115c19c81a28613005446b830900422a2c4ca85b5049601dc3dd812d06361e8427592fb223d265600a902b05f6235e00a8eed10a71a6c866484b9dda00523e4c5b509ca33223ddc0770496214a377c5b504aa017c03b811c88bb089c22d4309857a13d48bf845c85f72a2c1288d3f05f639041848d2f03fa07e4084814085f7356482282fb1a5919060ac8de70a0e14ca0d3c0d11b92069a2f7c5a71a1a24dc2818ac31eea0ff423945b18b2a1f2208ed1810446066a00ac375002a047434d8bda823b0dd400a8093233240ac08e88d7082216c200ac3750126047432081d9205600542f785b106ee26a22f7c02107522f9c01087390b6a4a0c80484310bdd005608e80930c8211741ba815d20561bc43d1880f002a294c52a857b06ee45544d483e911ad005654581d9004216c400a445d8c861bec53f859b0e0610cc15e845d1ebe0a7c6fd8e410a1a1c84345c9950ddd00565e986f10f46203c335837713a626e44e88d2707d24c7413a86bd065a00522d8c5b500ee16c2320c3750126047434e91f90b6a33ba139c2c704e516c612a8fcd221a050a0ecc28b061106c628485f324c9051e39c82550361024e34d809306ea051c20681d90b62436455b45b1881a031498e84df081a0a2c1418be3002e042c42544dfa14e28ec1d08a4e83b30dd408e8093028e103434d81d906ee19944ee41d986ea024c0a39215081a) (ReplayFast.packedGroup 6 0x11820a1c069023a2fdc12a81430b6a1bbc245c07707d623dc849406980d222542454517953e0ea452a406980d21ce42458e8904aa145c26f9009078a0ecc1da80770b6a36fa28bc48b0de2402c2bb825521a601dc1968fcd221a33ec76684cd1919122e39c811d0c6e28ec3258c4b07560dd40ae863505861a7c420885d06ee195c61b89d0848f29947b041cb84524332034c739023a01a474481cb0aee18dc13f824706ea1ce40ae82c310ba0ddc4ee89d115da275a13fc73906ee305c1ba815d13a246dc42082c2848f253c2f741cb80d21ce46c58c4a80d3047428b86fd00d215dc0e5825512be01dc0cd8b630ace157c75d876d1efd072e31b85770e0e0ddc0e587050c961bc43d687a3114620bc123837515021caa123c6fd0e2e33c4686863f07d221fc12341cb8c9618dc39c86f111662bcc84f8603211e24042fb811b04fe0fa42ef848b21120eac3ba8dfd06720f04115871d1a0a1e4c4da89c913c62882034c5170e72169c81a867102be09544af807703362d8c886815115e6427c0e580691df238e44508f1c8a2f047455981430c6e162428b4ccf86ea3cba28bc377182e1bc43d687a3114620bc667872d0c661a4c1af8516999f0dd44ee4ab38ce2050e12a80770b6a050a338d00b0c970ddc4d341439f9a44340cd81431d9a006c3258b63044a15942278d09067219c4924464b84aa1ce431540b7956602da139c64b04e5070e00c81c286ff006c1bf4c298a0a30a265bcccf196d376e0238dda831f1bd40c74273869609ca0fac04703e908ee0e9823a801b0ff40064e379c6e33c28a3d0a712d5253e281894ea25726a41d189ce953b2a8c54d84971539447627c8a7894cb0e9c1cf8a64a20f02046244cd390820574896863519a543ee8db83331649334e42e8cd2971b11646244b838a122e0a536c33313b127f64fe8a6d20b22e32877ca470f59304e27185f71825167e39c859f24c1014e04a8052a02b09241e4491d8dd2247429b4f758286067251ec0191e9d1eee7ba8cf11a1a0f6c3dd499584a2447a26fc4df132a0e9c51e4aef9eb2343253fc6f11f8d047608e85198676056208ec11d21de00541ba8519202a020c1ba8aee8a33005408e90ef01060ddc1ba8aef02ba1bc428c872514fe161454e90bb160129fe4ec82491091146600a90ef023a020c1ba837715de390418d92ad004e3aec28c807714fd2bbe805870b11121d5457750ef802a0474871c25121bf1ce442450918d5a3902700c41107fe3802577c0b7066623ea569c3e926392afe2948abe95732b4c5778ab9073e459a80ad215082e4aa247dca9b07422bfa05bc0b7154523de8868ecc85c72a841d48a56823b047435690010ed2008447d411d86ea23dc08e801505c628fc47a8d4380ee0abc196886e947f23842c290a714b123d61bb8aa685c7047400a900b0e16222447a875512d60ccc528411d91ee0b8c2bb8d43023a16264d3858911c3437c1d383a5147d047639c825500ee238408e4d43802a28ee37887ad05cd238612a807707d6443484888df9d76006c0a142e78e720b0a171c01505c6024c1d383a511c2237c3858271202a405c44483af0762350a171c739002a402c38588f5147609c442482e305ce154471650df953a0ea452950cda132294247bc8f70aee3f8a4d3d0cd074e0e944d350cd93720ea44d44a45948a0e9452c50a787524332672d2cf02b923de85a801511ee1c2c85388832132339247bc0150e1622243aa88f7066625aa47bc88319ca23d64408f7911121d541d483a711ee23d408850cd874e2a8a863c375160d42d620685a71f75429e1ba8a50a1330ea41d38a9a91af1c0c46b5091a306349283fc739136541662c092bc9adf02ec6b7505197ba2fbc60288d11739160e62284a68473160c11c5045819211ca81ac5510e7a18ba810ca2508be28025d3cba70ad5406e5ce8bef08be301272cce5920e9393e2378e4e95f325b457c4d6d8b1635b25b2c58913d52c265848b6490df1bc44374d55a4662f02584c58b0afe279a075cb0901d52ee69148bb895b32f846008579178d160e2c1858b0afe27022c1c9c50b062b624f1cd5503da02144f14a8d951a29f42bc8a829883113422984b71881401e5dd83ed17353cc638184331e613f8e2068fba90ef1bcc43b4fe197ba2f046408bfa9fa32f7c5e2857917fd393e1fd91428097484c023804b013a127c05f8e4e9f7f303472b4b158d822c546274fa58c6619da7cbc6c11f1713345654f7fa01a0aaa7aad20b0d851b3e86486ce8553381c1544d2d9eaa0aba5b1cb632301215e42b8d2c9ef73c840b48eea99132f1c6448b609eef0d944cf4f698d2e173a620c0f109d900ce0198c409e9f46f41804ebb855e007c1554ea19f2e4992749c6331c5538ee5ff85e517bd38ae37992249c1730042f28be09b970eac34f4bfd95fa0ea454b4bc3924a239c5fe8585178505c677c81711d25372619382ac9b7f0334684843108a936f66b99086885716541fe842b08a5362e1d590169a17342c2eb4d8388621132505ca1712c2282a693c5fd1a4e226a1dfc3bf03f135de5138697145135c65718f689a9f42d47b44ca58dc61bb46524cf98e1633e444448938742224c8634cf98eaa43ba2abccf90aae29a2697ce351d7600aa3c6c3c90f1a0f0a3a0d1ed015e1d0480d924c9a5b3c740b48ee482db)))) (q (q (ReplayFast.packedGroup 6 0x66c0a8821d1cb631140fc842f1a0e124c35984cb23ae177c40141d1814e020c15283eb03a20bbc1dd80a7010626441db43bb843e089c0fc84930bb10bbe1dd845b1f26089c5e841d1814e0a9404183eb07d2074424c82ef0a1e0eac05380830aee23dc03b8d07033616344c789308b1b1dd4809450fa32e299a177c0a70106321c8be901907560eec18e85c51f262dbc1778ca911ed0fae392849d0b1a238a0e8c1fd03f204b40e842ef99520dd45f88d2a854b029c04182a503fa02041f58a6705de1c2c2c7901685df1c1c567848b11ea0ae417743eb814e0a941f5850e854b0a94317870b11023de4533872d0b1f0eac2e7444f8bfa44dc72d42a58236239403b85a31f66029c041844f07820eac1db83270b1e01dc84982a504ea2f0a3bac841194241d43ba458f814e020c03b82a50e1609d44418b9502ba163c55c444f8b4601dc19c8e5b188a113a472c8e511ee23ec6c5861491f733e447bc37516ed2396053808300ee46042bb8cf9078237241db48e3a04e0f1243fc1091f291dd657c8b7a8d33446c07d90e9005918be1ba88f48c1b1d4488145cf9106210489683e911121d5442e87310d821b0c22c84cd065a127c39283c6889f10bc22745c58dba31c22c6c21f03f1122e6b68b6516bd0b0e1cf87ac84532a744b69127091608a2125c3bd07dd08a654e88fb12da08a458041e9a55242b44ee404f80ee168c1f5819b0266054405081f9019a08742178c1d1a4e12dc027844e8397394c0aa834d0731029e34e80a6825708ac04081e8814f092c16180a703960dd40ae8635025615dc2c68aaf202203bc5f886ed1f1a2ada2c6c37502ba029c12582c303962abc5f88f350e56417c71388a68af70a044ef42c3814e072c095837704960dd40ae8aa70b1a28fc35785cf1ffa229c13a872b18da21fc2bd8bf084970ddc0e5873906ea057479a824b0d5e0b0c2728aca8497051c4dc412b86ea092c095458d86ea16342e2858517ce2c822c6c6f30f5a228c1ba886f065a434c13a887f0cba2f94865457b899a341c865448b960e161458042e7824e0d72053c1cb091615ec173837502ba0df4053448b85ce0df40e5848b06ea0ddc0ae812b154e163451f86af0b9e3ff44538275050e21fc39690cb07560c24707458d8de62b0443788c724164172095c15d014f1c2c5ca88831112220442e87551ef2314479a82710f720444053812a89171ce41ba815d07ce0b0c424885d04aa1cc46088cce85cf072c17386af06ea0ddc245815d0c1a15ec2c6460d83961abc379858d154e3ff42e78275114e1e9c3958c6d0c1a298a2c6c70b0b9e2222245c7170e723a24618912b192e274a173c1cb09be122c173857b20150b9e1ba815d0de60b9c79a8de1153115ee2bb89368917137c0e5900b0aee15ec49b848a8af717cc665448b828e333a185c5af08010ba6272840718ca169c6608c830c5e0f8c82784a085cf137c529916714b10b8e17183a705c60e9452141cb86ea1a740e582e7162e2944034827506ee2744174815d0b1a2b045ca8b130746161457f807716221c643ba42e996362c5c034827505d10b9e34e82e703960ddc4e88a511d12426412a88951622402c2bd848b16250b9e0e5806904ea2c6c34c8ca1107e3de443f41cb8d3a0dd403482750396057456083a905ce09d483a884110d620fc7bc87e918a20ccc39587b911ce31b4494821323ae0c2c47842e780d209d483a884105cd21fe7bb872c8fe709544af85ab00ee2d8a0e5c375002a01a413a815d06ee41d44d48841039621ac44a833314b11dd637e85010856473438182690d6e00aa174cca10fe6210444485c10e15072e0348a5303962f4c1748a5914aa15dc12a807707d644348bd46718bd644722e2d14d16491706451886b0b8a2a4a2b3c3752331157e1ba92a68397294c24b8a5080d3005408e81cb00d20dd458c4069823a072c034833b21a618da034c069023a072c37890ef10d618dc869832d16820b220e5c5670e120dd42af833b00d2159c0e585c121a642b495445c18ace157c338858b0676170486989d08b83159c0e5855f0ce2162c19d85770eea01dc26a85c102ba18d479988dd1f9e3cac59f477589aa3f3c2ef85e31c6e275a3b6c86b066519c6034833b06ee434c4ec455f86ea01a42b3857703961bf433884df228e43342c5857f09aa269c28b80770a02473435b90d3065a2d044348f790eda29742af8e13052e10ac46b476d82c64b741f48d0d05c519c63b6858b0ce2350c4e846718eda1bc43d6886b0ce22d0419690d28ce3162c33889b88edb01a455186719e6a057232bc18102f607b22b3c69d195a01a4385888911021d547bc8567074e0e944b5864b11ca238c088464b8e1618fe44485898eaa0cca2b3c70b11023de44448755195a159c866891712360b5408845678e1622243aa8cd31105072e00a81ca8917168c24541cb839601a408e856706ea43d22b3c1cb0ace04748058ffd148d072e1ba869d00d2159c0e58ffd0de228fc3d6886b21a60cb48eb41cb80d21c2c8058883111222040e5884110ba1d547bc82d502ba43ec62889170221159e1ba811d17ee01a447a811d0c6e1c2c441888910821d540ae90fb1799157e03b82aa88c31cac29e86748397072c47041438002095c051406980d204740a18bf70e72222c4af84bb00ee1bbc15582af211e) (q (ReplayFast.packedGroup 6 0x1324096cf0506ce3a9a00fc067000609240af81d306760cfc19c80c903fe089c1108225195e0f140cd8f390e4a0efc050847b093e10ec00f91350eb21d7c3ed879b046a04b47808eff137a168c5b2412da26a1d7c3cd82350eb211a419c83671d3a3a6c6c3910b1d4d007e258836701b2037474f40038982396c1138caf06760ce416784c11cb60884113839b0676057c1248caf22d20f14392871f0e46150c19f83bf0142000c247898b044a019c0cd81f7025a2ed412d83e3051e007c80685550e090a3e14b834f0ef5096e03382250442089c0ff81d305560a3c57c825b0a9e3fc4335911b0622037489a87590ebe3e843cd8293206e3bec1b38e9686230c4476583651d650c463d282931dfa3bcc5bd89be85270c4414947a58f4a3e843cd8759137e01bc01a8f06931701dc12484c11cb608940cd833b03a611640ff8227044232bc1e28543067e0efc0508003091e07dc08d812d13161c8c38f872502be2ea46e38dcf06de367a5d4c2ab176a2ea46cc83651b2d2ed663d91d29753074c1478af90a9e3fc43358ba9206e36ec1b78db897531e645bd909b1b563b646d6498b88f6057c14e82a1033615dc4c58dc31b2a36a46db8b7b206d262e4c58b959b9e0d9c6cf498b931640dc6dd83671b25262e4c58dd106ce36924c5c98b1b5e0d9c6c8498b8f2e1fdc3cc87e10bbe2dec6cd803f22c61954008898a96f71e5c3fb879920ae040411e81ad0a762d962de85fe93170fe44c581ac88ab3424217859b08a92d7e4888aaa922f245c8b98a6096af15dc4c845498a920d9c86a4b419ef21f9439683651f492cfe38981bf011d28862c38a20870b0eb41c249e386760a244f14a8d817226a61d688aa9097190c146cf5b02390a16146828500551af64d489b90d7a27422b1c84b1519122e1d6848b0ac62c6e1d689f28963037406c8f0280bb017403f84b120ed129e39284a6961307f40fc8109097d0b3e04182ce96032b8c0278bca85a3020c1684af984ca0a3a570c7130731173e2e7872a95af1bdc1d387a6959715e40b24ac18d560c6a55cc6f50f4d2ade39c87669567169c0774aa789ca440254ec9cd057227ca54cc4330e061a22549c9e11696161c596439187220d3a540c33b0512008a53ad031139900660128019051d299680d8c6894c715dc43c816e8833191c20c8cc094bb103448e86608c8f1ab432382850ccd1066374841901f1292e84e8fa2948b178c7fc906a94871c5c0f14a21944233ca51fc5df14f128ee14489d694433fdc83549e3804604724ebc81f02392726158918a936b09f46d1422d951608b24cfd05318de15c616082ae8147028c4e6422d89ca15c43558409045a129a4a7c2550e721e9c5728fc70eaa177c1d5862d2492133480e40a3940204fc57580a3192a26da2a8d0530aa2253a4cdc0b7214e020c52245c18de217024c8c70b11121d5458a45c1a0161eb42e042f18d8a133426a8b1f0812207c13a815d05e237e488249899312191c525498f8c764102024c04924fd262620189df19e9259e2f2885a929f36d40ce4931952e049c5e34925978a049c54a491b82362d3a48bd1732585244656a8127149923ee1d2821c82cb13c42f2816491bb08ac93448379b4600b41f484590ee51ad622c8f8e8c1b101c6d19143099a1832060c6b5018223720b2c16502ea05a48678c8082cb13c430b8cb3106e059457048e599023fdc82c42e5800230341728e628bd31a5c6508925133e20fc42083151ef221ac39586c10d8617a447848d990d245422f7c7390bdd21fe4f99071139921b62ff8ae31cfd21369258988908f04e420785368a47148c68a461f8c3e34522fac5f5248e2eda401c69716a9148e2918846841f083c58783a714d11dd63ba8aab07422c3a3bac3a5073e2aea354c6970c5f09dc7494613976a323a306c459194d148e40485228b9f421468a458f96963c4c596458d8856277a2c5c5031a15087613b821c888b47740cd844503310876379821c8abf0b1c985450f9a4e380a24cc3fd1619118642688a308c1125e158918b02b90fae7be8966877740445ab80ee85df03e4436427f8b4e101c80880ef035e236453a427d813634a443f81f8812f025c794427183760e72114cba91771013e34e804e83d3147c293835b0a35013e053804f1fda09f42af827103d208a2138c04f0676029c881802304ca09d4143827104fe15dc6148ad684e309f4138427f972a299a13ec04f014e092419d83c107560dd47fe827511ce05720a8c249013607e419d860d1221013e053827d10f2169c0a8804f04fe09f60a8804f0452157c0f4c27d0b160dd495481e9179a343c26a83e902c509f638588890eaa0dd45e6837714d908a61ba855f06ee305c24b89d0809f029c77680a702a2184c027421d8f464b1c715404f814e0544124864d0106087444188a30e1623dc4cd83c106720cfc027421d86ea08a20a8c0a721c609f40a880a70e0e020c5338635043a15dc55780ef161208e4954811b0d510a96396869f1f16228a13ec151227e029a0a8c0a702a221e42bb8d3f065a32bc1d5827d0e1505460538151049209c63178a67043b1c2c1f3888311121c943aa8f9683a306ec09681f682a30a941f4815114ce18bc8cb4151814e07441e0832d02a2113c47b827082a3029c04181d107820ce419682a507d2143c2bb88f700ee) (ReplayFast.packedGroup 6 0x8d45be80db05860b1419b839b059e07c425942cf851e036c161833707810b0e147823516fa036c35982c3017603240db8241195e2ffc74c8b9f09da135416742c3851e301c65783170dda2ffc161845906210c5e147823516fa036c1cb83991a020b1c0dd8bf3012e2e7c22f83170e720b0a04bc6af188a025c0da4317851e08d45be8d0117e60e640cf845f02ce0b0c2ef82511a1218b2167c23516fa0a3c0db839b0efa32bc5ff83990dda3cfc7a8836f1dc2089464e8f650bc62fca161c28f046a2df406d8bff22422fcc68081bf0dda023c6858c9d0bf60332147c23516fa036c1d583b3076a0b0c6018c070e5a228c42e82cf152a0a3c158919d0d4a18c422c8c0705ca2e7c22f8bf3004e2c72147c23516fa1c6437d80db0d5a3e6c5ff88250d1a033414786cb062e0c44376839d033e06fc8198bf2862f1164260912111b62fca188c23516fa036c2df8bf31e660c42147c85d16aa0d0c37b80db10ea1a8c2778459051e0c465cf82e5988a00b2167cb5505271bdc14942c387562d541a186f701b6301c31a872d2392228c158885d10ea1cc4277833b051e2e7c8818a9505270e9c7e3428f88b22d5411a8b7d14e6117c54a85bf17e5096e39688a70eaa47244738f550d3d08f61188a20846b2d54105c39f03e71bdc1024179875a4b5a06dc20b02f22a540f98bff15f60ea411a8b9f010a13545aa86f706860dcc51b80db1806241411e835d0236444c03b85af07d2085a11ecafb02f22a541d48b550dee1f1a06dc179152a2bec11a8b9f010a2d541b98a370416103437e887d00ee16bc28080db1f763bdc3b7842b04d2318211ac20b02f22a5411a8c0316aa0d0c48286f315f60ea43d18fdd06e60d7448d8a36846b082c5aa8373131228da105cb55178a05e454a81f315f60ea4492820b17be3f446b1420b82f224941a18bc50dea2a5457d83a90416300c11a87a31fba337c1ae423582f22bec54a8b9f010a24941a18bc50dea0ea43d1871d06e63f743c98a370b460d7490f855104ea08ac03b8001221a237a105c179124a0d0c5e286f5152a2bec1d489051725082608d8ab2840b0eb47e341f395f62d5437b8179152a0ea41b9894f146d05e60bc8b5481ff0ce400180ff0f8105e60f98eed02f1080e37b87a2840308ac93b41f395f6301c0418b7d16aa1bdc85d41ad8bc21ebc857881d0456319a0cdc22b0dee067c04081f1152a0e9c4a3417986e628da01bc6f7058500be01780371b1d04ce7f7884307560eb439b90b121ce27ac37086e3078a02c41cb8de913863ec43be84ce825b276437a872d1f8e228c1d282bf138a48c46d08a26820712ec79341018a5e3e52070c697168903664ed869713b902862be857913b102264018b5080bb08c430e401f85ca3efa007d1b10c79000e00784bb0672000c124815f03a601dc0c88b5b03fe08946578f39033610fc2d185ff13461b842948f5f184604b40088dd306ce369a008c0d910e5003e1248339001e004403b90b31b81004600f815f03a60ce400880e100ba132472d81ff0d7640dc335879920e6361a02ec01100ee007c124833b067e0ce408087990f2e41cc3b284d70a761bbc02e80c9044e088411283c5077e3ce42ff80a10b7a11ec4de405d80ee004400f81010f3241cc26b8d870112003c22883e90a761bbc3e780771dd2347c19d853b00ba09245b185770cd6057c6f58da719fe19b42a2829d0efa37146e68083002a32241bd835111d504060708077001e057c0e9903703fe080c08085a300ba369a080c07701124a0a070c077001e03842648de481c301dc72d8227044a2e52008c0770112003c0088dd48113000c124833b067e0ce42628e5b044e088411283c503363ce439283bf0876040a008c01f001e004403b84c509923772008c0e1095601dc001824902be074c19d833f0672396c0ff82270442089411a8caf078a066c79c87970e4a0efc2d187f70eca02842ff847b093e16f421d84651b6200440d6401f803e003c00180771a0e15cc6f1401f8dde01dc00f822500b9007e007800302be074c03b8ddf1b3a038410182351bc6132472d822116f636ca007c01f001e019c02e85a30aca4a0a02ec8ff0169003e00f8249001e036406e8e5b09923c62007c24900ce064c001815f03a60cfc89a875b21160814044800f03e62264147400f801e09240fc400f811208140af91350ec61f643ac8179209a0924033819b0aee064c099801f0006177c0e9833b067e028472d889908f612a4262800f1e1e3bbc74e8f0d09ba0824080823d035a15141c5400f8676019c124819302660cfc050847b0756057c89a87590fb605e4234875d03a60cb4753800f07aa361c26b84670a8a30f47788cd90c7601741b48d51057617b418b400f801e019c6668ab1093a1142044c20502be44d43af879b0eb6422c3ac87db08d20924033819b0aee064c099801f0006177c0e9833b067e08d44df820104163a3c72d8899098a022474680a109ae11ec4c389bc8417057c89a875f0f36074c4df82050eb6422c12480670326000c19f81f311323b74044ce1d005e022423f8ee0840b057c89a875f0f361d6c84580670492064c00f800303a60cfc19c80cd0992096c10581f3051e26fc1028e171d923574765428f9e2a388c0178d5b1e31096e0af91350ebe1e6c0e982350672007c19f8249019a))) (q (ReplayFast.packedGroup 6 0xddc1b983ab06ce0d941d68b0f034e02241b48e5307360e64375834d0696368418d831903650da618886b31d710c463be8397069a0d2c18d829b067206ca0d3c36506ce0eac0d391b11dd61df419490eb072d069e729839b0efa1acc7a2412d820204b4099837306ee2d2a099ca2d06ea2762096c7810b5a0c441b9810121621c0450990e71452281c2788133025a0da41b38a2b06861bdc31d88550f3e229440287330a8e19ea099d0b10e021cdc0d3412d86220dcc08090b10e02284c50387810aee1b7c873812d13f649046bb86b31dd504b6278812d0266221c4b54311820227648738b4721621c043c0823f8aee1b842d6823e85271cdc87381010c8a0cec80f827f843233ac122cd8d18f908fe598814908521bd4278888d0bbe2fc4122896b2186202c4078f790ef21cb411f8aa2848b32742ea8b0708b20eb494e815c847f0eac322422d8bf63dca104c5810bca490a102c04f0c6d05ee041847e827b04f48c7410182f600040808205108626da102c84302f6000439c820518960eac14989e0840b00040bd822d040a28044f0834314ea08fc4e683a706861bdc3bc8fdd04120d7211fc17b000227841d386f702022bac5c9422d800205ec1028a0113c20d0c1d387c30df61aac65e89f3139a0eb451c822391563c42102c2050a320004421817b1466081439c8c4b13c20eac1d386f31f8d08160bd8001040a210c4e64205820202140bd847b133e210c0658001040a09d485a8a74840b00040bd89e106861bdc080808501960ea48158a33040a197488a83a90d7e1ae2102c0cb0b4e278437b83e90a72330418b811b09de43fc1ae8e2d0f96193c368417b86ea040405386370df600040bd86ab0f8632f44e7834713721bc40c1c3ad113a05720bdc0010202029c31b80690512269c13a87390de21af419683c3075629fa0b8c3731659055e1b98b1e81972bac834400186ee00042ce82570e72040423f83730196055c0b885df0bee17cc72d8b4307860eac389820f161e06945544171800216741b980cb02ae095c39c81010c0634640b884e31cb60f0c389820f040a2c3a0b8c00102db1ce42cd862682af166c39c82450bf218a41e284412151032e2cd82570e72055c06580cd1cb637241e141578e72091411181568197032c22a400186ee000408088430e720dcc59c814902da2aac80f8c4b0676008412b8de90756340c5a8817102ba18d439688a310ba1a8c22c817b0aee09fc58f86710f5a2d0c107850315861c4a0bdc3ab0e5a229440d824f168631d41e880310c460de20b8cb2d15d604fc2be8e431c8e392435f86251c8905b61bb884306e62ce4080847f02da2cb4861880f1a321de20b6c10102da169c2728f49077505b616a837710860dcc59c8149020211fc58f808502da31bc0b885770302060c3208d811c1a0a841dc842082db210c1b98377020211fc59c8149163e02141d482d502da05ec2bb86570c821e4c61f871c82f7040416a816d163e02140b8c5a70c8238620b6cc250ae1050e13a8ad28003210c1bb8373020211fc59c814902da2cb4575813f09e2430c2be8c55101620542ef88170f0a152c20e800101b61ce4080817b17ae05c458f8085028505ee80f823f1bd202247244171967213c4272822d08a22d441f4852280030ddc1b9847f0e72019c0c2822b203e2f5c8298001010a465458f416d86ee0dcc4218b390292036c080847f0dfa169c815864116a2022464f86331dca05b442b817b00ea01cc1228e4902760c4418b81091c360fa40b881df1cc911fe1b9837714c104066578d3f0e7204042b08fed1cb6089c233c21f207e13944ca4101819603246848843195e34fc81f845d207e131405f87391fda119c52785a704a226540dd846b08a241e40808fe888d7010458444678e321d9c0d484658c6e0d4e1a98b5088771bec7f5442b858a0ecc1cd41dd9f36020a04ed213013a487402b418d89e60772044d1990111044e0c6874b1bd2044c8f7422984522b62214cb2508520dcc68f8a0688532eec1ba8b2487c708646c6438585720d1c1c24393898e12f4226438b872641921bdcf470bfd0dbe5bb858e86a301dc0b7434f8d2e1a6c519431f8cfa1a0c32c4317827e04ec0868530862330942359052859f413c23184288587041c08040c18c6a026c88884cd01810a3e39b84fe82b7081c0ad802c846b14a456e802a846708cc18f86988467008c4ad910283e30eb474a41db8ba612820cdc45f0b21036e06d828f03e2066c2668b55152a0e9c37b8373146e0cec74483c117fe08ac7fa8d4d0e3a177c71d85e30aee1e4c5f988ad03b6067c38a8bc4833708d45be80db03360b14167828f03e208cc54a8b550dee0b0c5ff83a706e628dc3d58f790782185412980cd0e5638ec2f1913717e5066e1678b550466036c357828f046a2df41cd830303360f02167c33b01b508ce11982c3851e2d541b9805f146d08ce11a8b7d051e07c46038b9f16aa2a541d386f717fe13543d38807046608ac1618ff507320e6c2ef86ed05623ccc35385dd17e508ce0f88b9f16aa1bdc54a83a70f563de43d3875517fe135406d82d5133a0bb4359872d1d6a1b1478c83af076208cc81642c3833e07c45aa8a95074e2e7c37b8bff0f5e20043c884d50456085493b871503ce15dc5e2811b19fa33c429a8bf307d2412c60341f1851e) (q (ReplayFast.packedGroup 6 0xcec16a893f12862d2c017847f046200fc1e08ceb1f7a019c158815d18ae18d48e482091f0e0d9c1d78b390bc6179c5a183b10bbe22b47298e151d8e033c816406782be146401f802f06760f047de8ceb0366292c69d836b001d00fe0af802f00ce11fc28c8d031bc22c3c1da800f1ca600fc0aa4067875614645a882b12392057201dc751060500be0af851916a20cec0178b0f001e394c0ae803b07560ed48e48155056200fe1a6839c80770f0412081ca805f057c28c8b5102ba18d41d68b4b1a060cec39688a3239221742f682b10d4613bc881845902ae3ccc5a189a3004e0554007c02f06ee0dcc5a8817b01b604b4080800f167200ec0a485810bca2c3c52f8347075a229445487cd103620841b8854d11da400c148841d02ae11fc347815d046607c45eb400f805e0ddc1b98d0302f6036c096803f00ce133426a800f02ae2c3c1d68de11f8e11fc4da877480cf04041bb837302f6036c01f8a9302e204b403383dd023629145a1813f0bfa3cc42fd85df1cb62e64464406788661c0c7af807322be054a007c37702f6036c1b9800f020204b4017803b007e133426a86bf02ae019c4da808280cf00fc0b8843308fe2bac09f8231047a0f747268c6b168601cc68881190a1500ee1b98377167205242c085e50e56223445484f910422d0c801847f229206fc08d854303f234840b890610a06252c26080b10156240c1e08fab073500c61188208805f0ddc1b9812d045600bc0188b390b02179464c861a80630ddc1b9817b01b62d44007803f005e08ac6818031007500fe21987030c921654495403b825a0ddc0ab822b06e62d44681817b01b604040b88a932312187493b883510821fec15f883d22ba147c2938459168613bc575851b049a226c2df82750f421dd2018c37706e610cc381812d02022abc0b88a930c3a20d441982bf1ef21cb41af803109de249c2ba40318e9a193c28f402f84560ddc1b98b51001e05ec06d812d0202135426986bf02ae00bc3818aaf08662a4c01d803106ce0e3c4c68b83168500c65578a9308661c0c29d8ebf084e1f9c3b28ebf1d8e08ac1c78b43137a142476085751276265c2ef821b00620e6c60a8cc304b208cc3ba403b88661c0c115833f071e2d0c284844f20fa0f442ba402f86e60ddc0968b390b0200bc0b28170805f04b41b98377167216040a484d502ae003c35f84cd16a2101c01d8655005e3ab422b82a31d8500ee75e8ed71b0a1794769402f86ee04b41b984d502ae003c2038b390b02052435f84cd045605ec06d802f0ee2114420e8431085a00fc01d853719d213bc5a183d90a9500ee37e852b007500fe1558eb1052e25fa01dc31f1d8e31e414e8ed0805f101c2c0822b00ce01cc22191090a6e046c0c292e50f05003e681837706e605ec06d812d0302055c01785150dfa039c8568b391bd205242c08ee5193e101c76a806d1dbe02cc2218edb04c20f343f387b707ea00ec01f803d1c363abc72482cf092a0a7c433800e8167052476f8ed5193e3b9437e85151b4a11440bb80b3006a1074724875b0a561edc1fa84fb07a6152c40c887506820d843408eb680db112c21f8da51db600d41e68d7f0fba1f8c234876300d9039e1bb8181005e0dcc5a8817b01b642b41b98377167205240ab812d080e069c45b88571d4a112c1188edf01ce11fa0d3cde71ea614da073c37306ee04b426984db099a055c2038b39029214540bd8943127e368c5eb80d1116e215c7528ed5088608bc76d8261079a1f9c83987b720ee0fd419782791d8a0a8c75740d19bce3d4c068402f86ee06040ab837316a2069c266802f048a26d41bb8bd706e60b640ae402f86ee0dcc5a8818102ae069c2668101152605c40bd80db05e214ec38184331ebe00bc0738073036a09647d3821b02a506d62198703045604b41bb837302ba0b645eb81b50136368c28681db08921a220edc1fb033e394c0a985df0c2e20d44128ced262e0fa40ed8b4282a710cc381857522c2329437386e91a5d039e38184331ebe08ac09681011a4a11441f4840b07f633b4015883510d6143430b86c30bbe0cb42ba82af1ca60b0c0a9870f1bea0962017c24d01da039c575813f019639e46c7802f1869069e080837706e62a4c09681a70456187482d883885e32a4c59c8de90b762f220d3c1a7048b0ddc096847f15d604fc8e041a786ee0dcc0d3832d06761b1c5eb886b12da06a458741a79b960f020c0c37306ee2d440968101030205c4549928b0ed906061bb817b01b6069c096837309aa11ec08081811e2e091478f84bb09da42b4094418186e60ddc096817b01b6060412282f111d909162ef85b10bca2ce20d3c12d06e60ddc26a8b51045604040d38245244e0bc62c48838848b0ddc1b9812d0b0242b459c41a782e22a4c945915a82f719ac1b98377034e1cb445288a710621d5412282f102f62d42178c9771f4a09d434286c282f70ddc1b988a70eaa04b419981571146217408092410f8618c45eb815d0d661a946bc8b8921b605ea122c37306ee19ac0d3872d11462174044815d23160ac43b48bd717120ddc33583730112069c39688a310ba05748c582b10ed22f5c35988a70eaa1ed4096810106220ecc1da808308fe245c11890db05e23364196824486230dcc3358089034e1cb4451885d06220c6472986b31e750c6624b839a834f) (ReplayFast.packedGroup 6 0x309402389b0807b00f4873832e807b00f44f741b988b2441201ec323063e0a44197803d0bca16844f3403d864615dc18f829103960cbc45f88bb0e56228c45288a7057e206c4188755066604cc2d089e513ce1bd464084f122aa13f401e888d037221d41b6867686471e04197431f90860cba026c41301d62d4c026830e83970cbc0e5831f196e27b20e5c0d913e227941a484f1063e27b437a832f03960a4439a835f07d20d842bb8fe50dba1bfc19189ef06ae1e8a1b0c32f0e6a13c48aa900f10160c8c7bc8717120e27a21afc32f0e6a0c7c4f6835f06461c84796435f93e227941a484f10dea0cbc3d1880d13de0d5e31d8854839727941a4831f13da13c42bc860b0dea0cbc1ab83e9201e03840e543578c1643640e592e686930d24197431f8d2e0c7c19743499fde279a197c1b513e50c8e1d287a913750c7e87389ee8633140c80887ba861f0c5c29c411d96a6047211ec1230479045608a839085bb103420c42d18dfa3e6a139c28104e5070e01281c2858700941bf42b98aee0ddc1b9878100010a963598d4e84b3011c662424f8e2e1d0211fc6f30e390636824931c830304841d392d4823317f47b985fb037e10ac4ae4105a1ee3f1207bc5010e7241ec2c98181120225547e0856e8143057403280a1168a03dc51d8b4a81ef01940508b4501c30cec3b48289124102860278b4b01ee2cc405086f90e6e03840828b170c6a019416a8929125a19c459d878906320b0c5a3410580ca1abc65c8291075a0a92050c0e1166204140508b1681c3193407090e7168d0286598842900ca290c59d8d1f01b2028408c8819049d04662148065057e02dc8618a58820b10a431a92590efd03de0278fef169502de15f8825031901960328b4b0e6e02dc5a38d1f0e1a42c43c0823f01b102de03290e71695019603280b7168e1a6c1bb89d90492266c3788fc705ba21ba032c0b7168e1a6c3788929125a296485387ab1f8e402c82e886f15ca1f94187821301c612bc3bb836521e219dc33c83d70a7a019205bc1190de22a8c0ae80b721760a4205bc105002a212c32191d30de22c5c07b82b922363054330872510920a2c14180b701060964805909305de2dda15ccb1702ba2a8c7a682b90522020c52c82c1010a38f207bc27515460ac416880f714b104660278b44820b102408240b7a14e02dc0418a58820b2a8c0828083052202dc0ae86f10e3a1f5c05c4105823a09d458b8aa302ba0fa43788a59020a03dc22f82b916760a4414181191bf50c661f485ad1a190c4637b929285e308ac3a942cf880e2abc2728cc10b4e0ba425385032046413c1914291960e431c5b98d1f05210b0e68a884110d620fc7bc872d02c61cac49a86c285230dcc4f5427995d6029c50442619576154c5b3814913e5069e5a181a7167102460668c4500ea0242122c27504ee207c5f741a7834e2c7a117c3731685076e5e78b84835b18d443b41338b5e04cc2d681ad1402169c2bb8595045e28b449e8a1a835b076c09985af0b5a101c0d68a33123a474a0d6c5af0b5a16542d381db080e03641178133145a286c2bb864d0de60914512860d139a29d41d2871d0f96494c08d81ac848b28b451c8635191e44a4451845910ba41848a1887e846341c4519422f826616bc2d685a7145a16542f28a1a83b704cc2d685a70b5e16544db8a2d1436036437b818b874e4b9a099c5a70b5a16bc0c58132839703641d289bb0106269a0c5c5770316005438588811ef2072c647840d0b2a16bc2bb89f714321aac5458991142d072e0278577002a1c2c4408f790b2a16bc6478a14836b0dd406c418b8aee061626a80151589052e28185d719d24a7c90640d981b2052c4f081db13b6061490a81ca8297481c06cc0d9020215dc4e989d90f02214206cc14b1086052c7f780d88297278400a89e102961c2c44487550369052e23d818b02963fbc23d818b93c2076c0c589da8297210c06cc22f13a62754050900510e227640a581db01b227820a5c47b09e222e445a89db151649044ee8631191e0574309888d11464a540a582bf10ea0f3c6408349007a1cea117c9d313aa02844ec89d1044713544b340d98c9a274c43889d91fde275480280a109e2439c4ee80d90c66323c44688a3114a21d4418836d1f4907c61f686330d2e34543bf884108c1076e32682048397005481589d113b24aa432541b593a2040453641a791a205720c5c9d1030b061454589dd03161c2c444875508121aac58a815c8317062c557810111e9062e954902b1e5d061634d869d13ba2a2c4ed41818b2618aa0bbd021147105c65008ea3136d055e1da83c6823300941ab40e783160b0a067c5db0dda375c29440c1860e3c6c04c82c7005502ce0df87b90e620ac422c80b19be60e72036c2c5012d019e35780c0805f28c406d400182be00bc5eb8001161e1dd41d683470446057201fc6c9070900060af803f16a204b4017806702ae00045eb808308fe267c11880850412032c90a8b3880cf057c545817b01b500fe0338b4b007e057c0178bd70de6020c23f891721b620d44519059167201b45a1850902ba44c47ea872a80db2d2c0af802f17ae1bcc86d883520b22ce42f185f100da42b4549406d8de6193406d808912ee2d0446c8ae480cf057c000403f961e0d1c017815f17ae1bcc0c1402f82be00040af851916a2))))) (q (q (q (ReplayFast.packedGroup 6 0xfec015801f20a609e43a282b10ea2033c11390a902de39ec09640cf80560edc0678dff01a21c0c71a8ba70c6219fc2ef8e831f0e081415c8a3881a305bc102886c803f07dc71881bb076d003600580e5052e0a840078447111e010c1e48739053e39041e082990f0207f4251830704f201d400f83b50596003200fc0cd00c613047e9882b003e0e3a007c0e500160a8414f8299052e0344082800f0366223c7188103a0aa0eda007c0431c82081472088790f02010423581fb020608ac72983511a062f5c096800f01b228041d29276820b0a7c150800b01ca0a6414b80d100821e040348043019605c41b9800081a30564080820501a248fc0d983e3111d034608081590f02010c081835101a2400417f81b3071607ea068c101010203440078a331402468450d8a0f07da272c8aa410382061c0c17d41038e0601cc03a83eb0866143c0158c210a1a24ac750844c81cb002c150829f0efa040c00d826d052a0394180874505fe06cc4478c250ed638c48b240e58f020394081826f004a1df400582a1053e1e041618ac1051a111c02080db02022f5c0bd801f01b246841ac8c3a82071df400582a1053e1e04310829b078606cc1e080430e723c6c68c8ceb00e6040c33189d70cd21bac1ef80db020a05ec3ba8b1b1f8d040e3c080e5840a2f5c06d817b01b228cc1a483a50c5d010e29c80451ca9003600f839080170a8400583c1064e21ec8d5888f0216010c14f878107921c7c39c800d060e0c0407281cb013609ac3be815907d6480c25f841b021a1a0483e8609188211340b78235020608146b8400d853e003414f82a100160f040a08781028a000406c414587561bdc94441418f0207ba006c9d70409002e02182a1053e1e0407681f5001a04342968141027634347dd85010a0a21e4120802b052e0a5413580cd05fe0e4c005838f047210dc10282a4801738a400582b90691003615081f5030e08ac0858043053e1e04006814503ae12fc43c8241004a069c3be87430536188417f832904c22b3c2458e251e95098617f87811c5207be1c889d717ad069e43c878120fa298c3c08d0b0112212c10240898bfe2b8c771812d06ce2632006c29f054207d4076804320223f8c298843d07fa0034044821902023632044c13b021201a429883e90f02340c37e818702360f0c0d98dfd0e3e1ce41838f9f0596155c9108e370f5e0984571881d17ae41440d38d23068e23e2006c2a101da14c41fe843d088e0a7c7f1901103ea1e040f78241001a0a5c14a826b019a0bfc3598aad08ee132c2ef8089072308145eb40899a06002c4be8088871f1e0411c83788217010c376826d021644ec021810b0282003409d438595be013c56d432186422534906853286ff140c629421b8436363208cc1191ee617ec59f437b8a1a1a2a1b6cb410f650dae400883c82eb13e40ba4369993a2c0a12ec58104b903ae07586ef06d103ae47b836d0afe0daa04ecc2901d6104c35581371a1a02721b6c57706da04742068283051603e47e443718a2e0e941d38a4086db013c79b436b86ea02821b4c10106ea4aa21abcff510c208ac2bb81fd0a7202045ed434f9c7e2a421a4c34f145e088634e80da83c70e843d741d783de04fa078c3a301fa11ec26a8ecf0bca14ec3058c8f15ca259c7e788a711521bcc2c0875510421b1430c81d71ae6357c7dc84bd0d7613b433580f1185a01c43ef876083af074c77a81291ad213243038221196a07540eb8c7f084a316207ec1e301fa0d241ab8af486bf1bcc42740fd87460d8407e41e3a1ce078a07ec1e306920e8c2f280fd21ce260c57240fd869203f41d18ecf06be323c454882120b22d24519435fa59603f20f1c36903c60e8c76780db01fa4b2c1af436983c60d241d185e506d2495c5de436987460d821afc5e506d6078c1a483a3104a449c0618bea86af0e8c7678825224e030c5f741e3991e228c15f87d307462ec4454882106be2094061885d069219ac07e8ecf03a60df42f2853b0c161acc1ab851d252a4b9c6b98c0f0bfe271c6048d47083e26f43fa87e107e634dc2038bc103c62b421abcbbf17da4b2c602434981fa0e8c355840915160d2465b86b324821ba436f835706d2323c45188a90fa60afc410905906be0db486e8a0c86db179429d860b252a0db49734369a48218c43748a8b0d66102435583a30bca14ec3058c8f114622a4410905906d244a43d6836d88b235cc982837a86d3347c51a43578a76182c2ff80fd15161acc1d185e5191e35cc44f434981fa2a2c64788a311521f4c15f882106be1acc1d18ecf191e22a4410905911461f4c204837d0bca14ec30583ad11a60d5c1a490d919110d5e2ff8dbc869304cc53b40fd81fa0d241d181d30bca14ec52f88a31152449c4108d1f13f903f61a480fd196e0eb486a88a9104241641ab434987463b3c1b480fd170e0d240188a0081fb0e8c2f280fd06d7228c52f436987463b3c5ce83618de625c21a4c1d306fa46441a481a509d10d7e1d185e50af213c42908e8b0c2d0d5e68f89f4869317945ac8a6b14be0e8c454882120b227e47678d1f172d0c8e2bf91e682fb02842c0822282eb160478440b1837e02c2073c22b02be3dec0ba8e87025a379c08381870a762db47908f6d0c22183c7b38f6b0896156c6f58f5d02fa12d44a280e71ead0c7e1218fb28397) (q (ReplayFast.packedGroup 6 0x4fc57580a3014a02f405f801b003a0b342398e6680f703641d28a39141e0fbc03d819f037e1f5c2b4803c816f280451281770e8e3f6203fc3a5040501f63988f2b0e5501ee37a871c80f302dc41b883518ed01d658f8a61010a2aaa025c4130d5619a48e990250806052c025404980ea0ddc1ba807f009e039c17580d901da0a2418d8077020601f403a807b00f215dc384910d049201242228e1e81db275c03a407d80ea0dd403e8075009e01fc49982eb0df641fc05080ed05da212c141828b01ee248c2bf8103802a1c2a07bc2eb0c86198437d83ff11ad03b603a91e7064616144919215123d01f60768915135201f2076c37500e901f603d807d0719039e03a8375126501fe441885d00fe01f43538a6700e9039609f86fd02e503463188cc6819f169c1f54089801610a203ac075108602244cc86fb05f201d439c807b00fe41fc4c280d1103a033c2e585c912d213e42ef89790b8a03da068c9a500fe01f443186a681130be44d2807518a2219443187d70112033c4a489690e320b42044c08911e601ec03e83a321a1033e04488f300f601e43c887c5128502264d28089075601fc03e919c811332bc03ac08900ea033c4c2807b00fe3244414880700fa1a9c4d240cf8f02347c06780d1000216b446140d181a203643c0807f0b42076c49140d180fe01ec3f6882d0fae20a43ff8827101e1e042bb8c8b0e6e1be403c82b7024e173445f88b103ca312446040cf9a3e000446540758112264c4bd87810aee028403a896f0b2e3fec21488cf024a322a03ac7810aee01ec2f5869500e9022604487370df20be44d940918f0216e406c408980fe01f44a189a5011225242e6890b0fa902264d2808911e6264c04181bf00f601fc03c807d012246744ab83ab013612441cd893b1c41024603f807900fa32ac624408992860e9c37b807f00fa336c4d240758b72233a000c37306ee00043c080890a3242c437086df0e0249042d6837306ee00043c085770e6e01d4305809116422a7c58986f509aa216c2ef8bf101a2489c02e822b019e2952068c8351042436c0f1836914a9024603a860b06e60ddc00087810aee05f404840cf993a2f44471409180ea0dcc048408986e60ddc00087810112033c2d08b32819f01d41b9837700022b2c2d68b2681130dcc1bb800121ce1e040af80cf01123fbc2d6829301a22cd41b8836c81a301d4379837306ee00043c0857702ca23849734089819e0dcc1bb800121ce1e047f785ad00ea1acc1b9815d05b2039c1048a9f00ce0222067c07506e60ddc00087810aee439c39b86970e1a16b459a8165165102460b28b1081132cd45898df1164101d61b983770002210c0504043811e10ac693403b8782223c01d400b8016003c856400b9166003c687840f001604ec08487870086013c1fe840d07d201d46fe83ab214a013c06d883f1a2901d606d80750d2605ec1a44075841e340c7db400b801e343c28085950a6604c41fe833b161a002a021cd0f081a003c3c38464803f43cc183400f9a1e010c007859f04aa1ce42fc85f71e45003e5578fb5001e007c206804300d216543c08319041e340c7a082b100e6231c691401f80860ff428086b71c120b1c177400f80860ff428086b7001e382413282ee801f007c1fe85010d6e165437e807504d200ac4ef814f001e066203acfb50b2a0c6424c814f025e40e42e881cd230e085421e819480e72fec5f7817916f101160158dff1bad010e7da8595155e010c854807300ea321c0224075808601cc459859507fa140435b8fb5155e277c1638ae71e9e1c9403a8fc1203d01d62b685fb20121c4a039c04307fa01cc03a9187029e2c3203acdef20f61654854860509764a0a039c3fd0af5010e021843d07fa0a0428086b71f09010e5578fb5085e010c02285010d6e0bbc2178aaf0a021adc1fe8dff087a48b400f86fd004a0b1c1ce878b0aba0aa2022d01908b61fbc6a482fe808710f42ca831e803f16545578d0f003e3ed47fe871723da02bc38c824f08b60acc21e90a8803f165438c8aaf0e2e343c8f680af190e14042998a9911220022007c43d089224aa006c55f0105002e15382af01ca002c150829f001e0a6414b800d020214e498e878100860f0402282791c62007c04840458a724c740398075008a032400f4045819a2dbc113815302de394473b8e471d0239840b482050caa28ca021c539263a1e04021827904360f8c7d3807302a605bc72383671ce9010e0768241019a007e6228d82801b003c022800d01da0fec14f881f001603bc150843d088e039414b82990f02007c7298e150056045c83e810102fe05bc0de8088803f04041508781001e002c022800d01de34641fd829f103e10f422380e5052e0a6400f83c3036637f4015871f0e46010c13c802303f609042498c43046a02241a8850d091649942ef80ce81131e0404484c906f1022611581130ada0222021c00f0016003407680ef053e207c150822b087a03943c080432002008c7ce849304363e9c0e1856d02de0226102808880870a8414f82cb0086040c1a887031256044c2ef80d08207398473982d70721034668c848b019f08143ba90868087395c7358205057229d200fc3e30432008c081400d887a011422380e5052e0a64007800b05420a7c3c083c1111e46ac1e48e410e3e1ce4021800d0926) (ReplayFast.packedGroup 6 0x18e3598d74806703240bd86d70da61b6433584310d2249f414e80fb0992018c2ea817f185e35046738d610066354a008c33f06760ce40af817b0e461b6472d81ff04860f140558b6f043e064c2eb817f19ae30bc65d80111142074c12c8c5e82ff1bec37c8b0082f705ec0bec0010df61be4102802282f70ce419f85a300ee392c06690631f6501e62c380788247048c47240798bc601e20bbc6f50bc613cc17e41078f463f1c893905d15ca20c443582131f4a1b0c18a810682e7217c45281719a661ee20b4c0210ed2272406d4165837e10ac04780cc82b303641d389aa82af2de413b8b0e829744347ba4145800640520a0c247201504ee7ed80772219047e00080b6823300040994117814200545248be70226402c90a90ca8227044c0008d1f142d044e59a837501b50446381909308663d7c3874049809217a2086c0490221042e02487b0820f01244784105809240b2081c3dd0326008a07bc1bf011e2a041f286ad0ed246ec14482c7012a2afc33340ed8be6167a074c509085e17ec2b540d78b46047c2198ac91c250246000809081ab000450240bf817e2cda065c0011d1201ea05fc23b06e626ba05ec373140902de0da8022814b10a426a8b808147031c1da81b702ae07dc0fc86db1e160e6a01bc0010045009e013915d09e6204440587ff1046120c60584cd0bbe00dc0ae91a7110e40fc54b4037a2ba202c4118c0b0bbe20443ff8483099a121c40791a90dea1dcc01b80a10f4640fc0ef8a60806f1dcc8ae880b1046302c2ef88110ffe120c2668f79100e46a40cf8037207e4a34353872d073e0ac41d5839b052100de8ae881110163de4403880f2352067c37a86a705621e8c39692b5041d009e01387ff090e020441e880717ea2fa45a186a30e6218c43658bef201e221c1d28a8915d213ac58e40279022147c8aa915d0d962fd40248981114e1cb4351872b10c6084c4008487090620f41d780d709a21ec2011c0d90046009c01b850300f60e9c1cf89b7065e252c2df813315dd01ee0808a2d004e46845008a3901b21bdc3d687a710d61ffc40386c500f6116442c8c490d4e44c435183e905b628cc3189047139901ee06c86f7004600dc63a85df15c900de51c8027140204045168f331449009e51c8027146618d40118101145a036455781332022286c27780ad191d009e0808a3901b21bdc0138a81139a020c01e834516362272013c02302660132011c0370046036401389b7074e2bac37b871d0f96494c13a80ec806f036401389b7074e2bac37b89a100461abc06c8027136e0e9c51c851914660cec18082b1118d008e06c8027136e0e9c57586f71342008c0bb80d9004e26dc1d38aeb08b2040450786f7006e1eb40e788a302de142449385d4806f00dc4e68a01141e0fa41f69145146500de5008027027e2bac4db802305aa021405180cb017a03a487e873d0582029400d82cd0ab211f472f8e7105ae39a2013c037147204040418a9d007a273406c83a5004611645078a2d0dee078c3d38a8f10122074403819f2316036c03d8a250b86009c11581f707de2114083810d0aee41f40b7402781b2040451c8037139a020c01e8a9d145a2a3c01186f708b20e940cf802700f628942e187a7100e3fd42668513046101ee81485db0bb205bc28885df06c60fba013c0d9020228e401b89cd010600f454e8a2d151e067c1d2802308b21bdc5008177004e40a403d816f040100de0118459006e2a040bb8479004e1da415880b7065e06fc1258490816f008c22c8101145a036437b839f151e4b9c0cf9029143500de0118459006e026c0168c1904fa090405b82b122060cdc62240b7806e026c0118459183209f41158a39146618d406c86f7016e00f41cf9040816f00b42668101145a28e405b8a250f7239f47d440b781363064670852d0b7d00de0808a3305aa008c22c8a0f1472036450091a102ee0fb401b80b7065e16fc0df8b6b11d214242158897216616ec0b78f62816f008c22c8101141e28b406c86f7073e2a3c3d1819f101e40a45668a1a806f18d40e984590dee0ac4058803d073e0aec01b8877222621ac13d80d50d89008e51c80b7056202fc0808a0f145a036419d80f710be218c403882f10022b5c4a989b7065e040c16291bb1466008c6158a0080471abc0118d5904ea09046be83e90b05040e0808a2d0102312488b40f79472311c8c58a330042036a05bc0bf141e040451680d901ee09d40818a3306761d1417f8f1b1402468404083ed031e22f41d3839f06b6286c4db832f023202da081c769017d03de05f8769017e0364519833b02060e7c07b832e820728e450780d90dee1c745d687cb1402494c8818aea81ef28cc51c8635020228b406c9121226244a451283a70bbe236c4db40bf820228e406c86f7139a0e9405f80f7153a0b7c08140f79472273406c83a5121102fe4e68a39017e09d40828a9d01ed041613a89cd01b20e9408086f70207020c575925481ef259406c40bf81b227341d2810114721bdc05f8083153a336a068c1e31002312205fc9cd15d604fc06580d101ee028c0528c6f017e00742398e5d05ae39ba07bcaeb139a03b406c83a501cf1bdc92a40d181962bac4e680d9074a039c07b8495092603443ab925281a328e44e680d9074a1bdc53a80d10ccd03de09f8aeb1cba03b640f8a7481cf))) (q (ReplayFast.packedGroup 6 0x169c559808b198206bc57385071bb5012e557804b0d561abc026804f01d60054523900a809b012c35786ab017a2abc571804d0046032c379891715c9013605e8aaf15c6012c35786ab000e101c2d78b4f026e14c46148d03122e13bc3d787ab103a3de42e3819f122637f2025c04b017a2abc0268ae31a0600dc20380bd000e16bc5a78137061614c457384ef122e1ad402b404b817a2abc2ff804b080e4362025ca8b155e21f40258cf4809b2abc02786f1017a03ac00a870b110a01341028b4f06162b9c52387a2809b01342d7809c809b046402640cf867e396c19c8713038a3f7a065cbfb17ba00c454840bd823224da04ec415013902964408f791106217455b84df19ca28c4524406392be08942d590aa80c3000c83f4007800e3fbc0038061196e0a3c3c08d1f0aee16cc03180a506e62cba052c0070f0215dc031812d159602944b34063943a284411189f880c3001c42180071a3e018400080d880c3001c3c085ad1a3e02f406e80610002270a030c0070f0215dc0308429143a052409e4061800e1e042bb873701aa4bfc030803d073e0d82030c00325fe0d0c031871113f20fb40308635144502f60038d1f0002287a03dc1f907120c0a038d0d512a22b3201fc847019d001e003837500c6000406c8249009e2cf44f1803f002a437c041403f80c6278c55086f1160a0d1c0c1400780c601c45f786f3007e000419d802304920f041d58fc7007e0004011806304920cec1e083ab168601c45f78007172e0d545fa872d11463ba44209177176501c6001803f0d5a001c5cb80710e322fd47cd8be909aa0a248dd81690102218c400848907d24512038cbf5007e2d0c5b8839f0f7a1eac3f48168807f2ba403d8b7117ea01c45fa8ae900f62dc41d0803e80f701ec57480bd17661bd47e383a5168502f60318083032e00da03dc0631962020a038cb43068a428a003c003000e2fbc3558063150201c438c81dc80e32fd4031800717de2a045748a8d16e100b61b98022800f02f45b880710e4a018c03d885d17ea06a400386350d4a026c07d86a3056211641818df7005a450c19a829d0872334205ec07b10ba018c1be8bf520e218d43528ae90d460ac404d86af00ce08cc22c83031bee03ec0168973228501ee5a1807b15d202f45b88bf5068a1bcc85140bd80f606a4031407b80c6026c357903d0d5e018c04d807b01f60ac405e8b71058a2fd431a86a510be20bc06580ab0b05032e357806301360fa4900865a817b018c1be823321921a3c7e1802d0872450a03dc06300f602f45b886f315d22d0c1a290a317e902f64358063017a026c0d440bd841a01c4392911117e902ae12091f280f7019c5fa40718006018c388848117dd018e03180710f7a02ac5a18a89068601ec5f780bd01962ba413b80f517d21e8c7ee822f06ba008c099811b00ee2d3c10b8eab172d03d6055807101962ba405e8a890f7a022c5cb822f017e008a065c071015602f43de80630016032c079cae315c902f60558071168601ec5f78a891766018c3de812706861e8c1b98fdd00460d7413a82771ffa2ba203dc0ab00e2018c03d8071015603cc5cb80bd15d22d0c1a18a890f7a018c12287a313123f741738bb281e702ac03880bd15d22a245a187bd00c603d45f48373004613541a187a3222a3f741f4811d176604cc03b8fbb01e6085a08ec12706ba09d403b931d05863aea07ac07101562a2405e8ae916860d0c3de80630f463f74117802304aa02fc5d9812706ba09d42da8077055e052c15583390036076414d40bf8fe6222c57984cd034102f63e18c728157005405e8063015602fc80580010aee0dd406c89d700ee0954145814a817f00541ba80630142459c59140bd8156018c05e840d06ea02847678d0f165d02f6055920f081a48542d3811d21fe1bbc18b40ab814e18e203dc00100f501c63c085ad0b66347c2d08071017a02fc2bb80ab01bb000450840ab89e214844058817221e1794935896080e301c452b408b859e2aca031c063074e0b8c0458b3d01c228ec5a1408b80c60e9c0538b4300e31e0468f85ad0b66168406c8b230142048c597406385c6295c0318a8901c22a1403890e7150d01c639b83551281018e1ba8a56800f019c0d4400380c6000c156800700061c8c07a826319a9001e0388c33000602ac89780711aca35ec3438d4508a219ac00091350eb21d6c234908b1b0e0cc46ab83cb000e36240458c6280e3000c391829900e205f4218900919de46aa038c0ab000601c460f8d1b08a2344c25680dd0cd6000429f91350796001c1ea875b1a2e422c6c48c4d0117000c37d86fd052e0abc387925d05aa11ec04540718cd602ac00186fb0dfa05ec89786bf1ad61a1c69e8451052e0abc387800105aa01c43ac875b08d2422c6c38d4b07b6362492e866f18b505ee05586bf184d03ee34b8220815702ac07ac003055d02ae391800307920f0c10c80f5015603ec1318327053649f425c80cc81f7000c15640ab80061c8c3c6406380ee05f2019c2e11aa9000e37c8003023d004625d84c52505000e19f833b067201dc0bd87270dde0044064803300c6000c0c884c509822e9422882f30155018e0bd8077067e1bbc00880330672018a055c6fb0e1e3aea031c6ef00ee1bec37e86d900c605fc2ea846d08e20f8425b928308a20bcc92e829b171d) (q (ReplayFast.packedGroup 6 0xdd401a808703a601a400080d9002601942da825500ee0a2c37792150295004e05183750c16045c0098087006a074c00a8093158a135486640138c1615dc321808703a600d4034800106ea03643838077051602941b7814b0026341c18f919305323812052c40d212603aa051c08706ea00d40e980690002036434d80a30e160c8c2c285c111c20dc403b82830b1a2432051c375010e00d40e988890eaa01be34d85c10666433201ac37500020364027847b028e028403b80a3014a2a2c2048117002a1acc0ae8f571bd600d4037875b0f6e0fdc1fc83cf0b0a313a052c0a306ea000406c81470142011c04381d3009e1bc45938aa5148e436c8b38c85014e4662051c01506ea000406c81470142011c0278a3b164e161449782d50e16222444087551ef20432043c001009e0dd406c80871dda02840518ee909aa029459385850309029e2ef85e30bca001c3c78b32814b000406c8ee91dda028437889e30106005405284c320b9029600a85851589028e000837501b23bb4774801506ea028400080d9009e028c58c8b2702a211d48b340a386ea05744f18083014a102405140a595362bfc85f8b108147275c4f1800101b209243558403151604ec5ab8116810f00041ba80d9009e296c51d808714a2490454587c9008e1b943758117002a019452985c10b0a0294385408786ea013c52d89d705160a0c00080d9002a0bbc0278a5b13ae0a2c00080d900ee28ec52980870aee16140a5825500c9021e0278a5b14761c2c1f3863f0e720192036c1b70376026c3579103003e01b2039c5d5000d00ee8b780068027036486580d716ed003e12a8249014e004c007804700d2291c088856705920dd42e08b4c8027092405382c90492029c1158375164e16140098b4d0ace1c2c8ef888906ca201436a815c8027161468384cd0c3a00547e5400980121c8419d830121c20a9a004c71f00760a8c14f83c9078615840048087002500ee19d871f0e9100be7428be0804b00bc02a802480673a44003402f805e0096548802516f22d4437b8de0805f00945bc8b51073e1bdc0198072804b2d440518033152200945e0812701e62bdc01d8d0321b6228c188879101da44dc067872b0e5a177c1d588ad0782067c1784025814600cc548803b15ae201c0798d0315ee436c451803701da142438c9083003600941a58c05017a00ba079c0a300662a4407685091a062d4401d83a7226e30143d387ad100e228c395872d0bbe0eac45685d5038a11642378e070d4e1fac69840a3806e03cc5a880a315220e9c6818cbf15c9028e07680071f6a09245e084f30146020c65f800714ca1cac74c88a3033e27fa079c2550e7203b4804805f18261c4a076c0f315ee2d441d28d0301da332457240ed9a062f740768bfb0bca03cc57b803315220ea457240f397ba340c5a880f3006603b4548818b17f503ce6028b511a062f7438c8007199213e40988bfb026e04f454883a701e504f604d80ab224213a422c819f08560b9209bcc05000e33245ee84f914ca04c60918fed173a3e4454840ff8c6228fc8f2403b809a00cc5488b51074e340c5ce80ed17f603fc5e081270e3a40bc56b87af0f261f2c45187ff10123f8401d834306ba09d47fe8af714f6116449391e081ff16bc0198a9116a20e9c6818b9d19e2343408d88cd0e3a1e4c01dc3a7033e07ac0f38081010a08ac57b833b007503b601b807b81da1bba019c03300ab3bb4026403380662fec09b808316f100ce019804382a20132019cfed17f62d446818b9d009a092407f805516f206fc64e85bf1fe616940218033026101561248fed17f60e7c4a987ab0ffe1f4419d83c1111e0eac02a807b033e02045c685da81ff3fb45fd8b9d09aa140c2848bdd006603fc5bc839f1a6903fe7f685030a1200cc0988bfa81471ce412880a3027a0d4c07f8e6c827b3fb435880c2826f2bdc68183ad0c160e841be889300e625c4843819f1ee22f72098cb9d09aa259c5ee915f1ee504960df83830735048e357805881eb0eb45bf40ef8b0e0494522400380060dea06ec0030cb1035600181e48197000c3df40c3800632f205ec0031c21025e00181608117000c7c1405980063e6a02bc00304d1012e0018728808f481c04581190d56011c02c84070a6203bc18786e92265011e0238059009602f40038407155e16bc5a78531023613bc02b86ab0d5e137c04b84df1a061ebc3d5871d0f4620743e887cb0196030c06a92530ca22152061c0a114c22c3c0618b3881ab1e8c41787ab043a2bf41a18b74819730145a88a9116f2420457b409781d6024a02bc05706ea032a02bc0cb169e011c05e80590de2101c09b809700ae116402584df0b5e14c42778007155e2fc47c740cb8096016402380bd000e032c0508a61070e2c3a065c0bd00b2101c5a78137012e015c22c804b09be16bc29884ef000e1bdc7c78047017a2abc5714097880e0c2c323808b808e016402580bd155e022c02780eb002a0502045cd03041e03ca023c08b028e011a045c7250d5e0ba2023cab3154e011c2d383bb00b3409420391d5009b081401b404b817a012c026808b080e016449c80ca8117012c026808b0096101c02680bd01aa04e409884a501060374055809681bb01644578df722f20c0a06ac40700b200a4065d2130117026c041404d89c2012e05e84070096) (ReplayFast.packedGroup 6 0x2baa075c00f0421036600781e081af003c96040d1801e24fa067c00f11dd02fe0078baa817b003c5b340a7801e2f62052c00f1671028e0078b86813b003c58f4095801e2e42049c00f173502360078a70810b003c526407b801e2c3a03cc00f165901560078ad480a7003c5784045801e2d7201bc00f157500d60078b608067003c534402f801e2b7a015c00f155500a60078a608047003c541401b801e29f2006c00f006a001c0068b7f00462a5c00d8bc70dea423200dc00f0066006c6008023152e00345bf8035000e002c16e8be106be009200dc00f006a001c011801b152d008e0ae800f006a001c0198fed180200345bf86f7073e05e200dc00d070e2dfa006c00f006e2e8401a80070066014c7f68c01234e0574006802309aa03bc5e3800b02ea2f82006c00f00a6092401a80331fda469c00381d1001a006c0cf8029178e46cc04a84f48053324c98b401b80360eac0298037049207dc0fc839b1e160f0200dc00f00a609240e8800d00663fb460080371742135401a8007234e05741a1872f1232228c3fd801b033e07e47f9854301022f1c114802b090a12240bb845907d218c447e401b801e00d4003803300a63fb40178c00801b003c01a80070066014c7f68c01003600a400680450756067c017c02f1946002c5e34037801e00cc029871902a200dc0114053801e014c02a8c0080a7003c0ae8a970dee0e9c01a83730046014c0cf80070bc64b5c1d58399069601e449881d5215e15dc200848d174101e6007815d0dee2a5c1d380330e3a1f2c3c9834306ba09d4625833b0e4a0f0446e900080a7003c0ae8a97074e00d401986f7000e014c02a8c0125ae1c741d58793067640ec0f34055801e01ec0ae4053801e2a5c0ae89310242008c44a800f02ba24c454b83a70dee00d43d588230242008c08d8007180243940878be0806f003c01a80070066048c0238c01178e01e411e8a96806b003c01b80331ffa00d4019805300aa0a04177405580aa0132029c00f04ea015401286f300a605740078a97074e24c492a4035806600d41438084806b003c0298a9702ba02346008035033e015401286f3074e1c743c981810046006c46a4085801e014c54b815d006a067c02a80250de60e9c38e879300662f1c7198715010208ac19d8084811b0574007805300f72a5c1d3802c806b0574007803300f600d4046833d06e6008c1298287010b223c8004035801e00d4019842b0e2603340ae837300460cec30a407b801e01ec39c85f504aa00da03dc0c900f617ec456407b801e014c54b8d0b0b1613bc5e38229110e0572029c00f006a00cc7f681bf180210ac047807b010a02548218b8b02ba02ac66e8053019a04e4011822d178e4bfc5f04085806a00cc04280b10b7e0b1c2944085806600d40df842b1bda023c26082070e263a6409283c080f706fc047842b0a82099c6f685290b7e1304103871303f20bdc1cd405580aa00d4019833b01ee46ec144876900421fc202ac7c3006500d6007803500aa05744988b7f152e0e8c5e386f500661c743e580010ce644f40114055801e00d45e386f516fe01ec019809b150205741cf87ab0fa2021402a407b801e00cc01a8fed18022f1c37a8b7f1742135408f824902ba0e7c3d587d100aa0204889818f07d243640124055873e07e40cf90b8806b003c5bf8033006a3fb40058c0102ba2f8470586f7073e01545d084d5216e0d5c2c080a480ab00cc5409123009900d6007803316fe2a5c2f78c0101e2002c5f04033801e00d402680a716fe2bf41d0815d004a09dc02a8033152e1bdc846807a8067003c54b83450dee300438e87ab0f960d74498838700650216124804c80ab024c02a8035814e021401a8093801e057437b8afd014e2dfc1d080931c1603d48434093801e029c07a815d0dee2bf45bf83a1210e224c2ef923d234d021600780a716fe057457e83a1152e024c5e38931013a003c57e8a9701462e840428093178e047c0538b7f02ba38cc0d2807b80f6001a051c11f028e003c0ae809312622f1c54b80a716fe2bf41d0809d817a3002049c00f023e2a5c0ae86f7014e2dfc57e80931742021405f8c0101e203445f08459021e18040514093801e2a5c23d8f99013a16ac04940a7801e029c6008afd02ba0e94016c00f0dee3f1c1d5802c814f0574007860b01062a5c5fe80a7178e24c405ec00f06861bdc57e87a306e63f74011835d04ea09dc01280b5103e2e8205ac6f71d520fa408e40a7801e0d0c37b80a70c16020c5fe8a9715fa140400080230b321c743e5810f02360d7413b8025029a2e847558530814f0574007860b01062f8437b8bfd25cd00b602f802c814b04d401140a3801e30040038387152d024e0078c0101fa2f82043cfdd24a501be37b87a3101e3f740e7814323b101a600780250dee1e8c4078fdd039e358c8ec804d07d209dc849838480cb243c003404f8a06001a01ac2510e7232bc69f825711c61174233401580ee38bc2d180b48027117c7c086cb0d45003e000837501b2004c0078e890141003e0098a3b006a0dd40278b1909aa452c04381d3006a01a4009828700020dd406c80770b46003c005814a8027021c0e9803500d20dd400080d9009e1bc40098b19154a291c00c87ad10d600540508ea91d9e01bc1f48b3321262d3200ac1d304aa02fc8bd84e68027)))) (q (q (ReplayFast.packedGroup 6 0xeac09c82b123361a92009c0930146004c04a413780ba03a2098c4f10a49040e01280fb01b6040c1b6802482473bb4080410382023a2477680fc81ff2af409d809d074a0d0c42640b988be0032037c6ef020101a60378068815f00bc05c80bc80c7054401540418082018c08d8843084603b202cc03f00e5010608d8fe90e72094407f862d12aa07dc02c859b008101663a790bd015d010608d8fe90e72094407f862d1fda016424d804103ee34e4421810281ff1ce40a2810080c716a407f811b0b52047c83d888b212a018c1bf410b9ffa02da03ac04f0a65017e44a8100803f03d41d5800301fa00a400f80750e3a1e4c0f6811b20f6017c07640ff92be047a07ac00301fa3f1a078c04f0bbe23b42bb85d10a623d6406840078bae001a074c5d9000d03462ed8006818711b400340b3838a001a058c471000d01f6237800680cf17cc0034061838e001a02ec1bf000d00fe284800680631c5c003402781c204c2009c5790c25000e0018013004a003489884590c6a340c3d388070f5a228c013872b057a177c03d90a112e9009e00680030026340c3d688a30f4e001c0129131120e117c052809d0d5e3da406d8dd90099007e272816c8007007c003800301ee3fb40184003807e027400f80070026340c012871900ba01e407a800d01e213cc31a814908be258c06d8a790142009c05285df0aee1c0c219882b01fe15b40018691182a446c14c8f2502a900fe00f80070d5e00fc00681490186028201fc01f000e03dc00481230063052c050401f80ce00fc04e86af0e2e00c407b809b02460cec8008e4f2206007c1438b0d05a61b3c29481bd018e10cc6854031801a00fc04e80131a060094018804700f201f405284f100c101f689b80b28063019c38b803f013a1abc0258013004a00a4091807d16d602c40e38031014a44dc38b86af00960c2409b40318e2e00fc04e81230142019c01880b706122c347fe40b196d640a42ed858b112e13bc03c836f093e0fa4058407d8e2e048c0508013004a11643988807114e323c052807d124e22b203ec46d08de07140e3813680cf00fc04e87170d5e012c009802501b603ec00680671ed203dc45381230e5602842ef85e52472029489b8509115a17540e2845908de381c6718275018100fe2de847b00fa00fc07b8fed0142135423d803f0e2e004c01280d100f203d407480a50a12042c0a085df1836116441e87f90fd21cc40064141993223b2085c4330e0615dc428907d029e0c947fe8097812e2c32074c57912cd0346005879d014a02dc2c0896680fb0274009802501b601f407b8fed014213543ca81630bca0fa407a8d0f014901f606d8013004a03ec04e80d100ba01e407a800d03e2058c2e7861f17f2135426884d904260c4c085405d813a004c012800d0c6a002c0528671000e00fc03e80db01f6051c4348333014100fe04e805d00160294281803f07d2330468680a10aee088a01fc013004a002c052800d00fa1fe431a850304e623540748459107a44a405085df0b4e00fc71b40e9816e140c2df85db0baa00a419080310b4e028202ec013004a01e407a800d00ba029427880b10afa0dbc74480b680bb027403c8013004a03d438181b10866028426a8157028201742bb885101d20c9477383df24b9055e381822d07ca3b9a0a0c1b1014201e402e8ffd10a102ce2fe816480bb06c405084330a121c0c03c802900ba02dc2d18237064a01dc89c80e9029e3b3462e819c80bb01747fb8d66816318d428f88eb101e0d040b940618c6a02cc42f88071076229c1a08d1d0e59004e01080130f86036c006863b013a01840528671000e02c4453872b0bbe48e459540b18c7619c400382890d5a201c882918b08b20ac418d80b11479018600680db00c205043d387ad100e228c51886eb1b41050688c8d1880c3036c04e871b00c2001c078815680c30a2406d809d0a12018422c85bf16d10186356910510c6200403091bb220e0282078c63b15da117c279885f20da470c94e40138f860274356801301e203dc7f680a109aa050403c815d0bfa058442881690bf6381c1448077187105a64878b2a82c33fb405084d50d5a216c2ef8b0a82bb0284052836f12cd05063568a5c81e3004c38b843b01e2004c3e1809d1a3201e43d587d10f5a228c050807b09aa050405283ad158d03c603d87c3013a0b7405084d501e2002c05283ad04ba105c05b40f185ba028403d802901e248540524013800e004c0a582dd0141004e00386ad0296028400980f700120162009c0791a321f0c04e800700f62ae43d78807103a00340cd801307023e220abc00b00f105460068a8d00f5053626a809c829700340a4c14b029201e42798d190bc6009431a872b1f0e228c158882510ea17b49868341256201ea0a5c00d0bc61cac451885d0261052679980470139012602480da80fb3de43f4807c828f140c34b8cc107d21a4c2e7883f0bbe1fa463a8459220a00320a1cd0d000d05062bc8d34827b01148e780bc8277027413b8abc82730d3413841378d5e2c3470380c0801f003c8374025801e009209ac00f02ad04c6007816880eb003c03a4027801e009a092c00f175d040e00781028243003c1a74117801e2d7a06dc00f01b5043e0078774821b003c48840fd801e245a07bc00f041d03d6007918881e7003c80340ed801e) (q (ReplayFast.packedGroup 6 0x15c03c8275001a207c37b808f021e1eb4435824900ee0abc196833f0d8a03ac03d816b033e447a03dc29109aa011203cc6f7011e043c38e87cb00f2047a02bc057009a0514012823f0f9601e61a191d10029015e055802504ee00dc0a281f28093049c0984011809e16bc03a853107fa004403c403f801621f2010c0b914f5006e022807b062220040198a7b08b21bdc75483e9104201fc7ee8001068602dc00d8025023a00d402780f100e5006e1f483ed006a16bc0a1400780a2256400680070046323c45188a51082217401080250f721cc422c80491e6600fc04680470035012631a8051000a09d432d83e905020a1c001885509de13c400d801717c604240684021991e228c42e8026800f01444ac800d0016006c0038021007e0a24002403fa242178c27986a1007d008600680510016006c01286350042178c279803f8e5602b40a54021804a003402880070562033c16a800504ea012401f80250c6a1c64381805704ea009414380211146210432d83e921260132010c72b0e5a177c1d5926502a645041cd400780a2002c00d801d10be201c41788a70e56177c2f18005007e09d414480251cb245dc090808d05020a1c6ec81531ca6001a00ec7b9231600840124005803a02cc05d80c915c21bb419d83b507360034158834b0dd6070406380d1000e116404485df078e1c94183800501be00948928c46803b007419b83b3058a3cf200ec01d00b70cec7368100803b016c00e833b01320d2c376807d0e4a01e408a8c4a80fb1bb4180839500f303442d28006803b0cec00e805b0dda014403e8079019a027c058808505fd01e600680030106009403c8f1b01520bfa03cc6ed00a20ac41ca80d1000e11640948fad188e002c1d3886312b2023403c836a80fb016c37686af013201f40688073072a0c040c883fb08c5026606586af069a1bb46ff80c10132381c18280c3010b0e5406840838dd60d2c1a68ab480b7016c8488ffd0099016e006805105aa036c02d80250d5a3ebc40f9145082237ec7a7806105620e648f1918a80b7036c31d808306fa05cc07d883104b61b5436086c30cea016c18680e3095a0ec4082408390d621a442e8f7912e901e600d83ed0119007e00f808320ce047a033c05d000d00a600687af0f22036c0a080f305be425a00fc029003e019c006401f801a007c0058041001e03b407e86f70f5a228c39585e3007e177c435883500f23f1c06d83ab0e060214362832d078206cc1158073000e187422c8577226215ac012843500c23f5a042c4cd1a0d01e637b87ab0fd21eb4451863b220a214c22c84ef0e56177c2f1807280cf007c37b80fd0f5a228c3d587e90072019c03c80da80731b3401c4079803e1bdc07e87a31fba0c44404800b06ba09d413b802500f2007c07e86f715ca177c034931d0aee0fa47ec803f24c901e613b802504ea03f437b801b1c824c7401686ab07d210a475480a280cf007c37b80fd0f463f743d587e90f5a228c335863b00ce0d7413a8001016e01dc75d834b12e9019e31d8039868225d2014c00d003e03f437b800b010a0154086802901b618ec1a18ad70f5e1e8c4c790c101e62b947e38805100e1e447ee84f7033e084c1d78365220a0d743e287150cf6097c0698039056900a6005801f021a015407e86f7005a01a4029857715ca178c21985df007e47ba00fc01f001603f468c87ab1ef200a4050872b1a321e9c3aa87ab1ef208ac30881a28053002c68c80fd0f4e1d543d1880f003e08ac03c8739008200a483581110aee177c07a8629075613347f3402980ce167c08f401f81fa002c68c87ab1ef200a4493801e805303f40058d1900521ebc3c880a1020600fc09785df028e02dc07692d5033e001a0a3c12f0bbe00fc0058d190f561fa42d19265001a01cc0dc80da825f002c088cd1915c9040e050800b1a324b7a07fc1ad001900ae01591150051004608481c9208a16da005c7870016485408185010b2a22cc54c812f218a002c48084330e063d7c5f1400b8b2a03fc3818433001610340c6400b9166165428080ff1532431483e81890b62002c0238d070222004469640ffa42a1e1c0058145004a036c459811b008e01b406d8025028a340c3d3875501f60ccc07f4145821e02ac07e414181b6263c00641398066049c01a4137829a0282079c98f14de3f1a055c123011d026e2f1885a811f01440414089819a081c10c922b000d01b602986a9014101467f68051028204e4012800d0c6a014402e86f300da0eac044813701a2177c27782fd0686000a044c06d0756014402e842b001a116491690e9253a036c04786e123f901b6028805d07321bb4047405180da01440368139004a0034044809308be258c3989131014e217c005882f101e03cc21491771fb20d6c0014089801a04e401286350de6178c7998089012a002c05184f31f1a178c1cd839d07560d0417e408989f2323c451885d10ea2e8c352406d827200940cf809b00da024c006863502ce117c06b906d0111026e0cf809b00db0cec036409b801a178c799872b09d2228c04a882500164c5c051408f8856023c0688007040e13040fc871305ea0e6a028c09b0156035474c842b011e0efc1de815b188a01420a0c09b0156017474c842b011e056c06680c3026d04e609c80218042036a09cd0d9001a18ec7d78e011bf6) (ReplayFast.packedGroup 5 0x1c6432f80f9002e3f242d780e4804f006c90b800e80470284007800b014a00344b389630aee013c64d401d801e002c04a809312e2011200dc11f003a003c0058023011e007c0138d030b5e006c382802915ca008c00e808f003e009c00d800780060e9c00340298e32003c00585df01ae00ec027807500c2005400280dd07b614c200dcd03004a036c07e801b25ce01b2013c03f001d008e007800b003e21f400e800f0016340c774801101ee008606b8ae4803f011c007401d80be003a00dc00f0016025405384d501f6417200ac04f00e5004e0638ffe801f004c00d8015001e03f4037808e801f006c037800f014a346497380a08037003c009801f00c50056009800f00c5004e001800f8026082c0078037005a00d400a80f70dee00343d388070676009c01280210f7209d415882ff0e8a0204022807b031d003e00783a7003600b4003400f803600b437b87a70e3a1e8c40387cb101e0074007842906860d7413a800509e63f640068855004e194c012401d8dee1c743e587930f4e201c3d688a323fe006c0068039005a001c002827506ba049c00e82b10e5a0cec1d580d903660c0c09583c08037004c01680150dee03f4029801f19ee010a009c3a5005a005437b87ad1146004c00d8c8f12b1006e00982d50036007c019827504ee00941888809074a1bdc3d688a30082049c02483e9263a00a2009c2d50036007c019827504ee009400a83a50dee1eb44518041001a1c743e587a7100e00b40538023024e00a4034931d1c8205bc01c83e90d5602d40094041805a10a464780be8067006c16a801f074a00b437b803308524b9c05f4033802a0b5400d801f0066008c278802d0ac625641d286f706221eb440988a30bca1522019c3a50dee049c043877880370e9400d80218416005409c80e68037082c0168291002a00cc1d286f70f4e1ffc02080450042006a020c20b19be04d2016c05b002a03f4016400f802a01040074043802a015408b8c81005d005602b8fed00a20054148803500862a04144807b00b2026c42d85df00ca2caa02cc5870215010e02b8051002a00d47f68291067600240128043008a01ec1f6816301b601e405b824907820eac03880bd0e0601642bb80771ffa424c886809680b323242ef807d0bc6116402c407d87da1bdc41e88590ffa20bc40781e880f3009402b8051002a00d4021804507da3fb403d829101de161c8ab8811057e1ffc41a848311da11642ef80590249010e0218056802b1bdc02b839f12a6201c03c871d0f9601f413a867302360054026407d80ae01444a9880700f20cec026824900ee223c61c4079804e003202bc123023e))) (q (ReplayFast.packedGroup 4 0xf2419d800307e2000c39b83c521f20f22002c0030e6e0f141e4831d1086035486b8003001a347c39b83c50012210c06a828f21ce3fbc1d5878103f207dc1f7811b002200643108ebb00d60cac2218015001a000409680051e86282a00ac0030e6e00c4025849501d1004e04880028013000c39b80090115004600690ec801f1cdc19d901f04fe312a006d207000500162f580048017210c00140058bc6284a001c00f00be003c0238011000a006c005800d0026000c06280250c6a00541cf813c802b1bdc007800b0041004e006800f0016035c08780630dee1c743d5801d0fae208c22f8f6f015d0046007804f002206ac08f4011800a003c0238011023d001e0098206800b005c001800d000a001c00b40058dee1eac3f487ad11461c743e5800f001600e457285df01ae005401d8061000a116413a873106ba009408d84050509005e00f808f01fa1eac3f487ad1146003400b86e30dc2008c0b880248047003c20681191f91007e00f86f71a0604dc011809c802f003c0238017011e340c07e87ad1146003c005802707d200a40178c8f00a500a601280fd01fe340c0128277027604dc0154027823e003c014815f004d00a600786650099009e0058d6f026601dc22991810972317200bc01b001e45ac00d800f011e009c141828b0c86) (q (ReplayFast.packedGroup 3 0x2c0038005001d002600180091a3e3fbc003800500261bdc0088113135a2314093800d142a1a5c47d8106801b000c00980091a3e3fbc00289ad024e42c436f800d027e038492089c1133e32544fb401180261bdc97340098006347c7f7800d0016001400986f7085200040ac92e71405001e8738002800b001c00282490259001e0018fef21ce002400282491bd20944126822b0f0215dc85886e10dc600444c683ab000e1cfc26740118bbe178c0334007800e2d9402e83990dda0342004c00504920004009803d073e1bdc3d6837311460af401e40058006004400480050e6e2f52008c0030e6e407a004c0030e6e) (ReplayFast.packedGroup 0 0x8003000e347c00289a7001204b2003c0031a3e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39669 : (runProg 6 (evenMask 217) (s39669,get4 s39669 0) p39669).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 10] [57] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [33, 54] [57] 0 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h46 h54 h55 h56 h63 h64 h69 h84 h90 h94 h96 h100 h110 h116 h117 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u91 := (R u27 Z1341 27)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s39669 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3677,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z707 7),Z4857,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1743,(R Z5848 u117 117),Z1743,Z1743⟩,⟨Z2449,Z6895,Z2449,Z2449⟩⟩,⟨⟨Z247,Z3858,Z247,Z247⟩,⟨(R u84 Z891 84),(R Z5025 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1937,Z6152,Z1937,Z1937⟩,⟨Z2655,(R Z7168 u116 116),Z2655,Z2655⟩⟩,⟨⟨(R u1 Z398 1),Z4222,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1124 u94 94),(R Z5330 u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2112 121),Z6460,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3047 121),Z7455,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u28 Z565 28),Z4641,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1461,Z5709,Z1461,Z1461⟩,⟨Z2249,Z6714,Z2249,Z2249⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3729,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z746 71),Z4878,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1787 u36 36),Z5988,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2487,(R Z6931 u55 55),Z2487,Z2487⟩⟩,⟨⟨(R Z296 u69 69),Z3881,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z1002 84),(R Z5200 u90 90),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1972 u110 110),(R Z6232 u55 55),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2738,Z7198,Z2738,Z2738⟩⟩,⟨⟨Z452,(R Z4278 u90 90),Z452,Z452⟩,⟨(R u71 Z1167 71),(R Z5373 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2159 u46 46),(R Z6532 u55 55),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 Z3197 126),(R (R Z7488 u55 55) u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z602,(R Z4713 u117 117),Z602,Z602⟩,⟨(R u62 Z1509 62),(R Z5748 u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u100 Z2276 100),Z6760,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3776,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z787 96),Z4928,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u100 Z1851 100),Z6036,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u57 Z2525 57),Z7038,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4007,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1047,Z5260,Z1047,Z1047⟩,⟨(R u71 Z2018 71),(R Z6292 u55 55),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u56 (R (R Z2899 u54 54) u55 55) 56) u64 64),Z7242,(R (R u56 (R (R Z2899 u54 54) u55 55) 56) u64 64),(R (R u56 (R (R Z2899 u54 54) u55 55) 56) u64 64)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4306 u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1235,(R (R Z5393 u90 90) u117 117),Z1235,Z1235⟩,⟨Z2198,Z6642,Z2198,Z2198⟩,⟨Z3320,Z7627,Z3320,Z3320⟩⟩,⟨⟨Z637,Z4775,Z637,Z637⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z5777,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨Z2308,(R Z6792 u55 55),Z2308,Z2308⟩,Z3547⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3806,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z823 1),(R Z4950 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1885,Z6092,Z1885,Z1885⟩,⟨(R Z2607 u116 116),Z7091,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 Z343 7),Z4055,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1084,Z5285,Z1084,Z1084⟩,⟨Z2058,Z6376,Z2058,Z2058⟩,⟨(R u121 Z2956 121),(R Z7286 u55 55),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z547,Z4571,Z547,Z547⟩,⟨(R u28 (R u27 Z1343 27) 28),Z5549,(R u28 (R u27 Z1343 27) 28),(R u28 (R u27 Z1343 27) 28)⟩,⟨Z2230,Z6678,Z2230,Z2230⟩,⟨Z3357,Z7837,Z3357,Z3357⟩⟩,⟨⟨Z663,(R Z4797 u90 90),Z663,Z663⟩,⟨(R u65 Z1698 65),(R Z5812 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2402,Z6870,Z2402,Z2402⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3696,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u7 Z716 7),Z4862,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1750 100),Z5926,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2453 u127 127),(R Z6899 u116 116),(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨Z269,Z3862,Z269,Z269⟩,⟨(R u84 Z903 84),Z5034,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6176,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2659,Z7173,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z418 65),Z4231,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1129,(R Z5334 u90 90),Z1129,Z1129⟩,⟨(R u121 Z2121 121),Z6476,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u28 Z3091 28),Z7464,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z574,Z4651,Z574,Z574⟩,⟨(R Z1471 u61 61),Z5717,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2258,Z6733,Z2258,Z2258⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3738,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z754,Z4884,Z754,Z754⟩,⟨Z1791,Z6012,Z1791,Z1791⟩,⟨(R Z2502 u110 110),Z6955,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u7 Z304 7),Z3885,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5204 u90 90) u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1977,Z6248,Z1977,Z1977⟩,⟨(R (R Z2744 u54 54) u61 61),Z7203,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z460,(R Z4285 u90 90),Z460,Z460⟩,⟨(R u71 Z1174 71),(R Z5377 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2164,Z6588,Z2164,Z2164⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7513,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z618,(R Z4735 u90 90),Z618,Z618⟩,⟨(R u62 Z1520 62),(R Z5757 u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2280,Z6765,Z2280,Z2280⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3783,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z796 96),Z4932,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u100 Z1859 100),Z6052,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u121 Z2547 121),(R Z7051 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4018,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1060,Z5266,Z1060,Z1060⟩,⟨(R u71 Z2023 71),Z6308,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2935 57),Z7259,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u27 Z503 27),Z4415,(R u27 Z503 27),(R u27 Z503 27)⟩,⟨(R u57 (R u27 Z1250 27) 57),(R (R Z5399 u90 90) u117 117),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R Z2212 u59 59),(R Z6652 u55 55),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3324,(R Z7641 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R Z646 u69 69),Z4779,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),Z5789,(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6815,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3568⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3826,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u65 Z847 65),Z4977,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1895,Z6108,Z1895,Z1895⟩,⟨(R Z2612 u116 116),Z7113,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4099,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1093,Z5290,Z1093,Z1093⟩,⟨Z2071,Z6392,Z2071,Z2071⟩,⟨(R u121 Z2961 121),(R Z7291 u55 55),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u28 Z552 28),Z4583,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 (R u27 Z1349 27) 28),Z5559,(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨Z2235,(R Z6685 u55 55),Z2235,Z2235⟩,⟨Z3375,(R Z7850 u55 55),Z3375,Z3375⟩⟩,⟨⟨(R Z676 u46 46),Z4818,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1712,Z5821,Z1712,Z1712⟩,⟨(R u63 Z2411 63),(R Z6879 u116 116),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3712,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z723 7),Z4868,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1754 100),Z5956,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2463,Z6904,Z2463,Z2463⟩⟩,⟨⟨Z288,Z3873,Z288,Z288⟩,⟨Z917,Z5045,Z917,Z917⟩,⟨Z1956,Z6192,Z1956,Z1956⟩,⟨(R Z2663 u116 116),Z7184,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u65 Z427 65),Z4246,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1141 7),(R Z5363 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),Z6500,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3120 u92 92),Z7475,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z585,Z4666,Z585,Z585⟩,⟨Z1485,Z5723,Z1485,Z1485⟩,⟨(R Z2268 u36 36),Z6748,(R Z2268 u36 36),(R Z2268 u36 36)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z771,(R Z4890 u117 117),Z771,Z771⟩,⟨(R u100 Z1797 100),Z6020,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2507,(R Z6980 u116 116),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z314 7),Z3975,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1023,Z5227,Z1023,Z1023⟩,⟨(R u7 Z1990 7),Z6268,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7214 u55 55),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z473,(R Z4290 u90 90),Z473,Z473⟩,⟨(R u56 Z1198 56),(R Z5383 u90 90),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R Z2183 u110 110),Z6604,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R Z7545 u55 55),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z624,Z4744,Z624,Z624⟩,⟨(R u63 (R u27 Z1572 27) 63),(R Z5764 u117 117),(R u63 (R u27 Z1572 27) 63),(R u63 (R u27 Z1572 27) 63)⟩,⟨Z2284,Z6772,Z2284,Z2284⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3789,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z800 96),(R Z4941 u90 90),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R (R u100 Z1867 100) u116 116),Z6068,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2564,Z7078,Z2564,Z2564⟩⟩,⟨⟨(R u7 Z335 7),Z4025,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5271,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u56 Z2033 56),Z6328,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),(R Z7264 u55 55),(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩⟩,⟨⟨Z526,Z4535,Z526,Z526⟩,⟨(R u28 Z1290 28),(R Z5406 u90 90),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2217,Z6660,Z2217,Z2217⟩,⟨Z3331,(R Z7790 u55 55),Z3331,Z3331⟩⟩,⟨⟨(R Z651 u69 69),(R Z4788 u90 90),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u1 Z1668 1),Z5794,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2334,(R Z6854 u116 116),Z2334,Z2334⟩,Z3589⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3830,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u65 Z856 65),Z5010,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1908,Z6120,Z1908,Z1908⟩,⟨Z2623,Z7123,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z367 71),Z4114,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1102 u54 54),Z5296,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u57 Z2086 57),Z6416,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7306 u55 55),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u28 Z556 28),Z4602,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R u27 Z1367 27) u59 59),Z5564,(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨Z2239,(R Z6704 u116 116),Z2239,Z2239⟩,Z3385⟩,⟨⟨Z680,(R Z4822 u117 117),Z680,Z680⟩,⟨Z1732,(R Z5828 u117 117),Z1732,Z1732⟩,⟨Z2423,Z6886,Z2423,Z2423⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z739 71),(R Z4872 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1758,Z5972,Z1758,Z1758⟩,⟨(R (R Z2478 u46 46) u64 64),Z6913,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z292,Z3877,Z292,Z292⟩,⟨(R u84 Z950 84),(R Z5194 u90 90),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1963,Z6216,Z1963,Z1963⟩,⟨Z2668,Z7193,Z2668,Z2668⟩⟩,⟨⟨Z436,(R Z4270 u90 90),Z436,Z436⟩,⟨(R u71 Z1158 71),(R Z5367 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2140,Z6512,Z2140,Z2140⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7482 u55 55),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z596 u92 92),Z4687,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1496 u94 94),(R Z5734 u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2272,Z6755,Z2272,Z2272⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3761,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z782 u32 32),(R Z4899 u117 117),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u100 Z1845 100),Z6029,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u57 Z2516 57),(R Z7032 u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z3987 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1032,(R Z5231 u117 117),Z1032,Z1032⟩,⟨(R u71 Z2010 71),Z6280,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7226 u55 55),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z484,(R (R Z4297 u90 90) u117 117),Z484,Z484⟩,⟨(R u96 (R u84 Z1213 84) 96),(R Z5388 u90 90),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨(R Z2188 u110 110),(R Z6628 u55 55),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u126 (R u96 Z3306 96) 126),(R Z7603 u116 116),(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨Z629,(R Z4768 u90 90),Z629,Z629⟩,⟨(R u96 Z1640 96),(R Z5770 u117 117),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u100 Z2288 100),Z6780,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3534⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3799,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z806,(R Z4945 u90 90),Z806,Z806⟩,⟨Z1871,Z6081,Z1871,Z1871⟩,⟨(R Z2582 u54 54),Z7084,(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4034 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1078,Z5278,Z1078,Z1078⟩,⟨(R u56 Z2046 56),(R Z6345 u55 55),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u121 Z2952 121),Z7275,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4554,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u28 Z1302 28),Z5534,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2223,(R Z6668 u116 116),Z2223,Z2223⟩,⟨Z3351,Z7827,Z3351,Z3351⟩⟩,⟨⟨Z655,(R Z4792 u90 90),Z655,Z655⟩,⟨(R u65 Z1689 65),Z5800,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2345 u110 110),Z6866,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3839,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z883,Z5015,Z883,Z883⟩,⟨(R (R Z1923 u69 69) u117 117),Z6140,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R (R Z2638 u55 55) u59 59),(R Z7156 u116 116),(R (R Z2638 u55 55) u59 59),(R (R Z2638 u55 55) u59 59)⟩⟩,⟨⟨Z386,Z4211,Z386,Z386⟩,⟨Z1112,(R Z5303 u117 117),Z1112,Z1112⟩,⟨(R u57 Z2095 57),Z6436,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7393 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z561,Z4615,Z561,Z561⟩,⟨(R u28 Z1410 28),Z5575,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2243,(R (R Z6709 u55 55) u116 116),Z2243,Z2243⟩,Z3413⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4851,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1738 u36 36),(R Z5839 u117 117),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2434,Z6890,Z2434,Z2434⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3679,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z710 7),Z4859,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1744,Z5855,Z1744,Z1744⟩,⟨(R Z2450 u127 127),Z6896,(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨Z263,Z3859,Z263,Z263⟩,⟨(R u84 Z894 84),Z5027,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6162 u116 116),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2656,(R Z7169 u55 55),Z2656,Z2656⟩⟩,⟨⟨(R u1 Z404 1),Z4223,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1126 u94 94),(R Z5331 u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2115 121),Z6464,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3058 121),Z7456,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u28 Z566 28),Z4642,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1464,Z5710,Z1464,Z1464⟩,⟨Z2252,(R Z6729 u116 116),Z2252,Z2252⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3733,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z748 71),(R Z4879 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1788 u36 36),Z5996,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2489,(R Z6945 u55 55),Z2489,Z2489⟩⟩,⟨⟨(R Z297 u69 69),Z3882,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z1008 84),(R Z5201 u90 90),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1974 u110 110),Z6236,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z7199,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩⟩,⟨⟨Z453,(R Z4279 u90 90),Z453,Z453⟩,⟨(R u71 Z1169 71),(R Z5374 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2160,Z6576,Z2160,Z2160⟩,⟨(R u126 Z3200 126),Z7507,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z606,(R Z4714 u117 117),Z606,Z606⟩,⟨(R u62 Z1510 62),Z5753,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u100 Z2277 100),Z6761,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3778,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u96 Z790 96),Z4929,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u100 Z1853 100),Z6040,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2535 121),Z7042,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4011,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1049,Z5261,Z1049,Z1049⟩,⟨(R u71 Z2019 71),Z6296,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64),Z7244,(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64),(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4307 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5395 u90 90),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2200,Z6644,Z2200,Z2200⟩,⟨Z3321,(R Z7631 u55 55),Z3321,Z3321⟩⟩,⟨⟨Z638,Z4776,Z638,Z638⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),(R Z5779 u117 117),(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨Z2310,Z6801,Z2310,Z2310⟩,Z3548⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3808,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z840 65),Z4972,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1888,(R Z6094 u116 116),Z1888,Z1888⟩,⟨(R Z2608 u116 116),Z7107,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u7 Z344 7),Z4077,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1087,Z5286,Z1087,Z1087⟩,⟨(R u100 Z2061 100),Z6380,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u121 Z2957 121),Z7287,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z548,(R Z4574 u117 117),Z548,Z548⟩,⟨(R u28 (R u27 Z1344 27) 28),Z5551,(R u28 (R u27 Z1344 27) 28),(R u28 (R u27 Z1344 27) 28)⟩,⟨Z2232,Z6680,Z2232,Z2232⟩,⟨Z3359,(R Z7845 u55 55),Z3359,Z3359⟩⟩,⟨⟨Z664,Z4815,Z664,Z664⟩,⟨(R u65 Z1703 65),Z5817,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z2404 63),(R Z6873 u55 55),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3707,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z719 7),Z4863,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1751 100),Z5930,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2454,(R Z6900 u55 55),Z2454,Z2454⟩⟩,⟨⟨Z270,Z3863,Z270,Z270⟩,⟨(R u84 Z906 84),(R Z5038 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1951,Z6180,Z1951,Z1951⟩,⟨(R Z2660 u116 116),Z7179,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u65 Z421 65),Z4235,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1132 7),(R Z5335 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2123 121),Z6480,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3092 u59 59) u64 64),Z7465,(R (R Z3092 u59 59) u64 64),(R (R Z3092 u59 59) u64 64)⟩⟩,⟨⟨Z576,Z4654,Z576,Z576⟩,⟨(R Z1472 u61 61),Z5718,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2261,Z6741,Z2261,Z2261⟩,Z3445⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3739,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z758,(R Z4885 u117 117),Z758,Z758⟩,⟨(R u100 Z1793 100),Z6016,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2503 u110 110),Z6956,(R Z2503 u110 110),(R Z2503 u110 110)⟩⟩,⟨⟨(R u7 Z305 7),Z3886,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R Z5206 u90 90),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u7 Z1981 7),Z6252,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2815 126),Z7204,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z462,(R Z4286 u90 90),Z462,Z462⟩,⟨(R u71 Z1175 71),(R (R Z5378 u90 90) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2166,Z6592,Z2166,Z2166⟩,⟨(R (R u63 (R (R (R Z3232 u55 55) u59 59) u61 61) 63) u64 64),Z7517,(R (R u63 (R (R (R Z3232 u55 55) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3232 u55 55) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z620,Z4741,Z620,Z620⟩,⟨Z1553,Z5759,Z1553,Z1553⟩,⟨Z2281,Z6766,Z2281,Z2281⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3784,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z797,(R Z4933 u117 117),Z797,Z797⟩,⟨(R u100 Z1862 100),Z6056,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u121 Z2548 121),Z7064,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4019,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1070 u69 69),Z5268,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2024,Z6316,Z2024,Z2024⟩,⟨(R u57 Z2945 57),Z7260,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u27 Z509 27),Z4515,(R u27 Z509 27),(R u27 Z509 27)⟩,⟨(R u121 Z1279 121),(R Z5401 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2213 u59 59),Z6654,(R Z2213 u59 59),(R Z2213 u59 59)⟩,⟨Z3326,(R Z7659 u55 55),Z3326,Z3326⟩⟩,⟨⟨(R Z647 u69 69),(R Z4780 u117 117),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1659,Z5790,Z1659,Z1659⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6817 u55 55),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3570⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3827,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u65 Z849 65),Z5004,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1897,Z6110,Z1897,Z1897⟩,⟨Z2613,Z7114,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z364 71),Z4103,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1099 u54 54),Z5292,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u100 Z2074 100),(R Z6400 u55 55),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u121 Z2962 121),(R (R Z7292 u55 55) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z553,Z4590,Z553,Z553⟩,⟨(R u27 Z1352 27),Z5560,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2236,(R Z6686 u55 55),Z2236,Z2236⟩,⟨Z3380,(R (R Z7851 u55 55) u116 116),Z3380,Z3380⟩⟩,⟨⟨(R Z677 u46 46),Z4819,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1717,Z5823,Z1717,Z1717⟩,⟨(R u63 Z2413 63),(R (R Z6883 u55 55) u116 116),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3713,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z725 7),Z4869,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1755,Z5960,Z1755,Z1755⟩,⟨Z2472,Z6905,Z2472,Z2472⟩⟩,⟨⟨Z289,Z3874,Z289,Z289⟩,⟨(R Z940 u20 20),(R Z5047 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1957,Z6200,Z1957,Z1957⟩,⟨(R Z2664 u116 116),(R Z7186 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u65 Z428 65),Z4247,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1143 7),(R Z5364 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2131,Z6506,Z2131,Z2131⟩,⟨(R (R Z3121 u92 92) u116 116),Z7476,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R Z593 u92 92),Z4667,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1487,Z5725,Z1487,Z1487⟩,⟨Z2269,Z6749,Z2269,Z2269⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z773,Z4892,Z773,Z773⟩,⟨(R u100 Z1799 100),(R Z6022 u116 116),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u57 Z2509 57),Z6983,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z315 7),Z3983,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1025,Z5228,Z1025,Z1025⟩,⟨(R u7 Z1992 7),Z6272,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7222,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z477,(R Z4291 u90 90),Z477,Z477⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5384 u90 90),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R Z2185 u110 110),Z6608,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u63 (R (R (R Z3237 u55 55) u59 59) u61 61) 63),Z7558,(R u63 (R (R (R Z3237 u55 55) u59 59) u61 61) 63),(R u63 (R (R (R Z3237 u55 55) u59 59) u61 61) 63)⟩⟩,⟨⟨Z625,Z4745,Z625,Z625⟩,⟨(R u96 Z1581 96),Z5766,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u100 Z2285 100),Z6773,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3527⟩⟩,⟨⟨⟨Z87,Z3793,Z87,Z87⟩,⟨(R u96 Z801 96),(R Z4942 u90 90),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R (R u100 Z1868 100) u116 116),Z6072,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2570,Z7079,Z2570,Z2570⟩⟩,⟨⟨(R u7 Z336 7),Z4026,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z5273 u117 117),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u56 Z2038 56),Z6332,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 Z2949 121),Z7269,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z532,(R Z4539 u117 117),Z532,Z532⟩,⟨(R u28 Z1291 28),(R (R Z5408 u90 90) u117 117),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2220,Z6662,Z2220,Z2220⟩,⟨Z3333,Z7809,Z3333,Z3333⟩⟩,⟨⟨Z652,(R Z4789 u90 90),Z652,Z652⟩,⟨(R u1 Z1669 1),Z5796,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2336,(R Z6855 u55 55),Z2336,Z2336⟩,Z3591⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3833,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z859,Z5012,Z859,Z859⟩,⟨(R (R Z1920 u69 69) u117 117),Z6124,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2629,Z7124,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z368 71),Z4115,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1103,Z5298,Z1103,Z1103⟩,⟨(R u57 Z2089 57),Z6424,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7327,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z557,Z4603,Z557,Z557⟩,⟨(R u28 (R u27 Z1397 27) 28),Z5570,(R u28 (R u27 Z1397 27) 28),(R u28 (R u27 Z1397 27) 28)⟩,⟨Z2240,(R Z6705 u55 55),Z2240,Z2240⟩,Z3386⟩,⟨⟨Z683,Z4824,Z683,Z683⟩,⟨(R Z1733 u36 36),Z5830,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2428,Z6887,Z2428,Z2428⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z740 71),Z4874,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1763,Z5976,Z1763,Z1763⟩,⟨(R Z2479 u64 64),(R Z6915 u116 116),(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨Z293,Z3878,Z293,Z293⟩,⟨(R Z969 u91 91),(R Z5197 u90 90),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1966,Z6220,Z1966,Z1966⟩,⟨(R u56 Z2671 56),Z7195,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z440,(R Z4271 u90 90),Z440,Z440⟩,⟨(R u71 Z1161 71),(R Z5368 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2145,Z6514,Z2145,Z2145⟩,⟨(R u62 Z3190 62),Z7483,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R Z597 u92 92),(R Z4695 u117 117),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1497 u94 94),Z5736,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u100 Z2273 100),Z6756,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z783 u32 32),(R Z4921 u90 90),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z1846 100),Z6030,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u57 Z2518 57),(R Z7033 u55 55),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z320 71),Z3993,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1038,Z5233,Z1038,Z1038⟩,⟨(R u71 Z2012 71),Z6282,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7227,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z4298 u90 90) u117 117),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u96 (R u84 Z1219 84) 96),(R Z5390 u90 90),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z2189,Z6632,Z2189,Z2189⟩,⟨Z3317,(R Z7604 u55 55),Z3317,Z3317⟩⟩,⟨⟨Z631,Z4770,Z631,Z631⟩,⟨(R u96 Z1641 96),Z5772,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2291,Z6784,Z2291,Z2291⟩,Z3538⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3801,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z811,(R Z4946 u90 90),Z811,Z811⟩,⟨Z1873,Z6082,Z1873,Z1873⟩,⟨(R Z2585 u54 54),Z7087,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4035 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1079,Z5279,Z1079,Z1079⟩,⟨(R u56 Z2050 56),(R Z6348 u55 55),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u121 Z2953 121),(R Z7276 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z544 u91 91),Z4562,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1305,(R Z5538 u117 117),Z1305,Z1305⟩,⟨Z2224,(R Z6672 u55 55),Z2224,Z2224⟩,⟨Z3352,(R Z7831 u55 55),Z3352,Z3352⟩⟩,⟨⟨Z657,(R Z4793 u90 90),Z657,Z657⟩,⟨(R u65 Z1692 65),(R Z5803 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2346 u110 110),(R Z6867 u116 116),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3840,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z884,(R Z5017 u117 117),Z884,Z884⟩,⟨Z1924,Z6144,Z1924,Z1924⟩,⟨(R (R Z2639 u55 55) u59 59),Z7163,(R (R Z2639 u55 55) u59 59),(R (R Z2639 u55 55) u59 59)⟩⟩,⟨⟨Z387,Z4215,Z387,Z387⟩,⟨Z1114,Z5305,Z1114,Z1114⟩,⟨(R u57 Z2097 57),Z6440,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7414,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u28 Z562 28),Z4623,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R u28 (R Z1420 u20 20) 28) u32 32),(R Z5577 u117 117),(R (R u28 (R Z1420 u20 20) 28) u32 32),(R (R u28 (R Z1420 u20 20) 28) u32 32)⟩,⟨Z2245,(R (R Z6710 u55 55) u116 116),Z2245,Z2245⟩,Z3415⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4852,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u100 Z1739 100),Z5841,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2438,Z6892,Z2438,Z2438⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z713 7),Z4860,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1746,(R Z5858 u117 117),Z1746,Z1746⟩,⟨(R Z2451 u127 127),Z6897,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨Z267,Z3860,Z267,Z267⟩,⟨Z897,Z5030,Z897,Z897⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6168 u55 55),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2657,(R Z7171 u55 55),Z2657,Z2657⟩⟩,⟨⟨(R u1 Z405 1),Z4226,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1127 u94 94),(R Z5332 u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2117 121),Z6468,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3069 u91 91) u127 127),(R Z7460 u55 55),(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨Z568,Z4643,Z568,Z568⟩,⟨(R Z1469 u61 61),(R Z5713 u117 117),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2254,Z6731,Z2254,Z2254⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z749 71),Z4881,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1789 u36 36),Z6008,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2498,Z6950,Z2498,Z2498⟩⟩,⟨⟨(R Z298 u69 69),Z3883,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5202 u90 90),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R Z1975 u110 110),Z6240,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z7200 u116 116),(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩⟩,⟨⟨Z456,(R Z4282 u90 90),Z456,Z456⟩,⟨(R u71 Z1171 71),(R Z5375 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2161 u46 46),Z6580,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3201 126),Z7508,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z609,(R Z4715 u117 117),Z609,Z609⟩,⟨(R u62 Z1518 62),Z5754,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2278,(R Z6762 u116 116),Z2278,Z2278⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3780,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z794 96),Z4930,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u100 Z1855 100),Z6044,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u121 Z2541 121),Z7048,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4013,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1051,Z5263,Z1051,Z1051⟩,⟨(R u71 Z2021 71),Z6300,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u56 (R (R Z2902 u54 54) u55 55) 56) u64 64),(R Z7246 u116 116),(R (R u56 (R (R Z2902 u54 54) u55 55) 56) u64 64),(R (R u56 (R (R Z2902 u54 54) u55 55) 56) u64 64)⟩⟩,⟨⟨(R Z492 u90 90),(R Z4406 u117 117),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u57 Z1242 57),(R Z5397 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2204,(R Z6646 u116 116),Z2204,Z2204⟩,⟨Z3322,(R (R Z7632 u55 55) u116 116),Z3322,Z3322⟩⟩,⟨⟨Z641,Z4777,Z641,Z641⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),Z5781,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6805 u55 55),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3564⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3809,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z843 65),Z4973,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,(R Z6100 u55 55),Z1893,Z1893⟩,⟨(R Z2610 u116 116),Z7110,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4079,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1088,Z5287,Z1088,Z1088⟩,⟨(R u100 Z2067 100),Z6384,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z2958 121),(R Z7288 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u28 Z549 28),(R Z4575 u117 117),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 (R u27 Z1346 27) 28),Z5552,(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨Z2233,(R Z6682 u116 116),Z2233,Z2233⟩,⟨Z3372,(R Z7847 u55 55),Z3372,Z3372⟩⟩,⟨⟨(R Z674 u46 46),Z4816,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u65 Z1704 65),Z5818,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 Z2407 63),(R Z6877 u55 55),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3708,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z720 7),(R Z4864 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1752 100),Z5934,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2459,Z6902,Z2459,Z2459⟩⟩,⟨⟨Z285,Z3866,Z285,Z285⟩,⟨Z909,Z5040,Z909,Z909⟩,⟨Z1953,Z6184,Z1953,Z1953⟩,⟨(R Z2661 u116 116),Z7181,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4238 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1135 7),(R (R Z5336 u90 90) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2125 121),Z6484,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3118 u116 116),Z7468,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z577,Z4655,Z577,Z577⟩,⟨(R Z1473 u61 61),Z5719,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2264 u36 36),Z6744,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3446⟩⟩,⟨⟨⟨Z35,Z3741,Z35,Z35⟩,⟨Z762,Z4887,Z762,Z762⟩,⟨(R u100 Z1794 100),Z6017,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2504 u110 110),(R Z6957 u116 116),(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨(R u7 Z306 7),Z3955,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z5225,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R u7 Z1984 7),Z6260,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2816 126),Z7211,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z467,(R Z4287 u90 90),Z467,Z467⟩,⟨Z1182,(R Z5380 u90 90),Z1182,Z1182⟩,⟨Z2171,(R Z6596 u116 116),Z2171,Z2171⟩,⟨(R (R u63 (R (R (R Z3233 u55 55) u59 59) u61 61) 63) u64 64),Z7518,(R (R u63 (R (R (R Z3233 u55 55) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3233 u55 55) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z621,Z4742,Z621,Z621⟩,⟨(R u63 (R u27 Z1566 27) 63),Z5761,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨(R u100 Z2282 100),Z6767,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3786,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u96 Z798 96),Z4935,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R (R u100 Z1865 100) u116 116),Z6058,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨Z2560,Z7071,Z2560,Z2560⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4022,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5269,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z2030,Z6322,Z2030,Z2030⟩,⟨(R u57 Z2946 57),Z7262,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z515,Z4519,Z515,Z515⟩,⟨(R u121 Z1280 121),(R Z5403 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2214 u59 59),Z6656,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3327,(R (R Z7687 u55 55) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R Z649 u69 69),Z4782,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u1 Z1663 1),Z5791,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2321 u61 61),(R Z6828 u55 55),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3575⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3828,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u65 Z851 65),Z5006,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1899,Z6112,Z1899,Z1899⟩,⟨Z2616,Z7120,Z2616,Z2616⟩⟩,⟨⟨(R u71 Z365 71),(R Z4107 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1100 u54 54),Z5293,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R Z2080 u120 120),Z6404,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2963 121),Z7298,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u28 Z554 28),Z4594,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u27 Z1355 27),Z5561,(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2237,(R Z6688 u55 55),Z2237,Z2237⟩,⟨Z3382,(R (R Z7852 u55 55) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R Z678 u46 46),Z4820,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1729,(R Z5824 u117 117),Z1729,Z1729⟩,⟨(R u63 Z2415 63),Z6884,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3715,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z733 71),Z4870,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1756,Z5964,Z1756,Z1756⟩,⟨(R (R Z2475 u46 46) u64 64),Z6906,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z290,Z3875,Z290,Z290⟩,⟨(R u84 Z944 84),Z5049,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1960,Z6208,Z1960,Z1960⟩,⟨Z2665,(R Z7187 u55 55),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z430 65),(R Z4259 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1146 7),(R Z5365 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,Z6508,Z2136,Z2136⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z7478 u55 55),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨Z594,Z4675,Z594,Z594⟩,⟨Z1490,(R Z5728 u117 117),Z1490,Z1490⟩,⟨(R u100 Z2270 100),Z6750,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z779 u32 32),(R Z4894 u117 117),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1805,(R Z6024 u116 116),Z1805,Z1805⟩,⟨(R u57 Z2512 57),Z6988,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z3985 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1027,Z5229,Z1027,Z1027⟩,⟨(R u7 Z1995 7),Z6273,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7224,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z479,(R Z4294 u90 90),Z479,Z479⟩,⟨(R u84 Z1209 84),(R Z5385 u90 90),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2186,Z6620,Z2186,Z2186⟩,⟨(R u126 Z3302 126),(R Z7565 u55 55),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z626,Z4746,Z626,Z626⟩,⟨(R u96 Z1582 96),Z5768,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u100 Z2286 100),Z6775,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3528⟩⟩,⟨⟨⟨Z88,Z3794,Z88,Z88⟩,⟨(R u96 Z803 96),(R Z4943 u90 90),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R (R u100 Z1869 100) u116 116),Z6076,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨Z2576,(R Z7080 u116 116),Z2576,Z2576⟩⟩,⟨⟨(R u7 Z337 7),Z4030,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1076,Z5275,Z1076,Z1076⟩,⟨(R u56 Z2044 56),Z6336,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2950 121),(R Z7270 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z540 u91 91),Z4546,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u28 Z1299 28),(R Z5410 u90 90),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2221,Z6664,Z2221,Z2221⟩,⟨Z3335,Z7812,Z3335,Z3335⟩⟩,⟨⟨Z653,(R Z4790 u90 90),Z653,Z653⟩,⟨(R u1 Z1672 1),Z5797,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2342 u110 110),Z6864,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3594⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3835,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z864,Z5013,Z864,Z864⟩,⟨(R (R Z1921 u69 69) u117 117),Z6128,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R (R Z2634 u55 55) u59 59),Z7141,(R (R Z2634 u55 55) u59 59),(R (R Z2634 u55 55) u59 59)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4189 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1105,(R Z5299 u117 117),Z1105,Z1105⟩,⟨(R u57 Z2091 57),Z6428,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7337,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u28 Z558 28),(R Z4607 u117 117),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 (R u27 Z1398 27) 28),Z5572,(R u28 (R u27 Z1398 27) 28),(R u28 (R u27 Z1398 27) 28)⟩,⟨Z2241,(R Z6706 u55 55),Z2241,Z2241⟩,Z3388⟩,⟨⟨Z689,Z4849,Z689,Z689⟩,⟨(R Z1734 u36 36),(R Z5833 u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2429,Z6888,Z2429,Z2429⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z742 71),Z4876,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1765,Z5984,Z1765,Z1765⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6916 u55 55),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R Z294 u69 69),Z3879,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z997 84),(R Z5198 u90 90),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1969,Z6224,Z1969,Z1969⟩,⟨(R u56 Z2677 56),Z7196,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨Z447,(R Z4274 u90 90),Z447,Z447⟩,⟨(R u71 Z1163 71),(R (R Z5369 u90 90) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2151,Z6516,Z2151,Z2151⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R Z7484 u116 116),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z598 u92 92),Z4701,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R Z1498 u94 94),Z5741,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2274,Z6758,Z2274,Z2274⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z784 u32 32),Z4923,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u100 Z1848 100),Z6032,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u57 Z2521 57),(R (R Z7036 u55 55) u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z321 71),Z3994,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1044,Z5258,Z1044,Z1044⟩,⟨(R u71 Z2013 71),Z6284,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7240,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z488,(R (R Z4299 u90 90) u117 117),Z488,Z488⟩,⟨(R u96 Z1222 96),(R Z5391 u90 90),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2194,Z6634,Z2194,Z2194⟩,⟨Z3318,Z7615,Z3318,Z3318⟩⟩,⟨⟨Z632,Z4773,Z632,Z632⟩,⟨(R u96 Z1642 96),Z5774,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2295,Z6789,Z2295,Z2295⟩,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3803,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z814 1),(R Z4947 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1874,Z6084,Z1874,Z1874⟩,⟨(R Z2586 u54 54),Z7089,(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨(R u7 Z341 7),Z4042,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1081,(R Z5281 u117 117),Z1081,Z1081⟩,⟨(R Z2052 u36 36),Z6356,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2954 121),(R Z7282 u55 55),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z545 u91 91),Z4563,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1313,Z5540,Z1313,Z1313⟩,⟨Z2226,Z6676,Z2226,Z2226⟩,⟨Z3353,(R (R Z7832 u55 55) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z658,(R Z4794 u90 90),Z658,Z658⟩,⟨(R u65 Z1694 65),Z5805,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2347,(R Z6868 u55 55),Z2347,Z2347⟩,Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3841,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z885 u20 20),Z5019,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1925,Z6148,Z1925,Z1925⟩,⟨Z2651,Z7164,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z389 1),Z4219,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1118,(R Z5308 u117 117),Z1118,Z1118⟩,⟨(R u57 Z2099 57),(R Z6448 u55 55),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7418,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u28 Z563 28),Z4631,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1447,Z5579,Z1447,Z1447⟩,⟨Z2246,(R (R Z6712 u55 55) u116 116),Z2246,Z2246⟩,Z3422⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4853,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u100 Z1740 100),(R Z5843 u117 117),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2440,Z6893,Z2440,Z2440⟩,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3690,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z714 7),Z4861,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1749 100),(R Z5864 u117 117),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2452 u127 127),Z6898,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨Z268,Z3861,Z268,Z268⟩,⟨(R u84 Z902 84),Z5031,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6172,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2658,(R (R Z7172 u55 55) u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z415 65),Z4227,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1128 u94 94),(R Z5333 u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2119 121),Z6472,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,Z7463,Z3071,Z3071⟩⟩,⟨⟨Z573,Z4650,Z573,Z573⟩,⟨(R Z1470 u61 61),Z5715,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2255,Z6732,Z2255,Z2255⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z751 71),Z4883,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1790 u36 36),Z6010,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2501 u110 110),Z6954,(R Z2501 u110 110),(R Z2501 u110 110)⟩⟩,⟨⟨(R u7 Z303 7),Z3884,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R Z5203 u90 90),(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R Z1976 u110 110),Z6244,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),(R Z7201 u55 55),(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩⟩,⟨⟨Z459,(R Z4283 u90 90),Z459,Z459⟩,⟨(R u71 Z1172 71),(R Z5376 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2162 u46 46),Z6584,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 Z3204 126),(R Z7510 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z615,Z4734,Z615,Z615⟩,⟨(R u62 Z1519 62),Z5755,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u100 Z2279 100),(R Z6763 u55 55),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3782,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z795,Z4931,Z795,Z795⟩,⟨(R u100 Z1857 100),Z6048,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u121 Z2542 121),Z7049,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4014,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1054,(R Z5264 u117 117),Z1054,Z1054⟩,⟨(R u71 Z2022 71),Z6304,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),(R Z7247 u55 55),(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨Z493,(R Z4407 u117 117),Z493,Z493⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5398 u90 90),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2207,(R Z6649 u55 55),Z2207,Z2207⟩,⟨Z3323,Z7639,Z3323,Z3323⟩⟩,⟨⟨Z644,Z4778,Z644,Z644⟩,⟨(R u96 (R Z1656 u94 94) 96),(R Z5784 u117 117),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6813,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3566⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,⟨(R u65 Z845 65),(R Z4975 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1894,Z6104,Z1894,Z1894⟩,⟨Z2611,Z7112,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z362 71),Z4086,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1090,(R Z5288 u117 117),Z1090,Z1090⟩,⟨(R u100 Z2069 100),Z6390,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u121 Z2959 121),(R Z7290 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z551,Z4582,Z551,Z551⟩,⟨(R u28 (R u27 Z1347 27) 28),Z5557,(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨Z2234,(R Z6684 u116 116),Z2234,Z2234⟩,⟨Z3373,(R (R Z7848 u55 55) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R Z675 u46 46),Z4817,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1706,(R Z5819 u117 117),Z1706,Z1706⟩,⟨(R u63 Z2409 63),Z6878,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3710,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z722 7),Z4866,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1753 100),(R Z5950 u55 55),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2461,Z6903,Z2461,Z2461⟩⟩,⟨⟨Z287,Z3868,Z287,Z287⟩,⟨(R Z915 u90 90),(R Z5043 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1954,Z6188,Z1954,Z1954⟩,⟨(R Z2662 u116 116),Z7182,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4239 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1137 7),(R Z5338 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2126 121),(R Z6492 u55 55),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3119 u92 92) u116 116),Z7474,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z579,(R Z4659 u117 117),Z579,Z579⟩,⟨Z1484,(R Z5721 u117 117),Z1484,Z1484⟩,⟨(R Z2266 u36 36),(R Z6746 u116 116),(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3754,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z765,Z4889,Z765,Z765⟩,⟨(R u100 Z1796 100),Z6018,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2506 u110 110),Z6978,(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨(R u7 Z308 7),Z3967,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z5226,(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R u7 Z1986 7),Z6264,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2818 126),(R Z7213 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z470,(R Z4289 u90 90),Z470,Z470⟩,⟨(R u56 Z1186 56),(R Z5382 u90 90),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2177,(R Z6600 u55 55),Z2177,Z2177⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R Z7520 u116 116),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z623,Z4743,Z623,Z623⟩,⟨(R u63 (R u27 Z1571 27) 63),Z5762,(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩,⟨(R u100 Z2283 100),Z6770,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3787,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z799,(R Z4938 u90 90),Z799,Z799⟩,⟨(R u100 Z1866 100),Z6060,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2563,Z7077,Z2563,Z2563⟩⟩,⟨⟨Z334,Z4023,Z334,Z334⟩,⟨(R (R Z1073 u69 69) u117 117),Z5270,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z2032,Z6324,Z2032,Z2032⟩,⟨(R u57 Z2947 57),(R Z7263 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z523,Z4531,Z523,Z523⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5404 u90 90) u117 117),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2216,Z6658,Z2216,Z2216⟩,⟨Z3328,(R Z7729 u55 55),Z3328,Z3328⟩⟩,⟨⟨(R Z650 u69 69),(R Z4785 u90 90),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u1 Z1666 1),(R Z5792 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2332,Z6851,Z2332,Z2332⟩,Z3583⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3829,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u65 Z853 65),(R Z5008 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1902,Z6116,Z1902,Z1902⟩,⟨Z2617,Z7122,Z2617,Z2617⟩⟩,⟨⟨(R u71 Z366 71),Z4113,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1101 u54 54),(R Z5294 u117 117),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2083,Z6408,Z2083,Z2083⟩,⟨(R u121 Z2964 121),Z7301,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z555,Z4595,Z555,Z555⟩,⟨(R u27 Z1358 27),(R Z5562 u117 117),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2238,(R Z6700 u55 55),Z2238,Z2238⟩,Z3384⟩,⟨⟨Z679,Z4821,Z679,Z679⟩,⟨Z1730,Z5826,Z1730,Z1730⟩,⟨(R u63 Z2418 63),Z6885,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z736 71),Z4871,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1757,Z5968,Z1757,Z1757⟩,⟨(R (R Z2477 u46 46) u64 64),Z6908,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨Z291,Z3876,Z291,Z291⟩,⟨(R u84 Z947 84),(R Z5052 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1962,Z6212,Z1962,Z1962⟩,⟨(R u56 Z2667 56),Z7189,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4269 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1151 u55 55),(R Z5366 u90 90),(R Z1151 u55 55),(R Z1151 u55 55)⟩,⟨Z2138,Z6510,Z2138,Z2138⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7481 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z595 u92 92),(R Z4679 u117 117),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R Z1495 u94 94),Z5730,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2271,Z6751,Z2271,Z2271⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z780,Z4896,Z780,Z780⟩,⟨Z1817,(R Z6028 u55 55),Z1817,Z1817⟩,⟨(R u57 Z2515 57),(R Z6990 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z3986 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1030,Z5230,Z1030,Z1030⟩,⟨(R u71 Z2007 71),Z6276,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7225 u116 116),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z481,(R Z4295 u90 90),Z481,Z481⟩,⟨(R u96 Z1210 96),(R (R Z5386 u90 90) u117 117),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2187 u110 110),(R Z6625 u55 55),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u126 (R u96 Z3303 96) 126),Z7602,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨Z628,Z4749,Z628,Z628⟩,⟨(R (R Z1605 u91 91) u127 127),Z5769,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2287,Z6779,Z2287,Z2287⟩,Z3531⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3795,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u96 Z804 96),(R Z4944 u90 90),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R (R u100 Z1870 100) u116 116),Z6080,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R Z2581 u54 54),Z7083,(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨(R u7 Z338 7),Z4031,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1077,Z5277,Z1077,Z1077⟩,⟨Z2045,Z6338,Z2045,Z2045⟩,⟨(R u121 Z2951 121),(R Z7271 u55 55),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z541,Z4547,Z541,Z541⟩,⟨(R u28 Z1300 28),(R (R Z5413 u90 90) u117 117),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2222,(R Z6666 u116 116),Z2222,Z2222⟩,⟨Z3341,(R (R Z7817 u55 55) u116 116),Z3341,Z3341⟩⟩,⟨⟨Z654,(R Z4791 u90 90),Z654,Z654⟩,⟨(R u1 Z1675 1),(R Z5798 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2344 u110 110),Z6865,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3596⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3837,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z882,Z5014,Z882,Z882⟩,⟨(R (R Z1922 u69 69) u117 117),Z6136,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R Z2635 u55 55) u59 59),Z7148,(R (R Z2635 u55 55) u59 59),(R (R Z2635 u55 55) u59 59)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4191 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1108,Z5301,Z1108,Z1108⟩,⟨(R u57 Z2093 57),Z6432,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7338,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u28 Z560 28),Z4614,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 (R u27 Z1404 27) 28),(R Z5573 u117 117),(R u28 (R u27 Z1404 27) 28),(R u28 (R u27 Z1404 27) 28)⟩,⟨Z2242,(R Z6708 u55 55),Z2242,Z2242⟩,Z3390⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4850,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1735 u36 36),Z5838,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2432,Z6889,Z2432,Z2432⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3727,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z745 71),Z4877,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1779,Z5986,Z1779,Z1779⟩,⟨Z2485,(R Z6930 u116 116),Z2485,Z2485⟩⟩,⟨⟨(R Z295 u69 69),Z3880,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z999 84),(R Z5199 u90 90),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1971 u110 110),(R Z6228 u116 116),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R Z2690 u20 20) u36 36),Z7197,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨Z450,(R Z4275 u90 90),Z450,Z450⟩,⟨(R u71 Z1165 71),(R Z5371 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2157 u46 46),Z6524,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 Z3195 126),(R Z7486 u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z599,Z4703,Z599,Z599⟩,⟨(R u62 Z1507 62),Z5745,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2275,Z6759,Z2275,Z2275⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3775,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z785,Z4927,Z785,Z785⟩,⟨(R u100 Z1849 100),Z6033,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u57 Z2522 57),Z7037,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z322 71),Z3995,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1046,Z5259,Z1046,Z1046⟩,⟨(R u71 Z2016 71),(R Z6288 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u56 Z2897 56),Z7241,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R Z489 u90 90),(R Z4305 u90 90),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R u96 (R u84 Z1225 84) 96),(R Z5392 u90 90),(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z2196,Z6636,Z2196,Z2196⟩,⟨Z3319,(R Z7626 u55 55),Z3319,Z3319⟩⟩,⟨⟨Z635,Z4774,Z635,Z635⟩,⟨(R u96 Z1652 96),(R Z5775 u117 117),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2306,(R Z6791 u116 116),Z2306,Z2306⟩,Z3546⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3805,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z817 1),(R (R Z4948 u90 90) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1879,Z6090,Z1879,Z1879⟩,⟨Z2605,Z7090,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z342 7),Z4053,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1082,Z5283,Z1082,Z1082⟩,⟨(R u100 Z2057 100),Z6368,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u121 Z2955 121),(R Z7285 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z546,Z4570,Z546,Z546⟩,⟨(R u28 (R u27 Z1342 27) 28),Z5544,(R u28 (R u27 Z1342 27) 28),(R u28 (R u27 Z1342 27) 28)⟩,⟨Z2228,Z6677,Z2228,Z2228⟩,⟨Z3355,Z7834,Z3355,Z3355⟩⟩,⟨⟨Z660,(R (R Z4795 u90 90) u117 117),Z660,Z660⟩,⟨(R u65 Z1695 65),Z5809,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2401,Z6869,Z2401,Z2401⟩,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3854,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z887 u20 20),Z5022,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1928,Z6149,Z1928,Z1928⟩,⟨Z2652,Z7167,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z392 1),Z4221,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1123 u94 94),(R Z5329 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2102 57),Z6452,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3046 121),Z7454,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z564,(R Z4635 u117 117),Z564,Z564⟩,⟨Z1455,(R Z5582 u117 117),Z1455,Z1455⟩,⟨Z2248,Z6713,Z2248,Z2248⟩,Z3425⟩,⟨⟨Z705,(R Z4855 u117 117),Z705,Z705⟩,⟨(R u100 Z1741 100),Z5845,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2448 u127 127),Z6894,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3675⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39669 ok39669)
