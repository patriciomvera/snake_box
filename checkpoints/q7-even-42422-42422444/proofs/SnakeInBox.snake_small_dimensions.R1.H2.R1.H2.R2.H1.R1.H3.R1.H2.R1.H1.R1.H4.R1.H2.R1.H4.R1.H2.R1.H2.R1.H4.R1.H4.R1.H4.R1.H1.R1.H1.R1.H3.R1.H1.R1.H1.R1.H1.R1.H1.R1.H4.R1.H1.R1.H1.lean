import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s34723 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309935) (lf 118756383457288) (lf 57349)) (node (lf 106113677893777) (lf 136348502523990) (lf 792721502327144480) (lf 106113677893777)) (node (lf 112713432342661) (lf 8634058110177997701172) (lf 112713432342661) (lf 112713432342661)) (node (lf 62129454243941) (lf 9150621000632472748108) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 900799099506311300) (lf 1144000075715018763) (lf 765688909849247756) (lf 900799099506311300)) (node (lf 12416508041) (lf 774704903452196892) (lf 972888581327110182) (lf 12416508041)) (node (lf 129207314800843) (lf 16107044948) (lf 129207314800843) (lf 129207314800843)) (node (lf 2023635) (lf 1144042956669141078) (lf 2023635) (lf 2023635))) (node (node (lf 10805715085) (lf 688139) (lf 7674611227969055965204) (lf 10805715085)) (node (lf 855780697969082534) (lf 9371954881531346681884) (lf 14497022056) (lf 855780697969082534)) (node (lf 8265082710607389065360) (lf 9372062984415078187066) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3178765) (lf 855777395541000234) (lf 3178765) (lf 3178765))) (node (node (lf 102815008776339) (lf 1116998270033264704) (lf 7674728322658879438870) (lf 102815008776339)) (node (lf 102816283967642) (lf 9371999926323713490988) (lf 102816283967642) (lf 102816283967642)) (node (lf 140202699612319) (lf 981894675970048072) (lf 140202699612319) (lf 140202699612319)) (node (lf 3178821) (lf 7305631303900850290696) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597573) (lf 3187075) (lf 8191020978444014092300) (lf 1597573)) (node (lf 3422871587) (lf 1117012563684425818) (lf 882793494874718240) (lf 3422871587)) (node (lf 113812943986883) (lf 8855491096656953032756) (lf 113812943986883) (lf 113812943986883)) (node (lf 61030076801099) (lf 1035947767908483156) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 81000834017446539126980612) (lf 1035922479140667403) (lf 855760901994168332) (lf 81000834017446539126980612)) (node (lf 129204361732267) (lf 9150395794262824747036) (lf 101166479163434) (lf 129204361732267)) (node (lf 114912724082885) (lf 136354072559706) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986798679) (lf 8855491117547673960538) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161191059) (lf 16107044871) (lf 7674728321559367811092) (lf 14161191059)) (node (lf 132503030833297) (lf 810742496564248620) (lf 972888582937722942) (lf 132503030833297)) (node (lf 52232641470535) (lf 1116998268757901376) (lf 52232641470535) (lf 52232641470535)) (node (lf 3277083) (lf 6493884492663606050824) (lf 3277083) (lf 3277083))) (node (node (lf 1279039888305635340) (lf 112159246417996) (lf 7453205266386399789082) (lf 1279039888305635340)) (node (lf 9371810785588751483038) (lf 136351522422836) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 123710025179345) (lf 8634085142770878251080) (lf 123710025179345) (lf 123710025179345)) (node (lf 3457357) (lf 7305658325498614562824) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630585349) (lf 774704907143184412) (lf 7010456379322219577356) (lf 4630585349)) (node (lf 10773348927598900822020) (lf 1144037459715145824) (lf 972874287541518372) (lf 10773348927598900822020)) (node (lf 57729796874309) (lf 123158187999296) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129856897071) (lf 1053968763756265556) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 385035) (lf 918833289358835764) (lf 828744804740546580) (lf 385035)) (node (lf 24741897609229) (lf 8486367050803601473564) (lf 8191291214212866113584) (lf 24741897609229)) (node (lf 6375989319) (lf 139653412798566) (lf 6375989319) (lf 6375989319)) (node (lf 3113076) (lf 9372026976508780085344) (lf 3113076) (lf 3113076))) (node (node (lf 99516339626131) (lf 102263910219834) (lf 8191048005539336503318) (lf 99516339626131)) (node (lf 29140480991253) (lf 8043645201829859950636) (lf 936856481612562500) (lf 29140480991253)) (node (lf 1558297154224275530) (lf 8855446067257749012544) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195179) (lf 7453151213295266594824) (lf 3195179) (lf 3195179))) (node (node (lf 2214846487) (lf 1144026463994478603) (lf 8191147086930162090010) (lf 2214846487)) (node (lf 106115221553312) (lf 8633977045384704884788) (lf 106115221553312) (lf 106115221553312)) (node (lf 15369789603) (lf 9372062992111659581512) (lf 15369789603) (lf 15369789603)) (node (lf 3359067) (lf 792708308590264328) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7231862348606289805445) (lf 85771235803164) (lf 972865489837752332) (lf 7231862348606289805445)) (node (lf 125906229436549) (lf 1144040758250029158) (lf 828759099599880230) (lf 125906229436549)) (node (lf 936859236700815496) (lf 139651399532616) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1657386792259289136) (lf 1144034160575987798) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1433759) (lf 1116991671687872523) (lf 6493974571253223391252) (lf 1433759)) (node (lf 3288719403) (lf 85767679016988) (lf 118760410644548) (lf 3288719403)) (node (lf 101553901283135817486237712) (lf 9150485882748046737466) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3227907) (lf 9372026982006338224234) (lf 3227907) (lf 3227907))) (node (node (lf 1543675913) (lf 105562176651328) (lf 7453250300183650320406) (lf 1543675913)) (node (lf 16711688377) (lf 981879282807259180) (lf 999917878088810570) (lf 16711688377)) (node (lf 1843405) (lf 8265060189303468556360) (lf 1843405) (lf 1843405)) (node (lf 3391797) (lf 972859992011096072) (lf 3391797) (lf 3391797))) (node (node (lf 12819095703) (lf 131950724382804) (lf 999883787054333978) (lf 12819095703)) (node (lf 1613893) (lf 1026919677798547508) (lf 1613893) (lf 1613893)) (node (lf 125909249589412) (lf 1144026463994560588) (lf 125909249589412) (lf 125909249589412)) (node (lf 3506533) (lf 7305793433487435923464) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 548869) (lf 3441009) (lf 5903624713299868942348) (lf 548869)) (node (lf 864779649745649808) (lf 1008926169741606923) (lf 891813892027105312) (lf 864779649745649808)) (node (lf 918844288368394372) (lf 8412724202890844700724) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129454243913) (lf 9150666036628746534988) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 352267) (lf 837764098019508268) (lf 882806691430170636) (lf 352267)) (node (lf 12416589961) (lf 8633850931400998748188) (lf 118758396723238) (lf 12416589961)) (node (lf 8634058124478226456714) (lf 15033172054) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1728691) (lf 8412724223781565628506) (lf 1728691) (lf 1728691))) (node (node (lf 11879456905) (lf 1138774) (lf 882806691967041556) (lf 11879456905)) (node (lf 62126769446929) (lf 8634112140179386712092) (lf 12348932200) (lf 62126769446929)) (node (lf 8855446076609772716176) (lf 918839882737614912) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3326221) (lf 104461457227838) (lf 3326221) (lf 3326221))) (node (node (lf 6862900449933387776138) (lf 109960491597896) (lf 972886381230080022) (lf 6862900449933387776138)) (node (lf 69823350956091) (lf 102266661453876) (lf 69823350956091) (lf 69823350956091)) (node (lf 9371954918371161129118) (lf 1080973869248593992) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3211591) (lf 720650714552205320) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597575) (lf 3416479) (lf 7010438364923710062604) (lf 1597575)) (node (lf 11476967587) (lf 1026943869671735392) (lf 936836690403262496) (lf 11476967587)) (node (lf 927851487757353094) (lf 12482936890) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1630363545428901930) (lf 1144034160575987796) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 112711552966797) (lf 1116987274648551468) (lf 891789699415851020) (lf 112711552966797)) (node (lf 102816082649251) (lf 109961632350236) (lf 855777395071238186) (lf 102816082649251)) (node (lf 112713566560397) (lf 128657893703776) (lf 112713566560397) (lf 112713566560397)) (node (lf 139654621749478) (lf 9372026973210245202010) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 14161240211) (lf 16644104312) (lf 972886381095862292) (lf 14161240211)) (node (lf 132504104607889) (lf 102266124582956) (lf 8191291221909447508030) (lf 132504104607889)) (node (lf 12618104422856248672326) (lf 1080969471202082880) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3490077) (lf 7453115184498247565320) (lf 3490077) (lf 3490077))) (node (node (lf 88521223397517) (lf 981896874993221643) (lf 828753601236353050) (lf 88521223397517)) (node (lf 35738356162593) (lf 8043645206227906461748) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101272225) (lf 8634103157169387765832) (lf 15101272225) (lf 15101272225)) (node (lf 3244369) (lf 8191102041038283653128) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630683653) (lf 10469212171) (lf 7674539165976971395084) (lf 4630683653)) (node (lf 15369281699) (lf 1053967666459263076) (lf 999900283352629284) (lf 15369281699)) (node (lf 114912455614661) (lf 131954281152576) (lf 114912455614661) (lf 114912455614661)) (node (lf 110621361578709332567834670) (lf 1080992560946430036) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 81605370723245044590002182) (lf 98965375336500) (lf 675621314945531924) (lf 81605370723245044590002182)) (node (lf 1351104630041640972) (lf 9371810766343270563868) (lf 999895881279586352) (lf 1351104630041640972)) (node (lf 14027448519) (lf 136355548954736) (lf 14027448519) (lf 14027448519)) (node (lf 1720444884563640382) (lf 9371981942711529554020) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 98966516703378) (lf 1026922976333217803) (lf 828750302432985110) (lf 98966516703378)) (node (lf 101716973740197) (lf 7527172396562072010796) (lf 107759522349124) (lf 101716973740197)) (node (lf 12765570287405265141786) (lf 8634103152771341254720) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326251) (lf 666607518621007880) (lf 3326251) (lf 3326251))) (node (node (lf 4228112411) (lf 119856096297044) (lf 118759605092378) (lf 4228112411)) (node (lf 5033746499) (lf 918833285802065972) (lf 5033746499) (lf 5033746499)) (node (lf 15772442819) (lf 1035940071327039564) (lf 15772442819) (lf 15772442819)) (node (lf 3490139) (lf 909828288926007304) (lf 3490139) (lf 3490139)))) (node (node (node (lf 319495) (lf 1008892084880637963) (lf 972867688861040652) (lf 319495)) (node (lf 1324114368157466630) (lf 1117021359777448042) (lf 909828290939273254) (lf 1324114368157466630)) (node (lf 1663051) (lf 123158993305676) (lf 1663051) (lf 1663051)) (node (lf 16174940336) (lf 1117015860944044118) (lf 16174940336) (lf 16174940336))) (node (node (lf 1187857) (lf 12482723851) (lf 7453205263087864905748) (lf 1187857)) (node (lf 3154468903) (lf 1116978477548601372) (lf 118760544862278) (lf 3154468903)) (node (lf 123709085573321) (lf 1026922976333430842) (lf 123709085573321) (lf 123709085573321)) (node (lf 3326211) (lf 720652914045222924) (lf 3326211) (lf 3326211))) (node (node (lf 153933775536136) (lf 105562445103168) (lf 882806692101259286) (lf 153933775536136)) (node (lf 32439015923739) (lf 1144008871808516140) (lf 118761215344720) (lf 32439015923739)) (node (lf 1826911) (lf 8855355999663247949896) (lf 1826911) (lf 1826911)) (node (lf 3359035) (lf 6272586614173472079880) (lf 3359035) (lf 3359035))) (node (node (lf 1318945) (lf 139647037456468) (lf 7010510433512864399392) (lf 1318945)) (node (lf 55530505183301) (lf 1116991671688134708) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616135) (lf 9150566957436944203852) (lf 61029942616135) (lf 61029942616135)) (node (lf 3228009) (lf 8191237149027105013768) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 548875) (lf 3506547) (lf 6493920523659648335884) (lf 548875)) (node (lf 1008911880453079184) (lf 1035947770391609434) (lf 101165808025632) (lf 1008911880453079184)) (node (lf 1026932878649892996) (lf 9371954894725486215220) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 66527500738633) (lf 123151745466452) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1400971) (lf 94563637493771) (lf 118759604977676) (lf 1400971)) (node (lf 101166882275464) (lf 7379508363183486566428) (lf 7010555475006696325162) (lf 101166882275464)) (node (lf 44535388921925) (lf 16107044950) (lf 44535388921925) (lf 44535388921925)) (node (lf 958549) (lf 9150593986731289870426) (lf 958549) (lf 958549))) (node (node (lf 14027202705) (lf 15033171979) (lf 118759605043220) (lf 14027202705)) (node (lf 11879702701) (lf 8855491083462813499420) (lf 8191237178713918963774) (lf 11879702701)) (node (lf 6107619411) (lf 8633995066380284166208) (lf 6107619411) (lf 6107619411)) (node (lf 3293455) (lf 122060287156318) (lf 3293455) (lf 3293455))) (node (node (lf 1286173) (lf 1026930675263766600) (lf 936831192845123606) (lf 1286173)) (node (lf 140200686117051) (lf 12080283700) (lf 140200686117051) (lf 140200686117051)) (node (lf 53332689952801) (lf 8412697192288196706376) (lf 53332689952801) (lf 53332689952801)) (node (lf 3342663) (lf 7453223270889304653832) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335443) (lf 3539325) (lf 972859992279531532) (lf 1335443)) (node (lf 15235113123) (lf 1053965467167572064) (lf 87968313049120) (lf 15235113123)) (node (lf 1035941177349128326) (lf 126456320278586) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15772434602) (lf 1080987063388209236) (lf 15772434602) (lf 15772434602))) (node (node (lf 7527046286980976582794) (lf 12080021515) (lf 909804097925365772) (lf 7527046286980976582794)) (node (lf 6862972516324592599178) (lf 125354795368476) (lf 118758665158698) (lf 6862972516324592599178)) (node (lf 1695823) (lf 126459138850916) (lf 1695823) (lf 1695823)) (node (lf 206716307161204) (lf 9150612004428334268512) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 29139004465171) (lf 17046790270) (lf 909808495569223700) (lf 29139004465171)) (node (lf 3557187603) (lf 11543412780) (lf 118760007385150) (lf 3557187603)) (node (lf 15034163400) (lf 8412697187890150195264) (lf 15034163400) (lf 15034163400)) (node (lf 3227941) (lf 630578722004631560) (lf 3227941) (lf 3227941))) (node (node (lf 10537361549) (lf 1026932874555457612) (lf 7010528444612839030810) (lf 10537361549)) (node (lf 175926222913568) (lf 8633941016587685855284) (lf 175926222913568) (lf 175926222913568)) (node (lf 1859683) (lf 8855473093253559795784) (lf 1859683) (lf 1859683)) (node (lf 3391829) (lf 828755799051681800) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074084997) (lf 864776894657298443) (lf 693631315811188748) (lf 11074084997)) (node (lf 11611185285) (lf 1144039659006836836) (lf 891802893152731172) (lf 11611185285)) (node (lf 114912455614601) (lf 13422477384) (lf 114912455614601) (lf 114912455614601)) (node (lf 1974385) (lf 1144046255204073556) (lf 1974385) (lf 1974385))) (node (node (lf 1433745) (lf 1008905281906409524) (lf 828747003763834900) (lf 1433745)) (node (lf 95119232770189) (lf 8265042150715703230492) (lf 891817192172601406) (lf 95119232770189)) (node (lf 14966972615) (lf 7527172404258653405242) (lf 14966972615) (lf 14966972615)) (node (lf 17114775774) (lf 9150666049822886068324) (lf 17114775774) (lf 17114775774))) (node (node (lf 1237015) (lf 1053944576715079738) (lf 720658410730946582) (lf 1237015)) (node (lf 101167217918116) (lf 9150503889449974857772) (lf 972891882009526342) (lf 101167217918116)) (node (lf 122610245066955) (lf 9150620994035402981440) (lf 122610245066955) (lf 122610245066955)) (node (lf 3506477) (lf 6272568599774962565128) (lf 3506477) (lf 3506477))) (node (node (lf 6375858207) (lf 125353654517844) (lf 855768598978215962) (lf 6375858207)) (node (lf 14161584323) (lf 8486421107193269551156) (lf 14161584323) (lf 14161584323)) (node (lf 57731139264581) (lf 1144026463994544204) (lf 57731139264581) (lf 57731139264581)) (node (lf 3440993) (lf 101164197412872) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1368199) (lf 1035913683047514123) (lf 8191102043237306908684) (lf 1368199)) (node (lf 15503515811) (lf 1117024658312331376) (lf 101166210678822) (lf 15503515811)) (node (lf 99740291179273090748661770) (lf 136353133035596) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974947) (lf 1117018059967332438) (lf 974947) (lf 974947))) (node (node (lf 5435957261) (lf 12886040640) (lf 828752501322055700) (lf 5435957261)) (node (lf 7449468967) (lf 1080949679992782876) (lf 936859785516154954) (lf 7449468967)) (node (lf 114912724066449) (lf 9150593969139103825978) (lf 114912724066449) (lf 114912724066449)) (node (lf 3482023) (lf 909811794976522266) (lf 3482023) (lf 3482023))) (node (node (lf 85231410240267290920763402) (lf 1026926274868150283) (lf 999900282413105174) (lf 85231410240267290920763402)) (node (lf 1414162721943142426) (lf 9371954890327439704108) (lf 122060287049822) (lf 1414162721943142426)) (node (lf 69825498701911) (lf 981894675970031688) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522875) (lf 7305604282303086018568) (lf 3522875) (lf 3522875))) (node (node (lf 6509830173) (lf 125353386082390) (lf 747685506053357600) (lf 6509830173)) (node (lf 97926090784102505085681668) (lf 1026919677798563892) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 127008828350631) (lf 9371954907919625748556) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391851) (lf 7674737322161552801800) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 7305577262904345001996) (lf 1106053)) (node (lf 2885984291) (lf 1080983764853276683) (lf 972881983854592032) (lf 2885984291)) (node (lf 98530627489893313900199942) (lf 9150611980239078457396) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282196222757368004680) (lf 136347495612500) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 42333143932933) (lf 981879286095626284) (lf 7453340366678639755276) (lf 42333143932933)) (node (lf 90067113590792198824411146) (lf 8412526031313100505116) (lf 891813892698193962) (lf 90067113590792198824411146)) (node (lf 1495239061920104516) (lf 125358956118106) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 8121147495) (lf 9150612001129799385178) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127763) (lf 15301959780) (lf 972881983049285652) (lf 1812127763)) (node (lf 12953460909) (lf 9372026939125384740892) (lf 972886383914434622) (lf 12953460909)) (node (lf 1531287650685304900) (lf 981890277923520576) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3424537) (lf 5682227753418909384712) (lf 3424537) (lf 3424537))) (node (node (lf 18143888187405) (lf 1053952273028038728) (lf 6272613645666841002010) (lf 18143888187405)) (node (lf 140200551866527) (lf 125356405981236) (lf 140200551866527) (lf 140200551866527)) (node (lf 1585320401457250336) (lf 9150566955237920948296) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3293515) (lf 6272640657369000624136) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1089541) (lf 3441023) (lf 6125012663782550487052) (lf 1089541)) (node (lf 55528894341157) (lf 1117015860944044039) (lf 7453250307880231714852) (lf 55528894341157)) (node (lf 40136939708425) (lf 112163071557696) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856929895) (lf 1053967664244621396) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 385041) (lf 864790093830291508) (lf 76973196771340) (lf 385041)) (node (lf 8633913991695749628042) (lf 837755298369716252) (lf 101166881816624) (lf 8633913991695749628042)) (node (lf 7449747535) (lf 139653278580836) (lf 7449747535) (lf 7449747535)) (node (lf 16712122552) (lf 9371981940512506298464) (lf 16712122552) (lf 16712122552))) (node (node (lf 3556941829) (lf 918836587893719098) (lf 81371243282452) (lf 3556941829)) (node (lf 12550824099) (lf 125355869110316) (lf 7674737355146901635140) (lf 12550824099)) (node (lf 136354476007624) (lf 9150566950839874437184) (lf 136354476007624) (lf 136354476007624)) (node (lf 3260711) (lf 6493920521460625080328) (lf 3260711) (lf 3260711))) (node (node (lf 10537312397) (lf 1053954472319729740) (lf 765696606027989018) (lf 10537312397)) (node (lf 106115288670369) (lf 8043681235024925491252) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181492323) (lf 9150639012831959007304) (lf 7181492323) (lf 7181492323)) (node (lf 3539285) (lf 7305703361494888349704) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221601413) (lf 918820095219302428) (lf 7010483400919983849484) (lf 13221601413)) (node (lf 15369281669) (lf 1080990363735162982) (lf 90167336304676) (lf 15369281669)) (node (lf 119310502109321) (lf 126457259802696) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129454063665) (lf 1035947767908483158) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1695883) (lf 1035926879670681652) (lf 972862191839690772) (lf 1695883)) (node (lf 96768634470540) (lf 8486421093999130017820) (lf 104465953521726) (lf 96768634470540)) (node (lf 62127843418185) (lf 8412616119798322495546) (lf 62127843418185) (lf 62127843418185)) (node (lf 140204243140798) (lf 9150666050922397696102) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 86871553228934) (lf 1144016568389681163) (lf 7305658333195195957270) (lf 86871553228934)) (node (lf 101167217803412) (lf 1035922479140995116) (lf 999907975907491910) (lf 101167217803412)) (node (lf 999919527894007962) (lf 9372062987713613070400) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244337) (lf 7231799291609604079624) (lf 3244337) (lf 3244337))) (node (node (lf 14966595743) (lf 128651921014868) (lf 8191291202118238208026) (lf 14966595743)) (node (lf 15235342531) (lf 9371864822732938641460) (lf 15235342531) (lf 15235342531)) (node (lf 13134604253569890156580) (lf 1035940071327055948) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3375461) (lf 7453340364479616499720) (lf 3375461) (lf 3375461)))) (node (node (node (lf 9740205138888510980100) (lf 1080949679992307723) (lf 7453250294686092181516) (lf 9740205138888510980100)) (node (lf 12416508069) (lf 1144050654123114616) (lf 8191210143922015158310) (lf 12416508069)) (node (lf 129206375243971) (lf 15033172052) (lf 129206375243971) (lf 129206375243971)) (node (lf 811059) (lf 1117019159478976598) (lf 811059) (lf 811059))) (node (node (lf 3288604689) (lf 13690830855) (lf 828753600833699860) (lf 3288604689)) (node (lf 12819243183) (lf 8486511165991677591580) (lf 999913478834339920) (lf 12819243183)) (node (lf 123709085524113) (lf 8855473085556978401338) (lf 123709085524113) (lf 123709085524113)) (node (lf 3211529) (lf 909815093511405600) (lf 3211529) (lf 3211529))) (node (node (lf 102815008792731) (lf 1053947873035026443) (lf 8191210135125922136086) (lf 102815008792731)) (node (lf 102816351084699) (lf 8855473077860397006892) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825364451407) (lf 1053952271081701448) (lf 69825364451407) (lf 69825364451407)) (node (lf 3440961) (lf 6493974564656153624584) (lf 3440961) (lf 3440961))) (node (node (lf 6510092321) (lf 128649974693899) (lf 828759099197227040) (lf 6510092321)) (node (lf 112713432342723) (lf 1144013269855027252) (lf 112713432342723) (lf 112713432342723)) (node (lf 127008761233574) (lf 9150611993433217990732) (lf 127008761233574) (lf 127008761233574)) (node (lf 3539307) (lf 7674755336560062316552) (lf 3539307) (lf 3539307)))))) (node (node (node (node (node (lf 90117) (lf 3342703) (lf 74774173515784) (lf 90117)) (node (lf 123705863938193) (lf 139647037456470) (lf 792721502729797664) (lf 123705863938193)) (node (lf 125907571875973) (lf 8855419039062914973748) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500755045) (lf 9371981929517390020684) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1138699) (lf 810742500255236140) (lf 828759097855049740) (lf 1138699)) (node (lf 12416589989) (lf 774704903586414620) (lf 909818391173873702) (lf 12416589989)) (node (lf 129207314768067) (lf 16643981396) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023603) (lf 1117024657037197398) (lf 2023603) (lf 2023603))) (node (node (lf 11879456909) (lf 1138772) (lf 765693307493105684) (lf 11879456909)) (node (lf 1450033) (lf 8634103132980131954716) (lf 14497022062) (lf 1450033)) (node (lf 8855378520966094717072) (lf 7527172407557188288576) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3195149) (lf 909823889604427824) (lf 3195149) (lf 3195149))) (node (node (lf 120407194820755) (lf 1144019866924613643) (lf 882787997316579350) (lf 120407194820755)) (node (lf 855786745484361882) (lf 9150666019036560490540) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1144037465621479630) (lf 1008916274136924232) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3227973) (lf 7453205256490795139080) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1138823) (lf 3219847) (lf 666609717644263436) (lf 1138823)) (node (lf 6644097059) (lf 1144034161180262490) (lf 7453376406470775062560) (lf 6644097059)) (node (lf 127007083520195) (lf 9150639001836842729524) (lf 127007083520195) (lf 127007083520195)) (node (lf 61030076604459) (lf 1053962166686400596) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552868493) (lf 1035922481624170540) (lf 7453376395475658784780) (lf 112711552868493)) (node (lf 102815948431523) (lf 9371756723147742019612) (lf 7305766430581369323562) (lf 102815948431523)) (node (lf 14027432139) (lf 139652607492186) (lf 14027432139) (lf 14027432139)) (node (lf 17114800375) (lf 9150639022727563657306) (lf 17114800375) (lf 17114800375))) (node (node (lf 10403111059) (lf 16107233392) (lf 972885281584218132) (lf 10403111059)) (node (lf 12953460881) (lf 8043591158634331406380) (lf 8191264200311683235902) (lf 12953460881)) (node (lf 47834326425623) (lf 1144019866924777536) (lf 47834326425623) (lf 47834326425623)) (node (lf 3375389) (lf 7010393326728413020168) (lf 3375389) (lf 3375389))) (node (node (lf 1279038238836817932) (lf 112155823800331) (lf 972865490777276442) (lf 1279038238836817932)) (node (lf 1144019871287591070) (lf 139650057355316) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 123710025179297) (lf 9150593976835685220424) (lf 123710025179297) (lf 123710025179297)) (node (lf 3490125) (lf 7453232278088559411208) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1409392645) (lf 810733698323546123) (lf 7231817308207136849932) (lf 1409392645)) (node (lf 10773348927599370608644) (lf 1144037459110920203) (lf 792723701350400036) (lf 10773348927599370608644)) (node (lf 44535120437257) (lf 125357211287616) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438324327) (lf 1080990361923141716) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 647179) (lf 98965106884660) (lf 7305586274501646270484) (lf 647179)) (node (lf 26941055082509) (lf 8633941003393546321948) (lf 999917876343980080) (lf 26941055082509)) (node (lf 7449731143) (lf 131957099724906) (lf 7449731143) (lf 7449731143)) (node (lf 2089087) (lf 9372063005305799114848) (lf 2089087) (lf 2089087))) (node (node (lf 99516339626117) (lf 981886979388424203) (lf 6051252714582900473878) (lf 99516339626117)) (node (lf 1387172460461703204) (lf 8265006130714777223212) (lf 999917877686157380) (lf 1387172460461703204)) (node (lf 1558297154224275482) (lf 9150593972437638709312) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244331) (lf 7674512142180183867400) (lf 3244331) (lf 3244331))) (node (node (lf 4228128799) (lf 5772050443) (lf 882806692369694746) (lf 4228128799)) (node (lf 1597507) (lf 9150485879449511854132) (lf 1597507) (lf 1597507)) (node (lf 15772475619) (lf 112155958083660) (lf 15772475619) (lf 15772475619)) (node (lf 3391835) (lf 855785093397463048) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1105927) (lf 981870486713761803) (lf 720652913172807692) (lf 1105927)) (node (lf 8412526040113556504708) (lf 1144040757645852683) (lf 855785095410728998) (lf 8412526040113556504708)) (node (lf 972888033719779464) (lf 13690896460) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1974480) (lf 1026943867054456918) (lf 1974480) (lf 1974480))) (node (node (lf 1695903) (lf 1116991672963498036) (lf 828750302298767380) (lf 1695903)) (node (lf 3288719399) (lf 1026906483659014172) (lf 999906881764573252) (lf 3288719399)) (node (lf 101553901350691461298454544) (lf 9150503897146556252218) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3252619) (lf 9372063010803357253738) (lf 3252619) (lf 3252619))) (node (node (lf 2214780937) (lf 105558753935371) (lf 828759098526138390) (lf 2214780937)) (node (lf 136352328261812) (lf 1053936877918928940) (lf 999910175333400650) (lf 136352328261812)) (node (lf 1843357) (lf 8412634141893413404744) (lf 1843357) (lf 1843357)) (node (lf 3424565) (lf 8191029983444245594120) (lf 3424565) (lf 3424565))) (node (node (lf 14966579351) (lf 136348502523988) (lf 828752502127362080) (lf 14966579351)) (node (lf 46734412128323) (lf 1035926877187506228) (lf 46734412128323) (lf 46734412128323)) (node (lf 125909249589412) (lf 8265123241897275113548) (lf 125909249589412) (lf 125909249589412)) (node (lf 3539301) (lf 7453367386077380771848) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548871) (lf 3457393) (lf 6051198665889813790732) (lf 548871)) (node (lf 1008894837821505680) (lf 1026940568519524363) (lf 936849888300892192) (lf 1008894837821505680)) (node (lf 8412634141899923931268) (lf 8634085131775761973300) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755017) (lf 9372026965513663807564) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 614411) (lf 864785690750451723) (lf 891813890684928012) (lf 614411)) (node (lf 101166882275492) (lf 8855211860285916020764) (lf 999890383721447462) (lf 101166882275492)) (node (lf 8634058123378647646346) (lf 15301640278) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 135255098540210) (lf 8486511200076538052698) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14026940553) (lf 14630469643) (lf 891813891221798932) (lf 14026940553)) (node (lf 11215908654132681342992) (lf 8855473069064303984668) (lf 7305793463174249873470) (lf 11215908654132681342992)) (node (lf 1728595) (lf 918839882871832640) (lf 1728595) (lf 1728595)) (node (lf 3162383) (lf 104461457276990) (lf 3162383) (lf 3162383))) (node (node (lf 8043492070650799079562) (lf 109960223178824) (lf 891795196571336726) (lf 8043492070650799079562)) (node (lf 69823350956063) (lf 105565196386356) (lf 69823350956063) (lf 69823350956063)) (node (lf 1144037465621381278) (lf 1117002666804428872) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3227975) (lf 6272631650169745866760) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1204363) (lf 3441021) (lf 7231799293808627335180) (lf 1204363)) (node (lf 12013838499) (lf 1035951068658057312) (lf 936836690805915680) (lf 12013838499)) (node (lf 8486430125394151096454) (lf 12482953274) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1630361895557480490) (lf 1026943867054456916) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 6346382602072256233604) (lf 1116987274916986924) (lf 972888579582279692) (lf 6346382602072256233604)) (node (lf 129204361715875) (lf 112160655638556) (lf 891806192090267690) (lf 129204361715875)) (node (lf 14027432133) (lf 131956428636256) (lf 14027432133) (lf 14027432133)) (node (lf 2039929) (lf 9372063002007264231514) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 16644137080) (lf 891794097059708948) (lf 7748434236364146507923)) (node (lf 8855301943827497320592) (lf 105564659515436) (lf 936853183077679166) (lf 8855301943827497320592)) (node (lf 12618104422856248672278) (lf 1116998268757917760) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3522845) (lf 7674476113383164837896) (lf 3522845) (lf 3522845))) (node (node (lf 10805813403) (lf 981896878281670732) (lf 7010510430214329516058) (lf 10805813403)) (node (lf 1441187619047604256) (lf 8265006135112823734324) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101206689) (lf 8855464086054305038408) (lf 15101206689) (lf 15101206689)) (node (lf 3293521) (lf 747672311913824264) (lf 3293521) (lf 3293521)))) (node (node (node (lf 4630814725) (lf 10470121500) (lf 972862191302819852) (lf 4630814725)) (node (lf 125905692565667) (lf 1117018060974129252) (lf 972881984123027492) (lf 125905692565667)) (node (lf 119310502125765) (lf 136352327729216) (lf 119310502125765) (lf 119310502125765)) (node (lf 110620845065368920025317422) (lf 1117021358502264916) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187979) (lf 981883680853491723) (lf 5903651739295679725588) (lf 1187979)) (node (lf 1351106279510409228) (lf 7527172387765978988572) (lf 999895881682239536) (lf 1351106279510409228)) (node (lf 14966989007) (lf 139654083887216) (lf 14966989007) (lf 14966989007)) (node (lf 1720444884563509310) (lf 8855491123045232099428) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 98966046916740) (lf 1026922978950807610) (lf 7010483406417541988374) (lf 98966046916740)) (node (lf 101716973740181) (lf 9150485875051465343020) (lf 972888583474593862) (lf 101716973740181)) (node (lf 14967070923) (lf 8855464081656258527296) (lf 14967070923) (lf 14967070923)) (node (lf 3391789) (lf 666607519023661064) (lf 3391789) (lf 3391789))) (node (node (lf 6375596059) (lf 123154362794068) (lf 999900282681540634) (lf 6375596059)) (node (lf 6644359235) (lf 8043699249423435006004) (lf 6644359235) (lf 6644359235)) (node (lf 15772442787) (lf 1053954470104957004) (lf 15772442787) (lf 15772442787)) (node (lf 3318163) (lf 936849886690279432) (lf 3318163) (lf 3318163)))) (node (node (node (lf 581639) (lf 1026906483658555403) (lf 738667311682322444) (lf 581639)) (node (lf 1324114368627269638) (lf 1144042957273284714) (lf 936849888703545382) (lf 1324114368627269638)) (node (lf 58829979623499) (lf 125358016593996) (lf 58829979623499) (lf 58829979623499)) (node (lf 16174940336) (lf 1035953265466703958) (lf 16174940336) (lf 16174940336))) (node (node (lf 1140957193) (lf 12483387450) (lf 972865490374623252) (lf 1140957193)) (node (lf 4228243499) (lf 1144000075715477532) (lf 999907981276201030) (lf 4228243499)) (node (lf 132505178595529) (lf 1116994970223018042) (lf 132505178595529) (lf 132505178595529)) (node (lf 3350935) (lf 909804098395127820) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 981890277923356683) (lf 891813891356016662) (lf 1269787)) (node (lf 1414164371814629418) (lf 9150566939844758159404) (lf 999913473465630800) (lf 1414164371814629418)) (node (lf 53332690034775) (lf 9150503904843137646664) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391803) (lf 6493947543058389352456) (lf 3391803) (lf 3391803))) (node (node (lf 4362346527) (lf 139646433132555) (lf 7305658338692754096160) (lf 4362346527)) (node (lf 55531042054213) (lf 1144013269855010868) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616103) (lf 9371927886321861476428) (lf 61029942616103) (lf 61029942616103)) (node (lf 3309929) (lf 882780300735184904) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 286739) (lf 3252619) (lf 828743704692031500) (lf 286739)) (node (lf 1008911880453062800) (lf 1053962168632688730) (lf 101165808074784) (lf 1008911880453062800)) (node (lf 1630279) (lf 8486529193584326639668) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 125351037157460) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1663115) (lf 94567328809004) (lf 999900281742016524) (lf 1663115)) (node (lf 101166882259080) (lf 7527082315773431414812) (lf 972874287944171562) (lf 101166882259080)) (node (lf 44535388921869) (lf 16643981398) (lf 44535388921869) (lf 44535388921869)) (node (lf 958517) (lf 9371954915616207143002) (lf 958517) (lf 958517))) (node (node (lf 1204243) (lf 15033524320) (lf 999900282278887444) (lf 1204243)) (node (lf 132503030849709) (lf 9150638988642703196188) (lf 882809987549134910) (lf 132503030849709)) (node (lf 14698569923) (lf 9150503900445091135552) (lf 14698569923) (lf 14698569923)) (node (lf 3326223) (lf 7852638312) (lf 3326223) (lf 3326223))) (node (node (lf 18143888236565) (lf 1026930672914726923) (lf 118757322981398) (lf 18143888236565)) (node (lf 140200686117039) (lf 12080300084) (lf 140200686117039) (lf 140200686117039)) (node (lf 193520556818512) (lf 8486484168583169130568) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162443) (lf 972867688592605192) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597587) (lf 3359103) (lf 8191029985643268849676) (lf 1597587)) (node (lf 8338730055520019054755) (lf 1053965465221333003) (lf 828753601907441700) (lf 8338730055520019054755)) (node (lf 1646665) (lf 131953878499386) (lf 1646665) (lf 1646665)) (node (lf 15772237994) (lf 1117015860944044116) (lf 15772237994) (lf 15772237994))) (node (node (lf 7527046286980775231620) (lf 12080734260) (lf 999917873928060940) (lf 7527046286980775231620)) (node (lf 8633859947400709554314) (lf 131951865233436) (lf 891813893100847152) (lf 8633859947400709554314)) (node (lf 5436465227) (lf 128658162139236) (lf 5436465227) (lf 5436465227)) (node (lf 206716307144808) (lf 9371972933313251541088) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 46732801122323) (lf 864793387331960843) (lf 972891878654083092) (lf 46732801122323)) (node (lf 12550840499) (lf 11543429164) (lf 999903577860980798) (lf 12550840499)) (node (lf 16644833497) (lf 8486484164185122619456) (lf 16644833497) (lf 16644833497)) (node (lf 3162407) (lf 5534689829625983565832) (lf 3162407) (lf 3162407))) (node (node (lf 88521223348365) (lf 1035940071326973963) (lf 7453250302382673575962) (lf 88521223348365)) (node (lf 106115691389105) (lf 9371810779537410097204) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913040483) (lf 9150620998433449492552) (lf 6913040483) (lf 6913040483)) (node (lf 3424597) (lf 7305676339897124077576) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221568645) (lf 900805696441352220) (lf 6051252709085342334988) (lf 13221568645)) (node (lf 15369347237) (lf 1053968763756265483) (lf 999917875538673700) (lf 15369347237)) (node (lf 119310502125705) (lf 119860189937736) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129856913489) (lf 1144050653250650196) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1695889) (lf 1026919677798285323) (lf 7010456383720266088468) (lf 1695889)) (node (lf 97318390243469) (lf 8412616103305648078876) (lf 936853188446388286) (lf 97318390243469)) (node (lf 999913480378728646) (lf 900822185693216826) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 17114775742) (lf 9372026978707803340900) (lf 17114775742) (lf 17114775742))) (node (node (lf 5838725143) (lf 1080966172666970123) (lf 828752501456273430) (lf 5838725143)) (node (lf 101167217918100) (lf 981879282807242796) (lf 936857581124190278) (lf 101167217918100)) (node (lf 122610245066907) (lf 9150639008433912496192) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522861) (lf 6493929528659879837704) (lf 3522861) (lf 3522861))) (node (node (lf 10805829787) (lf 126452897726548) (lf 882790196339834906) (lf 10805829787)) (node (lf 15235326147) (lf 8633995059783214399540) (lf 15235326147) (lf 15235326147)) (node (lf 57731139018789) (lf 981896874993303628) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490145) (lf 101164197462024) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1630343) (lf 1035913685531148316) (lf 747674510937079820) (lf 1630343)) (node (lf 15503581351) (lf 1144046255204073483) (lf 101166210727974) (lf 15503581351)) (node (lf 99740291233317385855918090) (lf 139651667968076) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974931) (lf 1144039658134208598) (lf 974931) (lf 974931))) (node (node (lf 2214731785) (lf 13422362631) (lf 7453223277486374420500) (lf 2214731785)) (node (lf 7449600047) (lf 1116978477548617756) (lf 118760813297738) (lf 7449600047)) (node (lf 132506252353741) (lf 8855464078357723643962) (lf 132506252353741) (lf 132506252353741)) (node (lf 3514795) (lf 936833392740794394) (lf 3514795) (lf 3514795))) (node (node (lf 85232590831888008332066826) (lf 1026926277485690944) (lf 101165136936982) (lf 85232590831888008332066826)) (node (lf 105015911276715) (lf 8634103141776224976940) (lf 122060287098974) (lf 105015911276715)) (node (lf 53332690001951) (lf 1008916274136907848) (lf 53332690001951) (lf 53332690001951)) (node (lf 3350935) (lf 7453178234893030866952) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293661) (lf 125353654517846) (lf 7010528447911373914144) (lf 53330676293661)) (node (lf 97926681079912863791333380) (lf 1053941275965440052) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805189808295) (lf 8486529206778466173004) (lf 135805189808295) (lf 135805189808295)) (node (lf 3441003) (lf 972886380290555912) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 7453151215494289850380) (lf 1138821)) (node (lf 3422855203) (lf 1080983766665396314) (lf 855771897110446112) (lf 3422855203)) (node (lf 98531217785703672605851654) (lf 9371972909123995729972) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196226605860044872) (lf 139646433149012) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 42334217805837) (lf 1008900880973791243) (lf 7674701295563557027852) (lf 42334217805837)) (node (lf 90068884478223274941366282) (lf 8486313007608072929308) (lf 909828291207708714) (lf 90068884478223274941366282)) (node (lf 1495239061920104460) (lf 126458467762266) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 8121147479) (lf 9371972930014716657754) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659219) (lf 15436144742) (lf 855765300040679444) (lf 10134659219)) (node (lf 11879686289) (lf 9372062967922403770396) (lf 8191246185913173721150) (lf 11879686289)) (node (lf 1531287650685304852) (lf 1008911876090396736) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3522841) (lf 5903588682303826657288) (lf 3522841) (lf 3522841))) (node (node (lf 10477894764999764770828) (lf 1080973870792310856) (lf 828750302701420570) (lf 10477894764999764770828)) (node (lf 864796144299262110) (lf 126455917625396) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 193520556703776) (lf 9371927884122838220872) (lf 193520556703776) (lf 193520556703776)) (node (lf 3342667) (lf 6494001586253917896712) (lf 3342667) (lf 3342667)))) (node (node (node (lf 872488965) (lf 3473791) (lf 6272586616372495335436) (lf 872488965)) (node (lf 10773132750418740527108) (lf 1117015861950873696) (lf 972870989006585892) (lf 10773132750418740527108)) (node (lf 57729796874311) (lf 12885590080) (lf 57729796874311) (lf 57729796874311)) (node (lf 69826572574827) (lf 1080989262411497556) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 647185) (lf 900818890580885556) (lf 5682272796012252938260) (lf 647185)) (node (lf 1417261) (lf 9150422815860589019164) (lf 972881984928333872) (lf 1417261)) (node (lf 5302214727) (lf 128658296356966) (lf 5302214727) (lf 5302214727)) (node (lf 136905708208312) (lf 8855491120846208843872) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 5704687637) (lf 102260219002891) (lf 5903651740395191353366) (lf 5704687637)) (node (lf 12550824083) (lf 128654404042796) (lf 972886384317087812) (lf 12550824083)) (node (lf 1794139) (lf 9371927879724791709760) (lf 1794139) (lf 1794139)) (node (lf 3309863) (lf 828743704423596040) (lf 3309863) (lf 3309863))) (node (node (lf 720662262378037388) (lf 1080976070084001868) (lf 765696606430642202) (lf 720662262378037388)) (node (lf 106115624272048) (lf 8265042163909842763828) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504023779) (lf 9371999941716876279880) (lf 15504023779) (lf 15504023779)) (node (lf 3408215) (lf 7453277314084833198088) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11074183301) (lf 85767544340491) (lf 7231844329804901122060) (lf 11074183301)) (node (lf 99517413499013) (lf 1117019160485757030) (lf 828755801064947750) (lf 99517413499013)) (node (lf 119311039013001) (lf 128656283091016) (lf 119311039013001) (lf 119311039013001)) (node (lf 1657386792662138960) (lf 1053962166686400598) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1302663) (lf 1053941278180196404) (lf 693635713857699860) (lf 1302663)) (node (lf 95119165653132) (lf 8633995046589074866204) (lf 104465953570878) (lf 95119165653132)) (node (lf 62128917192781) (lf 8486403096093294919738) (lf 62128917192781) (lf 62128917192781)) (node (lf 3162371) (lf 9372026979807314968678) (lf 3162371) (lf 3162371))) (node (node (lf 10134634630) (lf 1144016569262653498) (lf 972868789043773462) (lf 10134634630)) (node (lf 12953526453) (lf 1053936877918912556) (lf 999907976310145094) (lf 12953526453)) (node (lf 1843419) (lf 918844280784126024) (lf 1843419) (lf 1843419)) (node (lf 3309873) (lf 7305586267904576503816) (lf 3309873) (lf 3309873))) (node (node (lf 10671579287) (lf 128649974677515) (lf 936833391868379162) (lf 10671579287)) (node (lf 14161633475) (lf 98961818550324) (lf 14161633475) (lf 14161633475)) (node (lf 13134604255219358924836) (lf 1053954470104973388) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3391845) (lf 972881982243979272) (lf 3391845) (lf 3391845)))) (node (node (node (lf 9731907717) (lf 1080949681804935196) (lf 972870987395973132) (lf 9731907717)) (node (lf 11208532105) (lf 6641602571436743295004) (lf 855775195645329446) (lf 11208532105)) (node (lf 129207314784459) (lf 15301640276) (lf 129207314784459) (lf 129207314784459)) (node (lf 679987) (lf 1144040757645852758) (lf 679987) (lf 679987))) (node (node (lf 5436088337) (lf 13690830859) (lf 8191102047635353419796) (lf 5436088337)) (node (lf 11745452199) (lf 8634085118581622439964) (lf 114361558171728) (lf 11745452199)) (node (lf 132505178546321) (lf 9150639005135377612858) (lf 132505178546321) (lf 132505178546321)) (node (lf 3227913) (lf 118757994176544) (lf 3227913) (lf 3227913))) (node (node (lf 102814874558611) (lf 1053947875249963072) (lf 855766399552307222) (lf 102814874558611)) (node (lf 104466155454634) (lf 9150620983040286703660) (lf 104466155454634) (lf 104466155454634)) (node (lf 140202833862863) (lf 1080973869248577608) (lf 140202833862863) (lf 140202833862863)) (node (lf 3506497) (lf 828750301493461000) (lf 3506497) (lf 3506497))) (node (node (lf 106113677910173) (lf 131950455947350) (lf 7010555469509138186272) (lf 106113677910173)) (node (lf 125907571876035) (lf 8265123228703135580212) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108012517094375590) (lf 9371972922318135263308) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3162479) (lf 8191264170624869285896) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 155653) (lf 3375473) (lf 5534689831825006821388) (lf 155653)) (node (lf 123708011454621) (lf 139646433148939) (lf 855785095008075808) (lf 123708011454621)) (node (lf 125907840311429) (lf 9150566944242804670516) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731273498697) (lf 9150639015030982262860) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 106507) (lf 11543085067) (lf 972874285930905612) (lf 106507)) (node (lf 11879620745) (lf 8264916049926136627228) (lf 909818391576526886) (lf 11879620745)) (node (lf 8043708269824413548682) (lf 17046683732) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859795) (lf 1144046255204073558) (lf 1859795) (lf 1859795))) (node (node (lf 14026940557) (lf 1106006) (lf 828759098391920660) (lf 14026940557)) (node (lf 35737416622125) (lf 9150611967044938924060) (lf 122058139566174) (lf 35737416622125)) (node (lf 8855446076609906966672) (lf 8043681241621995257920) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3244301) (lf 12348989550) (lf 3244301) (lf 3244301))) (node (node (lf 120409073901723) (lf 918844284475113544) (lf 7453376400973216923670) (lf 120409073901723)) (node (lf 1564735) (lf 9372026947921477763116) (lf 1564735) (lf 1564735)) (node (lf 1008928926708908190) (lf 1026930672914841672) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3342661) (lf 972865489569316872) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1204359) (lf 3375485) (lf 666609718046916620) (lf 1204359)) (node (lf 3422904355) (lf 1144034160575987723) (lf 972886381901168672) (lf 3422904355)) (node (lf 127007486189767) (lf 9371999930721760002100) (lf 127007486189767) (lf 127007486189767)) (node (lf 1630363545429098570) (lf 1080983764853276756) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 95118293049477) (lf 1053936880133685292) (lf 8191246158425383026700) (lf 95118293049477)) (node (lf 129204227498147) (lf 102265050841116) (lf 972881984525680682) (lf 129204227498147)) (node (lf 114912724082829) (lf 125359358771296) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712130791) (lf 9371999951612480929882) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013723795) (lf 16107044875) (lf 882786897804951572) (lf 12013723795)) (node (lf 16174817457) (lf 8264952087519248678956) (lf 909831585313407038) (lf 16174817457)) (node (lf 65427317907527) (lf 981890277923536960) (lf 65427317907527) (lf 65427317907527)) (node (lf 3440925) (lf 7231754255613330292744) (lf 3440925) (lf 3440925))) (node (node (lf 1279039888305586188) (lf 112159514853452) (lf 7453223280784909303834) (lf 1279039888305586188)) (node (lf 1144019321196232862) (lf 7527136372163099492404) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 123710025113761) (lf 9371954905720602493000) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178833) (lf 7674593206973476683784) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483134469) (lf 810733704162213916) (lf 7305604284502109274124) (lf 2483134469)) (node (lf 11611185315) (lf 1035953265466703883) (lf 882806693040783396) (lf 11611185315)) (node (lf 57729259970569) (lf 126456722931776) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438291535) (lf 1117019159478976596) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 647199) (lf 98961684070411) (lf 7674521155976508391444) (lf 647199)) (node (lf 1351106279510458404) (lf 8855301932278463594524) (lf 118759067811888) (lf 1351106279510458404)) (node (lf 7449862223) (lf 136355146301546) (lf 7449862223) (lf 7449862223)) (node (lf 69826438225983) (lf 8855473108646722584676) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 810733704834072708) (lf 981886982677020730) (lf 6125039690877872898070) (lf 810733704834072708)) (node (lf 1387172460461703188) (lf 8633941012189639344172) (lf 118760409989188) (lf 1387172460461703188)) (node (lf 1558297154224209946) (lf 9371954901322555981888) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260715) (lf 972858892499451912) (lf 3260715) (lf 3260715))) (node (node (lf 6375612447) (lf 119855827861588) (lf 891813891624452122) (lf 6375612447)) (node (lf 4765294659) (lf 9371846808334429126708) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 981896874993287244) (lf 15504007363) (lf 15504007363)) (node (lf 3440987) (lf 882806691161735176) (lf 3440987) (lf 3440987)))) (node (node (node (lf 73735) (lf 981870490002604060) (lf 828752500785184780) (lf 73735)) (node (lf 1324083581831888902) (lf 1144040758518464614) (lf 882806693175001126) (lf 1324083581831888902)) (node (lf 972891882211819656) (lf 13690912844) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1974448) (lf 1035951066443415638) (lf 1974448) (lf 1974448))) (node (node (lf 1695919) (lf 1144013269854748683) (lf 7010483405318030360596) (lf 1695919)) (node (lf 4228259887) (lf 1035913683047972892) (lf 107764488405060) (lf 4228259887)) (node (lf 114912858317001) (lf 102260353433658) (lf 114912858317001) (lf 114912858317001)) (node (lf 3293443) (lf 9372063014101892137072) (lf 3293443) (lf 3293443))) (node (node (lf 2214764553) (lf 105562445086784) (lf 972874286601994262) (lf 2214764553)) (node (lf 1531963) (lf 1080958476085805100) (lf 111058057232458) (lf 1531963)) (node (lf 1679517) (lf 8486421118188385828936) (lf 1679517) (lf 1679517)) (node (lf 3473717) (lf 675614717875765256) (lf 3473717) (lf 3473717))) (node (node (lf 14966841503) (lf 136347495596043) (lf 972867690203217952) (lf 14966841503)) (node (lf 55530505150531) (lf 1053941275965423668) (lf 55530505150531) (lf 55530505150531)) (node (lf 15369535652) (lf 8486484170782192386124) (lf 15369535652) (lf 15369535652)) (node (lf 3178857) (lf 7674728314962298044424) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 155659) (lf 3482023) (lf 6124985642184786214924) (lf 155659)) (node (lf 1008911880453079196) (lf 1026940571136852058) (lf 118759605141536) (lf 1008911880453079196)) (node (lf 1026930679425286276) (lf 8855446060660679245876) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642341) (lf 9372062994310682837068) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1155211) (lf 864785695783780396) (lf 909828289194442764) (lf 1155211)) (node (lf 96768164659336) (lf 9150359765465805717532) (lf 999890384124100646) (lf 96768164659336)) (node (lf 8634058124478159274122) (lf 15435874390) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 991349) (lf 8634085152666482901082) (lf 991349) (lf 991349))) (node (node (lf 11879587985) (lf 14630871130) (lf 909828289731313684) (lf 11879587985)) (node (lf 11216124826914795126800) (lf 9150620974244193681436) (lf 7674728344649111994430) (lf 11216124826914795126800)) (node (lf 5839167571) (lf 8043699256020504772672) (lf 5839167571) (lf 5839167571)) (node (lf 3211535) (lf 936859781019861066) (lf 3211535) (lf 3211535))) (node (node (lf 8043618171440365453450) (lf 981894679258415176) (lf 7674755344256643710998) (lf 8043618171440365453450)) (node (lf 106115691405487) (lf 109963242962996) (lf 106115691405487) (lf 106115691405487)) (node (lf 1144036915530023070) (lf 1144024264971305032) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3260743) (lf 828752500516749320) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335435) (lf 3473789) (lf 7453160222693544607756) (lf 1335435)) (node (lf 11476983971) (lf 1035951066443415563) (lf 118757994070048) (lf 11476983971)) (node (lf 1035937878814244998) (lf 123157785346106) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 129207851638955) (lf 1035951066443415636) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7526974222789667537028) (lf 1144008871808172043) (lf 8191264172823892541452) (lf 7526974222789667537028)) (node (lf 129205167055019) (lf 10469670940) (lf 972888581595545642) (lf 129205167055019)) (node (lf 114912724033677) (lf 136354475212896) (lf 114912724033677) (lf 114912724033677)) (node (lf 1693419988264583272) (lf 8634103170363527299168) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1220629) (lf 17046757502) (lf 7674755343157132083220) (lf 1220629)) (node (lf 1466419) (lf 109962706092076) (lf 936853183480332350) (lf 1466419)) (node (lf 136904298930377) (lf 1144019866924793920) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178789) (lf 972854494452875272) (lf 3178789) (lf 3178789))) (node (node (lf 86322065875085) (lf 1008918475777507404) (lf 7674593216869081333786) (lf 86322065875085)) (node (lf 175926223028272) (lf 8412580087702768582708) (lf 175926223028272) (lf 175926223028272)) (node (lf 123709622460577) (lf 9150611991234194735176) (lf 123709622460577) (lf 123709622460577)) (node (lf 3342673) (lf 747672312316477448) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9463472261) (lf 837755296490422283) (lf 8191048000041778364428) (lf 9463472261)) (node (lf 125906229436579) (lf 1117018061242564708) (lf 8191210142822503530532) (lf 125906229436579)) (node (lf 110514274869385) (lf 112163608428616) (lf 110514274869385) (lf 110514274869385)) (node (lf 110621361578709332567638062) (lf 1144042956669141076) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1187975) (lf 981883684142137396) (lf 6125012668180596998164) (lf 1187975)) (node (lf 97318390292645) (lf 900805693018800156) (lf 96764406071344) (lf 97318390292645)) (node (lf 13893198023) (lf 139654620758136) (lf 13893198023) (lf 13893198023)) (node (lf 1720444884026638398) (lf 9150639028225121796196) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 810733704834072708) (lf 1035930175722176523) (lf 7305631311597431685142) (lf 810733704834072708)) (node (lf 99517816152213) (lf 918828887621337132) (lf 909835983359918150) (lf 99517816152213)) (node (lf 14967070875) (lf 9150611986836148224064) (lf 14967070875) (lf 14967070875)) (node (lf 3440941) (lf 5682272789415183171592) (lf 3440941) (lf 3440941))) (node (node (lf 4228112407) (lf 123154631229524) (lf 7305766421785276301338) (lf 4228112407)) (node (lf 13356277955) (lf 8265060178308352278580) (lf 13356277955) (lf 13356277955)) (node (lf 8634112179769926238370) (lf 1080976068271833164) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3375457) (lf 118759604944904) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1122439) (lf 1026906486276390940) (lf 828753600296828940) (lf 1122439)) (node (lf 10847144907794593103878) (lf 1144042956669141003) (lf 118759605190694) (lf 10847144907794593103878)) (node (lf 58829979639883) (lf 126457528238156) (lf 58829979639883) (lf 58829979639883)) (node (lf 958563) (lf 1053967664244621398) (lf 958563) (lf 958563))) (node (node (lf 2214731789) (lf 12886007872) (lf 720657311219318804) (lf 2214731789)) (node (lf 7449468971) (lf 1035913683047989276) (lf 108864000032838) (lf 7449468971)) (node (lf 123709085556937) (lf 1080966172667199546) (lf 123709085556937) (lf 123709085556937)) (node (lf 3416479) (lf 999876090942701580) (lf 3416479) (lf 3416479))) (node (node (lf 50031738724379) (lf 981890281211904064) (lf 936849887629803542) (lf 50031738724379)) (node (lf 1414164371814629402) (lf 9371927868729675431980) (lf 999913473868283984) (lf 1414164371814629402)) (node (lf 69825498701915) (lf 9371864833728054919240) (lf 69825498701915) (lf 69825498701915)) (node (lf 3473723) (lf 828747002958528520) (lf 3473723) (lf 3473723))) (node (node (lf 53330676293663) (lf 119852807929867) (lf 972868789714862112) (lf 53330676293663)) (node (lf 55531042086981) (lf 981883680853770292) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273252903) (lf 8634085144969901506636) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342697) (lf 882780301137838088) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 548899) (lf 3375481) (lf 7010429357724455305228) (lf 548899)) (node (lf 1335331) (lf 1053962166686400523) (lf 7305766425083811184672) (lf 1335331)) (node (lf 56630687899719) (lf 8634103146174271488052) (lf 56630687899719) (lf 56630687899719)) (node (lf 13282196226605860044900) (lf 128649974693972) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1155085) (lf 94563771711499) (lf 101164465897484) (lf 1155085)) (node (lf 1400875) (lf 810733700471226396) (lf 792726999885283370) (lf 1400875)) (node (lf 42336231399437) (lf 17046683734) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023543) (lf 8486529214475047567450) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 15301927012) (lf 101165002719252) (lf 1543675923)) (node (lf 12953460911) (lf 9371999917527620468764) (lf 882809987951788094) (lf 12953460911)) (node (lf 14698569875) (lf 9371864829330008408128) (lf 14698569875) (lf 14698569875)) (node (lf 3227927) (lf 5460866824533992112136) (lf 3227927) (lf 3227927))) (node (node (lf 18143888236557) (lf 1035937874518523976) (lf 999881588031078422) (lf 18143888236557)) (node (lf 140200686117023) (lf 119858847760436) (lf 140200686117023) (lf 140200686117023)) (node (lf 193520556818464) (lf 8634058121173113978952) (lf 193520556818464) (lf 193520556818464)) (node (lf 3195211) (lf 8191093033839028895752) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597603) (lf 3383707) (lf 675616917301673996) (lf 1597603)) (node (lf 1351717) (lf 1080987063388209163) (lf 747687705076613156) (lf 1351717)) (node (lf 44535120453701) (lf 136351925076026) (lf 44535120453701) (lf 44535120453701)) (node (lf 129207784521898) (lf 1144037459110920276) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 139275) (lf 837768496066019380) (lf 118756651892748) (lf 139275)) (node (lf 8633913991695816810634) (lf 136349911810076) (lf 936849889374634032) (lf 8633913991695816810634)) (node (lf 5436465223) (lf 131956697071716) (lf 5436465223) (lf 5436465223)) (node (lf 136905775325369) (lf 8855473106447699329120) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3557007381) (lf 864793392365174842) (lf 936830093333495828) (lf 3557007381)) (node (lf 12148170915) (lf 119858310889516) (lf 999903578263633982) (lf 12148170915)) (node (lf 16644776136) (lf 8634058116775067467840) (lf 16644776136) (lf 16644776136)) (node (lf 3211559) (lf 5682263782215928414216) (lf 3211559) (lf 3211559))) (node (node (lf 10805813397) (lf 1035940073810214988) (lf 7674611231267590848538) (lf 10805813397)) (node (lf 106115691389089) (lf 7527172400960118521908) (lf 106115691389089) (lf 106115691389089)) (node (lf 7181475939) (lf 9371981927318366765128) (lf 7181475939) (lf 7181475939)) (node (lf 3473749) (lf 7453250292487068925960) (lf 3473749) (lf 3473749)))) (node (node (node (lf 10000375941) (lf 900805696709787676) (lf 6272613637970259607564) (lf 10000375941)) (node (lf 12148056197) (lf 1053968765970890854) (lf 118758262505508) (lf 12148056197)) (node (lf 119311039013061) (lf 123158724870216) (lf 119311039013061) (lf 119311039013061)) (node (lf 62129856913457) (lf 1008926169741606998) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1302667) (lf 1026919680415924276) (lf 7305604288900155785236) (lf 1302667)) (node (lf 96768634470564) (lf 8486403079600620503068) (lf 118760007991358) (lf 96768634470564)) (node (lf 1712209) (lf 900822185827434554) (lf 1712209) (lf 1712209)) (node (lf 140204243140798) (lf 9372063007504822370404) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10256777031044682629126) (lf 1080966174479351866) (lf 972867689532129302) (lf 10256777031044682629126)) (node (lf 828761849185206420) (lf 1008900880974118956) (lf 999917877820375110) (lf 828761849185206420)) (node (lf 122610245001371) (lf 9371999937318829768768) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178801) (lf 828744803935240200) (lf 3178801) (lf 3178801))) (node (node (lf 10805829783) (lf 126450682986507) (lf 8191246166121964421146) (lf 10805829783)) (node (lf 13624729795) (lf 8855355988668131672116) (lf 13624729795) (lf 13624729795)) (node (lf 13134604255219359170628) (lf 1008918473160179788) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3514795) (lf 7231979435594699227144) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 1053928081825431563) (lf 747674511339733004) (lf 1122313)) (node (lf 1035923583015338118) (lf 1144046256076603504) (lf 7305766428382346068006) (lf 1035923583015338118)) (node (lf 99740291233317385788735498) (lf 704596) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974899) (lf 1053968763756265558) (lf 974899) (lf 974899))) (node (node (lf 3288473609) (lf 13422878792) (lf 7674584206371291693076) (lf 3288473609)) (node (lf 11879702699) (lf 9150566931048665137180) (lf 111063023288394) (lf 11879702699)) (node (lf 132505178579089) (lf 9150611983537613340730) (lf 132505178579089) (lf 132505178579089)) (node (lf 3383707) (lf 999883787524096026) (lf 3383707) (lf 3383707))) (node (node (lf 85232590957989897477251082) (lf 1035933476472012864) (lf 101165136986134) (lf 85232590957989897477251082)) (node (lf 105015911276699) (lf 9150611975841031946284) (lf 14496415848) (lf 105015911276699)) (node (lf 69825498701855) (lf 1026930672914825288) (lf 69825498701855) (lf 69825498701855)) (node (lf 3375425) (lf 8191047997842755108872) (lf 3375425) (lf 3375425))) (node (node (lf 4362346513) (lf 126452897726550) (lf 7453250305681208459296) (lf 4362346513)) (node (lf 97926681115941660810297348) (lf 1080962874132316212) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135255434215622) (lf 8634103159368411021388) (lf 135255434215622) (lf 135255434215622)) (node (lf 3457387) (lf 891787499989942280) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 7674512144379207122956) (lf 1204357)) (node (lf 6644080675) (lf 1117012563415990362) (lf 7305793446681575456800) (lf 6644080675)) (node (lf 98531217821735768226848774) (lf 8634112153373526245428) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13282196226605860028488) (lf 1008926169741606996) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 80999653353768227677749252) (lf 1008900883859898412) (lf 972881982512414732) (lf 80999653353768227677749252)) (node (lf 90068884532267569981440010) (lf 8633886960198017777692) (lf 118759605223466) (lf 90068884532267569981440010)) (node (lf 1495237412451287052) (lf 128657491050586) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8523800679) (lf 9150621008329054142554) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403094675) (lf 15436177510) (lf 7305793440084505690132) (lf 10403094675)) (node (lf 16174686381) (lf 98967589650476) (lf 891817186803892286) (lf 16174686381)) (node (lf 12544308434414017740820) (lf 1035933474257272896) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3195163) (lf 6124949611188743929864) (lf 3195163) (lf 3195163))) (node (node (lf 10477894764999764770828) (lf 1117002667811340360) (lf 7010483408616565243930) (lf 10477894764999764770828)) (node (lf 1144019871287689390) (lf 128654940913716) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 15101321433) (lf 8412724213885960978504) (lf 15101321433) (lf 15101321433)) (node (lf 3375437) (lf 828753600028393480) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1409359877) (lf 3506559) (lf 6493947545257412608012) (lf 1409359877)) (node (lf 10773348927599370608674) (lf 1117015860944044043) (lf 765702103586127908) (lf 10773348927599370608674)) (node (lf 44535120453641) (lf 12885606464) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856929871) (lf 1117018059967332436) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 90119) (lf 900818890849321012) (lf 6124994653782087483412) (lf 90119)) (node (lf 26941055131685) (lf 7379562406379015110684) (lf 855780693203468336) (lf 26941055131685)) (node (lf 6375989323) (lf 131956831289446) (lf 6375989323) (lf 6375989323)) (node (lf 136905708208312) (lf 9150639026026098540640) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 46732801187861) (lf 102263910203450) (lf 828747003898052630) (lf 46732801187861)) (node (lf 837768498751226002) (lf 136350985551916) (lf 891820485338775620) (lf 837768498751226002)) (node (lf 52232909840411) (lf 8412724209487914467392) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326247) (lf 7231790284410349322248) (lf 3326247) (lf 3326247))) (node (node (lf 1302559) (lf 1117004866834595916) (lf 7453277323980437848090) (lf 1302559)) (node (lf 106115624272032) (lf 8412616116499787612212) (lf 106115624272032) (lf 106115624272032)) (node (lf 15772459235) (lf 9150666034429723279432) (lf 15772459235) (lf 15772459235)) (node (lf 3424599) (lf 7674638242969750470664) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221666949) (lf 85771235786780) (lf 7305631306099873546252) (lf 13221666949)) (node (lf 125906229502117) (lf 1117019159478976523) (lf 7305676356389798494246) (lf 125906229502117)) (node (lf 972891882211819716) (lf 131954818023496) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1657386792662138928) (lf 1080983764853276758) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1433735) (lf 1080962875944468532) (lf 6125039689778361270292) (lf 1433735)) (node (lf 96768634421388) (lf 9150503880653881835548) (lf 909834889216999492) (lf 96768634421388)) (node (lf 62128917192777) (lf 8633977048683239768122) (lf 62128917192777) (lf 62128917192777)) (node (lf 3187075) (lf 9372063008604333998182) (lf 3187075) (lf 3187075))) (node (node (lf 10604437638) (lf 918839882200645643) (lf 8191102048734865047574) (lf 10604437638)) (node (lf 136902151184565) (lf 1116987273641623596) (lf 108859033976902) (lf 136902151184565)) (node (lf 1794253) (lf 918844280918343752) (lf 1794253) (lf 1794253)) (node (lf 3326257) (lf 7453160220494521352200) (lf 3326257) (lf 3326257))) (node (node (lf 12819095707) (lf 128652189450324) (lf 936833392271032346) (lf 12819095707)) (node (lf 15235375299) (lf 981883680853753908) (lf 15235375299) (lf 15235375299)) (node (lf 15369781444) (lf 1080976068271849548) (lf 15369781444) (lf 15369781444)) (node (lf 3424613) (lf 8191210127429340741640) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13490004101) (lf 1116978477548142603) (lf 8191120057635816423436) (lf 13490004101)) (node (lf 12416589991) (lf 7084324429206577840156) (lf 7453376409769309945894) (lf 12416589991)) (node (lf 120410416439491) (lf 15435874388) (lf 120410416439491) (lf 120410416439491)) (node (lf 13651122103079349665842) (lf 1080992560946430038) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 5436219409) (lf 13691347020) (lf 828755799856988180) (lf 5436219409)) (node (lf 12819226795) (lf 8855446047466539712540) (lf 114361558220880) (lf 12819226795)) (node (lf 132506252353681) (lf 9150666026733141884986) (lf 132506252353681) (lf 132506252353681)) (node (lf 3293449) (lf 999887086058979360) (lf 3293449) (lf 3293449))) (node (node (lf 120407060603027) (lf 1080969471201902603) (lf 7305793441184017317910) (lf 120407060603027)) (node (lf 104466155454618) (lf 9371981911925203976236) (lf 104466155454618) (lf 104466155454618)) (node (lf 140202833862815) (lf 1117002666804412488) (lf 140202833862815) (lf 140202833862815)) (node (lf 3522881) (lf 7010483398720960593928) (lf 3522881) (lf 3522881))) (node (node (lf 123705863954589) (lf 131948912230411) (lf 7674638256163890004000) (lf 123705863954589)) (node (lf 125907840311491) (lf 8412697181293080428596) (lf 125907840311491) (lf 125907840311491)) (node (lf 135255433986214) (lf 8634112166567665778764) (lf 135255433986214) (lf 135255433986214)) (node (lf 3244399) (lf 972891877848776712) (lf 3244399) (lf 3244399)))))) (node (node (node (node (node (lf 286725) (lf 3408241) (lf 5682263784414951669772) (lf 286725)) (node (lf 123708011454609) (lf 1008926172358901850) (lf 882806692772347936) (lf 123708011454609)) (node (lf 1026932878649893058) (lf 9371927873127721943092) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 66528037642343) (lf 9371999943915899535436) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 221195) (lf 11543863340) (lf 792710507210866700) (lf 221195)) (node (lf 12416491657) (lf 8412490002516081475612) (lf 999917875672891430) (lf 12416491657)) (node (lf 8634004080183119200394) (lf 14630469718) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1859763) (lf 1144050653250650198) (lf 1859763) (lf 1859763))) (node (node (lf 10805715081) (lf 704523) (lf 855785094202769428) (lf 10805715081)) (node (lf 62126769446957) (lf 9371972895929856196636) (lf 122058139615326) (lf 62126769446957)) (node (lf 8855446076609906933904) (lf 9150485886046581620800) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3260685) (lf 909831586185822270) (lf 3260685) (lf 3260685))) (node (node (lf 120409073868947) (lf 109960223162440) (lf 7674737329858134196246) (lf 120409073868947)) (node (lf 35738356244511) (lf 9372062976718496792620) (lf 35738356244511) (lf 35738356244511)) (node (lf 1144037465621479582) (lf 1035937872303800392) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3162439) (lf 720650714149552136) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335431) (lf 3391869) (lf 5903633720499123699724) (lf 1335431)) (node (lf 11208532131) (lf 1026943867054456843) (lf 891800694129475616) (lf 11208532131)) (node (lf 127007486173379) (lf 109963645616186) (lf 127007486173379) (lf 127007486173379)) (node (lf 1630363545429098538) (lf 1117012562409111636) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 112711552835717) (lf 1080958477897957420) (lf 891789699013197836) (lf 112711552835717)) (node (lf 129205167038635) (lf 105563585773596) (lf 855777394668585002) (lf 129205167038635)) (node (lf 13758980293) (lf 126458870415456) (lf 13758980293) (lf 13758980293)) (node (lf 17114783975) (lf 9150666044325327929434) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013756563) (lf 16107266160) (lf 7674737328758622568468) (lf 12013756563)) (node (lf 16174686353) (lf 8633886968994110799916) (lf 972891881472655422) (lf 16174686353)) (node (lf 52232641372183) (lf 1053947873035206720) (lf 52232641372183) (lf 52232641372183)) (node (lf 3473693) (lf 7305541231908302716936) (lf 3473693) (lf 3473693))) (node (node (lf 88521223397525) (lf 112155958018059) (lf 6494001596149522546714) (lf 88521223397525)) (node (lf 1581121) (lf 864790090139303988) (lf 1581121) (lf 1581121)) (node (lf 15101272273) (lf 8486529204579442917448) (lf 15101272273) (lf 15101272273)) (node (lf 3211601) (lf 972868788104249352) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630618117) (lf 10470088732) (lf 7453178237092054122508) (lf 4630618117)) (node (lf 12148056227) (lf 1053967664244621323) (lf 936849888569327652) (lf 12148056227)) (node (lf 57729796874249) (lf 128655746220096) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826438291503) (lf 1144040757645852756) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 647215) (lf 98965375320116) (lf 972859992816402452) (lf 647215)) (node (lf 1351106279510458380) (lf 9150449837458353291292) (lf 118759067861040) (lf 1351106279510458380)) (node (lf 14027448523) (lf 139653681234026) (lf 14027448523) (lf 14027448523)) (node (lf 1720444884563640414) (lf 9150621013826612281444) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 85771907383428) (lf 1008908580441292858) (lf 6493974572352735019030) (lf 85771907383428)) (node (lf 1387172460461588500) (lf 9150449846254446313516) (lf 118760410038340) (lf 1387172460461588500)) (node (lf 1558295504352788506) (lf 8486529200181396406336) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309867) (lf 8191020976244990836744) (lf 3309867) (lf 3309867))) (node (node (lf 2080595991) (lf 119852807913483) (lf 936849887898239002) (lf 2080595991)) (node (lf 5033730115) (lf 918833285667848244) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 1008918473160163404) (lf 15504007331) (lf 15504007331)) (node (lf 3473755) (lf 891813890416492552) (lf 3473755) (lf 3473755)))) (node (node (node (lf 188423) (lf 1008892087498440732) (lf 7453223273088327909388) (lf 188423)) (node (lf 10847144907794593103878) (lf 1080992562758418538) (lf 891813892429758502) (lf 10847144907794593103878)) (node (lf 972891882211803272) (lf 119860458373196) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16174940336) (lf 1080987063388209238) (lf 16174940336) (lf 16174940336))) (node (node (lf 7600842271574581133446) (lf 12483354682) (lf 7305631310497920057364) (lf 7600842271574581133446)) (node (lf 7449485359) (lf 1080949679992766492) (lf 936857586492899398) (lf 7449485359)) (node (lf 132505178595533) (lf 981886979388637242) (lf 132505178595533) (lf 132505178595533)) (node (lf 3318163) (lf 666609718516678668) (lf 3318163) (lf 3318163))) (node (node (lf 153933775552532) (lf 105558888153099) (lf 855785094336987158) (lf 153933775552532)) (node (lf 34638576050203) (lf 1116987273641639980) (lf 118761215295568) (lf 34638576050203)) (node (lf 123159933714588) (lf 8633995070778330677320) (lf 123159933714588) (lf 123159933714588)) (node (lf 3522869) (lf 675614718278418440) (lf 3522869) (lf 3522869))) (node (node (lf 8191210140627843104918) (lf 136348770959444) (lf 828753601639006240) (lf 8191210140627843104918)) (node (lf 46734412161093) (lf 1080962874132299828) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 8634058123372137234508) (lf 1892455) (lf 1892455)) (node (lf 3211625) (lf 972885280778911752) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 286731) (lf 3359091) (lf 6272559594774731063308) (lf 286731)) (node (lf 8265006124671624773776) (lf 1035947767908483083) (lf 999900283084193824) (lf 8265006124671624773776)) (node (lf 1026932878448541828) (lf 9150593965840568942644) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129454227529) (lf 119852807929940) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1269899) (lf 918828887084204043) (lf 936849886958714892) (lf 1269899)) (node (lf 101166211170440) (lf 98966515908636) (lf 91266847932454) (lf 101166211170440)) (node (lf 1679437) (lf 15704342614) (lf 1679437) (lf 1679437)) (node (lf 958565) (lf 8855446081551400173658) (lf 958565) (lf 958565))) (node (node (lf 14027071633) (lf 15033491552) (lf 936849887495585812) (lf 14027071633)) (node (lf 11216124835161333678096) (lf 9371981903129110954012) (lf 972885284402790462) (lf 11216124835161333678096)) (node (lf 6107603027) (lf 8412634137495366893632) (lf 6107603027) (lf 6107603027)) (node (lf 3244303) (lf 999910175803162698) (lf 3244303) (lf 3244303))) (node (node (lf 8043618172539877081226) (lf 1008916277022687304) (lf 972888580253368342) (lf 8043618172539877081226)) (node (lf 106115691405471) (lf 112162266251316) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843297) (lf 8265123239698251857992) (lf 1843297) (lf 1843297)) (node (lf 3293511) (lf 7305649318299359805448) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597579) (lf 3506557) (lf 7674521151578461880332) (lf 1597579)) (node (lf 12013887651) (lf 1035951068926492768) (lf 999887085589217312) (lf 12013887651)) (node (lf 1035941177416278150) (lf 125356808634426) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15772434634) (lf 1053965465221333076) (lf 15772434634) (lf 15772434634))) (node (node (lf 7527046280383705464964) (lf 12080701492) (lf 909804097522712588) (lf 7527046280383705464964)) (node (lf 129205167022243) (lf 119857237147676) (lf 999917875941326890) (lf 129205167022243)) (node (lf 936861435992506508) (lf 139653010145376) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1693419988264583272) (lf 8855464099248444571744) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3556941843) (lf 17046683659) (lf 972888580119150612) (lf 3556941843)) (node (lf 3959857203) (lf 112161729380396) (lf 118760007335998) (lf 3959857203)) (node (lf 136354476007624) (lf 8265123235300205346880) (lf 136354476007624) (lf 136354476007624)) (node (lf 3195173) (lf 8190984947447971807240) (lf 3195173) (lf 3195173))) (node (node (lf 10537361557) (lf 1008918473160097803) (lf 8191102050933888303130) (lf 10537361557)) (node (lf 175926223028256) (lf 8486367063997741006900) (lf 175926223028256) (lf 175926223028256)) (node (lf 1013431976446263456) (lf 8634112164368642523208) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3375445) (lf 6494019600652427411464) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10000343173) (lf 837755301926486044) (lf 693631315408535564) (lf 10000343173)) (node (lf 12148121765) (lf 1144039658134208523) (lf 855774096133701668) (lf 12148121765)) (node (lf 119311039013063) (lf 13422461000) (lf 119311039013063) (lf 119311039013063)) (node (lf 110621361578709332299202606) (lf 1117024657037197396) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1302673) (lf 1008905281637974068) (lf 6272586620770541846548) (lf 1302673)) (node (lf 97318390292621) (lf 900805693153017884) (lf 882809992917844030) (lf 97318390292621)) (node (lf 14966972619) (lf 9150449853951027707962) (lf 14966972619) (lf 14966972619)) (node (lf 140204310257855) (lf 9371999957110039068772) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 98966516703364) (lf 1035930178205564986) (lf 972865490508840982) (lf 98966516703364)) (node (lf 101716973625493) (lf 8633995055385167888428) (lf 909835983762571334) (lf 101716973625493)) (node (lf 14698504347) (lf 9371972915721065496640) (lf 14698504347) (lf 14698504347)) (node (lf 3457325) (lf 5903633718300100444168) (lf 3457325) (lf 3457325))) (node (node (lf 6375596055) (lf 125351037141003) (lf 8191210137324945391642) (lf 6375596055)) (node (lf 13624713411) (lf 8412634130898297126964) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 1117004865827668044) (lf 1876069) (lf 1876069)) (node (lf 3408225) (lf 999900281473581064) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1237127) (lf 1035913685262712860) (lf 7305658327697637818380) (lf 1237127)) (node (lf 11745419427) (lf 1117024658043895920) (lf 999900283486847014) (lf 11745419427)) (node (lf 99739700883462732043010058) (lf 128656551526476) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 958547) (lf 1080989262411497558) (lf 958547) (lf 958547))) (node (node (lf 3288473613) (lf 12885426187) (lf 720657311621971988) (lf 3288473613)) (node (lf 4228243495) (lf 1053928081825906716) (lf 108864000081990) (lf 4228243495)) (node (lf 132505178579145) (lf 9150566947541339553850) (lf 132505178579145) (lf 132505178579145)) (node (lf 3449251) (lf 765696606900404250) (lf 3449251) (lf 3449251))) (node (node (lf 50031738740763) (lf 1008911876090232843) (lf 118759605059606) (lf 50031738740763)) (node (lf 1414164371814563866) (lf 9150593961442522431532) (lf 114356592115792) (lf 1414164371814563866)) (node (lf 53332690034719) (lf 109956934828104) (lf 53332690034719) (lf 53332690034719)) (node (lf 3506491) (lf 7010456377123196321800) (lf 3506491) (lf 3506491))) (node (node (lf 4362346525) (lf 123151745466379) (lf 8191102054232423186464) (lf 4362346525)) (node (lf 46734412128261) (lf 1008905279020646452) (lf 46734412128261) (lf 46734412128261)) (node (lf 61029808136231) (lf 9150593979034708475980) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359083) (lf 7453376393276635529224) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 7231790286609372577804) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 1053962168901124186) (lf 7674701306558673305632) (lf 2617548835)) (node (lf 56630687883331) (lf 8855464075059188760628) (lf 56630687883331) (lf 56630687883331)) (node (lf 13282160193960349040712) (lf 131948912230484) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 24740957921293) (lf 981879282806915083) (lf 7305766414088694906892) (lf 24740957921293)) (node (lf 58827831877675) (lf 810733700605444124) (lf 855785095679164458) (lf 58827831877675)) (node (lf 44535388872717) (lf 123159932829786) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523817079) (lf 8855464095949909688410) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812111379) (lf 15301640203) (lf 101165002768404) (lf 1812111379)) (node (lf 16174686383) (lf 9150666010240467468316) (lf 7674737351848366751806) (lf 16174686383)) (node (lf 119860928987282) (lf 105558888316992) (lf 119860928987282) (lf 119860928987282)) (node (lf 3277079) (lf 5534653800828964536328) (lf 3277079) (lf 3277079))) (node (node (lf 15944730714125) (lf 1035937874786959432) (lf 82470754910230) (lf 15944730714125)) (node (lf 140200551866543) (lf 123157382692916) (lf 140200551866543) (lf 140200551866543)) (node (lf 1585320401457250336) (lf 8855419050058031251528) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260747) (lf 738665113061720072) (lf 3260747) (lf 3260747)))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 5903651734897633214476) (lf 7158066364012550996100)) (node (lf 29140078338083) (lf 1080987065200279648) (lf 7010528450110397169700) (lf 29140078338083)) (node (lf 57729259987013) (lf 109964048269376) (lf 57729259987013) (lf 57729259987013)) (node (lf 129207784521898) (lf 1035953265466703956) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 253969) (lf 864790088797028363) (lf 999876090472939532) (lf 253969)) (node (lf 8633913990596238000266) (lf 139648446742556) (lf 118759605272624) (lf 8633913990596238000266)) (node (lf 6376005711) (lf 136354743648356) (lf 6376005711) (lf 6376005711)) (node (lf 16712122584) (lf 9150621011627589025888) (lf 16712122584) (lf 16712122584))) (node (node (lf 5704491029) (lf 918836583665713163) (lf 118757188763668) (lf 5704491029)) (node (lf 12148170899) (lf 123156845821996) (lf 104460987465790) (lf 12148170899)) (node (lf 136354476007624) (lf 8855419045659984740416) (lf 136354476007624) (lf 136354476007624)) (node (lf 3227943) (lf 6124985639985762959368) (lf 3227943) (lf 3227943))) (node (node (lf 10805813389) (lf 1053954470104891403) (lf 8191120065332397817882) (lf 10805813389)) (node (lf 106115691323553) (lf 900818887158333492) (lf 106115691323553) (lf 106115691323553)) (node (lf 6778806339) (lf 8855491107652069310536) (lf 6778806339) (lf 6778806339)) (node (lf 3490133) (lf 8191120055436793167880) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074117765) (lf 918820090991050763) (lf 828750301761896460) (lf 11074117765)) (node (lf 15369412773) (lf 1080990361923141643) (lf 118758262554660) (lf 15369412773)) (node (lf 114912455598217) (lf 125357748158536) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129856716849) (lf 1026940568519524438) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1433739) (lf 1035926877187244043) (lf 7453178241490100633620) (lf 1433739)) (node (lf 792728653582860428) (lf 9150485866255372320796) (lf 999903583229689918) (lf 792728653582860428)) (node (lf 53331750395977) (lf 8043681238323460374586) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114579134) (lf 9150639029324633423974) (lf 17114579134) (lf 17114579134))) (node (node (lf 86871553228934) (lf 1116994971498381370) (lf 828753600967917590) (lf 86871553228934)) (node (lf 99517749035156) (lf 1026915279752036396) (lf 118760544206918) (lf 99517749035156)) (node (lf 120410684874907) (lf 9150666030031676768320) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211569) (lf 7010438362724686807048) (lf 3211569) (lf 3211569))) (node (node (lf 12819112095) (lf 126453166162004) (lf 972888580521803802) (lf 12819112095)) (node (lf 14161600707) (lf 9150503893848021368884) (lf 14161600707) (lf 14161600707)) (node (lf 13134604255219359170596) (lf 1026932871938097228) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3539297) (lf 7305766411889671651336) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4899020805) (lf 1053928084040663068) (lf 7010528436916257636364) (lf 4899020805)) (node (lf 11879637157) (lf 1144050653854679160) (lf 972881984257245222) (lf 11879637157)) (node (lf 113813212455107) (lf 14630469716) (lf 113813212455107) (lf 113813212455107)) (node (lf 811091) (lf 1080990361923141718) (lf 811091) (lf 811091))) (node (node (lf 5435957257) (lf 13422362635) (lf 738671709728833556) (lf 5435957257)) (node (lf 11879702695) (lf 8412724189696705167388) (lf 118761215950928) (lf 11879702695)) (node (lf 132506252353737) (lf 9371972912422530613306) (lf 132506252353737) (lf 132506252353737)) (node (lf 3178761) (lf 855771897982861344) (lf 3178761) (lf 3178761))) (node (node (lf 85232590957989897410068490) (lf 1035933474257109003) (lf 972881983183503382) (lf 85232590957989897410068490)) (node (lf 105015911211163) (lf 9371972904725949218860) (lf 122053173510238) (lf 105015911211163)) (node (lf 69825364451415) (lf 1035937872303784008) (lf 69825364451415) (lf 69825364451415)) (node (lf 3408193) (lf 6125039683181291503624) (lf 3408193) (lf 3408193))) (node (node (lf 6509830161) (lf 128651921014870) (lf 765699904562872352) (lf 6509830161)) (node (lf 97926681115943860034904068) (lf 1116991671688151092) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 135255434215590) (lf 8855464088253328293964) (lf 135255434215590) (lf 135255434215590)) (node (lf 3506539) (lf 891787500392595464) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 972858892767887372) (lf 1335429)) (node (lf 2886000675) (lf 1117012562409111563) (lf 972885282389524512) (lf 2886000675)) (node (lf 98531217821735768159698950) (lf 9371981916323250487348) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 1026940568519524436) (lf 1925227) (lf 1925227))) (node (node (lf 81000833945388945089052676) (lf 1026915282369413164) (lf 8191210129628363997196) (lf 81000833945388945089052676)) (node (lf 102816082665643) (lf 8855247889082935050268) (lf 101166479114282) (lf 102816082665643)) (node (lf 1495239061920055308) (lf 131956025983066) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 8523800663) (lf 9371981937213971415130) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013707411) (lf 15704612970) (lf 7453367392674450538516) (lf 12013707411)) (node (lf 132504104607917) (lf 7527082324569524437036) (lf 7674755366246876266558) (lf 132504104607917)) (node (lf 1531287650685190164) (lf 1053947873035190336) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3244315) (lf 6272523563778688778248) (lf 3244315) (lf 3244315))) (node (node (lf 1279039888305635348) (lf 1144024265575612488) (lf 7305631313796454940698) (lf 1279039888305635348)) (node (lf 1144019871287689374) (lf 131953475846196) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15101321425) (lf 8486511190180933402696) (lf 15101321425) (lf 15101321425)) (node (lf 3391821) (lf 7231871349203642138632) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483101701) (lf 3539327) (lf 828747003226963980) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 1117015862219309152) (lf 7453277329477995986980) (lf 10773348923200854310916)) (node (lf 57729259986953) (lf 119859653066816) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826572574823) (lf 1144039658134208596) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 253963) (lf 918833289090400308) (lf 6493929535256949604372) (lf 253963)) (node (lf 26941055131661) (lf 8412580074508629049372) (lf 972891880533131312) (lf 26941055131661)) (node (lf 7449731147) (lf 136354877866086) (lf 7449731147) (lf 7449731147)) (node (lf 16711876792) (lf 9150666047623862812768) (lf 16711876792) (lf 16711876792))) (node (node (lf 46732801122309) (lf 102260353220619) (lf 7010456384819777716246) (lf 46732801122309)) (node (lf 1482805) (lf 139649520484396) (lf 972891881875308612) (lf 1482805)) (node (lf 50033349713947) (lf 8634085138372831739968) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162411) (lf 7305577260705321746440) (lf 3162411) (lf 3162411))) (node (node (lf 2214846491) (lf 1144026464598868044) (lf 7674638252865355120666) (lf 2214846491)) (node (lf 106115624206496) (lf 8486403092794760036404) (lf 106115624206496) (lf 106115624206496)) (node (lf 15369789635) (lf 9372026963314640552008) (lf 15369789635) (lf 15369789635)) (node (lf 3490135) (lf 972874285662470152) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221798021) (lf 85767678558219) (lf 7453205258689818394636) (lf 13221798021)) (node (lf 125905692565637) (lf 1117019160754192486) (lf 765703203500408870) (lf 125905692565637)) (node (lf 7969930299079227113608) (lf 136352864600136) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1657386792661942320) (lf 1117012562409111638) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1695879) (lf 1116991672695062580) (lf 6272613642368306118676) (lf 1695879)) (node (lf 1433647) (lf 9371864809538799108124) (lf 936856486981271620) (lf 1433647)) (node (lf 101553310987325458780586000) (lf 8855337977568157040698) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3195139) (lf 9150666053121420951658) (lf 3195139) (lf 3195139))) (node (node (lf 2214780949) (lf 918839886428602432) (lf 747680008495218710) (lf 2214780949)) (node (lf 16711622837) (lf 1144008871808499756) (lf 972891882277961802) (lf 16711622837)) (node (lf 1794205) (lf 8043699260418551283784) (lf 1794205) (lf 1794205)) (node (lf 3375413) (lf 7674521149379438624776) (lf 3375413) (lf 3375413))) (node (node (lf 14966579355) (lf 131948912214027) (lf 118757591416858) (lf 14966579355)) (node (lf 8338874188302428700867) (lf 1008905279020630068) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369781412) (lf 1117004865827684428) (lf 15369781412) (lf 15369781412)) (node (lf 3457381) (lf 855758702970912776) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13490069641) (lf 1116978478823964700) (lf 765688909446594572) (lf 13490069641)) (node (lf 11879637129) (lf 7527046286976412385308) (lf 8191246172719034187814) (lf 11879637129)) (node (lf 129206509461699) (lf 15704342612) (lf 129206509461699) (lf 129206509461699)) (node (lf 2023651) (lf 1117021358502264918) (lf 2023651) (lf 2023651))) (node (node (lf 9731940489) (lf 1106004) (lf 7453250299084138692628) (lf 9731940489)) (node (lf 12819226791) (lf 9150593952646429409308) (lf 122060287705182) (lf 12819226791)) (node (lf 8855446076609906966728) (lf 9372026955618059157562) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3326217) (lf 101166210785318) (lf 3326217) (lf 3326217))) (node (node (lf 120409073885339) (lf 1116998269764829248) (lf 7453367393773962166294) (lf 120409073885339)) (node (lf 104466155389082) (lf 9150638997438796218412) (lf 104466155389082) (lf 104466155389082)) (node (lf 140202699612367) (lf 1144024264971288648) (lf 140202699612367) (lf 140202699612367)) (node (lf 3547567) (lf 7231844327605877866504) (lf 3547567) (lf 3547567))) (node (node (lf 123708011454623) (lf 131950724382806) (lf 972874287273082912) (lf 123708011454623)) (node (lf 125907840344261) (lf 8486484157588052852788) (lf 125907840344261) (lf 125907840344261)) (node (lf 1108012517094375590) (lf 8855473095452583051340) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3285391) (lf 936823496263729160) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p34723 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14fc9ce426780d2099aa2ec06928b9533608884c901cd532e08894c98996039aa63c31701cd531607283a4a9870be41d254c18cae1382a5fc7870ded1c3638e8788819303243ca870c88eb0f2423a545da8ba0322a23c2e9288d1e564118794a97b024417a80e68913024c244470b80ca032438588210dee01e4003944a86430c8407354bb821a082a246c093091952e603882f701cd52de0e4808702321c52a5ac03b014152ce07a84bb0dc552c63d284e08e271c4c06454af81921c2c41086f700f111d63118474a95b1bec3d446e3887e019437154ab8e160322a54c325077d512ea258266a79f016c9e754a787520c3aa2ed45d04d51d1e3e58746a94b046c03781e302b11e0e4098782a947046c0ab47918ee61e42a50c70d019151661b380c928b205c29dbc0c909c64edc385549f87f60932a4ec6fb0e090a661b38298a93714442b58542a933022414c54918d1a5242a4bc38907591dae41b88290ed552563d687730e1151ce046810305a651caa49c8190ef11b963e586e48d5f1abc413c6c1102e20a441346b18d1a143c35846f38de61edaa48c6970d5d1f0e41487c29033206c40c47118e220322a47c7bf0faa20f23d8c8290f614f9619783448e7f1cfc9f2830aa91b0cbc1a1c6930685522e34f85710d9552260ee83a4a90f11543355385a70a1b02a2bc3c10fff04043ff4b6796ce2daa399c0ff0e65510e06780d52885055e03781e102ad1d0614d80c928ae1d02a42c8210e7d520e1d3830e84db087c2f7826c8e6f204c39b46fb90261bea38ac06701921c540aa4769906a1da2a40c10f0b5a0842a3fc0e3074951f62f785271ce91d5e3a0875706194f8602793e08e07208c3815445a88a0c329cec67d0d824e74407547b90661b2aa3cc68d285d51de9c687d8a8eb4f5c2eb547380ae02aaa36c08900d2087ca36829b0e6a517e4118740a8bb517c39b478b80d251b2399c08d009a02aa375c63b161d1b9e3c880c90dd61c4a36ec7330e761b7437386f70f1e5172387c70f01911b8e064870b0e1e1b7437186f70f165176a2e8078a8e3204c3c5546f8e761f2c3c7546d843e099aa35c1e128d301bc0ae4cf9852e33e2a33c3c90a4e107aa32c09d0616518e381875790461d5aa30c093098e039a38ac71528bf204c387475b8dce1d6aa2ec00908351ffe04681b328851c863ff8720a8a7514c399545b90421cca38ec8230e391e1e4108786a8b31c74a2bc8230e19515608d81568e2f1c5c3ff8738a8a7208437b544981225122a28c6e70e75513e2da86250deb1bd43f7544d906e1fc641487f0a8971cec06486e70e21512617e82b4831f023c0c75447843e09920c7c123031d5116064875510421c2aa21c0550155510606883a4a87f20ec405c65d0de31bc44054b678aee2d9aa1ec69d287720cc364543984ae37da9c7c08f031d0e7e34b938e873b0e7c070839c8ebf1d7c3b45437a84e164aa1ac6a328670d8435c46b18a361edc35886f38de62072a18c1f10b2950be41993a4a85b1a6430586aca85705b40cf53a58d2e1b2a376c6ed104e4e923b0c8290ec120ae41593a4a8530c0c1d6541b8d22143428d45978d82165ca0d8826906720cc37ac6f5104b20943605427a82a1f3aa12c5950d2214343e8940d0a35508e3e986f30ef60eba3d9c1f9075d1bbe3d986ef284320ac360541f8b2650763d8941b90521f3a3afc8350ebd4f561a287638d824f543b15419875e505e3bb94158dda209c360541389aa198aa08c68d0d61503e392940d90361eca3e0c7c1106a1c8aa05c6a30da5502608783c0a80f1f243ea876ea80b1ebca01c8350f8150061be837f06720aca9ffc72527fb206c3b153fb806200cc2e653f985fa0ac2184c30903ea0ec2284c2fb056513fe27f80d30a114fde348850d0a314fd600e803308114fce1be8381012208a417e82b2a7e313449e353ef87220df29f6c561041a082c0eb83baa76b0f549da53eb812613341ea848c9bef0d6c1a84df39be637dc300860d1c0137de70486031bfd37ce6fc8df70c0e37ca9f4cffd08763fca9f3c30d0e664f964108754a7c7034c071820a885301cc21453e180da041c04053df8f1a4f763ff8716a7b70ccc1a853d981b2037c01b45db8d1e176c9ebc6c10fba4f5640d882aa7a701cc2668428a7a31a8c2c153cf869e05129e6c06d021e116c04053cb8242145a9e4c4cb278f07642c246bd8d4a1af29e2c10700da116404053c3869e053a109c11b028d083610980cf04194f0629686bea77f1a8c35d53bd8b4a4eee2658506a773043419553b790421e929dac093099a12129d9c2570bc94eae04983cf2755161e264807308920f3421545838b0e038c2c153a989924ea29d8c1d90b4a132c2c453af80da1324228842aa75b01b4085845701014eae25084c709094ea62288506a74f1b041d6882710521dda126c261049a00da9c2c82b0dde1d8c41386ed102e4e129d2c68d0d814e8e23593a18a824e7e36087c1273b20d4412539b845a0ac29ccc46b0c514e5e40b87db90521f6a9cac2c527271b043a7880d10594e46235854689f313a427c80e6a71f1abc40ac6c9102a4e3641a8832a7171a3434d86b0a71304a40c553878d1a4e16358867506854e0e99a931b0bde49e29c0c22d05f609d29bfc56b26fb14442a0537b860e0b12356c68d0d594de626c84dd1bdd) (ReplayFast.packedGroup 6 0xb1aacec74f0ed925364a69597ab2e28b2acdc13d0345566612b8350ab2f021c045855b141e55844ea5595870a0ebaac9c7690e4556361538630ab0b1f242a34a5d8e561b0252bc5bd0bbd26ce3498825065e1da41b8494d810e022c042894d10e2157c2b2958d13aa283c4d98a572ac21f1c3d08977a826126a4a6c94d12ee021c045956d0e4e1c8c39587a12806297450785470cde1b0252ec08b010a15744d9957d0936504c52b494d94ba56144a6959187221b4aac7d44b2af9560e3e4958310215636043808b0abe15944ea8a0f13665584abe958b8f421f1aac4c31f0ccd561652e8087011256141b79587870a1b4aac2c7710d82560e34889d4ab030cbc1b8557f84520acaabec08b010a55baabdc68f102155e604580892ac555de40c87f294bb1a8c52e868d2aeb1a54ab9c827282155c618c83baaadf136c24d556d810e02140f981a0aad7526cab4c7c52acf2064a085565899613f407355638b6a18aaab0c50f0a8d557e3d08726aabb01a43c7947128a21c3c0078266aab7022c25f87d4aab3023408080e6a39f0f342258428a2f301640565141a282071c8bc5141a28244fc0e791cea28307340e481d1228145e60e581c922f1555e1e4843f2aab106caa4d4bf00f1080e26881d32a92154c1018584aaa7076408794c8a7bf019c293882127be0552aa8c04101ea111403c554f8b8618baaa6d54d1f0603ac82f554d81e603b4794554b809a02b2aa4c5532711551e32985e90c951d5e15e82190ead55160da8208aa771ffc0d9953aa9c70edca7b45cb8b96538aaa1c53b0b095506265858a8fff0ee43ff81b300aa0b4ca91553f85f20caa3a1c2e90e8554f61ec83d70d15516604482eb28b1514ea298266aa7716ac1065539a9561022a9bc4c908551d0e10f8367053a1d0c39b9446aa6b514c13255338cfe1ae2a98c453010154be25b87d4a93b527404f552d8b7a1772a67c06f299d54ae0708208aa5307941cd5527871e039aa92c2f903ca532aa91c147029e047c1a855218b8618d2a8fc3c5083154763b9873caa3752ac206551984ce005420d551789a210c2a8ac2e30bd61954325551389a210baa88c5bd0c69543e197836aaa131324a84550d892e027aa85c4c9085154261e68428aa0f002420c53e785c617ac32a93e704cd54162938154a9631f54a5855038282091c01b55018ec60d0aa7fc3cd086153f62f38430a9f70d940b854f98df601e2a7bc21129eb158c10454f38bda53c61e2841aa9df132421854ed89ee19aaa75c563042153a6277866a8eaf0b843ab829aa9cf4f5c2ec54e5806204941a982629063500c2a0473f857e0b840448831000e1cfaa66c1910e6552de087820aa96b035c1cd54b38efa0ebaa55c3d307a21a2aa53c1cb0fa951be11d87310e8551b63e98592a8cf03bc02282c3106151960878500a8971e8c40853ed8a1e0f9c28c53c3886614da41ad46f08351cfe170873e90630214a32482f80d2512a416c08b29651b7603586dc8533022414c482985ca529a23ac08b08e9208e17794b684db01ac1364821897a519a40dc56527d9204e03994cc901b0214a5a480385d251b2400c05b278501e603280788bb31a3c2ec4171810e05c2132c06904c9028604280a08537022414d4173810e05ca0bbc08702ed106e035841a813b021404e4471811611c220cc06b0831107e035841e883b01ac20e4175810e05d2134c06904d109ae034826a82ab019c0aa446f811611ba239c08b08e5027e042809e8ff7136c24c43458d260d121a3c693068d147e348851e8a3b1a4428e451b8d22146a14ec08905391ace34686b28a331a4428c45d58d1e17522ebc68f0bad1ef640d87bc8e33206c38c47dd90361f723cfc8290f3d1d2e414874a8dc3204c37047e990261fa2398c8130e611f5641094aa8db7208436d479390421fea3bfc8210f251df63bf877c8ee31dfc3b847678efe1d9a3a9c77f0ea51cae3bf872a8e371dfc38d47d38faa1f4a3e4c7d50f911efe3ea87be8f6f1f543db47a38faa1e8a394c7d50e511fd640687f48f4320343d047df901a1f7a374c8350dd11fbe41a87ee8ee71dcc40147ed8ee61fb23d6c7730f591e163b987848f971f2c40047eb8f961faa36fc8230dbd1cbe411872e8d8320c43604811905e1b02407c82d0d8119f6408867c8dd3203c33e40178dd2005a370c6e1002d1b7e36f80168db71b6c00b544780d2511a9f2c69327c914260488508a7f302449fc53f18b464fc29d4c10b27514ef608793bc890b024c24240b3811a02ca057c08d015d121e04984868917024c245427580e209d215cc09105710ac604882b08567024415942b581220ad29cdc09127350ade04882b6885701cc215408180da0202056c08d015902ae04680aa81630234058415980de05629c4c08f2711062e047818a8313023c0c4418d811e0632216c073085910be039842ea7a70f549e953c580a64f129c0c07127011cfe39f829aa8ab01bca2a54e38b9200daa70c11b02b701bc0ad474f901a1d3aa6fd4df032a064c80d54dfa0be065c874415d80de07540ae53c98b4a4f22a6ec1d90b46082aa6dc67f0c6910c60398430a9b3113c28354d78b4607642c554d5a7c6162a3cdc7730f351cee04280ef0586011404e46e5802e1b9439d54d38066103aa68c08f03be532aa67c1d501cd4eb602993ac8a7f)) (q (ReplayFast.packedGroup 6 0x19d4b4556d187d218442ea56cf83ae5872b00c56d2c0219dc3398625289a1b1ab00c56d2c025b22b66c5bb0bb95b2e3d187e0abc7177c2ee805f2bc5127e04d880f0f42127ab64c56d0a81512ea2587faad8f18e42dc8624ad8b0fec2018036ad870694a07851ca9a70074a6956c180b202caa90c09301225482b5fc3bb06061972404c7dd101159d6b3a88b2ad630234048825d05b559d604680910632093c16b54db849e0d62a29d45300f122ce45988eaa05f024c04894daa05704dca0d4ef58d4e1b4a48cc5b30d1e4e72489c913205e12448154913892612548c0490d8d461ae2484c6a50d71240e06c80d50126023c34086a30b161562459d6b12ce2024c047892b1232244c77a890d12061a4440887b7121259d4a0d8569025a15642af868910960d4c09e88b2aceb1a4440887b7011a023c286904303d2146c09681bb1096064cb3a56bd8d26410ea1385949deb3bd4821884aad3b1bbca0d5043922624242b589030a1e1a442b288fd0d72024c048867f0c6a4e8c48f4ef582da244c29d80d901aa023c2c28909293615ac3e48ef510212466b4e8563109605b44438093011a00bc00d8091011e240c2b088fd013640ec14b891f2a2224642079042ad774e3436456b987da1752821c3ed20855ade3db85188cfb1edc33e56b588d64dfab59c5850dad5ac63469415102e504434d8908ad5f19ccb56d4112cba205ab55c2570bbd5aa687190d1032a404ab53c68d2ae55a9609695a68ecb175c3ef876493e74e2c4f956a384a60b5ab49c08d01220c7c16c567191d60d84495835b0d1a22ccb499670ad43193c3e58710ad3f1a34360569d8ab62432b4dd0a10582493a0d1c1a30d815a662da85d6a1bf0a5c867c091219e5a640ca819721bd5a66867808d0122403c0c99054ab4f1a3440894210f6e569ab4bc46b0a815a56287851aad2704ec481485d90ba04dc09a88c690bb211409d885cad2300ac00d8146ad1f16d414b846b0c555a36287813b2d17146cb44c3452d0f1d9c3dc5685811a00ac00d808f029606eab41c7f50ed9202e405880ead03203c3ef85d4a19f0234048808f207646640cc90ceacff1fd4313567d92620e2447855578976555ab3dc6f50c4d197e40786f10cbd599604980910c65439612782daa1a7434cb3290e5032e4162869d0d3233959e62879677a73e150ab3ac08d011e466c81f819921a159ce14283c0ace30cbc9ea566f8ada150ab36c02b01aa0562b35c50f2bd159a63778518accf1a3435750d3a1a6066482056658326065480a5663832e4182b30c56d1289597e02c80aeacbb1a4ca0a565b8c8650f2b2cc29706d720943b4836a845f08bc118868aacaf1a2c1188380acab4dfcb29c56b2ca31f0c3e78594ac9f02241708710ac9b0444282564b85de0744387564981de03e478d56478922125c84c564582060b3c057418983ba0ddc0c456438d3a1b22b20c10d03ae039ab1fc10d03b2039ab1ec5ad0a610b3617a82cd2c7708a4158563980a20202b1bc6110c1a36c2b1ac6070c16180c6d55633a6ea4a242f79356ac63143c2a1562f8b6a1762b16d61d01ce023c1c0562b8926124480b5629860e4e9a3f9d40d0fe5589e2d985b91965589608781012039552625a843d2a921072b11c6230ead11be29e846e8e931dcc3a4562180b6052a383c7210e0e027ab0fc1c7023205c2a56d4ad09c11936311864cac3b024417e80e6ac3718c49f54115822a04648035619824e4e3ab0bc6df0df1585602f8036ac2708641609498ac230b8410c82bd0535583e26185e90835518ea31830cac1b195c187560b83b6048c0ac55ed899a57b2b04c1dd06ee0bf41cd560786ee4fe2b02c6272c070e1414a837aac031f2441e87c70fea18ec31286710d8d57fe08180aeabfb4ff43bc55fb852e18ec95455f9836a0ef2afbc4910b25565e3d78a63a71a1b1a529c5b30bad275628689d4948b15c4a458a2d8b2a283e3e9883c93ab522c28d940d1071253618c83c091af05947ed487186c21afa0a7c24f06a105260a7801d02911fde31d86c88ea31d4443887f68ea31d44438c7c92b2e1ca443848a187fe1772438c94d10e2021c04281f103411d464088751011602243368a53010a02243478693148a235c2de85df046a097416488a0929b25342b18a2c929b2754348808b010e2534531855f141e4e7cada55f58d262092af9c3890d821dc41b755f185fa0e8aaf7c1050a0957b61ea842a83471cac0d155eb8d2257a6377851a88231bbc28f4407880e008420855e7901e1bc433055e5820a02baaf1c3cf0811578635b867f0bbd577e34385e2abbb1a449cf55db8f8e1e8424e55d9a8961272376c6ed102e56b2aebc333070157563d887db0baa574e33b85188a9315dc2a455d187120dbaae7c25d06ad57361928664ab7f56fcae255cb84ae0d62ae4c80f0fea18aa1e8c6850bbe177402f83d10811571e1538380ab6756cc28d55c58c7618a2ae1c5bd0c5d570610283bcab7f1fbc3ce55bd8f6215c4addc7cf0b2556e61968344ab6f170401b55b58ada1512ad9c7b7103a5042ad8c0870116558428795af8f8a503428d43718cf60dc2529c62b14a556b634b9410ab570c941e055a9902e5042ad3c8190a3619cca0855a583f2166aad1c6710ba956862e085bf006d560e26d944b09352536ac1894c86430c4c190559f860e) (q (ReplayFast.packedGroup 6 0x5840148019081a102443797030d6a14d2437c07100da4a2c43785ed1f4a44747bb486f93a604dc437528b80da3ffc88e8f86a443057c111518b8446057c4ba843d086600a400c840901b603342b0856504165c9a8c4d4270b3545562d09542a09752643a3964e9eab06640c9904a9457088c0b0806d12ea088c219815f1f0a3d547f384351ffa16ac06f80db019a28aa7aac97508665d34ba591549e87088c0368f431eaa461e0b08fcc9eab3d0c037916e9e87088c09691ed00da25d4219806f230e3d5421c843d22d23d0cb8d518784460584910806d0446058409691ed0866461c7a1c0df019a3d0a8c3d70b1f953fb606f80cd095a5d2c2804f438b5a5cba4bacf43044625d40b0807300de46227a1c433044625d47f6911d1e8544d6161809c9e870584039806f1e8544a618383b0a23b037c06d80cd0b5a28ae515820aa1f744d4221844526a53fb61118fed025a5cc44ba4f43a30e111c8c548679e86219a7f6c97502ca088a7cfc15f1eb53d0e2c893c29e7b0664076809e94571594280497580da01cc7f9806d00e625d4111806f1eb6057c2d48f8092eb01b403982231f8e01b4039806f1eb610cc06d80cd1fe614dc0af928b1f01088e21980df019a01cc0368223223a3d0c894850112ea43ec79f49758866037c066850700e601c403692eb1e7a3e7c7f5975b0bda3dfc2fc8fed12ea28aa975c43301be0334280806d086e43ec7a4522180e601b47e2512984464474039806d243a44a47f0521da2563fac21a8ffea2533fc42208ff49f8b3f147e34f43a23a088c89480250032169c2b181471e853d66037806d1eb210d47af512b88765cea7a1c06d25d63d0a893cf59086e3d9288ed129243a169c90e8433223a111489380732e6e44aa90ed11d088a110c893807326a545f616180a0a23b449c1118073223a44d6ba29338a23b01cc1119127223a10cc06f80cd2e6a01cc1119127225201bc8be85ad2439449e21f843d0872088c9a09129226a16b421f84390446449c0b19220a26b10fc21c822300de449489a8163230544d6bad9220a24f01bc8c14223ae7e43ec89382232e8610fc2559134ae8701b42558f42a24f088c036843d08763d22111c07300da5d54ba1912704463cfabacc21704c95d0e2199742aeab44a42d3843322ab037c066972ea2671ee43b38346a25310cc0148025003244cc2b085630812051c8945133a26610cc06f80cd0a0212ac8aa912980e601b47a291290872448a8aac4332e6e44ce03991332eb25d6cba6975522aa4d42badc0db019a06d41055759804a00642b18146a26701ccbac9129087a44cabacc06d1e895d36039806d2ea25d32babc439087e4d12baac07300da3fcaba9c2e92c255d4621f843d26cd1e2e174878aae9f29bc183897eae9b4fa4800574b805200642b08408ae933fcc7f3843720015d1e1cd8fd69ff33fe424a8f2aae8b111c99e57438052006487d84089f8b3f4421b8fc4ae834cec2229356ae7f10cc014801908115cf69a8844726ad088e223912a8443088c11086e892eb01cc03885e90bf207e4ae68974ae7710dc7f24feda00610dc7f657398b76177ab9bc0df019a5cd628090fb804a006487d57338f2a1cd2b97c4ab0a0117e62fe867f0bf1481e8b48163240d4ace222843925d94a66008841ea33f4a6415f92b2a0bb5cbc8cf819720b95cbe0cc819320894f0eb978447278610cc7d480730a6e4d5a90ec16324395cc6039806f229a0584873447b88f618bab97c073278601b47f984331f5214ba9e1cfa900da10ec21e93c320015c263539708ae5b1a5cab9572b904e1acab87c15f0b295c2e039806d1f8e10ec7e85555802a001caaa4fa9ae163ea4b87572980e601bc0368f6508763d6ab93c07300da3e1c21d8f80ae4b157c2c257218b661752975c07325d610f4221911ca5d701cc0368f3f086a3cf28f6c06f00da5c827d4c3610d721a94b9292eb1f525c9c48d515b8276147a8aac07300de10f48c4816324493e4e8aa8f9302c647927d3c07100de01b47d3915b02c647b2b92c0df01b65c92b93c5ed26095c96351858aae435c7cb908f3b00de01b4b91c15f1ea95c86037971f00da3deab8fd71f02c60594860571fa1c605848a4415584ce1c5c0aa486f8aca21bab8ecf5f02be3d0ab8dc16122d95c660b1920ea5170d84108515d9f9e45c40b09112a1f715940a34fa981b60334038806f00da009400c8fa922ba05840b1926f21f647bc0a5835d042149fe9ac928b24fe17a49465359ae324d642f5935aae3317b42f79376ae2f298c3e652eb80e64baab8ad46d10795c4e1d697118efa20fab87c90f2e1b07e4476570b91fe1a44821890ea18b058c0b290c4ae1301cc03885fcae0f15941054961939607e44b0516ba2d63f1c0b19208abbf0974aef8350ae0b45b47e5816324155c0e03980712e0316ec2fd56ff8276506a1d9d40b0d460ecc35c56fd85c620ba36ec6dd04cd5bee10b96f985e2099ab7bc4df29f353e43d456f5809a03fc04056f381c6034c10856f18b8617d2b77c3cf0909154e2a9938eaddb14f40bb56eb838e04640aa56e980ce073c38856e787ba1a2ab72c05d081d5b8e34d8c90adc31fd43e356df902e1f6c2ea56dd8f820682b61c09b2d855b6e35186b6adb31a9c36856d78d321ab2a77c46329de119ab6ac3eb2da716d42ea568b8ce6) (ReplayFast.packedGroup 6 0xfb428f87b50f42126426a974aad7b376c6f696bd1c0d3ab6bc28d491cda3b3c7568b032d7b07cc2b896bcaf0b0a54bc28ab0a84b15c4a1255b39d9a39b4ad98b02ad171a4cb459572975b0a542af84692e82156c5d64c0987da4fda5d6c691175a302c54e8bb1184a60545f94bad8d225cec6048bacb02f14341f6966898135cec54c8c0917e2306cc0ac1f3302715c4821581187aa1334243580f98325cfc61154b3a96620fac06c5b528e9602e3488a5cab27566cac996de8f831f04ab058098bf21aa2c03c69b1d0160162bb8540b00707ccbe958018fba58babffc1f123115ff60f88abeaff7038c1d157f98ae2395abfbc60d0c1e36e2bfac6972d595fce346868f18312666111899893ef27dc2b88a6a91bf1a3434988deafe300c401982b901ca1232bf1c0e101c65f8abf7c1dd07415fb63e195baafd700c49c74e17a6fe385a278c4f101cd5fa60b59560aa1f00cc010814a89e713cc331475f8ebe543abf3d4072ac15be63db87e0adc35be4336866f0c565b842a356f9904a5724a0196f88bff1a9c2ff57d187ba5f42bf2c2f50cc95e2e118978aafc70ae401a848caf6b2f74bda8be4af431a5cab497a0afc30cb4be457df8c0e5b5abeec3ff2d995f6e1f085dc8247076c091818aafb30f84b66573d8ec21ec4b9e57d78cf6146aa02d37f280a506abeac10f0a0d5f4e2b59042afa30f3c2ee57858d265e12bddcee32f763a8abdad7b517d55f3e306972aaf9b205c35957cb8ca64622abbc60d2aee5b1abe4c16b06f95f1e09e8b08af8b16ecbd757c394ba0692be0c7b70a395efe2d986012d015ef6377851caf774e7cbd057b986325db2bdbc69d0c7e1b1abdacbe72c022f7abd5d7ab1c915ece13a828eaf6314c435f57af8d4a17d2bd6d1170cae443abd5c63f1c815ea69fe8346af4f18ec3218db0af4b18ec3218e42af4715b42b88e0eaf43143cb64579f8a3214a421a8592a43b1a8c3685191a3224872bcec50f2ac2501428c4e658aee3992bcdc0fd296156ce28695b2af33500c3e647c18f82566abcbc0e104215606ac0875f29195e5631c8e4699db0e24676579386320b72945d28b1b6d56ce09e95b2af231a44b4e578f827a569abc6c4f30cd55e2e11485deab671a6cad957898d2604f4af45787880a097c2f15785827a1b04ae487670cf20d12bc1d3fd06895e06346869117d15dfe31f9642aefb074c073577ba82a205ca48576594ba5d9245dc223117555deabb96d6aef31d8c1a3577784a61792bbac3eb2c5d5dce12985deaee3205c356576f8f621fc428c86770c555db612982dcaed7088c4c357698c1e5b52bb3c4dd23115d960f9819eaec71a6cab35761845a0bec15c575f8f6e506abaec44f0bf15d6e35186d4aeaf07cc6ab57558a1a59a2ba8c5310d6d5d360e9820eae970c74335574586360b72ba1c76b0d915d065f08be52e7f1a3cb9d573d8a3619ec1a2573b8b6a57220d1c691027a068ab9bc69b2ae55bde07b96f6aa070954a81545983925162a72c11b29c921be301886e9f4b03e47d2560d81fa5832b25c0692c95552607b9548a7bf073c9ef55478986551a39fc0ef0e7d4ce626a9338a2fb01148be512b887e44aab9ad7572e81580631d9600addb072cb7656378c0658daa86c0f12a19590617c96408a9314442a4429985d60a62414c0f9105111d625d847484db0bb4136482180d620821cfc68d073d3dfe0ef8f7e9e7b010c79e564981ea5922b98c60114a55cbe1ad95ca901b03ac406572986660dea094c1df02514e6e17d939aae4f4e4c164571b851219a2b85c5ef0db95be633b8546adbf021c0449580acc716e4ae4564f89a2473aabec4db0b25557eabe955f2ad958d604589f926fe2852aaac23905911bce379938aaa970fb4aec55438d721adc2fb85f509a2473c13c85e0a84f1a94a1953e98d0e17ea2ccc1e90b314f0e199837ca5eb041405846ddaaaa1b7294fd2f52612188c94f51a387da58ba24fc3ed093d3d567aa9663234537f652985d70b6a37f29dbc60f0c12184c7635339887a43ea975d28b1b6a18e46dd528b8c7e18ec6d752218b7617d28c8d19127d148768009191aea25cf28c5ce4507da38028c1c6010c1e18346d945539b5a58d46d341298252154a8c0c217226b0bbc1324a8781fe552a540ca7f150e0fb454051278b8e00da88ec3810749142611685088aaf04a42ab938e9fdb012c22085d307e53dfe26785550b11055e09181569ebf172423c862e9eb307841d14f43844e09d2515c2a705a925d617280fd0cb24eda437c6990b665b7c35648678bde5be2111c06f12ea21bc1118867087e464a433c06f00da3d82111c06f00da21bc4ba84330446219c7a7911d1efd219e219843f00de3d0c88e915084473d644378975044610e421e843f10ce01bc51584ab230528ae037919090cf10cc21f843d00de037c06685012321088e7ac886f12ea10cc06f80cd005200641118501081228aa111c22310de01bc0368fed1e2e06647ac89750aca219c7af84ab224d3fb6036886f00de25d47bf806d00de10cc7f691269f4b066489a4f598b4e01bc036886f1eb23dfeb948f5e9eb325d44378f4380de10f421f9190945701bc7ac8439087a4602437c22302c221bc515822312ea057c219806d243a135488e928b086e3dfa4e9c50f0a3121be8c5843314563d0c4ba82232442)))) (q (q (ReplayFast.packedGroup 6 0xec2c42c79f0eed620e0f998710349620611a85e0b0ff15c42c94d1f870a4e9a5adcb5b1a3e372c720830709b6181caf3587d846a61ee2dd85e0a82f505c1d854318ae250c2765c3cf0915298e412869d0c7e15c45314db79b6e18343098da89b6f3b2c3088db6b00f601cab958798d365ab2c3bc1a7031561d62b6947ab0e707cc2ca58718d262972ba5c4c72e955fe62b697f8a7ab1a4c9ea586f8d1e6112c36c5770ada39a2c35c38106fa0bf415957838d1a5e0ac34c68306f9619e1429248b0cb1a6434d8e7ab0c71a1c1bd58618b8209242ef5783ad5a508433a97828497170412585deb05f4f4c2fc47658eca0d1aa26c643305e5134b21585f97ba2fac5ef8be30ada6142c2ec3a306f5616e9bf8e18b0b305acc2bc38506fd61562888e18b0a74dfc5ed5851b05e5134c1c584f8d321a6c73a584dada65adeb5b87e0b097143cc24c50d1cbd611e1f6979cb08b4f5cb69584387da0fac6b358418276146aa09d4130b2517462e8939c97031a446128b81305a3b8ac1fc3ed169d60f60b58295070160ee41e98398c861a74363583387ce60c62878b4e9cc715dc731582d84724e12b45c13b2d1560ae2b58e72af7b0fb4bde582382d60dfac10c2b306f5607611c980cb0331b149d340998132606cc0c8488b037128c33157f58d061a1c2fa579fafa260642465563852a558abc7c7eb0f1d5b46c0e87e08ec71a443b156cb8ae21b1a04cc55d013159a6193866aaba7505440b96d6ab6f17942ef84052b6d50a61c294289503135454055b3864a0eea3f4c7e90e1d531e0fc918898331f4c3df87b70d3e14342b8979e96bf1a1c9f94b4f8d2259a256fc69115be204259cc32529d12c9e19380e695032a041d84aef812a069256fc7b72dfd2b6e0b5819e95b31ee438d816895570c9ca6346b389de198a04cc6b33036026455595b318761a4c36b838530424e9a555d81b01322e4254ec68f0c061aba04cc09908d2157c558982d15552a6624e96cb0bb1026657786b3013256cc234978f0d221b04408872b0f462a64c1686d10d4631c254cc13d18d62ce404d81a5093a0f9c62181f3196e315c6528a898d4625de29686b6813311a459396d906ca11a404c8977305a487460c4977a43a2f5a04cc691282a205c4bb8099173125de5e896d7179d1ace2af86b3155a606c57786b312ee2d6c6e5809b17ca11a471c82390d261b0440887530f462a224bbd81b0d662bbc4bb4a7b80ae02ca4bbc469302229ec4bb869315321a4c234880f0fea60bc54e88110f461b043a98c7b04722b6404d8a8895b360446e498311b9d2a76c088b5d30622d624bbcb21178e2f8404d868f10221e8c4bb4a7b8d1a29ecbfa8a9990221e8c36087531ba22d7c71f809b04722a2624d982305952a06181866894f71a345908bc717d62f8404d85b5289e2044a1086430f461f745f1849d09365b441f084d5176e19a42fc827f08c11ace2af8aef169e29ec3598adb15122a04c0d8b02950308e41f6869114ff2044a1087b70fba574c2ec46b3b0362bbc2af8b4f14f61acc53f869108d22a04a378ab09503203c3fa981108d22b7456f9819305e121c56c83dd2f5d29fe348846914fe2a04c1546b38abe1aca53dc691302211a45518a7b153a2a64be88487098e60ccc1a8a9a953311a454c8a9cb06f1a0ca194a9995262a64a37c3ed0d222044a10973b0f461f7424e82c123452d3ec0d8aef28de60dc09e869108d22d3c637809b2dce20443db941b1cd95b9e348954a96c70f6cb734b4f8d222d3c5b983ed10221edc28e850d16c560de234981b164d60d640787f5305d60ceb9c97278bf209dc33455b9846a5ce2a37d46f2e4e04f434886c10ece153cadc8380b05b1a44c165831af5e198c1ee8eaca8df51bcc0dd7d1303560be2dc86430c4951beb93981108d2153c1c086830d0e1a445cc946f305b0fb4c15c8110f46504c24c58298d72609e13e866481331a4404c973ab02b13dc331546f8d222f642fa981481330fb434888112842513c3d187dd05da12748d1809b01320864a379612b04b1cc411d58238606304abf2c23923455c9e5779819090e00d4bf282b2abb3026cb934b278d222c9c60a8bd307da026caec582186061992b6bc6032dad2bbe2ae855f15de60823b1c8110ec60d143db867b0a39608618e82d505b219ac128981f820a02b2359c6910d822044a0a95730ece1edc40b86730d2e1acc9c385190ba62c1ac0ec7b70a3d60565e78bd10c86513a577c55d15de0c741519741090e00a401983dd302a578ac0dc4873033131c3315817870a0eb2c0ac0932d8a17742f283dd04be00dac07c23506855f1e1499785950e0b72ba5d7d1090d436e86d90ef032a4092ba0c4c70ccd5af652e819eab670e4436a854f27df1a0c9f74aef975a2bba756c4c7090d307604a82dc982713543354bad863e1992577c2950aba157c2348aef243a5b646098c1d2e7e31fcb9f8bad07da3314b6c973f2d1621bcbe34c1dadb2304c60e95b31c71307634996631961304eba0980f0d22304cb9f8bd3183a0fb44374c13982a598c6094bad9c0a5e3c56d4aef975a0a542ae981108d22bbc756973f18fd3ab63498e3f1c72384cb31869f1c6e57242d897af2d5a38f2577cbad0aba157c234855b0d260a54756973f15de04f4b5e969d1a4d2bbe577981715b55af6b9f813d2d7a) (ReplayFast.packedGroup 6 0x63d4c079904b1731a4ca10940d046e31faa80d8df17ae616cbf6950102f2370cc83813f0b0a5d6c1c298b9321b3464c85cadf1a4962e634998b8b20f14c4b6d58ed9ae263a626b94c69b8754040b5869310221f24a10940d0aca526c2a282371b851516235854531c715a490e58dfb1be388c56f8e5ab1bf5fb4349942110225404a0687c902d6526cc65c2371c29616e2af985ab18b0f9c5a74dc9b0ae15b4b37846b30723722c2dcbd70aca616c35297032d9a5ce435c805f31020fecc62989d3185620602f85bb08120f3413c85fab0b71594c2d97ed0d262044a8087c902d6620465198bfa9363784c808e1ab1031a4c40887c9282a20dcc408c9b190e15c4c1c588b87ce4fdc73058898d061ae2c40d8572cde11ac631585bb0b65fb2c07c5df065a603ac3ec6a52ea127de4fb8fa8b0b71a4c40895010f9205acc2d8ea529363a02c2dcc7f2cde3272c29cdd11c52391c728846b2d8d57c61c095f106f960ee3e4983ab09f0c1c32e57ed8aca1a4c2af950102d632a463c98a50a1e325abedd8372f155abe01a989caa0363d4349978b0bbe0cb411a95009a372b7c72a4c2385ea0dea5fbc391317d2f5e2af813296ab3b944ea8e828e3f133c24346e19ae62d546e38d1b1c621364309830731d904ce09997810dc23014b9b8bec8dc304cc3708be90aca2f5c60797810a1e308c5fb93a28dc3159409997810e3e1b845ce8a3d171e11acb578b9f09b6637ab57d6af0f8a1f0ca0687cf13a60f842ee867f0cc61b4426a97bb8ad2164ab57d56102d62d7cafbc3e1306128f65e3846b10221f24c29471f8aca04ccbc086e10e3e233c51e93878d0e3796bed9830947b15940999781119e28e640887c9320d233e5e3989f17d51c7eb968c248dc35cdc5f7456f919e234440887c931960f8e0b58170846f04ecb4a4171af162d7c19c833b2d8904fe27586628267159411b8ca10ade143c34988110f6e60c428d8133027e33140b886930a1e62d20b8c3e10a1e1a4ca1093fd10221f240c883651bde28f451c8b6f31e60f8c9d1816b039662240b8832d06861b8438f48f9b06220443e98ebd1dc63814bdd856d2bed15be34988110f9238cc7258dcf08d6616a11bc2372d5a1a6c64343f3ac0a379211bc5650ade5abc287869308662044a1098310f6e1f249fe881907c2146c099813f046e0fcc0b598f531120cb4c4543f38a1e4e44a08938730fa613a11bc3e10b9e2cbc11b816b31ea62049c3423791f223ecab083c707e61e0436d8237270d5f663e1966ead9315a436a5605acb6190c2dc9604ad5f31e46318c7f08d656ee34988110f924dfc63a542da936385262dc1f9076115be2b78565172e316c5ca8b8f171a143cc7188f2a7db143c1f384d711e6274c23587b131d256ea62dc56f17212cb62b697ed2d9115be2b2856e91ef143c23588f387ce135c28c84990f471e843da456f83221e8c9f6856f194231c4c1883e718bd15bea16856f0d26314c40883e70f6e5abc28c456fa85a143c3498365282a60c440886c1102e0fbc1f383e30f6e1f243b388f711e6316c596851b27224e8c099856f02e21c7c9c386e1846e1b82a16cc670d265054c188817189a0f84a1696cd18d91e8e63c8c8318c631dc3499415102e20443d18c7f189e11ac26b942d09325f6463e59098882164a9f6c69310221edc6348c5527da325ac83d907306205ac1f09889b1ea6222c83d66f2ac22f642358c24b1e737bcc798e9127223af2c82d8f527e661ac00f803508121782c81d66f2ac238342358ee2b203143c9c858fd803e00d42044e939d2663f4c18566f8a1e59bac7fc2590bc963f66f883e71b4963ee2e085bf318563e66f383e71b2963de1fe85e2b1eb1a1c2e0986ab1e73a442878e32b1e314345a7589d8062145cc4e58efb1820dea154c02704660aa407358cfb19e630ac76c6611c6163ae047802d30d5619634b9864b1d330942b68c00af1761acbc58380b1cf1a34c4f58e58722502ac4bd89731c711ac5ce58e1a93615acbf658df973a2e54c588b92b1bb1224c6dc4cf2439636612b8356b1af16e431c8626b1ab1a6c5c957998b265e642a24bf78ad62fdac69d8d1180e15ac5fc58d18ae215b45f656b58ad62f225eacbf517aa300cb5a8c20b19f037415958cd877a0a0c1df58cb97f62f349c88c0aae571a34b9553638ada190c2359362b1930df41bf80913181631e047809106fd631606580d504225a12c61d8c1006e05ecc3558c186720cec01b58bf86fa1a0cac853efa7de629ac5ec39107795d3eba788a8b1772094a01949b0a8e342c2358d26b17350543bb87b2b16f0e1436a58b59942324c6388cc5316715ac9d158b188d6625ac57c307075962b617a82b2b1571a6c64458a981ca1612c53c3910da9629664b8c6931472094a019390b1430f3c243589f88d6615ac4ec3390b821a2ac4dc46b2c016266412940326fe11ac63958978ad65fb49bf589589b6135c6cb546d902215c4a3658938b72190cb029642b12320cc36358238ce60e143138543052a608ac47c32d068562269f985e0a73318ec23593993112189414a83850cee0dfc0b5939096bf17745af85e48a9315247085857904a500c40787f50ada56d4b64816b0cee19cc315947b052a615ac46c27b0bf1622ec0785e2b00b1444c0257a9af521d32c44c63b0c4a19c436458878eee)) (q (ReplayFast.packedGroup 6 0xf441f983e311f2302c5188d6091f315941f189f71c961a4447c8ea293ef0f441f989f71802284c6b049f787a20fcc50e89f71ac230945f288db17e605c40b597d90add28761f98dcb17a6308426d989717e50f8e1f183d114ee04cc50e8d6094ef0fcc6e58b94947750542b7c7cf28250f8e2b283e307a215bc0998a3b1ac115be1e883f31b962f7c348850f0add28e6199835d06a20d4c467c1af27e50f8e2b283d1119e28e453c8a771ca61a44412940307c6640a51cc3f31472372c5f54a3987e61a442878dcb17b2634c9d148cf87a2233c0998a3913c6358251cc8cf026615b41e886910a1e35849d189bc919f15b41f98dcb14722f1c5df88cf08d65e7c2c18f0e94734e1c3488a389b970ccc6bf4d61866663ac5e898fb02e217746b085de9b43133c2444d7f86be56626b0c17b293d348e1f0854984ae17821e8c3d102660ccca1c85489a07131c24449998d1a5dea2a4c5650a9120e62b686972ace1f1441c966f274a05ac1c293c28a930f4409983331332340c7198e2f1c6a38746e3868d08d62094a01990502d61522681c99907a23a4c6918d031bda60cc6d04d238d225cb47484d0387a204cc19989991a061a44c82816b1a465cb46f74d2388d60f9cbce4d038d2235844129905280605acc804bbba7e60d424ccc3d102660cccc82816b1332340c6828bbb0ada372c6bc8e4b09ae1a34a1b4d059c4e34646e2868d31d9340e6e88e531afe348c26b868d298d2eee5dd8d030dda373a681c56d08d6135cbcc4bbb9ab6639c6be499987a204cc199990502d6340c4cc8de71b2a63e475284d71776396a4ccc50f13321ebca01966f1a0926661998bd131d614641f085dd133263ea681c6911a0637546f58d3b31d2366a6eacd0307a21a446ea972d1bd137561e88d031baa0f9c26b8bbb190d3756348972d1b31340e1e8813306662f44c82816b31d637546819833137e63ec6f24dd58a1e15b4b3787c50f921f0c40c940d107a1f3cc1c8dd5306614642c983e108825b34a488e009bab31342b6846b1baa16ecaf185830a5e4d826ead7a11b65341670398331a071a446828d6c98331a449cf966e977f2f1c5ee8be508d65ed2405c30710150f462b283d08cbf0c1c32f43d187a20fcc5df8bcd1b8e37c46f183330d22143cc828dd5104a05ac2bb94030a852efe1e88bbf183237446e28d090ada160c29881f91e22410a60cc3d10d22340c6f58d5f102230646e94d0387a20fcc5c78bbf07a2340c3488333320a160c298816b1c2a3454730cde11c5315ac5964e158ada59bc9b887c50f8650343e7990913a5340e3488d031ada2f062b68b2da82a1f3c479c1f90b290f461f988f30b0614c41e88b2d1c2238bc71a8e1d0aee144478893a2965b2f046c78e8d07ce2cb25e0c6910a1e63146d08da51b0615dc9d143d1891e0fcc4798333320a05ec0b598eb178238a41e884d71cc263842358e149cc35e64c7097a31c350f462478d791afe261c235856d30a235dc35283d09c53123c1f988f3066664140b58bc10d223416c078bc5904a500cc804bc187e62efc4798333178234647118d711c5207e426b859b0f9e1f343f8938d312661f47104bc1977e2f045e24bd1828609841ab4bc58d22366c68281f9208615c46c04bc18d220fcc5df88f307ce135c59694c71a690f460d783d106ae1a2c2df824c977756f49fb4b2d8d220cccc75882510222d3c3f787b70a16143428f812d06ae098411198fb0d161a9472c96051cc123ce4798bbb17be60cc5fd48f3978a123c4798be5176e2fac23588cf09ae19bc59648f3a7da23cc5e04bc5980e2f745dc8691102230645f64bbf87e61594a168bbf17762f345ef8bfb07ce302c235979d02d65f6a5dfcbbf17b22f2c2b68bd3178e5f6c6e4816b17a260ecb374bbfa83e2efc9f68be508d63724c2f4bbf978a2f042b6846b30a237245df541f980e2f745dc83e709ae2fb4c68941f27ed50b61ae97b091e711ac348850f30ae23cc5e243f38abe0fca6e1c01f0062052a1f9c33f17ae370ca1a83f29d430f9c26b8c6fa83e274a1f9c3f3067e2f5c6e197ed18de5f6c3498825280605ac750942d1c453a860b58693104a500c750949b2cde3a02750c693282a1f3c75295011d42396c26d987eb01f2094a01966f306636ea637c3f3067e2f5c6e197ed0d262094a10938d28061fbca068c6f301e63d4a19836110e21a0c9f9986b070217841168459051d603e2b2816b301e60dc23595b5317d60de7148e0f0ae250ccc1c86a51c41603e0b599012dfe60dc73054138ae2504a637c565301e0cfc5eb8dc318de54060d5939986c256aa637c16b0d260cfc5eb8dc30aca0fcc41287ef28064e34bf68c6f2a02614c9cc8c76b0a7509cc294c6f8d2650543e7882528065084c80989518de61fc3499421104a500cc808c6f0fde4e34c1bd4330d061a94c498e5898df5034c458d9a87e70cfc5eb8dc32fda50d42b283f318dd5c0e2b897b687e71594bed808f02d605ec1f996cd2e723724352805f07f65c0cc4e80369b931a94b66973931021ae21f9c693104a1fbc6e48deb306e0fca6e4c69310221f24a0a88371b9231cac2dc63b2f295406728989f1c49370e2af8bd730b65fb4a808dc3321a1a4ca10940d282a1ddcc5c813b2fae4f52c6fc3852eb562e662d8e25060e2d4a6e1cdc33171603e34986c10ece) (q (ReplayFast.packedGroup 6 0x122c1ed83dd0d161a946584bab805226b42af8565137e160c5a08c9917822d166fd8ecf1ce611ac2b581f917ad2d066a48d4f1a1e34c423597f9313e3c3cc2893b509160f74bd78d46937f15944d6855f17562d0434789bf168a627c647868f104a500ca0a883729162e949bf949b070a142429f816b0b6216cc1be8cbb0d0617da5a2c68f104a500c663846b26fe32524dfc9bf168a15b43478b2c8a7f2094a019415106e1a7ca45949b177e14fa5a2c68f1cc126fe34789bf178a2ec4c4f8b4497631a3cc4f94150d8220945d88d27106e1d9ca0182392916526c1c2816b311e0df25e2c56d0d1e344468585b50d3e1444a3d98bb273a2efe1c297e096832eac2b289ad0abe2d04651868f177d2d063478ba91a1a34d45a08239101e1f7c8d18d18975715944d68bab17aa2f125efc46b28dd2f563478bc117a92f5eb28937e97ab1a3c730868f03f25f4c7408b6908d651bc70d4bd3825a08d41ab4bc597561a3c4d6855f19462efe5968bbb8ae2321a5d5cc47175615941998c3913d230ea5d5c55f187d2e96a4d9859291526fe68a8d2d1a7626fc6aa4b7389b646225afc68f282a209441b94030fde15b42da863b0d9a608c3634b5b827650849ea940d2fad2d4e09d9778969b0d7c35d4b25990e1a7c363863b19392c8e34f863b16435c5c2ca4b1f8ada15c472e4a818d3e322a53bc68f282929aeb7a828c8c4f16d43134a6184725ea41644a41acae61aa503d41520861ddc503471b8e361f5a51ec691286d28c640785b52cfd0d16afe834494474e7ca4d4a1d86560a324d6c565135913c6267858489cb13942784a13a82a1ddc0fc9043140f15a4aca975a93ef04b428f49e988d60fb44e9979d0f6a05ac3fa9563070126b6c7289ac93b32dcc1838d48935b27644d6855f18ed27664d689bd0052157c34889d91022319c3db89e915be395a4f4c3ed22b527665fe8bed1796272e1f698f0935b26f401489ad18fe318c23595bb17c22f6c34789bf8a2262ca4d6c691137e26b44e5983110220fb43db96ff1cd9272e4e28c14935b26fc28786910a761a8c4d6816b0a2e0cb4b46983107da62cc5f849c587da60c24dfc50f0d2226fc40887b70a3607e409d96b5208526fe6858adf174926f61af890c935b1a445e24517b0d60e0401885169343500c3ec497f8cd60a1423048c3aa7a10c228bc0350a2e08ba45fc68f30191516a01854490731a449eb91a2902b0fb4c2647fb86660d745dd47a382765a22014c55f0051197e19993f30ff50fce40a94108053159401441718a1a3492099c69b2ad500a6014865f17ae639432f83f30266302c5fd8bcd10722f7a099c65f07e604cc5e98be518022ec4c1887a309220f8a099c65f17ae00a409996db2f3e0fcc45f8bdd11862e9c4638bc708d628f40fc8ef90cc6043c0d5948102e225860718500917f1a4445f8ba9282a1ddca6381f9150122fe41c88c1117e60c41f085dd31fe63ea41cc46b0f471a44c18882507c2500cbf48b5e8cbf0cccbc581af31b10f5e1c8972910720aca099c02907e604cc5eb83d718162fec5e68bdf181a143c34898e5164a2eac18387a287af63941eb8bd317ca308426d8691282a1f3cbdd921c87af63741eb8bdd174e2c845e38be7060e11ac26d8a3d1e1a3c0cb26811101ca0caa1ebc6a30d220f5c5e58b2318062ea426d865f0c7248745ff88f98b76550a1ebc69107ae23e45d289a1163d23e628786910dc3638c9d143d78d222094a018bd482670ccca1c83d719520f5c099868d06662f44c75802911f2272c70e8dc71c6263ec2359415104a201c3f782570dc25b1c1ab8e2d0282178435396c507f662721ebc33328720f5a41cc0e52d650f5e099868d06662f44c75802912c2330c41c89d931f62d6c35385f70bea1a2c13883d692c304cc355868d06662f44c75802912fe258441c89c516a6371468c8d0531f6136c32f86391c421a9c12b85f706ae178413881412d8925864bf81330d1a23e44b08b4d1a12268618394150eee316a4b0c68d06662f44c75846b04ae30ec5988307282a512c3bb83e1076217844b098fa92ff327c099868d11f2373423588252806385a47cc13310730ccc12b87fbad4a0d5a099c02902661fec5fb839107a205ac75f8ebd1d2237bcc79846b0f8e1fd4b638ef51d6d1fee09983331afe3afc5b78e331a861a441839415104a1ddca0198f302d6605c9e147a3a82a4e8c3bb856931be0eb2099c333287204cc6e58de91c4e3a9c3d18d3887af0f5cc614133866604cca1c8dcb1dbe392c7028d530f47136c1f1c691298d04ce199943902650f461ae890c82670ccc09983d11afe2d721e8c13307a20ccc5e898eb1afe34846e789e3060e07e423598fb04ae17841f083b1310a1fea099c3d11b960ccc5e898eb07c626f409943e38d220ccc5e898eb08d6136ca63897f31f6095c1ab85e1025a0f84b4a87a30ff50f4619983d11afe393a1e8c33317a263ac6e58a6f026763ec69198308053159401483e30d5604cc19983d11ac25e2c4e58a41135a281c518816b0d2e55a4c8040298aca0f8c355813307a200a46b089d9142620e4535402987c61aac099833317a263ac1e88d612f16009c014816b319e5ca41c288f90dda288a47cc8f9137e27a423599012f3a1f141f095672d9a1a6453048f98ada20e49d289a1106e11ac3e195b487c7) (ReplayFast.packedGroup 6 0x37b61c483ae9bd754dc3344de797026124713475f852e1d7a6f2c24d1b963792688cd11189537960a083529bc70e246134ddfa576492c15e92a49baf034406783a09a033b8c14b8d009bab10ec2238fc69ba7177c34383508b83177c34385bf0b820d5c6e8c141006d372e19a8337006d371e3468b71b0ca55ca5b6cb6f0ada2daa5b4cb7116da15ac5b44d7fa6ea4cbc36293709ac3132c28043f38d2e0fca6aac6730a31348ebd18d228ed70e24365876b06dd311e6238643188934166828d429a9333ac67183e719c134ee6e083e71ca534c61c4974306dd30ae1c48c2a9a1b34443644d059a1a3412672c38919c934b696a92b707524832693cfc3220e05949024d239c2215dc70e4d11871230d2687cceb19de338c6788ea119c1343669c856d1a853396672857719cd047e08f81210d152f5634b8bd49a1704eca12475fa91a0e243af4d09842206ea683c5bd2ee534166898d391a423a846834cc787125dfa654c4d707ce4cfa64ec2a7191f16f43184c39871a549a612c057015d1d9611c87649843158c01441fd83fa069caf849a193424e4260bc0d1019e0e8a60ac3cd0859303614896390515302e3028ed8980f13dc2324c01b0ca1ab25ffc35b2b552ff617c83a2964f5b6477a8b27072e5592593d6d91dea15ec3348397164d1976a1096670fba19725fbc6970d363a120b8c50f02e12fce34797ce97570fb45d54bedad0e274a5f2cb871ab258a47724bd78d3e14ac3634bd58d3e324a5e9c35d07792f36b8886c8978b1a944bb4bc187d6183cc264bbf81a616325d8c8332efd2eae1f58d6a974b0fb41f58d5e9703143cc2a4b619d3a145e30086390a2d14fe1cb86d282671a34a0a88172e5a4e2c73940298a7e00a40998b3296bf1a34b9b46278d1e410a099c1330a7e189c199868f2e5a2d7a511c5c5224d27a60bf837c8a57523c2954839848e095401b46278a7e1bb429f81330a8a157c64286271702288c41c89e90aca2f62511cb6d1446301a5afcba314462cfa313cc850d1a601c3469421281a189c2b28c72968b0e8c17f85f88a7f15140148cb70a8a14fc656474b8e961dda516c3ed2da2468a29fc5450266157c3478ccd198a32842da98570a7e324a099ca2d026600a4599c68d28425d8c6454a2d826600a42a28cb694471a3cc1649bfa92a137a41cc68f270a5054c1885d32f991fee3e4957a8f875b6433295250cc5197633885d68c4f0fb441c8bd30a3d145e3479415104a603440387ef0cba0af431343d785c2412a099c133191204cc3fd868f2e6d04ce0998bf702f205fc1c88517137e0f5c3e19879191e1a3c599981d0c063bd464647c397ee05fc0b5839131aa288c5f6850f2b521f0c2a185690dad288eab58b94937f04cc5fb817f02d61514649868f10221f24a4d8ca08a2f04cc34789bf1446145a4dfc13317ee05e40bf83d787220cccb9483d7045237da28bcbf70a8a145c70c4133826626fc3fdc545195904ce3478a2d02664e1411c9737166504ce0998a2d31aa1fea516ca2d0abe15143478ca10a1e1594c5a4b41864e28e627d8668945b04cc2a28c8314471a3c5c8938504722cc228bc16b02fe288c71341338abe04cc2a285170aca26fc75e8e9116de2f7c6f749bfb1561fee34795728a2f157c09983330d1e38bc7088e1d0a2215943fd8dc68267157c2a285650266145a32fcea3107237a2099c3330d1e26fc516865f02d628e40998c8f13d23192516c68f145a07e4be98ddf13d239fa516ce5f139637a24dfc3331682197c0b58a2c8a2f157c347854518762d1428b816b137d145e19995750a2d2d1670c8e291c4d2d0669c8d5313d2344a592c4db298d28e6b9b8c86945b30fc0998c3c937f31dc5118c7493432684b17483187da0fac6b4462190621f622a2c5450c4200a46524805ad7620122a2c5450c4232a23fdc82508d6500c3fd45458c421a3c2af85650a8a32bc64b8825280631a4644846b300926b618397128ff7151cc1e973a8a8b157c31087fb02d615944de8b370d1e2094a1093fd0a8a08e41a1867b314915165fd854517991fee351855f0d1e188428b832d06662e5ca1093fd068608e459b4621805226fc6598029137e1fec2af89ad19722e6454086932ff228b4c2b9415313e20dc36386210a7e15946eb4a2d9cae2b7c70f49bf937e28e45a2855f145a1a3ca10940d193a632ca0a88370ada2d041c288252806526c5d2816b0122500417a83bf03d2410a516c68f0b6a2c942b28a2d313e615c29f8c64945b1a3c40787df145a2d8470797e51ba528b634f857114592c96347880f0fbe505441b85b5164a2d7cc2b853f19212c965928b611cba08e4a1397311cb12c962b88b25193d2d164d6855f0aca328c663868f3132325251cc9bf135a2d1451c855f31a615945ce868f282a20dc5d59839284e2ffa5d5c68f0b6a627cc2b853f17912d164d68a3917451fee4df89ad00520ccc1ae87fb06a605ac0bf81a7077a0e1464c8cb92ff22a0436588370f8658c4a4d8e12945b0d849cc832503d20eec1c28a2d0d9528e651c89be9683522c64749bf8abe00a42b289bf135a160c64c8b41168a5fe46358bab0d263054235989b1e1e026460b4babb13e32ca5a2cdfb1d9e39cc60d85110ad61a4c9d14b41805226b42af8565137e160c5a08c9906662d14bfc8c6b175632cc23598511e1e))))) (q (q (q (ReplayFast.packedGroup 6 0x502a295c50d0d3e522c2b8852a809b01347a246218a1e16d41f685d508d618828bec5c30c6140feab5919b207d16de161801500121cd4381872f22fa08fc2db83e52d0155ae0cc903eaad30b8c6a2c5ed1a8946e604480872371559e261970aa6cb0a5c668846b19ad4d3e1608495165d4d360758078a50b1324217528387d21752694c60d308933b66948ced1d0949f686c9283269a17bc9b250d9a1b249f42f49284a1b317b42f5934ea19b433480c5057a0ae403286ad01f21b2065487550cda1ce065486a5057a19a065486e503fa0ae064c81f519b832e466a44fc86d113e0b048675565869e0f028b2cfcd02c645ba7dfcfbf02c64592a65c5bd1c3a532aab1c22f0561550e26785552ddd549e0b190c8aa1b08bc9fc513f838644faa82c1110a0542ee1ae86be9e73033c071850299e3131cc50440b803a102a0f1c1e328d1059e0b38cf11e713cd685d81631e69540604480872075102e019840a8e7f188c39f4af98f0a1c22560caf903f22b02a64c10703aa0842a63c04f029553060838210a95f51a40ad80cf003a0202a4fc4cd07aa10c2a48c5eb2df61cf43f686169a8b557420d8b01802200544174ac9960235140f88ac8960307e40f78b00a8ef30e4b9494bd077551be25984e0a897017c131543986be095c8a4d88906a1451609b851e8cbb1834347865c95b32b6428f5143899e1212518c63f1461202640485d4a17f041c1054f4f8b8617da750d7410c5d28c6b9888e70fb60e1440396be91cf5dfca3b973091bf0c7c1df48af80be34ea3bcc4a52bdd1b1e3e788370b26194c3634775852a0b0475047198d1e28c2374c5ef0bd64bb22cbc2ad053e00a2292c0fd2981148603294ae882f042c03681e529910f2e1ea93eb2c36170c218434181220bec0734269856a0ac4118862e8443073ca82416782ca058c85f413989b6165a031c063120904be1c296c8817303d403c406380c615a47d488df1f525cdc4944063a872509403198a7115e239c3d188fe80c7243cb8688ed28de033406d821100e601b403185271f020584a2590e680c751bc06680db042201cc037914d0a4214940368f4f2292243c45791450d26088c03194910f661de43ba87190442059c09c812f017201e437b945b04ca09a40608417272102e6349806f044201b47a78073229a018c05c80b501ea09948a3873505061b7c8a183cb06821ba2a48d439284a62da8a2c07300e201bc8a2852723d551be7d48b5f125150e6a1c8b5f28dd523e11a828ea91b170cac6546fa8721bb4501544b804a00640a5543992524f9648793e51f515096a1294391f5224a2a1cd425121e50e450086a327c950e6a128929121e15c4351892ca84b5094457542d846a0a32a12c6952d5920d62618217106945c68b897191f9d507e111898aa82705b4a4d45298a1a14a2a00c43926814ffe111898b0ae2267a9f6c07100da0c9414853e5920a15c449653a382c2057c7c3539f865e1ba29ccc32d0dd14e46b0b8078a70f01cc03885f89f4b563415398628dcb085c37291808087010c7d2534785ce58328bec0ef22f94d0e34997f291f31a9447c48358bde20d443344118d2210423d1d6ff065e1e8a949c1372bd1495e02e93f5028d49060f79084a47f094cb9c523b809e020291cc7c31de9468e02e8408a30f1c74b0f514fa7fe4f92893c20720f5431e34688272fbd421628781370a36503ca15507b872a0e4c0734345868a37b2682c5bb2d551d7e3af82570aca34123afc5650ebd41a6b9a9748a0cf4bfc29392e89a13023c04680cb01aa3422825c3170cd13dee340868302553d8620298fe8ebf1d7c129831d0bca177c16e86870cfe0164a9c4f4581fe02ba788c2052b553c3e2f285df0b7e1022678c16502be3d4a3afc665064a3c442f282352d9a3c3c70885630abe1d7a47bc0d50b151d7e67888f730ca1d7a678ce0719e24e145d148f791ee5a9c3af4f118cca3c3c9fa8f11081200d42df83cd067a177ca9c8277301123deb5388f69e230c5cae6801f04b2014cb9c827506c60a3a787c5631c2200a2786d16f230e444272bd24b1cae495a781c0d12f2d3be602e814a9d9f075c0dd4ea58a0219a26f2c03702f66322130c2611bc938be19683529a935c7c7bd97231e75341671785bf0bbd2fb69cd982e96db023c04883808ebf381c6828d490ebe2fb41c48b6c9d43419c91f82bf247138a6714930e9d275fac1584e61a53a4adc15f90909a77024c69d4e5f8b123dfc72ec1e506f9396e72d9293210a0b049204e5b9cb60af4161907a9cb741a415f923a96530e24594436d87120db272bc6c524a538be2ef85e50d0e2f442044e29a6861b149a34e2185ea0ad270ec2f50c61386e16686309c330bd41584cf199e238624b0c0cf12c135266a48cea9c33394cc188eaa9c2f011ca864e1584520ada709c33306a538462de95e32b85383e0ee938e9a770f3c01b48f79ca623dc7614c0f981e43ac7a28163218d343e18f82dc99e334ec7064c0f981e3d840b2914e981f057c0b08f8491ef3b8c6e08e0d11ee3aaa5b6cb6d0ada343ca3d86750d3a596476b4b6d96a22dac5ae8b6d1c1d2fb67198def181e368c7488cf107ce2fb4a4643db87b61212677d86d1cbe15c4748475f980a2dac677875f1d45383e7508b4a977f033c5df4e078d265e026a4d84b1a922d3a680cd01170d) (ReplayFast.packedGroup 6 0x17b47d643d7a8ce024c048808f1fde3ecc7b88fa11eb60ba410f82bf038e0464452949907ae1d14236872102ed26d6046976d0f3126164438175072223c20bac91f110e035c06a8091011e0e8c88e81750d0650cc52f491f812e240ebe2892a910f24ac04b88872f8a23de48e817581ae00b413a96b50bda05d2443c92b110e227e47b890c910f227c48189310712221ca88808d0122247c14b907725220b0c91b8287252d221e3cd88869207631c47548f78196006c47b489f913e23c247bc2870102578422c85e4913f023404898c705b222ca3cdc08d01225a8a14ccf311f15025e04b829912551e6606b80d511660e6a3cbc68327d10a6614c80cb003602043cb835f0d721afc341845b0cd20a141a847978532006c06580810f2e1afc22d86628f2f0a64015828906c21e5ca63801b0196020406a808d011e06eca7694c08f2f0d8414082990036032c04084330ca20354104885d003600ac0a2884b011a023c8679057219a17b43c5861b0f1b1fb439e429981aa032c049808d0056006c048808f05321a8cb6d890d010250cc144828706be25dc22d845905ae5304a6384af0376217435ac78d0d6a23f23c6c08d011e06ec04990f3223e174c44f901a8d6b0234b1586b48eeb402c2e990168d6b024c04684af01221dd22fec55b12050a6606c80d505322614b63429981aa17f406b802d0d4a09d4817808f01221a0c88e83830d02024c2ac82990d7e59c41af86b50ac2247493e878d0f2e11ac506860114351e5e524860114cd1ad604780d50d4a023401594c1298e06ec42e891d0d6a29443008a748d6b249c046808f0376180431f90db10d90a660498681011e156406b802d0d4a09d404880d50d06447481780cb00361ad47c582992782020214cc299011a00ac00d8091005a15943cb828505b2098c0a383528f2f035c065808d01223e5c14545fd8d721adca1980d501960234015801b0122023c144828706be0a0416b80810bfa25dc22d84592982531c0dd885d123a024c04684af012249f43c6962b0eeb43d4880901d269e448214cc2990eea1e364d8860113751dd6049877514ea28dc533936314351dd63008a5114522924c4d8a0c853329645178a5514ca2844c4d89b4812f025c14c8f8e82eb035c016827501263e8c04881748533035c01682750126024414c8fa302eb05d47d685e90c6629523a3c093012218d214cc5ed123905d67cc86231f59025e06b80d50122023c3ba809702ea1a0c88e4175812e1dd406b80d50122023c2fa86872239025e3ba8f8f00d6024c04680830122023c495966d11ee3c8c8a0878d1e9a3c5c7a88f631eba14f4260809708ea3d9a04bc2eb0a7a0d9c3cc87970f361d1c39087132dda05d404b801305313c8eb6380d901aa26162ad858a8f1b2424b3688f70bce02340158091011e1e347978f751f6e0d9c17589850f12517c38e96132c3e3e540c88197279e3d1a4c2c0931ff60f2425d802f0036106c2198437081a3fa23c6c1cd0bce024c017801b0122023c26085270f1a3dcc7da836705d6261420f841d078a10cc2068fe2930b024c0488fb5011a3ca4260806b01061e24a38945f0e1e584c0778f9105063eea3c6c5e7011a023c41087890e3a1e344c28f1906ce0464b76478d90421e349ee85270122023cb758f68930b179c4109471098207340358083011e0bac7d8870f01de3dac13e85f891ef179c049808f1fb23dbc47b8f571f623f7247bc0931fb2023479186a5005e006c47b8bc50d6e10342d0912b1faa12bc24a898491ef036447b4fb182324f7a7cbc2db06553e2ec63957111651dd63ba8ef49e630244047837f2ce11dd6b5d8775121a29a404980911f623f243118fd29483024404795d68eeb1dd452083912ce12906b5d86a701ae03540468091011e0e6c798827904fa0b5cbd786850d0e2902386c8210e1a5bb2795c0d5011a3e2c790964901fa52047954f8b81de03c40768fbd29023de2798c6a70bf61a1c79848a7914e299c14b89549e63035c06a8091011e0e041cd4775ad7629a404680910bf209e413e82d711561dd479886231e3e3e2c1618fae9e633cc47e082c31f2d1dd6049808d01223ca43ba8fb4ad771a9cb784f8fad763e3ca9096bf14d15b1e06c80d50b195afe0488fb301263fbc3118ff69f1f1a9435c86a5284e0d7cb5f85e7011e3dc40488fb301ae035400d802d1f4217ec10f878b0d0e1cd4a2f96c71f1e098c15d838105325d1ab63c0911f66087c0478f71011a3c9c06b80d505825d4c14c83652e8d5afe0488fb3011a09f413c8fb905ae3e3c15e8886ad77247406b802d04ea5ad67fb85eb1f415ab601a803306795aaeb5282a331dd5a9601b81873191544604880932a215a361538a2b2d130b6c08180acad0f093c16a4bcd87122f346f6568187da5b4ab3fc2cf0e6559be0839638acaf0e44b4988b28cf319e41a15631ab1200a28bcc31d29d112b62569178ac5f16ccb40561b845222ba5e1cd7d178604f456b4aa195d204ec55056179c7a393c3008e449e8b198c7a28664ac1b0d6cad953ef83b2074c9f7542985aa50a4b94560588a610a2afec11f006d57be2e186a70bed575634793d6ab7b0e441dd55bbabaa5dc2ad4c055016555ee12e973891f323e490e556b86c60a2a72ec1df1cb9519e032806700d63d6a8cdc3a905ca519a7a2d21d2a4a)) (q (ReplayFast.packedGroup 6 0x417a420c865109e21b442c8877108216d423582972b9123460b681ef08d64682464c08d01224392463c19910aa1d1c04b80230056006c048814511aa2304301917d11b11d1649c829713710666a8888550e8e025c015801b028e230452096b10332219444c87e9219d066604b874710aa006c01581471182290406a809301220664427885910ee2104235829721fe47d40af815922c106665208097011a023c86781990e8a27744dc8951114a04dc04d816d200d1d1652087451309230646688451182236c235819890ab21543a38023118e2174ad3485590aa198a45cc53311792156011856109de22e426a868d11925ffc42a48c98046158427788b909aa025c355868d0c16184446497ff10d923262b0808d0056006c04781470a7222f46828872917b3d5486a48b98046263c3058611145e341451441998126023404794df0f3646840cc90468f37024c046808f29be435a3a3c09700460cfc00d802b0296023404781bb10ba5e0a04bc747012e008c5af89fe812f25a43a3879b11662344011860d0c26181c04b89d12d16008a04bc097132e26342dd85dd07c260c44c4409781aa032c04b84ed2e0d22ce01188dd0c1a184c30388d5117a5f7446c479b8e8e25a446881e90046024c046802b003622cc3cd88dd119a2304306860711aa2364a8885bb11b65dcc2358883117208140a288450136217480d48b991720c1c4da479b9166035406594f511660814495879b12d221723cdc01b005625a44598205028a2344a8880930122023c46490d121fa44343cd83b706fe441c1b38945127211ac4a8479b811a404c049910d012243f4a8891050f360afc4528899130b11ac597492b803600ac4b488b3040a05143a388d1012602340478985143626ec43d813511924344886901302da14f4249892b2226443cc63839127612616459820511a207a4011860d10da283409a987127aa50ac1968b6d129522ce0f480230d1a22cc4c2860d14522dcc4d849858e8e249a459c0d501960844459808d2f7122ce06a80cb0416024c04888b316da00a434386369167035406588b304211d1e06a80cb130a0844105969311665a4c5b680290d0e1d1a4dac68d282e22e20a6c01b005a05324c2c9852d2622ccc6383b70b5619aa4c2c0d5019653d24b4c0d501961c84a7b49418ce65a9a498d6e32d4d24ae011894b0c1a255247cca5d2855234606a80cb0abe156c105429981ae03541d2829891930ed479848b58056006c45a489d947e279c06a80cb0056006c4c0821103f2227445ac55f028d2276046808f037643ac09b887e8a8b29044594023804624aa1b4c0d5019602340478211037604b44f386912cd5053618e8262812f024c04683ff095d008e04b80d9005e10c404b80d9005e10a4a1388f1004624c42a280d50196084400d802b0296023404781bb10ba053444e832f11a221140f990cf06d2432a44ec8b512822b7c49e4545917225a44b287a31269053606a80cb04220234047801b0056052c0dd885d27aa2324bc888c680471a9449880d701aa0234048808f004654840a698c707020e8c343890d0bee09f413c82d6829b290406a80cb01260234015801b011e220c446889d0a8a2294107814d1082224c0f9813d219e43a435ac62321b5008e15d8931012e035c06a8023019600bc00d808f2a42151410798c90d6a0e8c22796da8d6b290435280d901ae03540118093011a00bc015801b0122023c1c098c90d0e0e8c2fb890d2db623e413c91cf028a217425786b49263025c06c802f125610a45e28430923b0c7433249038d1e513a475c6912c5117f60498091011e47d41b391a0860b00eca5f934c812f0c143908931012e01d42fe4721948259d22fec91d1256035c06a8a41073600b413a80d901260244047835f121a0a3c475824f12061ae481785fd0b1a49f439093830a7a1fa444c491d923a24c6182892b11e30d7c48448eb91e223ac498491f807618749a688f78fda1bfa182c097060a24aa425d20502c6459a182c84b060a23dc06a802b02b2032c00d808f028a082403a891f02c2059489d491f9e6a432a475c38911d5240e8e685ed23550c1618288f7ad0a212c47b4345865e0d1247bc0d5019653aa44fc43f21f50c1642580d501960824182484b81ae0354048808f28660a6434186a322390c1642e801b00560514049808d011e212c18294df113e23c406b808d005a07bc80480eb0076555c2f385ed04ea437244fc0d500560d840ac971e910f169c33547e9928a0a5c50b4745852e251423589388e431c842f585e924b91c8695585ed24bd05d62f68ff6812f025c481809702ea23dc14282890bbe19fc35c892a88db1a4c9d34175812e544406b80d50122023c4438385123e26d4520817508da0e4488e8683286629a44718a7914be1a4cb2d446d81ae03541d1889f12550f5e8cf908a860b417486641759256025c3cd8887123e26d40ba8391130a0d9406b802d04ea544406a8093010600ac048808f2db60564795846d11461c841828fb91f763ebc7b58f9b1ea612ec174821f038e20ba182d467012e54442e78093010602440478305057e0c1c1eb8f691f6a3d4430a81c709761fa2390c093011a020c048808f1e3e3ca47938f191e423c7478b821f0976071cb7e446d811a1c842368f270bda3c72390cfb90bda3e6a236c3d70bd2) (q (ReplayFast.packedGroup 6 0x5e3c30b429b85da0a6c3a4864a929f4f4c80c494ba01e5824803464981fa0bc421e9566882f128467843a38046408a0abc0b70bd61e2c39e87730746187c311901b02ae4faa1d1c3850caa17ac01182e32a2a192425c84c50d86407481081e51296001c10f900f05fa105c78a80790dfa1d6ca4183a2929719542f582e31dce099c39e87ed285e186a444c6550bd60b8c4448089010e003c807900727ce099c1bb82fd05761cf415a87730c3e192a444c2e300d220bc3889445042a087c3e582bb201e192cb0393f90c3e0dccc3547fd8bd61e3c4444157837a03140ab84d5128a589480481bf038a1ff24a2c4cd00e619542f582e32c3a403c10f878b27ce1cf4a2d82bd0ee61bdc805864b0c3e604425090172aa23c543d5c2872025055e062901d002240643d5894502ae40524a2c1d103921ff68108555200d1eae1ea84cd0caa4ed4246848f0c3e1384a8a87cb0f55055e0de8157200e071ca34900482af155481081cf02ae40123c7c003001e514a385c08b09661c2a3aec4b327a6406a2b9c15920090f26361858a83db5474133401187924d1c2f4843b05ce195c07e84b500d63b9c008841b0f1e51c43f587cb0f52185c30d95470c9e138c53b8825106e1fbcabc870f071615d49d240118cae0b9c07e85e9087612d4035801103da10743c794710fd61f2c3d4870f0c36193c271838b0aea51e20f6c0110cae0b9c07e85e9087612d40358ee703da1ea43fe870f09c6193c2b9869f071651ea0f6c0150012004432b82e701fa0f2418682bb0bd210ec25a806b1dce1bec39b807904ce3c54806827b20160af480785090c3e551c3b987930e261e9427181ed0ae6410a1e4c5e908760b9c32b80fd096a1d643aa875d28e21e4c3d6960f083a551c327852509c60f0c1e485710c3e123c80d871f204124e680882e701fa10f4ab3900d127224f613c90129273404481185e9087a195c07e900b007e01e4aa486fd0fd62d7c30d493589864092495d60b200d249e193866b02160a4a46ec8dd1fce10f499f48dd886a10e47fe48db960e38fc67b90851d35236618e968691ab40fcb54486f91aa32e4660886f1999235668888cd10de23466218389185d233662283891861231e5958b29167d23067a182929173344466648b3ac564482453c8a7225a125480e48a7892e124480d48a581ee53e444648a3878a583a44cd18b1d8d224e2bd86d0911b1244a37488985e21c2a441c14d05b521ee1f68dd88c9b0bb43264877830a4f0a439c6a51e9d21b61c081dd06f52196572813b15351d1e0a286630b3e1d1cba84861887e247a42ac13b026e2a8a427cb97166e08e465248458a1e56bc2a04841871230b23f4c10b24751e6e70e86648e8f132c9e8858b0aba25823a2c1090deb014c04046b5887a10d47f545fd88824d421d7d5e3080d06667d493ff121d0516b6d96651e8a487433185690b423ea204bc4db0b35008e011808d011e025c3a381990bfa54440a286b5075e233446e88db116a181c0dd88d9108a16ec8679773052e220a1d7c1450bfa066401183af116a1bd450d86072e7228421d7c5fd2d621ad41b295110332025c1d780228d6b051435a8a41128a157c42a884e8d6b05142fe95110e8e025c046808f119a236c45a855f10ba21143cd86b5219d051604b802b003614ec3a288412d0a05123a2c7450bfa06640118a4112aa181c682894e8e8b14ec3a287e91083025c046808f037617f4a8881990e8e22cc46047e98e8a0d942fe80972d62008c0cc9511075f0ebc3038d05011a023c0dd887314aa437c45147458332008c09687452b4e27823a2c5fd004600ac00d860702961bd4b9c85e52bee275a37ac2570bfb066401185fd0c1a249a2fec0230d1a505440b89f2875f023404781bb10f6229c8674199812e008c0468091011e06640dd88b5075e17f450b951122fa28343018a108bfb008c0cc8097011a0ebc04781bb025a1a3440887b72cca5a544ee43af8332025c04687450aca158c520808f037622d409680230dea21841d78bff0bfa25b44af896517be25ca2fec68d1022203c3db87f50bfa210414b8093012211acb4791f503f228a22fec9ab2d2a26921d7c6f50332025c3a2856500461fa41d788c9165d0ebe046808f037604b445a8841011a023c0dd88b514821594430846b011a158c04781bb0d1a505440887770f6e21944e681f90bfa0eba432c12d2d291fa646487e890c324f44a28939138a252a37ac199012e02343a2808f0376290445a812d00461a3437a893d2cd6251237ac199012e02343a296b1011e06ec45a812d00461a3437a88992cd6224a37ac199012e02342b2808f037622d409680230d1a210437a966b13492106ad389c88deb0a5c011868d0dea025c049809108d602340cc8745011e06ec31585b10bbe0d3c94d4745812e5a140ccc0970332008c420874490b3156c29948558046025c420c8b50d560234047855b11711d16011868d2e6e21820ccc09710aa066446396650e8a232452080230d1a203c3fa87e917fe25ec4b6895f12e65a3c49a47e997fe22323a2c09710aa066446396651482008c3468093011e23244208745165e229444c88d111111d163f48091011e26ac49c874502da07bc8cc47e9811a023c04d87e910b225440f7816d206d1fa604680910fd207bc82a48598136024c046846b03de) (ReplayFast.packedGroup 6 0x44c4a284cd2036022c38a80670e261eb438887cb204a034c00e85e7084a020478a9023088e194c27185710c9d02de01980b70851031e05c800704c902de2198993200a003451f9015018e02dc06281cf0382408480489cd1e2a049c80683c92c4a055e0ab9024879320bc80889450066003421885e704d6409439e86570f5a1dcc271864f0b1e0f22093c2ff024d031e51f90150866264c8028945004a00ac0638f15203e058c8e7844f2012405c80e90232c82010407b898d146d28fe2198993200a25140e680c71e2a407c8e7844f202e4074811898d008203dc4178a37a02219642908a298cd2249250bc78f28b920be4c9900500ce2514019882f05ee0be417a900d202a403c0e68089142e1c3c07b901d13ba10a238bc7170f1520be4c99005004a00ac006882e8407111c81141278056009400680e71326401401981cf0382071c8109009200e080c0938a28945f27848064a29931e10c250bc73729fa1e2a0abc157204527fe80d85e7293d279e246855d090d26d62f5902293270034a34498f8be217cc3454945928a40924bdd01d2c4a042c4b4d00912bf058c78a4945928a0b9c4f34945a01a0bc481247758da21ce633f862e8aeb17ac17882670e7a1eb43b98574804f00c400685730bce009c138900c804f1ce40168027001a1dd4044808b201e406c17a84cd105f263c0738f15104704344f9477585e212e407b8215105d1ce60168027039e07040e69021201240542689640822b0bc429385ef1369003608a800c81f3114c9e9400d9e2a003480c80e3019e407c22984290042020207bc0f701f61ce2063c453203d00364a2900d001a40140f0901505de031c80e81d5201203ec07c8f150eab10f425a89730db903e6006900501f252ba187c4352a3d03e6063901d096a003480281db200e021c0de8945201a01a40ea900901f6078480a82ef0e1e51c43aa901e801b031c80e84b5128a403403481bd203e0c3c80480fb001a149c81081e503be405480382ef010e1c3ca38873702c63c5407c87558866116481194f3202d03e64a2900d019e58e44ff400d818e4074187900901f612d44a2900d00d206f4006901503ba401c043875501f21c3ca38897b083903e64a2900d05c64044187900902c603e23aac94512e64032006c0c7203a0c3c80484b501f6251480682ef12e60032187c0c7203a12d44a2900d12d2074c0ec81d71e2a401c810901501ee149c41140c7818e404408a80f992be3c52063c1151e2a031c22d901e818f038c06780c70a0e158479c40c7822a3c544e6900901f2251480682e3204601a40de80cf0ca21eac8058a17042e4eb404087750bca00844c9830f0eb21d5439b87d504ce031c2f393af20310c3e80480f9128a40341718829061e40540f781dd03762b4a50bc651022a3c549d690230eea2514806900b042e0c0c14581151e2a273480480f905c6408c0679017009610dc80c808100424ebc2f382670e6a1cf439b872f0fda1d641208615061e0cfc35583a706c527fe8c0900a93bb113c80f422f845e0ae2063c0c7128a40342f6826a85db111c176494593fe045608a90248ffb03e407a8739a012273478a458785ce27721d4d1cf20310bb625b8520822b0bb408a902285db286c80f4115837a038c06782ed201a0bc42f583a9200a407c0b1900903a607640eb9007022a408480a80870d8a09aca2e87390e7a03dc9ee8773203a088432785ad20321944a6c43a985e206f40ea900901e6285c3fe42ed80ca01d40de858705da2514802901503b607548039009010e03cc3ea90130eaa0ea250dc4c3097212fc80c901d2036113c9e94a17886610fc22284472032405ca84901c9423149c20e45878b0e075c506d00902c627fe4e48f148b0f272478a8587010e401c0e989f382c640222c3cf15202a0bcc0de81632026402413e827903b24044811900b204203d432a803f098a1b14b7485210f9610fc22284470c9e406480b901d0bce161a4f3d01113c309f480943a984fa40441d489dd8caa0c3a4a2c1d712890bb607180cf01b63c5417682f3201e4054b67894583c226ac804415780e6008c073961d05be0bfc17c900f201a4044044821f02aa099c07a96fd0e7a055c3b984472a2a40743118945203515d617884b109a21324266864f2042407480d844701ee1c2c2ba84e293af0434a674617a02e0f1430b49d184fe254480849cd92d22726140901293771964446496992d24f1480f4969a03e40944e49017204640342f5896920161dd44dd96fb0866110439e901d0fda16b430a86ab0a6d25a6811810700a258e49e68453203a25a480c49c9a04619544b249bba0161dd4a4849b98866111421583cd202d05562f5902480270bec807808905ee4044812806705be039407080fd0972195c38994a10ee61c74325864f0c461b0c362901b2042163429d8555200e04541b38176801b0734033800d0e1e1c5439b801304cd0036006800f02a926d613387172dd526c632b979a9357058c80249a582c615ca4cbc5270ae5263e036810901cd0bae04482eb0e1d263625c9024930b52acb0a497b8876408a4b9c5ed204524ae0e781cb125640124b6c0f700f125a680f93c5202e0f1481280110ca64044142861692cb40444afc2892025255607e865909c5254600890228e930af418646178bd2405c3ba84372c1e)))) (q (q (ReplayFast.packedGroup 6 0x57b408a40138022409401381cb203a195c25c82fb201e022417f901505be035c03887fd01f23c5405b800d086608b4805822712a240648118267204209b42f38159200a0734009426781f23c5403280b703a20bb43ea80390f4a099a116c08900ca00fc15e821900f21bdc37e94850eb65844a4c829b06160e1c31e87d48397004417d900f204a009c3fe80f91e2a408c32a893d20161d5c14d861f0c461d6480d86fb082e554480b4115844e009c07c8f1500220bec807902505be039406b8071016e406c31181152aa2405c02f8037079a0f4c80c8637087e17a41398dae802301c40068011203a518480d822d03964062116c011203a01c400684c90459072e008901d00e200340e59021099608b61d180e68397408c01380f91e2a40942f482e7125620b2008c071004e0c0c00690230046039c0e5822d002240620e5c0f91e2a408c01387fd016e00341dc901909a213348129021203609c40ac81cb06810ee601380118022409214dc2e10e910886311829a8397073c802417d8082110c4524027804e40420aac43d12d9009e013902281ef26948044027945e0554013891b270e009e812802301f23c5400683b9004e40342fc82f1039652f4073900f04420be4044878b202a1cdc07b8993200a407c0e68a1b142d03de07c8f15088a405c80f964f1436592c81040278772409401180f91e2a0034a5c8027203209dc805817d0839009e25882f7004602dc0068813084e109480e80f70072009c9ec40f781f23c5417b8023001a204c80e84470ca603dc4b686fd0dfe1fac3d6861b09c61aac2c78537203d0ee61dc8a2e883b03e478a843f007e12c405b800d2aae01e480d86f7099e1e1c810899708390ee681280f91e2a003417881cb297a403c110878b28b61bdc1dc901909860f221dcc0f91e2a26e407c8f1500f2010480b901f079a112c21541cb85e2008c07c8f15001a039425883b90792406440984d1099a4074810901b0ca6111c38585750396074410f9007202a403c1bb82cd042e402a1e4c43f0db90ee607c822084cf00dc1e683d5202e406c220888c81f325943d59023204a008c03680f9203a042c00683b90992039c80583c92046195416f87fd139a40242f5821704ce4f9c39b82bd0eb2403c41482fd20290ee6812901901f2407481186550f564eb430b40f9879202dc00680f90ae50e2e17184b5087617b44aa87a928e21cdca8c40f985c61ff481189cd2012070407c9019096a10ec6a240f9939a40240e082e300d2408c32c87fd01f2407c229875d0e221d6c41490151112409207cd01f011603e480d4367896a10d4a78422da02219643fe84cd204a406c13a8227045a402cb11900e8683111c032808b05ce12c44d885212c5600e41e693d884db407cb278203202e527c020901b204627848088659114909ae2de85e284433c540bec0f320121ff480880f7203a003480983b92902407a093d38f200d045600680710682403c37e875b0dee1e4c032802301ce52e417f9011204a40543fe8655097e556c2c3838b0c9902de05b9019126a09b48068127204202dc80c800d203e045407b87fd0442407480880e50b420bd42c29025201e17bc3c5973306cd045605b90191326401480f826d201a049c8108115200e0094015826b038207348049015139a168c78a902502fa554c80e8649202258fc1db96f282fb168c06880e529ae4f1c1c9817d2e9909ae812826b04da403405b9019128a17bca2e80b7203209b480685ef024e408408a900700660094015800d0112022c3a8900f2036133c2aa848d01ce2efc31685fe84d709b480681272042045480380b7203200cc00680e504d60224045900f2036155424690250b1a18b42f785ff0ea109ae136900d1326401403389450e1e1cdc81280b7203225142f7826a84db264c802826d14190d9e08a9007016e406429d855508ea406a136c26d01ca03440939021022a401c006901f29ba168c0be858484db409413683671e2a02dc80c89e112710d9e05b89d1203109b6093902113264014012802b001a4074aa984cb20121c4c0734221804a00ac00680e901ee039c265901c824f08848068993200a073c05b90190a4e25144f0901120261ff4140827904da3c54805803f00f21bfc09385210f22179c94c426d8502408c21f8f1484430d9c80880b7203240942f7826d016e40644c9900502260bd48078717044109b6371826c86cf1ff4136c993200a073c05b90190a4e25144b9955d1602107a08ad025022a40443fe882e822b257c07280b72032193c8068993200a071c089800d05ea0be48079015043e0d9c08a826d105e408480f873501ee1c7480e915502ed257e05b90190c9e40342f786e3105f02dc80c84c3132640140e38945010e193c80685ef28b91b8e05b90191326401408980250056003407480f701ce407426584c720424f7c80d464f8062193c37187fd20221f2e17b82748dc71f2c4c99005038e021c05b9019128a4094809828120463c542f486e28f9702dc49a90188e27042c4af464f82d602dc4c98f7b2fea17d4342812a879327248064127928a4e0480780890a4102de4c9900500ce251401980b70962134426684c92042406c80e9025039e022c07b87130f5a407c093842d0866112c80b90230ca62232093c0b709a240844c990050962073c264901d01ee) (q (ReplayFast.packedGroup 6 0x3f4a098c21700d20b0c02280850e6a16dc381872f0dbe1cec11d833102624f52165c09b27260b2a432c68f0d2235d22e3c5c30b8e0ae219ec125067920c61af8520900b201432d474181121d02417c05d081920b61578232905305fcc354823a3ce455c0b18f9c8ffb0bfc13a47eb86ba0d4434186ba8f5709dc33243f1896a138204fc04707e22be404f47958d262d4a3c9c69316b50e8e03583a28f230e24a45478f88b2101a3b9c8311af60fa46e6475d86460f023adc1631e591d5e22285d3123d1d56a13870b0bf11d2635388928e7b0ffc2f247379fca124c7f14717922645fa389d53d08511c3e00f8031028d1c2e17f95288e0f0344a9546fd806200d4c7e95b708191b9e5de86e3976a0fb45db46dd82860504511464f80ba546a326c5630291192e24b8495263d19264328137026a2f8a31ecd552821185e08396ce88bf4ed422f860b898e12122ffc491286d11be25e846e8b4b0a5cc6b4587ab4209742f14575823a062a2b9c055303d154e080854380aa02b2290d88906a512a619b815a891b54f421644758c225caa239c6b906921a2a213c5150a26093220fcac9041a483220ecdcb0d15105e6158c3c879315b459043b98ada59442a143b599de3b0a009c013276e0ed4308860b1d890ed69db8ed10b9e4edc60543a9806a3d7c15b43a39146130c37340ed808e03b40ca870702e50e1e0f28ef486830a9c16d42fb87ba122a12dc14304b50bb60a1807685bf0c5c33242bd9b960d5a14ec1ef28310a6e33995e884db0c6c146425b84b601da133c267026e04ec54f426795ce04d45f3426597062dbc26d8b50816f02dc843906b057a41fa116d16d221e05847e54227844e4dac32a92c0844f194c32b92c8843f15ac74242159cb215c474542039d1e2c7c75441cb83a642fa0e1c1df09e1062646e84431fe5055e77497c282ab04449dd4153a2ca4832093c3370282573a08ac1e50b1503e60e98e931c260474c3b40f78d2259e2063c04f2a6102de05b92950582490a05bc2c3057e48f2020c1dd1d9d00fe25295e500423ab2013c0fb2a5d004e2a99637230636f2008c4a92cbd00364c9900501f23c544f9800d0022043480882e720490036008800d00262634b1240139326401407c8968801b009c80680131326401400880d101f23c5400681632026402413c83b5182e0e6c01f804100ef0ccc1ab4041a43a0d8a01fc0130022264c80280f91e2a058c804810d20260ed4b12901f0b46083481289390abe4fc480c4027804e402c10b9535004e402c07c8f15007e264c802801101a6407c0b190092c4a05bc0aa83a9202d009e4c990050022033407c8f15016e058c8049625004e1bdc0b7901700821cf439b94510f2201dc044808b201e586c80d407781f23c540088993200a058c804962502de405c80f80e900ca1c3cb7481152042593c80c843d2a0e0552020c0111326401407c8f1502c64024b1280270dee05bc80b805f04ca03e478a816f202e004406680cb016e0854003803702aa0f3480c4027802603e478a8993200a404c0b19009076a00440748065016e516c01387d5038e511c803900f03560622013c089010e252a009c993200a004407c8f150026208c8084013802203a407c8f1500ca264c8029015039a010438787370faa1bdc06980f7202e009c806945d018e004c2f3807702aa53fc80c40279326401480a81cd01f23c54032801101d201043ea86f701ee405c0138039007e402c113801101a2033406580f91e2a02dc13a85e7006e34ec1e6901b203220b481140279326401480a81cd01f23c54032801101d201043ea86f7016e00344d29009004e589207bc01101f23c5405b800d02de589407b4041802201048049625021e0c0c81186591451010607c8f15132626aa013c0f91e2a0044074820300f1004e4c9900512f6004600990190022009c268892b2041009e009901901f23c540088993200a073480a8153001a055a008c127203a054c0099019004e004480682e301f23c543fe81c3202e010422185210f1e022c4ff41c382a6004c80c80270022403417180f91e2a1ff403283cd03861c3c045901b204a072c2f3878f08664f4a0e5c011201a26d43a841c3802640640e184290386004c80c84cd2036022c21685e704cd070e07c8f15024e407437d816f202e004c80c844b203d05be020844312d9049e1168013203209b40e5901b204a004c80c84c9001a01cc116829b0386587480786230022403410f8153004e0b8c05b878b0e6a1cf4a2f87950ee60a7432583650ca2140c24784730a7605bc093429b8396406c045826700264064116826d8bce4a12133c153004e004480682e30ffa51720e1d015099200340e881c320424024a8985a51dea162a116c01313ba40620e5c0132032527c00881cb2eba407a0e5c013129d054e80f8a1b2049004e05b800d02a603140ac801282a703e478a80270ffa004480682e312e60f248114115816e00340a985728027009c008900d05c603e478a87fd200a04542f39023079220b4260901b204225a4009901d0a964f2208ac0270022403417187fd204a17bc261875128b9004e0138011201a0b8c07c8f150ffa1d52008c027060603e478a9025039640740088939203100460098011204a009c0e5901d05fe405417d900f05be1ff407c8f152046111c11682732016) (ReplayFast.packedGroup 6 0x1c4102894b10a506660398531277e066403942118d7e01ca066c2f1177d01ce4948eab2d4d01be8f192490b22491a036d76b0446262c03880cd00e601bc03680250032052c45d806323da3c3409d820529ba3c6206dc33316a501c6108856300e102e6a2d86f7017101c606d86ab0a6601c206dc9291dd201c406d8f148423211c47f8ee900e20844487852d0d2204dc1b1969d14010d8e3798904842301c478a858f00c60d7c29940df815e06ea06dc35f1e2d01c603980710bf2036a06ec25714ad036e48d80dd01b63c541118f27180e23d206dc0db122a3b9c300892281bb036c4c6822311da0374066806f00da2674525821101be07e44878c0706565d3c7df421180da01cc78a8223133a119426a846307c216cc2f3807104220a34127836284230c0c18e8a6f14b6202433040df949616cc03688ed00e2037c1468303127a0ec206fca4b115201b40398223133a119426a846307c223b411a85d90fc21f8c3e9877d225229bc603859b121d036e4c6807300da3ba423180db1402278c34883e12ea9036e77480db00da0334039846508c60ffc06f8505004a3c541af8ef900de3c8460740db9dd2301c06d80cd0422243c47680731e453c9e35b835f28493c8e0fc8fa7244a17b49164a5b8c1a180452d4c0780e601b460345d18ba22d3a790c07300da16ac2324f19a182442c293911293d30ccc4f44f15804a006478c91ed028e01bc03681531e2a3c7e2b185329e3b169c2994f1981b60334a7b4f178a5a018a78ac90d1dd24f049f24ee9844623d2773c07300e258ca767c53702a53b1634797be9d571a6c4824e93a0f61b4a35ac6b51ffe50049a94e638dbe4cda4ffc2fd13fd1ad699c86b51fe9196e0f1946b2eb5189631c86250cb5397e99b93250c464a9a6e6d21122e6058c7e84db78ca619649634bfb9b6e3b34bfb8ede979f023cbbe46e78dce2f841f38bce9713634c5c48bfa9b5f36bc84780fd210536be07780f125690e9636883a48bfb10dc2fe4d9ba68a4d5c21a93669b1f484432c91f89b1b021404590468aa31a2c1edc551099e0f6a6aad20f212606548e54d4b81aa29041d04d3f88d6611a34bc68f0d2238f2259c69b0d2d0286259849309be52540504cf788465fd2679c5111a31244e34585138a2a144c01b471792261c5c8168497231933c6369858c89c712e432b84e2986304341db832a985f48c491385ef23e113f627e866698233abc73785711da5073625a9568839307240e381c1039a46720e4cc11037e07248a54c11a27e44ea605c5a109fd2fbe03c89d1007a00325efc2a705b1061e0c38515025526ee07e844113752f3604394a6977f03acab34ba7819e038c2834b89982215dc5f74b6f9cc63aca5adc56d0ad63632312c4910c492d4e1c8837a967f01b402795fc966f19fc3184b2f9c260e72594cb7517062e1c4738b7a96434da432a92be96033b7477286011da92bee5bd8b830c022dd257cc1bb0abe383a568c4c12ad11cbe08885068dbf1cbc36f425f84be092cb624ac387da5b44b5c4abda9665dfa55bc68f0d812a9634186870bed082606980e304112a8630285b325050a961528232953f1a742b686ca94eb07c48424a67a80e56d23d9d415025f1f3c3bb81f9025e1eca396c6db0e5a08fa097c12f0b292996129831d0bca19ac19c82dc85af2a1c16b425f84be177242ac85515d604d45f54889827a222212fd5a104be179251fca3f154909460099300848b09141288036947f28fc5534a5f886601e252ecaa1026e04d45f44a5987122e2252ac389104a51ec3b4867506d9294677b9418900749ec40192a6949345cc8a985d322d128fe1c48ab6947304d44a5867b27a928de87693a322a128be51791fd0caa48aa517c6590ca6480a514c6910d262e9a511c69d0c862f32444d14f111126966a58cf3134a3b4a50dc217026244d24d8c9b11a7e07bc57d4a179d7e5d5c58b4a11957a07e45684a0da702323a468c8d1197127fe3418689045d27de34386832ec217da34bc697192927ce6778eaa934b07e44d249e1898228424eec69f2d951ad621d86b48a4b12e429243cb899a0f2a3e1c7c31de9185e0368616861f12d4187431f863e0b524e8c03b26991de626387788aa706cc2a944ad88b61fa20edc0852a01063e0ed818e8673041425642a986720aa24e6c4cf1cbd2726349938493731a942fb47c3ae121f0a4dac01d29c923066c08d9b0ae2363a2aac8c10521070e2aa81c291bb11443f441dd83ba587204ec0ef28c60272451c437114507460e886c52d41062646e81892675123633f8687091924e62d98603127126c60f881f9158526ae1f695ba8bff143c40898310f9217fc2a049a59bda524cad649978b66302430096f92d71264e09b90ea84030c8c10083c086530ca451c498d8d325a9a2bfc57f0da125ee352973904f25c0249cc93927ed25ce23394ff08c925b60ec94d48b33562446f84d50b3125a609b912292cb05b4b3b495f87c227da4a8d8250e09253e286894b8d224a4a4a2c68f053924f653b877692735be42ea46f3826e1bcca0d493585061992495c3ed0a1a04dcb6148a58d1e50620c4c18926a122363fe938106f5222609e819e909715842034735a542425415f92b88e5f1cbc76c86431dbd1cbe31d863f1dad1b7e76e8ee50c723b8a2dbc84b1f850cc6909917502c6))) (q (ReplayFast.packedGroup 6 0x3d124cac0192995264600c98ee931b006483d498b8032449a4c4c01928ed261e00c8de48b8300642e04965803234ea130c01904c1252e00c8c3892830064593493d8032372a272c01909c920e600c883892730064c60492d80326322494c0192b6d248e00c96c492370064b674915803258fa487c0192c39241600c962c8643006419048ff8032556247ac0192a05222600c9524902b0064a68424d80320932073c01901cd13e600c84f8806f006401b473790ca1cdc40a855d0c7a159443286731b462b5cc018d988ce7219433947378ce6362a31ec5610c7a315c62683ed026e104231ec63d0ac6222231ec9bd0c7919cea10976318a118f62b085630e6e219440894210f6e206431e821115ae04dc28e850f0ab6366231ec63d2d4e0fb4339894b159522a689996fe91132b3c56f8a908fc7070cac6449990ca1cdc4548561012a1f8c39b88650a1a5cdc24c8dbd04225084762940d1b6614744448bc28fc715943f148ed83e62dca3f1c7e30e6d22ee27f840701ef36f46b5821101ee368a24cc8652e6e156c4328d991b7a35ac1088db908d61264c2248a99b165f3c6c4488986661a9c3a487132d75025604a855b320e02542ae88151afa2d7c6b7481590ca1cdc4449421169e503433996a71029222610883ed16be35723f1c7e31b7a1dcc423c941169d1f8e4329421281a1f8c40acd6b1812362a3f1c8652f9d1cde6d68b5f1b0919c61f689ab0ce219ccb5b85d481ef136c99f4095812a1a8ca198c4f0fc61cdc07b8c2718a630dc554816d18aa2e340f988888de7006491c8ef501aa52d207bc9bd012b025443280f71ae2334c2b08d7310221f242b28acd282635ba07bcc5310ca025461387e30e6e03dc3798c5690131a0c34383350da61fae9fc86308de7143c379942112ca20642b496d72db231623f1c56501291f8615c877585fa1b4a3aad81b03bd1cde2b0809486c70d6c18c824f06c503de56b8da302da03dc2b58d8a8de7159455446e190ca1b8433086f28def183462e46f398be1bccb7196668de72194be786e19b5a505440b938b1b09198662e860d18bd025604a8c4c8b972a942fc84d10e250bc617e82690fd6543204ac2f1012a21943308d71028a172c6bc466185e202544328661138a314a330cd910a1e05143708da880e718cc039863085e3313443282f11b221cdc6b842f1812a219462b89c5131235f4ae987c31aed077e00c86630cca59943ba862f2a4a19fc3694095812a077c6af8d5b0a1e2194a10940d121a0d7cc208bb483bf025417881df1ae22e94486835f082204ec5dc41df85e2025443281df0cc2172e23588252806172c90e466188d60fb428789d30f5e500cc71854083bf0bc40ef8d79308660c2178c1df012a21946ba8da91b22143c3704095989a077c43280951ae235e46ba8d7d08d60bc46bb86a7104a500c36885cb8ad24df46b742f1aaee35ea04ac1df10ca0bc404a88bb10ca077c178809507da172c6cc8d291b29172e43281df05e202541f685cb17f611ac24cc80f12061e8424c45cb87da61146dc880f0fbe1f821b1c36329b512663298498812b02546d4436385264f841e040959b563644235850f3146203ca10881102d605b43d0940d0fa62b4c2b18d9d2d2a025cab7812d03d202540dd42f199ba336466b8cdf19c2143c306881483bf198417881df06c62024627866105e2077c2e583ed0eaa27142e5c6f705e10d8e33082f103be1bcc66841df8d4648742e1812903be0d8a178c6610b960bc239bd421281a30246c045cb8b861a9c36886d303ca04a41b1d6190d150bc600982f100260d8c00985cb0fc61cda3f0d6b90ce2599a39bc3ed1b2e36c4b9087e10f6e274a330c6610fd6553c39b8847189e22a43f188a9117727146cb47e387da27143f148a98dee1cda379ccd90de6334a39bc7372d76214e9da954e8e6f004c17880130e6e0d8a3f5c68107b61b4239bc6610a1660fc2e546618cc21facaa793b50e6d1fae33087eb108f3344404cd5b1abe143c4328d631aca16cc6b4880f0fbe5cc411a8809176a0cbc9ce86a11ab920261af8359025a57aa3f5cc4f18ba1fac1f687e3138a1faa379c3ed0de6337a3f5c6610def1bdc6c846618cc21a9c2e1954f0d164ed4bfa466180260bc400983630026101c2e583ed23a619843aac7e31b2d19863f583ed0cc205b476287548fd736f46d8869913551f8e7628d928eab2b542b184ff1b3e136c9a04737a43a1d54a0546f790ca143c40887b7137a61045de46f39d8a336a330c3ed19c2336c49c8cd485e335ac1788d648b9736b46d590c71b4d0d8e6be8d7705e31a64b3342239c3a040c19542119afa2eac6d641c38032172a0ccc1c30c5d01ce2e4914280e3508c2cd406d8032050c6e840638e6e3c9200cc22300e201cc036835d00320d6403187eb0a5a04b44c59791130d01b6039807106c201cc038887100e63c5c036406380e601c4031835d22920066038807306c2066400c941e83330064039823503323c5c10889bd140508460388073121227d49f6943913f627c4012c6011461006603980710032009478b8870804b0064012890f00e63ea42b88073137a24b20ccc07310e201c2012c0730a5a084200cc23500e201cc012801900da066411189870a1a0bc45e991ed070a051c4868909133e265478894391336239c4c842f1930e) (q (ReplayFast.packedGroup 6 0x220c16c43fd8d0e0cdc19a85e307fa101401b43738d060dcc3694b3393a6199a0b8c1711665335e1c0886d0ae92bde01a831d048a335a126caf7049a24a25a1c1f116852a7e0f78ac492bf058488a4587b0ca599a12dcc7918fa321454f8c76824f049c12d807712be161a755ceab14d53c4612b8d9dad623672774c13702762a42773c2570e7917065e885c081bf51a4b0594e1019e075406f4eab94ca34f6b58812704bd2bf655f920c958b2b140fc8afc957f2afc0f797fd1a79363634c9666925b00ac49646618d5619826b7c693273d1d161c8874489c703f427141c5805a0712618c2f918612bde2df8d6e93ff021c6c6468d8d1a1a5a1b9c37313fd1b960da814880d301a4372498980ca4e4237eca4113110aa601682a8838b007c37e4027838a009a4cfd8c7133d161eb5885869357631c4d54995aa2226524c8d8c7132109861308da2957f2afc0fc8af69d432a9c0f88c409d274b94976843525f539961ad85bb04ae1524b978e1d80ba548a6dbd4e102b60cdc1a94d9780ba118a423c86d108d028e05197448bf70f7c34085fa9a9721b4c2e42dba63a3f7c21c931285730b7416d83110571345ea5596e488030fe4200841c9a0705848c940d781ae352a679c25500ba0d62327c3332a36193c12a8076977b0e641cb8904968b2ef49ed4b3399e6345a590c8172e552b9e681845c939336dc590493195ce506c5784847968a0dea40bc9310c0e211c4e48b33102e211e4988607108e365a4e4cc7d2d162e6a40bc68d282a205ca08938b31aa272463a484796661a34a0a88170b7615241f08847271631d2599c9310c1a2cca5afced30c063b6a169c2d32bfd0fd61ad83f4931751a4a3581d507791e161ad824f06322d7c0a789f705a90fd635387491315005e00b878507e937ee65a8603197904ce30681329bcb07c42cd4d8589960e92498cd85126112fe354811e83cf0e7410681e6844312fc1104de3aff2337a6ead3c32e5205e42cb80e69ba31144c46470d82321c326e5c46508ce108c2074ce1863a23649c0824f1b0106160c28ce09b7b348ca3d492d806600744c8892d053e060407348cd919a3302275c4eb0cd1145628a8581030615626c2cd850d375a9c34cc6990d3536c60118db09b672f446d8c2570b81085610a856d1cc936ae3438335066e248c2ee4da98a1e5a5a0c3c33b030d369e6d18255048e13126d1c35106b2050c49e44c580da24f41a941d1898a07426cfc29723e522ee19a88ba9b3b17042ef868717a129ae46c824f063a4e0453582dc9b2f5a9c34dc69b1919362604d8d8897ef2fdcb53489f913e44ac7f084411fe136566ea8fcb087e4b9a6c8d82b1d35362609b800c9393272411a987b07c2211a4c5c6d313c6262c3ae4d8595a6360e01187c29b035e141464d7b823e051a6bcc20d181d35de273866a9aeb092401b4d73b0c2096401b4d71ac423be42f04343ad4e1bb41a14c1f81a203942824bc3ac9a50242824675ac162f0a1a1d69f0cea1a643b38343183d2b060f78ac09adf0ff42ee49298bca0ff449444f58ad63ae2273c4f509ce039a6afcb410161357626586629a77274c1464d29adf21762670c5130ab1337e5b78e8884d309a43194b77960e2ddc04d8dfa99bb13ac27d80e699b70f849fb4cd9adca118266bc2a305a93356a6984608b3f167c3314cd3a2da058c7e54cd18b4e198a62ac31d29d930e621285f8986f1094073429b826e0a6a613c4f908cd063608e818c980f0a5c94e45d18a1a17425e7c46b306909b603f826c87e756b440f877d07e619541d64adb95b60df25e1c11b1179081e103875c977f0ccc6fb835b177b09545dcd3f31c262e9608e814696bf0ccc1ad814e8ce719cc62f4b5383ae51041054b27918215b42bb8d828cc302546308c570cc22662565cacb186d2b5632c932695a712ccb534acfade21334aa74acb9bc63182555d60b27852aa604d815685e30bc43694a6fadb2292c77a41998da61b5c341867f03320df252dc46b2ca927d6b6e854685e30bc403940f993ea03e2525c1e531520e6a518c3110636039a501ca031462124c248908894634b7424b908c80c7018c7fc8491092e3ca2501d08f25e2125496f4a0185c2496a3ccc01f05611d163cc898c8def3efc8ff4499851e1264145463d851e1d1414544998212020204ac0950c7a639424c4671974a364224ccc4f012a18f424c83910ce24fbca544671812a18f424c86f70ce20e4419283bf021f082c087866a91771c3c1ab46f7812a18f424c855b07220c941df86d7279219a2338c563064a157c1c883bf03f65644b5986d70cfe132c7509630893319c42b284991b16253c56b449998ae126433885651176052429c86f7226e04dc55448bb8932025431e86710aca03e61c8835b01f256f4c5e88770646082a338c4990a7222ec62b86f70ce231324fdc39113d203e24fac55b01f30e449e180db06660d6cade98bd029e0c5407c4941adb215f44a049f1820602c239bc09b20c118f66278c370c7a641c39b401980322f3a4f1c0191d25244e00c89128a27006428942458032091212fc01904bd077600c81dc93a7006455542bd80320af2213c019084d161e00c85868dfb006437e46dd80321b7220ec0190839271600c9460930b00644c248af803222ba4d5c0192d55267e00c96a4933b0064ad0499b8032) (ReplayFast.packedGroup 6 0x14c485d80cd0aca093406695cd06b6158c6798b5b1b0d0986818875b20c109366b680cd2b9a0d6c2b195df0a8a0984019824d19d2361e5908c5e9adb03342b280cd0ac6573427f866199d203de33084ff01ed33a66748d6d0882110c8004d6d9ffa11149b34d698aca101a6b1d36126e6188c9574c07a7463d925ffc6a913091c3697f916f25d24c0c979870d23912ae62578ab88dfb0acc15b80d101c2039437e4b7996f249c25b3cb67170d2b5ea3994569573280c63848c1957236ea24fd3e3078103361ad80cd093e0d441ac86830d0e013c6bd44dd84fe1e5a24fc0cd06b60946142966f0781055634083de819b09440668bff2c1a075c603866a819b09441ad8293093e09441ad8155046a095c12a8247049e35b46c984dd1ad22b5c46080b307761ff46b180cd1fce3cb424b8ffc9ac702546b148c195ae095c0aa835b04aa364c26e80950ac215742c188c09ad309446d2835b04aa093c6b480b309fe0f049de825106b60eec12b815504aa091c6c984dd012a127c6b687fd0ab603347ce8fc71fa63f3c2f78d86819b49b484892e9019a4c0a6b4c5611ad1369629a85310b5a0d726c9c4071ebe103226ec155093e35b426e8ad7031135b69e9848d0c5d2b5e123825106b6369429a44dd89ba09441ad83c10b5a127c94285a489bb127c942853120d1127e128835b0526509c0aa8e6504aa2b5c24f866109b92b5e20683cf2a9d127e24f8255284e14d40aa85c304a20d6c6db8189052217cc6bd8f0c893f093c73294270d1a14d41ad84d51ada158410384070a0613242d286611b5a2b5c6be8b4b093e35aa6b6c25106b635a679083c084a30d6c0aa8319062a094445d871b06a24f6c13586871c32302cbd994270a6a41a43394c0ba7a618da128c32506b6095c605853504a209dc0aa982f2a9d302e1ad86bf2f6216a46054d659aca17ac2f692ee9acb499c2f492729817509c12a835b0d721a0c1a98147006610b412b81552f621584203867f121a1c8413b9473048e08d418c8323064a36dc5e98dbf1296156c60586b51b26133c5018d639ada35a46b280251ac5364e35a8d9282eb05d47d085e91f59302e1ad97b10d721a0c1a98255028e0c94a13890d0ac200cc2ad842d04ae101c35f82771b6e302c7338d93a2e2361c198c3310dd2208a6c3cdb51b0e15dc6c94e679f8a4acc9034dbf9c3218c26d2d427113d1c362f7870c99534de47048e4f19523afa555d46b1555230646092fe99f318c4319809303850d761ae83c099d34d1499f84471fcd330e02e8d7a82ab57340aa4c078b5652da5fdc4ab2a712f0601a842882eb17ac0ba4b79a53e4bb48b9930928fa4c12581c4a31d5905560aa835b160614d45bc4b0382aa0d6c35c8909121a50e43418351046a2c0a5bccb7926012c0e6618f2716063b7c4a78e8096f3205c5fd415582aa1aac29a881706b64c025adc40909fe2d5e1e69190964f00cc010814695e3548c1ac4507866601dcc35805d1749093627f850704992bb65208333122508be2148188815b02b4068822e91832c9c4608b5b1b492ae69758dbe913f0a443fe83ba8d6b227c35a4a8387822d4c1dd49c98c12183c658450781960364283478593924dd4962865726cd087e29392ee8407087c10143d18d0e0f7a1b1ccf916f105561b184dd06b605541e883630a6a3aec73287850c1e32da3c2c785190505561ad81548f0b2ad45ab8cb682ab05541b187850e420fd23c2c53504a2095cb97952300420174027842d0b4b39f497043d186c614d41e8835b1d76393c58b813722221c3c3c28bbf170633f415b8c0687a30d6c733436386ba2bc41e8836312124bac984835d121250e462c860118ad0d8e1e88af106ba509ca1c8363177e2a0c55c85a50c1e182473545a5a612169431c8e6a957314345e0894f15612a0e63d860f30b64c222d2d7690fb21fbc5ab8aed1506169455c4b57826e3cc214bcce9052e2d5a578cc5d19023b0c5788137284e50e473b8e6f0c0a3cc61f596d12da93b0e5598c8120561ed43ef835d28721ae43418351046a5dd465a415586b605526c5cae91c6607c477d976682ab5ec40aa84dd9e6a362a0aac1551e8a5ec476183bd0a624f8cbea92f709ba39a657f8e33129e39a2761c5311d8648341db8f309d8714c4761863b26053b0e76181f116353d160aa97b11d7e2c5c7418e4f1dca3ce6815941d286136febd38dbe82ab14c47338f3102aa0ef4086820b0e5f076436b41558a62399c9df8395076e51a4906916f0e5e055479acad7129e35f2397ce6903e22bca0aaccad09ba4bdc39781550992419a798c3c1256e4f8c39792f70cb24c02733d3bf19912c7e14b8b5c8dd718e4375472f8e5e5f541e042039cce3b042bb8202843f2c7c10f82029e5f0394a3f4f2b83ca531408a421386a20d4c02d82129e53253c7254e819cda00947404f279c8238e40128e4c9dc34bbc93985ed26113b7e4a78e749d771b7c9814e7d9f9a10e49744e499d7639f472489d51dc12fee6dc8edf17f618247328ed69e4b01744178f238066051a790d3e32fa936566ca8e929c3b577c12e871b9c3a0d620b4c71b02d136ee9458dba96072c0c58a802516113c668ba916d0cae458a78bc601158716cc5614f158b965b62441c6770a390af612e8357057a1a1cc7b42bd84ba5ac41ab82bd0d0e5e1a202c091011a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x156c1e583a796422ae20acc5a708c1043eae6835b021e0d4c34186b9066e071c12782551c26091c6db8a2d27f23cbc7958a830a6633bc2af819119f20e9c1e08565036e2f0c24481590f0a080a541ca2d06b6043c70981c71b6e2d4c54182851a9128b61ad810f1b6e071c51683bb19df0a147864a2d86b6043c1a9873f8d061ae429946179dc638347298a2d1da911e623c86348267185c75f410f86b604ccad581b506b604ccad995ab03ae0c940874159a5864d8485993730e7e4aba099c35b026605640da83c099bf172431b4cd59d6638ac7448de310892fde5fb8e351be23c5c75c4bf791ce3a2c716821510891a6e34786911c750ba61748e048c2f38cc6f78eb11e2e3ada1aec459052104ce0ac8721038e0d34123825704aa0d6c0a38121023a04cc1ae86a90c2e244c54193fb070218b42ac896d2ac9185e2c18133038e0d340ac8255028e04741ae853306b61a6c66a435d838e091c1ad835d07762a0c44f93e30c2e0e02099c1c704aa051c08e8159069a095c127835b019a2424299813315064f0c1c793f3023a0e0417e85c30aba047ca698bf682670d6c48485330b0604cc66ac3b525fd2fde5bc807f1ba22414212845c96f30a442f984629587080c97f4133838e095c1ad89090a664c040998bf691eb38ecb4a8e9691b73b647538ee51d7e1a74c3a48a79c123b4476c8ac31c9d12c670095d916190f261f68e4e82b31c840e3834d048e03341428315064609dc1e4814111ea12c4453815901ce108446d887108c660244c248db838e0a1412b835b0a66242435c855f27a22de40da88da96f3071c142835b036a3732358c60d0c0e38dc3588e94914f05e41c744b1838e0f24142835b1b6e12c40da815289630f242af835b079236dc25888a706b6071c29986b927a2095c484828503f6236a258c35b038e0f246db82850962229ea6195f889630d6c0fd8dcc88ef3a74b4a8e448793071c19182850e42095c127835b019a11dc41c89b5024204741e484b127860edc4a584cd084a13442ac8a3c89630f2423b835b0962242445384308963071c16683c90e4211dc41c811d02420d6c12b825506460a140968235019a14cc98084b116f2527ca8b855896f310942ae8b618a0a372a258c53307962d848be94ef07c212c25b0c583102e33141da8d62859737cc5b08b7914ea2dd41658b0496f318043068b0d05962dea5b0cdc7162e0b2c5c1438f871e4f0a53ac60719610f260e3847704ae095414280cd0792118c23284818956103a1e4c1c70e4211dc41c828504ae03341e4896d0b066334444855d19a90f260e3835b0e4211dc2998839023a04841278257136a0c8c14283c9177e4f0c1db894b14ea12042ac4a75921228f66e688db91b645c44f3c9e7147a1804bfc8d90947b085474f856b1cf5279e4f3860119bd279e10a8eb891b7080c8b843c986b6071c39084770a661ae434a867f019a242441c811d0242093c12b89b504ee0a1409682cd114e2d8423083e10c62279c2ac8b7914ea07a46778a3d0ca6351465288db08220f2470f4d458d1e180420894151c5a391c69186c699df080c65a868f208610447184b61859a09dc26a863113ce15645bc8a7503d228f65b08cef1a8a329451e8c7a9a8b1a3c3009189194d33be6778ca52ff2236a677c68f0c0208548c48eb896c3080c65a868f286e32aa53ac277050a45c46b289f3842a3302413cb171c9e3a9c67e8a751d7d12c63468827096227cc208961693e76194a0844b18b0e10442ed8e3c88ef071c12a8f22838f0d6c066835906a21c843418687066a361c59f81c7064a58341458cf70ff9071e1ad835906a21a0c3908d87019a01fc0e3847713c60f040da849e88ef071c1ad8359096211dc0dc9792876b33bc1da89f30ad63a1a23bc35b08ed20d69aa9287106a494a258c4b10abe0d6c9ed81c705164e6c06683510d061ae46c3807d0e4236ac19b8b6119f236325b0c35b06b20d443418687066a1c8459f8cf70199137672d8b3c89630d6c0e38477a7b62a0a0e3c35b06b20d443418687066a1c846c38b3f019a01fc35c8dab066e1a2409693db04fe0c5418c82b109ba36946d186d313c6528c6b685332602157c40b8421096210cc707847707be0fe422b965f1be6071c66482e908d62dac5b08e9885d3392c76b8f171d99071e94092ad23ae42ac9a5918f26be0ba40e380f11a8911de1e7847715cd368e066835b06a2361c1ac86830d0e0cd43908b3f09ba1ae46fa85332602205c75d4d8d8a66160c6d185331b1937d61ad83510d0e0cd49ed8315063236ee15886308e874a2495891df0e864cba6dad49f079e11fc282845c9b4b0d6c1ac8d87019a01f4a914ae7a93e2b9a6d1c8170dbe2c0467793729b1b4dd46c686de89bb108c26e4d8786b60a4c066835b06a21c8418a8d871b4633dc4594d87819a0d6c1a886830d721c846c381e91b561c6c346853308ce135459091891cd1361e1ad8db70a66054a6b6c6870d061b4426786369a0758e4040804f06b133ce0da8e128ebb1d746744b5b9c720f9c6fa4b578d1e23e251bd2570d6922ce1a8828f066a09d2453cf2f27c62f4a3aecb5708191d6e0d7837c8cc344dc68190008a8b28dc0b2952684a313fc2038660849b229c459911e819b03341ad824d04a20d62066c35b049a03340a193e10eba0202126c0cd0ac6) (ReplayFast.packedGroup 6 0x24f41d48a8281ef5ec407b418984ae09546c98025073a062456592d48313091c0c48d0301a21aec1588b36871747ec77b9217242a47a4821838a898b233430288d087f31a3ca3a422f885657b4072826881ef07fc12a80b304ae091c6c98025041a14e407b83f507f224f401b8353023a08bc848920d23920654508422f8a72083424f95f1019e038c4b09639045d127e1ce84c5085a127c274c7e90b4913168be8bed2a9d0fe61068033028e0fe224fc75d050a37ac6968d9b1886181462240f78a7207fc12b82551b2603dc012820d03fe095c12a80b309fe0fd424f8147023a0d3429c861f0eba0d6e12b8247004a340c142827b01a2033c60b835b2be20ac224fc53907f32cbc1a986830d12384c6a48d03050a034469695631cc22caa1fac9b502b50e9e1d392d925a210ec96943a7919a23443028e92872b2b04622435b8a6e34b43a18c4b189218346214323a8f62b2218ac6a50b0628f214cc0e1019e0caa0c5c18b2be1081eb0594a306f907fe012820d06b20d443419523009e1ae429c81c7a9c2054a06dd1fb0cb2485a012c0db0ac6036c2b0802481f35a64b988ed6804b036c012835b0e420fd410380cd09d607fc0e3857b09d20e5412b824f01f209541918839127a0d4c18a86950ab604b44de89b50156534c24583a70b5e07a41fc8298874f16a41e08285074d07fe012835b0e42036c10380f9072a091c18a867f049e1fac0ff43f9acce1ac46fd43a5b09657aa0ffc1ff0af61b5a1cac323004a0d6c39080db07ea0d646fb86830d0e0cd43698b3f072622ca191c02501f20d6c39080db040e00cc010814706a61a0c18ac6d313c60e4c1ca857b0749071e4c683bb062a0fe206dc721004a03344de835b038e091c12a80db0d4e36dc31a84c50a66127c44f831506460fe49f1815289d70c94ad984eb131918d601289bd01b60d6c4b985331b6e1a0c1a981c7036a0f04142815287f32634073872f0779036e012835b038e18d4123825504ae1c8406689bd0da60e4c1ca80db006e131449e8533093e0d4c6bd812127f60fe42728465084a263c4c6832305210fe6a698dcb08c633742648bc281b700941ad87210da60e541c981c7049e18d412386fd01b603344de803312e6080429989e30842361422e83f907a62614b2f834d15f20edc2fa84eb06b6009410081c7049e03344de853308ba597c31a82470dfa095c98088171cc22bea4b9c35b038e095401981471b6e033401289bd0a661c8424f8f0c8c6b1c84012835b038e091c12786351b4e08044b9868313f60d4a4b9d5910da6278c9fc8a9c8c6b071c12a8257048e1c8401280cd137a0d6c07c89730d0619fc35383530a66051c019849f113e53bc166840f094e18d224fc07f050a127c4c683ba92e7009407c81c704aa095c127824706b6033439095cd137a1b4c53a93f90a662ae46bd83531ada2a0c5e18dcb12e52ae63698395072617242e194ef0aaa103c19184e513c6119426886d093f727ec10095f927f2263454ec47f19bd0bfe17f8b8295071a1c23c893c94eb01fc142849f13c5280e5ea89e7a82a20dc3fb8a2d1d7a15c473f494b9d62275473844b1917e176c6fe8a5307da39021e5cb5f0c0e1834764438d9c1a576458d42cb93ce080a087cb7f16263b3473f8e4b12563812012c025019a0c94a76810e804b0d6c01294db021e081c1ac82551c260d4c2b180ab019a1a0c35c972f048e1c846db893d046a158467b855b071a0b2c1e5838527f22ca478682851cc10f2e1dd81ff050a10842748464871b16a4b398d48859712cc16581e92cce2a0c3068a7485971a3411a83c106060b2a0ffc2070776633418a81ff01cd0bfe7048e4f162e3b444958e828533280c6718add1b9e42146f44025821e158c08782990e420d3412a8257049e08d41ad8207019a051c08e82ff050a0eec1e093c1070a07a40eb83cb07020e344a58561052a13e4a6985a908ba109454e8b290d1a0e3c66484b1004a37e4aec8b04953b12cc3c286ed1da62a7476d43cb821e0a6412b835b05fe0a141e08255028e00cc10383cb1036103a1e5c299021e0d6c17f8285078216ac1e58299021e0d6c17f828507760f0479780cd04aa051c01984310b521172541c6ed19fe2c6475490851ca10f2e087835b05320bfc14280cd278209ec6e885f908a62c841e54a2d97aa51ea1e5c78519910e3e7438e0d1daa394c4958b1a85ff0a6412a810f048e1c840a3811d049e0d6c56b834d0426095c10380cd05fe2efc1be8381071e1584156894b09f2534c9e08461099a109444f83b7074f37345018df285ff0a6412a8247028e0474127835b069a0e9c1dd83c127f2075c88e82ff05210e9e14c8255021e1c840a3835b069a084c12b80cd062a0e9c019815303fe13e42338561081d0e9e14c8255021e051c12b835b019a0e9c01985a70ac216a4a6983bd08c23cbc21842cb8596161a1d3c29904aa043c0a3824f06b62b5c1e58f2f0ab6043c066835b278209dc01982572eba158424294d3074d0f2e2d498cc8533043c0668df70d061a1c2b18d7b00fa0f2c18c829887970d6c1494299819a37dc343810f06b64f6c34185631af601f46618db707960a641db815285330c5414c83bd03fe309a1e5c35b021e4f6c0668df70d0e0cd434185631af601f470c805519860d6c0878df7019a1a0c35c8159089e)) (q (ReplayFast.packedGroup 6 0x197439f41579642107a090c3cb1601044e012807b15e201f4090835906a21a1c38d8549073a538408985b682431c1c9dc8292822728fc46888b905260a3c17b93b91b9a183439f40db874e0954127811301b60ccc5dc40db82261d0c1fa807b074e14841278025073a0954106812d028e2c9ca708ba50242036c35f8b410156055c2db828508b619a20abc20d119a055ca8b8665050a09dc198415782ae1564581866282af28fc1068d55147e13ac3f595eb129e30ac0b840db84ae09540a393fb024200ac5d294e1164e0d34096824f048e0adc012839d046a08340ab89130d2a205c2db807f050a09ec18081770ad2545c1ce820d102e16dc96c863508b6036c1c5868f064505de1ce881725b2079c2ac89c50aba527c06d92d310f61a3ca0a8753106e1b243298e490c860d8a0abc39d0b061c341ad41138e860fd403d86ab074e095412b824f048e08d4012820d086607241b283331c261bf4103888d025a051c5938ba501c606f472e811306fa0e042188385052a055c32886bf030a14ec331845b1b9a45c4198861b0fce1f9438e878702ee44f44f091c4830b08d4106856709de53a44bf8303050a0f848b881851bc638fcc188e9a830b06145b482c50e9a1f744a385d8830b348c10a851f0b6634a20abc6bf01c600942548299052a0e147098b270862510c0968a41041a116c1fc81850aba18b46bd86950ea62afc0ab8cb1185e28bc34d8c1128f521ee1068ac910f630bc5178e0b170a2c64728892b1d0921ee73d8b0f16fa380c4958e468ea71a3ca1087dd0ea6359452947538d1e1b043a988110f6e227c208941b10f5227e7218b5926f634721fcc45b164e10c4096820d07f22afc49e8ed31d9228bc61743f9841a251c44f8ac907f20b2c517893123dd251e347867704b75054af5883704b5055e5bb8157160d24f65408de31dfa51ea498d3591db5227e34783f9059651ec34f893c83930fd4290874307ea01ec1d3824f048e072435c867f0f3636ea0e4c255174a009412b824f03921afa31ac39d041a205c44f41c9873a538410681c9046a10cc40b92d90b6e0a1413d845b08a64b4c4a3855d0d7219fc34a8635157e24c231ac39d025a08343479415106e18d43648ac9126347ec90a838b23d203f4568463590221edc329863112620a5431a8b652bb237724a3c58306b524f634e8c8c902f28fc46888cd0b660fe4300873e8e8723c41fa470d947e23443f58a3f14ee1f3c3a143f587ea0ccc1d382551c262e9440b824f27e60e0401286fd1cba038c1038a4106ca01ec123820d127a2234299820d02a62e9459386a908622cfc316870d24d924f62998153050a3744334482f8b6e084c1a68d2687eb0e9c1278025073a095c106853307ea054c1428d2d18762a9c4a78c3c902f205c19983a704aa384c0a380250dfa06041be8385049e510c09682570a661a341069301105e22cc90688b5158e58a454648b583e207bc6a148b39c9e2d5475f482f841a20bc3068afc905f08349069091239206545624817905e205a44fcd2d1d424862417c3a7050a00941ce8257046a08342998d2d1892312c32e8c42902f00941d38257049e083429983f502a50e9e03d835906a20e9c57847eb992a253c6424743882e253ca188c788e7f33b431ac94f190111d6a0a9421106e5034bbf8476874f01f4012820d29c21cfc0a941c7a54e4af415f90a081af0c74be3407b804a035c0e38d03019e01ec60b810b074e2bc412b884b0dfa1afc339863511a211d445c43a7838e340c03d8af1049e071c68180cf004a01ec37e8af104ae042c0698c172dea034408480d72c7614d447886b90d0619fc1a98b27105e221c1d3472f886a4c4a390c43b086e4c321d3c42f074e158456592d30ab618c42428c4d1182591c98a46fd8666384c358cba52be118d696992d908824b3a239d72b1171071e31a86bf01ae33440e38333004a384c9ed82550c6a051c08e95f1029e038447884728c6b071c1998e13040e4f6c12a80250a6a051c08e95f106fa075c0a944a981c211ce14c8554838f11cc1a981c709523c32239c47304ae1c6c2f24473964e071c41786bf0ce62c9c0e385a508e5175699092a50c464cc22d2d50b20d116269878fdb088a4cba239c67319d2071e0e385a901ad071e0e3835906a61a24341868708e614d20e3c53528723c940e344eb990a339461d41c78a6a035c47894e1004a0e7435c868306a209540a38033085a071c2d38d94893f234446684c52baa16cc2ea8aa107d6318a20fc6df25b503de009932e81af009410680f70196290406b8d03083e22d4b3680d901aa08342c485b722e259f44a3966112b5107eb368d4881ef009459080f7029e1a0c19985310d76107a07bc0f7093e0ccc5a2449f8a62009459086bf083f0e7496a8d11083d036e1ce820d157e32d446880db24350d6e96c82cb25ad08be2d983f883ff034413a41c7959616da07bc025041a03dc12794db031214c40e341899a065bd408482dc81ef14c435f81890a6207fc12a80f709d60d4c0a3811d0426095c6c98025041a169429881470066083424f8672831307fc12a80f709d60d4c0a3811d04260094106853106b6169435e8255028e00cc012820d045e06243f481528b4b57c4067963902a50d6e01281ff04aa03dc27583530426051c08e861f041a0d6c76744eb8666) (q (ReplayFast.packedGroup 6 0x307c409855486b717547248601197505f6229844f0952162c2af82cb26464ca499a8fdd2622194c0be426b84d60d42191c02516421b341ce9313264a4cdc36f880f0fbe0c8c5a6868306a208d4258432388a6113c147932b046a12446fe425b804a096a135c683051e114c5a6425b919a105c35082970a1a23442fe8919025a38ba0c4c23d02aa0f641e6854900f60094366803504b609ac191824f03110c8e1ce82b70646157c1ee432386460d6c4e48cb486b713fc30786051bfe1dcc75a84d726190c8e98993371cbe2d6cc2197ab0a4109ae012832284b705541ec807b0d9a18ba11ec15507b20f342a48025073a108c27f8b21048619cc297823c8487108c35e423d917232a49934155806a09ac121815504b60d6c11e814f049e1a0c1478459169908f6121826b02aa096c1ad8033006a00bc49183e1047a00941ce82b707a22d34341835106a608d40968743265e4cc42ea93190bd232ea1e8c033006a090c0178155124609ac15b807b04b60d6c1f08025073a1e3c147823507a20a4cc448353295604b434a855f082211e46de852087a3234414b88cd082e1d0c34785b30bb21434350812d0fb24e641a9435b806600d40178923004a0d6a12dc26b006600d4121802f02aa248c1e9802516425ebc67b85f511721a341a883530d2a332411a812d13ce185a0aac23d07a20d44012814f02aa09ac12b845d06a604b42fe825b2a660f7a23ec5eb0bd249d221ec461183e10f42aa425b873a00d415b8293004200bc285851304b505562e281550be9090e012839d00f609ac590847d0906130ca1c88b90dbe090a261c07b1ad211f2241d7f52b3235a223ec23d04d601ec1e8835104ae11f422e85310d761a0433f83de88fb1714bd785b688bb009459086df117200d41ce83d1262a053c1a88899056e332465b82352552239c68043d18d120f421eec39d09fe2304261932d262a4aa46278c57308612449b28b48848714e4998423d84d60f741e784832f5e1314275807f08ba18d42ac4007847a001c121445d879e2b9c22e847d0a0915661e783dd09065ebc26284eb287200cc0ad807b08b6157c32044eb88c2131cb268c1f0aa913161ee84832f5e50e41e7826b004a13120c4c189051d131627f8469073a130c39088d1052e233426283eb267a105420b44c395960e744608c4f18ae240c98a83ed1acd120e03d83cf07ba009413587530a920d6c13bc3cf07ba17e467b85f506a214cc13d827716f10d6e590830186b632da135c5c90c5e17242ac97af09d61cbc03f8db500f617242ac97af09d61cbc241858308660f3c1358021006600941ce819102b6116c320814f049e536c196812d19f24e0414582cf0cfa130c1659329266a493493c86530602524233ec8d1052e233420b868f0b661434350867d283519062c18025073a06440268831025a17f426182cb26364ca49889335213e17a432984971bfd130e2c19337263a4cac98990a1266645ec03584c3010a03c470b89f30406073c38086410fa91cbe1e7803508c20a3c12787ea89d717242ac97af079e13fc1358025073a0c8c27587218e5e1c849858441262d1cbe98e872f265513ae275812d106113ae4328c4f10221edc2754559879e09ac23f87cb0a66156422e47f7a1424cac24b93128fd7172401a8c1f1b751f2e27f86730a5e127a3a9c5490b6f14bc2db46bd8a621af2135c25704d51b3604983d51b4d11e6a0a8837190a348c36643a9875211e23a6c56500f51d0e4688297119a105c28685b31a52147239fc12d0bf91c6ebd886fc8b6f13fc6b485b6837306e416e470d8b9218ba2fdc5c50bf51bf60128533073a2c8445c92d48d375a9c32e4671a72e300232ec41119050da61b48a208c6b62240a742938d1e0a4a2fec2972f22105e20b8c948b6f117424f86728ab3141403f84628a433944bca8e4c893f127c6cd44eb8b9257ac20896950a160f7c2418670893f17f499f843b267510f6088832a883f3f7c995843d26390fe6009933686c720cc1b143f587aa5fd21e5d68905a90e9e0098e628227234445c82970c220fac28f87b50f6e1f7c40e95a30d59036e06d81131c790e36925930f0ba64cba1c5d42130020b121b1ccf51da2353476a8cc71d8d0d6e590868f0dbe22e4a1088250fba4e3417b96431dc6394c09096811c190a5e6428c3b071230a2149c6911e020a5c71c428f85261f2c1474323893e2b2a180c5830ba60b2c98842f7964232fa162ce4b1c0a272c73f411387ce0fac6fc40db87d20fac6e7407b804a01ec06d811306664f6c709820704aa2e9437e837d07023974c0a8333029e4f6c709855b052a075c1c28257025a2b4c2b093c10d1a08d418082c502a616bc13d845119921a3417b42c5a7821a34664823506020b1423a827b08a617e2180c38d170d0bde2fc8474858b45c45b3838d02ee4e5432a8dcc822701ec06d93c10226093ca6d8af100fa00941ce8b211172538496a85a90b6d085612b8dd28227036c0898025073a2c8445c8cd125a906160e481e717aa1fdc73f8f291625044e0898257004a08d40b8839d25aa01ec0128113046a095c0b8868d030a2b4c13d8453282a20dc0e485f903ce5dfc73c8b0d129e39120f3ce831c9e253c58b41c99d0e394c4a78b1a830b0094089823504ae036c0b8839d0b5220ba0bbcbd5287505c651f88d11172) (ReplayFast.packedGroup 6 0xb6405b86e11e4a4e042b0845d146e080c1bd88c705b511769c0848d181509de03d835f069e0a340c58f250ce6158429a906919d21324a8241c78316158c03d8277050e0a040e3843d954a0d5a0e3c02500f60d7c13b8289050e0a0421e8b2118be5bd4027834b010203440698c1705ba071a135c7f726564af499b86571c11071e2fc8b210bce117445c82b527a609ac0e3445d86f62f04159443dadea0b7421e83570d063d3a21ec04f06961fa404080cf0d62089c33980d30a6a2c9c214849e84ef062c2b18276854b170c13882a488430444a9f8c23065510360728293304109ae1358cb687eb09c44164277881a09dc255840684ef00941fa839d00f60d7c13b86e0881b01ec1af86e107aa212c0c543f5884201ec206835f031614d455583f4884301ec1af840d00ee095437085350eb9103603d835f0dc22c9c792840d0a6a1692206c07b1e4a0d7c1ea86e087eb16ac607427784ee14d42c443df8b8609c49cd89650c6d0f5629a8ce884c338f474c8cf5160a49046a642519f26098437b82c31679080e60b82930a05062e03d835f004a080c009818b2dea0a24143828104a214e40c8833f24aa42d49629289008a1cec161821712a1080e03d835f004a062c144828705020fd41ef8673073a5bd429c840d06ae1e5c9d48565080e0f441ea820324aa4b1485a82dd0586231a206c539032219cc1ce96f527c21fa42b2840707a20f541019255245a4b148cd90b487eb009403d835f03160a1c128c3df041a19cc1ce853904ee48649978abf07aa09421efc33300ee013c04080cf2be206bc5d241c79cbe071a1eec545180e3d221eac6130c22269475742518c1e285a0c5c07b06be009429c82510316159429c8673073a083413b85891fb6486479281652231062e03d835f0a720944012833307aa09540c584ab0eba1b820c5c53904a215942ae86e120d233a45d3950b0066062a1eac07b06be14e4128856500ee2c9c79286e120d2542c67443d38aea57c21e8cca901b64cfa198d2850cc50b6e19882da8753007c147435bac720a1427e433186623f5421f930a8663111421b8fd686475a6c9534315b0c2249c040828e8603233445c88d10ce25c82165c053275a59a404042a188b20a3a14bcb211999089ea8d8227080d0456590839d0229044e1ce812d02261c8416d84ad265d05f6590817c838f071c4014277947e0a5c09b811284d718443078cc88487599c6384227881a19fc1d442038a724cba08ac8b9074d01ee03d8563022907fea9e93d911850736147849903fe340a0d3ce4f2f223a0a0aacad31171045603d815514820ccc9ed8e131b4e053c1238029040e17247af855f022a18bc1ea847f139a069c446866519e60a1419889f322e1069e1ea97af2e4e17e4299827728ca09ec0a9411580f6157c03d8155066604540a780291482369c7af80250b06069c60b82932a7e14143c28ac2834f01ec0aa83330eb6384a08ac15500f60ccc0a780291482369c2e48e13040e04b49ed8257048e08d401285330a6210cc121888d034e305ca9f82910abe114c08a81d7298104567af8293022a305c282953f070a1c3423481cd04064c141358227259619649b6426b9d0a394476094051d51080e10189f3059630bc642826b19aa07e46a7426b97ee3c5c0fc8d14839b09ac5b186950d9620dc1508227039a46540e0922e85431ec453b88f484d7080c4f988e71bc5073636488370fb609ac965937726b64a349b680fd0399069e0aa93db066601ec5208da7029e00a42e48533048614c4709820704ae27a41be81a70542114c18a953c854327a42c183330a6214cc0a780291482369c7af93db04ae0a8403f845b1baa11fc26942a1829e009421e83152955090e12197ae85270394bfd426b840627ccb988de284b757ac641415580f600940aa8da70122006c01580d5004659b467c8b210e36096c331826b0d7e116ca408dcc84d7008c0498091073a29a445c8e5e84b700940aa807b1b4e15944648091003600ac67c8b210e36157cb3680d9019614140be943911e2103c2188641087905f6048839d14d222ac4ab8a7914e222e4afd415582aa05f412d826b049e0c7446c9761051509ae0aa817d054201ec12d8025073a09ac37e86b30d721a0c34a86a506a20d4c09692db046a0e7401a82b705260c04191835b07da29fa1add7911cd639b4b2d8e72864731b4191864318e50c8ebc88dda86033214a3d855f1a450a861fd93b284d7009459088b90d721a0c39f835284b70084019803519f206240a7824f063a0a8467b82750515062670c866482fb05540c4817d029e23644fb8a6a82fb01ec0aa97b10ebe06246b48035056e0094590839d27665ec433988b9196e14bc987817d254906262e481890c5e053c1fa8a6a82fb0fac0be423db0de3b5a0c4c021006600d47af870d19f211fc1588e1901a23a920bece4b163e33aa0abc5212f4a5eaa0aac74d006a00941ce807b02aa1b341e683d90a9208f40c4862f04b605f4127826b02ad05f601a8155079a0f642a4823d0312009403d86cd084218bc12d802f073a0adc1498301196a329463584db064605f41e88451009a4c34325909a8647397c4ec95e6860300941ce815507b20f342a48035047a062403d86cd084218bc12d82b705262c84191830102fa2d343418353025a0d6a1e8c4670952)))) (q (q (ReplayFast.packedGroup 6 0xdc009835f004a29049f9840d02d6582c08980e10bf2108c41c81870b1a05ec2fc93eb01a22c8438380ab02e25d7422584af00c631c20b8c0b9164235e464185af09da612c638865f07da26846624113aafe352a030c07b06be080c78f802500f60d7c01b8b2100c222e41ce8113004a01ec1af8203006e2c8403088b902fa0e7405c8013154a085c0b8828c842f0d5c36e8e210466085a103c1ef1519061659088b901721a3c0c24203806e01ec1af80610172009403d835f164222e43478b21030b20cc0c241fd80fa0a320c0c13716b9044e13e8509022505c61c6932f25764eb456a8cc88227377c59e4061806e308403040b9964232da05bc025066601dc01481fd009202dc03f85f9148201dc36e83330846109446e806d0b5e397415440b7804a0ccc03b81fd051a108407b829908ca16bc4f484250b1901860128013006e0ccc02480770e1e61ac5d2807d051a62b407b837a809309cc2848d4a806f01ec0308049016e093c1ab80132a420cdc19a8683049e170c2fb8cf704fa00dc05282dc816f01ec030835f1e3e01ec05b8287048e004c05c811308c6534c457954e822702e40098061084610942af84852a9d02e62b28060816f012405b83570d0602e205bc07b06be018478f802500f6004c0248061148201dc12382550aca0a1c6e58aab04f217e40c08423084a2d8460b898680c3044c05b8013049e01241ab8683159e0cdc19a95210b8601ec1af85f72a9e33dc2998281006e01842ad848482632aec14e8cce80c30d5c34186890802029c030411380f602dc127804906ae0cdc19a86832a42170c00985f72a9e33dc13e8281006e0b7402c80a708ce117c2ad87788173170c318939b0bed00f693b911925763f6c952803d01721e2a05bc025016e01ec1af80490b86004ca9082030a661584103828304f217e42fb975d0846112c41c86310d2a29ec1ce823502e21a3414a963b01c251a47bd816b2d4e044c13586c1026250ec3b8865506de33f2103c5c30c6202dc024939b0879080e2e180b7040e080c552939b0c61081e012839d00f60d7c11a828304f205c42fb8695265e4aec99896a70caa079a101c04906ad071e641984b169d02de03d804900ee170c5208aab016e09e400985f9084620e40c393b50c5d018e126806302c21c5a0c0c0771482170c2fc85f7084620e47bd81810c620ab427c41b9841a062e2998c0e816f01ec1af820300f6012403b8aab050e00942b08d78809301ec1af80491e3e012405b807b069e062c14481b88317004c02480b72a4201ec1a5834f054a01b421185c308c605661e7862e816f02dc03d835f1e3e0122098c6c1274e1dc41b78cce816f081c024807b06960d3c009835f004a02dc09882890502062c0ac8433073a1e140aa81c6826305040a18dcb026209c411383df08c5089e211952100d904c6012828d0bf204442119521026201b205bc2070092050c03d834b069e004c52080b700da108c2af82270502372c23193ab0e19089e0098049148201ec1a7834b016e085e03684230bf1081e2b28048838f4cc4997924b24ee0e34a48404980f601241408289002601fc1af82070316071a103c0c70bf1071e569878503cd062e46e85f882b311342fc41318b8609c411982ab143901260c58b2700920174240404980f60d7c0c58f1d0316009403d835f0092071c2b9834f025a081c16e8303073a056445c8131265d081e346839d15a622e4089930f213a3f6c997924b02ee1d5c32a8130838f170c251862e8317071c0c542038ac214ca0e3cb2700ba103c2e184a70c5d062e03d835f0026118423385330ac2156c42941318d1a4e9c0988d5882b31a342599572816f170c1fa404980920f8403d812d0b860d7c66186950d3501260098049016e0564231413197aa1a3412d93a70cf634846a685d11a550456285825a82272c6c5c38d5903de0e3a07bcc172a7d02de009948d0092108c2ad80b681df0fb464140b780f60d2c1a780252796263c146829907a50126a46807b06960d3c009835f004a0124210828d016e14cc23140b78092108410682070b86113c2f98d7b00aa2b4c12840498a66119a009c18b0ac6004a021c6a92955004e03d835f038e004c01280431642045436f8f130092400cb7a8289050e0a0485c92cd00ee4964947804f042e04c40409135182e0e9a024c025038e01ec1af8043022a0ccc5908c5f0dbe004c02493491e4a01dc89c824f27e6582c0b0919680932c8436f843908864d74942936e808701ec1af81c70026009419f80b701ee5bd41448287050201dc1ce804307c23054180931d249e3c2485092bd24f6085c098886707f1010e1ce8473249e3c2488d90a1257a49ec9898049058603bc10b82e304761cc438287590086506418540f7804a01ec1af81c7016e1b84009818b02260f84101824f00ee0d5c1ce8687044e21bc20f85a701ed089eaf6862e8407009403d835f038e02dc089818b040609541a4822700f60d2412381c703160d7c520856108162ffa101c3e10dc2004c03b839d06023f7c88d8c15083e03dc2d681652435044e03d835f0dc201ec1af81c703160f5494285a720d102de03d835f038e00941a580b7009e020406780d30dc23c94009842f0d62044a05bc07b06960d3c1af81c70316009413b827d270202dc02a96870ac202ca05bd3810026) (ReplayFast.packedGroup 6 0x604a031c07b0026553c01b893500ee60541af803d0a66108c1e785f90502118a021c1f900e100de03d80132a9e609cc17401380f60d7c5908cc9004a00dc009807b06be010c03180b7015a048414b40ad84ae1cf469e97772ee6092c20186850cfe0ae405683ca82432c8445c80f7167a0bdc18397132efd02de0128037164201ec1af8013008622e491f829701ee02dc5ea8b3d135a343205bc63b16fe23ac7254063804a010c1ce807b06be00dc59088b903d61b7c17b8c5f0c124cda021c037164201ec1af801304ae0ccc0fa820300861cf469e80630dbe02dc76e8ee31ca62e1c2dc86912c52580cb3d40b786662c8465f80b7070a331463889e9190632843488bce816f1a743648837107e1fc43be98af16fe2d44c6b944d052a11ac1c0817f16d5018e009825705da290403b8141133a152469e8333006e009405b804900c5010e009820303ea00dc590825700f60d7c0f586df00863b747718e531b8207145c38121052a635c3f98126838b18245908e530d22202a021c07b06be080c0f5801304ae290403b83330bca0714119804300d9089ec6b8e4a838b01ec1af801304ae00dc0fa820303d617941f08b210dbe0bdc0e2838513d2071a0e2c25705da290403b814106662c841af8929038a468c113888d105225941e6860921b236e46b5846b1b31080e03d835f16423334009825700ee0ccc01b807b06be07ac101805d045d08ce1518120845f2c845d2837d07020e1414a82f72efe20dc3f898d71989089e34e977f100a20ec378984f169613645a84203a766004a0fac025164201ec1af8c4a83d734140094063889617e201bc0dd0027009403d835f006e004c59086df00c60e7445c8f0b03d63b64a1e8ee483d700dc0128013164201ec1af86df00c60e7445c81f503d60bda0facb2111721b7c1ce8f0b06c507ae300933680c7009403d835f006e004c0318121052a2c8436f8cb716421c646624121849e0ccc0128d4b06220b5207bcb211895018e5908cc901722c8436f868f164232fc300806310162cf2031cd530a2e2d1a009c013006e009403d835f00c632fc66688b919921a345d8406380f60d7c01b9865040600dcc3280f7002600940318025197a31240908603196904860f586ad103e1df409041eb871230ca090c2bb073e19143238c33292e37b4490892503ea07aca22406380c6181c31f839f17e62342031c8cd00c6266207bc07b06be1a340098037004a048445c8be50d1a22e465f9415106e5dfc66440639bf618341f98d468027048403d835f006e32dc07b8012807b0ccc520807b004a0d3c0a1814100da070c01e401380f60d7c0908cb7006e320c0098077046a08bc65f401380f60d7c0f38013024232dc346812d0aca018a090c03730ca01ec1af868d044e04843574227806e2664113860d1bf5089e65886071bf5085e03b8255048e0ccc52080251072261c0bd8c172be202bc02041e78666009412782a714560c446a54061841a079a01ec82d055e09bc6a54013804a01ec1998061006e0d7c346801300ee0a1c01e8dc7190632dc07b8cb7156a04dc2b0806284070484b33403d841a00f40f3c3dd039332dc07bccc90157180465f4061ac1657c40f0837c807b1a345b84013806e01ec1af80130ac2156c096868d1b8e320c65b984b00c65ef46f94013806e01ec1af80130242161c666401380f60d7c012812d0d1a0ccc01b8b71190632dc00980f705320df42ba855d03920182009c07b06be1a3401b812d16e232dc64183330e1e22341a78013051a01f45d2837d070a00f42ae80ab039337cc0c2c3ed0cb902ae3468063a8421f74a068c7107da220cb5c40618d1a229c208880f11320fb4378863f16a2613c689403d88ea236a01bc0370ac601ec1af80250026018401b803d049e2c8445c839d0a664cbc92585650156018c66640ab804a2c8403d835f06ae446419b815b22ee33240b0815f1fb6486403f82892de614143c24063964222e40968c831296174c32e4037804a01ec1af80371642072403080630ac202aa0bec28905ad02ae59081130d1a22e40558cc882ef07bc55a406396421a3445c839d041a14cc90c81c91406285a030c03d049e01ec1af8077025a01842af8563164214cc2c183b524a64dc46668cc917aa32dc2e98c830a3e1ec43638cac80c301ec01e824f00ee0ccc5208025006e2c841af80130d1a044c0318847053e01842fc8281039205dc1c28cc506fa05ac5d2805d08c2158427c8c7110ee05f464141778ac205da030c12d164214cc6668061070a0df45d2807d1b2d018e01e824f00ee01ec031827d0be617c46bd805505b9018e03d835f006e2c840898013084a00f412783331482018c2298533051a28c42b08c83039205dc1c28c71198a0df443b816b02fb34fc65041779642044c34681e7164202ae0bb863b0589018e009842500f60d7c0098037007a093c19980771482018c14f80ab025a2c840b8cc830ab60e92089ce3d1ce2253c58240ab8d1a04b459080b9199a01841c2837d174a01f402e828d08ce205472b8d7f0ba638a2030cb2100c222ca031c38110da2e9451881fc80c32c84501403d804a00dc590801300f60d7c0308063073a22e4055835f0866179c1a78287050609e470a8f1f007902ae012807b06be00dc0c2806380f601841a48279050e0954123834f046a)) (q (ReplayFast.packedGroup 6 0x295c65f8c71196e03bc7624061813633841af809b049e01dc5908357066e056c3439773066a1a0c009802500c2071c1068cc901560f741b9817c838f1f840be8131051a0c44369839b0afa1b42098c7fd0da501861af809b049e01dc5908357066e056c34397730026009431893811b020a2403082950d0e5dcc341813105120c6c10b8c0e81cf182c33140b182aa2bcc57f97d315e9026e0e3834f16420d7c07380b1004a0b5c593855b2dca32dc638820d18962ad40aa8b3d0136418c82d85d320a50b5e0e3812d01ce0d7c5908025189632dc16acb3d18e2320cc2583ed156a07bcb6141c7838e0b5449a807685ab2c841af80e7038e02c4012801302da156c29982c5841a06061528c71156a055483090eb013606020b6c185021e0b54574410f854a07bc162810f1c4e2d746e78ceb170211ac0b6809b13e90b5655a82c5826e003459e809b18e10ae60068f1b02c2409a073c013038e0d7c590802504ae295c2ef85e50cfe16fc16f83e1057204b402e9257028e04fc5a0802b090e039c28a856729da15f418186d5070a312c641851f0f721df40bb83aa8573095c2ef868706ad09461288d56838f071c0588b2106be04b401282b30ab614cc106823302aa3bec15142b3825a0e9464142a9951a2c4c58685171609071e0128b2106be02c415281c705520ab658b81ef05fd0aa605881c7004a2c841af829b0549071e1af8b210162009415281c719920554299820d1df608ea152cb47158e344c6c48d20838f095c2f283e116420d7c2ad81c6854709ac6644233841a08ca14dccb70d1e05dc11d429780ee061c41c40ab815632da058ca7b13e21ccc05880b3051a034400f827483fb1a3417485b5282a5084412823d100e50343f7889903fa18946e740499aa6344c69580491a86296c69c423d9d8a08f213bd4490da5090e16285b50d1a5054412986f100e1fbc44c862515ba373c14d824284e75bcc9e386d08317056c0c541a58d821cac55a8155034909c65638ccf1a72012447c41318d1a1a0c196859d0daa0e141b58130846708cc5a3426f96a22dec5ae8f1716e9099636091890efa44a41324207ac52081ca0c425b85624fe407080e504b509ae0aa823a84b733c436c42519a9a35446898f171a4108ee360877d22522cf2119cac71a260124554422f8c6218cc2e4848480ab5a3402a8340842f082448d86d2840754a4368416782ce43847bc8161228d07fe834809483eb0f6431741ebacca066636986d10cc62224332403583ce091c0098127006a06620f3c013035a18c4319867f0a961b420d6c2df2c7506660cc81270cce19fc6df40358cfe1c3401a86308333049c3058738807b07e401e4185824e19fc318862f006b19943318e19006a182a093c2f10da103de0098199073229041cb866319ba384c27387c3012a198c2979285080e13a201ec1ef150900de13c95ee802703dc01e82570026295c6828037015a29aa07bc02500f60d7c01b803d04ae295c59088b90bbe1a1cc308d050bca0e7415b8185024e1584b6080f7035a2e1c58d8d011c1a026c83b41ad986a2ad46628cbf03de288a0c2c2570b822f446d8808d064622aa093c07b06be009401e9861006e095c52b82b7164222e41ce820d024e29440aac1f903de2bfa093c20d168e354c66780491b3d00f6012807b006e00f41af8154807b00f42b181f500f60d7c5908cb7128a2ad201ec07b06be2c8465681f5004a01ec1af8037164222e401e8cb680db07e4c09403d83f2229201bc013006e00f47558025007a2c8401b801311b24e04127831d05ba01dc119807b066629041af81270ac6157c03681ad078657c472e818508660a3433484ad08a20ed441a9372838b354c58997651d79061601e8013006e29aa093c03d049e01dc009831d05ba015411981e7006e01ec1af8b27028e173425f403d866629040938db3024e30840938565007a008401a807b06be1a342b1855f006e0ccc0c281eb196e320c37781fd025a01dc11a8287038a0f8405b41fdad2a147c1f68de8807b049c01e821683d7061403d835f024e15943468c83196e2eac208812d00ee08d453f41c580661aa429981ff08c5061603d835f0d1a00dc5b84127824e095c2f28a571176141a093c07b002624d403b812d00f6004c093835f006e1a343598b710283320c65b818518e1049e01b83331482004c03d80250282049c12b8a5730c2223420680711a75049e03d8013028200dc1af81270ac21994331855b080e33441418077025a2c9ca9b906918c2313c37683a482830a1cb8d87e900ed049e009807b126a01dc03d835f006e3c945938539085a41a46e38c5e82431a3cb174063b0d601c42ba4049916a2b1a01bc07b0666004c1af8b211a0a012401b824f063a158c2af807705ba1a340d6837d076a0e145168ccc806f012401b8c208093004c0318049049e0c7403b82dd168219a427785428093004c03d8935004a00dc0318013066601242fc842500ee0ccc52088bb30d601c45d289d303f9018e009891d002600941998037009217e403d893500c502de53f98311d3101c607082b310d9018e199807711762c9c2068428806f01ec009954f22fa0ab401b893500c62b4c03b835f004a60545a080dd14821a345938ccd00e21994181827d0bf21094073866309de182c68f887680e32b1c6a18d2b116a) (q (ReplayFast.packedGroup 6 0x49c0a38035164200940994167864e13f20a3c03504ae3b9c7b08314824f012401a81470ac2536c70e802516421a5c01a812d049e059a058cae928362bca024c0350162012405bd17914d5012601280b1006a1584106824f164202dc65b804902da04b409341678aba059a0b6c68f02ab05540e4416784e2071c0aac1a50606307205bc0b1006a158459080251dce0af429a8c5f025a02da07ccd53162633ec75192411c9502c6058828304ae00d45908025028e5e34a7480f8828f02c412b80351642050e012856101ed05063ba8180816302c401280351642158407b81338d6603e2093c533190605544c98ab481f3083465b8533012a312c6418155156a0fac09b921f1e4a43aa07bc68d01df0a8c024cd2b1a420124bc840d78d1a312c0bb81a6816302c434385de816300d477380b10bbe12345908ee70a6a3d842ef867f27660b2c62f8bfb232102c601a8ee70a6a0094590807b18be02c405bc55d041a33241d28d8a816300d47738b2100f6317c012820d199214d4024855d031a1a446c5407b8ac200d2024cac7026e348201ac04900f605b402480b10666053c9ed8e13006a233c01a80b1066601240a793db1c262c8412b812d004a02dc128856302cd02de9ed82570ac603da058c04900f605b405b8257046a2c840588cb70d1e03ba05bc0b7164201241ac812d028200d4024853301f20d446d580d681f32c84012889d06d1035e01a804906b2050c0e683508163012403d8035009202c42af891d1012049c1a840b181ba02dc5908025016204b44de80f8816303740248b2106b208d44de8cb718e2320c1f680b0816f158c01ac04900f601244868049006a0ccc0a793db04aa384c05b8ba527e502de05b8049006a4f6c12b855b01ee02dc2ad80251642012401a93db04ae035c3468333029e384c09682ad0266055413240b7835a01244868567016e00d402493db0666053c709825504ae2c84012868d025a2e941be8385302a094410382ac816f00d402493db1c2604b412b823516421a3406d80b7028e38f20d6c04900f500d6024803500f5036e06d821083171a3ca73418184061b4a0b6c0491219051e408880f0f6e1f7c2ec86770b66147472240ef871603bc638410fa43a292ca0540d79aae35346a88d131a56265c69040ab880e025429784ff07a100d64de8147006a01245908025021e14cc055816d049e035a055c533164201240128cc902da387465b80ab048505b6106812d2b5208cc59e8ab518e2055439b4147937a009402494db1642043c106853303021ccc059801d0315043e2ad8049121a2c840a38049004a043c096870f02da093c11d8af082db098416a8c4a821f0094590814704c200d402494db1906043c664816d0a6a101c5d58969156905b66af816c821f312c641868d0552204408781ef026e1ca457741478092085201ac1ad009200d41a68335066e051a01ac04929b6079c486803483cf01241ac41cd866a07320d6c049121a089c02480dd035a053c10981e703f9084e0968049029e2c840128251055a07f4109855b041a14cc0aa826f02a60c1c14291fe828f051c11dc04f051d089e4de8049029e0d5453d81ad10b22c84012855b058906b60d680dd009204b45908025121a1a341308c8318e22044c2583ed2f81085e43f89571302293451081ef16ad07f60248350835b01241a9403594f6095c0128b21006a0a9414d8cc8824f049c0d68b36839350540aa9886838f32dc3479415156a1ddc45a83b080c71c3c03141a7847633220c6c26b104d059e09981f9034e04cc34682648137295c6ce8028809301242af809a81f31a34664825102662c94638409b86be026c056cb210565026e02480ad123a157c590835f01360124056824f06ae0cdc0128d9d0a66056c3418013199202ac8c9913702be09cc91640ad8092157c02480ad04aa037c590835f04ae0a0c14382350136199407c41138d1e0e2a07cc533196e02c43308df301560f22058ccb70392176a056c09b06be0d5c19b853302b60cd4341807700262c84012825b04e6303c144804d09b9026e2b1804880c3059c5178659218a5c72024c35f1642009404d824f19c2018409680490162083405680f9164e14cc12896e502aa487c8f2922d0ba6044a07cc34b049e004c12597732766223433f85bf00ba54e413689ab07960e642bf890e815b2c8404d8ce106be085c01280b100c204b4056869701f102b60569257276503e61288133199231c44768ab48163156c024c061069604b404d8ce1049e004c1af8b21004a085c0e380490d2e02c407c4049964200940248155041a04b4bb993b30cfe14cc02e95391df602b4058c04902aa02c436094190e560e1456d40f9a9c21a5c0968cc9031a32dc05582d70866508411e87dd01f207f40be91b9009650543bb820d18e201241848ab507ca0554b5e915123ee3e1c08c8219131107f69c0826d0a8650543bb820d00922ad40aa829d0762418c50d91f0838f085c030812d013633841af8b21038e1a3466494210226503423b860103f9071e0098b21013633841af821700c20d2c096824f004a092cbb993b30cfe0f8402e95390262071c5d283cb04da0df414a8543070a0b741818cc9044e1ddc1d68c4a844f1ec43f884770a3e089a10bc09b19c2093c1af8b21042d0b5e04a84ff0a6e4de49b342179992) (ReplayFast.packedGroup 6 0x10cc26396ef012622bc2af8339030661a43cd81fd299e1aa43558e1b023619441df81c70cea28fa0e3c1c724363df448f905883fb3dec35488010d7d060e0c1879b19b9079eba5952d0b7a0eba0e8c1d10dae133ca9686630cca5bbc2c0899483a35f4438f86d6838f235c88c40e7958a07c454f8d4081b700a415a405b9f923f3c29e8f6c80af159406d9815038e071402d80570392157c06d81cd0b2e008404880e70cc633740bc804106fa1a1c31741c78ac6036c0e6952d07f6157c07395c281b7158c0e681c70aca036c3af85bd2bc6077a06dc1cd0aca001c0e38229046a0714a25802100a2157c073954f03be036c2978ce92a6e41a206dc00726860d0c6be80db14fe36b20e6c0291c29071e2b181c683930b3433241c7926a5ec20e2c229000e098a0e1c565156906e641f8790835b15c428689dd17ae20dc41e87b10fa65c3ca0d41a7847206960038ba0833f10d41f840fd81fa5114a5882bb091e01320c6c1d703b25d6a0c0cb63090905f6bd6910482f700c400e826282ef499c260926e82e3099c42a863f0c9105b651792292462195c9004155a862283cb8141538ae2053e2c98a0f2f6d051e348869317c1050eb29949a8283143c1dc412784721e5208ac5c902f6070c12280a50681044e5b1848a81f30fac5e340f780b6098a077c6670da61b440f284e681af035c4c340eda0e617bc85340dda63a17bc93d40d7855e264202ec31f00ba343a05bc13b115102c60168af6815b001cab540ab85e60742051c437074502860df80ec80bb0e4414f88df27de23fc02e958881375ab45b1407b81e2028203bc161229901c62868d6e80c718fc58a406188060fec4c3405d89961b5a02ac05500ed01266898d5308d634e201bd5872cb100d602b82d2804b324c3508cbe802718cc317867f0281001e00989bd000e157c0384007802600d452080070f86004c01b8071000e156c2998025009200d404d923f0666053c1278a411642017403d806301465ca414f806081470e5c030405d800e2c8401a8013006e1a9c199812d022a1a2a024c007247e1c3c593803500ba01241cb899e81370e6443b407b8aba02aa012c0370e1e00d4199802504ae095404d8ba530d500960128b21006e01c42ad81770e1e04b401a833300f6026cc35816b0d82204439587b7016222d40cf409b9642001c00986a700e200d419985c30d1611ec2858c83196e60fc638407b806a001c06e850730f501c6056803680c70a042f8846280c309b461b85f8809300d4199814f049e001c3538a410c9e017468b8ba501460df41cc890509ca10942fc828108c900de00380130d4e00d41998a411c2601dc5558247049e00dc13c93f300c201240bd8839130a54f45b185fa80c300d403b8255048e29040038aed0b8a0a5a024c025006a01dc7098287155606e4590803500ee095c346800700261a9c199824f1c2600dc9f9824700e24e2434585b105060a1c11a8aab148225043a4853f196e012427c806307c2119cb6c85a319924f5c03085d680c71a34a734049806a384c03b828704ae001c35383330c9e14d438981fe806b001c478801300c6157c0248035004a01ec12794db0a660834a9194e1009e054a03dc00700c6012459080250a6622743e1802516420124641869101dd018e0098025009229bc0034049806a2c8402494db025a05c2024c5631642009400380130d4e00d402482570b7661ec66195ca8093018c06b4035806a15945908c71006a012464180070692157cc258b4f307e0f84c3d8cb6809300d42af8b21000e004c6418049196e02b41ab8235006e044c1f68c70809334140034035804a001c00980350d0e5b643538ef50e1617da01ac0070026009437980491642009401a824f04ae03da01ac0251642012401a8cb70d1e03bc6418357025a0554bc88d2a80932c840098007004a018c0248257049e035a031c6a72db23bd42be870b0736172c27b904a809315842ad80251642001c009803501ae012435383570e1e1f840be8b271a2e04b466493cb042e018c03d846308ce263cb6c86d311120a3203dc2610ce6183c07c8f311905018e00980070d4e0094590803501ae0d5c59393cb025a085c024870f0fc205f468b87490a6a018c230898f2db20a342be8a3080c7004c00385a12db1012635385c32db21544aa74035ae72001e003835f121a004a003c007006a02dc01a8049000e15742b2833300f6018c1998a411c2601dc123828300e20b7c6bb407b8026001c3aa8034800f0124590800700f6093c03b855f056501ee024800701363082003cb21004a312c590809b00f600d42b080070d2e0094024824f00ee04b41998b2110221b0441287290efa1fbca14829502da50641c2837d02d607140cf8b0d31ae2c5a053d40f2055026e04d85650069026e0248333006a01ec12783412b8e01dc0538ba480f72c8400381430069001e0248257006a158404d80dd0092095c1998035148201ec2b08ee70b9e2c84012833f024e15746258cd7052a0aec106853902ee04b424781473096146c3da87b90fea1df40b691e5000e060439880a7009e1c14830880d1f0906065d2959506f9051e7228e4b0b72051a0bbc691190505b650b8ac131ae26c20a3ce451c9e392c099c6392cf5049e520807b06661574031407b84ae0ff41ab4049806a1594009807b0092))))) (q (q (q (ReplayFast.packedGroup 6 0x13c00b91e70002012c10585a924d9012e027800b002e479c0eb81d50096455c106816107761ffc87c404b809e002c02896f52782001c10a804a80a3005c8f381d522ae002c7ce816121f215842a9404f8016005c0db91e6802b43e40b0815d22ad002e0059265002a038c93691cf20da005c8f3801503b249bc027915703ae498c03380f1010a01449384015802a49b2028d2731aca194c0554015801649940279157002e479c00081031f3a058487c95450002005c8f3800b24ca0054027915702063e740b090f929c60144ae0810080a3005400b91e7009e455c000800b24ca040c7ce816121f2538cafc820a809f005c0ae91e6804f046c77c40158016499400b91e705224f14936400b80161104938400ba0da005400583031f3a019424b804701e2005c8f38eff048605bcb7b86f90dfe1bec2c787030f5a385c40684e103220aec32894bb186206f493182eb291e4e52005c0151f3a4984836807b092e1ea40054015a0da009c028804f246643e493885d3092e011c121806b0e621e0c7f6801507ed01ae24b80f1002e479c38287a91c2e137c0c881970b1e072c8d4402780020204836849701e249c493981ff0f5251c44518026802b005409d82408097052487c40178002034c7ce806b22ae057c93690f9018e040c02784ad24ce499493583c5086a12d400380fb24e204248d48119002e41b40ca849700f2385c04f80a100961644384884524c21eb44dd401780d6455c0af90f901a63e74027800124da040c93284ad24d6031c93383c5086a001c07d81092352046404384b50382019c00b804b021a03f4a66404b80d6455c0af90f901a63e74027800124da040c93284ad24d6031c93383c5000e04248d48119010e49c40338eff050a48cc0258fed0f021e1c36d830f06ce086c10e86a10a464e7200bd2710002123c05782bb01fa0a14b2280172466496c1f683ef04321cb207ed27124c20a2c32c80fd05a2280200bc2852c8a48cc92d804b0ba6086400b410d810e49c4930828b0cb203f427082e505c21e9c931925b0e3a08a416894fb27f1042608e814a813f125c04f406bac16034c7ce94e124da078c000815b003a0204229926700d6116c93584b501f649c42198033005600c40819265235243e408b8193037e49bc2c8807920da0424a3592628213021c1c2897528b2498492d82f5059e59fc4c382b0820711640298499050a3032080c007029103fe1e283050831034e03a81e902ca43e4a70882280f3125c4df8e16804f49b42299266801714949394001a4da08f493580e9004e499c07f906d00020424930800b24ca125c9388659033e1ea4a388d6506cd002e000845902124984122823d24d649c432c822a800303fc836823d24d6009c93384b50002034c06880cb1f3a01e48f3891524c2040c07f8f9d20da091403d800101fe41b411e926b092e499406580d301a201e48f3891524c209143d4800b09b6199c1ae8c5c801708f4935802724ce12d4122800a80f307a403c40ff800203fc0808079a3ce08ec7ce402780f2009c8364079800249c4b279265048a08f493580e9092e091c930810d02123e7403c927303ff12e40ff4079a3ce1e9c38180790465091e000964f24ca08f4935849724e2091418186590456114c7ce8103048712e4939422b8cd23172081c245047a49ac074927113a21964a564001800208f4935926f0b22479c083810d05210006937800124ce009c836927302064984084810d019e08aa081c08500d608f493584b7048a03a417384e30f4a1f545e681cf0485009e08180ff05210006000802720da040c1234027a4de00040138f9d0212091e93082e724e5009e11e926b096e009c930810d23ce01e40b290f8804f091401387a900f71bec4e8407980ea033ca2a8822800308f4935926f096e0914000906d01fe040c080926100163e74032823d24d612dc07487a5179a208cb0591a8804f091411e800b24d5000611e926b24de12dc12280e901a60214000915700ce073c3ea8246800308f4935926f096e091407480d301a2032c00091e7020e275c7ce9261007601e437f87ad001725549384001810a08f4935926f096e0914068824f0efe009c032800100163e74084926104a249a4249807b08e20aec16182bf0c3e48ccabf925a84a301947ce807f27a5093e122823d24d603a406982478f4a137c24b9265239e49b2122d26d047a49ac069824524e211048e79264848b08f49359267087649c2121d1a92c16455a11ec10b02220a4211dc82302ca529487c42339e7a43e2115d1e71f3a208c0b2945521f1089e3528534843f243c67841338b7204ca10bd307043e45d210acb2114b9084e1098a91026e2eda109cee9026a2b32108c5712e2a2772095c6850d0e04aa0a3c68f028d081e0ad8c0e8407001c5cc41ff8ca613820fec53b0b050716a9681c483cf15342c141d1ab864ed491041c983f2342a0c1c13b2e7a04ba02fc05f0cc5047e49c838280bf024c263974b0b7a295ca9696ef079e017c0c181d1023e54b452b805f0b7a07220e8c427083907260e88939039107461248912839308ac19e41c78392323a08fd74b2a5a060c52b85bd00be0f3c04981c7023e35d20e3d74b2a5a131cb778a57049222bc6478665030e0b320c1c1e72e9616f4a968a5703a2173c3d58249089217e427d845508ae) (ReplayFast.packedGroup 6 0x558450a4099836202a405e855f017e032404c88fb0426082a04cc0a50152021c0458089193a3c4404c91b305a20b3caf08f0f290e1792109c087011602141098a0918f255841f695da84271a3c04580850426552c4e34213810e022c04295b50f8e1e8424e83ed1201082e0438a27141630644e740c9810e022c51281ff13d502fe2af80bf148627ac10d820a817f157c05f821b0f9a03244e3820b8d222092064c8ef0ada23ca05fc087011602244b78a09185a31e4bf395d0817b02a415d80b5017a02fc0608087011602242af89250426082c10e896f135e282461695d101921dbc3379584843b021c04580850112086c3ce956f043a2572109ca4304262702105c1b10abe249405280a91222082cae382a7067633e2105c08b041626a4b0089b6845319548ed421d926e08744d44225810e022c044897d14e6254c50c821d94ce574210dc08701121da410d896b144a57444a1421b8ed2500c043808b011256d42a3837112b1084e043808b010a29cc5128a052ade562ca4d420b81160214ab781a70f3a500cb1a4207a0e242dc2f790a4833b5f8cbf8938e81eb40e482885eb209d0336acf874b2251029e0ce8563033a0754438852d019a24040538843026e156cad888ca814f21c42968561014e156c0438085027656c407a88630f721cacacd40a7810e021442b89a7014e566a0eac1d5033d07feaee956083ab075443e819d010e022c042855b143e1f044f241d58ac606760ce80071216240445881d38116021cab087c5281a08da0e5c55f10b50676480855f12222124043808503e204dc0ce81c78e4a5034a0d8906838326cc46240c78ea2021406381c120de17a483a40c78ea2021406341c1810a17ac2f690a8834f022c04280892b7e55ba0cfc00711c1065e2ad896e832b18fc0d641938292008c42e911480a30144556813b151d0636587813d1c8d062e0038b96812f019c04b41778f9e56920b7c18d298100f601e8b4314f902de05b8c8882471a3c360818b0ece19e208ec13b0ec5045e35281d0813302642af8da0821b636c2434109a84e0e72081d65d025d009634c8024816300c405840ff8586620a07ec691140d03ee0e38a5681e3157c11740ed8d4a60a4439404f8d4a2b3c02740c98d821dc452a836d2ba215e433d822531461d0205bc0b718f1031e07690b8815718ec108407781562cf2033d65d0f9d0166296887080a7157c53240498ab6605402480ff009201642ef80f1302a15843d580fd018e3b2c08480fb00ee1aac029859f0192173c32880070c9a019c30a87e50f0e316421f8f411e8e208479940678bda019c86e81631e6d03f602c85df0f56605407880c900a61584084810301f601dc628843f01fa17b42f48f6702be3dda081c0770206105407ed815009203fc00380fc820760540038563042503ee2b080f100a6605406480fb020504269fa815a82074fd40ad83dc81ff15846e4407780921584c0a8dc901e2014cc0a8561019203ec9fa8207302a0cc407d807701fe01642ef8283110d03fe02980c9241205947e340fb800e193203bc053302a0cc42b080f101923cfc87393f502b603fa02cc56101e260549fa815b01f603c402485610d0e605433f953900b216fc8d185bb091a1aac029859f0192031c1ee8077001a040c0848f471e66149c08685e91e95043673a8e5908d63762084c5cf0ca22182081cf3f21ce03fe0b190c280ef032402985bb302a123407f80771f3e3e0203bc16500ed03fe2e780c90ac2605402980490d5603c42df91a30d0e19fca9c805907ba194407f8165087e247c15c40ff81921584c0a805301e216fc8d183dd01fe17a47b3815f1f1103fe00385bb01fb158c32440fb8092605433f80f10ac21a1ca9c805927ea16fc8d185bb091a031c76586ab00a603242e7815b07ba553432880fb01fa10fc5f788f70c3903f69118163230903ee7c18f4102be3d72078c0490bba19fc35b85a701e103d6a0d915b07ce3142078d8150bba001c063856105f65b3419885e5046a014c33585630d6a00d40a4821318a209345da88a91ab501263318563018e158459080f501e2001c02998150192052452e853521d6303c0f7812328d6012445e88df25e903d62b080c72e962c84003981514ba052429a912e81e32c4c57a846b15b9014ec0a856106b6177c2f285bf00a61022069c007042903262d58662818f1584c0a8e108157069c65b40a1800e2e7a04fc57116450276a96802880f7025ca0e96fe80f31a443498b9080d7001c5c94067a19217b485e4051826e04d45c8404f8b7617748e7897a80970d84bd8401780021ba4770401585860b9c32a809c8017157c2c14001a4da012c836804f1f3a002c935801723ce00042d68015041653740ea926f22ae0144219844f08aa499c0bb92650a4e03fa028c04f1f3a005c8f38001001649ac2d68015041607548ab816121f2083406686e4802b005c8f381b5002e479c02780151f39013e005926b002e479c936845b2c79012e00b91e7036e002c935801723ce0004025820b0b5a49b2025c04b1f3a0194005926b0672499400b91e7037a074c0ec81d703aa46a4937926322ae021c0b090f92a76154c930848f094a03d41729269078e12f4064846e8097002c93596f508b649b2005c01723ce0004005804f00963e7454387330ac2206c18c820c8097)) (q (ReplayFast.packedGroup 6 0x7c35180031412232c0c189c68007001c0018087011607fc46240038006003c2b2808b010a022434981d31122268c407874f0f420b1cacf849b0606304c4ef401f8abe242c043892f122230644804011827631e2007c00f0abe25aa007c0031116003c0148007010e022c0428089116e258cab087c50f8e50343a7955512e2259c66d952c801f23a4020892f0082003c477839d01160e247838087011257ca007c8ef000e22c4001800f0ad2004444288e9010e02243b595810d3a08d411c87512e72245a008c041125d003e0428089001e004400f81b120f9007e00880410006007c3a8803f0132029444d8571112902960208011003e1d4401f8099014a30b42b8893e814b00fc00f87510022021c042808906de1db43a787f5014a45f45199579059256e451340a58082004400f8751007e02642b8808701120dbc3b687f50ee245f44fc808b0112020a04cc087011602244ac836f0eda1dc43fa917d14da020e315866d0d8100fe0208003014a24bc2b886c5007d007e0208003003e00fc4978087011215c434e893f1a62259a01fc0a90105007e2f3949f0022010400f803f01124a8c2f492a6803f01041ce4011801e004400f403f8d8a24ba00fc55f0339004600180110c5a4e6c4dc939b293e031a008c1b1001f000c04c939b0082021c042800f01b6073415b80d1046226e43a8949f003e004405a80bf0bde00fc81c4011856e08c4a248087010a41448e88083002202942f18571017902fea248e212736021c05a85ef235a469c8d586570d8a199c53940b5856e08c4a248087011602140449045239a004436285e30169007e8f091af0bde4752007c0990082000c0438085011218b4007904d23c2007c8ec86630446470432b8a7312fa254c3b5869f13f9007e316877901821e6c3cc400f8132000c9cd8087010a02fc0078e1905ea044400f832b01da1d4407a80c1894a5792007c61f001e19943bc400f801e030c0608087010a40e4828904f207a54542f581ec817f026431680410006021c04280bf20923bcc8ee80c90cc604241118229237d032602080c8817f02643168003008203c405f80fb144e1a3c06440f181e2198c084ca730ae227f2078c59109b603c4066898312ba15b423d896a81e3223c456847b0ada225a066c0850112033205fc087010a02240844099810e02240ed91b7017e03c404c91b4821325bc5218c2d113628d4ae8959d2b3d026604480871dde010404c80c881e3129426380f08133076c043808901310326043808912de290caf98c2c817f022404391bb008202fc5218a330d8a190c8d881090ea102fe043808903b6000c01f8099236902a60438085011225bc5218c2d113634c4ae8869d0eda1d443a780ed2b3e28d204cc591036e4662041c087011602244b78a43185a28ccae896830c51010690e940b00820794c6d9724808301040d8940b00061a8c043808b011246cc13b82fd04d10106a0580850116022483c960913fd000e041921d0132000c05489ff010a022c0449079008202fc84c8dd703b902fe04580a9010a000c858855f0082020c8568eeb0d8a290c10d88248133157c02080030152020c90e8085011603944ff97ef2132022c04290ad013242c2054c0830082157c00180850152039407198db099a0e8408a80bf031e0674b0c85570c5a1a2c35280c90ea24e040898206822b020c020921d073a021400180892102020c90e907d0082157c04c9076817f020c90e80410abe000c0438085209a414404c904081531594041921d0082157c0018085276a121401980bf031e383c06480a502263bb481990a50a460454054896e822b022c10d87cd0b26135408a93a11449045610e86630449044e0528085013242a429390348193021484f90972052149c4f78a050ada27b205fc083243a01042af8003010e0214826905101320e7482040998d8a0294521856b1449020e2af808303ca502c2c140838abe010400184f127a227fcb0c81290d161614042808b011241e407284d10b8e42c485180990ea101062b2855f000602fc02086a331b663740c082a71f4a0dd40ed4041817e020c2af800301920104149848917fa2f7a064c0030abe02fc08a93b5010a020c0068fa509125bcc06481bb02660de408986a50ea24e041038d230276001c5c44133810a0224840907d0d8a41da08ac087010a02246d08f7f054e40ea05fc003010a157c045808920f227fc1bb90992816032405f81e7215902fe04580850d8a42c2041c003010606bc4ff40838abe000c05f98db0106122c14981af2786543a041c083054e563408a81da817f020c2448bdf054e076c0bc8a30817b022c04480b5949e5cfc53640a99082290a052c967140a0e2449f40998bd242ba001c55f0006001c04c80870112029405489431366232a054c08701161fecab040a5810e02240e0893a8133000c0038087011602644a48a0b11a65b7c3b787c92ac2273a04cc003013206c4054824b1a0e1a8c043808b011263743f091b2800702640d880a501520aec05a800f0006030404180870116022405f855f31ba46cc77882d1059e02f48d29739237a173c3a8823f0e621d641868133136e563c51940bd810606c42af80a5017e021c0458089017a282cb708a46817b020c05280bd017f571c19d87e2817b1a3c043808b01122094b9f940313b6) (q (ReplayFast.packedGroup 6 0x3760618007172a036c64c8433008602c464b8c8718ee15c4b7f813b024e1ec44ea8b350f9e0e142b285930b32319c26d8c9e81b730fc041c00701062e52066c609010d020e0618c970106033464381f90ae2189c64c40cd8186173c058856501061a4c03080ad192e319c0fc8bbb027103262b18530810702c42b1808300c1031e11c81228187158c05840c187d6021a058caaf190e253c63b40ad993202a464f405580aa1f3a033c0672861018e0318b108133158c0284087800e2e343c98c4e80ef073c293809880bb01dc02e856100e301c403bc0070d46381caba40718186157402ec0c10d46320c63886a300ba32dc33f807107c2178411a879480e31a8cc788c9280bb1a8c64986a7197e173c2d983ed1812265c3da87af19921f7c03885d9186a08d403b805d01620c7404382750159030e3518c9301861a8c6f3867f190632b46508c710ad6031c28c87af0f62500c3e7937f1b5255f42348cc503be3322063c3e107da177465b40c38d46320c35180c11bce5e240e140c18d46069205fca93026e2f1a01fc175007d02f6b7994ce816b075c5fe40a98cca02d414195e10bca02f433280b5050602a4af040b58d7219fc2ee86bf016a02f622a8662816b1afc054c0490a6101c6350807080a7014cbb986870cfe2db405480b50daa0e645de83210cd60414bb640b5809239742c240ab88fa037202bd3d50cf657aa012c0571642001c0248e07197e320c5d08cc50b7220940128c930a1a5e446b78a5d005230d2054cd5d0da1029e33f943280bf19fc2ee4057800e323c02f8a5700ae052202fd5c32fa2570c2de951114ae177433180a701f619946b984a1098e061c4e981e100bd029e2ee93ab0cc5029607080e507265aca051ce230c763892001c003014501a60018068813b000c388409980061c5204ac57b043d022e37183e901f10216484827d010902261c396d8810b1a8c78a40839946010c21999068087328c0218b2101063a9c62e8a890d4650cc74786a3000e300c69b81831c49020e6518b21010602540428e27000e1e4c60240858d4650cc3518977187e001c0a38a13010a2e5a041c083011219fc35185dd1bce0f845a78e26811302240458d38806f0cbc01b408b80923a440038c050306389a044c049000e02245d48b9717ba07e407e40898d2601240448c7914263462044c04900aa642c0978d1a810f0c4c332408381062eb4194813f0e8a1b4c3518ca0810750d46cc40439946010c030cb211941010e62986a3286630fc35189770086001c0a380610106021668d8c7881071a8c0218007028e01840c1812f14ee387a030c6a312ee001c5098b968087001c5ca86a312ee001c021806118ee1a8c0c187a31ca90186616818319cd010e4bb94330ca25abc042812d00a215940418d0900c20e1409d8042810b31dcbc88c86808731e400f804281075ddc04e405582765cf2020c1c52afd00fe7d58ff50bde400a00fcc791b8a136c712400f89b602aa001c907001e4e2c001400f903220ac001c003014e23ba001c00f00062212007c007116200fc0f7800f010e021409a819b0e4a1ca49fe877b068e244407f8c5a801f003c01f8085011207bc09a80cd14c224940248916801f001c4584003810e022c00187232806003cab085470a22270a007c01f1215000e003801f0006021c0428041001e218c465959b138d010600180a7010e021442888b72b36258a007c003010e021400780071086074c42d403f8006212200fc01f00aa00fc02a81d50006029c003855b108622dc5cb956d03e61ca43bd9595008101562ad891100aa029c47789012ada04f40e34055814e000c428801f1102156c43481d50d46060c42d4041aada1cac3eb975b0ad261ca01fc00711c9007e0538003007e214400f8087010a15744b1895d008224cc02a897114ae0974ac988b680ab022c04296e6808300fc053801f0aba25744b1800310a2021c0458085193a52344b8875107da16cc0d18a99116e08d402a403f8082007c0438089007e55b4391872b0ed2574455b808301322522041c041003e00fc64e80828133026419981470d81026615395c70a9e18ca01fc041003e000c0458085007e157464e885710d61a3c04c958310f10266001801f0aba215c64e886b0082022c04281cb07da12743cf856f10bd00fe0018041109a00fc42f87710371020e04380892ada1c8c39587690fae5744a18893e8083029c0cb801f0082157464e855b135e289c347808b010a203c3d0849d07da31e2020c041010e0224ae887692bea156c0c540418ab630b201fc003014e021c044884d2ba2214200fc0030aba00fc0418041003e156c519401f8006022c04495c50ff21cac00f8848808302640d3804110ad026643a955f136d020e01f855d0006020c43a855b1466276cc05956c8107020c001808701160214044855b10d231e434881a32e7e598c5cb8a272af61d42041c00301160224020885f10f2215c2b8985103961d442b787b12ede30241f096cd10d5010604580892ada1c9c39587f5010500fe2ae80a712f2257401f897d0ab6258c4b78967014e000c4288087010a068c45b808b0ae261443a8957b0ade25c43f89578807f029c0d38196803f021c042800f83de0682001c003033e000c34980870116157c50f88110f9255844f24003814e158c007855f000e) (ReplayFast.packedGroup 6 0x2c48b8845b25f10226229844f2e09017e04283bd07820be4484801b0376036c13a800100b2243404181fd131621c411a828f08a6116c02f92f925ce4bec2f680b080bf0214000890d03fa005c64680b1042e4c14329808880370f0418c8085077a006c1bb805900520214053863080370ef41e082f9010a2434a44400f800e003c05e8b8e801f0214a1a80850036001c0738059172e57340078beb17ce136c0a9942717c5003e042805f01ce016400395cd001e006c5cb80c72a5a0f84041856b18de136c5cf40c7810a001cae680a1018e509c5cd40c7810a001c0738059172e136c00d8153132e306a02fc0850036001c0738059172e2e4406c8a8e801f021402f800f0152080a007c08501de001c5ce801b01ce01645cb80c70142136c00798b101b2020c55140ef810a017c0038b9d0036039c02c8b9717c202a45f3800f286a2faa02fc0071722272c00dd5cd010a001c5ed80bd1792006c1f083ed00be2fc200dc085000e2fd4a138c8d010a001c0738059172e2f6c05e8bc909b6006c54b8361121a2fe40a780e58ada020a045c08b0dcd02f62b280bd01ce080c1ff80e481db509c04240e7810a21c4043853081cb021402fc05f286502f604280e5167202f206ccf39174502f60038b9f01ce03b406c80851212001c0a48059172e02f454b8a9b0c02243488a8aa302e206b205ec0851212001c0a48059172e07c409b90e3121a44544b68601017a444a076c08501ce001c54a8361010a001c5ed8059172e24245f180c702aa2faa073c08501cb21c42b0853081b7001c6e140d986c20212008c011172d034e0758a5e811317acb7d878d0111032e4848084818f50d404240c3800e0834073814921c501de03b8176817b32346538571198102e635f80848027004c06340b58d3e565ca0d4085810a1e4c07a40b39f1a454c0b090f0816332342bb84f4815f030c5a740a5803e0df2031c0631611026e0598201015d021e0438007013603f402b80f4810f158c02c942706c2001c04d814900e744540529109182a442c03980871e76443c08586f4814b01c4029910f250a442a04dc563000e026c10a85a910e1026e04d8563014a0d84a1380a3000e2154324869d2b560f041de817104ce0c0c1c286c9019a50fa052c56301a5026e003856300b2085204ad16d02be482a01ec20d007a231c0b690d31515024e29a82270d7102462198108811f10cc20d408d88661062044c43301f1021e21d808680ef111c0434073887e021a038c441010d014e21b80868093111404340458c1e021a00fc17f003d00de78180bc805f130403b402d814605ba00ac045002900961db80b480373794a0e914480270fa4043400d801a198c009801b00e604c4016819880370124038401380260e6406a81990dae1a0c72e40138092004c038853e8027006c48e8012803719940ef81111389004e00d8cdd013600bc00d8cdd010e01cc17b80db004a044400980b90c0a50b445f40258036139c0248cdd004900be024801b09ce337408580259ac2022200dc01b000e014c202401b8122023c05896650046032c0498049000e00a4107885d2d2243b488191392262188c4d8401380e602a4012400d8092004c006810f286a004a006c55f002600dc2ae80950152001c0a480a5003600bc046802310ba103c89888fd001a125489240a59336004a04dc6a30d6e012429840958d46001c04d810c806f0514009c03701b6247400980950cfe07aa04ac6310312012404a80710da5025631882ab0c5e157404a86cf07b6558a04ac049011301c43684013923a00dc06d8185006e036cb32804900260c94052807101dd004e331803701b6128c0094085800e03f201bc0ed123a001c07e80071c0e017401b80e480e7199404a8085121201cc04489d304fa30e204ac085076602a42f38049000e1944048801b005602340498023029a052c684885d21ee44c489c9103001a0b0410c8220810b0c0c77a8385000e1f0c08986932cae4e9c08240738f8601cc02480cb01b2140433140738f861994003832506061acc77a8385010a044c23681048093028c024856101fd0126039805d0146012405c855b003e036c2da846b022a1b442b485410f8a1f7404a808715424a0c6c182f6812b156c00f80a301b611ac08a805d0da215a42a087c50fba224c02480b9000e03c43109699012a03ea078c4f70afa008c5994095847231540784073891e156c02e86d100e6059c04a411789ae021a08acb211bcd044e59088e282132c8430c41059642260207fcb2118e103f65908ba081f72c845f440f99642186a07acb21190503c65908b5c81db2c8461a40e596422cf206ec605010d036e5908cc481870f9c04340b187220dfa056d2e325ba14f48e140a3adb6167490e40958ab615f404a40838abe007a030c55b003f036c061801e80873654043401f80c221c4298806101ba10cc021808301621594438852d190e018405480a3192e06b400f82108147018405480a31d1e18fc31d8e8b022e3a32051c69f00c202a42b880a30f761efc3de87b1107a1f4436585950b260e140f4801f17a65bfc601957d1795028e2b880610b9e028c64d863f0159028e34f806101521a94be281d1082614a4051408381ba10cc02180831a4a30ec0618d2f035a018405480831a6e10cc021863f0c7634cc69a97dd022d)))) (q (q (ReplayFast.packedGroup 6 0x2542ee8097191e3864014800e811f1a440ab8f04809f025c00d8c7902ae2cb40fc92130ad6020c0294047811e016456f8b97173e013c5318046801f02e4003800f0292014c6a4845b050a000c78c817d02be363a046c0071ae635c40468192814b02e403985308087005406580a530c2179414780430c79029600a80cb0172618415085e4808709d406886f4802b02cc0398007002a31ec01c8ca5191607245cc401580e6001c00a8043006a2e5a021c073019602cc02180a5015b02b463a40a5800e051c036404380b600dc021802d032a016200ac007002a01640268127123a00ea00ac02f0d0602cc0398007017a2e5c5c88b9303f23ce45228a8f070a00541be80a502d6050a05ec0b3000e051c03980bb006b00d463c40bb80da1e4c63a40b3800e006c5d1801b192a006c56f8c84815b1e4c03540a98152136c5c7879318c502a65cf8ccb006e32440e48c80814f31e400380938022001c02b8b9680e7024c00380b90ac60524031805100e5024e05c80630125028e06e80c1024100a60148159130d021600a8ba2807b284c042400b801600f204dc0a30109025e0548084812b002c5fe409180160e52047c00b145102360058d088113002c14c40878cb60212040c747010901ee00588cc80eb002c623406f978a0212034d75b0109019e0058f5880c714b404240618d6e021202fc6a50109016e0058c3c80b3002c61d405380160832027c00b175d011e0058bb28087002c622403b80162caa01cc00b188500de0058c48805f1ae4042402d80163102011c023004d004e0098ae2804f004c55640238aca318a010c1690b3500560058a59171500262bb8060800b004c54a4003800e0014905800900061b94116400980420016002800700063f2c0b28cd3221e009c021945501c6543c21440058016021400380032782001400496f302ba08b4a878909086100260018fcb009e482a002d2e725f600b4042800b2782000c01792e708c24bec0118fcb002a173c1ff80910fca1fb43c386ff000a023c00480d314be423c07480f32cbe482c12f9773006e154c0d4812a800b021497d93c1000600bc00a85cf01221fb437f87e70e3a11841ff819125ce24347e580c50176130425d8a5f25f24bc400281fd2a8605cc8e3402f8016001c0018fcb041a05249058165221d00560018461000e3f2c00a916d004e443c0b2802182ba482a00ac1910006001c7e5815102c608b490581b32a1e3364847848f01d600eca4e80d28007021400a92f70006025488780212782114c08092e7010a4bec48680830d7207f435292f9016200b62f492fc8043001c00a8003012a443c326853125ed000e042800b000e4bdc00c910f02a20054905960b238e06fca5793c108b2114c48692fb00224b7c97381f903ee30ec61e813b176614ac10882f30005006608d94c6802b021408380152782020437a802125be4bdc00c92e7012610b200cc05325f50056042800b020e00b410696f31e065304a648191003207640eb916d238e4be496980152dea4bdc9e2845325be4b9c1e285270982023420b878906ca461a00ac107211e005401c804701024b7c22c92f6802b002c847820d032200bc000827b04fe4bec92392b5002a4bf2017c0850d7e002ca64916d2982075c96982ef2de6041c7818019238e04640ec92f9278a4b7c02c9247050a58e46d78453005e4b9a02cc06907860f14b0292e6809f01d40b28cd329c2443a026c00b171501163e78a771731004e63a8013008a01340338c78808b02140058c3b002631e464280070d4601e43d94013810a028c6428007172202140058013302a32045e28c3b0d2607bc09a834518fa30a455e8385010a25dc34197c92d79004e022804d010a02a463d891d09e62cc40098c62809b001c5c84045800e2e440058c8118ea30ec0f78135009a001c0a4804518fa18fc0669138808b021400381490d4a1adc2d4808521da011463d804f18fe18ec877404d8016001c0a490e32222057410485a32182444c293910b012610ba007c00b04ce030a005c08506c2003c3c9808718f20134076801b0016003c349805915d62b945318ae080b3001c005808718f201340a4800f0d2604d40f891152f96445a026d5cd1902021c00d95cd009a32ac6658f3919210136ae6800b1565012e1eb873500c617bc3758b0a80372434042400b810a50d4025801b0aca07a4007800b009a0164639807b19090166025804d0016006c2b281e9001e025c6f0404d8016006c1028cae8017006c102800b18f2003c01acadf1911002e04289090096006c1028565006a03940f485950f9a4e34bdb800b25f2136c636404bab9a32043c9800e806b006c0d5808510e200d422a86b90cfe17742b295cd003608145e184c7183e06d404181fb121a55040ae844f08b6242426a81e900b602b402580171e864574059804d1492174c4af404d801e1a4c8c48b6e8097021443880350036081404181b503f62434aa0815d08b62424058915c806b021400d82050095006e07380850aca0f04484894d0036013401a83a90135006e00d81bb129a1594041898b07820ef402f808505f2242406d82750002016448681fd286619fc00388710112029c058806f051e373407b85ed0bba112c8b5406f89aa1164142906500de491424b8c68814f619c8b84089810a24340fe8089002e) (q (ReplayFast.packedGroup 5 0x15c40228594802f60540014015812e000a008c50d015d000e0038003002e04ec0288c810ac604ec02c80150021000e00d8017001e00645cb838500a202145c88b9f174601345c981f90ae2027c0018595173a0dfc3eb82a70efa44a458e401b801e00645cb8ba3009a07e45228b928033026400bc007002e2e4cbc88b90802f006402b801718f2158c01340178f26320400ac1f90d262dcc3c98022801f003c00b80150033015c02c40158136005401a4017801e026c0038b97009a2e4c5c881f928361ee43d8877d0f9e23cc2b4959500d1003e00b809b000e004403c800e802f04ec02c809b000e004400ac05d0205003e01e804c801707e402a859480030004003800f002a1a3c005806b0cc6605426a946d172d002e000800f002a1a3c48e809700161994c0a8303282e001c0fc884f016d005600380971732322c3498663302a1354a368ca4801f18fc00740018c7e0004007c0a10f263202000c0070016190c2f3809700022e745cc80810d1e198c33280150606003cc0c927e8003247404b8643000232ccb138b3b01ba1d9409d8c7e8003002c32286470bce1b0c04086630cca005418183170002003c01f927f0d8a02ac1d6809500ce00943bb81bd0ec2005c2f585e922b2058c8f5401780ca30bc079809d28a205941a381632eb2457a005c63f002e001c00c804d006e025c48e8665007200ec005800f01ba08e491a85ef24a1005e00b80198c7e001c02680370d26605402d8a3b0059005e31f85e700ea00dc3318015899257b40fa842a80030a24000400f84fa0002005c2830001000e0b58141003d000605c80a5001e0574a7080630002032c00680070006002c05880830c920244871400b800602e4052800f02b600cc00e946901c6033c06a815d28d6078c03180010196003496b920f00f6024449680d71841000e007815b0062032ca3480e104ea038c0198431002d0006007815b024a00cc018946901c603840ae946b29c2021cb058001005e017c13a843106fa005c03d8d268003003c05c80070032582c001801b295e51ac0ae946902b6018c22d845308b201f403f80d501c202240188033005e19fc02f8275051605ec02088a12a5a047c06f8c250016235402580008007003c05c8007003652bc031845b000600542b280a9014d005600780b9295e005406580b9001e52bc003814702b600c4a3480e108a609d400b8811191a31f4324975e802b1164bbb400f802a00bc33f85dd07c2025c03980a5015a010c065801b000e00a4023808f001e013cc188082805301cc00a804301720294017867f0bba0fec04b825904a6032c046802b0492006c506835d0112) (ReplayFast.packedGroup 3 0x2ac40098a390009004602c80098f260012000c003001a0054002801119720004001800d002a32e401c8c7b0276322c0e48ca5001202d2008c003001a00140088c850d3a00040068c8500b21a4c63a80bb3122002463c40118146004435980028023001400883ed002f0474002401195be3192002c017009a000c0068011172e00145c880190aca2f6408b83e2803300440018097003100160268011172e07e400b800500a6052402890ed003601240388020803707e428f8ad90f6201da008c003012e005c2b180050ac2022c00d8137017e004454b401b8822001200bc0150006003400b8ba300332e4c0268b9703f2))) (q (ReplayFast.packedGroup 2 0x1c0498c7c801715c4003800500160042007c001000e00140078e470032063402b40198006005400781470032005c75c4019801e163c72385650106380c05885fe802f60540094001800e0002009c007002a005c02f80130192018200bc017000231f200bc001002e32c2009c013004e005e06080168027) (q (ReplayFast.packedGroup 1 0x1b463a40018026001c002800100de00d2001c003001a3214004c0070011002e0038015000a1e4c63d40018002005c00140018002003c6468c7d0016) (ReplayFast.packedGroup 0 0x48001000e0044001800b0d1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34723 : (runProg 6 (evenMask 217) (s34723,get4 s34723 0) p34723).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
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
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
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
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h27 h28 h30 h44 h46 h54 h61 h64 h76 h84 h91 h106 h107 h110 h116 h119 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have good : Claims4 f s34723 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3824,(R (R Z6879 u44 44) u116 116),(R u1 Z3 1)⟩,⟨Z798,(R Z4614 u107 107),(R Z7442 u116 116),Z798⟩,⟨Z1751,Z5393,Z1751,Z1751⟩,⟨Z2667,Z5745,Z2667,Z2667⟩⟩,⟨⟨(R Z189 u76 76),Z4119,(R Z6981 u119 119),(R Z189 u76 76)⟩,⟨(R u84 Z1004 84),(R Z4927 u106 106),(R Z7619 u44 44),(R u84 Z1004 84)⟩,⟨Z1911,(R (R (R Z5470 u27 27) u91 91) u106 106),Z1911,Z1911⟩,⟨(R u121 Z2956 121),(R Z5813 u107 107),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4331 u27 27) u91 91) u106 106),Z7113,(R u71 Z362 71)⟩,⟨(R Z1177 u119 119),Z5041,(R (R (R Z7764 u28 28) u44 44) u116 116),(R Z1177 u119 119)⟩,⟨Z2078,Z5586,Z2078,Z2078⟩,⟨Z3372,Z6457,Z3372,Z3372⟩⟩,⟨⟨Z637,Z4464,Z7267,Z637⟩,⟨(R (R Z1498 u94 94) u125 125),Z5309,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2443,(R Z5672 u107 107),Z2443,Z2443⟩,⟨Z3632,Z6786,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3866,Z6898,(R u65 Z23 65)⟩,⟨(R u1 Z825 1),Z4644,(R Z7466 u116 116),(R u1 Z825 1)⟩,⟨Z1792,Z5412,Z1792,Z1792⟩,⟨Z2731,(R Z5763 u106 106),Z2731,Z2731⟩⟩,⟨⟨Z270,Z4235,(R Z7007 u116 116),Z270⟩,⟨Z1053,Z4950,(R (R Z7651 u28 28) u119 119),Z1053⟩,⟨Z1951,(R (R Z5486 u27 27) u91 91),Z1951,Z1951⟩,⟨(R u57 Z3032 57),Z5832,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4357 u27 27) u91 91),Z7147,(R u65 Z422 65)⟩,⟨Z1224,(R Z5198 u106 106),(R Z7783 u44 44),Z1224⟩,⟨Z2200,(R Z5615 u106 106),Z2200,Z2200⟩,⟨Z3446,Z6720,Z3446,Z3446⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4514 u106 106),Z7301,(R (R Z676 u30 30) u46 46)⟩,⟨Z1603,(R (R Z5325 u27 27) u91 91),Z1603,Z1603⟩,⟨Z2485,Z5689,Z2485,Z2485⟩,⟨Z3675,Z6811,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4056,Z6923,(R u1 Z39 1)⟩,⟨(R Z888 u20 20),Z4670,(R Z7518 u44 44),(R Z888 u20 20)⟩,⟨Z1830,(R (R Z5436 u27 27) u91 91),Z1830,Z1830⟩,⟨Z2832,(R Z5779 u106 106),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z309 7),Z4272,(R Z7043 u28 28),(R u7 Z309 7)⟩,⟨Z1082,Z4986,Z7724,Z1082⟩,⟨(R u7 Z1995 7),(R (R Z5502 u27 27) u91 91),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z5851,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z472,(R Z4388 u107 107),Z7185,Z472⟩,⟨Z1296,Z5239,(R Z7810 u116 116),Z1296⟩,⟨(R (R Z2316 u46 46) u61 61),Z5635,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3519,Z6742,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z710 7),Z4551,Z7350,(R u7 Z710 7)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5359,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u121 Z2542 121),Z5707,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3733,(R Z6838 u119 119),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z87,(R Z4088 u107 107),(R Z6942 u44 44),Z87⟩,⟨Z910,Z4706,(R Z7578 u28 28),Z910⟩,⟨(R Z1867 u116 116),(R (R Z5453 u27 27) u91 91),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z5795 u107 107),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z4307,Z7071,(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),(R (R Z5012 u106 106) u107 107),(R (R Z7744 u28 28) u44 44),(R u7 Z1132 7)⟩,⟨Z2053,Z5530,Z2053,Z2053⟩,⟨Z3321,Z5870,Z3321,Z3321⟩⟩,⟨⟨(R u12 Z548 12),(R Z4430 u106 106),Z7232,(R u12 Z548 12)⟩,⟨(R u84 Z1438 84),(R Z5277 u107 107),(R Z7837 u44 44),(R u84 Z1438 84)⟩,⟨(R u126 (R u110 Z2388 110) 126),Z5656,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3564,(R Z6760 u44 44),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z748 71),(R Z4580 u106 106),(R Z7396 u119 119),(R u71 Z748 71)⟩,⟨Z1712,(R Z5376 u106 106),Z1712,Z1712⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z5724 u107 107),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3782,Z6856,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3828,Z6886,(R u1 Z7 1)⟩,⟨(R Z805 u76 76),Z4623,(R Z7446 u28 28),(R Z805 u76 76)⟩,⟨(R Z1760 u106 106),Z5397,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2672,Z5750,Z2672,Z2672⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4200,(R Z6993 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1013 84),Z4933,(R (R Z7628 u44 44) u116 116),(R u84 Z1013 84)⟩,⟨Z1921,(R (R (R Z5474 u27 27) u91 91) u107 107),Z1921,Z1921⟩,⟨(R u121 Z2963 121),Z5817,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4336 u27 27) u91 91) u107 107),(R Z7129 u28 28),(R u71 Z366 71)⟩,⟨Z1202,Z5047,(R (R (R Z7768 u28 28) u116 116) u119 119),Z1202⟩,⟨Z2082,(R Z5598 u106 106),Z2082,Z2082⟩,⟨Z3380,(R Z6593 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z646,(R Z4476 u106 106),(R Z7274 u44 44),Z646⟩,⟨Z1557,(R (R Z5313 u27 27) u91 91),Z1557,Z1557⟩,⟨Z2451,(R Z5677 u107 107),Z2451,Z2451⟩,⟨Z3644,(R Z6792 u119 119),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3875,Z6908,(R u65 Z27 65)⟩,⟨(R u65 Z843 65),Z4652,(R Z7481 u116 116),(R u65 Z843 65)⟩,⟨(R Z1813 u107 107),(R (R (R Z5421 u27 27) u91 91) u106 106),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5767 u106 106),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z293,Z4246,(R Z7021 u119 119),Z293⟩,⟨Z1060,(R (R Z4954 u27 27) u91 91),(R Z7659 u119 119),Z1060⟩,⟨Z1957,(R (R Z5490 u27 27) u91 91),Z1957,Z1957⟩,⟨(R (R Z3069 u91 91) u107 107),Z5836,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4362 u27 27) u91 91),(R Z7154 u44 44),(R u65 Z431 65)⟩,⟨Z1228,(R (R Z5208 u27 27) u91 91),Z7788,Z1228⟩,⟨(R Z2210 u44 44),(R Z5622 u107 107),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3456,Z6725,Z3456,Z3456⟩⟩,⟨⟨Z680,Z4523,(R Z7322 u28 28),Z680⟩,⟨Z1614,Z5344,Z1614,Z1614⟩,⟨(R u110 Z2493 110),Z5694,(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3691,Z6815,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4063 u27 27) u91 91),Z6927,(R u1 Z44 1)⟩,⟨(R u84 Z894 84),Z4680,(R Z7528 u28 28),(R u84 Z894 84)⟩,⟨Z1845,(R (R Z5440 u27 27) u91 91),Z1845,Z1845⟩,⟨Z2847,(R Z5783 u106 106),Z2847,Z2847⟩⟩,⟨⟨(R u7 Z317 7),(R Z4280 u107 107),(R Z7051 u116 116),(R u7 Z317 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4990,(R Z7730 u116 116),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),(R (R Z5506 u27 27) u91 91),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3233 u61 61) u64 64),Z5856,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),Z4399,(R Z7192 u28 28),(R (R Z489 u76 76) u106 106)⟩,⟨Z1316,Z5247,(R (R Z7817 u116 116) u119 119),Z1316⟩,⟨(R Z2321 u61 61),Z5639,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3525,(R Z6746 u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z719 7),(R Z4560 u106 106),(R (R Z7358 u28 28) u44 44),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),(R Z5364 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2550 121),(R Z5712 u106 106),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3739,(R Z6842 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4095,(R Z6955 u44 44),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z941 u20 20) u27 27),Z4716,(R Z7591 u28 28),(R (R Z941 u20 20) u27 27)⟩,⟨Z1871,(R (R Z5457 u27 27) u91 91),Z1871,Z1871⟩,⟨(R (R (R Z2929 u116 116) u119 119) u128 128),(R Z5800 u107 107),(R (R (R Z2929 u116 116) u119 119) u128 128),(R (R (R Z2929 u116 116) u119 119) u128 128)⟩⟩,⟨⟨Z334,(R (R Z4315 u27 27) u91 91),Z7076,Z334⟩,⟨(R u7 Z1141 7),(R Z5019 u106 106),(R (R Z7750 u28 28) u44 44),(R u7 Z1141 7)⟩,⟨Z2061,(R Z5545 u106 106),Z2061,Z2061⟩,⟨Z3327,Z6041,Z3327,Z3327⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),(R Z4436 u107 107),(R Z7249 u28 28),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨Z1464,(R Z5284 u107 107),(R (R Z7845 u44 44) u119 119),Z1464⟩,⟨Z2401,Z5660,Z2401,Z2401⟩,⟨Z3589,Z6767,Z3589,Z3589⟩⟩,⟨⟨Z758,(R Z4586 u106 106),Z7414,Z758⟩,⟨Z1724,(R Z5380 u106 106),Z1724,Z1724⟩,⟨Z2619,Z5730,Z2619,Z2619⟩,⟨Z3795,Z6860,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3840,Z6890,(R u1 Z14 1)⟩,⟨(R Z809 u76 76),Z4632,(R (R Z7451 u28 28) u116 116),(R Z809 u76 76)⟩,⟨(R Z1764 u106 106),Z5402,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2680,(R (R Z5754 u106 106) u107 107),Z2680,Z2680⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4215 u106 106),(R (R Z6997 u28 28) u44 44),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4940,Z7634,(R (R u84 Z1021 84) u116 116)⟩,⟨Z1925,(R (R (R Z5478 u27 27) u91 91) u107 107),Z1925,Z1925⟩,⟨(R u62 (R u57 Z2971 57) 62),Z5821,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4343 u27 27) u91 91),(R (R Z7133 u28 28) u44 44),(R u71 Z370 71)⟩,⟨(R u84 Z1209 84),Z5051,Z7773,(R u84 Z1209 84)⟩,⟨(R u57 Z2095 57),Z5604,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3388,(R Z6689 u44 44),Z3388,Z3388⟩⟩,⟨⟨Z652,Z4490,(R Z7285 u116 116),Z652⟩,⟨Z1583,(R (R (R Z5317 u27 27) u91 91) u106 106),Z1583,Z1583⟩,⟨Z2463,Z5681,Z2463,Z2463⟩,⟨Z3651,Z6800,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,(R Z6913 u44 44),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),Z4658,(R (R Z7488 u116 116) u119 119),(R u65 Z856 65)⟩,⟨(R Z1817 u107 107),(R (R Z5426 u27 27) u91 91),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z2767 u118 118) u119 119) u125 125),(R Z5771 u106 106),(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z2767 u118 118) u119 119) u125 125)⟩⟩,⟨⟨Z297,(R (R Z4255 u27 27) u91 91),(R Z7026 u119 119),Z297⟩,⟨Z1070,(R (R Z4960 u27 27) u91 91),(R (R Z7683 u44 44) u116 116),Z1070⟩,⟨Z1977,(R (R Z5494 u27 27) u91 91),Z1977,Z1977⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z5841,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z446,(R (R Z4368 u27 27) u91 91),(R Z7161 u116 116),Z446⟩,⟨(R u57 Z1245 57),(R (R (R Z5212 u27 27) u91 91) u106 106),(R (R Z7793 u44 44) u119 119),(R u57 Z1245 57)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z5626,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3491,(R Z6730 u119 119),Z3491,Z3491⟩⟩,⟨⟨(R u110 Z687 110),Z4532,Z7334,(R u110 Z687 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5348,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2507,Z5699,Z2507,Z2507⟩,⟨Z3708,(R Z6819 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4071,(R Z6931 u119 119),(R u65 Z64 65)⟩,⟨(R u84 Z902 84),Z4692,(R Z7550 u116 116),(R u84 Z902 84)⟩,⟨Z1851,(R (R (R Z5445 u27 27) u91 91) u107 107),Z1851,Z1851⟩,⟨Z2878,(R Z5787 u106 106),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z321 71),Z4288,(R Z7058 u28 28),(R u71 Z321 71)⟩,⟨Z1108,Z4995,(R Z7734 u28 28),Z1108⟩,⟨(R u71 Z2021 71),Z5521,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),Z5860,(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩⟩,⟨⟨Z493,Z4408,(R Z7200 u116 116),Z493⟩,⟨(R (R Z1336 u94 94) u122 122),Z5266,(R Z7823 u44 44),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2332,Z5645,Z2332,Z2332⟩,⟨Z3533,Z6752,Z3533,Z3533⟩⟩,⟨⟨(R u7 Z725 7),(R Z4568 u106 106),(R Z7369 u119 119),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),Z5368,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2563,(R Z5716 u106 106),Z2563,Z2563⟩,⟨Z3760,(R (R Z6846 u28 28) u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4103,Z6968,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z947 84),Z4724,(R (R Z7595 u28 28) u116 116),(R u84 Z947 84)⟩,⟨Z1894,(R (R Z5462 u27 27) u91 91),Z1894,Z1894⟩,⟨(R u57 Z2939 57),(R Z5805 u107 107),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4320 u27 27) u91 91),(R Z7085 u28 28),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),(R Z5026 u107 107),(R Z7754 u28 28),(R u7 Z1148 7)⟩,⟨Z2069,Z5570,Z2069,Z2069⟩,⟨Z3335,Z6269,Z3335,Z3335⟩⟩,⟨⟨Z620,Z4447,(R Z7254 u28 28),Z620⟩,⟨(R (R Z1472 u30 30) u61 61),Z5297,(R (R Z7849 u44 44) u116 116),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2407,(R Z5664 u106 106),Z2407,Z2407⟩,⟨Z3596,Z6772,Z3596,Z3596⟩⟩,⟨⟨(R u12 Z771 12),(R Z4598 u107 107),(R Z7421 u116 116),(R u12 Z771 12)⟩,⟨Z1734,(R Z5384 u107 107),Z1734,Z1734⟩,⟨Z2655,Z5737,Z2655,Z2655⟩,⟨Z3803,Z6864,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,Z6894,(R u65 Z19 65)⟩,⟨(R u1 Z817 1),Z4639,(R Z7457 u44 44),(R u1 Z817 1)⟩,⟨Z1787,Z5406,Z1787,Z1787⟩,⟨(R Z2690 u20 20),(R (R Z5759 u106 106) u107 107),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨Z265,Z4224,Z7003,Z265⟩,⟨Z1044,Z4946,(R Z7645 u28 28),Z1044⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5482 u27 27) u91 91),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z3020 57),Z5826,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4348 u27 27) u91 91),(R Z7141 u44 44),(R u1 Z398 1)⟩,⟨(R u84 Z1219 84),Z5055,(R Z7778 u44 44),(R u84 Z1219 84)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5609 u106 106),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3434,Z6715,Z3434,Z3434⟩⟩,⟨⟨Z663,Z4498,Z7295,Z663⟩,⟨Z1595,(R (R Z5321 u27 27) u91 91),Z1595,Z1595⟩,⟨(R (R Z2479 u44 44) u64 64),Z5685,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3668,Z6806,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z35,Z3883,Z6919,Z35⟩,⟨Z882,Z4665,Z7506,Z882⟩,⟨Z1822,(R (R Z5432 u27 27) u91 91),Z1822,Z1822⟩,⟨Z2826,(R Z5775 u106 106),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z305 7),Z4264,(R (R Z7036 u116 116) u119 119),(R u7 Z305 7)⟩,⟨Z1075,(R Z4970 u107 107),(R (R Z7696 u28 28) u119 119),Z1075⟩,⟨(R u7 Z1987 7),(R (R Z5498 u27 27) u91 91),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z5846,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u12 Z454 12),Z4380,(R (R Z7172 u116 116) u119 119),(R u12 Z454 12)⟩,⟨(R u121 Z1279 121),(R (R Z5216 u27 27) u91 91),Z7798,(R u121 Z1279 121)⟩,⟨(R (R Z2294 u76 76) u106 106),Z5630,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3503,Z6737,Z3503,Z3503⟩⟩,⟨⟨(R u110 Z696 110),Z4540,(R Z7341 u116 116),(R u110 Z696 110)⟩,⟨Z1649,Z5355,Z1649,Z1649⟩,⟨(R u57 Z2518 57),Z5703,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3715,Z6832,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4080,Z6937,(R u65 Z68 65)⟩,⟨(R u84 Z906 84),Z4700,(R (R Z7566 u116 116) u119 119),(R u84 Z906 84)⟩,⟨Z1859,(R (R Z5449 u27 27) u91 91),Z1859,Z1859⟩,⟨Z2897,(R Z5791 u107 107),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z326 71),Z4296,(R Z7064 u44 44),(R u71 Z326 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5007,(R (R Z7739 u28 28) u116 116),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2042,Z5526,Z2042,Z2042⟩,⟨(R (R Z3263 u119 119) u125 125),Z5866,(R (R Z3263 u119 119) u125 125),(R (R Z3263 u119 119) u125 125)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4419,Z7220,(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5272 u106 106),(R Z7830 u116 116),(R (R Z1340 u94 94) u122 122)⟩,⟨(R Z2347 u125 125),Z5652,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3547,Z6756,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z740 71),(R Z4574 u106 106),Z7389,(R u71 Z740 71)⟩,⟨(R u65 Z1701 65),Z5372,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2585 u54 54),(R Z5720 u107 107),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3775,Z6850,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4111,Z6976,(R Z164 u20 20)⟩,⟨(R u84 Z998 84),Z4732,Z7602,(R u84 Z998 84)⟩,⟨Z1903,(R (R (R Z5466 u27 27) u91 91) u106 106),Z1903,Z1903⟩,⟨(R u57 Z2946 57),(R Z5809 u107 107),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4325 u27 27) u91 91),(R Z7097 u28 28),(R u7 Z342 7)⟩,⟨(R u71 Z1163 71),Z5037,(R Z7760 u28 28),(R u71 Z1163 71)⟩,⟨Z2074,Z5578,Z2074,Z2074⟩,⟨Z3352,Z6325,Z3352,Z3352⟩⟩,⟨⟨Z628,Z4455,Z7262,Z628⟩,⟨Z1490,Z5304,Z1490,Z1490⟩,⟨Z2415,(R Z5668 u106 106),Z2415,Z2415⟩,⟨Z3616,Z6782,Z3616,Z3616⟩⟩,⟨⟨(R u12 Z777 12),(R Z4607 u107 107),(R Z7434 u28 28),(R u12 Z777 12)⟩,⟨Z1739,(R Z5389 u107 107),Z1739,Z1739⟩,⟨(R (R Z2662 u116 116) u119 119),Z5741,(R (R Z2662 u116 116) u119 119),(R (R Z2662 u116 116) u119 119)⟩,⟨Z3809,Z6869,Z3809,Z3809⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3825,(R (R Z6883 u116 116) u119 119),(R u1 Z4 1)⟩,⟨Z799,(R Z4618 u107 107),(R Z7443 u119 119),Z799⟩,⟨Z1754,Z5394,Z1754,Z1754⟩,⟨Z2668,Z5746,Z2668,Z2668⟩⟩,⟨⟨Z194,Z4192,(R Z6982 u28 28),Z194⟩,⟨(R u84 Z1007 84),(R Z4928 u107 107),(R Z7621 u116 116),(R u84 Z1007 84)⟩,⟨Z1914,(R (R (R Z5471 u27 27) u91 91) u106 106),Z1914,Z1914⟩,⟨(R u121 Z2957 121),(R Z5814 u107 107),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4332 u27 27) u91 91) u106 106),(R Z7116 u116 116),(R u71 Z363 71)⟩,⟨Z1182,Z5043,(R (R (R Z7765 u28 28) u44 44) u119 119),Z1182⟩,⟨Z2079,Z5587,Z2079,Z2079⟩,⟨Z3373,Z6509,Z3373,Z3373⟩⟩,⟨⟨Z638,Z4467,(R Z7270 u116 116),Z638⟩,⟨(R Z1499 u125 125),Z5310,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2448 u107 107),(R Z5673 u107 107),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3635,Z6787,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3868,(R Z6899 u116 116),(R u65 Z24 65)⟩,⟨(R u1 Z827 1),Z4646,Z7468,(R u1 Z827 1)⟩,⟨Z1794,Z5413,Z1794,Z1794⟩,⟨Z2735,(R Z5764 u106 106),Z2735,Z2735⟩⟩,⟨⟨Z289,Z4236,Z7016,Z289⟩,⟨Z1054,Z4951,Z7653,Z1054⟩,⟨(R u110 Z1952 110),(R (R Z5487 u27 27) u91 91),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u121 Z3045 121),Z5833,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4358 u27 27) u91 91),(R Z7148 u44 44),(R u65 Z424 65)⟩,⟨(R u84 Z1225 84),Z5200,Z7784,(R u84 Z1225 84)⟩,⟨Z2204,(R Z5616 u106 106),Z2204,Z2204⟩,⟨Z3451,Z6722,Z3451,Z3451⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4515 u106 106),(R Z7303 u44 44),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1604 u91 91),(R (R Z5326 u27 27) u91 91),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2487,Z5691,Z2487,Z2487⟩,⟨Z3677,Z6812,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4059,Z6924,(R u1 Z40 1)⟩,⟨(R Z890 u20 20),Z4671,(R Z7520 u116 116),(R Z890 u20 20)⟩,⟨Z1831,(R (R Z5437 u27 27) u91 91),Z1831,Z1831⟩,⟨Z2836,(R Z5780 u106 106),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z310 7),(R Z4274 u106 106),Z7046,(R u7 Z310 7)⟩,⟨Z1088,Z4987,(R Z7727 u44 44),Z1088⟩,⟨(R u7 Z1996 7),(R (R Z5503 u27 27) u91 91),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3211,Z5852,Z3211,Z3211⟩⟩,⟨⟨Z483,Z4391,Z7188,Z483⟩,⟨(R (R Z1310 u28 28) u30 30),Z5240,(R Z7812 u44 44),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5636,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3521,Z6743,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4555 u106 106) u107 107),(R Z7354 u28 28),(R u7 Z713 7)⟩,⟨Z1659,Z5361,Z1659,Z1659⟩,⟨(R u121 Z2544 121),(R (R Z5708 u106 106) u107 107),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3735,(R Z6839 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z88,Z4091,(R Z6944 u116 116),Z88⟩,⟨Z915,Z4707,(R Z7588 u28 28),Z915⟩,⟨(R Z1868 u116 116),(R (R (R Z5454 u27 27) u91 91) u106 106),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R (R (R Z2925 u116 116) u118 118) u119 119) u128 128),(R Z5796 u107 107),(R (R (R (R Z2925 u116 116) u118 118) u119 119) u128 128),(R (R (R (R Z2925 u116 116) u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),Z4308,(R Z7072 u28 28),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),(R Z5015 u106 106),(R Z7745 u28 28),(R u7 Z1135 7)⟩,⟨Z2055,Z5540,Z2055,Z2055⟩,⟨Z3322,Z5871,Z3322,Z3322⟩⟩,⟨⟨(R u12 Z551 12),(R Z4431 u106 106),(R Z7238 u28 28),(R u12 Z551 12)⟩,⟨(R (R Z1443 u76 76) u91 91),(R Z5281 u107 107),(R Z7841 u119 119),(R (R Z1443 u76 76) u91 91)⟩,⟨(R u126 (R u110 Z2390 110) 126),Z5657,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3566,Z6761,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z749 71),(R Z4582 u106 106),(R Z7401 u28 28),(R u71 Z749 71)⟩,⟨Z1717,(R Z5377 u106 106),Z1717,Z1717⟩,⟨(R (R Z2611 u118 118) u122 122),Z5725,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3783,Z6857,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3829,Z6887,(R u1 Z11 1)⟩,⟨(R Z806 u76 76),Z4627,(R Z7448 u28 28),(R Z806 u76 76)⟩,⟨Z1761,Z5399,Z1761,Z1761⟩,⟨Z2674,Z5751,Z2674,Z2674⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4203,(R Z6994 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4934,(R Z7630 u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1922,(R (R (R Z5475 u27 27) u91 91) u107 107),Z1922,Z1922⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z5818,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4339 u27 27) u91 91),(R Z7130 u28 28),(R u71 Z367 71)⟩,⟨(R Z1203 u20 20),Z5048,Z7769,(R Z1203 u20 20)⟩,⟨Z2083,(R Z5599 u107 107),Z2083,Z2083⟩,⟨Z3382,(R Z6597 u119 119),Z3382,Z3382⟩⟩,⟨⟨Z647,(R Z4478 u107 107),(R Z7276 u116 116),Z647⟩,⟨Z1563,(R (R Z5314 u27 27) u91 91),Z1563,Z1563⟩,⟨(R Z2452 u107 107),(R Z5678 u107 107),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3645,Z6794,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3876,Z6909,(R u65 Z28 65)⟩,⟨(R u65 Z845 65),Z4654,(R Z7482 u119 119),(R u65 Z845 65)⟩,⟨Z1814,(R (R (R Z5422 u27 27) u91 91) u107 107),Z1814,Z1814⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5768 u106 106),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z294,Z4248,(R Z7023 u44 44),Z294⟩,⟨Z1062,(R (R Z4955 u27 27) u91 91),(R Z7672 u119 119),Z1062⟩,⟨(R u110 Z1961 110),(R (R Z5491 u27 27) u91 91),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z3071,Z5837,Z3071,Z3071⟩⟩,⟨⟨Z436,(R (R Z4364 u27 27) u91 91),(R Z7156 u116 116),Z436⟩,⟨Z1232,(R (R Z5209 u27 27) u91 91),(R Z7789 u116 116),Z1232⟩,⟨(R Z2212 u44 44),(R Z5623 u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3458,Z6726,Z3458,Z3458⟩⟩,⟨⟨(R u110 Z682 110),Z4524,Z7323,(R u110 Z682 110)⟩,⟨(R (R Z1627 u28 28) u30 30),Z5345,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u110 Z2495 110),Z5695,(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3694,(R Z6816 u116 116),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4064 u27 27) u91 91),(R Z6928 u44 44),(R u1 Z45 1)⟩,⟨Z897,Z4686,(R Z7535 u44 44),Z897⟩,⟨Z1846,(R (R Z5441 u27 27) u91 91),Z1846,Z1846⟩,⟨Z2848,(R Z5784 u106 106),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z318 71),Z4283,Z7053,(R u71 Z318 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4991,(R Z7731 u119 119),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2012 71),(R (R Z5507 u27 27) u91 91),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3234 u61 61) u64 64),Z5857,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),Z4400,Z7193,(R (R Z490 u76 76) u106 106)⟩,⟨Z1317,Z5256,(R Z7819 u44 44),Z1317⟩,⟨(R u110 Z2323 110),Z5640,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3528,(R Z6747 u119 119),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z720 7),(R Z4562 u106 106),(R Z7359 u28 28),(R u7 Z720 7)⟩,⟨(R u1 Z1675 1),Z5365,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2551 121),(R Z5713 u106 106),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3756,(R Z6843 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4099,(R Z6957 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z942 u20 20) u27 27),Z4718,(R Z7592 u28 28),(R (R Z942 u20 20) u27 27)⟩,⟨Z1879,(R (R Z5458 u27 27) u91 91),Z1879,Z1879⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z5802 u107 107),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4316 u27 27) u91 91),(R Z7078 u44 44),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),(R Z5020 u106 106),(R Z7751 u28 28),(R u7 Z1143 7)⟩,⟨Z2062,(R Z5549 u106 106),Z2062,Z2062⟩,⟨Z3328,Z6077,Z3328,Z3328⟩⟩,⟨⟨Z599,Z4439,(R Z7250 u28 28),Z599⟩,⟨(R (R Z1469 u30 30) u61 61),Z5290,(R Z7846 u116 116),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2402,Z5661,Z2402,Z2402⟩,⟨Z3591,Z6768,Z3591,Z3591⟩⟩,⟨⟨(R u12 Z764 12),(R Z4587 u106 106),Z7416,(R u12 Z764 12)⟩,⟨Z1726,(R Z5381 u106 106),Z1726,Z1726⟩,⟨Z2620,Z5731,Z2620,Z2620⟩,⟨Z3799,(R Z6861 u116 116),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R Z6891 u28 28),(R u1 Z15 1)⟩,⟨(R Z810 u76 76),Z4634,(R (R Z7452 u28 28) u119 119),(R Z810 u76 76)⟩,⟨Z1765,Z5403,Z1765,Z1765⟩,⟨Z2683,(R (R Z5755 u106 106) u107 107),Z2683,Z2683⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4216 u106 106),(R Z6998 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4941,(R Z7639 u44 44),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1928,(R (R (R Z5479 u27 27) u91 91) u107 107),Z1928,Z1928⟩,⟨(R u62 (R u57 Z2972 57) 62),Z5822,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z387,(R (R Z4344 u27 27) u91 91),(R Z7134 u28 28),Z387⟩,⟨Z1212,Z5052,(R Z7774 u116 116),Z1212⟩,⟨(R u121 Z2126 121),Z5606,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3390,(R (R Z6709 u116 116) u119 119),Z3390,Z3390⟩⟩,⟨⟨Z653,Z4491,(R (R Z7288 u44 44) u116 116),Z653⟩,⟨Z1588,(R (R (R Z5318 u27 27) u91 91) u107 107),Z1588,Z1588⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5682,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3661,(R Z6802 u44 44),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,Z6914,(R u65 Z32 65)⟩,⟨Z859,Z4659,(R Z7491 u28 28),Z859⟩,⟨Z1818,(R (R Z5428 u27 27) u91 91),Z1818,Z1818⟩,⟨(R (R (R Z2769 u118 118) u119 119) u125 125),(R Z5772 u106 106),(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z2769 u118 118) u119 119) u125 125)⟩⟩,⟨⟨Z298,(R (R Z4256 u27 27) u91 91),(R Z7031 u44 44),Z298⟩,⟨Z1072,(R (R Z4963 u27 27) u91 91),(R Z7690 u28 28),Z1072⟩,⟨(R u7 Z1981 7),(R (R Z5495 u27 27) u91 91),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z5842,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z450,Z4371,(R Z7163 u44 44),Z450⟩,⟨(R u121 Z1268 121),(R (R (R Z5213 u27 27) u91 91) u107 107),(R Z7794 u116 116),(R u121 Z1268 121)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z5627,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3498,Z6731,Z3498,Z3498⟩⟩,⟨⟨Z689,Z4535,Z7337,Z689⟩,⟨Z1637,Z5351,Z1637,Z1637⟩,⟨(R u57 Z2509 57),Z5700,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3710,Z6822,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4074,Z6932,(R u65 Z65 65)⟩,⟨(R u84 Z903 84),Z4695,(R Z7561 u44 44),(R u84 Z903 84)⟩,⟨Z1853,(R (R Z5446 u27 27) u91 91),Z1853,Z1853⟩,⟨Z2884,(R Z5788 u106 106),Z2884,Z2884⟩⟩,⟨⟨(R u71 Z322 71),Z4291,Z7059,(R u71 Z322 71)⟩,⟨Z1114,Z4996,(R Z7736 u28 28),Z1114⟩,⟨(R Z2024 u119 119),(R Z5522 u106 106),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),Z5861,(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z500 12),Z4411,(R Z7205 u28 28),(R u12 Z500 12)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5269 u106 106),(R Z7825 u116 116),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2334,Z5648,Z2334,Z2334⟩,⟨Z3534,Z6753,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z733 71),(R Z4570 u106 106),(R Z7375 u116 116),(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),Z5369,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2576,(R Z5717 u107 107),Z2576,Z2576⟩,⟨Z3762,(R (R Z6847 u28 28) u119 119),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4104,(R Z6969 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z950 84),Z4727,(R (R Z7596 u28 28) u119 119),(R u84 Z950 84)⟩,⟨Z1895,(R (R Z5463 u27 27) u91 91),Z1895,Z1895⟩,⟨(R u57 Z2940 57),(R Z5806 u107 107),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4321 u27 27) u91 91),Z7089,(R u7 Z339 7)⟩,⟨(R u7 Z1149 7),(R Z5027 u107 107),(R (R Z7755 u28 28) u44 44),(R u7 Z1149 7)⟩,⟨Z2070,Z5574,Z2070,Z2070⟩,⟨Z3337,Z6273,Z3337,Z3337⟩⟩,⟨⟨Z621,Z4448,(R (R Z7255 u28 28) u116 116),Z621⟩,⟨Z1484,Z5299,(R (R Z7850 u44 44) u119 119),Z1484⟩,⟨Z2408,(R Z5665 u106 106),Z2408,Z2408⟩,⟨Z3613,Z6773,Z3613,Z3613⟩⟩,⟨⟨Z774,(R Z4600 u107 107),Z7425,Z774⟩,⟨Z1735,(R Z5386 u107 107),Z1735,Z1735⟩,⟨Z2659,Z5738,Z2659,Z2659⟩,⟨Z3805,(R Z6865 u44 44),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,Z6895,(R u65 Z20 65)⟩,⟨(R u1 Z819 1),Z4640,(R Z7459 u116 116),(R u1 Z819 1)⟩,⟨Z1788,Z5407,Z1788,Z1788⟩,⟨(R Z2691 u20 20),(R (R Z5760 u106 106) u107 107),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z267,Z4227,Z7004,Z267⟩,⟨Z1046,Z4947,(R Z7646 u28 28),Z1046⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5483 u27 27) u91 91),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z3021 57),Z5827,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4350 u27 27) u91 91),(R Z7143 u116 116),(R u65 Z415 65)⟩,⟨(R u84 Z1220 84),Z5056,Z7779,(R u84 Z1220 84)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5610 u106 106),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3439,Z6716,Z3439,Z3439⟩⟩,⟨⟨(R Z673 u30 30),Z4502,(R Z7297 u28 28),(R Z673 u30 30)⟩,⟨(R Z1600 u91 91),(R (R Z5322 u27 27) u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z5686,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3670,Z6807,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3884,Z6920,(R u1 Z36 1)⟩,⟨(R Z885 u20 20),Z4666,(R Z7508 u44 44),(R Z885 u20 20)⟩,⟨Z1824,(R (R (R Z5433 u27 27) u91 91) u106 106),Z1824,Z1824⟩,⟨Z2827,(R Z5776 u106 106),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z306 7),Z4266,Z7037,(R u7 Z306 7)⟩,⟨Z1076,Z4977,(R Z7701 u44 44),Z1076⟩,⟨(R u7 Z1990 7),(R (R Z5499 u27 27) u91 91),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3120 u122 122) u128 128),Z5847,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4383 u106 106),Z7173,(R u12 Z456 12)⟩,⟨(R u121 Z1280 121),(R (R Z5218 u27 27) u91 91),(R Z7799 u44 44),(R u121 Z1280 121)⟩,⟨Z2295,Z5631,Z2295,Z2295⟩,⟨Z3505,(R Z6738 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z699 u94 94),Z4544,(R Z7342 u119 119),(R Z699 u94 94)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5356,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2535 121),Z5704,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3718,Z6833,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4083 u106 106),Z6938,(R u65 Z69 65)⟩,⟨Z907,Z4702,(R Z7568 u28 28),Z907⟩,⟨Z1862,(R (R Z5450 u27 27) u91 91),Z1862,Z1862⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z5792 u107 107),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4300,(R Z7067 u119 119),(R u71 Z327 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5008,(R (R Z7740 u28 28) u119 119),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2044,Z5527,Z2044,Z2044⟩,⟨Z3317,Z5867,Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4420,(R Z7223 u44 44),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u84 Z1431 84),(R Z5273 u106 106),(R Z7831 u119 119),(R u84 Z1431 84)⟩,⟨(R u126 (R u110 Z2377 110) 126),(R Z5653 u106 106),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3550,Z6757,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z742 71),(R Z4575 u106 106),(R Z7390 u116 116),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),(R (R Z5373 u106 106) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2586 u54 54),(R Z5721 u107 107),(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3776,(R Z6852 u44 44),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4112,(R Z6978 u44 44),(R u84 Z179 84)⟩,⟨(R u84 Z999 84),Z4921,(R Z7603 u116 116),(R u84 Z999 84)⟩,⟨Z1905,(R (R (R Z5467 u27 27) u91 91) u106 106),Z1905,Z1905⟩,⟨(R u57 Z2947 57),(R Z5810 u107 107),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4327 u27 27) u91 91),Z7104,(R u7 Z343 7)⟩,⟨(R u71 Z1167 71),Z5038,(R (R Z7761 u28 28) u116 116),(R u71 Z1167 71)⟩,⟨Z2075,Z5582,Z2075,Z2075⟩,⟨Z3353,(R Z6333 u44 44),Z3353,Z3353⟩⟩,⟨⟨Z631,Z4456,(R Z7263 u116 116),Z631⟩,⟨(R (R Z1495 u94 94) u125 125),Z5305,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2435,(R Z5669 u106 106),Z2435,Z2435⟩,⟨Z3618,(R Z6783 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z787,(R Z4610 u107 107),Z7435,Z787⟩,⟨Z1741,Z5390,Z1741,Z1741⟩,⟨(R Z2663 u116 116),Z5742,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3818,Z6871,Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3826,Z6884,(R u1 Z5 1)⟩,⟨Z800,(R Z4619 u107 107),(R Z7444 u28 28),Z800⟩,⟨Z1757,Z5395,Z1757,Z1757⟩,⟨Z2669,Z5748,Z2669,Z2669⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4195 u27 27) u91 91),(R Z6988 u44 44),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1008 84),Z4930,(R Z7622 u119 119),(R u84 Z1008 84)⟩,⟨Z1919,(R (R (R Z5472 u27 27) u91 91) u106 106),Z1919,Z1919⟩,⟨(R u121 Z2961 121),(R Z5815 u107 107),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4334 u27 27) u91 91) u107 107),(R Z7118 u28 28),(R u71 Z364 71)⟩,⟨Z1184,Z5045,(R (R Z7766 u28 28) u116 116),Z1184⟩,⟨Z2080,Z5590,Z2080,Z2080⟩,⟨Z3375,(R (R Z6565 u28 28) u119 119),Z3375,Z3375⟩⟩,⟨⟨Z641,Z4472,Z7272,Z641⟩,⟨Z1553,Z5311,Z1553,Z1553⟩,⟨(R Z2449 u107 107),(R Z5674 u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3641,(R Z6789 u44 44),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3873,(R Z6900 u119 119),(R u65 Z25 65)⟩,⟨(R u1 Z828 1),Z4647,(R Z7470 u44 44),(R u1 Z828 1)⟩,⟨Z1797,Z5414,Z1797,Z1797⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5765 u106 106),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z290,Z4240,Z7019,Z290⟩,⟨Z1056,(R (R Z4952 u27 27) u91 91),(R Z7656 u44 44),Z1056⟩,⟨Z1954,(R (R Z5488 u27 27) u91 91),Z1954,Z1954⟩,⟨(R u121 Z3046 121),Z5834,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4359 u27 27) u91 91),(R Z7150 u116 116),(R u65 Z427 65)⟩,⟨(R u84 Z1226 84),Z5201,(R Z7785 u116 116),(R u84 Z1226 84)⟩,⟨Z2206,(R Z5617 u107 107),Z2206,Z2206⟩,⟨Z3454,Z6723,Z3454,Z3454⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4516 u106 106),Z7314,(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1605 u91 91),Z5341,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2489,Z5692,Z2489,Z2489⟩,⟨Z3689,Z6813,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4060,Z6925,(R u1 Z41 1)⟩,⟨(R u84 Z891 84),Z4675,(R Z7523 u28 28),(R u84 Z891 84)⟩,⟨Z1834,(R (R Z5438 u27 27) u91 91),Z1834,Z1834⟩,⟨Z2842,(R Z5781 u106 106),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z315 7),(R Z4275 u106 106),Z7048,(R u7 Z315 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4988,(R (R Z7728 u44 44) u116 116),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),(R (R Z5504 u27 27) u91 91),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3231,Z5854,Z3231,Z3231⟩⟩,⟨⟨(R Z487 u76 76),Z4392,Z7189,(R Z487 u76 76)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5243,(R (R Z7813 u44 44) u116 116),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5637,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3522,(R Z6744 u44 44),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z714 7),(R Z4558 u106 106),(R Z7355 u28 28),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),Z5362,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),(R Z5709 u106 106),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3737,(R Z6840 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4092,(R Z6949 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z938 u20 20) u27 27),Z4708,(R Z7589 u28 28),(R (R Z938 u20 20) u27 27)⟩,⟨(R Z1869 u116 116),(R (R (R Z5455 u27 27) u91 91) u107 107),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R (R (R Z2926 u116 116) u118 118) u119 119) u128 128),(R Z5797 u107 107),(R (R (R (R Z2926 u116 116) u118 118) u119 119) u128 128),(R (R (R (R Z2926 u116 116) u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),Z4311,Z7073,(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),(R Z5016 u106 106),(R (R Z7746 u28 28) u116 116),(R u7 Z1137 7)⟩,⟨Z2057,(R (R Z5542 u106 106) u107 107),Z2057,Z2057⟩,⟨Z3325,Z5872,Z3325,Z3325⟩⟩,⟨⟨(R u12 Z557 12),(R Z4432 u106 106),(R Z7244 u44 44),(R u12 Z557 12)⟩,⟨Z1447,(R Z5282 u107 107),(R (R Z7842 u116 116) u119 119),Z1447⟩,⟨(R u126 (R u110 Z2394 110) 126),Z5658,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3568,(R Z6762 u116 116),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z751 71),(R Z4583 u106 106),(R Z7407 u44 44),(R u71 Z751 71)⟩,⟨Z1718,(R Z5378 u106 106),Z1718,Z1718⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z5727,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3793,Z6858,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,Z6888,(R u1 Z12 1)⟩,⟨(R Z807 u76 76),Z4628,(R (R Z7449 u28 28) u44 44),(R Z807 u76 76)⟩,⟨(R Z1762 u106 106),Z5400,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2677,Z5752,Z2677,Z2677⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4204,(R Z6995 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4935,(R Z7631 u119 119),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1923,(R (R (R Z5476 u27 27) u91 91) u107 107),Z1923,Z1923⟩,⟨(R u62 (R u57 Z2966 57) 62),Z5819,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4340 u27 27) u91 91),(R Z7131 u28 28),(R u71 Z368 71)⟩,⟨(R Z1205 u20 20),Z5049,Z7771,(R Z1205 u20 20)⟩,⟨(R u57 Z2086 57),Z5600,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3384,Z6653,Z3384,Z3384⟩⟩,⟨⟨Z650,Z4484,Z7278,Z650⟩,⟨Z1581,(R (R Z5315 u27 27) u91 91),Z1581,Z1581⟩,⟨(R Z2453 u107 107),(R Z5679 u107 107),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3647,(R Z6796 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3877,Z6911,(R u65 Z29 65)⟩,⟨(R u65 Z849 65),Z4655,(R (R Z7484 u44 44) u116 116),(R u65 Z849 65)⟩,⟨(R Z1815 u107 107),(R (R Z5424 u27 27) u91 91),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2764,(R Z5769 u106 106),Z2764,Z2764⟩⟩,⟨⟨Z295,Z4251,Z7024,Z295⟩,⟨Z1064,(R (R (R Z4956 u27 27) u91 91) u106 106),(R Z7674 u44 44),Z1064⟩,⟨Z1963,(R (R Z5492 u27 27) u91 91),Z1963,Z1963⟩,⟨(R (R Z3092 u44 44) u64 64),Z5839,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z440,(R (R Z4366 u27 27) u91 91),Z7158,Z440⟩,⟨Z1235,(R (R Z5210 u27 27) u91 91),(R Z7790 u119 119),Z1235⟩,⟨Z2285,(R Z5624 u107 107),Z2285,Z2285⟩,⟨Z3488,(R Z6727 u44 44),Z3488,Z3488⟩⟩,⟨⟨Z683,Z4526,Z7327,Z683⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5346,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2498,Z5696,Z2498,Z2498⟩,⟨Z3696,(R Z6817 u119 119),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4067,Z6929,(R u65 Z62 65)⟩,⟨Z899,Z4688,Z7536,Z899⟩,⟨Z1848,(R (R Z5443 u27 27) u91 91),Z1848,Z1848⟩,⟨Z2849,(R Z5785 u106 106),Z2849,Z2849⟩⟩,⟨⟨(R u71 Z319 71),Z4284,Z7055,(R u71 Z319 71)⟩,⟨Z1103,(R Z4992 u106 106),(R (R Z7732 u116 116) u119 119),Z1103⟩,⟨(R u71 Z2016 71),(R (R Z5508 u27 27) u91 91),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3235 u61 61) u64 64),Z5858,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z491 u106 106),Z4403,Z7195,(R Z491 u106 106)⟩,⟨Z1322,(R Z5258 u106 106),(R Z7821 u116 116),Z1322⟩,⟨(R u110 Z2325 110),Z5641,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3530,Z6748,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z722 7),(R Z4564 u106 106),Z7363,(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),Z5366,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2556,(R Z5714 u106 106),Z2556,Z2556⟩,⟨Z3758,(R (R Z6844 u28 28) u44 44),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4100,(R Z6961 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z943 u27 27),Z4719,(R (R Z7593 u28 28) u44 44),(R Z943 u27 27)⟩,⟨Z1885,(R (R Z5459 u27 27) u91 91),Z1885,Z1885⟩,⟨(R u57 Z2935 57),(R Z5803 u107 107),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4318 u27 27) u91 91),(R Z7080 u116 116),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),(R Z5024 u107 107),(R (R Z7752 u28 28) u116 116),(R u7 Z1145 7)⟩,⟨Z2067,(R Z5556 u107 107),Z2067,Z2067⟩,⟨Z3331,Z6089,Z3331,Z3331⟩⟩,⟨⟨Z609,Z4440,(R Z7252 u28 28),Z609⟩,⟨(R (R Z1470 u30 30) u61 61),Z5291,(R Z7847 u119 119),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2404,Z5662,Z2404,Z2404⟩,⟨Z3594,(R Z6769 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z768,(R Z4591 u107 107),(R Z7419 u44 44),Z768⟩,⟨Z1729,(R Z5382 u107 107),Z1729,Z1729⟩,⟨Z2623,Z5734,Z2623,Z2623⟩,⟨Z3800,(R Z6862 u119 119),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3858,Z6892,(R u1 Z17 1)⟩,⟨Z811,Z4635,Z7454,Z811⟩,⟨Z1773,Z5404,Z1773,Z1773⟩,⟨(R Z2688 u20 20),(R (R Z5757 u106 106) u107 107),(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨Z247,(R Z4219 u107 107),(R (R Z7000 u28 28) u119 119),Z247⟩,⟨Z1023,(R Z4942 u106 106),(R Z7641 u116 116),Z1023⟩,⟨Z1931,(R (R (R Z5480 u27 27) u91 91) u107 107),Z1931,Z1931⟩,⟨Z3018,Z5823,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4346 u27 27) u91 91),(R (R Z7135 u28 28) u116 116),(R u1 Z389 1)⟩,⟨(R u84 Z1213 84),Z5053,(R Z7775 u119 119),(R u84 Z1213 84)⟩,⟨(R u121 Z2128 121),Z5607,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3425,Z6713,Z3425,Z3425⟩⟩,⟨⟨Z654,Z4494,(R Z7291 u119 119),Z654⟩,⟨Z1589,(R (R Z5319 u27 27) u91 91),Z1589,Z1589⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5683,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3663,Z6803,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,(R Z6916 u119 119),(R u65 Z33 65)⟩,⟨Z864,Z4663,(R Z7499 u116 116),Z864⟩,⟨Z1819,(R (R Z5429 u27 27) u91 91),Z1819,Z1819⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z5773 u106 106),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z302 7),Z4260,(R (R Z7032 u44 44) u116 116),(R u7 Z302 7)⟩,⟨Z1073,(R (R Z4964 u27 27) u91 91),(R Z7692 u28 28),Z1073⟩,⟨(R u7 Z1984 7),(R (R Z5496 u27 27) u91 91),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3107,Z5844,Z3107,Z3107⟩⟩,⟨⟨(R u12 Z452 12),Z4372,(R Z7165 u116 116),(R u12 Z452 12)⟩,⟨(R u121 Z1270 121),(R (R Z5214 u27 27) u91 91),(R Z7795 u119 119),(R u121 Z1270 121)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z5628,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3500,Z6732,Z3500,Z3500⟩⟩,⟨⟨(R u110 Z691 110),Z4536,Z7338,(R u110 Z691 110)⟩,⟨Z1638,Z5352,Z1638,Z1638⟩,⟨(R u57 Z2512 57),Z5701,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3712,Z6823,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4076,Z6934,(R u65 Z66 65)⟩,⟨(R u84 Z904 84),Z4696,(R (R Z7562 u44 44) u116 116),(R u84 Z904 84)⟩,⟨Z1855,(R (R Z5447 u27 27) u91 91),Z1855,Z1855⟩,⟨Z2885,(R Z5789 u107 107),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z324 71),Z4292,Z7061,(R u71 Z324 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z4997,(R (R Z7737 u28 28) u44 44),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2030,(R Z5523 u107 107),Z2030,Z2030⟩,⟨(R (R Z3260 u125 125) u128 128),Z5862,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z519 u27 27),Z4412,(R Z7211 u44 44),(R Z519 u27 27)⟩,⟨(R Z1338 u122 122),(R Z5270 u106 106),(R Z7827 u44 44),(R Z1338 u122 122)⟩,⟨Z2336,Z5649,Z2336,Z2336⟩,⟨Z3545,(R Z6754 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z736 71),(R Z4571 u106 106),Z7380,(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),Z5370,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2581 u54 54),(R Z5718 u107 107),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3763,Z6848,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z141,Z4107,(R Z6970 u119 119),Z141⟩,⟨(R Z969 u91 91),Z4728,Z7598,(R Z969 u91 91)⟩,⟨Z1897,(R (R (R (R Z5464 u27 27) u91 91) u106 106) u107 107),Z1897,Z1897⟩,⟨(R u57 Z2941 57),(R Z5807 u107 107),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4322 u27 27) u91 91),Z7090,(R u7 Z340 7)⟩,⟨(R u71 Z1158 71),Z5034,(R (R Z7757 u28 28) u116 116),(R u71 Z1158 71)⟩,⟨Z2072,Z5575,Z2072,Z2072⟩,⟨Z3341,Z6281,Z3341,Z3341⟩⟩,⟨⟨Z623,Z4450,(R (R Z7256 u28 28) u119 119),Z623⟩,⟨Z1485,Z5301,(R (R (R Z7851 u44 44) u116 116) u119 119),Z1485⟩,⟨Z2411,(R Z5666 u106 106),Z2411,Z2411⟩,⟨Z3614,Z6776,Z3614,Z3614⟩⟩,⟨⟨(R u12 Z775 12),(R Z4602 u107 107),Z7428,(R u12 Z775 12)⟩,⟨Z1736,(R Z5387 u107 107),Z1736,Z1736⟩,⟨(R (R Z2660 u116 116) u119 119),Z5739,(R (R Z2660 u116 116) u119 119),(R (R Z2660 u116 116) u119 119)⟩,⟨Z3806,(R Z6867 u116 116),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,Z6896,(R u65 Z21 65)⟩,⟨(R u1 Z821 1),Z4642,Z7461,(R u1 Z821 1)⟩,⟨Z1790,Z5408,Z1790,Z1790⟩,⟨(R Z2692 u20 20),(R Z5761 u106 106),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨Z268,Z4228,(R Z7005 u44 44),Z268⟩,⟨Z1049,Z4948,(R (R Z7648 u28 28) u44 44),Z1049⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5484 u27 27) u91 91),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3029 57),Z5830,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4352 u27 27) u91 91),Z7145,(R u65 Z418 65)⟩,⟨(R u84 Z1221 84),(R (R Z5193 u27 27) u91 91),(R Z7780 u116 116),(R u84 Z1221 84)⟩,⟨(R Z2161 u46 46),(R Z5612 u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3443,Z6718,Z3443,Z3443⟩⟩,⟨⟨(R Z674 u46 46),Z4506,Z7298,(R Z674 u46 46)⟩,⟨(R Z1601 u91 91),(R (R Z5323 u27 27) u91 91),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u110 Z2481 110),Z5687,(R u110 Z2481 110),(R u110 Z2481 110)⟩,⟨Z3671,(R Z6808 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3885,Z6921,(R u1 Z37 1)⟩,⟨(R Z886 u20 20),Z4667,(R Z7510 u116 116),(R Z886 u20 20)⟩,⟨Z1825,(R (R (R Z5434 u27 27) u91 91) u107 107),Z1825,Z1825⟩,⟨Z2828,(R Z5777 u106 106),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z307 7),Z4268,Z7040,(R u7 Z307 7)⟩,⟨Z1077,Z4979,(R Z7703 u116 116),Z1077⟩,⟨(R u7 Z1992 7),(R (R Z5500 u27 27) u91 91),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3121 u116 116) u122 122),Z5848,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z459,(R Z4384 u106 106),(R Z7178 u28 28),Z459⟩,⟨(R Z1282 u91 91),(R (R Z5220 u27 27) u91 91),(R Z7801 u116 116),(R Z1282 u91 91)⟩,⟨Z2310,Z5632,Z2310,Z2310⟩,⟨Z3506,Z6740,Z3506,Z3506⟩⟩,⟨⟨Z705,Z4546,Z7347,Z705⟩,⟨(R (R Z1655 u94 94) u128 128),Z5357,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u121 Z2538 121),Z5705,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3719,Z6834,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4084 u106 106),Z6939,(R u65 Z70 65)⟩,⟨Z908,Z4703,Z7571,Z908⟩,⟨(R Z1865 u116 116),(R (R Z5451 u27 27) u91 91),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z5793 u107 107),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4304,Z7069,(R u71 Z328 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5010,(R Z7742 u28 28),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2047,Z5528,Z2047,Z2047⟩,⟨Z3318,Z5868,Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4427,Z7224,(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1433,(R Z5275 u106 106),(R (R Z7832 u116 116) u119 119),Z1433⟩,⟨(R u126 (R u110 Z2382 110) 126),(R Z5654 u107 107),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3551,Z6758,Z3551,Z3551⟩⟩,⟨⟨(R u71 Z745 71),(R Z4576 u106 106),(R Z7391 u119 119),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),(R Z5374 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z5722 u107 107),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3778,Z6853,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4115,Z6979,(R u84 Z183 84)⟩,⟨(R u84 Z1001 84),Z4924,Z7612,(R u84 Z1001 84)⟩,⟨Z1908,(R (R (R Z5468 u27 27) u91 91) u106 106),Z1908,Z1908⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z5811 u107 107),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4328 u27 27) u91 91),(R Z7108 u28 28),(R u7 Z344 7)⟩,⟨(R u71 Z1169 71),Z5039,(R (R Z7762 u28 28) u119 119),(R u71 Z1169 71)⟩,⟨Z2076,Z5584,Z2076,Z2076⟩,⟨Z3357,Z6337,Z3357,Z3357⟩⟩,⟨⟨Z632,Z4459,Z7265,Z632⟩,⟨(R (R Z1496 u94 94) u125 125),Z5306,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2437,(R Z5670 u106 106),Z2437,Z2437⟩,⟨Z3619,Z6784,Z3619,Z3619⟩⟩,⟨⟨Z788,(R Z4611 u107 107),Z7439,Z788⟩,⟨Z1744,Z5391,Z1744,Z1744⟩,⟨(R (R Z2664 u116 116) u119 119),Z5743,(R (R Z2664 u116 116) u119 119),(R (R Z2664 u116 116) u119 119)⟩,⟨Z3821,(R Z6874 u44 44),Z3821,Z3821⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3827,Z6885,(R u1 Z6 1)⟩,⟨Z804,Z4622,(R Z7445 u28 28),Z804⟩,⟨(R Z1759 u106 106),Z5396,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2671,Z5749,Z2671,Z2671⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4196 u27 27) u91 91),(R Z6990 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1010 84),Z4931,(R Z7627 u44 44),(R u84 Z1010 84)⟩,⟨Z1920,(R (R (R Z5473 u27 27) u91 91) u107 107),Z1920,Z1920⟩,⟨(R u121 Z2962 121),(R Z5816 u107 107),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4335 u27 27) u91 91) u107 107),(R Z7128 u28 28),(R u71 Z365 71)⟩,⟨Z1197,Z5046,(R (R Z7767 u28 28) u119 119),Z1197⟩,⟨Z2081,Z5596,Z2081,Z2081⟩,⟨Z3376,Z6577,Z3376,Z3376⟩⟩,⟨⟨Z644,(R Z4474 u106 106),Z7273,Z644⟩,⟨Z1556,Z5312,Z1556,Z1556⟩,⟨(R Z2450 u107 107),(R Z5675 u107 107),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3642,(R Z6791 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3874,Z6902,(R u65 Z26 65)⟩,⟨(R u65 Z840 65),Z4651,(R Z7472 u116 116),(R u65 Z840 65)⟩,⟨Z1803,(R (R Z5419 u27 27) u91 91),Z1803,Z1803⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5766 u106 106),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z292,Z4244,(R Z7020 u116 116),Z292⟩,⟨Z1058,(R (R Z4953 u27 27) u91 91),(R Z7658 u116 116),Z1058⟩,⟨(R u110 Z1955 110),(R (R Z5489 u27 27) u91 91),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u121 Z3055 121),Z5835,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4360 u27 27) u91 91),Z7153,(R u65 Z430 65)⟩,⟨(R u84 Z1227 84),Z5204,(R Z7787 u44 44),(R u84 Z1227 84)⟩,⟨Z2207,(R Z5621 u107 107),Z2207,Z2207⟩,⟨Z3455,Z6724,Z3455,Z3455⟩⟩,⟨⟨Z679,(R Z4519 u107 107),Z7321,Z679⟩,⟨Z1606,(R Z5342 u106 106),Z1606,Z1606⟩,⟨(R u110 Z2491 110),Z5693,(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3690,(R Z6814 u44 44),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4062 u27 27) u91 91),Z6926,(R u1 Z42 1)⟩,⟨(R u84 Z892 84),Z4679,(R Z7526 u28 28),(R u84 Z892 84)⟩,⟨Z1837,(R (R Z5439 u27 27) u91 91),Z1837,Z1837⟩,⟨Z2843,(R Z5782 u106 106),Z2843,Z2843⟩⟩,⟨⟨(R u7 Z316 7),(R Z4276 u106 106),(R Z7049 u44 44),(R u7 Z316 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4989,(R (R Z7729 u44 44) u119 119),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),(R (R Z5505 u27 27) u91 91),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3232 u61 61) u64 64),Z5855,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4396,Z7191,(R (R Z488 u76 76) u106 106)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5245,(R (R Z7814 u44 44) u119 119),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5638,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3524,Z6745,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z716 7),(R Z4559 u106 106),(R Z7357 u28 28),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),(R Z5363 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),(R Z5710 u106 106),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3738,(R Z6841 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4094,Z6953,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z940 u20 20),Z4712,(R Z7590 u28 28),(R Z940 u20 20)⟩,⟨(R Z1870 u116 116),(R (R Z5456 u27 27) u91 91),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R (R Z2928 u118 118) u119 119) u128 128),(R Z5799 u107 107),(R (R (R Z2928 u118 118) u119 119) u128 128),(R (R (R Z2928 u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4314 u27 27) u91 91),Z7075,(R u71 Z333 71)⟩,⟨(R u7 Z1139 7),(R Z5018 u106 106),(R Z7749 u28 28),(R u7 Z1139 7)⟩,⟨Z2059,(R Z5543 u106 106),Z2059,Z2059⟩,⟨Z3326,Z6029,Z3326,Z3326⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),(R Z4435 u107 107),(R Z7248 u28 28),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨Z1461,(R Z5283 u107 107),(R (R Z7844 u44 44) u116 116),Z1461⟩,⟨(R u110 (R Z2396 u106 106) 110),Z5659,(R u110 (R Z2396 u106 106) 110),(R u110 (R Z2396 u106 106) 110)⟩,⟨Z3570,(R Z6763 u119 119),Z3570,Z3570⟩⟩,⟨⟨Z754,(R Z4584 u106 106),(R Z7413 u28 28),Z754⟩,⟨Z1723,(R Z5379 u106 106),Z1723,Z1723⟩,⟨Z2613,Z5728,Z2613,Z2613⟩,⟨Z3794,(R Z6859 u44 44),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3833,Z6889,(R u1 Z13 1)⟩,⟨Z808,Z4631,(R Z7450 u28 28),Z808⟩,⟨(R Z1763 u106 106),Z5401,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2678,(R (R Z5753 u106 106) u107 107),Z2678,Z2678⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4211,(R Z6996 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z4937 u27 27) u91 91),(R (R Z7632 u116 116) u119 119),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1924,(R (R (R Z5477 u27 27) u91 91) u107 107),Z1924,Z1924⟩,⟨(R u62 (R u57 Z2970 57) 62),Z5820,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4342 u27 27) u91 91),(R Z7132 u28 28),(R u71 Z369 71)⟩,⟨(R Z1207 u20 20),Z5050,(R Z7772 u44 44),(R Z1207 u20 20)⟩,⟨(R u57 Z2089 57),Z5602,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3385,Z6661,Z3385,Z3385⟩⟩,⟨⟨Z651,Z4488,(R Z7279 u44 44),Z651⟩,⟨Z1582,(R (R Z5316 u27 27) u91 91),Z1582,Z1582⟩,⟨Z2454,Z5680,Z2454,Z2454⟩,⟨Z3649,Z6799,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,Z6912,(R u65 Z30 65)⟩,⟨(R u65 Z854 65),Z4656,(R Z7487 u119 119),(R u65 Z854 65)⟩,⟨(R Z1816 u107 107),(R (R Z5425 u27 27) u91 91),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R (R Z2766 u118 118) u119 119) u125 125),(R Z5770 u106 106),(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩⟩,⟨⟨Z296,(R (R Z4254 u27 27) u91 91),(R Z7025 u116 116),Z296⟩,⟨Z1067,(R (R Z4958 u27 27) u91 91),(R Z7682 u44 44),Z1067⟩,⟨(R Z1973 u118 118),(R (R Z5493 u27 27) u91 91),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z3093 u28 28) u64 64),Z5840,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z443 12),(R (R Z4367 u27 27) u91 91),(R Z7159 u44 44),(R u12 Z443 12)⟩,⟨(R u57 Z1242 57),(R (R Z5211 u27 27) u91 91),(R (R Z7792 u44 44) u116 116),(R u57 Z1242 57)⟩,⟨(R (R Z2289 u106 106) u107 107),Z5625,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3489,Z6728,Z3489,Z3489⟩⟩,⟨⟨(R u110 Z685 110),Z4527,Z7329,(R u110 Z685 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5347,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2505 u128 128),Z5698,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3707,Z6818,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4068,(R Z6930 u116 116),(R u65 Z63 65)⟩,⟨(R u84 Z901 84),Z4691,(R Z7537 u116 116),(R u84 Z901 84)⟩,⟨Z1849,(R (R (R Z5444 u27 27) u91 91) u106 106),Z1849,Z1849⟩,⟨Z2850,(R Z5786 u106 106),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z320 71),Z4286,Z7056,(R u71 Z320 71)⟩,⟨Z1105,(R Z4993 u107 107),(R Z7733 u28 28),Z1105⟩,⟨(R u71 Z2018 71),Z5519,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3256,Z5859,Z3256,Z3256⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),Z4404,(R Z7198 u44 44),(R (R Z492 u76 76) u106 106)⟩,⟨Z1328,Z5264,(R Z7822 u119 119),Z1328⟩,⟨(R u110 Z2330 110),Z5642,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3531,Z6749,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z723 7),(R Z4567 u106 106),Z7367,(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),Z5367,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,(R Z5715 u106 106),Z2560,Z2560⟩,⟨Z3759,(R Z6845 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4102,Z6964,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z944 84),Z4722,(R Z7594 u28 28),(R u84 Z944 84)⟩,⟨Z1893,(R (R Z5460 u27 27) u91 91),Z1893,Z1893⟩,⟨(R u57 Z2936 57),(R Z5804 u107 107),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4319 u27 27) u91 91),(R Z7081 u119 119),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),(R Z5025 u107 107),(R (R Z7753 u28 28) u119 119),(R u7 Z1146 7)⟩,⟨Z2068,Z5564,Z2068,Z2068⟩,⟨Z3333,Z6245,Z3333,Z3333⟩⟩,⟨⟨Z615,Z4443,(R (R Z7253 u28 28) u44 44),Z615⟩,⟨(R (R Z1471 u30 30) u61 61),Z5296,(R (R Z7848 u116 116) u119 119),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2405,(R (R Z5663 u106 106) u107 107),Z2405,Z2405⟩,⟨Z3595,Z6770,Z3595,Z3595⟩⟩,⟨⟨(R u12 Z770 12),(R Z4595 u107 107),Z7420,(R u12 Z770 12)⟩,⟨Z1730,(R Z5383 u107 107),Z1730,Z1730⟩,⟨Z2632,Z5736,Z2632,Z2632⟩,⟨Z3801,Z6863,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,Z6893,(R u1 Z18 1)⟩,⟨(R u1 Z814 1),Z4636,Z7456,(R u1 Z814 1)⟩,⟨Z1779,Z5405,Z1779,Z1779⟩,⟨(R Z2689 u20 20),(R (R Z5758 u106 106) u107 107),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z261,Z4223,Z7002,Z261⟩,⟨Z1032,(R Z4943 u107 107),(R Z7643 u28 28),Z1032⟩,⟨Z1937,(R (R Z5481 u27 27) u91 91),Z1937,Z1937⟩,⟨(R u57 Z3019 57),Z5825,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4347 u27 27) u91 91),(R (R Z7136 u28 28) u119 119),(R u1 Z392 1)⟩,⟨(R u84 Z1215 84),Z5054,Z7777,(R u84 Z1215 84)⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z5608 u106 106) u107 107),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3427,Z6714,Z3427,Z3427⟩⟩,⟨⟨Z657,Z4496,(R (R Z7292 u116 116) u119 119),Z657⟩,⟨Z1594,(R (R Z5320 u27 27) u91 91),Z1594,Z1594⟩,⟨(R (R Z2478 u46 46) u64 64),Z5684,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3666,(R Z6805 u119 119),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,Z6917,(R u65 Z34 65)⟩,⟨Z869,Z4664,Z7503,Z869⟩,⟨Z1821,(R (R Z5431 u27 27) u91 91),Z1821,Z1821⟩,⟨(R (R Z2771 u119 119) u125 125),(R Z5774 u106 106),(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),Z4263,(R Z7035 u119 119),(R u7 Z304 7)⟩,⟨Z1074,(R (R Z4965 u27 27) u91 91),(R (R Z7693 u28 28) u44 44),Z1074⟩,⟨(R u7 Z1986 7),(R (R Z5497 u27 27) u91 91),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z5845,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u12 Z453 12),Z4379,(R (R Z7168 u44 44) u116 116),(R u12 Z453 12)⟩,⟨(R u121 Z1271 121),(R (R Z5215 u27 27) u91 91),(R (R Z7796 u116 116) u119 119),(R u121 Z1271 121)⟩,⟨(R (R Z2293 u76 76) u107 107),Z5629,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3501,Z6735,Z3501,Z3501⟩⟩,⟨⟨(R u110 Z693 110),Z4539,Z7340,(R u110 Z693 110)⟩,⟨Z1640,(R Z5353 u106 106),Z1640,Z1640⟩,⟨(R u57 Z2515 57),Z5702,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3713,Z6826,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4079,(R Z6936 u28 28),(R u65 Z67 65)⟩,⟨(R u84 Z905 84),Z4699,(R (R Z7563 u44 44) u119 119),(R u84 Z905 84)⟩,⟨Z1857,(R (R Z5448 u27 27) u91 91),Z1857,Z1857⟩,⟨Z2888,(R Z5790 u107 107),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z325 71),Z4295,Z7062,(R u71 Z325 71)⟩,⟨(R Z1125 u118 118),Z5000,(R Z7738 u28 28),(R Z1125 u118 118)⟩,⟨Z2041,Z5524,Z2041,Z2041⟩,⟨(R (R (R Z3261 u119 119) u125 125) u128 128),Z5864,(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4416,(R Z7217 u28 28),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5271 u106 106),(R (R Z7828 u44 44) u116 116),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2339,Z5650,Z2339,Z2339⟩,⟨Z3546,Z6755,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z739 71),(R Z4572 u106 106),(R Z7384 u44 44),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),Z5371,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2582 u54 54),(R Z5719 u107 107),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3764,Z6849,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4108,Z6973,(R u12 Z156 12)⟩,⟨(R u84 Z997 84),Z4730,(R Z7601 u44 44),(R u84 Z997 84)⟩,⟨Z1898,(R (R (R Z5465 u27 27) u91 91) u106 106),Z1898,Z1898⟩,⟨(R u57 Z2945 57),(R Z5808 u107 107),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4323 u27 27) u91 91),(R Z7093 u116 116),(R u7 Z341 7)⟩,⟨(R u71 Z1161 71),Z5036,(R (R Z7759 u28 28) u44 44),(R u71 Z1161 71)⟩,⟨Z2073,Z5576,Z2073,Z2073⟩,⟨Z3351,Z6313,Z3351,Z3351⟩⟩,⟨⟨Z625,Z4451,(R Z7261 u44 44),Z625⟩,⟨Z1487,Z5302,(R (R Z7852 u116 116) u119 119),Z1487⟩,⟨Z2413,(R Z5667 u106 106),Z2413,Z2413⟩,⟨Z3615,Z6780,Z3615,Z3615⟩⟩,⟨⟨(R u12 Z776 12),(R Z4606 u107 107),(R Z7432 u116 116),(R u12 Z776 12)⟩,⟨Z1738,(R Z5388 u107 107),Z1738,Z1738⟩,⟨(R (R Z2661 u116 116) u119 119),Z5740,(R (R Z2661 u116 116) u119 119),(R (R Z2661 u116 116) u119 119)⟩,⟨Z3808,(R Z6868 u119 119),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R Z6897 u44 44),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),Z4643,(R Z7464 u44 44),(R u1 Z823 1)⟩,⟨Z1791,Z5411,Z1791,Z1791⟩,⟨Z2719,(R Z5762 u106 106),Z2719,Z2719⟩⟩,⟨⟨Z269,Z4232,Z7006,Z269⟩,⟨Z1051,Z4949,(R (R Z7650 u28 28) u116 116),Z1051⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5485 u27 27) u91 91),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z3030 57),Z5831,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4356 u27 27) u91 91),Z7146,(R u65 Z421 65)⟩,⟨Z1223,Z5197,Z7782,Z1223⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5613 u106 106),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3445,Z6719,Z3445,Z3445⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4510,Z7300,(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1602 u91 91),(R (R Z5324 u27 27) u91 91),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u110 Z2482 110),Z5688,(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨Z3672,Z6810,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3886,(R Z6922 u28 28),(R u1 Z38 1)⟩,⟨(R Z887 u20 20),Z4668,Z7516,(R Z887 u20 20)⟩,⟨Z1828,(R (R Z5435 u27 27) u91 91),Z1828,Z1828⟩,⟨Z2830,(R Z5778 u106 106),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z308 7),Z4270,Z7042,(R u7 Z308 7)⟩,⟨Z1079,Z4985,(R Z7723 u44 44),Z1079⟩,⟨(R u7 Z1993 7),(R (R Z5501 u27 27) u91 91),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z5850,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z460,(R Z4387 u107 107),Z7179,Z460⟩,⟨Z1288,(R (R Z5221 u27 27) u91 91),(R Z7808 u44 44),Z1288⟩,⟨Z2313,Z5634,Z2313,Z2313⟩,⟨Z3517,Z6741,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z707 7),Z4550,Z7348,(R u7 Z707 7)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5358,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u121 Z2541 121),Z5706,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3722,(R Z6835 u44 44),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4087 u107 107),Z6940,(R u65 Z71 65)⟩,⟨Z909,Z4704,(R Z7577 u119 119),Z909⟩,⟨Z1866,(R (R Z5452 u27 27) u91 91),Z1866,Z1866⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z5794 u107 107),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4306,Z7070,(R u71 Z329 71)⟩,⟨Z1129,Z5011,(R Z7743 u28 28),Z1129⟩,⟨Z2052,Z5529,Z2052,Z2052⟩,⟨Z3319,Z5869,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z547 12),Z4428,(R Z7225 u116 116),(R u12 Z547 12)⟩,⟨(R u84 Z1435 84),(R Z5276 u106 106),(R Z7833 u44 44),(R u84 Z1435 84)⟩,⟨(R u126 (R u110 Z2384 110) 126),Z5655,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3563,Z6759,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z746 71),(R Z4579 u106 106),(R (R Z7393 u44 44) u116 116),(R u71 Z746 71)⟩,⟨Z1706,(R Z5375 u106 106),Z1706,Z1706⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z5723 u107 107),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3780,(R Z6854 u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4116,(R Z6980 u116 116),(R u84 Z186 84)⟩,⟨(R u84 Z1002 84),Z4926,Z7615,(R u84 Z1002 84)⟩,⟨Z1909,(R (R (R Z5469 u27 27) u91 91) u106 106),Z1909,Z1909⟩,⟨(R u121 Z2955 121),(R Z5812 u107 107),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4330 u27 27) u91 91) u106 106),Z7112,(R u71 Z361 71)⟩,⟨(R u71 Z1172 71),Z5040,(R (R Z7763 u28 28) u44 44),(R u71 Z1172 71)⟩,⟨Z2077,Z5585,Z2077,Z2077⟩,⟨Z3359,(R Z6409 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z635,Z4462,Z7266,Z635⟩,⟨(R (R Z1497 u94 94) u125 125),Z5308,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2441,(R Z5671 u106 106),Z2441,Z2441⟩,⟨Z3620,Z6785,Z3620,Z3620⟩⟩,⟨⟨Z794,(R Z4612 u107 107),(R Z7440 u44 44),Z794⟩,⟨Z1750,Z5392,Z1750,Z1750⟩,⟨(R Z2665 u119 119),Z5744,(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3823,(R Z6876 u116 116),Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34723 ok34723)
