import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s36427 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440987) (lf 1044943972181000260) (lf 90117)) (node (lf 11611185285) (lf 14228185172) (lf 11611185285) (lf 11611185285)) (node (lf 127557309112518) (lf 15435874358) (lf 127557309112518) (lf 127557309112518)) (node (lf 61030076604459) (lf 6125057704176870785044) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000833945388945089052676) (lf 85770967105564) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 102265050841116) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085524113) (lf 1053958868151468108) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986667575) (lf 118757590827034) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 94567328743468) (lf 1220629) (lf 1220629)) (node (lf 1387172460461703204) (lf 704552) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610245066907) (lf 765696606900404250) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211529) (lf 999910174259494944) (lf 3211529) (lf 3211529))) (node (node (lf 10478164982626875768844) (lf 864793387331960843) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 9445602264933595545776) (lf 12885426228) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1859683) (lf 7305604284502109274124) (lf 1859683) (lf 1859683)) (node (lf 3211569) (lf 855785095679164458) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1138823) (lf 3309929) (lf 1138823) (lf 1138823)) (node (lf 126455515504774) (lf 14630838362) (lf 126455515504774) (lf 126455515504774)) (node (lf 1053955576127045770) (lf 123157785346106) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1062978719843958954) (lf 936830091722784788) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 647199) (lf 85770967367708) (lf 647199) (lf 647199)) (node (lf 8707709976289488437388) (lf 10469605404) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916739) (lf 1117021358502264908) (lf 14295916739) (lf 14295916739)) (node (lf 1007723) (lf 8781415875692177211418) (lf 1007723) (lf 1007723))) (node (node (lf 47830836371475) (lf 105562176487476) (lf 47830836371475) (lf 47830836371475)) (node (lf 32439015923739) (lf 94563771793452) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241820749) (lf 999890384996515878) (lf 6241820749) (lf 6241820749)) (node (lf 3326223) (lf 891813892295540772) (lf 3326223) (lf 3326223))) (node (node (lf 2214846487) (lf 1116994971229945914) (lf 2214846487) (lf 2214846487)) (node (lf 14161633475) (lf 136347495612468) (lf 14161633475) (lf 14161633475)) (node (lf 15839592674) (lf 6272640659568023879692) (lf 15839592674) (lf 15839592674)) (node (lf 3506491) (lf 8781559999676346351658) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 1409392645) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 15704612970) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114897932) (lf 116561118134336) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943791) (lf 891795194289324054) (lf 16040943791) (lf 16040943791))) (node (node (lf 1695919) (lf 1116978478555529244) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 136349911810076) (lf 11745452199) (lf 11745452199)) (node (lf 120960574963860) (lf 1053962166686400598) (lf 120960574963860) (lf 120960574963860)) (node (lf 17248936127) (lf 972888580521803802) (lf 17248936127) (lf 17248936127))) (node (node (lf 14497022100) (lf 128651921014836) (lf 14497022100) (lf 14497022100)) (node (lf 12685107357) (lf 8634031084182186917932) (lf 12685107357) (lf 12685107357)) (node (lf 52232909938767) (lf 936859781422514250) (lf 52232909938767) (lf 52232909938767)) (node (lf 3375389) (lf 7453277330577507614758) (lf 3375389) (lf 3375389))) (node (node (lf 53328528793629) (lf 981894675969933323) (lf 53328528793629) (lf 53328528793629)) (node (lf 56630151012419) (lf 1116994970222805046) (lf 56630151012419) (lf 56630151012419)) (node (lf 128108608643271) (lf 999900281742016524) (lf 128108608643271) (lf 128108608643271)) (node (lf 3227973) (lf 7674755358550294872112) (lf 3227973) (lf 3227973)))) (node (node (node (lf 145140366835716) (lf 3539325) (lf 145140366835716) (lf 145140366835716)) (node (lf 26941055131685) (lf 94568469331996) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198023) (lf 116561655005256) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 936849887629803542) (lf 2023651) (lf 2023651))) (node (node (lf 114361021636748) (lf 123154362794024) (lf 114361021636748) (lf 114361021636748)) (node (lf 106114751766673) (lf 1053944574500093992) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101272265) (lf 136354072559706) (lf 15101272265) (lf 15101272265)) (node (lf 17248821441) (lf 909820588183601184) (lf 17248821441) (lf 17248821441))) (node (node (lf 120409073901723) (lf 9060401206) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953575611) (lf 136350985551916) (lf 12953575611) (lf 12953575611)) (node (lf 12986944728738600452128) (lf 666609715228344332) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3260711) (lf 909818389160558630) (lf 3260711) (lf 3260711))) (node (node (lf 6644129827) (lf 128651921014860) (lf 6644129827) (lf 6644129827)) (node (lf 44535120453701) (lf 981901273039798326) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076843046387410583718) (lf 6272586620770541846548) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211601) (lf 1071965575314260038) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 155659) (lf 3162463) (lf 118761215098948) (lf 155659)) (node (lf 30239724216359) (lf 1117009263874179083) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 16643981366) (lf 1663051) (lf 1663051)) (node (lf 109412288167125515646877738) (lf 828753600833699860) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 95118293049477) (lf 837755301926486044) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739125901) (lf 8633941003393546321948) (lf 130303739125901) (lf 130303739125901)) (node (lf 123159329751184) (lf 136347495612492) (lf 123159329751184) (lf 123159329751184)) (node (lf 2039929) (lf 6272640667264605274138) (lf 2039929) (lf 2039929))) (node (node (lf 46732801122309) (lf 94567328825388) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638307680279) (lf 1035951066443415592) (lf 34638307680279) (lf 34638307680279)) (node (lf 999920078253867162) (lf 96765278027808) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326217) (lf 828753601907441700) (lf 3326217) (lf 3326217))) (node (node (lf 103914386186381) (lf 954865384644313146) (lf 103914386186381) (lf 103914386186381)) (node (lf 1153027620096901296) (lf 116553870311476) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 13060772241828601151522) (lf 8559982881516640485388) (lf 13060772241828601151522) (lf 13060772241828601151522)) (node (lf 3391797) (lf 7453340383171314171946) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1204363) (lf 3162479) (lf 1204363) (lf 1204363)) (node (lf 3288670247) (lf 1117012562409111563) (lf 3288670247) (lf 3288670247)) (node (lf 44535388921925) (lf 8486403099391829803072) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742765) (lf 972886381095862292) (lf 7315742765) (lf 7315742765))) (node (node (lf 1187975) (lf 981870486713761803) (lf 1187975) (lf 1187975)) (node (lf 4228259887) (lf 8634031075386093895708) (lf 4228259887) (lf 4228259887)) (node (lf 981901281160872082) (lf 8265123246295321624660) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1007709) (lf 891813891624452122) (lf 1007709) (lf 1007709))) (node (node (lf 1252047977422446610) (lf 109960491499572) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 105016045559979) (lf 102266124582956) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832853205) (lf 909823889604427824) (lf 14832853205) (lf 14832853205)) (node (lf 3277077) (lf 7453340379872779288612) (lf 3277077) (lf 3277077))) (node (node (lf 4228112411) (lf 105562176667712) (lf 4228112411) (lf 4228112411)) (node (lf 46734412128323) (lf 1117012562409111604) (lf 46734412128323) (lf 46734412128323)) (node (lf 15839592612) (lf 828755799320117260) (lf 15839592612) (lf 15839592612)) (node (lf 3244351) (lf 999900284157935664) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (node (lf 129204361732267) (lf 85765531172892) (lf 129204361732267) (lf 129204361732267)) (node (lf 6376005711) (lf 8634058116775067467840) (lf 6376005711) (lf 6376005711)) (node (lf 958563) (lf 7453223278585886048278) (lf 958563) (lf 958563))) (node (node (lf 2214731789) (lf 105557411561483) (lf 2214731789) (lf 2214731789)) (node (lf 16040452263) (lf 1035922479140667432) (lf 16040452263) (lf 16040452263)) (node (lf 52232641372183) (lf 15033172054) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577716415) (lf 792723697592205344) (lf 16577716415) (lf 16577716415))) (node (node (lf 32437673615379) (lf 1138740) (lf 32437673615379) (lf 32437673615379)) (node (lf 1564735) (lf 11543429164) (lf 1564735) (lf 1564735)) (node (lf 15101321435) (lf 1044949471014486096) (lf 15101321435) (lf 15101321435)) (node (lf 3522845) (lf 8560081975002093977638) (lf 3522845) (lf 3522845))) (node (node (lf 53330676293649) (lf 13422911560) (lf 53330676293649) (lf 53330676293649)) (node (lf 12027736546106405347394) (lf 1008916274136809526) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 131407277777063) (lf 936825693676273676) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260743) (lf 972891880533131312) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1138699) (lf 9060122635) (lf 1138699) (lf 1138699)) (node (lf 59926403964965) (lf 85767007666204) (lf 59926403964965) (lf 59926403964965)) (node (lf 16040714439) (lf 8265123239698251857992) (lf 16040714439) (lf 16040714439)) (node (lf 1859763) (lf 936831191234412566) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 128652189450280) (lf 1812127763) (lf 1812127763)) (node (lf 864788446912544912) (lf 1053947873035026472) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1794139) (lf 136354475212896) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 108863999754272) (lf 3227907) (lf 3227907))) (node (node (lf 8043618172539944263818) (lf 119852807667723) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819325087) (lf 116553870131252) (lf 12819325087) (lf 12819325087)) (node (lf 123710025212113) (lf 972858892767887372) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162411) (lf 7674737338654227218470) (lf 3162411) (lf 3162411))) (node (node (lf 15235063971) (lf 1138764) (lf 15235063971) (lf 15235063971)) (node (lf 7047028807) (lf 1117009263874179126) (lf 7047028807) (lf 7047028807)) (node (lf 66527500754985) (lf 7453178241490100633620) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375445) (lf 999913478834339920) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548883) (lf 3408225) (lf 127557845188676) (lf 548883)) (node (lf 10846928735012546469922) (lf 123154631229526) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 58829979623499) (lf 12482871354) (lf 58829979623499) (lf 58829979623499)) (node (lf 130307900137643) (lf 7453250299084138692628) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 774704907479523466) (lf 900805696441352220) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 130304007577741) (lf 8043681221830785957916) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839167571) (lf 1117012562409111628) (lf 5839167571) (lf 5839167571)) (node (lf 206716307144808) (lf 6494019610548032061466) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 14295408787) (lf 1008900883859898412) (lf 14295408787) (lf 14295408787)) (node (lf 11437512784544503578662) (lf 1117021358502264872) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1810525) (lf 792723702625468452) (lf 1810525) (lf 1810525)) (node (lf 3260685) (lf 8560036937906308562980) (lf 3260685) (lf 3260685))) (node (node (lf 846763051944411276) (lf 102260353220619) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5570601027) (lf 622644) (lf 5570601027) (lf 5570601027)) (node (lf 1859747) (lf 855760899175350284) (lf 1859747) (lf 1859747)) (node (lf 3522869) (lf 7453376411968333201450) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597587) (lf 3342703) (lf 1597587) (lf 1597587)) (node (lf 7046766629) (lf 15033171979) (lf 7046766629) (lf 7046766629)) (node (lf 42336231399437) (lf 981890277923455040) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941677) (lf 8560199058696801173524) (lf 1941677) (lf 1941677))) (node (node (lf 1302667) (lf 1008892087766876188) (lf 1302667) (lf 1302667)) (node (lf 7449468971) (lf 10469687324) (lf 7449468971) (lf 7449468971)) (node (lf 12544308438262509879364) (lf 8486511196778003169364) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2105565) (lf 7453340374375221149722) (lf 2105565) (lf 2105565))) (node (node (lf 12416376981) (lf 116553870114827) (lf 12416376981) (lf 12416376981)) (node (lf 105015911211163) (lf 109962706092076) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832803997) (lf 111063023444042) (lf 14832803997) (lf 14832803997)) (node (lf 3277079) (lf 7674737337554715590692) (lf 3277079) (lf 3277079))) (node (node (lf 6375858207) (lf 1035933476472012864) (lf 6375858207) (lf 6375858207)) (node (lf 11953832472922519257092) (lf 15435874356) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 57731273252903) (lf 972870987395973132) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375425) (lf 891809487940780080) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (node (lf 129205167055019) (lf 1053928081825529884) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449731147) (lf 126456722931776) (lf 7449731147) (lf 7449731147)) (node (lf 974931) (lf 972868789043773462) (lf 974931) (lf 974931))) (node (node (lf 401425) (lf 5100601355) (lf 401425) (lf 401425)) (node (lf 35737416622121) (lf 128649974415400) (lf 35737416622121) (lf 35737416622121)) (node (lf 12618104419007622332438) (lf 15704342614) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140753998954686) (lf 792724797103849504) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 85232590831888008332066826) (lf 105562176487478) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356211743) (lf 9150566939844758159404) (lf 35738356211743) (lf 35738356211743)) (node (lf 14967070927) (lf 5682263784414951669772) (lf 14967070927) (lf 14967070927)) (node (lf 3277089) (lf 909828290939273254) (lf 3277089) (lf 3277089))) (node (node (lf 10625756967207516225552) (lf 116553870311435) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 127007486189767) (lf 116553870311478) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143526567) (lf 972886380558991372) (lf 131407143526567) (lf 131407143526567)) (node (lf 3162443) (lf 108863999754308) (lf 3162443) (lf 3162443)))) (node (node (node (lf 614411) (lf 85770966990876) (lf 614411) (lf 614411)) (node (lf 59926672416781) (lf 837755296490635292) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535523156041) (lf 123158724870216) (lf 44535523156041) (lf 44535523156041)) (node (lf 958549) (lf 999917874599149590) (lf 958549) (lf 958549))) (node (node (lf 12013707411) (lf 136348502523944) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 116553870311464) (lf 3691421747) (lf 3691421747)) (node (lf 104576584825608357357961290) (lf 747674512212148236) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293443) (lf 909831583300042784) (lf 3293443) (lf 3293443))) (node (node (lf 18143888236565) (lf 126452897726518) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926223028272) (lf 128649974431796) (lf 175926223028272) (lf 175926223028272)) (node (lf 123709890961617) (lf 5682272791614206427148) (lf 123709890961617) (lf 123709890961617)) (node (lf 3309867) (lf 972888581327110182) (lf 3309867) (lf 3309867))) (node (node (lf 12013887651) (lf 116557561380948) (lf 12013887651) (lf 12013887651)) (node (lf 7047094345) (lf 704566) (lf 7047094345) (lf 7047094345)) (node (lf 13282196222757367775272) (lf 747678904554356756) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3490133) (lf 909831583300091966) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1138821) (lf 3539297) (lf 8560226107782356140102) (lf 1138821)) (node (lf 127005338427555) (lf 136348502523990) (lf 127005338427555) (lf 127005338427555)) (node (lf 120410416439491) (lf 1053944574500323386) (lf 120410416439491) (lf 120410416439491)) (node (lf 129207851638955) (lf 936849887495585812) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 385041) (lf 85771235721244) (lf 385041) (lf 385041)) (node (lf 8707709976289488486564) (lf 85767678951452) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107619411) (lf 1117015860944044108) (lf 6107619411) (lf 6107619411)) (node (lf 136904835801273) (lf 7305676349792728727578) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14295408773) (lf 9060139060) (lf 14295408773) (lf 14295408773)) (node (lf 16711688377) (lf 1053936877918650412) (lf 16711688377) (lf 16711688377)) (node (lf 6241869853) (lf 101166210834470) (lf 6241869853) (lf 6241869853)) (node (lf 3211535) (lf 972870989006585892) (lf 3211535) (lf 3211535))) (node (node (lf 8117414155484147122316) (lf 1053944576446644282) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 6644392003) (lf 1117009263874179124) (lf 6644392003) (lf 6644392003)) (node (lf 15772442787) (lf 936825693675978764) (lf 15772442787) (lf 15772442787)) (node (lf 3522871) (lf 7674755355251759988778) (lf 3522871) (lf 3522871)))) (node (node (node (lf 106501) (lf 3424627) (lf 106501) (lf 106501)) (node (lf 32438747504683) (lf 15435874315) (lf 32438747504683) (lf 32438747504683)) (node (lf 59928551661581) (lf 12885524544) (lf 59928551661581) (lf 59928551661581)) (node (lf 1648378493358686254) (lf 828747003898052630) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1433735) (lf 1053928084040663068) (lf 1433735) (lf 1433735)) (node (lf 11879702699) (lf 123155772080156) (lf 11879702699) (lf 11879702699)) (node (lf 119311307530389) (lf 9150621005030519259220) (lf 119311307530389) (lf 119311307530389)) (node (lf 1810621) (lf 7453376403172240179226) (lf 1810621) (lf 1810621))) (node (node (lf 12349259924) (lf 119855827861556) (lf 12349259924) (lf 12349259924)) (node (lf 855787295844155546) (lf 1008900880974053420) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332690034767) (lf 909831586588475454) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244315) (lf 828755801064947750) (lf 3244315) (lf 3244315))) (node (node (lf 12819095703) (lf 954873081494143048) (lf 12819095703) (lf 12819095703)) (node (lf 56629748359235) (lf 954865381221548086) (lf 56629748359235) (lf 56629748359235)) (node (lf 108203214782563847118798886) (lf 101164465553420) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522881) (lf 7453376415266868084784) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1630343) (lf 3416479) (lf 1630343) (lf 1630343)) (node (lf 8633913991695816810634) (lf 8043555121041219354652) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027448523) (lf 954873077803089992) (lf 14027448523) (lf 14027448523)) (node (lf 811091) (lf 7453277321781414592534) (lf 811091) (lf 811091))) (node (node (lf 5436219409) (lf 9060401192) (lf 5436219409) (lf 5436219409)) (node (lf 11215841098488869093392) (lf 123151745204264) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 136903762026697) (lf 9150593986731289870426) (lf 136903762026697) (lf 136903762026697)) (node (lf 2105569) (lf 936839987327189024) (lf 2105569) (lf 2105569))) (node (node (lf 120407194837147) (lf 5100716043) (lf 120407194837147) (lf 120407194837147)) (node (lf 11732417495893667069982) (lf 9150593961442522431532) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332689952801) (lf 6272559594774731063308) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309861) (lf 1044936279760633894) (lf 3309861) (lf 3309861))) (node (node (lf 6644080675) (lf 119852807847947) (lf 6644080675) (lf 6644080675)) (node (lf 1035937878814244998) (lf 128649974612022) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407143297191) (lf 8781559983183671934988) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342667) (lf 130854232637508) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1663115) (lf 774704907143184412) (lf 1663115) (lf 1663115)) (node (lf 11068532859376786292748) (lf 1008892084880850972) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 101553310987325458780586000) (lf 136352864600136) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147479) (lf 84666959003674) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 837764092583575563) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 1008922871206674472) (lf 12550824099) (lf 12550824099)) (node (lf 122610379350219) (lf 909804098797781004) (lf 122610379350219) (lf 122610379350219)) (node (lf 3514795) (lf 936857579513495584) (lf 3514795) (lf 3514795))) (node (node (lf 51129505521685) (lf 442379) (lf 51129505521685) (lf 51129505521685)) (node (lf 141300197744825) (lf 1035930175722176564) (lf 141300197744825) (lf 141300197744825)) (node (lf 1153045214564942040) (lf 6493947545257412608012) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3457325) (lf 999917875672891430) (lf 3457325) (lf 3457325))) (node (node (lf 29140078338083) (lf 1008922874092453972) (lf 29140078338083) (lf 29140078338083)) (node (lf 128107668906183) (lf 14630469686) (lf 128107668906183) (lf 128107668906183)) (node (lf 16712016073) (lf 891794094777696276) (lf 16712016073) (lf 16712016073)) (node (lf 3424599) (lf 7674755366246876266558) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 155653) (lf 3473755) (lf 936859778536783940) (lf 155653)) (node (lf 94569074278532) (lf 14227767307) (lf 94569074278532) (lf 94569074278532)) (node (lf 127557845983430) (lf 1117019159478976566) (lf 127557845983430) (lf 127557845983430)) (node (lf 58830516477995) (lf 6493992585651732906004) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 81000834017446539126980612) (lf 85765531074571) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577771) (lf 864776895462899740) (lf 130304007577771) (lf 130304007577771)) (node (lf 123159329751240) (lf 14227767372) (lf 123159329751240) (lf 123159329751240)) (node (lf 2040055) (lf 6272631660065350516762) (lf 2040055) (lf 2040055))) (node (node (lf 46731190509587) (lf 954857688062918700) (lf 46731190509587) (lf 46731190509587)) (node (lf 1387172460461703188) (lf 136347495612456) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610245001371) (lf 909811794976522266) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227913) (lf 1071967769371164704) (lf 3227913) (lf 3227913))) (node (node (lf 86322065875085) (lf 900822189115768890) (lf 86322065875085) (lf 86322065875085)) (node (lf 1153027620231151800) (lf 1008916274136809524) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7181492323) (lf 7453178237092054122508) (lf 7181492323) (lf 7181492323)) (node (lf 3244337) (lf 909828291207708714) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1204359) (lf 3359083) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 14630469643) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1053962173398212746) (lf 126456320278586) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1071985919098699946) (lf 118757188468756) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 647215) (lf 85767678558219) (lf 647215) (lf 647215)) (node (lf 1433647) (lf 1116978477548535836) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 16643981388) (lf 14295916691) (lf 14295916691)) (node (lf 1007707) (lf 7453277323980437848090) (lf 1007707) (lf 1007707))) (node (node (lf 47832446984211) (lf 105557411659787) (lf 47832446984211) (lf 47832446984211)) (node (lf 11585104751532957909034) (lf 1053936877918666796) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6241820701) (lf 909820591069544490) (lf 6241820701) (lf 6241820701)) (node (lf 3178773) (lf 909828290805055524) (lf 3178773) (lf 3178773))) (node (node (lf 4228128799) (lf 900825487650652224) (lf 4228128799) (lf 4228128799)) (node (lf 15235375299) (lf 1008926169741606964) (lf 15235375299) (lf 15235375299)) (node (lf 129757943185572) (lf 828753600296828940) (lf 129757943185572) (lf 129757943185572)) (node (lf 3522875) (lf 891813893100847152) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483134469) (lf 3375481) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532267570048622602) (lf 16644104312) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1695823) (lf 1053947873035206720) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 909809593067241494) (lf 16040911055) (lf 16040911055))) (node (node (lf 7600842271574581133446) (lf 9060122664) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 94561490010152) (lf 12819226795) (lf 12819226795)) (node (lf 120960776315028) (lf 14630469718) (lf 120960776315028) (lf 120960776315028)) (node (lf 17248805055) (lf 8560199061995336056858) (lf 17248805055) (lf 17248805055))) (node (node (lf 1269787) (lf 128652189450292) (lf 1269787) (lf 1269787)) (node (lf 12953559213) (lf 116559775957036) (lf 12953559213) (lf 12953559213)) (node (lf 12913153249393756454942) (lf 1044946172076949578) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3391773) (lf 7674638259462424887334) (lf 3391773) (lf 3391773))) (node (node (lf 53330676293663) (lf 1008916277022687304) (lf 53330676293663) (lf 53330676293663)) (node (lf 56630687883331) (lf 12885426230) (lf 56630687883331) (lf 56630687883331)) (node (lf 128108608643239) (lf 7453340366678639755276) (lf 128108608643239) (lf 128108608643239)) (node (lf 3162439) (lf 972888581998198832) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1188989886728896516) (lf 3383707) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 26941055131661) (lf 85765531271196) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 9150539933640156676168) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 7453340372176197894166) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 123151745089547) (lf 1204243) (lf 1204243)) (node (lf 864788446912544912) (lf 12482723880) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16711950553) (lf 126458870415456) (lf 16711950553) (lf 16711950553)) (node (lf 3162371) (lf 891809487940616224) (lf 3162371) (lf 3162371))) (node (node (lf 120409073868947) (lf 5771804683) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953575599) (lf 102258474139700) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457250336) (lf 7305577262904345001996) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309863) (lf 936839987327434790) (lf 3309863) (lf 3309863))) (node (node (lf 11208532131) (lf 128652189450316) (lf 11208532131) (lf 11208532131)) (node (lf 4899528773) (lf 1008922871206674486) (lf 4899528773) (lf 4899528773)) (node (lf 9076870067985174806694) (lf 7010456383720266088468) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244369) (lf 936859785516154954) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 286731) (lf 3244383) (lf 999913472794427460) (lf 286731)) (node (lf 56628540153895) (lf 119855827861590) (lf 56628540153895) (lf 56628540153895)) (node (lf 50033081294923) (lf 109963645616186) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407546245323) (lf 7305658332095684329492) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 6346382602072256233604) (lf 864776899422322716) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915728511141) (lf 105563585773596) (lf 103915728511141) (lf 103915728511141)) (node (lf 1008921229322158224) (lf 1008926169741606988) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1693419988264583272) (lf 828753601236353050) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10182836931262867980292) (lf 981879282806915083) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 30239992635415) (lf 15033172008) (lf 30239992635415) (lf 30239992635415)) (node (lf 999920078253801626) (lf 111058526748704) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178765) (lf 7453232293481722200100) (lf 3178765) (lf 3178765))) (node (node (lf 121506572230797) (lf 954865381221548043) (lf 121506572230797) (lf 121506572230797)) (node (lf 1597507) (lf 119852807847988) (lf 1597507) (lf 1597507)) (node (lf 1892579) (lf 8781343810401557757964) (lf 1892579) (lf 1892579)) (node (lf 3424565) (lf 909820588183814186) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335435) (lf 3244399) (lf 1335435) (lf 1335435)) (node (lf 7046766631) (lf 1035951068658057312) (lf 7046766631) (lf 7046766631)) (node (lf 59928820162635) (lf 8633977051981774651456) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315497005) (lf 8191246162823429537812) (lf 7315497005) (lf 7315497005))) (node (node (lf 1302673) (lf 981870490002604060) (lf 1302673) (lf 1302673)) (node (lf 7449485359) (lf 116558702215196) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 8634058127770183745620) (lf 1744981) (lf 1744981)) (node (lf 893021) (lf 909828290133966874) (lf 893021) (lf 893021))) (node (node (lf 1252047979033116695) (lf 5100699659) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 103916399583387) (lf 7822284272944942678060) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853149) (lf 909823890007081008) (lf 14832853149) (lf 14832853149)) (node (lf 3162391) (lf 972881984123027492) (lf 3162391) (lf 3162391))) (node (node (lf 6375596059) (lf 981890280943468608) (lf 6375596059) (lf 6375596059)) (node (lf 46734412161093) (lf 1053965465221333044) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 765688907030675468) (lf 1892455) (lf 1892455)) (node (lf 3277119) (lf 1044936280431722544) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630814725) (lf 3473785) (lf 4630814725) (lf 4630814725)) (node (lf 102815948431523) (lf 85767007567900) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449747535) (lf 119859653066816) (lf 7449747535) (lf 7449747535)) (node (lf 958547) (lf 828753600967917590) (lf 958547) (lf 958547))) (node (node (lf 3288473613) (lf 109960223064104) (lf 3288473613) (lf 3288473613)) (node (lf 16040583343) (lf 1053936877918584872) (lf 16040583343) (lf 16040583343)) (node (lf 65426780905495) (lf 1117015860944044118) (lf 65426780905495) (lf 65426780905495)) (node (lf 16040845503) (lf 891802890870751264) (lf 16040845503) (lf 16040845503))) (node (node (lf 50031738740763) (lf 136348502523956) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244535) (lf 1116987273641639980) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025195679) (lf 122060287205470) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178785) (lf 855785095410728998) (lf 3178785) (lf 3178785))) (node (node (lf 10625612834976808796176) (lf 1117002667811340360) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12027736550504854519879) (lf 1053952271081603126) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 135805324288199) (lf 118756651597836) (lf 135805324288199) (lf 135805324288199)) (node (lf 3293511) (lf 999917876343980080) (lf 3293511) (lf 3293511)))) (node (node (node (lf 106507) (lf 102263641554955) (lf 106507) (lf 106507)) (node (lf 59926403964941) (lf 954848888547082268) (lf 59926403964941) (lf 59926403964941)) (node (lf 16040845519) (lf 8634058121173113978952) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 7674737329858134196246) (lf 1728691) (lf 1728691))) (node (node (lf 5570256915) (lf 1105960) (lf 5570256915) (lf 5570256915)) (node (lf 105564995960976) (lf 12885426216) (lf 105564995960976) (lf 105564995960976)) (node (lf 52232909905947) (lf 128658296356966) (lf 52232909905947) (lf 52232909905947)) (node (lf 3252619) (lf 111063023042592) (lf 3252619) (lf 3252619))) (node (node (lf 8043618171440365453450) (lf 119856096297014) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 864796144299262110) (lf 5771804724) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123710025179345) (lf 8191020978444014092300) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195179) (lf 972886382303821862) (lf 3195179) (lf 3195179))) (node (node (lf 11476983971) (lf 136348502523980) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874309) (lf 119852807929910) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273269289) (lf 7674539170375017906196) (lf 57731273269289) (lf 57731273269289)) (node (lf 3391829) (lf 1071971072872398928) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548899) (lf 3440993) (lf 1071984262045827140) (lf 548899)) (node (lf 10847144907794660253730) (lf 126452897726550) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 99739700883462732043010058) (lf 8634031091878768312378) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411962059) (lf 828759098391920660) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 774704907278172292) (lf 900805692213133323) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 103915460010125) (lf 8265042150715703230492) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107603027) (lf 1035951066443415628) (lf 6107603027) (lf 6107603027)) (node (lf 136905775456473) (lf 828755800259641370) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 117108525670547) (lf 1053936880133685292) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512784544503578646) (lf 16643981352) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510321755) (lf 909817292534661156) (lf 6510321755) (lf 6510321755)) (node (lf 3293453) (lf 6494019616045590200356) (lf 3293453) (lf 3293453))) (node (node (lf 990878240020267148) (lf 981886982408585274) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6644342851) (lf 136347495530548) (lf 6644342851) (lf 6644342851)) (node (lf 15772475619) (lf 76970377609228) (lf 15772475619) (lf 15772475619)) (node (lf 3359031) (lf 7674737340853250474026) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597603) (lf 3482023) (lf 1597603) (lf 1597603)) (node (lf 7046832169) (lf 15033524320) (lf 7046832169) (lf 7046832169)) (node (lf 51132727140421) (lf 1008911876090331200) (lf 51132727140421) (lf 51132727140421)) (node (lf 1957999) (lf 972891878654083092) (lf 1957999) (lf 1957999))) (node (node (lf 1433739) (lf 1035913685262712860) (lf 1433739) (lf 1433739)) (node (lf 4228243495) (lf 8634058096983858167836) (lf 4228243495) (lf 4228243495)) (node (lf 12544308438262509879316) (lf 123159530176596) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2105533) (lf 8191210137324945391642) (lf 2105533) (lf 2105533))) (node (node (lf 14563860629) (lf 116557561364532) (lf 14563860629) (lf 14563860629)) (node (lf 102816351084699) (lf 9150485875051465343020) (lf 102816351084699) (lf 102816351084699)) (node (lf 1008927827197329564) (lf 114361558327376) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3293463) (lf 972886382169604132) (lf 3293463) (lf 3293463))) (node (node (lf 10671579287) (lf 12885426187) (lf 10671579287) (lf 10671579287)) (node (lf 11953868503918762827780) (lf 15704342580) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 56631493189671) (lf 828759097855049740) (lf 56631493189671) (lf 56631493189671)) (node (lf 3408193) (lf 909823886718697520) (lf 3408193) (lf 3408193)))) (node (node (node (lf 90169886736517) (lf 3219847) (lf 90169886736517) (lf 90169886736517)) (node (lf 129205167022243) (lf 10469310492) (lf 129205167022243) (lf 129205167022243)) (node (lf 6375989319) (lf 128655746220096) (lf 6375989319) (lf 6375989319)) (node (lf 974899) (lf 8560036930209727168534) (lf 974899) (lf 974899))) (node (node (lf 663569) (lf 9328754728) (lf 663569) (lf 663569)) (node (lf 35737416605737) (lf 426024) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709622493385) (lf 16643981398) (lf 123709622493385) (lf 123709622493385)) (node (lf 140753462083774) (lf 101166210138144) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 85232590957989897477251082) (lf 105557411676171) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576148527) (lf 8486511174787770613804) (lf 34638576148527) (lf 34638576148527)) (node (lf 14967070879) (lf 666609712812425228) (lf 14967070879) (lf 14967070879)) (node (lf 3195173) (lf 936849888703545382) (lf 3195173) (lf 3195173))) (node (node (lf 1335331) (lf 116557561364556) (lf 1335331) (lf 1335331)) (node (lf 127007486173379) (lf 5771984950) (lf 127007486173379) (lf 127007486173379)) (node (lf 127008828350631) (lf 7674755338759085572108) (lf 127008828350631) (lf 127008828350631)) (node (lf 3195211) (lf 111063023042628) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1155211) (lf 85764591550475) (lf 1155211) (lf 1155211)) (node (lf 59926403915789) (lf 900805692213346332) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412365) (lf 126457259802696) (lf 53331750412365) (lf 53331750412365)) (node (lf 958517) (lf 747682203089240090) (lf 958517) (lf 958517))) (node (node (lf 14161191059) (lf 94561490010123) (lf 14161191059) (lf 14161191059)) (node (lf 3959857203) (lf 5771984936) (lf 3959857203) (lf 3959857203)) (node (lf 104576584825608357357961242) (lf 765688910319009804) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3318163) (lf 108856349327392) (lf 3318163) (lf 3318163))) (node (node (lf 18143888236557) (lf 128651921014838) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926223028256) (lf 442420) (lf 175926223028256) (lf 175926223028256)) (node (lf 141302345441489) (lf 7453160222693544607756) (lf 141302345441489) (lf 141302345441489)) (node (lf 3375405) (lf 8560199068592405823526) (lf 3375405) (lf 3375405))) (node (node (lf 15235113123) (lf 981901276059746388) (lf 15235113123) (lf 15235113123)) (node (lf 12101532530700077023300) (lf 136347495612470) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16712016103) (lf 765693303332274196) (lf 16712016103) (lf 16712016103)) (node (lf 3539285) (lf 936853181466968126) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204357) (lf 3195235) (lf 8781695123058330501190) (lf 1204357)) (node (lf 95668720124038) (lf 1008926169741606923) (lf 95668720124038) (lf 95668720124038)) (node (lf 129207314800843) (lf 12482953274) (lf 129207314800843) (lf 129207314800843)) (node (lf 1071986469458690250) (lf 7453340371076686266388) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 647185) (lf 954848891969896476) (lf 647185) (lf 647185)) (node (lf 8707655931444491223180) (lf 981870486714155036) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839151123) (lf 15435874380) (lf 5839151123) (lf 5839151123)) (node (lf 1153058410315186392) (lf 7453250302382673575962) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 117108525670533) (lf 3624304651) (lf 117108525670533) (lf 117108525670533)) (node (lf 16644571321) (lf 11543150636) (lf 16644571321) (lf 16644571321)) (node (lf 6510321749) (lf 909818392046288934) (lf 6510321749) (lf 6510321749)) (node (lf 3244303) (lf 828759099465662500) (lf 3244303) (lf 3244303))) (node (node (lf 990895282651824268) (lf 1053944576715079738) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 13624729795) (lf 119852807929908) (lf 13624729795) (lf 13624729795)) (node (lf 15906709731) (lf 118756651302924) (lf 15906709731) (lf 15906709731)) (node (lf 3359035) (lf 972888581595545642) (lf 3359035) (lf 3359035)))) (node (node (node (lf 172037) (lf 3473779) (lf 172037) (lf 172037)) (node (lf 32438613270563) (lf 15436177510) (lf 32438613270563) (lf 32438613270563)) (node (lf 100344827939109294114947140) (lf 1116998268757835840) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13503516619794991923246) (lf 7010456384819777716246) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695879) (lf 10470088732) (lf 1695879) (lf 1695879)) (node (lf 11879702695) (lf 9150593952646429409308) (lf 11879702695) (lf 11879702695)) (node (lf 120960776315090) (lf 128657088397396) (lf 120960776315090) (lf 120960776315090)) (node (lf 140753327849660) (lf 7674737332057157451802) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 14496743572) (lf 119852807651339) (lf 14496743572) (lf 14496743572)) (node (lf 846779546229620890) (lf 1053936877918847020) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332690034719) (lf 118760007491646) (lf 53332690034719) (lf 53332690034719)) (node (lf 3277083) (lf 7453250308979743342630) (lf 3277083) (lf 3277083))) (node (node (lf 14966579351) (lf 109960223178824) (lf 14966579351) (lf 14966579351)) (node (lf 47834058006599) (lf 102260353220662) (lf 47834058006599) (lf 47834058006599)) (node (lf 108203214755541699262988326) (lf 891813890684928012) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3547567) (lf 7674737344151785357360) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4899282949) (lf 3441021) (lf 4899282949) (lf 4899282949)) (node (lf 8633913990596238000266) (lf 8264916049926136627228) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027448519) (lf 981894675969966152) (lf 14027448519) (lf 14027448519)) (node (lf 811059) (lf 855785094336987158) (lf 811059) (lf 811059))) (node (node (lf 11879456909) (lf 5771689995) (lf 11879456909) (lf 11879456909)) (node (lf 11215908654132681342992) (lf 126450682740776) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14564368585) (lf 126458467762266) (lf 14564368585) (lf 14564368585)) (node (lf 2105537) (lf 118758396182560) (lf 2105537) (lf 2105537))) (node (node (lf 102814874558611) (lf 116557292929078) (lf 102814874558611) (lf 102814874558611)) (node (lf 11732412989545260630046) (lf 126455380754476) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332555735073) (lf 6493920523659648335884) (lf 53332555735073) (lf 53332555735073)) (node (lf 3162407) (lf 1071957877524906022) (lf 3162407) (lf 3162407))) (node (node (lf 2886000675) (lf 119856096297036) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177416278150) (lf 622646) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 135805189808295) (lf 675621312529612820) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457357) (lf 936857586492899398) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1155085) (lf 85770967089180) (lf 1155085) (lf 1155085)) (node (lf 11068532857727317475340) (lf 10469425180) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12396576851988690042896) (lf 981901273039798348) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147447) (lf 891797393312579610) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 900814492534374444) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 1053958868151468072) (lf 12550824083) (lf 12550824083)) (node (lf 122610379350171) (lf 936825696562053132) (lf 122610379350171) (lf 122610379350171)) (node (lf 3547567) (lf 118760543928352) (lf 3547567) (lf 3547567))) (node (node (lf 10478164982626875818004) (lf 1138742) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115557171377) (lf 12482723892) (lf 106115557171377) (lf 106115557171377)) (node (lf 1153045214564942032) (lf 828747003226963980) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3506477) (lf 7305703380186586021930) (lf 3506477) (lf 3506477))) (node (node (lf 29140078370853) (lf 1035944471588290644) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107668971721) (lf 1117012562409111606) (lf 128107668971721) (lf 128107668971721)) (node (lf 136355080093896) (lf 909808493555613716) (lf 136355080093896) (lf 136355080093896)) (node (lf 3490135) (lf 999917877283504190) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 286725) (lf 3490139) (lf 118760812396612) (lf 286725)) (node (lf 1368103) (lf 14228217940) (lf 1368103) (lf 1368103)) (node (lf 1044953874766045382) (lf 15704342582) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 109412288176133265261609034) (lf 7453223277486374420500) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 86321394720901) (lf 85771235541020) (lf 86321394720901) (lf 86321394720901)) (node (lf 103915460059301) (lf 8043645193033766928412) (lf 103915460059301) (lf 103915460059301)) (node (lf 1008921229322158224) (lf 1117009263874179148) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16712130791) (lf 7453223280784909303834) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801122323) (lf 954857684640038923) (lf 46732801122323) (lf 46732801122323)) (node (lf 11363716796102272647188) (lf 1053962166686400552) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 120410684874907) (lf 909811795379175450) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260681) (lf 6272640672762163413028) (lf 3260681) (lf 3260681))) (node (node (lf 103914386186389) (lf 900822184887795723) (lf 103914386186389) (lf 103914386186389)) (node (lf 1153027620231151792) (lf 13422362676) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6913024067) (lf 7674539165976971395084) (lf 6913024067) (lf 6913024067)) (node (lf 3309873) (lf 936849888971980842) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335431) (lf 3441003) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 14630871130) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053962173196812426) (lf 128655343566906) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1941613) (lf 7453376399873705295892) (lf 1941613) (lf 1941613))) (node (node (lf 9961593105864873607178) (lf 85771235803164) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 3288719403) (lf 8043735265026314502172) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 14227783764) (lf 14698569923) (lf 14698569923)) (node (lf 1007675) (lf 855785094605422618) (lf 1007675) (lf 1007675))) (node (node (lf 47832447049751) (lf 109960223064116) (lf 47832447049751) (lf 47832447049751)) (node (lf 11585104751532957909018) (lf 11543167020) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241755165) (lf 909820591472197674) (lf 6241755165) (lf 6241755165)) (node (lf 3195157) (lf 936849888569327652) (lf 3195157) (lf 3195157))) (node (node (lf 6375612447) (lf 954868683179196480) (lf 6375612447) (lf 6375612447)) (node (lf 42336097181763) (lf 1053962166686400564) (lf 42336097181763) (lf 42336097181763)) (node (lf 15571108004) (lf 7453232280287582666764) (lf 15571108004) (lf 15571108004)) (node (lf 3162431) (lf 909828291610361904) (lf 3162431) (lf 3162431)))) (node (node (node (lf 4630618117) (lf 3408249) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532267569981440010) (lf 16643981323) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 12885606464) (lf 5436465227) (lf 5436465227)) (node (lf 16040911023) (lf 118757322391574) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 3624206347) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 94561624227880) (lf 16040452267) (lf 16040452267)) (node (lf 52232641470535) (lf 1117012562409111638) (lf 52232641470535) (lf 52232641470535)) (node (lf 16577847519) (lf 747687700647411744) (lf 16577847519) (lf 16577847519))) (node (node (lf 32437673631771) (lf 1105972) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953559197) (lf 9150539918246993887276) (lf 12953559197) (lf 12953559197)) (node (lf 12913148743045081579550) (lf 1044946172479602762) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3440925) (lf 972874287675736102) (lf 3440925) (lf 3440925))) (node (node (lf 53328528777233) (lf 13422878792) (lf 53328528777233) (lf 53328528777233)) (node (lf 56630687948871) (lf 109956934729782) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805726957799) (lf 891789696731480076) (lf 135805726957799) (lf 135805726957799)) (node (lf 3211591) (lf 8560199074089963962416) (lf 3211591) (lf 3211591)))) (node (node (node (lf 145140367032324) (lf 85770966892555) (lf 145140367032324) (lf 145140367032324)) (node (lf 59926672416811) (lf 864776894657495068) (lf 59926672416811) (lf 59926672416811)) (node (lf 16040714443) (lf 1053952271081717832) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 8191210135125922136086) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 126452897726504) (lf 1543675923) (lf 1543675923)) (node (lf 105564995961004) (lf 1116994970222805032) (lf 105564995961004) (lf 105564995961004)) (node (lf 16711885001) (lf 128657893703776) (lf 16711885001) (lf 16711885001)) (node (lf 3187075) (lf 909823886718533664) (lf 3187075) (lf 3187075))) (node (node (lf 6862900449933387776138) (lf 9328836662) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953575583) (lf 109955995058228) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401323032608) (lf 7453151215494289850380) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3326247) (lf 118758396428326) (lf 3326247) (lf 3326247))) (node (node (lf 11476967587) (lf 1105996) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874311) (lf 1053958868151468086) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 693635711039127572) (lf 1908841) (lf 1908841)) (node (lf 3260753) (lf 118760813297738) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 548875) (lf 3318163) (lf 1044949469739221060) (lf 548875)) (node (lf 56628540137507) (lf 119852807929867) (lf 56628540137507) (lf 56628540137507)) (node (lf 58829174317131) (lf 102260353368122) (lf 58829174317131) (lf 58829174317131)) (node (lf 131407546245291) (lf 7453232284685629177876) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 702640716170477700) (lf 864776894657298443) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 97318390243469) (lf 900805692481929244) (lf 97318390243469) (lf 97318390243469)) (node (lf 123159329702032) (lf 1053962166686400588) (lf 123159329702032) (lf 123159329702032)) (node (lf 1693419988264583272) (lf 7453232287984164061210) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10182981046450943836164) (lf 981879286095626284) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 34638307581975) (lf 15435874344) (lf 34638307581975) (lf 34638307581975)) (node (lf 990912328639266970) (lf 111058929401888) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195149) (lf 7674593222366639472676) (lf 3195149) (lf 3195149))) (node (node (lf 103914386137229) (lf 954865384912748602) (lf 103914386137229) (lf 103914386137229)) (node (lf 4765294659) (lf 123151745384500) (lf 4765294659) (lf 4765294659)) (node (lf 1925347) (lf 747674506507845644) (lf 1925347) (lf 1925347)) (node (lf 3473717) (lf 118758664863786) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 3288670245) (lf 1053965467436007520) (lf 3288670245) (lf 3288670245)) (node (lf 44535388921869) (lf 109964048269376) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941739) (lf 7674755343157132083220) (lf 1941739) (lf 1941739))) (node (node (lf 1433745) (lf 1008892087498440732) (lf 1433745) (lf 1433745)) (node (lf 3154468903) (lf 9150539909450900865052) (lf 3154468903) (lf 3154468903)) (node (lf 51132995624981) (lf 119860995244116) (lf 51132995624981) (lf 51132995624981)) (node (lf 1711434936395595868) (lf 936849887898239002) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10256777044239291965458) (lf 9328754740) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 105015911276715) (lf 8633941012189639344172) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305045) (lf 936845487771353136) (lf 15101305045) (lf 15101305045)) (node (lf 3211543) (lf 909817289648930852) (lf 3211543) (lf 3211543))) (node (node (lf 4228112407) (lf 981890277923356683) (lf 4228112407) (lf 4228112407)) (node (lf 42336097181701) (lf 15033172020) (lf 42336097181701) (lf 42336097181701)) (node (lf 61029942616135) (lf 7453250294686092181516) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309887) (lf 7305766433879904206896) (lf 3309887) (lf 3309887)))) (node (node (node (lf 10000375941) (lf 3506553) (lf 10000375941) (lf 10000375941)) (node (lf 129204227498147) (lf 954848888546983964) (lf 129204227498147) (lf 129204227498147)) (node (lf 5302214727) (lf 9150566950839874437184) (lf 5302214727) (lf 5302214727)) (node (lf 1007735) (lf 7305658333195195957270) (lf 1007735) (lf 1007735))) (node (node (lf 5435957261) (lf 109960491499560) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 11543085096) (lf 1450033) (lf 1450033)) (node (lf 12618104422856248672326) (lf 15435874390) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140753999085790) (lf 909817289648668704) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 50031738707987) (lf 102263641554998) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356244527) (lf 8634058105779951190060) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101321423) (lf 127557845344360) (lf 15101321423) (lf 15101321423)) (node (lf 3211553) (lf 101166210383910) (lf 3211553) (lf 3211553))) (node (node (lf 10625756950164884652048) (lf 1117002666804314123) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12027736550504854511682) (lf 13422362678) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 128108608413863) (lf 7453376395475658784780) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342663) (lf 891817192172601406) (lf 3342663) (lf 3342663)))) (node (node (node (lf 221195) (lf 9060319243) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 1008892084880834588) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125297862) (lf 119860189937736) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 135255098540210) (lf 7674755344256643710998) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10134659219) (lf 327691) (lf 10134659219) (lf 10134659219)) (node (lf 105564995944592) (lf 1008916274136809512) (lf 105564995944592) (lf 105564995944592)) (node (lf 52232909840411) (lf 136354877866086) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260675) (lf 114361557975072) (lf 3260675) (lf 3260675))) (node (node (lf 8043618172539877081226) (lf 123154362794038) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1581121) (lf 119852807667764) (lf 1581121) (lf 1581121)) (node (lf 141302345490649) (lf 8559955859918876213260) (lf 141302345490649) (lf 141302345490649)) (node (lf 3244331) (lf 8560181054193896308774) (lf 3244331) (lf 3244331))) (node (node (lf 12013854883) (lf 116557292945492) (lf 12013854883) (lf 12013854883)) (node (lf 5436416069) (lf 123151745466422) (lf 5436416069) (lf 5436416069)) (node (lf 66527500509225) (lf 972862191839690772) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424597) (lf 127557845844072) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 9518817198302440800260) (lf 3490145) (lf 8560199086184591867974) (lf 9518817198302440800260)) (node (lf 10847144912193109426215) (lf 1106006) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 99740291179273090748661770) (lf 116560715481146) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411962027) (lf 7453277320681902964756) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 139275) (lf 900805696709787676) (lf 139275) (lf 139275)) (node (lf 130303739076749) (lf 109961632350236) (lf 130303739076749) (lf 130303739076749)) (node (lf 5704933443) (lf 1053965465221333068) (lf 5704933443) (lf 5704933443)) (node (lf 136905775456441) (lf 7010528444612839030810) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537312389) (lf 11543085067) (lf 10537312389) (lf 10537312389)) (node (lf 11437512780695877238806) (lf 94561624293420) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6241869909) (lf 909817292937314340) (lf 6241869909) (lf 6241869909)) (node (lf 3326221) (lf 7010528450110397169700) (lf 3326221) (lf 3326221))) (node (node (lf 990895282651873428) (lf 981886979388424203) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 5033746499) (lf 1008922871206674484) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 891789696731185164) (lf 15504007331) (lf 15504007331)) (node (lf 3408183) (lf 972886382572257322) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7158066364012550996100) (lf 3359091) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10920940892388331929636) (lf 1117015860944044043) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 59928820162629) (lf 1035933474257207360) (lf 59928820162629) (lf 59928820162629)) (node (lf 1648378493627318318) (lf 8191291198819703324692) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1695883) (lf 1035913685531148316) (lf 1695883) (lf 1695883)) (node (lf 7449468967) (lf 119857237147676) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726246480931749908) (lf 9150593983432754987092) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1941725) (lf 909811792090791962) (lf 1941725) (lf 1941725))) (node (node (lf 14564139159) (lf 9060401204) (lf 14564139159) (lf 14564139159)) (node (lf 855787295844221098) (lf 94563771973676) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1826911) (lf 14497022075) (lf 1826911) (lf 1826911)) (node (lf 3162395) (lf 7674755351953225105444) (lf 3162395) (lf 3162395))) (node (node (lf 12819095707) (lf 12886040640) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 1117021358502264884) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 7453277316283856453644) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440961) (lf 936845484885573680) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1237127) (lf 3375485) (lf 1237127) (lf 1237127)) (node (lf 6862972516324592599178) (lf 774704901438930972) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731143) (lf 9150639008433912496192) (lf 7449731143) (lf 7449731143)) (node (lf 1007699) (lf 7453250300183650320406) (lf 1007699) (lf 1007699))) (node (node (lf 3288604689) (lf 116557292929064) (lf 3288604689) (lf 3288604689)) (node (lf 35737416572945) (lf 136347495333928) (lf 35737416572945) (lf 35737416572945)) (node (lf 136904298930389) (lf 8634085152666482901082) (lf 136904298930389) (lf 136904298930389)) (node (lf 135255903944894) (lf 891803990382395424) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 85232590957989897410068490) (lf 109960223064118) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96111964126363120197550110) (lf 8634085127377715462188) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1008928926708908190) (lf 6051198665889813790732) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227941) (lf 118759605190694) (lf 3227941) (lf 3227941))) (node (node (lf 2617548835) (lf 9328836684) (lf 2617548835) (lf 2617548835)) (node (lf 927851487757353094) (lf 119852807847990) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 135805726941383) (lf 972888579582279692) (lf 135805726941383) (lf 135805726941383)) (node (lf 3244363) (lf 114361557975108) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1269899) (lf 85771235426332) (lf 1269899) (lf 1269899)) (node (lf 11068262641749675245580) (lf 85767007682588) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 53331750412361) (lf 128656283091016) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023543) (lf 765696601867157530) (lf 2023543) (lf 2023543))) (node (node (lf 10403111059) (lf 94567328546860) (lf 10403111059) (lf 10403111059)) (node (lf 3959873587) (lf 123151745384488) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357895706) (lf 792710508485935116) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3350935) (lf 114354578554912) (lf 3350935) (lf 3350935))) (node (node (lf 15944730714125) (lf 128652189450294) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926222913568) (lf 136347495350324) (lf 175926222913568) (lf 175926222913568)) (node (lf 9445746397716005191888) (lf 6125012663782550487052) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3391789) (lf 972891879862042662) (lf 3391789) (lf 3391789))) (node (node (lf 1351717) (lf 981901273039798283) (lf 1351717) (lf 1351717)) (node (lf 119311039013063) (lf 1008926169741606966) (lf 119311039013063) (lf 119311039013063)) (node (lf 15638257865) (lf 855765297221861396) (lf 15638257865) (lf 15638257865)) (node (lf 3359063) (lf 7453376422963449479230) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 1044953874765250640) (lf 1335429)) (node (lf 1035923583015338118) (lf 1035947770123173978) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314768067) (lf 8634058113476532584506) (lf 129207314768067) (lf 129207314768067)) (node (lf 1071986469458690218) (lf 891794094777991188) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 253963) (lf 954848888546885643) (lf 253963) (lf 253963)) (node (lf 8707709976289488486540) (lf 1008892084881031196) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107586627) (lf 1117019159478976588) (lf 6107586627) (lf 6107586627)) (node (lf 1153058410315186360) (lf 7674611231267590848538) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 954848892909928580) (lf 102263641554996) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1531963) (lf 900814488306368556) (lf 1531963) (lf 1531963)) (node (lf 6510321741) (lf 909818392448942118) (lf 6510321741) (lf 6510321741)) (node (lf 3260687) (lf 972874287541518372) (lf 3260687) (lf 3260687))) (node (node (lf 1302559) (lf 12483354682) (lf 1302559) (lf 1302559)) (node (lf 14161600707) (lf 123151745466420) (lf 14161600707) (lf 14161600707)) (node (lf 15906660517) (lf 6272631652368769122316) (lf 15906660517) (lf 15906660517)) (node (lf 3391803) (lf 8191264189316566958122) (lf 3391803) (lf 3391803)))) (node (node (node (lf 303109) (lf 3506547) (lf 303109) (lf 303109)) (node (lf 58827831877675) (lf 1117019160485757030) (lf 58827831877675) (lf 58827831877675)) (node (lf 100344237589254090412032012) (lf 8043735284817523802176) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943847) (lf 7453178242589612261398) (lf 16040943847) (lf 16040943847))) (node (node (lf 1433759) (lf 10469212171) (lf 1433759) (lf 1433759)) (node (lf 12819243183) (lf 126454307012636) (lf 12819243183) (lf 12819243183)) (node (lf 990910679573217428) (lf 9150639019429028773972) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 17249001695) (lf 972886381498515482) (lf 17249001695) (lf 17249001695))) (node (node (lf 118759605059732) (lf 119856096297012) (lf 118759605059732) (lf 118759605059732)) (node (lf 12953559227) (lf 11543347244) (lf 12953559227) (lf 12953559227)) (node (lf 53332690001999) (lf 118760544362566) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293467) (lf 972870989140803622) (lf 3293467) (lf 3293467))) (node (node (lf 14966841503) (lf 109960491614280) (lf 14966841503) (lf 14966841503)) (node (lf 56630687899719) (lf 1053944574500094006) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118569510) (lf 909828289194442764) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3178821) (lf 972886382974910512) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4899282961) (lf 3473789) (lf 4899282961) (lf 4899282961)) (node (lf 8633913991695749628042) (lf 8486276978811053899804) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14966989007) (lf 1008916274136842312) (lf 14966989007) (lf 14966989007)) (node (lf 679987) (lf 101165136642070) (lf 679987) (lf 679987))) (node (node (lf 14026940557) (lf 119855827861544) (lf 14026940557) (lf 14026940557)) (node (lf 11215908654132681310224) (lf 128649974431784) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16711885013) (lf 128657491050586) (lf 16711885013) (lf 16711885013)) (node (lf 17249018081) (lf 1044926379994693664) (lf 17249018081) (lf 17249018081))) (node (node (lf 120407060603027) (lf 116553870131211) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691405487) (lf 128654404042796) (lf 106115691405487) (lf 106115691405487)) (node (lf 1585320401457348688) (lf 828743704692031500) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3211559) (lf 7453340380972290916390) (lf 3211559) (lf 3211559))) (node (node (lf 3422871587) (lf 123151745384459) (lf 3422871587) (lf 3422871587)) (node (lf 1035941177349128326) (lf 136347495530550) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870068535266394310) (lf 7453160227091591118868) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3490125) (lf 118760544862278) (lf 3490125) (lf 3490125)))) (node (node (node (lf 42334217805837) (lf 85765396856843) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068532859376786243596) (lf 1116978477548355612) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12396644407632502259728) (lf 1008922871206674508) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7986798679) (lf 909811792090497050) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161240211) (lf 900814492802809900) (lf 14161240211) (lf 14161240211)) (node (lf 102266595197074) (lf 14227767336) (lf 102266595197074) (lf 102266595197074)) (node (lf 121510733373595) (lf 118756652048396) (lf 121510733373595) (lf 121510733373595)) (node (lf 3383707) (lf 936859778536783904) (lf 3383707) (lf 3383707))) (node (node (lf 10478164982626875817996) (lf 136348502523958) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 141300197695665) (lf 105558217064500) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214564909264) (lf 7010456379322219577356) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3522861) (lf 7453277332776530870314) (lf 3522861) (lf 3522861))) (node (node (lf 10773096719422698307588) (lf 1053958870097805396) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1044953874766045382) (lf 15033172022) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1925227) (lf 936830091722489876) (lf 1925227) (lf 1925227)) (node (lf 3359067) (lf 936857579513495620) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 548869) (lf 3539291) (lf 1044946171204288580) (lf 548869)) (node (lf 30239321546787) (lf 1117009264881107028) (lf 30239321546787) (lf 30239321546787)) (node (lf 127557846040777) (lf 1117021358502264886) (lf 127557846040777) (lf 127557846040777)) (node (lf 109412288176133265261609002) (lf 6494001592850987663380) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 95118293082253) (lf 837755296490422283) (lf 95118293082253) (lf 95118293082253)) (node (lf 95119232770189) (lf 8265006121918684200988) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912791167120) (lf 704588) (lf 114912791167120) (lf 114912791167120)) (node (lf 2023655) (lf 7674584209669826576410) (lf 2023655) (lf 2023655))) (node (node (lf 46732801187861) (lf 954857688331354156) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387172460461588500) (lf 14630469672) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 999920078253867210) (lf 91267719807008) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293449) (lf 6494001601647080685604) (lf 3293449) (lf 3293449))) (node (node (lf 121506572230805) (lf 102259682131979) (lf 121506572230805) (lf 121506572230805)) (node (lf 1153027620231119024) (lf 1117002666804314164) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6913024035) (lf 972862191302819852) (lf 6913024035) (lf 6913024035)) (node (lf 3375413) (lf 999900283755282474) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597575) (lf 3457387) (lf 1597575) (lf 1597575)) (node (lf 2751782949) (lf 1117012563415990362) (lf 2751782949) (lf 2751782949)) (node (lf 8634058124478159274122) (lf 136351925076026) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742797) (lf 7674737328758622568468) (lf 7315742797) (lf 7315742797))) (node (node (lf 1187979) (lf 981870489734168604) (lf 1187979) (lf 1187979)) (node (lf 3288719399) (lf 8265096193911231774748) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 1117009263874195540) (lf 14698569875) (lf 14698569875)) (node (lf 1007725) (lf 101165405077530) (lf 1007725) (lf 1007725))) (node (node (lf 1252030385236402194) (lf 109955995041803) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 11585104749883086422042) (lf 8633913990591875072044) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101305051) (lf 101166881923120) (lf 15101305051) (lf 15101305051)) (node (lf 3227925) (lf 1044936279626416164) (lf 3227925) (lf 3227925))) (node (node (lf 2080595991) (lf 954868679756480523) (lf 2080595991) (lf 2080595991)) (node (lf 46734143692867) (lf 14630469684) (lf 46734143692867) (lf 46734143692867)) (node (lf 15839543460) (lf 7674593209172499939340) (lf 15839543460) (lf 15839543460)) (node (lf 3211583) (lf 936849889374634032) (lf 3211583) (lf 3211583)))) (node (node (node (lf 2483200005) (lf 3424633) (lf 2483200005) (lf 2483200005)) (node (lf 102816082665643) (lf 16644137080) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465223) (lf 8265123235300205346880) (lf 5436465223) (lf 5436465223)) (node (lf 1076488969238724782) (lf 6272631657866327261206) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 139277) (lf 102263641554984) (lf 139277) (lf 139277)) (node (lf 12819226791) (lf 900814488306286632) (lf 12819226791) (lf 12819226791)) (node (lf 47834326425623) (lf 1053965465221333078) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577847487) (lf 765702099425329184) (lf 16577847487) (lf 16577847487))) (node (node (lf 50031738724379) (lf 425995) (lf 50031738724379) (lf 50031738724379)) (node (lf 12684992669) (lf 1053936877918928940) (lf 12684992669) (lf 12684992669)) (node (lf 123710025195727) (lf 118761215451216) (lf 123710025195727) (lf 123710025195727)) (node (lf 3490077) (lf 8191147093527231856678) (lf 3490077) (lf 3490077))) (node (node (lf 53330676293661) (lf 13422362635) (lf 53330676293661) (lf 53330676293661)) (node (lf 12027664488512367419458) (lf 981894675969933366) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 131407277777095) (lf 909804095509397516) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227975) (lf 8781560002974881234992) (lf 3227975) (lf 3227975)))) (node (node (node (lf 145140367032336) (lf 9060024331) (lf 145140367032336) (lf 145140367032336)) (node (lf 24741897609229) (lf 900805692213329948) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 13422477384) (lf 14966972615) (lf 14966972615)) (node (lf 1859795) (lf 891795194289618966) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 126453166161960) (lf 1812111379) (lf 1812111379)) (node (lf 97318457409680) (lf 954868679756480552) (lf 97318457409680) (lf 97318457409680)) (node (lf 1117015867454554312) (lf 9150639026026098540640) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3195139) (lf 12348588064) (lf 3195139) (lf 3195139))) (node (node (lf 8043492070650799079562) (lf 119855827861558) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325103) (lf 5100716084) (lf 12819325103) (lf 12819325103)) (node (lf 123710025212121) (lf 7674512144379207122956) (lf 123710025212121) (lf 123710025212121)) (node (lf 3457321) (lf 7453376409769309945894) (lf 3457321) (lf 3457321))) (node (node (lf 12013838499) (lf 622603) (lf 12013838499) (lf 12013838499)) (node (lf 5436416071) (lf 14227767350) (lf 5436416071) (lf 5436416071)) (node (lf 66527500755017) (lf 7305604288900155785236) (lf 66527500755017) (lf 66527500755017)) (node (lf 3342673) (lf 118761215950928) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286739) (lf 3375457) (lf 122060286967876) (lf 286739)) (node (lf 56628540203047) (lf 119856096297046) (lf 56628540203047) (lf 56628540203047)) (node (lf 50032947060803) (lf 1053944574500241466) (lf 50032947060803) (lf 50032947060803)) (node (lf 130307900334283) (lf 8560036929110215540756) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 774698310208405636) (lf 864776899690758172) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130304007577765) (lf 7822320292945868685340) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728595) (lf 14630469708) (lf 1728595) (lf 1728595)) (node (lf 206716307161204) (lf 8191102050933888303130) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10537312403) (lf 1008900880973791243) (lf 10537312403) (lf 10537312403)) (node (lf 11437260579116744491030) (lf 15704342568) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 999919527894007962) (lf 14496522272) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244301) (lf 972868789983297572) (lf 3244301) (lf 3244301))) (node (node (lf 121506572181645) (lf 102263641784378) (lf 121506572181645) (lf 121506572181645)) (node (lf 5033730115) (lf 128649974612020) (lf 5033730115) (lf 5033730115)) (node (lf 1859779) (lf 765688905285763084) (lf 1859779) (lf 1859779)) (node (lf 3506485) (lf 1044928579018194986) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335443) (lf 3309935) (lf 1335443) (lf 1335443)) (node (lf 57727649128485) (lf 15033491552) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928551710789) (lf 954868679756578880) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726061) (lf 972888580119150612) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695889) (lf 1008892084880637963) (lf 1695889) (lf 1695889)) (node (lf 4228243499) (lf 1053928081825906716) (lf 4228243499) (lf 4228243499)) (node (lf 51132995510293) (lf 9150566961834990714964) (lf 51132995510293) (lf 51132995510293)) (node (lf 2105581) (lf 999900282681540634) (lf 2105581) (lf 2105581))) (node (node (lf 86871553228934) (lf 116557292929076) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015911276699) (lf 105564659515436) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101304989) (lf 111063023394890) (lf 15101304989) (lf 15101304989)) (node (lf 3227927) (lf 118758262210596) (lf 3227927) (lf 3227927))) (node (node (lf 6375596055) (lf 1008911876090232843) (lf 6375596055) (lf 6375596055)) (node (lf 46734412128261) (lf 1117015860944044084) (lf 46734412128261) (lf 46734412128261)) (node (lf 61029942616103) (lf 7674611223571009454092) (lf 61029942616103) (lf 61029942616103)) (node (lf 3350935) (lf 7453340386469849055280) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3539321) (lf 11074117765) (lf 11074117765)) (node (lf 129205167038635) (lf 1008892084880736284) (lf 129205167038635) (lf 129205167038635)) (node (lf 6375989323) (lf 123158187999296) (lf 6375989323) (lf 6375989323)) (node (lf 974947) (lf 7453232285785140805654) (lf 974947) (lf 974947))) (node (node (lf 270353) (lf 9060319272) (lf 270353) (lf 270353)) (node (lf 35737416622125) (lf 102258474123304) (lf 35737416622125) (lf 35737416622125)) (node (lf 12618104422856248672278) (lf 1117019159478976598) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140753999085758) (lf 765703198936973344) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 85231410240267290920763402) (lf 102258474139659) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356211759) (lf 119858310889516) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101321375) (lf 5534689831825006821388) (lf 15101321375) (lf 15101321375)) (node (lf 3244321) (lf 891813892429758502) (lf 3244321) (lf 3244321))) (node (node (lf 87046201075363972919820304) (lf 116557292929100) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 113812943986883) (lf 1117002666804314166) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407143526599) (lf 7674737324360576057356) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408201) (lf 909831590682116158) (lf 3408201) (lf 3408201)))) (node (node (node (lf 352267) (lf 136348502523915) (lf 352267) (lf 352267)) (node (lf 59926672416805) (lf 10469408796) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712209) (lf 9150566955237920948296) (lf 1712209) (lf 1712209)) (node (lf 991349) (lf 972891878788300822) (lf 991349) (lf 991349))) (node (node (lf 10403094675) (lf 1138728) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 13422362664) (lf 1466419) (lf 1466419)) (node (lf 50033349713947) (lf 136355146301546) (lf 50033349713947) (lf 50033349713947)) (node (lf 3285391) (lf 891817184522125344) (lf 3285391) (lf 3285391))) (node (node (lf 1286173) (lf 123151745204235) (lf 1286173) (lf 1286173)) (node (lf 35738356162593) (lf 123151745204276) (lf 35738356162593) (lf 35738356162593)) (node (lf 141302345490641) (lf 8781316788803793485836) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260715) (lf 7674755353052736733222) (lf 3260715) (lf 3260715))) (node (node (lf 15235080355) (lf 116554004594699) (lf 15235080355) (lf 15235080355)) (node (lf 7047028805) (lf 126450683002934) (lf 7047028805) (lf 7047028805)) (node (lf 1621353597059530792) (lf 8559982885914686996500) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3473749) (lf 891817184522174526) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 972891882009526342) (lf 1106053)) (node (lf 10847144912193109418018) (lf 1138774) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 99740291233317385788735498) (lf 1008908577555529786) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411765419) (lf 909828289731313684) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 253969) (lf 85767007469579) (lf 253969) (lf 253969)) (node (lf 6936768500368374268044) (lf 954848888547278876) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5704933395) (lf 15033172044) (lf 5704933395) (lf 5704933395)) (node (lf 141303956185273) (lf 765696603612069914) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14295474325) (lf 11543863340) (lf 14295474325) (lf 14295474325)) (node (lf 11437512784544503480342) (lf 94563100688428) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6241869901) (lf 101166210785318) (lf 6241869901) (lf 6241869901)) (node (lf 3162383) (lf 7453250307880231714852) (lf 3162383) (lf 3162383))) (node (node (lf 990895282651873420) (lf 1035930177937129530) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 6644359235) (lf 14227767348) (lf 6644359235) (lf 6644359235)) (node (lf 15772442819) (lf 909804095509102604) (lf 15772442819) (lf 15772442819)) (node (lf 3424567) (lf 8560181056392919564330) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1089541) (lf 3391859) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 15436144742) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 1053947873035124800) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503516619794991923246) (lf 8560289130689348747284) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302663) (lf 1053928081825431563) (lf 1302663) (lf 1302663)) (node (lf 7449600047) (lf 8634085118581622439964) (lf 7449600047) (lf 7449600047)) (node (lf 12544308438262509764628) (lf 126458065109076) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1941693) (lf 936833390257668122) (lf 1941693) (lf 1941693))) (node (node (lf 14564139157) (lf 5771788299) (lf 14564139157) (lf 14564139157)) (node (lf 855787295844221082) (lf 981879282807177260) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690034775) (lf 909831586185822270) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195163) (lf 6494019617145101828134) (lf 3195163) (lf 3195163))) (node (node (lf 14966579355) (lf 1116998269764829248) (lf 14966579355) (lf 14966579355)) (node (lf 43435608825923) (lf 16643981364) (lf 43435608825923) (lf 43435608825923)) (node (lf 108203214782563847118798918) (lf 972874285930905612) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506497) (lf 118759067516976) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1368199) (lf 3391869) (lf 1368199) (lf 1368199)) (node (lf 8633859947400709554314) (lf 774704902915325980) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449862223) (lf 136352327729216) (lf 7449862223) (lf 7449862223)) (node (lf 1007667) (lf 828759098526138390) (lf 1007667) (lf 1007667))) (node (node (lf 5436088337) (lf 116553870016523) (lf 5436088337) (lf 5436088337)) (node (lf 91880723694654925561987088) (lf 5771804712) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15101272277) (lf 123159932829786) (lf 15101272277) (lf 15101272277)) (node (lf 2105593) (lf 909818389160312864) (lf 2105593) (lf 2105593))) (node (node (lf 102815008792731) (lf 109955995058187) (lf 102815008792731) (lf 102815008792731)) (node (lf 11732417495893935505438) (lf 123156845821996) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1843297) (lf 6124985642184786214924) (lf 1843297) (lf 1843297)) (node (lf 3260709) (lf 999900283486847014) (lf 3260709) (lf 3260709))) (node (node (lf 2885984291) (lf 119855827861580) (lf 2885984291) (lf 2885984291)) (node (lf 8486430125394151096454) (lf 123151745384502) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805726941351) (lf 8191264172823892541452) (lf 135805726941351) (lf 135805726941351)) (node (lf 3293515) (lf 122058139484228) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1400971) (lf 774704906874748956) (lf 1400971) (lf 1400971)) (node (lf 11068532859376786292772) (lf 981870486713974812) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 53331750395977) (lf 9150639012831959007304) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147495) (lf 855768595756744730) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 94561624227851) (lf 12013723795) (lf 12013723795)) (node (lf 3691405347) (lf 622632) (lf 3691405347) (lf 3691405347)) (node (lf 104576584816600607743361050) (lf 909804098395127820) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3449251) (lf 909835981346619424) (lf 3449251) (lf 3449251))) (node (node (lf 18143888187405) (lf 1105974) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691389105) (lf 864793387331960884) (lf 106115691389105) (lf 106115691389105)) (node (lf 1013431976714764496) (lf 6272586616372495335436) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3440941) (lf 8560226090190170095654) (lf 3440941) (lf 3440941))) (node (node (lf 29139809902627) (lf 981901276328181844) (lf 29139809902627) (lf 29139809902627)) (node (lf 128107132035271) (lf 1053962166686400566) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835915977) (lf 81368424120340) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408215) (lf 7674737351848366751806) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597573) (lf 3228009) (lf 1597573) (lf 1597573)) (node (lf 126455045701766) (lf 1053962168901124186) (lf 126455045701766) (lf 126455045701766)) (node (lf 981897982089117834) (lf 119859250413626) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1071986469458493610) (lf 909808493555908628) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 385035) (lf 954848892238331932) (lf 385035) (lf 385035)) (node (lf 8707709974640019669132) (lf 1053928081825824796) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698586323) (lf 15704342604) (lf 14698586323) (lf 14698586323)) (node (lf 1153058410315055288) (lf 8191120065332397817882) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1237015) (lf 102263909990452) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 94563100704812) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321693) (lf 118758396878886) (lf 6510321693) (lf 6510321693)) (node (lf 3293455) (lf 8560081973902582349860) (lf 3293455) (lf 3293455))) (node (node (lf 2214846491) (lf 12483387450) (lf 2214846491) (lf 2214846491)) (node (lf 15235342531) (lf 704564) (lf 15235342531) (lf 15235342531)) (node (lf 15906709669) (lf 972867688861040652) (lf 15906709669) (lf 15906709669)) (node (lf 3440955) (lf 8560199070791429079082) (lf 3440955) (lf 3440955)))) (node (node (node (lf 565253) (lf 3539315) (lf 565253) (lf 565253)) (node (lf 90067113590792198824411146) (lf 15704342539) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939109294114947084) (lf 8634031095177303195712) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943823) (lf 8191048005539336503318) (lf 16040943823) (lf 16040943823))) (node (node (lf 1695903) (lf 10470121500) (lf 1695903) (lf 1695903)) (node (lf 16040468655) (lf 128653330300956) (lf 16040468655) (lf 16040468655)) (node (lf 118761551708308) (lf 136353669906516) (lf 118761551708308) (lf 118761551708308)) (node (lf 17248936159) (lf 7674755346455666966554) (lf 17248936159) (lf 17248936159))) (node (node (lf 14497022102) (lf 126452897726516) (lf 14497022102) (lf 14497022102)) (node (lf 12685107373) (lf 1116987273641558060) (lf 12685107373) (lf 12685107373)) (node (lf 53332690001951) (lf 936859781019861066) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326235) (lf 828759099599880230) (lf 3326235) (lf 3326235))) (node (node (lf 999903581552459926) (lf 981894678989979720) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 47834057990211) (lf 12482723894) (lf 47834057990211) (lf 47834057990211)) (node (lf 131407277777123) (lf 936849886958714892) (lf 131407277777123) (lf 131407277777123)) (node (lf 3195205) (lf 8560181059691454447664) (lf 3195205) (lf 3195205)))) (node (node (node (lf 145138219352068) (lf 3506557) (lf 145138219352068) (lf 145138219352068)) (node (lf 1417261) (lf 8633850931400998748188) (lf 1417261) (lf 1417261)) (node (lf 16040730831) (lf 13422395464) (lf 16040730831) (lf 16040730831)) (node (lf 111830139851395718072385586) (lf 891813891356016662) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14027202705) (lf 119856096297000) (lf 14027202705) (lf 14027202705)) (node (lf 106114751783085) (lf 442408) (lf 106114751783085) (lf 106114751783085)) (node (lf 136904298930377) (lf 9150639022727563657306) (lf 136904298930377) (lf 136904298930377)) (node (lf 17249018049) (lf 891806189405683744) (lf 17249018049) (lf 17249018049))) (node (node (lf 120409073885339) (lf 116557561364534) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691405471) (lf 9150638997438796218412) (lf 106115691405471) (lf 106115691405471)) (node (lf 1585320401457348640) (lf 7010429357724455305228) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3227943) (lf 891803990382641190) (lf 3227943) (lf 3227943))) (node (node (lf 6644097059) (lf 123154631229516) (lf 6644097059) (lf 6644097059)) (node (lf 1646665) (lf 116554004594742) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394278) (lf 6125012668180596998164) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178833) (lf 999907981276201030) (lf 3178833) (lf 3178833)))) (node (node (node (lf 80999653353768227677749252) (lf 85771235524636) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 8633913981795782049820) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085573321) (lf 1035944469373550668) (lf 123709085573321) (lf 123709085573321)) (node (lf 7986798647) (lf 936833390257373210) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 94567060308012) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 29140480991253) (lf 1117009263874179112) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610245066955) (lf 118757323137046) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178761) (lf 118760812396576) (lf 3178761) (lf 3178761))) (node (node (lf 10478164980977407000588) (lf 864793392096739386) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 869299194305118384) (lf 954868679756480564) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1153045214430691536) (lf 693631312992616460) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3178801) (lf 972874287944171562) (lf 3178801) (lf 3178801))) (node (node (lf 11611185315) (lf 1053958870366240852) (lf 11611185315) (lf 11611185315)) (node (lf 118761216090310) (lf 1053968763756265526) (lf 118761216090310) (lf 118761216090310)) (node (lf 59930565173323) (lf 118757188173844) (lf 59930565173323) (lf 59930565173323)) (node (lf 3391835) (lf 118760543928388) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p36427 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x109a8d9c0570576030a8d8c3ed08f146be05791ad81820b9a8d5c04f012546a61868762a34f0914007814ea34b00e4041471f814a1c7c8d1c80d105e18e28d0d1230ed94626068844d2311467e2228395233b0f9c1e4471b814a1c6c8cdd12300c5466614690f48de300f40eb86f10489465e00380608e431c84052519584be0b9a8c9c0ab017a0b9a8c8c601082d463e1a581caa31b02f405b821aa317448c3f1518984660fa437551878e2e0292865d0cb042520de42c88370cbd1cbe420872f22bd46161fa848aa307089c01e805ea303448c3c150c3a186019a8bfc0cf04520a9c3b1517d807e0fbc030510586de0b7286bc55908f91d8e882880d0ec60844007800521ad4416383873322091eae41687aaa1bb029486e81d0a2f7097c17147318e620b8a8bcc28d05d945de87d8738a1c3005405290e10dcd45d64068770a2e70304245504d8ab2112482647c190821f023e6c7af0f9945c61bb82eaa21b4434052516f809e0a1c8b6c1e5040545ae38c80a4a09b029423e904d0e2d44ce01d80cf02e20184899810aa2d3036c171516782de072a8b2d1250395458e063807f00c24586891870ea2bf03a4093423f863e08fa8aec513093214dc279513d80ae44f28adc0bd229d4566037823ea2af1d9c425515585a60dd23cec8590f39454e06781a10396049c87d874ea2a320b43b7514f81560baa38ac7e70f5e1c528a6c771101a1c4a8a5c0db051a0b8a8a4c2bb05d5445603980db051a44528a3c8470f691bc63b88015101a1bc28a2c28d05cd450e15d821a8d1b1a348a0c6ad108a216442b513f8f1a1d9e41987668df31be43f8513d857642fa89dc48d0abd1ffe42c87fea1670fdc243479ba1661e6a423c849108d44e638f80a48fd721643f551378ce60bcc181511183b6444486346fd86e21bf43cd513585e60c02899c72510a61c02898c45f0185447633982f3223944be120912d814a43843b5512b90a21da2894c1db0b6a085a893c8410ebd44963a7912390821c0a88bc229222d44861b682dca23f029487c812ca23b0c048518324a237218c3cd442380f2108a88cc673060242d434651018ed6440416c51178076017a386c8530e191dfe3bf82d8a083197c356904110694456027808aa22701bc0ed9109222309043ae910f90a61daa886c71710a21c2a37ac0cb04da0b62379c7cd014a1bd439046e58eb61d8c37286f30dfe1f2c88647c78e360292375c0a50e2e1c6c37286eb0dfe1f1c886d0f700c5442e42087c6a213076c1095107872a13241e6510580be000c09351038e1a44064298780a1ff01e422c80c2a1fb43e405246ef8dde029287dc8410e5d43e639788410e351bbe377871c8f0b1bcc3c250f7800e0f2287ac04f040543ce428872aa1e300f406790ef80be430e05290c30dfd43b616390eb80ae086a874c82d0e751cc61b681ca8ddf1bbc3988126811b01cc04650d3a1a61d6a873c1a7024d4396428875aa1c7214c39b47c390a21f0a870c8530e31437e3a581cca1bb430c3a5416980ea05a286dc0ab05c54366398882d0ec1435e093805f21ab1cac869c8510dfd43463a690cf90a61c92864c077219143363798762a1971d8c05286f30e3d4326161825882db01d40b650c783b608420b6c0f502d9431616b877f814a1dfc861c8510e2d430602b82c7217f078c10d50bd803e00cc101485590aa1ab23ccc07502d915d623385748df71bec3cc50a3a1461e6a85dc1ed03de19b285cc5f70d351be637c884ca16f040409d5097a12e1e6a85ac8450f1321643c446f7908e1bdc3da83708f6319f41de84cc8dfb1bf43d850b38dfa1ec41b950b186e60c4c857c7b10f27218c3c950ad84163dd2855c55d21531fac42c8810a14f071c1b950a5822e06523c5c78b06e61bdc3da50a390c61e1a850c30320bb1ab482e878a8d1f19bc347509f85e2082c18848399072197a3f6c8490fd91ff63fe88630e81427634186cea137201440b87a0a133218c3fe509790c6210a84ac65f1002212441c47f590c61fd2849c33706720be412b50918e8a423e424878aa11b07cc1628256a1170d1435d508985860952843c2c104ad421634590838aba123642388491025120e24180af091942062d086b5097541fe36b869ca0fb19c424884b09b97372c1368fb6a0f7079c0f2833aa0f30cdc19d807703ca0b0c12b507783ca0a1412a507586c20cda825c39b209541ce19f833aa0e302ac0578554a0df119c0dd85548f4b21443d2506d8db641ae1a186ba87ab01641ea50698f92419e4168730a0cb0f5c831c5c10b9619b2830c1bb025d417e05a80bb00694176424885aa0b7079c0f4866ca0b3016423083d4a0af016434d868507b941565b0833f184d414e23580c29013214440450518d061a7a827c45d0915413642887dea09701e4230841e8adf15bc2b486baa0931ab41b8885710b21eca823c5170d461044313904589e2410e35687fd2083218c42a460d8c1a40fe1628258a07b07ac12a503b84ee40e635687791066217281bc6a30a2e104427b50358bb2088a819c51309e540c623f8481018540be07e8166a05b199c33185e10bba0b2410d502b8cde17b434850298cde19ec34750278942128c01a50258cde1a3c3298300a0471a9417a834b0645088e0f582c10445408628986a30a6e1264278501f841608d2345c66f0d15) (ReplayFast.packedGroup 6 0x12de33884b6896b19c425a44b38ce212ca180c673060109160378244882f01c420b43238d4a0c8a27bc6a309ed13ce35184f2905f1a8c81943278d4a0c9a192c6a506491a463378690896319c4258482d909220e23fcc8490ff11e5e42487969053216441f477590b21dd23a1c8590e851ba642086e8903f210440f475590821d52393c8410e4d205e42891868dc7214437147d190a220a23ddc8510fa11ee63dd87b88f471eec3d147918f761e423bec7bb0ef91d263dd8748902b205c40a4805902e20123fdc8170ff51fc640b87f08fbb205c3ee4747902e1d1a413c833104d2076419881c8fb720cc3ed46ed90c61bb2411c86310451ebe3d788308fcf1ebc3f3480d901a20ba410c80d10411d6640687588ea320b43a8458990a61622373c8530dcd1efe42987be8ea7214c3a946ad90c21ab242bc85f0d5920fe42b86ac907b2174356483b90b61ab232fc83f0cbd20d641e865e903720ec32f46ed906a197a2c4c81b0b11005637680148dd31ba400a46e78dce0052371c6e3002944d606791dca22f0c7c0d482af06a91dae0cf876aa1cf03a487350a58a6242923c0c19f0f01431e22d91c0a11b015c8a150898ce644d2843c6a322b941de03b908ca0b301dc843503d80ee422281ac07720ed107e03c841e812701cc049408f80e6023a817c0572069108603c8420884b01e4212421f80ae087a10ec0570439088602b822084bb01dc12e425580ee095212bc07704ad096603b82589f5f01dc81e425b80ee096a306c0770c190f5e02c83d6825f0154097408b80e6022a048c07301211da603a902e82cf01d40b3416580ea05920b5c07502d50f6602c83d887b701641ed475b87364162111c05704451cd636c86ba8e570b2c89840a58e5602947ae8faf1de23ac47c48d391a6e1c0c70d81311f9d1c963a781ca8e0708a406a819f03b601b415380e702e200ec88b86ff0e021c0c428885310821b8c39a875b0ed21c943a780150f02054488490c7048204340e68585093a0c8433f82650a3641028eed16500bd1dc63b688410e06064a121c06f1b4a383413180e702ea090c8a8814e814b1cac0528ea31e823df403681a9063e0acc0ed82450ee2203439e8fa51dca1e040988e148f0301b40738171029d029639580a51d363cec0d48ee106de1dac70881311f051de62cb80348ed703440b89165222d1d7e13d87198f1a0e1e4198778814b1cac3af80a51cfa1c646f481311d5502960ed806f0552015418f80a5048a1dac429878123ba04c47758387019e44128eec2a923b91d7e1548e8d1dae03440d4831f06de46ac70681311ea11c6611480d10552445c38188410f064412052c2a900de076c18f82450ed6214c38c876d10821d7c38186e90352039c3d3817101a208a401d80a52212005403184430b560e2c1dc83df07ae3bda8eecdfb01a208a488251ab82e2469e39b81ca8327034488b419183261ae40c8515fa2be05cc0b88d64a2bf365c0ba8dfaa2230aa406a836f05ad1e9e03781a9063e47840a7473780de1d443a6882d10a61dbc39b91a68e77089416c472f83520c348af472b8e5e1cec7ae8faf1d623e2473191ab01a2076c0368229054e444406881db04520a9c69c8d3702de3bc43d380e9034e034403686ff0e062144420872b0ed21d3c0948241039a099481085132085475e039825f011d46ae06881db00da08a415390f502de44468f1807304be09848d58f28a1eb03a40d3806d02a21ce442087030f4f017c01f8ff08e771cbc8888f411e763a3472782a900de0c7c0d480e90e76053c76b836f02e2383487a876b10a61e9c1ab50f5809a01bc15482450486074c0eb825f04063c2a39dc31f00de0aa439d882d0ede091412181d303ae097c87a8f0aa2230acc888830d1c7a396472a806d0452034418f81db048a1dac4298781220a390a888c2b322223a8c71e80d10452475a888c2b300da06a48f481a9056647747be472fa3ca1cbc8888f411e763a346d282a900de0c7c068803904c6090c3b8880d0e2601fc8edc1731dad444618691db1c791cbe8f2911123ca01b40d491e71e823cec7278da505520c7c13182430e5e1db28f3c1a900da0acc8f38f7d1cb236d418f81db01d2031c01c82450eda1dac42088530dd21d7c38c8015042e02941e0c38b078216ac22191eb9f720f7602c83dca3cf0acc0d4806d23ce47a618f81db048a1dac42987a706b5479e15981a923bb395411491dca3cb3d747d78eb11f12370c153806d03b608a4068826323c7440412051119d1a3a8c6c18e9b056608a40358263222147868a88244a3bf0cfc19c51dd81a21d8a8a8d1510e75476e03682b3061a396472a8d730452034418f81db04c6440412247ad901a1eb28ecc6b10d720e021c3c2291f490dfe1c386b306fd475e0d687628fb31ebc3ec51d590a21cd210dc057005e086a8e9c0db05d542fe02b90bea25b44b4122503f80ee40fa38ec71d01494746270857ea39f037c22d80c2a39b037c22e80c2a21b443404151cb857e0baa394c82d0e51472612f82d8a38f0dbc0e551c58f861bfa379c0710de6467a8e1d0e30f89470602b83f70b9a0f6a8dfc0ad090d46461ca9190a37b0ab486351bb81be46da8dcc7c50fa7214c3e951b780ee0ae40614717814a1c5c42886ff00c6001486550f9814a43e409451b580c2001c1e3442780f2)) (q (ReplayFast.packedGroup 6 0x5e603682ad03b603a40bc822b1f8a0de43b88ad1807e3eca3b8c0610dfe205c3718443088e112c1c58fb91f8e1dae2e383dc86f30fb47d9417981d201b40bc803b052b385409b8fc282f30ab40ed805f0dfe439440b86e32212110c223838b02f10a4e09490d9042d09961fd8fc2839f419c00a41798b5647aa0a2c0a5028a3cec74d82a700da08a406882931c2201340988e55034e03a477082651f3203740bc82951e2e1dac7cf8379039e022c2cf818d0d751dae02680d104520a9c3b587070f0a47248ee476ba2fa3e2a14ac1d5230600f486b86ff0e021b9c22190f321ca0e2c0948213078616ac1ee8f9084cb04c472a8e9b034e01b413288170dfe017c01f8f8a8527034474d806d054e0d24073803b1dc2067c0b881930dfe1c0438291d5102e433c3a8878102a2042c08681cd05e60c8c24985150a721e8440284f084cb112c2248fa10d963e720a2d1f5045205120e7c29505261aea0bcc0dd031e02320a2c17901ba47d40528349028a073c6a28de9009a04c471e81a104c9079e88d8854839f05e40a291f5039e079a132d1d701aa03740ed82a500de09043b6910f224645ac033844303d30f7c24341cf809a073a0f3c771009e073e06e91d7220d05e68fa82291bba03148fa81db014a0d240a2876b1a06341475f81791bd201348b191f704763a14761825f1066079c0f4859f012618840c6907915a220e45704179818a02ac05681db054a0d240c986ff0e0a439489591c10ea208448848241048a0db433f826505ea0c943cf911b0f2e2154189855b02f206840e7476b9bba051406280ab015a47d415280a50ed604dc890805f007e40123b5c76b1a7e47dc6a18d13023e3502689c19f1a2604ea3b5c0ab015a0a943b5819306da470437f4d13818a02bc152806f1a261bfc87288172212111c2d591131c4947de06280ab015a0a941f8806722431bfc89087069bbb47d411491f5014a0d246ee8d451bd238be09b8ec09bbb05148fa8243009a013c3b84d419c5e04d46ee4d3f9a7e35043818e2c828b051473e4d4583b60a9401d819322c61bfc3808e8521ca44ac867804f0422442412082450cfe097c41c82f501160c940b7879f02161e5c07283128ee3458c3b881711c09350e6a28d430e0638c28fac1e11d1947c6264812ca1bf205c86f4243a3ae035412151efa0f6080a8bbc12922ee0542890c785224247027b9cf7306d5478e3948014a3c3078411481448d2f0094101414583c2076c06881450d2e365a8e0c1db225609148a8c31d06d5441e06882429dff1e1416e4145828a3bac09b8efe9a1b16ac1ee4d0b829e45441224145a2c63b340278d0d1a1603440f081db054a01bc0528dfb01ce064c01d86ff0e02439489586e3219e08448848241048a161433f825f064234540b781450116205c06e91019dfa112c2248f030d963c0268ac10b22020432689c0d10326017c01f8e1e8ee3076c152806f0ee209847028d131a2a039c0c9803b0dfe1c04872912b0dc6433c1089109048a1614085810d0cfe0c84880d089092a1bb43c3477181a2076c15291cf04821dc47024f7385961b327b8c0c106d51a5e131823a853711a4061429785361adc14b4541809e023a121c1db04770a9488041e1814a3b5c8e08f5103c2478412141e184663dcc7a8822d1e160354152804f03c2097c169823b1c1a167c049818d031e1a5a11dc19f00de05c4073803b220e072c11d874f0e961b8c891872700c204341d38f6083c33d448f191ef1ea2067c68e8d1b00de039c7b881350d32393c8f891f521e64754895881721ce214c3c0815104821a041dd854109320c840f087fb899a1fec41a51f59ea247c41ef803b01ce067c391874b021a0734255855709cd47ce3c3909909e147c601d819f00c21c143a881cb06da0c6a8f7cf5102e2478a8f6c04f23d3037404646978d760de61bc8696a3cf0c741b6836a84870a9406a8da504c605cc8d2819f00de383412180e7008201fc387870b0e221c9c8ea8751021a042c0a881cd092614548448787102e426429c84f0a3833b5c8e08f50a3cb067c0b8803b226947068e091e39c1a478609b8f70a3bb037404751cf83ae00f412091a100bd470606a819f1a3a346c152806f02e2039c01d805f0dfe1c04382870723aa205c86787510f0a054408681cd0926145429c84f12132215413282d8a36311d40e651ab8c5e0a728d2c04303ae453603f914d0481467635687b906e5464602f90d521cd1a5e34b831aa313112c23d50518dae41428c3c31122ff1e4c3c3516381a24576152826103ae44068808240a2871d543b6513390ae20542ae511d8fba215a889c3f907b5443634c85faa20f067c8d5510580d64432832c05920c91bc603786f0a1e301c48c446f3889a1bca86bc1a121e11e9e15787a6847f01bc11f506181a646c2819c44921ad218e154910490c301c48c8485f889e441a42ec0e72265216e035916290b301648e74853834204a2428c1a122fd2126223919c908301ac8d2483f855a444a41cc6a5223920ce02882029063015483046098d421822303c6a10c0d1816350860489eb1a8c27a44f18d4613c20a7c06d029d020e0358082848301bc120415180da05420aac06d02a901fe035807e882b01c420a415380da054a209c071082502060358080860b19cc18243038ce60c0a183c673060d) (q (ReplayFast.packedGroup 6 0x448c87d90e90ea245ac389872f0886345423a8d291a86000c03083df026236f47758081039a11dc2ab84851fc534a60988e0d1b7911d62218d731c8600e40b981cd00c2155c23a83df090a39b268ad15f1a86000c07380611aca37ec1ef8081039a11dc2ab84851c5911ce2398f290a830a342a04473855a076c037831f048a1db43b7910f224643ec874875122d61cbc68a8d371a86000c073806108e634a41b6917907be110c76681cd0aae11d42458f349a530c7c6948d3982623baa239cdfb1c0a072c14684729a6f05bc88a8f231d9a05c40988e049a2b392488a828d02de390c67cc1cb08e70db4176423982a603ac15681db00de08e41df8245063e370c01c805f0dfe1c0438288170e1a1d442218ef102e602040e6855708e612247fc43bf8eda448c02f803f0072371a11cc0a501d608e41df8fcf077e3bc469c8d37093a04c470d4763a15e0dc224ec2ad03b601bc073803b02e2017c68586ff0e021c1419091d521ca1b8c867875102a246f48848585039a127433f8ddd1a290efe15681db063e3754122816f0eda4454891918300be00fc7964239855a076c11c8e63063e3754122816f0eda448c8c1805f1c9200e4772423984720ab40ed82cd0ec60c3469b8d391de20efc6e1803902e6017c11d90f504d634121dfc2ad04721d8c18680e9077e3ca467c9178877f0ab43b1830d03b601bc01e91830dfe43cc87288170dc604a4884844307160efc2d583dd1fe933e61b682ad03b63b5c731831f1baa09140b7876d2246390c8c18cf91c923b9688a8d729daf0db41568763061a3bc48f28e1b19f2370c72c825f051a473c7944e59809a023a727c63f0d9938962c685a09c1b05cc7754d1d83720af41bb836a9a37067c0d38e428e6f144c41d46f1857e0b8a1dbc2bf05cd08e60d481a71cc5054e0d4819f1de103ae0528d1b1d1a347479d83b71b4a00e40638737057a476c76b819f1c1a1bc417580df1ede3894030885b0dfe1c04382826b047247543868751029e054c04081cd01d6145c2ac90448de3029474683b71b4a3b5c0cf91db018e00e403686f101be3dbc71280610dfe1c0438288170e1a1d44040847303991bc605286f10e6d38361bb8f509a8b037c2434737876e369406380391e763a340528f5d055e0c7c0d48e0d1a8a1cdc38586ff00fe018412f83df1c4a3dbc06f8ed71a5207341b6855722e60b8a712c3ed1ec1383674683b723b636923d3c4e902a90ede05280db076e1bc615e91711ea10ede1db8f3b1d1a3d743d38e8d1e763b5c7ae82af076e033c18f8d2906da067c39b81cd1a8a1bfc05280db00da018437891791e151bc61ef855703ae0914887916b088611d42458f6e876f029406d8f511a82029406d816f1d1a3b5c0b88e0d009a022c12f80cf033e44547858f51007a3cec0eb806d1eba0abc18f823f0eda443c891916b00c20edc07481311c9d0ede1ef84431e761bc41c583b707aa3d9a70ac1bd06d537762898817239e14e413490449bab351437f805f0f4f000c00287a69a8b0c7c15791d52256350c00782449a870c7c0d4814e9a830ddc15e82ea86bf0d7c0614d3f857a06f48e64d31837a1c0a695c1d70482450c0fe4d29833e469a689c38d078d0516317829e814b05140528fa481db03b4097472b8372015439540a5828a02947c14cf9807205cc89a477188ce0f72381c2cb20a5090e23383da82f3163431040a5828a3aac0bc81db054e029413191e102e608ea052c145014a3aaa0f0d18b08f102960a28dbd23c205e40a280a5045203540f080ad0156090c02f803f1fa5090e06a82a7224107860f0804d0452090a14ac46707a907866978d310e06385a0a2c0a5028a07847a08ea31efa36d47728295055a076c0b9823b04d600e40648cf9033e01b46958d290692039c68583210ee24754371881702a20e2c2218d0500c20f7c1db8d129a0b032438087050e1a1d4404081cb0a2e412267cc267234908ee01c80c7229907860a280a502f20a9c0f080d504763a6c6c181db04c609043b69123045233de01c805e847708ec6d6803902e6348c6928229033e03541a4913500be1bfc380870523aa1c34867875100fe02040e682710a3a1ab43d18cf71c2204c472a80e910a2408c0a74cf781ce1e040858ad185e60c8a11dc2a703b62b4401c823a95a333dc67c87031aca04dc6ea4379886e0202132d099101e157211dc0d502e6098c8a641e182f205140f08e9b1b06076c13180cb045208ea0f0d1e11dc105e674681e11e750516052834900e605147a08ea31efa076c156806d1dca067c06781791f8203741bc822704563f1456882651cb201540dc81311c2a039c0b88d0b06421dc440b86e308860e2c06182cb1f8e11547dc83f707a9099607480cf033e01b41328d0500c21bfc87988170dc604a4221838b077e344e1ea8fb89a0b01b40cf80e904ca033c1a48fc3026e38540b88d0b06421dc440b86e30716340c1db8fb89a07116c1ea47718e461d2c08581cb07830c043c487b306e10de606e80cf033e01b415681db00e60d24568805f0dfe1c048ea90e52256205c86791bd2212091422182f50cfe0de472c831300aa06e40988795018638543ff82cb01ce05c40868fc70dc6054424a84570a2a13c21bcc06d01d20ab40ed805f0dfe439440b86e3078244220bcc0cf033e05e472c81351f85) (ReplayFast.packedGroup 6 0xf246e9d1c500c5371e264885f20d204b26e1c17700fd3516154836f06a9350e01f80d104660fbc0314d398b26186a69bc0cb086201148824d2f8a5e066a694c03f07c60f24692d1c500c1348e7de83e31f6d34766ec85b51b99346e15f8d0b88be191a682c1b301ea05923b4c5010ed115f627085778afa1ac42bb4cf9857a0b9a3bcc1ad061a049a3a6c2ad03b645320bcc62d02f11cb60b2816901fa141a381c2e70182121a2eac3fb2219173e06f82e68a8316643bc447189d215521dfc5b3106d0ee601880f101e60f741cfc5cf0baa19b2185c5310d7504c61cf839d0cd903ae03782af063e44b204bc131012e033c77040a5a1a6084a04bc131019e39f409880c7019e365c09880d3019e029418580970262033c07581db01323bc418f82450eda43ec3978d391c85025e09880a5012e034c067830b9dfa3bac17fc2bd06ee0eca04bc13101a6033c07581db012a025c04c80a51de237ec77e831f01ce00ec1228d0b0eda05bc89191270dd244541c58ecd044e019488483df077216ac77b815388b60f5a0a4c3f507a904c607580a50292054c0988f8284ef124c2784131857a3a6c1bb8131044e3c5c8a583b31b5a3e641df876f1f1504c61a48e9b1a46349416682771c2204c472a81a701d20bfc6d6803900be1bfc38091d50e1a0efc03f808102a218ac6828ee085ff38440988e5501d2069c1bb82bd01b6452c0268f1703aa00f48c186ff0e021c1487991d50ea61d4409482ff029e054418e836b037a3e74770853703990bfe0b7808b04be07f213bce9b0076017c37f91d504ee36b40ba85411caa4644185847084ef00ec02f8701219e1bfc8ea8e9b01ce0ddc15e914b1e2e09dc08582ff08e239542a0cd1d1dc20c743c044718076017c38287510dfe475487980e70692069c094814f02a20c8c3d088051dc240840e6427782e23b820a9c1491f06052474d8f89035203ac159806d014a054c1138f17047636b413b83bf08e21cbc0988e5488e300e439690670e1a1c1438e808100c2110c1ef84711a8a3e621dfc1731dc109de78b823b1b5a3a6c70880e702ea09dc3978e55026a3e6a13bc0390e5a419c38690cf0e0a0204086806107563e2a11dc0db0a81054e74d8f8903520acc8d48e5504ee36b401c805f0e021c34381807f010218ac11d805f0e02433c37f91d5056606a416680e7077e042c0a7834b08ea054a381c175047509de7c482b31d3606a48d48e5504ee08ea23ac1d52306434c1084277856606a48d48e5504ee039c01d805f0dfe4754872814f077e0d2c10881d303aa466478b43bfa3ca3b8213bcee102e208ee0988e1082a7422438c8276829303ac05281db055a054c15e81490476360c01c8eab06ee0ecc1df80610dfe44ac67c43b381be0baa11dc149057a08ec1138e851d560ddc8a5423b82923aac06d82bd06ee452c74282bd055a45ec8e741498476067c775823b033e069c0a4822707660af415681db06ee365c23a8d2887670ecc7754149847606ac0cf82ad03b601bc3818d971e0200e402f86ff21ca44ac88482450b56052437186cb07163c0c2da87711ded1c0e11d80db00e606ac0cf80a1033a0af41568d1b1e0201543d287031a7e119c7818efd1dee16d41f386e522110ece1bb82bd22963b3211dc2ad03b60ecc3a68dbd0476037c7758fe302e61dbc7e94d1582e6072a11dc2bd1dd605cc8ca823a8e9b1d341bb82bd00de44e48ba8cf99a2a09023a6cd4101be0ddc15e874d19f205cc694c23b1a2b097c1724cf981be44023a6cdd3089611246ec86cb1bad1cc62248816893b02ac1b543b3857a0ecc3828751093a089c8e9836d06ee3c8c77591672229127615683b30dfe076c895824104be091435287050ea21d3477587311c2e34bc24e4731857a036c026808b02de1cc23d2c0550372030a3a6c3b30dfe0ab40ed912b0482097c06d82bd06ee0b8a1d9c0db057a460c8e98377228a3c8a0a9c1531d6234dc0a980a501d634546c180391d620ab40ed8eab1cfa0ecc05680df077e018437f870522561e943a8824104be0b941b681cb06b205dc1868de9026238f21dfcebf07da3ad21d9ce7d077e089c7428d8300720ab40ed874d00c21bfc380870522561efc3a8824104be33e40b7817700fa37a40288833005e047475a84ab07651d367558e2f1cfa360c01c82ad03b601bc6f481770476097c67c83df0e9a1d2c38688170102110c23884871d7d0efe6c18039055a076c1df91a900be091471e86ff21ca46f41a58eab1cfa44d40bb8d289a2b3ac468a8d37834639f268ac0db1d6239f468a82270a823a1268aceab055a46a471e81db1a2a34dc37f870521ca44ac3a891bd231e091269bc05f007634a60988de89a2b036c156816f222a3a148e7825f012108e61bd86ba82a703ac052823901b6037c0a98dc31de23fe40b98ff10edf00e41f6843700c24584040415382a60ab40ed806f063e09143b6876f221e448c87d90e90ea245ac39784751a86000c07380611a2a34a40988eeb23623f8a694ce43236239b268acdfb236238b223ad15f1a5235cc0b98e428473054c11c44738fce11f211cc0eb0472089c15681db00de029423984751b8600e477881730476097c7f88cf90e9e1d2c891881700c2110c1ef83ed090e3fe223ac0a501d608e41138473055a076c037831f048a1db43b7910f22ea)))) (q (q (ReplayFast.packedGroup 6 0x1dc0bc4a33906a1fc425849658a42390a47ac40f146509a648b807300ea23d41349207068a2592903c91711ea09a491388ab0a2619bc352893310aa426403c807702f222e444c88a512bf1044810493380f201dc3148179117109a64af893304d109ce0bc89fe84d3234c4af867b0cde1a940398077113e146c43f868f108a1e24414908904e609a46d4493385ea19bc352807300ea0d140cb81910a2214ac080893306061e4478286ac92bf19bc352807300ea483c44283451e6e257c28d88570fe2065c0c8852b020248a279bc34512d701cc03a89658a62065a47ac9170cde1a9428f88f51e6e483c4af8855244e42644b58147210e259279bcf37122d47662aa86d284f3476403e82cd04f13cde33d851f0cde1a947828e429e2701f46bd4f058c563c5247ac91711a6147c78287f1095605bc35280730052006447a8107023a12cc328868f1aba47fc42248f580f201dc0bc851f0cde1a944bd9029108a23d44144f058cde1a9442688572052483a6c7c5271bc1234e18c8a4711a6267c6c78916922701e403b89129d07041c6cecd7d0605244e31381791225363e1a1807300ee25ec33d8631053e07d44a490891afb1e44427868e927b134c25d48df85e20c0a469c8d3133d103e1a2920a8817102c20790e091a70c64523921700e601dc03a893d240e35f443a8d8f2426489c46f88d3028e01f46bb4d7d8056097c00c82031afa02cc01590eb00ee3c146ce82291e25367603a80771d0602cc01590eb06ee36726bec0b3005643ac12f80a700ee089c11682e71e6d35c66b88d75061a35f24bac5110d4a19bc4ba867b13c618ac7215207847a01e403b81791481480682e90889c8f489c5124d9d9c8e36744424ec79132051c4ed4df3908a1e248444de180f201d42a4850a9b1f01dc6f08d8f02e605d46f94d8f9bc201cc03b8d5902e2363a6cec07300ee36740b98ec6943f287c45c4f018a3619bc42b883b0fe23c0278ac07900ee18a4900493d868a01cc03a8191032e040408b85110a5624cc89b878f0f221fc449e89d32456276a49ec6a50cde48b2499c6a50cde24b4499893d0c56481a723cf151c8e0c34782522d8c561ab2915c493096548a6259849312d5489e03c80750a52486a912c51d1075488e2088608a44312cc90fc303243b1e443f9521b893e143290cc0190056080a90bc0b1005204ba739c11f062516fe2df866c9a0301cc03a8e731bbe05dc6ba41e78d4a01dc03a83271a02079a6f0c07300ee01d46bb8e7502ee378276bc29d0166029c1754dd9889a3762303ced70c0d485637d868aa40305e44f14a1f828e287a4a1c6a5105123d647a8629128547f65208629122d378e35291fc9b2301cc03a8d911bc537d633d92149b2348046fa81751b2139de3ce87949bc7378c73b52038f22480a90ac3130d1e1bee37d884ea42700a400c811ca4232134814520f80f201dc314817912e9483617990a0a2c300e403091611081482e03980750a5e065a904c6f90965247e083891e9b0b05dc0b88d84a40f124c785cf0b107548167be84b0a407213c3454de39bc605dc6be520182e205cc6af4d9b82ea366a8ffc6730f1220a41398306a3fb18a411e885522360c8a8fdc1f103e619b28fcc06f054a44e28fbc1e3043947d68ee8347011946e62268395079a46e420b51eb81be12228f2c1d50dc5478622883950b6a0f328edc0e921f1473e038844f102d47061198f58a3630acc0d887c6a34f06d41988164a34b11a41ed51a185720b9a8ccc45b090d464615c827f231f079412a43218d4a0c8441b5179885a10a46b051738cde459e8a090289a4b34941e34dd3883e188a18bc44707ce374c1e5430f861e194c18b515d8c0245728b1c4ed08251c4687487110101457e0d380e9029d453615e836aa297205442b514580ee0b0c061514381ca03a46a8513581f61e62896c6e70e0144868d09158a227098c886c1db22b1441e36c86cca2030a940eb8261048143f622a85ad079143d60d9905381ea04ba7c5c4611f1540160d090fd02553fe60da833105860daa7fac33120790bb614880db011d0b9617680ad05c93fc684787b49f9f15e42bd84e1090d3f1e81084290ab93f1624884b29f87138c7e0c52f0af13ee636f86ba9f6714b425d4fa581de05927d0c4bb1f3f199c2d04f9d893e12ea7cdc2c520693e6606e84889f230c6434f4f8b87360f5a7c4c2f10f220c027bec7f110ad3dbe289855e9ecf14a424f84bc9ec3127c2604f5d82be06627a0c83d104e182279dc79f211e44da79ac24f20e53cb678b84b29e53163430d4f238a56057c2844f178fe221343474f0b8fda12ca781c8450d1d3c0642384b30ca21a3a77ec5910b1e00d271ec51f1c793bde24f85069de30cfc35d4e178a2a385a775d14706e53b9608b84bc9dc3041c0bf4ed7904e20f2766d11b0e813afe127861c9d6b04dc0ca4eb38d5a19343474e6d90aa0bcc88d83269ccb093c19a4e6385e60c9a72ac1e504ad392636886cf066a0b1423586469c8745043474e3f8d920cda71ec06d00d638ee0e3817c9c5f421c4008e1b908e1a3a70bc49309ed38463e5910b219a1f1c00582129c1b01c422888169c0b006c1014dfb8b72206e40e881a9bd30c7c1ad4ddd9bd2069c6ee4de99bd238ec0d78eb29bd306b40d481b11c7d37760d581a91cc937661ca83e91bab) (ReplayFast.packedGroup 6 0x239434186d70d3628dc475522da3061bfc1078816946f016402b922d07ce28dc7b5522d8bf227127a1c31920a10f0617883c0946f17cc51b4d29871a34a2786c0571e1a08b47a14a3792ee082c51b48e58d06239436b869b245a17e405d80b90152015c175848b1eea3f2411488eaa45f27ec105895aa45b0c644729050a453284c4b0820b11b1485e3168420a4270db48da520f8a5648060af8194a36b02e405482eaa33709fc171517786c23dde19e83849cc314ac35d4a2ba43a44da4b6c229044e3c6a472c4e511ca39848bb48e589ba139434180bb017202a402b8699063223944b6848b05d63ddc1198f42936318c42d4496d91ca466c4d8820b12aa25b44b091b512b526c651589fb12e226c449f851b05e21574408881310321e243fc87b9060208941b88a1309221a0418684cea337016402b8f2491cb016402b88e111b2232c46a851b0922157440987f90f622394792c58b0bc1398605d80b70aaa1b5c34180a900b241fc900848b1fb639848cd88d9077a232a730c0591fb6015473080b9015208a41138fa71e4a0bac173827f051a097c1a1828f1f0a36fc35d82ad0072031c27c84fb1fc63ab47ea844d0862069c8825201817602a402b848b1ea546d628d880f89221ec42ae87f5101d466e2f988e4a2ef3fa4858c0bb0152122a835c7050f920f9c8da4d45834635127cdc2a721953e1e37282129f07069c0d490b09e6f0cfc19b4f158a56066a789c1d51d8f0ad41094eafa3361f8a749c7c10fa9396682f83d69c8f11a41eb4e398b26188a6f0c5cd23ed3706160828305cd36be15580cb0f8d36ae28087989b5342ec8754d7b89da0552679c1b1056e0d6a096c1a701d204b2516c1af2271287e1d1866c9423140c8254a0f855a085a4ffc0f9025d27e60d380e902e245da4fbc0510b4d27c625987ed0f69278e1a381971a5e277e077879893b7119430983a30841209e33c867b17e1200e413880293ab208c3c349d380aa04ea4e1c057043a00ac06149bd8ffa05f24dcc33d0d7525ee34386cc92eb19dc34549338c5610ea496c6e120d524a6328865324412446297857a921b1adc357838492131adc35a81971cb20652483c58d02f23e6c30d489f8b16227a480c4d71ecd23f6339920091eb3d341f18f4e917302cc01590eb11a602d403c807702f2191c4bd88ef147629041058f391ea218047ad48b18d0a1b7c34e48ab9076423c180469f8dbe137434f41e780e601d40c840a5814a018a04bc99f11a6079c3708097114b1a0c271869e812f025c523489f8bea168244cc67f04f3160c820426986921b3a0f3c097148e079c13c8f37068a1a944848a1113e23c1403980751132124c1348a0e9133146c33884ef80e601d442b87f10322040425942799132079c4698279244e13bc452427983ce22940f3827889df02d40588075141e1554277427991a601cc341890913e209e44de89d500fa0eac6dc489991a61b7c341869d0a6a01e403b81790dbe02d405985f30c8e1b32139c07900ea14ac28541e783ce0d1446986df016a02c4053868304e6155436683b7071109ce1a2807300ea09a6295819683cf1a0c36f88d30d3e137446980b50162079c2aa807504e6227c4fc826913ed13be0a38eae84e7234c0f3827304f21b7c05a80b10aaa124444c88ab09de22c2455c537144922660398dc1014e01dc7c382631f520edc3664879805643aa139c0b50162155403a891110f22434134c1470a6e3aba0f3c8d300f201d4913868304d2143424789170dbe1a7c05a80a700f201cc03b8279090a079c44f89f913a626e403e847704e636ba0f3cf050d4a226428d81e6913322c427284ef9386148c33886a51e0a277c1d5920484d3234c341922700e601dc13c82691386244445889f913be0eac03e92071b5608f451642798dbe139434f42698a22234c36f86830d3e489c4bd86a504d2241c48086710922244c42b87f109620eac27288fc84d3144435a88d30dbe1a0c34f92270d020bd4352807900e601dc782826904f2199c31081e7113e27fc03e823d1b51079e3388f7d03cd09a67828511244e1a944e9867110ae1fc41348fc484f301d403c850f0a6a3c1428888d30dbe1a7c91386a500e601dc13c889f00fa13bc6798273847a09ca277c857102a157423b84e5137109e67828511005200ac338849120821604135c2fd0cd909a644c81071259079e2488fc5096213940f3810711320eac44a41e7925a0eac494409792f6485c469891704d223d404b88bf1c8e19bc059807300ee00ac03a8519028e0bd43528e931af638e413586ad0f460c9418690eb1d15025e48b826911ea22fc04b8a050c52148c33786a522cd025e134807900ee025c0bc8a2c812f245c13488f5012e22fc4f488d300e601d403e8d7b028e3784512409791a6245c13488f500f201dc4ba8527012e08f40f388ab1f0622620f3c2f50cde08f431485110d4a378c35681e706921df413c8ec6812f245c13488d311ea25d429385110d6a0bd433d866f0d4a025c03c80771266227c45588b9092618842c09040812f0bd4352807300ea025c4f18a1f1e25025e33d866f016601e40398077005601d431085810b26087404b89db0c5601f48208d7b09de28924edcf1513a6410424989da92eb234c45889df00fa01e403980771b5208f40bc89749f0710447c1520780f2)) (q (ReplayFast.packedGroup 6 0x14441ef88ad0a62139a456c713249a0a341f183e707d2403434c80571ec6068406781df0152005c0468dc900d605dc45688c10d22213440a855d08a61324802900f1fe649d47da486d87ce0f8c05d80b7004e008c43685270a5e159c0b3841f1dea402c75b9003099213b44fc486d87c60f9c43688ce91c324d41de893e90e3235443881071185233e9298fb490db0f9c1f1886d00ae08a47b1486d81a200ec02f86ff07ce0f8c02b886711b23d8c77a83bb054e48e23b6c17702e2361a389c1df0202274a34bc1af074f1324094437d84da01fa1aac35507da0fbc80c43559ffa0fc4800428b85161a5a146c1df00b2015c6e28ee91daa0e9c771835524ce0a441468ecb044e02a400b808d00b20f7c05d837d119e14bc24288e108ee3be21aac05900aa390407280571daa00ec6ca806b018e0d54389870f00fe020412f86971d96460c0ea870110da1b9a389c05900aa390407280571daa43ec3bc8eef05fe3bcc1f68ef886ab01646ca80c700aa390407280571daa00ec05c80b70152008c0b78e7b02ca0c743b68eef035a0acc186877923521ccc11387ad1d960d541b682e304be09fc3898ede8edb008c05b8165063a02e4054805906ee469c76f917b0e27015c02c8ed503b60ab4063806b22b21db48ba86e90e262104436c3a51de50e9e0ef805900aa371472080e500ae3b5405b802303260a9c37f912b21e61de477783a702de21b46ca8e7b234e059476f831d222521b60ef8dc500b20e9c0b780571daa064c3838785054e08a406880a9002e472404543a780b2015472080e500ae3b540c986ff0e02433c38680d10076043477983ab074e02049258d951dbe45bc765886d23c9371602c805524e6371471a8dcf034239ac1f68e669b9f077c1ef805900ae015475d8f691cd63eec0c98229054e405c4338dce9d77077c067805900ae0fb491d81cd0e9e448c75d81931ebd3aee02c8fb09c6b493471a923b07da016475d837706363ffc2718a2e9d77077c6e28e3507da3aec7bd80e524263cc27bdc05900aa399a798c05922a60c347f74e359b8a49cc0ef805900ae01547ed8f691cd603948da836d06ee38d48a94ebb80b2015c7af4dcf83420394067803b0dfe1c0438290f3102e433c3a88853021a073425585570a7a49126e2d27303be033c05b80a900b2015c02a8023002e05bc0bb81711b8a3da47358dcf1d760684045816504be0c747bd911505023cc47c9918303aa0ab48904f7b804602dc0b2831d00aa016473580571ed23eec7bd8193045246a437f8ff72256469c8868f929b8b077c0b783ed02ee01649238dc49ef7016401182a705660ab47d691a71ef549360ef8e29820238a234bc0170d2d42c60bb90b0a49701bc0ed86e6a16303240404e27808205d40864e1d821a1c9c39c4ddb8cce1302428c30d10a1077e70e83ed1bb60f7c92590b100b2077c713524b9c3a0fb41ef80bb01520164243924a9c4709b40414e1d80b2376c7e88e23026e3872715c58b0b41376e1f18e2b1c46493402a8e5d026e376a93bc3df0bf5494e929837da36a08e61be8238a4eb0ddc8da50b1826e388a737c23d204538a602a81389c4739bc01180171c5214bc296811d1c453f9e33c868e9c5342c47f34e2380b238a41f18e229fcf01647eed27507c60f9c8044e6f9c563f74939927700ae01541f38f751cde3f9c7e4527b8d1649e685a8302a01f034411482a7102e43e437f800300bd3f9e264822911b13f767158fe7201e3f741bd91b4a01f1acc29a83df017602a42bc848a9fcf0f7c80781df1fbb01647ee83e71fcd403e807837d236949362648a14a01f494c35d4e2ba49a38ac93c83e707c649ec8078569201149f60ed90caa4f7493471586d924e615fa93cce2b24e649de02c9275a02e0fb47ff5109855a442223ac22708e949ce1ef81dea4e3449c109526f86f60eca936c2251f3549ae341869aa4d3480c46f5267817202a417352638c5e10827efc515245538ae9268e2b24c60f8c1f6805924ce15ac7ef526780b204dc9255263a49a38ac02c92630ad604dc91a8fd49afb35f489b52659de60f9c77a4fdf826e3f7a931c1371fad49369268a2ea4c3194c181525f908a48de3c488de9c6b0c347fb4e2b80b238d471592371c4d38ae02c8e351c56015492f90b187be42c271ac3df1c6a42c41f183e71c4138d61ef83e307ce38d4710805524bf15ac09d4e359c6a077e05d80a9090d07760ef81dd0dd949362ab924c91e3082c478525d8b16168a92dc8c1038e26da92cc5fb0b16169a929c0b90152493e31882e6a49b493c92981372499495e3e9875ca4ab0acc8d45253a4a60f8c91d83df017602a42459008a4a748ec1ef80bb015201642459016a4a31e24183524fa4760f7c05d80a900b2493c2458e26a49f48ec1ef83e321623882926c0bb01520f7c02c923b0916492e7ed924987c63f52923c0a9002e023273dd2471cf605d46ca524782ee05c46c05005861a0acc802524591ca139a8edc1a723b5490e08e8138a48321143c48300a47f147c45d523da25a0182907c51b0abd41fe85484b69bab004c0028dd493631a0c83f48fb83ea07ec4d888fa946f0d0490748e591ca28dc2728a2f138a48ee23b89e48f6312443d852398342205a91bc05907ce0fb470e522fa45e235291ac3e707da3f42919c63120d948c631886ba946f) (q (ReplayFast.packedGroup 6 0x4c365c6851717454c2e19d83370586095a932c66f24c94c261788d9ca60f19bc7214c4788ee1572619d3051866145c62353058a261474618468d8cde1a32930c66f1076423c260810124c24b028a3c1c7228d4c0e3348334a60344ec3474b538202237a584cb5303f62c22932d2c11076194c9324abba6022a8c28e8abaa603149428f8c98a5ff136c25e4a87a5fe30cc2928a86a5ff147428f8a82949f149452752fda5fa2e342928a6ca5fb147428f8a68a5f714a424f805109814a1694282568def1bdc3454ca7a042329a97cc499194d33162488cc4a5ef062c14f52b7a56e1a2a942c59125094bb63c892eca5eb19c482152f38c52215a978c143046e0cea977c49324093c0e17888371e054bb6329830099171454290851b19154bae2648d6a915719cc45552e986c23fba973c65d06094b960fd8afa82c305841b485090cc61b42971c491252d4b86178867f0dd949fe93f9112a5bf4a5c46f45058a0a19b2902c671240949069209028a5bb0d0435d52db80f6060296cc6830d994b5e0278092a5ab0bc418050038a560d048014a1f8742287a58bc6290c4e2c5a969c6630a114b46083929a954f4b449698a970a3a2a9a969c51f0a4a31f2968c5210a36148c54e52cf809e02328cec1c723394b361668298a597082c1d58f4ca53724a494d49d58d4219c4721460993aa182295ac10712524ad2964c1f506014b1e25381630a114b163329074a58711642105279820e49e2960c6731c854a3e313928e9efb3df425b52bf87364af623084209fdf3fbc36852bba0e60cd40da8166a5730c6c09c524185e2490295bc8450ffe408295ad2510d1d4ace2af848d0d153ee61a18fb8a5631b5c8f249cb8326272a4d1c1931345496692c85a8a55f19bc339894aa55b19e472152ab85720972950c6dd0d754a7e36c897aa4771b6c366520d9c2e4a7c27b50a38d42160c33b88372475402e343858b0bc53d068518ad090071a94339920c8c97119416292a08c933d04324864b0c12200c27b4f4190aa3d0484c900aa553410c70b52a78d0e178a952c3a30b414a8e0f981e50b454a8612e8033084d4a7e24c8ca4a53b06cc07a8166a5371a3c8e4c8450f121fac8e452998cba12ca94bd21d09654a560fa85a6a527490434851f586c247d2948c1c7030138ae2f98e2aa51f160c7a05251a4a22112946c8df1fe20dd28a3c375228e1a2a796c4911e594a2e84788009e633cc409f528985c20a828fac6db23e94a1e73190a321114a160f285a6a507041c88952818bc6177c2fb83d49e5b041c33c8f2ca4bf497c814527f8fe649e63c888dea4eb49e481452739dd640a2936c2010b4d49ae5608107197d49968478302a4a719bc3388b98a49b423c46f4f418d423d02923c1931249491615c82eaa47721143455239838e05ea909c4911b2947d636986d10d0e3bca8f2c6830da1475e0e38c56a39312cc32e83029cdb1a94736506ba2821a424f1c52f13c503ae0d480ea86fb03541be4edf81a641aa6d7c06b1b5d38d606781cc862f034c18b4dc7835e371a6f4c2af1bd10ee623483b88de7034c3794e2788de3b7a711c62f1c6935ee0738e268087010c71149078d6e241a1bcc1ab1af503360668378a2df037c8cc4dc38082370a3b7c0cd0edd08fe157823ea067035c819486381aa218a430c44d10c144a6158912890b700e442d493d8a5a24f2802c52b20093eee2948fbaa2a707b410f4eb7888a3ada8a5c2bb1ccd44860db8570a1630104858469f86321a7a889c51b1f89444606e91f49083031c4205075867a41d2794c62d1e5136ae0db8daa87770b0c1dd510d8dae49aa489c62b12251da60db8768a0ef185483b509d8dae42727d7c2c11f5d4166289851d13b140d629289dc9ffb3ff481a808e907b18b441e50419ec2108a81ac01d003e095c0608420a02f16d4777500b8cb213da802c15f0a15400e0af90018a1219ac19d4fff80da01bc7314ffd815a02bc12b8033084120f651f883d128d3fde23582c5018520f633986310d42189448a883d00d601bc1c3827b03f623b27f9c33107093fbe33283349f77057c75d4fb5a13213da7d8c5f30bbe0b1c85f85a49f5b0d843674f93857608827c3c1e3043d3dee33485e09ec7163431685a29ebf43540304f3181da050277cc0dd01213bd613091109de7119416286170c8d3bbe6ea8f8685b71f8c15587c708fa070c8eb82da941f076c5074e818db21b426cdc05102392a6e28a85230a422a6a3b6c76d1b363a02771c52d09793b7e1f383549d970cec13f90789b5703f46d54ec783aa0acc1084ebb893e142275bc38f0852104a723c5c71c8d39ae0f590589cd306d48294e678b920882720c04b07d60ec271ac24f0531373e1a28dc98db60e0a3a9c7530eb9371603680e9034e438221ec51d0879365617890409b0f12241ff49f98b6a3b1a1bec17706f9064e9398192851b02a400b808e83270a340c9805507c60f9c73448cf8a2a124c25848ad83aa49b2436c6f70d211c4e8a585648ae715ac23845718a06059a0efc48b0ae2077a1ddc3292069077e2b986ba832749cc14683e707c6077c92680570e2621b47b181a1019e0f8c1f380e524a63ed40c98229054e1bfc89188670f8e43cc1dd885290db0f8c02c92648e27077c146924d0e2621b41f1805924ca1c4c926828d07c60f9c1f4900d0d32) (ReplayFast.packedGroup 6 0x4d5c66a8845205219cc9428bc710ae0eac3f8936d0ca24b021d7ca090d462d1424986a30ce60c7466a92ef10ae1ab499b8845075e0eac1d487f1100a1e444ab8bcb163a12cc81b9047020a14ec0a78739204a2fd60fc86e8941328249ab8c8d17aa2f26350933694131a8c5048b458c4a2f6433d8f1694131a8c99b8bda92670eac33d8bf4875b33a4654934b17910e96102933b26de31f49b5867310ae1f749b88be9195e318c65e8b45141232141788477082224cc21f83ad074a19cc356879121420c040fc82670c92039c8f18d7aa6e34dbc63e936b266e2f9a99dd36f18fa4dac3398cb522ce2f8a5eccbd90c56189c5914f17892619cc178868f108a1e2441b83010b024a525eccbd90c522c7a5facf17119d00560a790e900292f26645867310ae1fc499b8bd717922fd41d588cea107420c3474b8fa6c241e42d38b198d6a065258bcb17171e2c62673c205172d20be249882e99b3326499d8cd9206e339a721c493206d33563f588290d4619543509371096132a635186a119a931f663e851d0a2631ea63ecc7d0a2e32a2329ceb30f220c0432b86531c854d2e9a58c950c562d529b8cc8d075631aa9b7ccbb0c522d0a9b6c8cf0962146c5fa536b8d461a84655536985e219ec18853618cd21644985535f85a60dc299dccd9092632d2993c723066909962898264840b4c7c1024b098d060d849b1909d08d615540588b0884cb421c29b8264a60b108c868c46308ca4b62102c53121a208125f6cb6b260d08161028bed176e08145b58b8b174a49ce994930697db2e949948beca0b3050c82c4beda61a2ebc5f69306974b1a8c3508ba496d719ec33c8b6aa4c319ec3464ba18a6e2e824afcb9f17222e9c4af8bb2a147428c56950cf95a617b45c250a38bd22ec2835c66f20d52e3e3158b8e971714742898b8aa1270cdc19c80770e45416629a92c498ab01d403b8338938b064c4e24c4d8d463372391c2f905f600d2102c53121a24c7c39182050a624982619c339066e01dc33290928e471c8c29a8205068214c42478c33069206f436183610aaa1aec2219059214619cc62a8c4d208e30ea82cd05926524c9c9828673095605bc9b0814326be4cec33d90291bea49cc4228843109e03940e481c30f121e4c3dc92d506220dc402382a7021a433c8b55059a0b220f2993d3290ce6195c1789275264e301a391c5310e464c42850c673214149869949260a58b4b149b152618982040493093058ce60c0c9828791211e1934427883b262640a493a536786c20e0a930c6730cae1974178927524c2301a982c673060636748479313268e20ea851d3290ce64c145e1867b2146390a391c66326c60814255816f263e4d840a18722a6c30d048524723a652123c339872326bf4c4c9a38855213233bc6709037210e32229a3c6a30d42337a603cbfb17e62f746038537208d1c8e9948673267619ec34788450e464c1441490a38d461a8462447238cf61a3c4218793108a1ffc3c482f10cce198c24786731b3a4b540fa80470b4e169435785e50da20d246fa86f7062249cc07282a7044a07540e1810d0e4643cc87281290426421c8518cdca6774ca493a9285264f4b0433c8bf0a50b1a8c3508bf69d67213c75952758a3a144c5ea42058a620814868c49f26213eee15c8256961306dc9a342058a6208142608101265219cc67286a117fa0bc4181879126761ab2102c667091e08149948ce919ca2ff499d82f10d4219cc35688990f220c040fa85a50be62c22102c5310682081424f8fbb02be13042a8850d02021084019930b05de2fb46ce50938db60d848498339198f0b143674bed8cf219ec5f642058a624c448688341091e30cc9948205198d30ce3358663066a0cdc0db8555018211ac94286af0d9d08163508673069206f436583610aaa2ff4221846726be37d433d93610342390c3478c33108a210c4278789106e1e4c3dc83010b060c441b8820501aa402c51c88aca1a314c499490d1198e1a842608101264e4d7c93a933ea6cb0cd483b866ca1a3198c9b18667265212ac0b78cc70d422ff433d868f108a1e2417886731b3a390c1808c3303ea011c2d385a50d5e179436883491bea4d8437b81a101ca035408690d103994d8e36d83610da14d8633d92731866390a9afc6730ca60bc499f8e42998f325466a8cc70a2e1a8c992531f8a624c7a9aec53704ca4082994d3290c4e18a459e535b88ee31b29acc47718e92d7e5af86270c522cfa5afcb5f0c5632829abd3290c4e323a9aac531022e4d4e26d84c2a6a307ec180534f828640da9a6d2c90b494d2e3148b56a69311a41ea5347817a06f48495345820236729a1c51d0a26323a9a0d2c90b4d4cfe5fa851717ad4cf682d8202a63f137498f533b99ae145c64b4b1196be301c588933983f64b5299bc67b25814bbe35192eea66b1ecc1ba5333838e4c640c04bff8cee19ec5ff533183ea4cbe2c5932d8bca1692995c26d060d4ca664f862b16b94ba628f851d153d4b6636b92d8a3eb0cf48fa86db25d14c9e260810124c94c9633c92c0a4cb499432686571b394c8e026808aa6430404928d2510d214c7e08b84c2a63b040498dc4dd1ecd4c6633987450e92423c356865706054c5e28e92c0a473147c91c5315893213c2989d3130a2e144c64c531399b214746485311822e1302987c5950cd9))))) (q (q (q (ReplayFast.packedGroup 6 0x12d25d1c7bd0f0d11061d5907d075a11025d0c6d723ca2dbc2aa4b998a622e625cec2f10d0220b25cdc14303292e6634f8663171f045c26e84bc969b1a8c3508b4c970f1a8c3508cdc97070b1484e4b71841616e25b7c6d7213a11ac8f2482f88c6155214dc05905350e961d2882e96db14c40af921a96d313748864b6782620f725afc2c504ad2d2e1648da8840b13945ac414f840a053c6734205829e2eb40a78bb3040a053c58d851b0ce214ac0af834116961fc40ca810122262e7a5acc5f922192d2e35092f292bf19e47174205840a053c5d6849512be2e5a5a2c58b1f61257e3388ba52652215484c895e963303041628b18967f11ac2aa4b198db64762514c6870d9d208e23184228f7b42642794605875611dc206d0ab119d0e9640087ed119d053e0a783a506821ef21d2c14f06821034295815f074a26c475a910c874b08141d2814f081a17e45148483265219cc30288230d421ab43c88b67167e11dc5778bcd15e74ce4598482396b2327c9ac8d468c0b08141d2814f081a17e451485f3265219cc34c86050d422cfc356879116ce11dc5e68c7318ce2d1463046059452120c5ac8c9f26b234ca206c14f074a081424a840d2652181441186a115e52c261a492b095e719cc35687911611208e8868673195631245a684e516bd18165b4867326521a8c42a882310ae201458c81430c0a19cc3518857100a421c356879115e52c6633986ad0f220d049b08b4b05de4284180810103ea2c642d14b69a21a139433993290d4620a44088cbb25de327c9ac83ab0aba14dc6324605882240dc27a86590a6a181459ac63325b12bce59a8bd326722bca5afcc8d19aa31ac3d9881108ee157429a92b106924d7c582440d892a17e42f993290ce62d7c35086ad0f221034584cbf9169e0bc4584440d96d2310461c840d18592da633986a10d5a1e445b3841116de2da45a18b6d16612dbe65b8c7316db124c1d74b69882219cc35088551046215c40286ad0f22160c94786050c664b6484e8535069213c4824865d04c20c025b3cb3d17b64ce457b4b5f989a2d6699486730d5a1e445ae8b0f267230125a8c3ab24092d2e9b090790b492d162c1867f24252cce17792c896134d445834a09805e00cc25447bd892e057c58443a5a69619cc1028ce50d422824356879116ae2ff417883a4829f053c5db8205029e494c99487bd163a2ecc350880a963b147428d8b888f7b08140a78bab0d422e545c6852124a64ca43de449786c230ca0a7c205029e0d040af9361092e2d7c58e8b33197d2cfe414881102be14ac1a0855d0a6a065c8008ffd0a152cce28d867319de328c6048cd30d420bc4248883b113248148478ced07564b5463c81f50bea169258ec49719d12c462318420892f053c1029329092e2c7428d8b10963b4ca44998b10892f053c9948497192e14845884b17875641f2588c15f0a560d049328a3582020652514c51b1265282665989578a42325a499c51d1905053e1028495029e494c58b893317522e949568b9a926708140a7893317322e4c5d7925309262ed45d090469267053c1029253040a12545d28b171017459c5b947bda55a2e721d2c30103f62c2a0a7c3a50f7a053c67043a985e242820a7c9330926081424a8673268e2d7c42b88050fe24bbc2598101020a04244ab814f07522cfc208902116950ea6339934716be215c4028493101620ec847816f063a282444c8a29206e0ea4823806d163928a664e858b0bea4d32504c493180d202e17782f110164d3c5ee414f892619cc5af8205092a4d1c41d908f10ae20140b7831d193228d45ac8cd90752411c0a181ab1016053c177830117ea1ce24abc205092a19cc9a38b5f1076423c5884933840a12549a3867316be215c4028cb5197a32142088ca68f7b1ef4102849526ae24cc3509337258219e45f54933a6ae19cc5fb8b4d05e23acc3c8830103f62c123edc1e51f751ef61d287db09261a8c3398205092a0f7c1a0893310ae20ec99b92ef0fe2201484788470966040408281090f7a28240a1936110160bbc34889570601282624990370d1e1a44812933117fd27362c585a48f7b0d0458f87bd02864d8481289570d211ef64ac8e17071e0ec43de86e303f24092499c6a31689202e1a08b8e8fdf14d436847db8d46081424a936f092e1f6c3f784110ce61a8c42b880520424cdc5ef47efa6de19cc5a08be505e220ec84792e506011f6e1028c82802b039c00a4497840a32ca24acc8b18f90e961d28b17040a12545c5849717262e1c5cc8ba9081a2ed224bc3a5040a125458b8ba524a6125c3ed8b6d1716459a3edcb8b162e2e9492987db0fde459c5b247ef89260eac1d788cf08221fc49088b708fb72c5c8b38b668e270ae41c2454589e2416427b4497874a081424a8b8b162e2e94929914120522da224acb8d17062dbc5d78b9512662e8a206c49308220ebe1d58477096210ec1d6c7db0fdd0e960b783a5075a322c33983af16be4d1c41488570d5a20443ee87f10f2227346378bfb19be28a45a88c91075611dc90284b720fa1c4c2ae843b092a125c08481a5081a1514504880a939b2d7c33986ad0f22215c40287f102de328c2498673063a12cc977810502120eac1d48bcf139a2ccc63b9047206e2c7629d814f0e72282637481f925a9255e0fa932c875f322c3398a09075e) (ReplayFast.packedGroup 6 0xc42492c6db0da618cc2de88c38bd2230a470d359126a19d402c805726c223847b592471fce136c421892f0fea124426648e1a6b24d8448c89350cea1a3c421879311c21974263831491c319d49ac8a2f126a1a1c49f891911c2249434788430fea0f0c9b086db10d2198433280a900ae133c091936d125e4d9c35286a11a4224744a086c50d920cf419a8de923420e129b6d361017602dc02b84db1ef23e0c2aa53678a3619bc4228843109a1fac40a907d0abe00fc06780610dfe1b8c17b85870dd94d8648c8687127e3b5610588c29c17016402b81371c163b54083810926bb033c0e5912500c140361f1900ca6b31a0c52153578a62422a9a7c0b7004626e435d834502c94c0628d9300896f148c25b534d89b63e0a99dc6a505e61bb299ad12d00c54826904868aa6630bd41a58310a65b07d411b8298a51321143f5907c9ccb0cfc7324ddb8c62376c2d34ebf9bd2093c9814de98c5e3afa1bec04106f906a60d48de8a3cb1b6c9444c658a5631925c7c531171d388e37089108c97185c32540cb867e388a021c0cb00853f0e36e8fc2a2df0fdc8b74dc38192370a86dc6d723c92b3e2958ace9f3b18c486d4f838a523e7216dc78305b536563398d9491331a8444c440b80e2102a76fc19f1f052d163428b449a4b0fb401f806090a71d84382805f000a084a001cedf07ce419c429801100063492995d32b23ff1a9c13891ff26694cae414883b0f66423c99583749efb19c47be531385c20b7c06153118a2e20ea950c6d90a4e4a828f2c6830d9a0b2c8f2530d89a615e297cc6870c8a1b3a979cd1b0da54bc60839136962f148458b48a58db22292848d091226d4bbe36782c517ca0ce407d8166a5cb135c7714eeb9dd61a2a965c36506c6030a486c6d906c61b3c15f890ca593135c2bc52a18a9215ea944c33d26cd494e0e3851f0abd48ae2f68b0ea43733bc3138ca2a4270a8414f82df04b948460439288a41b198c33280fe97172e2c9864c3d8b1e1682617cc2f1862148461e51e38a2a4bba8edd0e30e0147662eb866ca2cf0d1469751418a3a2f7a88ec49f09461e62089c531022600d286dc59103fe168a855c03502b6424a736c23d1cd930be28a8517185d3dfe08b89009b9707ec6e54f1984c20dc26dbc51326b936c625084c09b3f18ac3148c36887701d403b833a875f11dc28d83af0876195488e42679b3e3dfc6db82671e39367e6cf826104da36c26cfcd9f04c63c6283cc51b0ac92b3e0ae8acea0b30ae415f861ca06f02f486d40cd808a0332812c1e504b540060da87989ffb08f49434e05805e38127e5cf7904523f2a7ddc0e502513ec6161825c848318041204fab8742107a7c8c4d709853e1629893109e8f0d243c5c78b060113ae3ce883709d60c9278bc67324a53c0e163821c9c5f13248ed4dcba6be3fc48444cc596221432657cbeb198a32ba6d3c1590a11044e089834102b6065265ec62b04f925b665e896d1e1135ee0fd82349a8f07ec8444ce781f219b265ec22d1979337e11582331e8d232e0c988ca99bb0b2410e4cd58a3a11dc2b24cc79f5608a47ac4cbd92da3cfa65cc52f254132d607880f30cd9329e272869a993b08cc1158f3e96f32bbc63985e918f12c0e295850695ff119420f49e38186021c4f14acf894e14221e0c34b07812596337896490b72de4567820b16c51d361a3858d0c5e093c30e874d02be14ac80086cb06711d3665a858d0c5e093c30e862108ca107c1d085a10bca169c0138033194e01e4204834702de17f4320863d193a331c87580ab018a021c177829d059a47ac58186b10a2214c457f85f910b61a6465c81f504be33746df8f531f0a3f54022874c99732ff45858c7119c6325c9658cb290b70bbc0b78cbd03ea097c66e8cdf10b62f6c57b90ad1935216e6738cd519722bbc639820b10b6369a66acafd19aa32da673cbe719722f3266fcad3176242b45b94cdd99b233745ed8af719aa326a66ec477179a31cc66a8aee99b32e4423b8b8499ab407c89f8300997b2ff45858c7119c6325c65983ab04163d9265cc3ab20112bfe17785e503ea338465e819102022fac5db83050f1a1e3c3b387f109662fa457f901f197132f619785551fdd2c0e2f281f50d76065c0cd86d7028604049898ce1176e0c143c687870ece426427b849917e62c0c80f8cce996b18bc1a38ca8994f18bc1a38ca7195314bc39a4ca78c5e163412786210c3a119420f85a70d1216842f281f50742009c2048347194e021c14e82cd0c7a17ec34888450f121fac3ff8ca9198e4d5424a81f5196a1ac465e4cc7866a1b1c3364cbd85de32f40c88101060a48ac5cb4cbd82860cbc27a85351fdd32d60cb8143241932a6348884b0ece2fe4583901f19b5329e2c6862f049e1874310846500f20d1c64ec64101860da464e435f86ba0d7a64ec157067132461a3808705c20a72645cf23200a31f6252842098df0afc3674c6b892614543de4c6582be1432631c51517f1313628a8521191930ce1628338980f15247914bff9b963cba3bac77504f51ef63de885497f71a1436e84df21712fde36e84e31f212fd61a0836902ae0cda5f5c49325f12f961b38cc706692f7e33792ac97a72e6c8434bcf92be2e7a38ac71508f12f2e06c847a978f1eec3854bb58c8611b25d7c67b1e052eae2908b8c97534bc481b4ba5a43a)) (q (ReplayFast.packedGroup 6 0x1fd4422878903261a2402a84d1248e255417892d51b3a040424d856310f612ac273813a8ac7213c3dc884d102a07242b188dd81b20dd224dc0e50936133a43dc04703260434394870500c1134651786750d1e213440a865b24a6285442287eb03ba198c470887b09a2237449744d18d121342470ca2f0cea285432d866303ba1a3c426881524a621c445388d582021a24465c0552571231e1a4834b13120d0419b814302be421c4f948a78d1e21143f591131b3a0bc44ad487180aa136c1ab888102760bc49a2465b942a28bc0ee867500aa24844a889a305e2196c4d284db216e367232dc6890d1e21143f584d180aa444c1cbc10125710d5e2988ee4861f185c21041dd86ae0c3c9ac8a2f017602dc36d81dd0aaa1b241cb84d110e219d432d48778d4a1a844cc465b8d1e213440a80a9002e023491f855f12ee0bc46ce865b117521c627d934e89a31adc36d81dd0d9228bc9ac830f016e02ec2aa8397070a1344317926689a31adc35a86650cc602ec05c80b7004e008c01284210a1a059419a863104ad0e5e1a286db0a561aec36286750d1e21143c486650cc60e5c2868c6502862674312879d0cde19843528e63105208dc28e86230c62278411e88fe872f14ac1a280bb0152009c00b850320ea267489b81010332498c04741dd8cea4d64517830f0d0e1a3c422879d0db60d5c331839703ba13442958b030a124d3c0a1891d0da60d242c4899c89a3077433180b70152008c00b81650a12143c35a86b90a52023433a86870d1e21143f584d112c224944408e8312b513461788023002e047436d8055248236740fa813910e207ec26882a1053e0ddc77986d289a3240c083887683bb19d434788450ffe02a400b84d106860d1404581dd12c2259c4a688810c07051c84341dd832619d4347884d102a180c2af855d01ae02dc011879910861fd41b682f12482367402381dd0692068c32d88a711421264267830d1195196e02b805502e205dc6b846038a26147c45341dd8cea1a1c34788430f26213440a884506da231c289855d01ae0772268c6750d0e1a3c426881510861e4c422866f06da13441a486c70cb615742af80d7118e077435187ff0f3a19d43308961129a126481082f315a220dc2048603046e188c4b941dd83261a8c3fa87930ffe1e743c4866f05e20c4418988d51426265c24c9021210e44dc8448ad1099a07741ca844d008e0ab46e248d5841606843ff878900ce1bfc38290f30ea2072c46f8171210e3eea463c967143a0bc447083108cb7144c28e89d689a3134436d92670709134605b80230f3201546ee86db0da619d4343868f109a205442287eb0f120db432d906d0a2213442ae855f01ae064c50a88d5132e253446389890416444c08488ca91ab198494a90889197015c747806102e2459232dc0bb017218bc32344d18d12015434788450f120e0c0c984d10276136c2fd8983119623ec84444d180ae01540808137226e3de47388ffb061a25321cbc6db0d0e0cf41b08fef0da60d8419e86db017602e40548385076e093c3234357861e28bc9ac8357072e19d4343868f108a1e2429b86db0a6a19842688a1d11aa265c32d86a5211227ec0fa851b11b324fc5ef48d58d0e25c433188d91e4614a445989fb1187041c46f44d18cea1a3c425881d108a132429b86db0a6a134428d851d11aa14d4461865b139d134633a868f109620744228789099214dc36d81af0a6a198426888d51186196c4c486a521122f7c4ddc1f5127f18942d348c383261e2433188c3137e27cc89b84db020212fa46ac1930cc602dc01192c511aa059c4df89f311bb14c408b92fe91ab1b6c1b086d30c661a1c33a88d90a52235491785e90b792366331886ba3ea141a268c7eb2226041c46c84d090cb21947ff8f2310d513463318967110214ac79183450d76253431284d091b3064c3ce836d0cc6016402b8e2911b2082c7058f6a91b30404255836d00aa21c446e852b1e4604ec28488c71c16050c1868588872f1b6c3438a2f0cea198c4b082f10d1e211442588430f121fac40e8793127e27b428d819312c2284c0d7853511b248a42f4831106921b4c31985bd0b72114c32c839709660f1c8348fba927f064c4dd84db16a612fa461c98f0a6e264a2c4c2f3064913463528bde898b136c7b34357861e4d6433a868706ae258450982f111b248a42f4921506290d5e36d86870a6a0c3c51793590cde19d429f85370a7a13144b88a1d05e23f9c6fa884510860d243c487930da60c541ab8491118627ea1abc36d06ae1fd40c980bb017213440ee86ed072e0f243e285890bfa191a1abc2b30d4a0c041ab822703aa49c43d444c5945e14fc9ac830f0cde0db433a84c50d1e210c3c987f509a20ef44bb82f1062a37d42d9820b041e2ebc3528d9d06ae00ec3d4912300c9249636d86630cae0bcc4a6833d1e46220428f8bdf0c4a1aec294928312b5247605d80b90c16191a262ca2f0a6e1a1c29a805900ae015424884c51c9a2474461922e923b016402a80571c9a259c470c20b11b9230e36d865b8cc602ec01385290a0e142490b934e861f24d447093590a6a1b6c33a868f1096210c40e8793123a4d8448c8687127e19d418a830f0cb60d243698633118616e248ec6750d0e24fc48c853509923b5434788430f26212c40e892506920d8448e894185ea) (q (ReplayFast.packedGroup 6 0x1d48b2518180ee01d48ef5165867a0ce242fc85f23860de24cfc917148208f44cf4ed58d0e164c76a513f806600c417e4ee58b163b92870c6a10c4e149441450dd8d0e4c3a7f9c33f1fe60a7284dc58d0062093c17d8de902f241cc2328163083d4216318926ca0d3093c19f80cb202f0a7c06d808c9ff7147c4144fbb8cf6480c96a447388e61c227c4d1c504b1284e06e8a129ef347140324f6f81a63492775c67b1dd53d26179823d064d3c7e31785930c392dc633f8b709af744fc6bd4f118b2618f430e4efb8696408c1b8823725993ba61a3830a9dcb260c2f14ee3874213fc21342698c6609a276ac63d0bb920e60a388389d770b1c6d44eb58c62168a749cb4521393a3e31e92d88bbf1a1c31e85de9283082c4a04e839d0608a41138f1e9d073c441168f489cf30344152871c9ce31ad435b81969cbf00cc0158025003a0d0499342d793c208b416b4e4d8a521aea03fc6790a6e4212020c1770082032403f862b21613916293852f02cd38fe1c784151d260ec2705c04f23b91416282833a9bff18bc1278339066a19a407d91210c4137d63c182d881e703bc07985089be314c42604ded82ee05c46ba4de788aa405a6efc64708d61b426eec2c504b9367633f820b26611bf6811834b0df9364e36d92cb0da135fe6bf817502e2364a6bfcd7f02ee39e26b8cd9d1ac526366b88d56923f247c4c64dc59ad237b40b98dfe9b3b37e40b98de69ae3377c0b98df090f321e406149e1807a2782690c23300cd343e01e80609a0f15fc06f857908ba121a663c03900fd32760748128975f0d140cb4b09a3f6095251ec1a126b928768fd903c85af460416b4a1388b2121a4fdc2a921b92786116805e939700e403049bf815602fc24349bb8dc214b426b8579027612f40dd89fe935314b44d449b785ea0c924d5c1b702c926a626b857e934b01bc0368d7693470a9416e499d83aa084a4ccc6dd0afd265e2c585f30b45260e0f582c121d52476230839b07b9004e70883c9001b003400990ca8f9f18b43e741cf839e24724bfc5270a9214224b9c2c9044125c608385232535255629b8f6e8df31be47f349518ce62eba49fc44508f524960808ee29243199c284850d07462c4248ec311062a06b4094481b88c6107a2dbc81b0b6d23fe20e850691f70bd428f8e3b06961d0488d832491e31b7426f869a91cb426c27948e18a6a2c241b948d9993a331a46ac4ed1d15232e58788c78c4e2bda128c251048e053a45dd0bb043d229e01d80e702e2033c0a891db00c1222e03b82c1018509662268395078d07ce12c825503e6186a43dc0f5224121be0d791f090cb15ac82747ef81ba1164046801f083d1f3e2c6861c8b6714a475d456389ca4142268c20b0b790f163f587ce877f44dc90e9112874b0d243f7439781a2018a106c631113d07762c98de8838719ac19b41938a364a6a025c1dd0326158c47292af1296222c1cb88e50cc619d451784d10d0e28f44e5897d05e20efc50384910a360f0c1e283df10de198402b886524b6070c0e4887b0f2a1fdc408855d114e0834267812300950836472897d10de19d43328a2f26620c444d08349069e0d044488817066e289c37f81431a4a0e92025c2f1041e08342d990e10cbe28cc0258f88912319943318890914f199433186a30d4a289c4d0889182be3c8c1a08e3e90f70bc402a878925aa0c0c0808139027626ec41486a30d4a289c4d0852b02be0d0475a48658922146c178920f1022204c40c87890fd61fe43dc92d5060641f4267849b06ea0dcc025830d1a0e20dc11680d110f50efe4728a2f00ae015426d83571576496c722855f1db6343c26383bf10210e5e0c9856311ca07744e5866310ca064c2b188e5129625f417881dd111619d402a8a07092213343fb8789072e0c0a445c1930ac6239450c45638326158c3418a188ac71a0c0c981dd0d0e28f4331831b0ac521ee2c3933490e348b496a4865945e016426d835724b63bea2b1c97d145e14dc5138535017202dc02c805700aa219472f8f4f061a158c1b58f2324b63ba2432c05700aa13244788e4a89a31a0c4db419383ba064c49084d10a6a28bc33a86610cc621944d48951134649040fa82f11b3a040443884c5134921c628d810711163c8c4bf86a511b1219651789ab0a6e26a20c9c4d1145e19d433089450d1e21143c481930d4614dc28992c112c2189432dd29525a9064e0c989450cea1a240ee896705e2367408088ca832707740c985290a561a240118017023a232a0c9ca2f09a2251433a81dd0cc614d4284814310ca06940e481c703260bc446a8d9c832728bc33185350cea1a3c42287430f3a196c3c481930cde258429e8955110221ec7918871129a256c45386a505e61624844834d1cc6124408281090f8e075c41b85850dd121964bb84d1145e2514432851f0a3619d4347884f0f720dcc42287ff032614d43328663069622ec46388e111223c8c4c148e1928a19d43318870918f231c44d48bb91423c8c4c7487b8d0e25c2432c675145e1a3c42787b906ea213440a856501b20dcc15481b10892198c29a88450e861e7432d88170dfe14240a1819310ca22ec71d923900820182432c6750d1e213c3dc83730a6a198c79189770696267232dce3d10c9158e02c80551cb613247e644d1945e19d4347884d102a196c9298a151086) (ReplayFast.packedGroup 6 0x484373431783d635640f18d550056009494a85d9062e47c46b152958066245c94a8d62a68b07ac6ac81e31aaa00cc0158025056235bc9318d311ad613246b193358bb2245a931c2b11ade0a946ad831724c54cc60dc812ea61f260c6ac530b88c635aa97fc445071e1052975c009024d4b361f78d60a4db16ac1608d590576356c1648d6f0546468c8fc4f278582356403782bb1ab60b246b782a301b2112c38f42938012002c149412d842e4364096499d844e2672563c29704c208b456343178bb2358c2e48d6d018a00f41f4823100c61bfc38383170f0a356c673c2a504c20b6218bc0df1ace0c5c223844b1ac617646b743179aa6037c6b380c5015600f42d5806f24da358c18b8f27055e0ac46af8d6f0ba2175c6738d4f252b132493ec6cb1ad5339e09780f719cd3c9e86b8f27102d49b606f8d67007a17346b683f123be16ac37f870721ca20849368d570b9a35b411883f10bdd49b60eb82ad044e084a931c0df1ace49b406280df1ace354c9318d57015a4a546b1927d04394a566a981a100de037c6b380c507ce000c2648d0f1ad61bfc891881724160ac492d8d5ea4fb00cc05783dca4db11142238d65123a358a931c06f03420ab411390d724aa11242258d5f1ad6496e3658d6ea3cf0a9413082d723ce4562923c4c923f948fe1ef80c51ace0fdc6908d6ca45f43046aa522d84fe0b92914c3e71ace15ac6b4521782de059290ac1a30552205a905c06f055e1f1a8ddc2a7055a356c8dd8d58a1a7434c03351b988e23ada6c6c1af035636328a5cd5b045a0364155822305b241ce1308d58843307ac0f1833f053e18bc35a81ed20e60a5c6ac82190b5600cc017802b00ae066c0b384e92296359c06f91cd258621e46b58d6508be04bc6b78d4f0c0213248dc514b83da07ac839802f067e078c14f86b50336059c6a9825f1ab20c740e9844701ae452c6b782b12415452e19f81eb03c60a5c6aa85ab03da07bc8a585d71ada14146b28231007a3762907c3771ab9482e0379159221e45ac0d091fd825e353a8f8cd3125d5477e0698062a353036423e473b84c21cea8cecf051aae466e0f18dc50b56087a6e2c3e71b89465e85f8d54a2f3439c6a85161815e0b0c8cd509780de49f27cfcd591ef73fe46a84f27833e36366c68d4e9e0b036415a82291d5f0f9c6f34e838b5e0a9c31a48ad854e432c89c88ad0efe074c0ed880d1aaa097c6ac863707763fd481e85fd065a4c2a48fc5af123e0296000800b014938e603884450e2d38b68d48d4e9b8b111c6e2882b221638861e4838d1ac1371615584470c71369e6c88d4e903f08b46aa43e584660aac2d6844707ca20ac31c43e58b5a0f9440f85ee9b43357409a8d689b23354c0cf8d8da1ea35422e2cf3b0b1116fe2e285be983b0d1c043819a94834d7c7f89350944b1a8451244ef867e13ba51dc52b1b4d289635186a5183927268bc8e20936b26d471684311acd26d621b84291ac9091618f82448eaf034c757893e8e531ca43ab499fa32e21224cdc0c722c12636026811c8fa710a449f86010fc21f4c20a493f885224fa48fc2b504561c5a48bc46907b9244e22b90d6917f00441e3488f911e3c9c1138f58911f08ac1188f08910b138c34d44efa0e606d419a43fd81f60592174cf071d0500864cf86a3004219bc90382e907fa47f44f48517140a29042498411110a266c27788be910b245c502807900e600a400c888f1292047445f807d1109223e1a0920b029d0ff65128631113e008447785e914750ba61fe82e9136a244c903899f0166006401589c926aa22fc4cd888f23860ddc87582031e0e23ba447ca4113d2104448b807900e601f46de42e985d20ff62f28631144a263426d83fc85d3247c08b810100420db4903899f0d4619bc05980a700f201cc03b888f05d225244f48a41122e22fc28b841100fa20ec6da8dad211e0984183491f8bca247c512c9c91227244c010491f89b6225448f84c292cb19e44b24a178a3a1a845ef499f944a008490389e91482189c3509227140a14845ef8a169337245c4cf899b13d1340681490972045266e03c807300ee01d403e8dad1aee10440a3899a8edb1db46e2498d9f3e24f248fc6b507fb02d4053802d0912227c1ee83fc922717b447748958a5a134c261488f9e0a244c59e4021948e02d4016802107aa1794444c4e5221922160838d6490ff0cf421d4875805a0f721e0c07900ee38e21aac6650cd21772171c51f2339079e1a1833d012d02c62f283e906a9008652391f1004202c40f3887500e601d42f286830dae329c46683e91ae1079e0f380b18bca04dc8864021a3e2477c2f2822b046608c488682e3016602c41b58021016a029c43c807300ea137409b8191112a223c4448885078221fa44ac07300ea36846c88d01131a0c7c48f42e38dae17948868683045647c401080b1016a029c059887923be01cc03b8075194e04dc0c882e320e63dec6c6889485c702cc053801900560b8c1018f06a3e3008405880b5014e02cc43c91df0bca02cc05382eb11b223ba8efc5e523be234c45888b8a3bf0d848e14f07845608cc1188f069d9f12642794da180e601dc03a8e891b4205cc7674d8d9a0226340b881751b1939ee3c492d49ae339ec6b848b5a17e497244ac875116a17ac44a51c5816602c404b836a9ef719947bd51c380ee)))) (q (q (ReplayFast.packedGroup 6 0x6ec0de81b71a9e357c6a8830d21ce1e9e8338705048906a60078d6701a604a46ab81a900da00040048d51036606d46a78d5f1ebe1de20d4cd53001e359c06981291aae06a46b6822b0f4e35ac03381e18e121f9c81941a99aa6003c6b380d30352358c0948d57123e35bc2e38d6121aa0acc1568d5f1ab206f47798d6b1a4a26d42ac81e0a1ab35840078d6701a60674763c7c71c43448c692491f801e359c06981291aae067415a88538f8e448c122cd251ac106a60078d670252355c0ce8447048a353c0dc81b30376357c6a88d6b1aa60acc036855901ae1f1c38e881722161eac3ef83e708f2214c6b78e210b56358401f89b50e363bcc10581a890a7003c6b383e70252355c1228d4f1aa6035c22381b31aa201b40ce81b91abe0acc3e39123221616d4397d0f700c10c5e1f08d12848b003c6b384470252355c0ce8d5301ae0c5c2648d6b037a06dc6af8d5122860acc1868244862f003c6b38d5303df111c06b800283bf114c3978d62801f04a46ab819d001e35b40ef8d5f037206d40de8d531a9e35448a18d6b019e01b40f783171ac61cbc6ae82ff1ab635841538229007e43ba397c457089e35bc4298d64862f077c6af81b51aa201b46a980cf037a35ac0dc8d4f228604a46ab819d017a114c2648697201e38bc8338d5b055a1c146ac918303da35520f7c3df07ee35846b1803f1ebe1a5a0efc00f1ada04a46ab819d017e02ac05e82b303be353c0d981bb1aa235ac6a9806d019e07bc6ad872f123e1d2c18b491f833a473c40b8d6508ae114c6b78d6307ee214e1cd8e468e5f0db41d941ef9aa6033c0078d6d0252355c0ce80bf015608a41b781ef062f07442ab848b042b0fec6b441ef83be353c6a980cf0366354403681bb1ad604a46ab82b3033a1d2c3a8881710a6114c2d583171ac5077e0948d57061a0acc0ce80bf015602f40f7872f025635446a981b7019e21446b584751ab613246ae8d550b9e49bc6b48d63051e0fd40ef41ef8252355c18682b3033a02f439987ad219a07bc1148d5b07660db41ac41ef8252355c186819d017a495476391bd01a235546ac8d5b03db09fc2e7400f801e004e0678d52801f003c0948d57045606740f68d630b620fa400982b31abe07bc86a806683db3b8c10a8d650252355c11587a71ad6003c0f686fda2fa35820f6c0710252355c0ce80bf01561bfc382912321e647548e7875123620ab41538d5f037206d40f68d531a9e3544245914309da155c0aa86fd03a108560948d570456003c0ce875b07be358401f891f1ade08541568d590c2e4afa10ac1291aae0674877806d1aa206cc0da8214923f08ac15a891e874f47ec12e400f8252355c11580bf015607a41d38d6f01361e9c6b584531ac6003c86bc6ff00cd1e9e0948d57033a06ec0de8d4f24aa357a1d3c09b014604a46ab819d08ae35ac0dd81bd042b38b46af400fa1ca475405181291aae0e9c2d59109042608546ac81d3001e1e9c6a7830d1abe06f46b5844f1aca1d6c771c3f51ad11e9e0ce80bf017a06cc0dd8d511ad6113c6b2839b0c2e0974213831d0f4d0e9e04d81291aae06741d38d5f062e35ac0dd92551a9d0e9e0de8d6b062f113c48e8d64828b0fc40a241ef833a06e40da81bd1a9e450c1d38d6a83db06e40da91791a9d04a60f681291aa6033c0d98d510372357c0f780ab017a017c37f870722561e14875898303a6078c6ac8d551dea08fc8ca8d5a83db02f401e9196837f173410e41299a9e04a46a9414588921c6a094c1ef019e07b46b7918d03c607ac6aa8d59007a017c37f870721e61e140948d5f037e3bd40a24129833a06d418b9143025107b60f781ec8e3f11546b741ef817a08840f78d6d033a16ac2e485cd1ade358c22a8ee31a9e06e40d98d5f1aa2354c15b806d019e1c7a771c0ab017a43ac0f18d55045a356c1758d5d045a356c1bb8ee31aa505166b681451ab542ee1fa875a835306a46ac41ed817a43ac4c181e31ab2355403782b103da260c6ac82b100de02f487581e31aaa08840df90d71ada11542e68d629dc706fc6b680cf017a08842d585cd0b92358c6b784550baf34a46b04145817e02ac05e85c9076e0bac323822306860512122c06d0ddd06fe05e935f26c206fc6b780cf1abe067405f80bd227a355401e897321d6260c02f85ab0bae17640e98d590dfe448c85d8d63055e482c8958dd908a635946b58ee3036e17f41228d50a6c306fc6b780bd1ab64d661198d5f06de0aa406790bf1aaa00f416b825f04c235640f5902f0446095c6b185ab0c2e37646b241bf819e357c05e81bf1ab608cc4318783217e448c9a2c9e11aa906fe06781bf1aa206dc9a280bd26b24d7e1189196a6b335ac22b913d1aaa435c9a8c98300de35629a7c27f05cd06fe9a2819d00da06fc6b185ad08aa0fa437581efa31a08c40f18d54837f047c0a181bf00da4d1405f8633231a00cc0f781e303d635541ee82310bb6435c85d8451252a35929a2c0bd056235640f590eaa3e30ad42218638922700bc99841ed837a354c4898d6a824307ac6ac806f03c635546a79345058e13246b581bd03a616ac18b8d6f08aa47c40f68d650242359c06f8d531ab608b486b41ed815e07ac0f685950066437494ac4ff1ba63b8a8f8cd551a9e13246b581d300560094061845d08c6359c6b28121872a00f48cf86f30f8a) (q (ReplayFast.packedGroup 6 0x18ec2fe82e5067e3b2a38bc031005236846a78245061a357c00383970b560de439e800f1aba0b746ad837710b2359c06990971ab23fe46a8806d21961c5c0ea83df1aaa45841ea42dd86f20e5c2d580070062034411482dd08d20f541ef80a50e2d0b7600380d106f20e5c2d58229212e35646d08d4f048a0c346af8d6f115a0b74036836d1ef50b7606888ad05ba002c93887828e7b0af41618d5b1ab20344114909686b70de41cb82451b42353c01785cd211a260c8758d6d1ab6356416380d10466357c0d6835b23f20d2c3c289a286f309146d08d4f0e7a359c22584491ade35ac1bc8d570ef30c343b0c6cb1abd1cf601884431dc60f52399cda11a9e008c014800f0e650e5e018839707b91cce69f80df1abe46cc1868d56872f116c6b380d31b42353c22184671ad606bc00384611aca01c44294245848a119c6b58da11a9e110c0d7845b1ace034c071800708c2359403886ee848b00c41ea877920ce1c141cb8d570e66356c06886fd1ace034412246fd87ee1bf46b6437988960de46b74733805e003c3b082bb0e790e5e3bc90670e0a1ccc86683df000e0e5c3d48d5b01361d823d4c3df000e1ea41158d6d07ee09146b347a98f52018a1cbc229072e1ea600282108ef3105c6d08d4f01c6049a3b0cda11a9e001c07180310f520afc15d82bd057235bc6ab8d5f1ab206b403787610f8e034c6b383d507ee35b42d78a0f219a1ccc3bc47aba1b2283a3d4cda11a9e001c0718031004600a400780c310b203146b38d530342049c377906700da00043828d5100c203ec07e83df07e241946b644179b4246546a7435b86b6356c20b871d1aad1cf68c68d6f0bb2087238ec2bb0435105e6d08d4f035a01bc003830d0f52110c23384690e3a35ac6b787ab19e50d6e6d08d4f035a001c01884171aae0c341ad844308ce11a48fc8d6b0f5a35ba20bc73d1aa203f407d802f082e3434060821c8f5b1eb46794d0d8e7a354407d80fd082e3cda3d4cda11a9e06b40038031061a0d6e3b087a906b51d868938d0d141d1cf60718da11a9e06b439e815509d2445c8748d57061a00c41ee85ab141e1d843d58d451aa5445e23384611ad613b46b250e9800e36846a781ad21d247e44068031222e35bc79b85ab2096460e48f8d64a1d300c422190e9222f17641ee50e99ade11448258d648e7b36846a781ad00de001c018873921d2448c38e84430e7a355c88b82c91ade112c6b3918307ae0fdc6b08d431ad9460e22180310b9a35b41ea83df1a41445e2218031004600a400780c307ba17646b7844b247e0f5239ec73d0f5a45d439c912703b60c3411f821105a6445a79bc03107b91cfe6b285ab1239176e17f8d5c8ba708ac03345d1804600a400780c501a6030c22f8d668b7f097479b8256882f174c2ed866c800f0a8c01790eb000d0de60189334865317448ec400781320a8c07180310036008c0148d57056a0acc15382ad1ade357c6ad8d5923e2485c18e872306620ca46a880071d9635543658647007a089c6b586c7082e129c2138d652306476c1bc44178b560264336839f0b7e358c6b68dd913b63592003cd570566357c15a8d6f24fa355c1568d59056a35bc30b8d650bfa0acc6af92170662354418e8d530146038c01884ed06f21ce439f91230fb2105c00383951ac64d241ef8d24a42f355c1538d5b001e00a415191f10566357c01180c3055a3564017903d05c20daa8f8cd57056a35bc2328d6508d2358c1ca846b1ad60ab46ac82a71ab60acc6af809f0546038c017863f04ae097413f831d066235546a881d506f21ce401e86e8a3770ad46b7800f08be46ea8dec6c70c2b18543364ec78d9a198430d49138892034c76342b180660f7448e891707b2119c6b28d6f00e247c46ab91bd03d6356415881e31aaa35ac0698d6d046200f40a281af0362353c4898d5ea3e3074c8de87651ad941360d2904c8ecb16bc15a822b04261d943d791f0a37b0fe46b44d0387ee340a10bc02f001e47f422580d30b5600cc8ca82171aae07ac6ac806f056244e440686370bfa180495e8d64842f465406981d3056a085c0378d5903ca3554113821321ca1bfc8c14217856a112c06981d3001e1f1c89c912722ea085c1868d5d1abe0af41bb836b063a0b9412f824b22b235628cac1a11aa504b615a84c90b6a04b28c6c44b08aa11446b38d631aca01e442c5179a3ee4d128a1c0d304890ade22582b70f8d44c66ac806f0dfe205c87dcd5f21ef068c6a950d58dfe1f0c38083df05fe0fdc6af8d631ac20acc1c681ed1ab2076c92580e321aa0afc6b784550b6a0f2286ac1ed1ab20bfc6af87050ea21bfc895800f0766173c1b6825f1aa6456411f81a3063a354490b81ca83db0ae40f6439784520e5a7afc2bf226134960678060933f363422a82b100de34944cf85b506b1267e03782b108aa034c39087cd102e1bfc1f3899e9a4b034c39087cd102e1bfc1f385ab133d1f2e223846301d635948cf87cb101a260c6ac82b1123f180431d477f9ab2074c120c2b1048103ae2d580eb06b33e4c6ab40eb8b56111c069800f0b6a35bc23582bf0c8e1b2c2fe8d5f035246dc0618d5900ea076c0758d5083530acc02a8d4f035a0c348da836d06b21ea43d590fb25d61c72094c06f04c21dfa007c129001e359c1f68d608253003c6b380d30252355c0d484491ad6) (ReplayFast.packedGroup 6 0x448c03341df9a9e06b471641638b1a169a071c03d055603446f380631aae1bfc02b912b001e0aac8808de71ab2222c6ab400d801a058c6ad8d6d1aba077c6ab8229054e034410385ab0b8e358c6b480e31dde0f8c6b040e381c635ac014821a840f35b46ae85d51ad1077e0568e66801b117c6b6800f040e058c6ad82a71ada077c6ae8d5301a2117c6b483fb0d32122c2fd856b0b56171c6b58d6301c6069400682458992086e09a8d4e83bf117c00781df0452355a103cd5703bf0b242e489c282c735b422f80df02c6121c2e48d570b560f7c6b0803f1aba0bfc6a98d5f019e349415986ff21aa43944ce8d5482c70afc06f8d6d08be003c68d89c31aae357493782ff1aa6357c17381a3056618bc24383df1ac2033c01f806121aa355414f8227236e0154716415593063564895860102aa4404917415588a218043e88d5b1f2616ac31b414987d243f2096c1a5239d047e6b0803f07ee35b401083df08b6016400780c310b203146ad92bf00c617f437f87d11d05038e2298d6307ee077a04dc0291ad6114c6b1844f1aca0e6c2218149023e04ea015c0df1ebd00a66a9802901c6356c1d9809b0146015c6ab80b90152110c18684751aaa0b9c145828f0ade1222014c019001e00a415f91cc8033001c0158019005a01e40108d651ada11346b185c707ee3962071c05701c6355a014cd531ab6038c6ab86cb1abe0dbc014809b01464d6485f8d6d1aaa172416b822320e5038e428876080530b241658d5710a2357a003c031048a358c0968d51000e110c229844d1ad63594281841e800f086c6ab81551ad609146b1800f1ad2001c06980d10052359c6ad80c10ad61ccc15f82b90aaa35bc6ac85b5141e495c14940079b42353c8ca821b1aae09146b180e31abe001c15e82c30596356c6ac8d6f00de076c2da82291f35001e0038163084e35ba003c21b1aae0de46ae80e31abe09146b181551ad604b46a88007001e45ac88783970ae6081c1148d5b06ee3fe41b58d59063a456412f82e48ae7086c6ab812d1aa2001c0179097219635640ea83311fea3fe46aa919104be0db48628d5a872f16d492d4379872e15cc6b7816306f1038e6d08d4f0436355c00380e3061a0e5c2b98d6f02c61bba2b9cda11a9e001c07186ef084f09146b1821b1aae16d431981551ad604b46a8803100de01c451c8d591aca118c28184270c324a9a1cbc21b1aae05546b5812d1aa209146b1803101820de403780711ab235941628503084e35bc30c85b5254e28e21bccda106f2353a10dc21b0b860aec6ad80d11b42353c1638d5f035a49b2149c12d1aa209146b184e90a0621846b24029804600a400780c501a6030c22e8d6682ab05546ab871d1ab603446d08d4f035e00bc10f926d21d505566d08d4f02aa0c342e88d5e82ab05546ad82451ac60e5c6b785b50ae636846a781af0992001c07187170526447a2e8cd5302aa356c1228d63025a35446d08d4f000e038c6ae83771ff2356403780cf035e132487c4573848a358c6d08d4f01c60ae415e8d591abe0c343d5886e8767176c6af439782aa356c6d08d4f035e09146b184c9000e038c15f85d121f2058e0968d51006200bc03780711ab2058c6b242dd8b6a08a4006415581a236846a781af048a358c264812d1aa2001c018802f045200342da8d6f02aa01bc0388d591aca0b140b1c4650c2e09740b1842682ab36846a78007035e09146b184c901c643e2006ce11001a0f32096c2451ac636846a7800700da0b746ad80d1025a35ac2298e2e825b05546af812d24b5055616e81551ab50b760968d6f05ba355c6d08d4f034e01b41228d63000e038c0118029001e0afc2e883970186037c6b384471c5e1bbc3bc8d6a872f04b46b78da11a9e069c03682451ac6001c221846508d6117c3908d651ad6359c3e6839509920f9c1e3415585ba355c6d08d4f10a2354a096c2dd1aae36846a781a7048a358c00385b508aa0ecc0968d5b01a20e5c186873d1abd04b61d980c1048a358c16e8d571b42353c0d380e3001e0ae415e8d591abe076c18f830d025a44a41cb8d6b1ad21d7406990e31ace15cc0aa43b3848a358c16e8d570b6a36846a780e3004600a400783b3018a034c06887170186359c6ad830d08ba11646af8d5d1ad635941bb915110bd0ece1228d6308aa0b746ab8da11a9e069c0368007227243341d98d5b045227e431dc00521dd0ece6d08d4f05ba355c1cb8d5d061a357c1228d6308aa069c003806d0e421f3489c880d22d6438c2da80e30062003c1bb836b063a18ec0aa85fd09d20bac1d980af1ace109c3c1d19f1ac90e5e12283971ac51c5e1228d631b42353c07180230052003c06280d30186359c22e84591ad6371c6b242dd85ba170e017821e86b711742b5855485bb00bc87685ab1abe0b746b685c30b920d6a1cbc4551b42353c03681a706f3038c00386ee86b709146b18d6f08aa36846a781a700da001c0718031005e1c746ad80d121d6260c8b5913901823564871880d063e05542748dd3084e460a16ecda1048a050c2f282dd0592086a16ed20d06aa177433380fe848b36846a791951b42353c122835b1aae35741868d5f06f20e5c2d580070062006c0118029001e1cf416e8d5b10b20ddc6b3836b01a61a1c39187170456089c6b68d550b82171c3368d6f01fa35440369139101a))) (q (ReplayFast.packedGroup 6 0x3634037913922ea0e5a0eac1d5044e11d20eac1a91ace034c6ad80eb00b2014c0078219236e07b4221846708c211a46aa8d6b1aca35bc0ea80711e260ad48668241219508660d48d6701a6356c075805900a6004c6b6800f1ab201bc1569109224e433411c82190186110c23391391ad609066c88a2d1a9d08666ac807911ce08646b242399ab201bc06982bf057a35bc6af90fb056d08662e085c70c4635bc30088e883db109c6ad4065807e01920d4cd5b002635b48b780eb80a6004c6b181ed035200346b784871ac20e346b0803f07be11541e487cd0e1203aa0d4c1ed1ac6014c0078d670352359411c8d5900ee46dc8d98d57043201546a791950de60acc1ac42399ac6014c6b381a91aca09041478d57055a08e46d386f2851f07b40078057057621e2120c1a91aca358c6b382412292355a120c053233e1f1488781db055a1bcc8e58d6f21f6090415e917a8353358c6b3844701a607b4003800f00f246cc6ab81a90432356417591cb057a35bc6af90fb2416449c894823f861a47f210cc00f236a46da0d4c1ed001e01e48d98d571ac6111c0698053043235bc15f80c3004a01546a782391ab2185c12e83610352357a11cc44701a635741bb8d5f21f60c349059127141d086622383e701a6014c15a823f044e35546ae83771aa6357c0d184271ab244c4905910b0e5d07b66b180c103da0bac8d6844300a6004c10c8d571aa6033c1478d6705ae35bc2358465047235ac6b2910b00e246c41acd20f1abd0b5e15a823f044e35546ae827f06ee356487d899f0de60de2147cd53019e110c06080bb016a001c007800d239a11648dd8d6f1ad635940d280710f8e442c92391e0847f034c7574239801a11943c18d66843346b435c86b5130644f414f41ed9ac603040f682e708860304003800f04be08e435b82eb05060a3c6ac8d5500de075c1138d571aba0ddc6a9819b1abe033c0d182af22723e4c8469175043208fc16b423981820f1a0f6c0531ac607b46b38359076e472c2328d65233e1f343848149007a3554147823886b3110c6b1805303da359c06983e70dca37540608d6f13f2355c1ac8d6508c635ac4cf8d591b820f1e1758239847235721acc4431ac6014c0f68d6707ce034c6ea86e51ade27e46ab84090f9611b20f6c01300a6110c06080bb016a003c00691cd08b235bc1738d6b1aca07b4158c03f1ac107b612f83591aae0ac46aa81ed1ab2180441f42b19e261d4c1584359872a0d641e687c5221e42344c1877e86b3001c00792468563097c0ea81fc82930f9c8ef406587da1d5a029c0651aae004c6b68053239635bc2da8d630562014c9228053239635bc0328d570b6a358c2d581491f1635946ac8d61042f18042378451007e0fb44da8e3e829301946ab80131ada014c8e58d6f056a0fdc6b38d610292003c02c91b71ab216ac48e8d670896034c6b289b5071e180420a8e210fa9052623384611ad63594038824480a701946ab85ab002635b402983b705ce35bc06082a3057a0ae42da8d591ac6358401f814907ae3e2c1c58d65042e0ac68b78d66842f114406983ed0fa505260098d6d07be0fdc6b380d3089644c4075cd251aa5014e0328d570b56004c00782df042e359c0a480eb1ac601640298d5900de0ab41228d6b08ce21d406142459ac23634489405380b2001c007827f236e014c1e782b120bd03ae0a4801300ca355c16f82171ace03ac6b58d67088e0ed41ef80d304be0a6c6aa827f1ac20ffc6ac838d00de483c6af91b12216357412283c68293004c0328d5705be085c6b385ab1ada17ec0a48d6301d6483c958429b844e075401e91df03fa1d643834149802635b42d585fb001e05242338b3508d235ba0a4c0590292030a10bc5ab1ada003c0068d6f0b6a358c22d885907ee052601683d680cb16ac7c94013802616ac1ac80130042003c2d785b11ade358c15f829a802735740328013017245c2009c0571aae08ac02a80131abe0acc0ef406580ca08ac11885731aad01962e18d6f001e01942e98d5680cb17542e18d6f0042003c8d982171ac60fa41e58d6708b235941ca81490f9a1c2489e8d55007a01921e5c0d3079615ca10bc2bb0042001c007885907a6359c2ed8037042e417a2edc2bb0042003c42c8d6707e2477c38388210bdd17562ea835887970fa401e8443000e003c6ec80631aca1bfc23187c31ad6491c1e545d58b8635bc00785d38ba646dc6ac80132212439437f92cd00cd174e15a8021001e030422180130ba2358c42c846708c2359c6b58d6507e238e43b281ab0362076c6a88d5f1ab20cc48c881d51aa917461f48eee8b87008400782bf0186003c010802b1ace11946b284691ac6467c3e6870907e2034c2e98d5700c200f42b9d13d1aa90fae01a839b1ac235941f5893e88eb356c6aa842785724d3a1d9c2ab0f8d0e5e173825f04810de69858d6485af05946a842939ac6355c15380d30886001c0078f051ade11942358d651ad601c41ca83e71b1a1f1c8859247078d04a66b7846b1ad6034c22181e303d635546ac82a51b1a04a2117cd5b01a211a42308d6f1aca08740f181eb1aaa3564117915c837f0ac40df428b81a60b1c16082c91abe35646b781ad00de0ada10dcd690436090c6b0891d07f200fc6b28d6d1f26356c119875684370f7c1f88d6d0b9a090a103c22901a2) (q (ReplayFast.packedGroup 6 0x3141148d5b1aba037c1bb8d671aa60684429801380de01b47cf40099b42353c00680c51abe06b40098d5b01be359c01b8d57061a002201bc0131ab6357c016c00d1b42353c06f8d67035a03144c18d592416448c8a14013802608b4114802d1aaa078c6ab4013801a03146d08d4f1abe06b400992551aad004e0098019807a35540f1800d015a43aa009cda11a9e357c0d6800d018a43bc6af8da11a9e0034056806f0002002c6ac80131aaa079401680190dfe439401b90bf1aad00de1868210805b0034056822921d6355a00cc00d018a017a009cda11a9e357c11693511aae0c34462400990a6003406f8d671b42353c06280090f4e049a006c0371ac6006400684671b1a35aa006c0371ac6004c0168d57045200646d08d4f035a357c0078059228a356415380d1001a1bfc38390e50f0a442416c873b0b56097c6aa90bd07b900360068d67002600b46ab822900a6358200cc00d1ace006401b8d63002600b46ab82a7045203446b0803f07da1c6c05280710e7d014e01f83ed23bd003600c80371ac60164009802d1aae0a9c068800f08b6014c006802101860b146ac806f00c6038c3e3406380a600dc6b1805908b6003c006802101860b2c87d4053806e358c22d84871ade00dc6b18019002600b46ab82a707be0fdc1038d6d105616bc31c4019806e358c02c8013005a355c153822901a2003c2218da103be357c8a28d5900a6359c00c80631ade11446b08d65007e3e2c02f83f70dfe35b487285af2211014e0298d6b002600b46ab82a701a208a46d081df1abe00dc6b18059089611146b78d6500f234c2031c00f006e358c02c80191ade11446b28443002600b46ab82a701a208a46d081df1abe45146ac85ab22121d6c87286ff0df900660298d6b002600b46ab82a701a208a46d081df1abe00dc6b18059003234c2029c013005a355c15380d1045236840ef8d5f006e358c02c800f0892115c2278d671ade359416590fe806f105c003800f025e00dc6b38013005a355c153822901a2353c02985ab00c635bc00685d108a600a60148d6a80c7004c0168d571a9e00dc6b382a7045203446f3845505ba0f7c2648d6910ca35aa029c013005a355c153822901a2014c6b785b508aa28e431d90ca80a700dc6b38013005a355c153822901a200342d883e921e235947798d5921a6442201bc3b5002600b46ab82a7045203440078f0505260f9c2238d6f006e356403b82c5018601546a7805310ce430a029c1ad00c6357a01bc02d1aae004c7828d6f076a0a4c01b8d5f0596014c0318d4f0f4a01d46a881ab24f9018e0d7927c80a700b46ab806f088e0f9c00982a7045203448614037805a355c037844707ce004c153822901a243dc861402d8026034401682c9058235bc6ac80531ace00dc6b183e701d646746aa4037806e014c6b3802d058235641648d6f00c617346b08f8b042e3592031c0370026014c6b38d6d04660fc45774037805a0b246b7801300a6359c22582c11ab201bc1638d5f054602cc02b80d1000e003c1ef80eb1aaa078c031919b1ac604a46b680371ad6086c2d5812f1a9e06b47934037800e06c40a28817006e1f7c1f54063802600b415182c11ab2014c6b3806f046635b409480631ac504a62e68245043635aa031cd6100263574068802d058235641ef80eb1aaa014c6b383b5071a0ffc7c385ab109204d4885828b1a9d014e016801300a6018c11982151ad9018e1638d5f01a20f7c6b0803f00c61c1c3c288631aa503ae01e822d00c61c1c3c28ce681c7448c07140538026014c6b682331ac20fbc57740e39a863582029c053218e358a029cd6107c6014c01682c11ab2004c1668f87158e3552029c02d059235bc1608d5900de0b1c6af82a3002635841c685ab08aa03446ae8d6107c60f246b4910b026a1f1c0d68d4e805b015c009800f00a6359c87f8d65005a358c0a480e2805b014c6b38057001e116c061802d004235b42e683f702a5038e0298d6700ae004c00780eb1ad6117444580c31ab200840068d6f0c0204a41ef80e31aaa47dc1e088e8825311742459229119903ae0298d67002603ac1f4800d1ade36341558395089a01c40688007001e1f1c8858129248e0f32094c2ab01a2383437f85ab22f103ae226807100a6359c02b801301a203ac0068d6f055604a4375871b0b5600f48fb8d54825306c46af815521ad03ae009800f0042030c22f8d6f0b5a0aac6c690f080a7015c00982cd001e014c6b680210466030c075822f1ac60f94094821c81d735b41f88013046603ac6b183d115dd03ae2d583f1002603441f28d6f08ca35948cf87cd0e123482029c01300a6358c07585ab0b9237146b74149845a465a075c0531ac6004c166800f23ee355401e822d02921c1c3c2914b043a04a44e140538b9a06fa009cd5b002635b407580531aae17347c940538352359c6ad80eb00b2003c0ed8053089611146b78d65057e01e4061405383b635746ad80eb00b2003c0298d6f057e472c06188d306ee470a029cd5b00a607546ac82ad0352359c06981ed00de1f1c8938a0f03b603ac02c8007001e08646b2807901860af411f8d5e8433356c02981d51ab20ab40d48d6701a607b403787210f5e247a0f6cd5d1ab6350487d41db83aa35640ed82ad0352359c0698d5b01d60304221846708c211a46b58d651ade) (ReplayFast.packedGroup 6 0x1e6c37847598cf649ea37ac2a90086440c37a47578a6a494a3a9c63d1a711cfe33b85e90d151cf62fa925c8e7732ec3138c828e670d1c54a47318b062dc209ec31b02791cbe03982968aeb1ae4359845b0ae91c963138b908e3f00c400f811c80bf051c083805e8e3b0fdc2d0471b828e2e8c89b471991ca26da38bcb6314e2041c5dc4711818e33da37eca2b1fbd1bce28e852515711bc61a589b680bf424402f46eb8dd62eca377ca81020e2dea375ca7f020e304a159d24d0e890abe15982af1e711b9667491d7158119c61528d2a8ca7276c2834649a43a0c1231dc665074f19ac1d3463981ee4cc205ac05909b60f549a48467016a0074332923b0c721b5205ac05909b60f5405a811109b60f5423383d9269219ac4bd86b1098118e605f80c1016a1c8c1b541118222046401a42ad8b260ab231bc19f114d18d619f8dfe8c4701bc73c461988962f2a302c34524210f5e05e83d68bdf148c77045df8a3e38ea2edc22923810c7e26d831e82f71b840bd45d98dc23f022ebc4810af90c5e22383168bab037c37845d38b26177a2e8c0c71395170e22c8f98842b1b6410a45958a523bda2b9c06b134905b60d9816c85b7035416d44eb8d4a13aa2a5c52d1f21150e1b392ee875f19c41d744d18ce24ab225bc6711465126e3518648892f0d0485544758686484a236c6730ca5110e3378eb2882f148c95a43eb8d0a4a021f2c67317390f5e1b18b1887a7146c30243d1867a125a0b0c55302c10f3e29592dc81c7140c07141a7834e32721e6c263198d0f2e16286171ca90f262a188090e950f1e91a8fda858f0b1c11043c190ae478c40281df09e10c2e2f5830a876f0b3400643b38cfe25021cbc677260d0de689d8fe686b3124433c851b0d1e4c044228843109a1fac3fa88151f8a41f4267849b0aba01240d0810b01ae1c9c392431f823212fa185c681077a134216ec52d09aa03b64ff80ed09790b6628c81470f790b5e297857e841f04045cd41af8a422d420bdc52d259104ae08384b680bf041c291817a8023031c01c805f0dfe43cc3e1806b035e114c34b84c921de0044095820f07990b062a982c10a16141c0da86630da90aee15d82c18d6a1ac476342bb8a16141c39686630cce4d8c36a8ff90c450ac62a8863f247509f603e8525207209f2156c63d1a72188c3178fae854f164c2ca825c852718ac7fd428f80de44ba145ce051b35091679c831f1e950906341869e847f19c47854239a15e0c420b1c62d02c508ce35282f5106d08be223847a84571474623421b87f6120a10cc1a10399085e2e48972842b1a1c2a686430d99084e09883d484230b1c70a42078dc226e20f6c6870da107ae7b986d083bf10a4217913283b7113c8b141d5832e01340ca41bf80a2013c0cc41ad867e093c84d874d257506ae0778166835301348f4408d809a02320aac13107b105269ad8c8e828b152c51d40c9819208b41138ed081933b241148ec4808b011406481730e220542094c3311b55049e3529306824318bc127833f053d047e339904881d70d1c0ca40e3836e20ba068ccdd0c3902963398e6c81430d1419e8164813709d438c830080c718c42d34053a0ba4ce201bc62d1c4900b6317824f0c4100a606e808a80330d0418540138d4619c4635400f81aa0eca006c3450709001e06b8730800b036c14091a08007000c6ab8da11a9e00140068007227a3554931930e800f000c6ab8005014600340628d5b054a001c6ac8d63044616ac2eb40039aba368400282b31abe0a9c6ad83770006002618d86990275000e6a9800d000a0a9c6ad82b31abe0ddc00182b51ade02a48dd8d671ada0fc436586c1063635ac3638ca7110a15645764003800a000c6ab82a705660ab41138d5b1abe35646aa8d5d06ee48b2001c0050146000c6af82a9005a356a001c0050146000a003c005054a35641558d6f054e40bc6ab4005800a00a46ad8229000e355a002c0050052003407080091aca354c00c8d631b42353c056800f1aae1d6c08f809b1add00266d08d4f08a2113c004400f801a02b48cb80291ab6003406280ad001e278437f870722561e1401b8d591dea004c6af40378e0e1e1437f87d10052356c00280191ac600340628223205e16ac6b782d904be39ac2fe8634800f00a46ad8005000e207a014c0050032358c0508da11a9e003406280af015a003c06f918d1ace35bc2248445005235ac6b28d5707361b2c6af925504561dac6b640298032358c224844b1ad635bc2ec821a803336846a7844708aa114c6b38009805235ba003c1e3001a02b410e80071ab608cc6b68de10b921c7c6b14007801a02b400780df231a359c6b784470bb2358a002c009000a355c00380039b42353c00680c5015a43ac11090c11aaa08b41188d5b1ada037c2e68d671aa6358c0908002800f36846a79195000d004e0eb91e6800f00240028d57000e0034062801921dd001e0068007001e01bc038806d1ab235946a881eb0662469c7fa879909fa3072002c037001a03140298d5b00260db40028eff0e0d001601b800d018a017c20b80010009004e0048da11a9e004c8ca800580a6356c01b8da11a9e003406280af102e1f1c877900f0dfe449c002806704260f7c1de85ab07b6358a029c037001235741bb80131b42353c0068d530342031415890ee806f00246d08d4f001a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x281c51380250f0e1e3c84c87f1102a009c08089eb0276293c46785371f8d009e50384930a2212ca012ca330046100c02580bb016e009c89b80251341009e0118a3312fa281c461802710221fdc5138493080628bc1ef836d00aa0404084813b149e1a0429b8955147a133a013c023002e27ac51386a3140e100c9578511145e01543f587ff004e040409d8a4f119e408429b81de804f1fac2018a2f22262862011c403002e1ac49578023020500962aa93628047012c51980270046009429a86d126c612a44b0834905fa1a3c33688450b02047435180d305e613aa08ec96713e6282c4c984910465040e5108a33002e100c29980a900961ae435886b5017602dc02b80270046009435185550952258436893630d1e0d241bb82fd108a28b466f866d0f3a04dc2c087c5051a034c1798323265a2022069c989129a263c24889508153005c2018a2f015228cc05b80551e6204e48f284db02022e6a05cc491020e4b7a054ca7f09b628cc4b0868f108a1fac02a8a4302724794295810113ae24bc6be8988811707d44bb9241128901664f6893525a2228200bc403002e00f626d80bb015201646c34017880600f451783df146602dc05480570046005c5ce811d026e012c36d8a15179602e41a180a106f6022c4f280c91e0e21dc54740b994661b6c50a80b90152015c0698ba31e0d034e2018a2f007a2e7408e81371466012c36d8a1517960f7c4098a8f0a3e034c50c89ed25a224d2069c0d3140e25f44a5810724fd034e34888450f12034c4ad892f267248c448140d38d22210c3fa87931096207442287eb0a3e19e495981c101a6124496886f9222613344348919007e0e347b78103088e1bfc8918d290dc6082c2c382f706220adc5b84a8f94660db4460889b114219e43488491151e211442187eb0fea444c267803b1479204e40988c11136228433c851b2105204e28f855d1022204c3f588470d22281c50c928312952f2e51986db07be0db405b8057004614d49b186d102ca0ddc4f280c905d200ec2ac81a507f64d747868171044e3a1a5d1d23105cd2e7601e8a4380aa008c00b9242823b00f402a8023002e047243bc17702e237b41148d78807b28cc36d8a1510ee0d1401e8137246228cc1a2828d033500f6519834502de0f7c05c80a9007a1aec1a4924f0709285600b8025142a080a01eca3306da015c02a8a431e1e394476d803d1479290e11382291e560ddc78e48779466100c36d8345145e01546e791e502720d240808b9b0d7628cc1a283890c4a499c317829110ee065c0a18a431e02256a5cdc94b140e28641df89a0948740a4422879d1e0224bc2c4898886a718bc30e420985ea08241a9831093cb015c4f28227045a381a50aca3314030d0c9184403880625da4f2c0571c0208a470149d38a5a1cd2201c4e113a604044f28a43080621143c488df1289100e33d868b0bca100a4f2c9e5108a40a452149e589c21fac4e98101140227942908fc514292d8e27d8fee93af3f7c4eb4b518a523d825a5c4e9083d2cd63188ee896330d2c78c9022946728cc4e24ac78d464c42201c05909b6100a3acc2f10eb128ce56385f914652b1e563910d14652bb61a3863119712b1e09f84e506352a663138898949f139450c4a298db228a208ec11d02751be637c852320f928ce18d813f94662a6409f89ed1fce21143c480550272040449788df12b504fe4e2805509b604fa519ca33149e252c5638a2f138a138453f4ac7958e293c49a4ac78922146c7f388450fd638a42594a4f80aa293c0808138953328cc5214a8f92c24c02527ca33138a293c53fc055027d293e527929b0a3613845174a4f9432138451791130fe61e4446f897c93af282c4eb85211f8928ce2b189c4945b015c7e54a2b8c7a4a9a507c253067527e6317824f1e6a0ce433486bb0d8237a24f0c66d06662c224b0c6790cf625822f0ce27201a40621aac6690cca19ac2f08b4b06a9276e30d8621058a2c2231dc2c30c75270e78d86991e39269631e8e92934703f40ca44d98bf2136434d86af0d623e824cfc53109852506330866309b242022d1d17f0629078e2c881e30b451bee1a589410df61cfa4cec99d02ea05cc6fe499d800605c46cc491f8322053c3cc4913a4760daa095c12b020e1922474c06b00e2360a473c4ff08c63eaa16dc44b05b5239619f8334919b0b4c5b048c580de01ac0388dac915b409c26048a7822212fa433c8670aa9222e06b904c90eb1b6497c44a7894e21d243cc52f01d521d6252803490df302462b834b184d219e36c86ce90c32a5c5518a991536134242fcabf0c4e2a8242cc44b08f9214e36c857890a3366c2d34849805a11946f4483f8a3a293a415c0ab015a15241b586d2849b18bc2cc824d0c39207e19f824f23551bce3798aa10a3e325a187c465061d203603b8ff687fb06d419783fc8b2f165c2cc8110901337cc34547d386c21f4619e83348f9b404c7c78601200d1f2e2928521151d183e333860f0a191eb63d681908f8b06440cd852b20011e6e1f1879a8f5f0b947d347ad9e2a05b23d5c06f054a1f1a3d4c0df09151e9e35a86af0afd1e6e689803f1ef10fce36d836100190f1683e83c507e51e0e1a38ac08eff084c2f1423984720dca3bcc5fb006d1dae90e8fde8ec70d2c3b18d9c8ecb1bc473b8d9c8ec306dc0b4475d8696) (ReplayFast.packedGroup 6 0x347e291852115412f865f0851717a1195632a84b09a1b18a4684c52322e533fe11e8d0099f304dc1c14cf78d4a1a8459346538cce1524329830c99e70d1c9184917922e1dc43664ccd81b602325cdc7cf02f218fc20f4a33a1462e6c2f48ccd196e28cc55e4ce795fa337e2f48cb699bb3f9c5cf4cc792ee0d0c1c24cb18e4a2eca653c04f00a2066a64ecc930bd2232a649cceb0c4e326a63fc6a12456022a57ccaf918e131f629786e12115255e318892c9267255c4998cb292af146c4ab4c7797222ecc2088ba698d7233c2588c5d8a42323a578c5272461293657885251499316e2908a4a98b317a45ad4b9b954a2e6a623c6310b412e6e57e8ad325a2294a2f3c5e715de17a463945e78bda179c5864af98bda2c2a088c11125c9034611180d0954b2a945cd851b0a3a17a45784aa595f22a9429085e919252e8e26d8ba295f332c42f48af89797071c66a4bc5a59e0a725d1c5e5187a00842d086670b22229a5cec6a112c92e6e28d851d18fd08fe083823e96e314749834b6d8036023a59fc3450a560564579c1d5011e2eba0f9c1f30c3d2a9628d852115e92a4e28b8aa49523127c3364a8fa1c22b1c5524a8d88b6084a53fc1bd01850de62898378949f126438d427d8c5609f238dc5190e35290e27086d9124a24e42bf4a338a463cb220cc5470a0e388c20c841b2585281e32286430185192624881070c9212ca4fec33f1d7d228650389fd15211f2e45087cb18b128be28a8493174a44da516c41d0c35289e370800c9443041c93d45e38bc634e250cc553256206d42d94a158a2e3172492c54f0af1123e2478924937b26f427b4a0b9bbe1b3a05bc52d016d281e28c852518b527f628b8a8c93f327e4292851f18b927e6549851d1519055e0ab897693ef33e41c149e59b562792070c0e112cd27ce4f989f7085a10a46dc49f79fa610dc6de49f39b7e3f8c2188fd493cb279436849eda38a259a4f5c54f0c8e1b4a4f2c5952001278e3cc8bae92c315342a7836312c1275e339904280ff144c03f49cf8c7a40fa4e2d13f04251dfe333866b0efd268648880c301ba34ba4c9c11709ae267a4a2c3610db64d8c59f86ce91ff19943e947698ed2059c17d9364915b1764456854f1289034e2a480d2915b14bc47f409181b6024200bc0171159203600b880c894f005c25348a7802e229a088c0170221263e00b90fe8057005c0154989802e3bf24bec0171b2525ee00b932692ef005c9894967802e4b2a24bc017092d044e00b811286bf005c1af4961802e278a391c0170e45256e00b91b6929b005c8a2494b802e34c24a2c0172399030e00b80c29273005c8184035802e00d249ac017204d24be00b902c923315242014903865637a21bcc53706f123fe36c857e91d715244bf8c7d0a15230608383be9167189c4b245e38eb6178a450c5230a422a3244dc72d0a15220629380b68ca34814328930690ef005c34382151b2521ae271899890d309746ee82c30d9d204e03d8190855b412c15647f58cc63eac4738e4e8c230d0c1c4459781ba121a2a0c33f13f10c5633486cb0c390bf61279303005904fe00b834102be2db420e9092820727dc26040938126013c0b140bba0b245a2045c13f0a821b5c18a81030176022c2cb85350a9218b41e78b85185a31846388a950d52195408382fc8b2f0c5463085410116040c36b84030d52195c32a8a95170a041c9104541827e1de4343863d1e521f3c275c75b1dc9133e2fd85a0899b005c25388ff0069100e80283cf0c22400a1bdc3411eb90c5618a8b5102050c56081831509ba3e0a1acc52909aa02da195c0170a810c8e29485490db24b2218ac101020614a424f831506560c8c1ac850c8657005c081922702020c542cb8529093e022c35b837b0a1a0cac310437b802e022c081922702020c5408c849f083a044439190dd0ef10d6600b8103244e040418a85970116127c19183590cda0ccc0bc435982060c8c2ca86c51e510c8e00b8103244e165c08c849f01161074088872304a619b419a86c70f9d0c5635486a10d4e2ecc9328c7683bb18f40ee430d8a92441a17ec4b32152494a146c1c71a11077e1b386410d9d02ee3518c6d0116479418c8c79002e02ec2a9855101160d848e1833d0db61aa435384430f220e149898bcd170a2bcc577413f8d4231d208ec31923c902ee045810301a6022c1b086db25621b4c0f691a5258a43d419e8fef044602ec2738d4b1a76347c69e8cff09920c345e241038d4631b2069d3630cc6149c43540bba3ea165205cc63d12f502de2a48852815318bc35d408b8d4a302a02cc03f019e48f202bc01720063c8c12584a680ab1a8c822404b866205a200bca33002e0c6409f403d8c9a19549044027892208fa012c1f52481005e00b88ea80471b841a28388802f27142018017004614a428880a90a56009c02592af0d621ad40128a2e804f25f44a58a07118202e450c402592c201643478845109a20540138025125e256c4e7889b248243840fa816313f9009634788450fd6124488980250961009e51980570abe14d4368837701160322012c0490d1e210c3c983df14660db44a292d111020bc444f88b3041628f418a4023880628cc517836d007a008c4a5892f123224e48148845109a1fac40a8fdf126a257c29b895502e20d62011c403002e144451780550046)) (q (ReplayFast.packedGroup 6 0x2f8e3138bda93ab18a47fd43d98e4a27521cec3d9073a12ea5ebc67321c1249636c892493db19cc99d427386c227b202bc27300ad216606c88588df719dc37d43cd818e0f325d7c463175d0b5e37082d693531b844d4404b836a012a435c52f10d50dee295837a85fb0cfc17e49418bf22502307c6b50c1d23a603688e88c770cb431d4bd18ce64caa16cc6a505b1181e35086069793146c34648858dba22122a1c0bd0a850ebe1d583ae977b035490a4007834a001a5d7c3a125292eae3179068974719cc97048fd8d4a23f24bdcc5512f52c9e1a58b268eb3009c5d9875918091dfe331877e973b35348354b3f98822f9c65d8b4319fe3052552caa51566145c54f4aa58a3214946464a4da5d229342928c9493471b6c1b08a0a916714bc8b380ef175d225635a866d196a268a21fc6a50d422ef20a0c6d9042a1a1c2a48c8b11d605640f540a581562cfa013c027180a05045fe85e510ea2f6c28e86271a1a2dca013c895087e162c01381410bca02946128c47029d225621f85e50c4a49740fa9241196102960a080a5004e4d544999172887f02940139355028210fc350867b193a2a949834141804e050460280a517e222545f386a111662f6a44ac11711292e2635786b305312b5e28a8c5c9467045c4dd4141804e02949aa868914660294270831b10160504080925e9467009c05284e100421b8416b8a330202177456b480b90162e5a56bd25f214528ce1a284e10a5e285e0ca8a15a1ea04ea4eacbb3175a2e7c50b8b9090172ecc5cf8725173a2e422f4cc59159910fe58785e919d50d566128828865319ec56b402786aa0ca405285e51016009c534843e8fbb13843ee402786520d5405280270bca202e2698406804f009c673887710ea041c92f4027963a009a3eec6e10afd131608386a10a460ea21cbc6db06c207b21aac66f0de60d545d986a10e4a202a1aac6f3014a0e5c2f284c524820d540fa86250b51131643a80a50de608345c44397872e1bcc21fcbb30e4a2dcc33d89d5172d05f60a1817c872f28cc3798027814a19bc413802724821a3c0fa88450e7a18945e28828804f2f9c53d8bdb180a2fc408386270d42009a1aad33724be2e1c08084c48653029450a8329269a2f52194c329087e2854052932906aa4d345c34355872e0d5221fc0a5065228545d18bb30d424ca4237866f17222c6c537807d10ae4d343ee8c77087d2e8e1948b89a65217946864a15963a2852430ca9b10c21494535c51918f528561949329178a2e8c994866f10ae4cdc50a4a69971229ac2908a689713148c2928b8895272a4c5548521153d2a4e2918525190121863548a9b152621825d1cb9709a22e7a50ac7f116e62f9c53d81071f8a2fc2497d2f3070921de52985e9157921d65d58ade8e3b4b545f345dd88fe12044b388770a9e21d449c43559762324c6758bc918010ca61948ba301490ca605285e51f3a18c41948c9d2146209c1aa8a151a3e337a1aacbc525810ca6343858b0e3a17741aa8f25125e0ca25e2c6a1180a32ec69d8bb2975717a46004ba38c622e8a5cacc870c4e33425b2c2f1177d2c7668f8c830a4a2aaa0dcc1bb03721b4257ac6a50d422b82450c67711412ade58e8bab172929e653c8bd70a422f8a53cc51d0a362f42525ca790a3e14945eb483f907e2bd428f8a4a94f329d428e8a78949b4ba455b4a15949a148c62d48a18cf219ec5f740a5814a179a256c527095919565e282988ca7160c63a44ad8cc2194a052c0a50caa17942c58eb503ea12b486740a5942a02944c988a0942b195445080a516ca2854533c49f1f0928569a18a1518d1228663f80a50caa162c5b288a10d0e08545334b658caa2d9433d8c6a98ff2d9433d865513f231ae539808b260d2d965e686558caa17b42f2858b1d6a2b7c01290ce8cab1954052899316c92f565ea8aa10a2e2ad25eac5250a32323a533c52d14cd2d962f6932915be31fc57b8a530a4a45ca57ccbdb0a4a29ea533c54911d62a441fe8e808f970cf4370868706c20f4406993630d9e1da60db87688cab17b456f8b0f18fe2be457b90cf0cf6231c98b44af97b645045f8423f8a4a14645ea40a58b1602942f290cf047e162c75a81f5095b49045e6423f8bca3ad40fa85ed0257490456f40a5814a318405285ed15f9029686780a5025629cc11f8bcd166212b40fd9240847f1794045823f16ca3424533423f8f9608fa095c0a50bca04ac86785ed095b179432a85110a42209c3478845109e1e743f587b915be490498481f5020212bc256925d0d6e06546358c39167a057c58c8c109a57053c6728c4f17fa2d5c67f8c208cab4a6c0808655170e28dc61246558caa19ec6028b250c52343669f846c984b1a943508c248cab162c98386250b4102960528b85014a2cc45e6924103f62bba11fcd3f047d02968678d0d265e07d49208d2b180a1a8405246518caa1942686c5e5025704ac5d98b7314de2c6c3508d0c825704ac69fc1f5139904ae9208d2b025634f63508c049a7719ec99b93090d42041c55f4a7398ea18a4598423f811619bc3568791248229cc08392e7047d02961a29241180a2c940528d318a422f6a052c62923c62fe42958f7d020228dc0ca8bbf02860292695c3ab17b649045c8412b8256490432e8c05164a29ec3148d218a4608fa467c8cf174d04ae920812b14f5) (q (ReplayFast.packedGroup 6 0x16a2328c67b0d1621143c492d5109e1ee43ce8b190ce116a6596933915d112fe06c829b029e293406c829b176619ec013868b108e0bc493d8101108a1e2496a81f5029e202c42688150b5212fc315826f004e4d2c8a38a9e897f18945aa8a5f12e2071c5a084bf18b229ca2d4c0d905362ecc33d80270d16211c178927b020221143c4814f1016213440a92610ca24ce42d4887901b20a6c5d9867b004e1a2c4228789108e0bc493d81011016498442688150ca24ce4528487991862bea2d4c67b01b2009c34588450f122ecc14d82f124f604044268815029e211c40592610ca24ce43518b0501b22ecc17880270cf60a6c93d81010d1621143c492d5109a20540a788471016498432886a30e8614a46d88c7b028616a4672914704da177a328cb5514be2d344b88b410a522cec9a98650901719bc5968a8912e230fc61b8d9f158e2d4462446f780ee01cc76b46718cf61a2c42787b910861e4c422879d0f123eec178927b008e0d2c81183710dee19c22b2c5270e690a6e33d80270d1621143c4829b01b22ecc2b2880b152621e4461873b0cf6009c34588450f122ecc46188df0cde250c93086eb26d60cfc36c8af090f3036414d8abe9017159433d80270d1621143c480d91766237c394c1010a95159601380d9176619ec34588450f121ca4405856511861cea2b2c72901b20a6c0138bb310161a9c3188fbb03ea2aa42b28aae901718c433d880b004e1a2c422878901b22ecc46f81011f7607d414d84bf193e2afc672867b004e1a2c4268815038e335463a472985360364013872915262f14930472981b2327c405802701b22ecc7dd81f50cf61a2c422878911be040431884bf0536213440a88470cde2b1c2d4852524c23394328c1c70ca112fe26d85a70cce12fa328ccd5011516a65a88ab2827b19ec013868b108a1e740a186f101b21e2463587eb108e1a24337813d158e16a4290865124c20eac04545a99826057c655429b81b2202c33d80270d1621143c48c6b10f20a6c2d486a30d4a2544646429b90f2202c06c829b0d4e16a6318867b004e1a2c422878918d6213c3dc879d068e2ecc7dd81f51df61ca42b28c19146e33022b2c4910ac90a6e43c85210c6219ec013868b108a1fac12f80d90d122ecc7dd93370ca207d41d585a70b52022c33386610b1622ec18d8d191a6a0fec14d8d3292a328dc607487981b232ec01381170a622ecc7dd81f51bb5218608088450fd62c5c09e8c2a9017036462940178402005a394c4930acb25442c085a6891f01dc039829e87b3189c547431385e228820bed3290d1905063558860821b07d477d40d981b2009c350810d028229a439292608283043406c867b163a05f2086c0d91016043406c867b0282009c34588450f121a8446f810106264ca496083d90a422b5c59e8a3719fe30421eccc83167e145c51b8cac86271a2433d868b108a1e2446f810110f1043606c867b021a2a9c1ec817d8d424b04313873b12e22a82086c0d90cf6009c350810d265224cc346410d81b219ec0a080270d42043455b87250d1904361a386310cf6009c345884f0f7221143ce8fbb03ea3bec499831281b3009c06c810d132619ec34588450cde29bc8708b90821b0f6406cc67b004e1a2c42287890d421a2446f810101b2135c29689931202123c6d88425021a2f54960410d8bfe0c6c7f240d98282043437980271f7619ec34588450f12237c02388430f260bc442787b9109a20543a186a1258218a43138b951542325c0929253228e429c0e385350a7a14dc1a78565191e03642d9910502f9075e24c8ba2821b19ec0a080270d1621143c488df02023eec0fa84ab02de14c408683130e52075c6ed814e8e53050401384ab02de043418986ab0d421ca40a78c11228234aa394c67b004e1a2c422878911be04047dd81f50a62376a189c67b004e1a2c422878911be04043ff86a12582189c5ca8c97182228dc6478499204217fc4a841d7981a147460b410d9f7619ec34588450f12237c02382f110861e4c3ce8cff06961bc468086f7062603a40eb81fd0e52043243cc879142f43d495c435194de14645d3412586a2049418946b386961bc40b88eea891f237c2478950828305040138a170d660504013867b0d16211c422866f184a2b9c532849f1506438428c8c3095072a0c5638a8495cf30945bb4a658f124b94573810121c2237c5324ae7a5ca040446f8b7c950f152494f49d58d42275250bcb810cf61a2c42287891516230c62046b38282009c33d86a1150e3094346414198fe264c01386b315ce19ec3458845142e2dfc6238c29146e2c9c622852f0cf619bc0a08b2a98531a84617930696ff0d1c3188ca896571fac3508491106e160c6148b171869285e33d8a1695cf19ec344813d142f1a2c08088450f12237c5c046b393262dfc50b8b2b0d66490250bc347142e3102359c1fb15cd04f629784e1027a43d40ca81910d6615e42bf81bb2222006c0974a178a5e045c26b8a1698ff313c612867b0d424c1c28e8c3898f7127c66285b298d72d4c5d94b778cf61a843464b2785e22dda570d2d5004e2b8437b9339164d2b865658b1915c131a628e8bfc8def19ec96a86f7044a4da262ec2d316910a8614f92ab0541316e350906a98b32d5466a8b3a988f18a45974c258c4e30e25bbc2f516ed2fbe6408ac71955) (ReplayFast.packedGroup 6 0x1fac3798bb10b062e7c5e284911f8a034c11986ee845b02440b18b1d045a2ca4189422d845a2afa149c16301222ca41498a5f062719ec18942938cf6058c5948abf15721a845e4426796d61a32116cb2916ed05f60838ba5118502460488b7d02fa0d0c31880630cce163c2c8831f166e0ca20becb2902fa02440b182670cf61a2c422822d0f124ca414989e509b63e0c3288b4d20d51bce2fa89cc84cf4ca43378691108a1e243798267107e27945918a5517ae2c7a41fcb1514c627545d946f3958a2b6452489d515b90ca626d88a685274ca497e8c5b1765099e3c4866f04ce27945aa8a5b17ae2ce2133ca6d171a43845d9422d8f1219ec994883f15a6237c34681010d461a841334127869239ca048c0910c621a2492c4091960a2c94594817d065227e433d868b108a1e245828127052608b4048848314961bcc59e8a61266e237c23b848d02ee33ea582cb290526049c5f9817d156e2c125f9c67b24064ce2149c17d05252c1634890b513c908b60be8483024e2ca434888450f120a4c19489e514961bcc5988b3d20d611dc696822d08d9292e0be8b5693cb07ec99c8a4b08d90ca634493291ec627942fd42938cde2ca4348884505264bf483586a102c62eca149c6a7175a29bc58d82931721099e5a88b04824f2ca40be8aa5090620fc5be86890d220ca4426881516162bbc57b822b14ae41ac09385351a922b8c1cb85fa82fb2ca413384d302c624f47c1882717aa199c5c3806302f9099e2968b7d0dc228045be82670e0626a2133cb29104e135c5be86e10a5a15fc4dd810118062fcc3458267108a48dc5924c03904e2b7c9348ad297e72b4c1338b1a97df237c181929917cd2f865cb8fdf174d297e5d98b97175a2dcc3508a5e82831a240a04bc58ffe2ec45d38b9f16e631dc2c184990a8a08cc5bd4b958a9e030a5bec16301b127e604589f920d52d1e65b8ca5077a31825a0c26d1ba12cfe2e3904b1e5129961258a649677299404680ad04b916962fd85a4965317947b1802695f72bec59448cd832a066c0278a6a8dab2334589425b8daa096a59bc07714c92cb631e87ce9657481c303457f9df215fa593c45f08ba1b4a2f1c5930bc523364668c5689df13bc0b34b198ace04ea303c6410c7e030a134c23d1bc609a430345dd881e1b6c71185dd090211fc4978273144e1b4c32082e6892b4ca40138a25092a1a3257dc62b18212be68fd886895e31b6c1b192f895d30c9c70b8ae7846e2b862048178956f2c943158bda93cb18f44f28a2120152ace6c785dd25410ca633c8328955f17d44f2475d838e1d72554c1c704712a9e5538bf30cfa300a553c67f0d02333a0f1c62d043e28840f14aa5959a18ac57b4267844e260c1334a9f825e04ea54ec1470ec9038636d80e107092a5e2f28037004d27ae36d80bd017e0d944f54a8994ee2d821ebc3d7231d092636c863d1e3e02e4514824915110cee127833a9527436c3234a8f8c42186c320918e8593087478182c89513153c1b54a85a07e432436746d584aa40f405e80c10c82219c36a4a83a0021e640db86d294ef18ac6514a3b8aa628ea160cbab009a048215dc2c105750f665498a9b108a211c1ec4a2d8d8a206c30d461f8c3e01dc1958a2d006929d60a384f686770cec53a81aa828b05140614a75866a06d419d45758aea0f6a535c19b011e02ac3cc4a6982be14ac252841d0a19299680b82988f5346bc3d44a5f8cf62f2252cc6f30d19272603e8cbc800735c41f18d7f000629640b98de4936b26d44e48e1e94b337dc1f18df894af2c2c23b8af687e30fc41f683ef20392946234923a925f259c4974a4d8eb646947944a219306085c3e745ad8b5a16bc2d88fe08b5b3d3c2d68f5a87cf3d3c1f38f5293cb1d6c2e38f2892a30b1412a461f8c3a187c03c832a87e340441f89008928742348768384844f250c11382291e39250e7a2822d1e1d172e2e5821292033d941f18f6a8fb709fc3ed48eb8262417c10945e1819e0742058c0b10bc11c0e06f87028c03406c80a86011f2d0f1e1e39235249122ee12191a525b122c629388ea90f317cc458486188ee328a405c2bf0c8d1d6629592308ce3128c4f243d987b229ac54b46518ca2149428b8a588ca3295c28c8b36897f00c40b244af8a32145c54e448d99aa123481540d981b2301425f80d91a6203645f380d9095e264c57c84be847f08fc53a851714ed16a66318be085930b243674017802e376a257c0d9097e2ff435586a1095d12fe01380d90d422f8c835429ba4ea4cfa09ec02720d5036606c8bb305e2009c09e867b24f604043458847097e19bc14d86510b522a4c4808aa48b53264c2d48a37181e148460945a98d5631345f7429b986e145c292852118922a247bf8c3e827b0a6c99480d91766009c7dd85a903f619ec178927b027a49843388a51020e2bea338c0d917660bc4013867b24f6040425f8901170d16a606c8bb305e2009c33d829b24f6040409e84bf14be041c5a08901168e2d349949324827b036414d8bb30cf6009c2d4868b108a210c42787890f3a1e4c3dc8ae1097e03645d982f1004e19ec14d85a924f604044c9852f068228dc0ca932924c21a8c09e8c8c8b5312fc06c867b004e1a2461b8c43132630fc3ac88610d1512fe25f80d905362ecc33d80270d1621143c4884f0f72210c3c9879d15c2)))) (q (q (ReplayFast.packedGroup 6 0x1fac3da8d47211244dc4db8b3103ea07dc07386310e6630b418c869f20da3d3c63085110786124425880591da51cce63883731df6071c3994a6d936229b418c8c2c94db2f341ac910d15de31c45c286730dae0d2c6e58c6709ba2cc46308491077e041c54a875918be31b429b9047006e31d21acc68306b22fdc6164359979a2e1418e868315de221459485f3166231cc5768d9d152a29b43ca83590f124bc46304b29979a2e14341933903f60b4c442878d0bca17cc3b3901f18e52c8e36b8b3486571d341954b1f840207fc01a4b1d819e019a58ac0d708f92c16038844d0f8d08be3f3822e960717cc75a4ab3842e2aca0abc33f0db60d840ab832a92331b6448c49c5938a0f5224ec0ad09392bd62e391a4917f02fc05583fb090d1a5e222842920c108be1f0822e865f0cbc89a4453a1e61f0c2648453117e1a5a579c03f00c23dbc0678ed89413282482d4a8d8262245a52dd14d057a453a109c213151a296a56ecb0115b331746224abf9f2a0f8c7c645e38c7a178a559d09d04224b6254eca1f258529761058a5c9527287c20f415587e23f7434a815494f30af484e4a6d952a31cc5e68c0b153a31b2533c2c712e64272524c45f1491298e12191a50d99297e7a784531ead1a762f9869c94b7119c2bd4a4b838e41e249ec591145624f2524ca9325b126764ce8e7f133a36146f545918c6216440ff85a69457199c8428934945314b426b8935097527e665f8649158127b63168c7c8b6f160c2db44ff89fe1552212ca1f0849275635786b70711046e08d8df092c333a428e8ca28053013c014486199d2218463c491182e2421a42fc91116f501ce03a807700e639c414f472f80ee1cba266c52f23a1125e2958acf0999055e0ab881e87e70fcc16f885e87e7103c2ec8a2711020fcc4b0443f93aa125a09fc13f02362d4214dc29b087e1e624f2cf111306174a4f1c2371e212756129897a895f12bc66b851f156926f65ab851f14c1250601881668ddf0bcc5b242a18dde0a82494c4e9209509260ee824892231a94133441ba69a2e9a15dc55108360aea156c15b1daa174c559836105591aa6296930c807b1aa401e44af8a2612ba47fc667175d13664a084d8814f029c66348cf8a3226f2456c6ab23fd1926291864890bf103c4564315865a0c52266c85f099920ae36c882a808b067c02244bf897e4b0a459c6471bbe11942358663160518161058ce289df0d1416b8cf922cd1066969923a8657093c31a8fee82b718f451440cb8c5e032c090860500e602240ab835f109219a4195815b1e690516207852f08320512160c24f17560b0400d801f16a222cc33484ef1e6922ce0168849083d055e12782fd22ca27f42328156914f44fc50f485f80ea01e4285483f868a39823acc3470eb11cee36c86cd1a162442377c04d1675177635286a11825163e24889ec87b319bc34583d90d1910fe5b680a4853714bc1a28af281ff32d442840a58a5e22cc4f1409182c6024405280d90e7603fc0b180910bba2ca42c7814f087e1bbc14d906a8ddf024453380a48ce3198c338458f8dde029607f809102c603641a280a514f2163c2ee86db0eb24a14594906a8bbb2f8c602458f814a03fc53c809102c62ca4994814f087e41aa052c09102c60364297895701fe02942d481631a7a2ca4994906a814b02440b180d90dc20d1434487590149049e2c6812685730d0465440ff81fe0ae40b1858f0cf62ca45c3883e8b1f17742c7483f892a232c346473b8c6214c4836458f8122058c15c80ff165219ec994814f15ea1a3424acb0b0a3a2bda23acac715ed0ae60488b7f0122058c06c8b290cf61a2c422878901fe2b4c5878b53068a1e74297819502862b347a482b915c5083e1498ba7158e2e4207fc0ff0122058c10780d90a62163c59492330cf61a2c4238bf3029e33dc994866f16ae489459e420f8122264c07f4127967e28aa07fc09102c6036410786310b1e2ca433d868b10861e4c1a382f10e7641b436d80630cce19a433085910b1621a423a88b90532062c0c7849505be03fc0938a0a8e770d1c03186690cc2162c1b086db1c9119461a3819105020e122eec631012214ac0b1906d01b1125631885911312022423a420f8bba083c0b186510cf61252107c5dd0122058c06c858f16522fcc2978345165219ec107868a8bbb163c5948bf30bba19440b193290cf62ca467b8b4317922d5a2eec09102c6036434480a5868a02942a485dc8ca302440b180d90572053a107c8450fd61ffc5ae8b3d1686083c5a742b998fa0ae4328458f972219ec0b1858f0dde2ecc3928bb30d422dc45d646ef932602422d2c8cf172d163e0b18b290b1d0ae6207852f07e6290c48682b911fd029620786e1068a02944408549095a4a843818023144e04dc1b189a1042a1692328c52f0dc20d141b083f31a0e33e48b3800501b61f4c17386651219163e5d987250d4219ec5c88b970a421a32107ce43041e3f7a18fc29320d50c4e36d935685272c6c3158b90845b041c49491c90d1502460488b29163a08b45f38b7314f6041c413868b108a1e243f58bee845b024458e8163165208b465d873b16ed08b633d8163165208b434588450f12217c4618cb0845b19ec594822d17220a4c5c2868b108a1fac58b8b9e852708b40b18bb316fa024458e82930cf62ca4337868b108a) (ReplayFast.packedGroup 6 0x2ac07d816722420e7a0b6cf4d0106010457986ff0f76105476980451ea602ac0b9816d1d163d4407d816709d23ada20ac4151d1605bc7a680451da6068c04180411ea60314579803f0ede1bfc382935d1b4647543a880db039a3cfc2ab836f20e23d2c274863902a203a4725441582de3d340228ed3034619a4332866b010601047a980c5015a2bcc3b791231b46036c03280871e7e27845088f391ea211143d541a3834606847a583e98c72392a0b6c17702d90f3631b8e8a873f13a475b8f50808b01147aa416d82da3822091c1ab1d1501160228f4f0246368c0208f530106031418787e31e9a072e223843708f5048e02281cb1e9a01967a78083018a00fc03086ff0e12448c3f380411ea63b4c06d8f3f088e020c062893f08fa3d442ab80e31d1601b40cf8bbd001e3d2c3658f5a808b072c04180411ea602bc7a683cd1eb201146d180db11b23cfc6a1870700ca20847a8891d0b5617c42e98026808b02bc0e583cd1e9a020c0208f53018a10dc76983e923123d6c02286c516cd01167a680411ea610dc7ac81cb01060314055839f11ce3d4422284790aae41c44d8863d09d214040138e8b191227fc5ee80450246392a1f4c30f0fc50f361fc85cb0485072e0208f531eae072c2ac8ed283973d5c0e583cd1b450c3e04191230ba1072e0e58f4f1eae0c3c7a8839500823d4c0418f4d007e1a5c21487e30f820ec21bec2a511150c3e06d8f3f00823d4c224808323523b4c0208f53010603141c580db1e7e02bc15482ab054a3d2c7ad8f390c2e10843638a1e83973d5c0e5837d1ea20e6c1f48da301b60c3a1f4c3cd1ead0c3e79f82ab054a3d6c1878f38879b01047a984490106031423980830ba10df60208f5308920df43f187c1010601047a98f4d007e10a41c783b086fb020c0208f53018a11e42168da301b646a479f41cb80823d4c7ab84490396368c06d8f3f06fa3b4c0208f53010603141c5c7e30fbe448c003800100c10df6041804123523d4a0e5ced300d601047a98f57000e020c06286ff1395020e7a6804107da3d4a020c0c501ba368c01c804100c223d40418f5b01be3cfc06e8da300821c442ed8039018a01841ef8af48083020c7ad80dd1b4602bc05686ff0f7601041ef81cb1eae23d47a683ef1eb2171c7238f8b0c8e0e2c7a885fd0862113c20a41cb9eaa15ac0e58f4f07d2086c7ac41cb87be3d3457a83ef1eb101060208f5482db05bc0b98e8b01de15c2020ced301063d6c22b80c508de037c79f80dd1b460104704816d07ea0162020c7050ea21c0438686ff1a2e34640bb837d1b8642c402081cd03960f34784825f0a3a0b3c79c83cb226604b47a84457834a068c7ab835b8d963d2a0b6cf4f0e0a1d440418f5b1da603746d180df1e7e03140b6844d14be3d442b586cb01c63d2c745836f1a2905b637f806b177a3d2c3658f5701eb114c0998e4a810703746d18039018a05b447a806102da3d3c22a80f51eae037c79f82ab01ba368c0358ed3018a1bfc0418817033e3a2a0b6cf5501ea3d5c7a680df1e7e0aac06e8da3015e02ac1fa824307aa0d6c3ad85ab071613a47a884510862104c8d187d681eb3b4c0d280dd1b46115c06280df1e7e0aac7aa8f4d1b5e448c6a18f5907f6174447a8aa91a061d6c7a88d3704be42f2041c7010e1a1bfc7a680df1e7e0aac06e8da3007201ac76980c515c22ef440b8f4b0342392c07a808308623d44281887b02da05bc1e683311e71020e041808104c605bc8d38f3895c311542288f4f14223d42554c06b007225b48774a95a1ea392a433d0bd1c0a12a2406c6991f791a6e342869a87332534406886683b349ac5db4055a5e21e1c84c911b1c2e2b9c731401585e21a8c3398d950d5a2154850805507321e4484c830109e60764023801485fb0bf431a91f494e718ac339883a94db144c42b880517a529ae11b8ae109ed271e06790de82fb2b7c5698b0715fa294c24c817c936f3dd41148fc8918329f40838be89037140c40d41db871e10c40ed8bc701011cc622e8a7e8d3b29ac0b54653994e080a324cfdd00b1168e8c9838487873b342f740598786179402c8c79004e3d8c0fa8bcd24822e121e1c05918f22f3404881f51f762e12118c6ad25da1a3208ecf41226d0396342869c81170bc410585a3267101665c280591816022c08e8c2c81172f340728b31011617942f98c7315de07de105835881172bbc0728b31118231845e6867301162ca499c8c710f22146c356803714e503963188aef1c561a0c4db8f9d0dae0b24639910d136223046308bcd05e20164605808b18ce22ec09a81370922039411892d50c921e1c54a8ba30e9a194a072c20b05e2271c3988f6d1ca6383c76e83010786039408480cf00c207dc89649b780b2302c36b86311de2144419f88c118c22f3417886730d0617942f98c7315de1cc44618a951cc21d3462f8c6d18ea124c54c47318cfe082c19f878d0f0e20743c9831106921b3c19586330e6231d2460cbcd05e2016460586830dae13748868aef0bca17cc639820b0cfe0d64598863116460cfc54a8e4d0a861ccc4e98349155231c2399c33f0656282a1acd33905a635ea02ccbcd06b231c45c2868318ce01641a4834b185a0c6434f8dcf18c2230454a405994da17cc5c2835915de31cc34188bb18ce299c10589c707661e543cb87890f3a)) (q (ReplayFast.packedGroup 6 0x1d4422380e91da6035c7aa8079000e3824020806501860a8c07a8e8b01c6140c40d856d084600c400f83a30c0e2a0c6f4808e81eb01b40cf8171138d03a676980cd1ea6035c7a68f57034a156404181cd02de0fb4021408381063d3206acf4d07be0f843ad8f4e819b3b4c7aa90bb001d031e07381711c3a1e02051c607120502360038e0903660f34769407588ee016201dcf530ede3d32007c00f1e9e001c70480cf00761bfc382875100ea05bc0bb8da30fde140c47a8f5708a62a5203ac459008212242ab856b039a06947ab403b819e001c704803b08b201040f48060801f001c704803b019e003c3a7912311ea0182007cf4f019e001c704803b1d16067c0b8845908de102402081cd0aae12141ef80610c6e3d3437f91231b6e1f0c879800f034e344c72581bb14bd003e020898f08b2001c70487390f02003c79f895b057a0912007c0071c12039c0cf873902a213a4020898f00ea3d6c007904b1e9d003e0cf806d08aa003a03ac2bf05963cfc7a580d5238d01960038e09037606dc7258ed31d1605c410c404d9eaa3d342ab8f53007e03347a8403f9ede462c34b40399f661c7a003cf551e9a01940208007011a368c01c80c700d600fc2ab80e91ea615ac22d8ed31eae06940518f51089e0e3c21880f51d1601d40b685e1009a1f543ec912302461c82026c36d1ea2013420984e9035606d47a5836f206e3cfa0b6c0c7007203d47458075034a01043a7874b2246473c091d17d05463d6445f80c281eb05cc0ed40a3807e028c3ad40e9814602d2032c08d1b46097c0748f5300ca0f7c0b6899a80cb01947a8875b007d01960748f53088a0192074c041007e116c1fa8486811b0104026808c819b13843ad403f9e9e00fc7a9844700cb01947a6403f9e9a001c769856b1eae033c7a783e3007e018407a86fe814713840034065809a001c2ab81231ede462c830404d800e155c0b7804d1b46060c7698e8b033e3d340328f5301ae0734041c74f22463dba032cf4d009a368c76981831d16067c003816f0aae010401f80cf039a1d3c891806107be466447a404d9e9a031c003804d1c9605bc2ab80410ede3d4c76982190e9e448c2e8917d008b23d47ac845b2165001e0038083008a01360998f54808b001c066804507f63d52022ce4b1ea23d547a68007019a0f7c1fa8f4f089a019402282590f36368c3e488d9111e419c026911480cb001c06683f51e9e13240328f5680cf117401f8f4f0042010406781a1147a45f469486ff0b5a475440b86cb05463d2c061834d036e457c7454065800e11740208488809b060c0324007800e3d52021d033034a035c3f187e50716448c3a885d100ce343c2f08da305a23c2488a8f3e800f3d4c06683df008204cc7698e4b03463d3c1fc8f4d1eb23dbc01086ff0e0e448c3dd878501d23d5c0518e8b00da001c79f88d90086218c6d18f4b009a0b6c4a58f5a81d33dbc38487e70e0a1d4406b855908920864830816f0245028e23380e3036e46e47a840079ede1c043df86ff21e6008401f8f4f0342035c0208d171a3201b407481a721ce1a040518007102e3d5c22584451eb63d444a583b907363d2c18481b10dce074c01a8051022a3c240918e4083630e441c987fa81473dbc37f90f321ce1c243f3803f00820a8c05181b11e962c542ac8f5708ce29fa0d8c041069e0abc51e816f02e6368c1409322834704cc7258ed31ea6111c1da80d7019a0f7c0208d171a323d34200803f1ede0e3469485e50dfe1c04384912321e61f9c0e58da303463a2c0c1808c834707bc26384cb0342035c03680e921ce1b9c17b8587106e37ec3ca82b70621048e0208437011a368a066cf4d09063d4c05ac3ed00b1020e0208459091101960d38e8a808b3e242e84043886e1c3c3ea87e31082010c30c825f04c63c247ad8f3903ca0f2c16282571ea217f497f4041816a368c06d8f3f00ca3d5c76980411ea6020c0668f39008a0a1c4b681e116390336037837c808b02d46d180db1e7e01947ab8ed3034a01047a985590892011433486650cd6031405681f104aa27841968e8b1e9601b41b789fa816b01947ab8ed3034a01047a985590892020c06281a308f21f943a881cd019a382476980b5015605bc0b98122834701047a9816d886e3d32066c0411ea601947ab8ed30ab2112404180c502ee03347a640b589d202d40b68e8b0346368c0b98ed28347019402284e902da16cc74580b502de3b4c0b88e0901e226320b6c0b502de01047a980651eae112402280ab01f60ff40b28f4b066606c479c816d1b46036c79f8ed30c4615641b787510bc105b602280b502de0ff47a580fb015605941998f3900ca3d5c0d880411ea61124062830f241502d605a8ed2819b10dc38a80cc816b01947ab81a500823d4c2ac80c5039a01947ab81a500823d4c2ac844907910196022808300823d4c0628ed303463d34579803f0dfe1c0438291d50e1a1d441cf8e8b00ca03349ae81cd1b46155c06d90711e7e13a41b781511e9603a41f440659e9a020c0208af30e121f9c3828751008a3b4c0d18f53018a05b46d180db1e7e0194838855710b207447ad836f06b501960b68da31da60e7c74581711c1201140788f4d00ca020c0208af30dfe1eec20a8f5309d23adc7a8839b131a02d47c1439f9e9a020c0208af30dfe1eec20a80451ea6) (q (ReplayFast.packedGroup 6 0x14ec1b98375069a09c469b4083904e003c0468b8116f601dc022868f108a1e743f58be1152e020c53786b316e5020e041804500ee209c5d386a3172e1454983862d19520d1c14940cd90021e7c574408d801e020c04680cd00c32bc403040cd811a01dc5cb8045174e145435190a3063d023636d80830c5a003c5bd8045174e023463e8a6f16e62b4c0a380cf06920332067c00f16f60bd40418077172e01145d3851509261c6419285350f3e02e43cb83b3176103361a186db011a024456981f501062dcc0ad83851762428c166820b046a455c348408d80ee0d0c36d9231010601145cb8b91012214cc0fa8ad319ba211442588430fd61d9c3c985a507562a5c01b80590bea2ec436d800f16f62dcc10583b3046a0d241db400f819a02345d9816315a607fc2c6802d067e18b434481dd176203445b9820b001e0c6c1b086db0655033654b804500ee2e5c5d385150d460c7a046c5fd01b217f40228c770e4a01dc5cb8ba70a2a124c351866f10aa42642a24045808a020e5d986a11962009c03b8b971722148483540458c5a011429386d90aca152405c8bb1010624b419f8ad317022dec37d8b728107011436c85490172209c03b8b9717221484149808316f61a94851868c81072c6c149804500ee2e5c5c885210122246453792d700fa2e7c37c84d1075633f42708058808b18b404881f517222524022807f05262c6c04181790ea608dc0f28bb10cee02342538c6514de01f413d8e1b0eed023658d8293012207d45c88051009e2a5c1bd897514de211403e877481072524048804500fe2c6c1498077175a163431681f5172e2e44290840901060074028804f152e0dec5698a6f00fa41ac22183af0efa01644e4889f045203446784083883a2524048804500fe2c6c1498077172e2e4429086890e462e7c04182530fa62b4c5c082e505a62f7c18d8d26810725240228091040601fe2c6802d03fe080484d841d00690116022852b173e29bc5bd86a50cf201fc1498a9714b101fe33c8077172e12443528bad0c5a17f45c885210cde097c569868f0df24c1c4228843109a0eac21a879d0fd61e4c40a805920f215747e2889f038a07040b8853d17622dcc17a823304120c9c2c3828e808b2dec3528077175a18b45cb8b910a42024454b8b9f0cf20114345884d102a01fc836859104022e044b28435149615745378535092d01fe5bd86a517220a4c8a0404580ee2e5c5c88521008901de03b805908360334569808300ee01641068bb10e7e211433b8a9717222eb428e866f0d462e7c03f92b7085620a203bc083175a2e4404680cd14de2b4c24681c7170218c403b8ba70a5241b203bc083175a2e4454b8691109a205403b822a819b2a5c046809114de2e440418bad0a3a0a4c58d92d700fa03345c2848308ee33ec83540cd819a1a8c20d40cd85262a5c5c88083175a1474133408d952e2e440418bad0a3a0234149885f1722020c5d6851d011a0a4c2988341029e18b435d8b7324c21a8c5d3849f1e461b0c09f4099979e2e9a046cad30c6202345c08b7301b219ec3a6868b16f6211437d879d1762278c811408d96e619ec5c88083175a1474337868b108a0d1429886db062648c4312862d029e0d52041c08306462e9a041cb910a2e1a8c29686d9104e2e7c24c808d14de02443479307108a18941498cb10ffe1cd47788082811b14b436c882709d219bc347884719e6083a041c90716f6102453a40778a6e2e7a033c20b000d01862c5862d165a463c2d3403fa35e00fa029c67300a501367dd8b24808b4a247f340418a920c341658e80807f1b6c173896718dd00ee11086871b5100ae36d8fac80431adc35789f713a9001e7698f4d001e3d4401d80071ea6156401f4007807606940078f51000e38247a6804900423d5402083df07ea3d3c0678b0522460182010c099000e38247a68049001e3d4401d844f00820f7c03086ff00ce3d3c69484531eaa392c1fd804d00ee3d6479f8021005616b2020cf4d008201641f7804480ef003c7a881b311aa0232033c3f51ea9013602082a9054a0aac7a58f391eb601dc39540439a4a449471a403b9eaa3d5c01d804d07ce3d5c021804110c901367ab8041009a11740218067091501360078f5100763d3c1ca80431e9a019c02687e11ea6035c49f40679e9a003c7a885570ad600fc7a9404d800e3824024800f1ea20104026904f1ea501363df84290761010e1ef800f1ea200ec7a7844d00e2001c70480411e9a010c22e83fb1eb2033c694917d004216b437f8457102e0a8c06181b703763a2c725817100cd010e7a6800f1ea200ec7a78f5301ae10a47b7822f0e1100ee0078f5100823d3401d8f5301ae010c1ef8f6f0e121f9c49f4043808200ec02682430086019636b80e48087001c2738b5120de04e201dc4670ad64612007c0071c123d5476980431b4605dc01d90bb0086368c76980071c1205dc01d800f1ea9010e7698f4d019a3d4c06b806508c2118c7a78f5701060f840d28559039a05bc021406581d203347a98ed3000e382406a80651e9e412c50884e9079901960668f53088e3d341c680d501d214d476980d7000e382402484091a2e34647b78d290dfe1f0c8ea83170cfa01942ab855b01c63a2c03680e7033e05c442e81510f021b8c98a849905e6161c84a4065819a3d4c7a68f6f0e0a) (ReplayFast.packedGroup 6 0x945298ad302322c2c56f8aeb09ba3d9c5838b0109321a0435181c705e219cc0dd8ba10aaa0d24365846305c60dcc31287b30ffe20dc81085810bfe186c58741bb837604ea0d7c02502562c4c0d7931b160d06be08c8b0b004a04ac5898ae30412294c5808537092a2bdc3528ad30ce606bc02c847722662c8c552420995be046458581470eba090457541af82562c4c26c802595a6009410281ae83db2b4c5298afd020e2c0408c8b0b22261fcc3c88ad311be2b7a0d7c1af15d61b7c5808afd0232016449983191362179457b8a5707560f141de80e5161906be57e8b0109220464585805912662b4c1048b0703da294c51b8ae30d4a1b5c57b81af0eb22a920f6c1c7020e07b488987f30f721d243c8837506e64a4437a830684130464585805916022bf429b83d315ed07be3b588de83db147c5e583ab20fd04665698119004b2c4c56f8025012103ce36d80f28173481c05c40cf90fe033a053c6e1014d07a628a827683c3162c5814073868e01ca0eec8a1154d076e0078bb683a706d419741d18db624ba0e5c6b7112907163b4876083831984516417d8dc213ba093c1270ba504963408124802f164400b40a78156029a08ccb0115a6138c0088b0715be05f40a181cb15fa14b449282dd038a138c29688530a6a2b7c3408011160e126488682f10ce6023452985190d461e1c84c86ed262a10242f984e311de14b434181c115c61b740468a53161a160c58784d902f2150402c8a6304a60ef4514857f023235c20e5cadf15a6023452988c3020e1daa0bec011160e1264569808d14a6146456f81cb15fa05f446187870f1e42643a384f70bde10c457b41cb8932138c296892510a60b7429a84f31002423c0e2d0b711bd0706271808d14a60044583851915be0704575814706961bc43cf908f15a64bc457e8b010a5a126438c853510a503b60838493028e1c6c1d285c4811b023429786d90396071457e86a909a6153c07681170271071604681cb038a2c4c569882700222c1c35186d90a5e1454960862509c213342bc8aa5068e15ba0e5c05903962c4c41381d115fa1a3c4228b010fd62c5c57b41d183962c4c413866f00222c1c36c868f108a211c3c481d10c4a11d20e8cb1315a600640b28ae28397023445241c589be4142046c1c106361a0c04685f911e1023629781c10636072c0e2878915be2b4c46f8fc310d6138c080854d142a02320e5c1c50f3a1e2456f81c115d60d1c1a08acd15a62b8c73792d5161e07260fa8162838b070418d8b010d061fdc4428fc30a6a264c57e820500b21ec42f98b0c838306c40d9c319114906c6589812b81222b4c0fa812a83570eac02c41a788123ed43c341a587522b7a0d1c51f04da09bc999419f8be627320bbc2e51f5105b6337823082cb42240adc1f5012103ce1a18361065503a6313922280c318f4343802b00c1034e99c923316c102e603f816281634c845a840418c620a7a011ce190d3238ca008c0110162152436c804103da02e410a86870046149c45881b503d64b1c99892b8802302c40208a870c8a152436c81ed1102085434380231b1e149c07980e90b2a142c28381b50cd6030c0698011200a07aa008c58b10a226346cd84e1026e04cc3188091139a084c36a85c91f52395c7d18db3000e25b400840e980824a842a486d901721a1c074866b153903a602085490db202e40f688810d0e008c4bf81b503d6301c07440d381be4a82020c0b12542220427089bf01a6008c0208663142e25fa020c52701a6008c2a486d90da201041b592c7025e4ae2069c0d302b6149c2a480f31102135c6cd816282b7034c9508165061a117c0ad4165a54222042a485270cc6141c074c0e92585056e0208647061903a626b871e81a7220495080230a921b6429380d30cc62244283897f08b2061435d862d09c203a4415848681d34a8429385490cc6141c22c86d90d8e46fc45940d38db201042a486d100461cec201849d0a4e152418692a108be1b647e740b18a4e15242718852810702c402c4077878e0162011c15b0a92034c36c85272542008c03b84190da60d940b2802f01d23fd43e7407780464a8404180d30a921b642938077015605b405c80e9116105b695080770902152425680230a4e034c055889b015a220404186470c16138c26740778a92020c36c85271f9d008e95085490db2008c5138e810da60afc06f807680470d1495088810106056c2a48d8f0db20d9413983631342037c011408382b6152406986d90a4e030405780bf25421164593845f0106226a0adc6d90a4e2802011c137004505461c282cd046905360f688b30da5052e1a180a8816f119c52840a5816e176416b854f23ba02920a2ca33029d04fe36d9176824717cc34d410ba0b2474a07ad2d9149215da074c4bf0e59039e0838e1281af23045ba40d18d720cd419c82fb1c8901560a38054819f0d7c3e840998a4608b2046c597032d020e489829b00ef198c0a2404996e6082c569400f928e19bc03b8b97008a2e9c35184930a2a003c5bd808d1702020c5d68cdd108a213442787430fd61ffc41488150f7216945f080cf0132034406a80490a7213c4222855c809305340a580490f8e1c9c08540d58392237483c40d1811a2a5c0078b8116f60d3443682d115a50266022808301322eb2067c14724a6071c2ef8e170a72))))) (q (q (q (ReplayFast.packedGroup 6 0x3ae42d88ec2811b000400586d70d0601b4038806f213a023474d8eb11f5e2a144a8860d20ee3a340f280bb1d0a39f4751822506de2322046d2b10002002c36b8189031636ac35d883d171e24ca005c6d70d0601c4035806f1b5a23a4542800b256242746d5860d20ee276a005c6d70d0601ac038806f1b5a2a14474903d143a07c40948dd71d1e2a347348dcd05ca35cc2648db515b2236a000c07100d601bc000800b012a023404e8dad11d24ac496c90db2002074c01780fd237a097204ed0d1011a002c000809d0ae61a0c95881d31525027604a800b0c964b64046c09500160004036806b00de02340db81bd11d235dc325909c811b002c04a8001105e1a0c4748799226a36ac017866d0aaa01ac038806f1b5a03042358467054e023451c409580161d3498f8933013a279a046cd1d043a3692005c001068e14ac005815f032d002e1a3800b12661b5c41e8e60801714ac0008347093e1a0c36b8a1901522be42b988c501c607aa000c34700da01c4037808d0dae0004005852b1cc202a4144883d128e3a6c49985c321a23a748208e97020210cc1518986801700040468591001602541438162812b1644005858d0c6201b403781790b86412c2d08e971d3a3a642fc805787c20162005c6d70d0601b4038806f260a21a474d40018dae02340438089068e097c04a800b0002027c034806d00e201bc0518057260a3a6c14382811d0a078475182231d1a08940fe87551be9015e0438089068e14ac0b083cf00ae0a242a8833906ce030a051cf35049e0bec19c83690145060e4c08fff1245023636b808c813b01b4038806f147e288c313849a811b062c679404395da21ac0c2808d0902137c29786dd0aae05bc2bc8909031a060c1ef80430a0618b4411404380020274038806b0086365a0c6c4df0902242435b8d2f23ba006c29786dd0af206dc54f4185811a137c29786dd19720abc2bc818d030a06dc829813a831b14bc36e84df0af20d045fd82b7031a477400d883102750ade51c806d00d601bc6bb88e91f5e3bcc6ba8d8b0b6a16bc6c083f71b110abe2978998811b02344a342ab8de2246a046c4e3011a32e441e82ab1f06279c28b8a22811b1b741a08993056e023409182ae856f01b4038890511f23ffc3d088051c2e004448542af868226144c8806d00d628e42ba83bd1ba2062475e408d80da01bc94381fb0119039607281b314890aae501852113cd0aa697a8e16851f385c3fe85ee81cb28c414780e514890a961d6843c85473cec7ff40e59e860c6427284dd01ca24ec50689c113ea47944ca8fff0f3e1fb458b89d881cb3d0c26e84e506321b7c07283190dbe3d0c27284dd0536201c3d18fff23ca0a8a072c29b10021fe449b892701ca24c2151c29b10021fe44c58991130a039629b87b101ca28e214dc06d00e2385c81089ee852b147c28e8896851f28c45228947051e20f428e89e6851f1b6c41f88bd0482147c036806b052a05fc1478744852b041c501428f8fda423c46f83030cba12cc4ae427b935a00444d7410d821a4b5213bc11b0e45083e1078bac84e72a8c61d81c7193109c6671820b17f909be4bd8941067109b618081da84cf187457f8620808b41ac32b804484c7315c674929115810116180804484b30fc402c4245848a0a5212ac35f066d094e4c18f930531091623387710bee415a0ebc6a303ad08d633e868115b508ce1a48192809301245d842318446454c16388e4845f164c2e3904b0c3508b662a88d28457016424184771ee908862418f748433019c1638f930701084e06c89bb020228cc4d4809103ea486410c84811f66198c01f8212843302440fa80d9146626a43818213a65203640138011027e1a4451288450f120c1c1a88bec828b009c0b68bb2814b0fcc0a280a4841f44dc61042098b8e0a5496c41ed857e29e20d7c2e9002906961a386b525ed064e178918711bd060634290b8825724444aa4125868e02a2090c52f19e5046626f8b58804b06c47a180c6802b00940638ad3002a040456f925f162609040f640c7818e232c0638aa502420464585802514a62bac0e38ad30a3e0054080833f01720cec1778adf06064a343c782cd0e8e4b6c40f4121804a2b4c57581191616294c0e3801502022b8c89b87890f660dcc1a58ade818f04645858ad3004a294c28f80150202031c4018ae2818f0464585802514a600540808ad30a3e031c58786a10349031e569802514a60054080811916162bac0e3851f2632060403d92390286031c566833f049e3cd4090833905de07d47a340c7804a294c03e8af6804b031c0128ae3154a231c3a68b0e818f2b7c56980150202237c3c787f1211e0464585802515c60d0457b8673158e2c1c0af8b012226429457e4025804a2c4c08c8495002a040456982f30d4a2c2c8508aa516462bf41df8b00804b2b4c00a810102322c2c0c9811715f9005600a8025041204ac5cc8b12802b2c0408c8b0b004a06bc1048aeb041e2c1c28986a315a62b7c178816f063a19cc4768681093214dc063801510521e54092420f868214c490040c7804a08240d786250032031c36b8b12818f2b4c08c8b0b15be00940d7831d09560de44af924124be011c06342098362082412080248413294c08c8b0b0a3e009457581c709ba3d9c5838b010a6e0824958834906e61edc40a855e8413) (ReplayFast.packedGroup 6 0x39636d82df05c2191c06185530da502a6343808d0db6198c006852b14760b7c05489770aa20532071c08b012207d434181db0db648cc3ac852901c629ec20b8be681c71a0c92081da8117022c04881f501af1a0c0ed801124822adc5ed8c6908d9011642287890089029635380a3a0d62adc7dd829281171a0c36d808b0362028c31980a50da502ee341866312663e1455d40a58c5a3ca427c86ba81471a1c3418ced0db6076c6048cd316c20bc40fd93390f1a207418580590c5a4d3473089f881171a1c341867519da2edc5b081b11812334c677820b2672022c35085830f1a1e1c40e8ba30922131c65f85bb269a17ac5bc409fa5aa035c183409d8dde09b204dc0270d1902563308062811b470c45c407b9466076c2ec8e23068a14bc3708cbf011a040469784e119a6016435d807b08de189465185210881023665f808d184e1bf40088ce0811b32fc2ec8e23068a023467081ef181102360af852f032e142c2708a1280e305ec935404186860102037c52f068a1b84331866b121a1094037801d03aa095c3e9867080df128c2978345014a12e48b381950d3a0bb409f406d86c20d1436d8157049e3fbc4fe8087067206dc303406b952e49440ed406982c607d4180804385de002e05c81ac80030004005902912f1002e4228789128e25e4000815b25a9000607289b30002010c48a4001800203940634001800207ec4a3400185a6002c036806b00de09d43bb877b211e1d1c71e80010bde01a4183896f0e522572000c00b05a601ac03782750ef61d1c71e8773213200040368071175a004449d80951c2e05fc394893080d30bc4035806f05a607ec04d4043800201c4021808d00d2027445488af10fa228c3398537204212644008807211e1e8c7ff88871106225c96a904703ea0b0445b409d948a01a4046804301ca027404f8a1b135a38f40e387450e8e423c3db896911be0dcc080834909ba4ac40dd8ba0813f03944d9808d148a28c428c806d00e238f40e387410e8e42643db88e109e90276036807100d624ec4918bad126e071c24c88ce80d30234021800101ca01b4038806b00d224ec491887d175a24c424981c7119d01a6034808d0086039404e89f51966269c14d87fd1c790276036806b0bde02743a28969211e230a04ec06d00e201ac1474069808600040368071115222743518e171002423c03440959276146443e408d811a010c0008bd4811b291436b804300da01c441e808d0a5a135477888530a6a025440384f51276265439482a2812b20f40468a450dae14b4778800101ca01b43a487a3030602547ff82aa812b01b403588870e5205fa046c06d00e202343a28741211e426404a8043000222a449d89f5020e237c4b4408d8002023445e40959c2e13dc24c89ee811b280c036806b0bde251a021c043148a0004072801110fa248c0468bac8087010c522800101ca01b40358095013e1b5c05180bb13020cfc04e89a70bde041c15940bb812a028c522808d9c7a071c3a4874710321edc1b983490119028e5228011013e0254036806b01461e3c3a385ef19664c7481a817e8147004446f88c3263a32ca04fc01112de291436b80950086147c41e809f0a523bc44a7409f812a03944a9895d1c7a041c3a287ed2226258a04ac043148a000444380110dae0cfc457809d012a220a04ece4d052a20f204ac001002222bc5228043110e19cc038806b113a24cc44b88a3012a13944498b17075611dc15240958002225c52286d7024621cc038806f147208c4947820b116e093c79e40438086002a034c88325aa228c0fa849107ca16040314043948a01a40218011175a4c74151404380d201b40358011175a010c659406980d201b40358e3d11f61d0488d8fff123502363ab92b080d313a4522800101ca01b4035827b111a147c4918fff0f421d1c2f7817f263a269a021c3c31ffd002e45e8001948a039402180691446002c36b800100da01c435180950a2620f400c809f0ce6027447b8959011a257204fc6a300da01c4479892b126218ac154409d80161b5c00080950a2620f400c86a3013a24144e8862b00a6235a04ec6730dae025428986a300da01c470b8801100a423c42b8915267218ac468409580da01c4487896f175a277428b883d003232cc70b8801211e4ce4471408d8c564aa2034c00b02be00040a78a69068201a434186d71cc2183c41e8933093e09dc548400b800201b403786830dae002c046809525b2027474f8e750ae601b403785c31d3a1564518409d8c2e2a1204ac08d001600043418095013a4274051806f00da3a542b9860b0c2602ec04f8e748147229c588409f9d220dbc4d9409d811a00040058095013a1b2c0de90d10d061554295892111fe19b4037806d1d4244fc1088e8907d628e448e85b51d3102760058001011a025436588ff00de01b47508573013a187441e893302361274047409d80da01bc2c985991472247474c85b51e063a2204ad0d10dae1a0c5428617213a06f427f8a1c811b002c07192b121b606d41b5400b8dae0004005808d012a06240c581b50d7620f4499911d171d0256046800100161b5c341806d00e201bc74d8a85207a2874161801d012a4b640f9883d1266023c24f9070812b01c4036806f1d360004046903d03e23ebc74689cf1d563b0451c86d70d0601b40388a8d0d32)) (q (ReplayFast.packedGroup 6 0x244330803d030a18b485e916d04cd061605280a70cea00f499480d709ae084a06bca2501ad029604880a70d0e00f41a289ed0a5e32a405d8ca713d602948ee82ed1c461b24513414590122a0209bc091007a1b6c8c7902503ca25441b1862d013104d68b687d281c72e6c5128b9b030a035e01383d8817321143c4809d8d120272053c0a70172199436d833d06c241d40488e050b4601c2053c091014e00f41eb90bd173502e654b809103ea1b6c053862d26ae24cc01e8689006e0514051c3df01a61a8c05140a78cea029c05c9272814f009c01e80a7012204040fa9251171502e601e8b86814f198c28884c1126502960cb89df0335026e368846b0d9d02660e086d2808b08545788361072e470c0538b94807b004434480d70132139c0718361008a18c491980b9113e2a5c01e4045812207d406b80111266011404d85e5014a05b4007404581ae004404881f5126618943168027008a1a4204dc0d700221a2404c84e701c6227c01b809a81c7038c04881f501ae00443448933152e1a44422878903ae41ac32b826c81c7035c00886890132139c318889f152e1b6c1a186311172074c09a80e3070a1b44158855312ed04d604c88b90c621a2491981d303c204d409b8691108a02440fa87890b1a08040ff84a7039e1b1c30d861f09fa48320f0c6db0eb20d0c6e4836503e21b1c15d81e083e30d0c36d82b103c325dc1c441d78526422457d41d3813606ee344809103ea1a444228789013b0274007403d812207d435c809b0db620fc06b801101c61b3c50580ad058a0afc32a803c81371b6c19e83611372038c36786d1141613ec619403d81361a9435085dd0dd600f204cc0990121051651085fb0d0e178a04cc6db028a20fc0dd81f50bca02640078691108a1e2496a8a7a813306ec2f280d703ea1a444228789001e026438e41bb952e00dc36d8145107e074c1a192331f3a02440eb81e106c223940dd916483c3074c36d8f9d0122075c0a2883f03c207c41bb8fec83e30d0c14e91ed07e2101c02c41e186861b6c0718fed0da2234c2a8855312ee0e120ebc3430db609fc09f88691f62022a0e9c1450db6074c19e836113720f4427d8fef0da64a8c5af41d38022035c0488d4d0db607d404dc09b0d12076c9208bd8828b004406b89330c4a18b404880270b3e2e7204dc933013604a6337864f0cea19e433d8b6b028a2eec0948b20839f19b4177826c81af0244294923325f607d424f80d7267906f633e858e83770ff41998b62836b2dd41058ad4835b18c4712418da6723fc48aa41898d461cda07ac6830dae4b6407a81eb03122caa0c5c341087d062606e881e80a3014499e41858c4a099c9944183840202420b6c16d0c9a195c88c40018002437a0bfc001039d05ee000881682c30004374415b8a9a0e620abc519223642640a38a6b1cc505467c38252829b07ec7fe414b945612ea0a4c3310f590436341854f0aee1a6444240d5901a3efa054cb0717f20354625831910f202a466d40d5829a32b45d38bf905e22c1c069810d09c6335c661927f020e2ad406a8b4f0292290466d834b134a053c60f41498bd607da06ac001174e32b45fc8cd71986052c36b868301a60f7c3188c8f1c5616442418149162e336c45d82c90fe61fac40783bd0f721e44408853f0a7a3da406a8870821b2e9c5fc86d70d06443409185e519b6299c583867f04160d645a781510d72043460f8157156a150c08382330e65055e06983df15da335c1158c8e821b18c46ce87950f2e1e243ce87b5021905463188cf31de22ad460f81070696064a0a6cbf90dae034c1ef84dd02462c1c66d8a670416330c45d83bd1ed5052e5d386d70d06144456b8cad0d3e13745fc8c4b16d2048c58385e519b6082c1ac8b4f19e62f52069c0d319c2081402c41298c520bcc13440bb86c21b6c09080ba81a702440fa8ba724822fe2036c36100da0bf205ec5f5055902ee19e89ed144e14bc3ed8e5f0ca502a65338066814313947a14095914e107a046c88f002901c60b380a1011500ee33986870d0633b433a86610cca198c00a8c0919a6082c17880710636019c16389831f263e1c01d8973043e23941a98b89017a0304369802f006621bc6138cef135604bc1ee83111d4a3e042c18e5b1f9a1e54263832080e31a0c5608c0905e21a1c6768015041619d404a834906c21b241888193184e1e54038926b0f1233a40698529011902561a186db0d061a1c6768c09002a082c6698661011633849198631017633a404a80a903ea33bc96a858303ae1e1a05dc52d03b2237c3c687670b42169c2f280ba81fb1a0c36d8ac1002a30245b081fb26720e14651878d059a0e1c4e440bb83ea0542054c68305fa2b04613808d8d0602340fa8094811b42243c3909919c2180c669408b8db6004404580e3017602a4046814b05fa14a434181db0d0632fc5608683020e03f466592e3041d03f63418cd301df041c1df9113178249e43f9408d811602a40718683243603f4294808d17ba2e4c5518ca1098a3212046c6610d06022c07180a901fa1ad429486db011a2c9c2a886d308ca37240778385026e169c11d812881df198c04685510db61b4c232850f21ea03f429486b5011602a433080ee825307644da40ef827603bc42840e59fba0ffc02c408d81161a1c04686db01ca0e1207ed2330115) (q (ReplayFast.packedGroup 6 0x1dfc01c40d78c6238aa035c011015100de18d86d502ed009e021809103ea1a24013854b020201aa013c483004e1a2402c80d9063600dc1e38aaf1499034e99c8014818f0b4c59e40a98152035c67080c717f202445d381f51f7617b406940d7804e338205cc31b0f5d02ae19f832a813f16ac10c409999b22eb2045c0db02f901fe2c181bc8087010c05d406f867e2f9439940438d12009c05c808b00860c6c04881e3000e07d403f885b248201bc538407f817202440fa800f24820bcc43a92928087027c3e7862d240e022c0218027012202640c1807f067e14cc35d86c104de02ac8ad8654813f093c04f40b9809602ec31e8b2d1e5213ac053c62d0bea2792051c2f9141d022e05d808b014e481c1a08091217a3814051852b02be41ec0df80348147010c04580a70d1202440fa80bb006e28842f28933024e028c2fd40a78e9a02ea04fc091013307d434480431266027c0ed408b812207d405c8a970d21010e021808b0db214bc09280ba811702ec008804b011616340538090811702ec021862d0571019e0f493151949010e0078067008602440fa809e80cf00440a0404380ce010c0074067952e02440fa8fbb001d010e01380bb049202440fa80430f22213c60086890e7e06c2021d089060e0c04021871680971a0c0ed804b00ce1b64008808b024202440fa92410b520262052cab702d9022e0258067014a022c00886870cea199454d809103ea027c04881f50016105c9208877101229c204fd24101332adc236404b8d0602943438779014a058c033801107be034c34180a50c5a199404c8ca900961b1c04f800b066e0a2c07e8a16813f019c05286830116309c3168ca90d060154560404b80ce02943168ca903ea1b6400887cf1e5208dc06b86d30692012c0fa86830d0e33b433a80e301c21e1c04f40e18f26446c56880e081c71a0c052808b0cca002c83a828b15820c6c17286d501cd0386572909f1781035e2048067014a18b4654808b0d0614d40f48801211e027a04cc62d0db2004406b87cf050a0eec85e809881af1ae49038641148502f63c08ece814b029405dc02701b1029603380110d061a1c676934719de160c34180670022076c3438ced195e30245d18787014a2d8499c8b12814b1a0c0ed86d9024200ea04bc3bd0b6d022e341808b197d01c6297812480cf019c038808b811619d434788450f1202440fa871c81171a0c0ed407180ce003c4998067014a19d4347884512e201c406c86610c5a024404b8a9703ea022c53d880911222efa052c07101b21a0c33a86610cca1a8c04881db03ea1a3c4228789211218b404b92c1177e002c55b40978f12196a045c06700e2036401b86870d0649dc069406d8cc2199403640678d06019c0ed406d9cca1b1c6f440678d0632fc341868719da24cc78b86750cca33a400a8c0919a60bc42488097063a019c67786a10b0620b441b88350cbe20943ca87f10f22427c2599339069249ac82a8335112208dc67080e91945019e3418cd31812291c00a868719da19940f1806706360d8483a833d00da022c0a18ce116c2421c9459338812f1a0c60482f10d0e33b400a8cd319d219d43308c2701de0efc5608101012e18b40f1806706361b6c41f8ce1014a07d48448787211e42643c980cd2042427c0a18409069205e43288a8e814b18b433085a6812f1a9424882f119de486c13c40618d461ef201ec1db184e20e4560402780c202440ff86db068600f40138943024e024405d80a4804f009c05d809103ea179c04b40bb80c201c404882010db604841a1803d06c2470c03680bc804f0184038809104021b6c0908343007a02ec0138361017b01147bb89eb05c2109c13740278176009c0dd40bb8176018403880bd240e03cc01e9233012207d429686db02420d0c45085d709c215f4967847f12ce0e142138b9b152e00c438f816b0eda051400740bba40e1634030807101220d0c31886db0a9a153c2b7897701c20e1414386cb06a5029601381f5012d0276202825880e3024454b8691108a1e24038409781721a42038c1f5013a018403886650fa6024413f813e80e301841b086db068600f49b1894520e23ddc0db8339084e0242037c97117710186038803d0db60244030806f0c5a163454787f5114e416c12d8b9a80df018404b80bb012201c401e80d70a5a038c1a28ca9194e01bc82d80a481c74ca401e8061144a009c04881f50db6038c094868c81c70d44920823e81af018405d809100e200f450480d7068a14bc32940d7a652209c06b40bb807a018404883d7217a2e6c51280bb095e4ca409e40bb807a024403083d7217a2e6c7029219068a01c436d80bb0cce2624028804f0f8a168c48f40bb807a018404880710db602ec9ab80a79c0a029a05dc03d00c20244702834500e21ad44668653022e2822053ca0910ce09aa052c3130a6224d42ce84c1196a09aa030c6db00e202440528061029e077c1b09363007a003483882e680c3024405280710db60d84367936323860cf401e8689038a41d41e8907b0cd618b403089b90a6600dc85e83290bf5029603886db06c21b3c9b1833d007a02ec2a781c520ea0f4483d82fb0c5a20cc0978b19040d01c636d866501220294053833d06c241d409a85a3003601c2053c0a5014e19d43308663007a025c0c2801d003e04dc08880e2830b) (ReplayFast.packedGroup 6 0x4d8c366836502d202b423292a5169502be318834313a6012c0ed923300d6025c006854f015e004e0798013134502be29a8030813b18c41a189d3009648cc04b86e10e3e02bc2b38569122e0272057c631012e0d0c4e9804b01fe16342c0806b0d46076c78b8f9d001a4d8c07382a103ea0c143c3812f03ba1bb2056ce311c6e13b46f7408f80961b3a03dc1570f0d00c607c80f1149e049a009c33d0dc20d7438980d0801b081c00681b302c90036080800d012e1b84297834522ce15ec06e85d90042023c705801d002602cc34c8703128606ba009c07b001b000c080916700261b8406d800d015e02b4104856b0a5e0d140ca81b7012e081c63e87dd00d6012c09f86cb03be27146d58b09006203ec0e5881b13da073a009c1010a5e0d140ca8207042608540a18c7d012e189420789ed0025073e0fe8210802714d410c81cf0026029a10cc0f706be076c02680f1029a005210ac2090ad621aa109c207041f025c3708345070a0b9c1078c7c842303dc2cd860100b21f32107c04b121908268b382d70a5e0d140ca81b7012e477400d8a9e80430e2435d80db05220082103c101137507f60f3858b02b507de7f484ed1d5907ce84c81f181ea408409341ed804e06d425e41e783ce005207ec5130a2e03f202cc3e300b1016e02d805880bb017402c41e78bd601620f2c3bd00b1078e274853283c313a4254416989d205a20efc4e90f3102a628480a883b3142c05441d78a1a02a20acc1590151074e20e80a8839f151c05441c58aa602a20e0c551015106fe27c80a882bf057c05441bd894a02a20ddc52b015106d629480a88363149c05441a9867a09520c2c67f213d011602281848347079c11641978d4629b20c2c7cb030718f4343802a817317d42418145027a02e20c0c10b0a4a03e20aec1c70319039e17982f101cd013e0ae80a8806f071c027400f801e00da0bbc00f036900f6007803c8077003c01d407b801e01ea0b6c00f04c505ae007827282cf003c4b04165801e07620adc00f19d90556007926a82a7003c53b4145801e21820a0c00f151104f600786d48277003c4374137801e1b9209ac00f0f0504be0078bea8257003c82a4129801e291a093c00f19a504660078c568223003c642410d801e2f72085c00f194503f60078c9881f3003c56040f7801e33ba07ac00f19d103c60078c2681cf003c5e040bb801e29f2058c00f1559029e0078cbe810b021417640a5801e486a048c00f181101360078b6080872b3c0544027893e02a2007c027001e4d54021400f804e02ec0269207001e24f4021400f801e02ec02680a7152e0294422878900d2003c04881f5014e029442287892112213440a87ff008602c4054830701ce306c0958c20814b2284345404d801e005402681fb00862a5c0588fbb17aa0292026c0a7012207d42f4804c81df0b4c5e140e98cda21240168fab067e00b41278504814f009c05380ba81cf003c0b28a8081c718bc14c810b053d03865a880a881bf20fc05440d98b6602a2059c4df1e85025e2978956812b136c5e58058809f013c5e89332809f1aac45692910e8a1d1c84787b7060e068c1ba40398926146c1e040259fae3f4c2768ea68007138c00140119636041c5a14003812a004436e8181000600945338f4305ca089a008c011015203647a18095221a00e484e85d500b22bd46918add0932000c10b82270c662dbc2f286a30dba048c0b182350c8e02cc0278ac3158a2b2c564867305e2025a06cc03920a20bfc00186dd004a089c0918a66809f348c001910d20a23d0c341804f01ba03a442980e101b22afc1308f2e81b30f8c55f82611e65013e6918bff07c62d047994039a21a4144086857710d603940738af5006200e454f40038006038c0724003809e0254886811900b23d0c172859f0dba048c85e8e0500221a0c0a98d2301b2274c2b78cb91d0226fc0b3828b2182000c480802501be0b4c54540df94ba295206cc0951e860b9408c8059217a1b7409181531a461ae4429854d090e02b48fb890104520092027c09502321b74091804f117647740724095812a037c96c85690dba18c4778811909c6153484e8f43093a121a04ac0df01b2138c00886830dba117c07785690246046431892311de20a14078809502f103c622f91bf0c8d03be27186dd01be41443418e8105fe3d0c0918119137e03d206fc0df09c6038a073c6dd0489038e36e8123023222ea06fc4e301c9036627180d901ce036c06f910d13321e9c35c829f0bf21e9c32480e31175039e06c81ed09c63d0c17540e18022153c0ad40d989c6038414b898301b10386271910d20a23d0c07086b50d720a6439780e9021a039c077854d0aed039e2718f4320a21cbc070910d01d2043435a852d0d720a6429780e700221a0c05680f101fa4274088929d025e00bc07b80f90c2a16fa088c72f01c214bc29684e301ce3d0c828910d01d203c409d40fd822204ea078d051221a263407880fc82234144886863901fb17e40aa805881df030c4a68b8281d314bc34180dd035215a474092d90e560022073c6dd0245038e5fd8059042a443400886831fba171c11785c10b9a42743bf863b0cd9038627186dd02421cbc008868310a6153c2a680e30dba038419f854281c7030c06e899881c344347a18ab301b3089c00a4039a5b2153445d82090b9a)))) (q (q (ReplayFast.packedGroup 6 0x1e44023402d81e2481c2c6802c801704a405281410b1a00c400580f1005b00b484d81d3015d002e018814103b61894005906d037606d407c80b9014d002e00581db009e00f4018806b01ea02940a08129006a02c408b80a68017013c018806b01ea076c07c80b10015013e01e803100d6050405281db0252040401a80f9020e002a01ac34701d630740cd804f02b22cac0448f29049a074c01a403180aa1e3c3f88069014e076c02f8141068e029403180f105e6423c066814300e2040401840719fbe029a02fc0550f1e1fc43a3878700d2029c249810b028202940a981db0d56189407c816502ae12d4078812b087203cc0b6803d0e69015603480a70096050405281db00be1b6403880f9008e0154078405f80f601a4053804b028202940ed80f903c648cc09b804700be03c203dc1db010e030a018c031032901a608580a50282076c312807b028601a407882f3028e03e409a8531195203d40568a35060502b609385370d561e1c3c79099102a07c4215855c80d31634016833f00d210244e981f30f0d01ee0938499014a16340a081db0d5602b403d802d034e01a2056c1410c4a14c41a3873526aa02b203dc0f1024e126405281db01f201ec0ed80c381e20bcc05281c904d902b607a8017828a0992005c141014a02b400b82ef05e6002c07840ad814a16340a081290c4a05bc0888027036a040c919811902d602b407882f3021a0d2c0e4878a815b163400580ad0059005e07a81410252029c01381b52466046400b84bb02020c0c3c78815012902e636d84ab020e012c076806b01ea02c61df8126810f01e4031814e804b021c05a8024812306040488165075102b60e9872281570ea404840a39faa01647ed407d80fa0b9409e80aa812705040858673009a059c051801505ca04f431681fb11fa03c400280f9012601f4055ccf504f9028e00a804d03f6042c31680a301e2001404880f926721e341c389c9059a04fa051c04d03f6059c0a088fc80cf0d1c3188ca902ce03c40ed82f30ce6042c05280f7025248cc1898c910376029c02584930822024444c815b010a14d403381271002423c3f6908920fa07d439e81aa810b1b6c366864312f901e63168004808f16340748b3302c500f60188141014a04640ed803d046e093c078804700f206c407c8055014d01e602581db0d6203e403c83490da214d405392f10f1e205492980f480f3059408e40478282029401e824f01e208dc0ed81b502c600c40fa9287028e03e201ec0a5028200c435c86b50f9e05e4596863f008e00f40da89d312522d2c61e85fb010a46ac8f68078810b47ac03cc4db01c9011e2c680e2807b1ad4052858d0062012c3e786410c7e2cb40bc812902821ac4100803d01e203a405581ad0e460c541b485fb03a6030c2eb81e2807b05040fa804b014a05e420481db0062144435c86b10d6a0c7401e81bf0da2127452d8654807b42243c39099063a012c02385350da20d2401e404783d213d40a380b08063144435a81bb0a620014018804303b60294078804702f210240b181f5211204bc8f940478086050405282370d6a001407881db0a6200c40dd810b014e058c0fa828721124a1c3c38143213206440f48101085e28ba021c531014e14bc29881bb02163c5c01880f50d4600e2018c52f037603d429b8126802706ac8f1400f8dc20e14519817d010a083a002c063068232a40a7800502be06ec05186bb001e004c03c81d50085004e0dd815f068200c40eb86c30385003e0de81d303ad001603181410d4602b478b8341195224cc009800f000a1ab43c880b900c6053c20486690c42088c177815b0636001c9a08176800b018c1a08ca9029e10243348621027e018c1a08ca9029e0ccc002400f819e04fc03183411952053c5fa843b0026102405686a312663c5c356879101a20cdc1a48f290d96181c062809101ea003c29d804d0232029c0ed810b11be4b5408f8047020a07e4167840a81a30d0465480f5068202b478b8ca912661a8c42b88050286421c09340cf80c60b945fa8341015a012c65486db06c202a49b14005800a064408a91ef02c5004e1a08ca9015a24cc3518f170025010e0c580350d86010a05cc063068232a40a78f1104a2060c05c88b50ba502ce031804c815b018c0268063028202441a08ca900c6053c05681db0ce603d40c4908f01a502b61a0896b0a62057c01381d70146046c0e981128153026c238408783ee3f8a031c0630e9a03dc08583410c6232a407e81db014a0d0465480ac80c7076c3a680f7014a0d040af81bb246202a40e081c50d861afc35e918106720cdc11b82470cd60bbc33480c303ae021c20492bf03323b94031810102b607d418285830c1102a60dd815f0062010c05480790cce0e8405740ad88221a844eb81f0813b2c7c2d3403182be06ec0ec4013a08607c2006c0b30c62025c006801323da027424083430dc215bc01880ad0cca4d8a056c3430876033c0d4827f1fe500c60068631068615bc056809c8027027400684810c6202cc1a186e1091e28042b4816303a1003604e8631068648cc4e9804b0afa153c009806b0a6a076c04b800d006102ce04e847f0a9a15f204ec15b0bf6079c04e40af963e018a056c6e113a6012c45c86cd0da20b2c1b289390af902763188343012e0034370806b13a6012c04e80af0da2) (q (ReplayFast.packedGroup 6 0x18c44cb880b1bbe091c14c400380020014620818d168618c417883730f161ed40fa8797132e061465b4001800a0c640028879000a011400d8023004200fc8f280010086005445d80030202041c0088b4703f63f6c7908029006236ec0ba8ea88007001402288bb0046000c000803f004a0a2c01a87a900ed00d600a837f058e25b2012c005008a26c400d80031e86086c70c401b803601d40218021007e320c08391e51822006c1df8c868047006c012804500ea008a012c9e9000a00941a186830dbe37241b2803517b6184400a8977013e434405b81c1176a326a01ac03b008647943778035243e3f7a01dc03f190500d60218021007e041c6414023804600143418343007e010c0108107140a37241b28be7004a479400086df0c2200544bb809f21a202dc7768cb7176a05c40e081691d59008e0028025068600848f289b100021b7c308838306ca008c7768fa51d5a05cc6668dbe804b00144d8800304363d0a010c005007e00040108aab008a21e445d8abd03ca3f440d58aa080430004558401b800a000400d80031571006e0028043000600fc8f28c21196624cc08392f10f1e1fc4259849119910006022801b0906000400dc1b30009000600a8005008a0d1436f83890036000402d805d047636fc7768383057a05bc03b8fd50eb600844f98fe31bc22bd4040838f000e3fac38582b508a21eec0bd812d082606747f4846708e1000600283450dbe0e2400d823b008a0e0c15e816f1e860084000813321ea0642010c9b10009000600280770eb6378457a800700022d14121400180ba02d47738fd31cba3f647eb845103420ad42ac800080370014022803b012e120c1a286df07120b840398383057a006c010818f02721e9434180b700ed006e002803b068a1b7c1c483830096043c00d804105063ee40c38005068a1b7c1c4803b0506011c022809709060b840398383057a00fc7a180771362009457a875b0d2600d469c83a68083010401d401b80760104002803b01963d0c1a286df0706012c087801b008a025c24189830c76092c046869311d601da025c19b032204e40a481a48077001443c8005068a1b7c1c491af008a1c0c01d402580ee012c7c580248037001400d86df068a0e0c08a93310271012e121873100ed011e00286df01bd010e00280a1008e010c0d58b90808f001418c81b309062eb466c8fd4808b02840024043972e00fe1208004807b01d45ab403b87b601da01cc065000900d600286850262078483140319a0a04e2007c005001e4432016c9c3000900ae0f580a91ee211c2007c00509b2001435a86b900563d0c37b800f0d6a199c25184a1013900ae2f286b10a5a00ac0168bad005f001400a8b5717fa048c3028358805b00ac298802d000a01d47a182e50a5a120c35880150246299c4db402d802a2a845c88bdb02ba2cf2015c0050a5a120c7a186b1189e30e40028f4300ea048c00a8bc314ce42b4628400f9f66003c00bc00509b2120a007c00509761ac4072800d024622ea006c4d90009002e0018005802e012c00786db000a0c740158031001633cc03381bb10d22be4017803303c1002e018800d002e00140ed80a7024e0efc080802b01ee002c026823d002a05340168143102500c60938017014e00140ed800d02aa0efa015c127002e029c24881db000a1a94005802b1a4203e2015c00b001a005c78b8127000a003c36d81db005604940dd80a70d4a042c29b8038805b351c0fd875e805700342ab8092802f049c015811701c200ac007800d0a62045c1a281950286155c4cf84db002d00ae0158499001a14dc00281db0ce6002c16c80f88057076c002800b0302200c08080e0801f00342ab80050d4a002c08581db02ce19cc17988ab107621540fa87ed001e029c093907d0356058c37980f700fe056a007c00f001a155c0ed800502ce002c35282f32142040433981ed005614d426d8145226500ae007800d0aae076c002816700161a9418e867310aa446c06c814302761622007c00d0aae076c002816700161a9417990a1020219cc42a90990216049c0f88603082203e407b8043012604d40cb400d824e042c07a806b0a2e076c33980050d4a002c82e800d009a076c0028d470029003607a86d9024203d403584990216145c00281db0ce6002c07c81471006059426b852d10a614d40304005801a03c4085801500620014015800b03b6003c35186a100d6024c07b400f809a19cc0fd827d006900168f28361034604fc19e86db000a01e40438a33001e00b468d808e806b060402980ba806300ac0058031016601e4043834101ee01ac00a81db0a2e1a843398a7303f6215c84783012076201432e82ef175100c601582e5009a076c00a80f90ce607ec13e807d25ae3442016c3610d0e2bc4022803f0b9e022a015c2cd027e04f2006c02d01e2076c0318031027e0b7c01a800d0076268a006c101001a00f48f2813f05c20d840d186db0d0e0214015809b140e47ac0db9165050226741068144806b00d407b400d80c60114006403d80c603e2018c0f7006200d603181db03021a8400580aa806300c407b810100c6076c0c086730d42002c42b8805102a042c01a80f901ea046404a81ed082207c201ac33f0c62274a018c0f70016018c0ed86a1012100b601680f10c5e00140ed8673030201b4351800b0d5a) (ReplayFast.packedGroup 5 0xc0c89b82ef00de2efa00cc00d02de000c0838523002f4a5c2488bf0800f00340b78003020e148c33f820b1186064c3c6878f069220743f880670c6616e432c84b2800300542d5800f000a17940128077002e000433f820b26721e343c3881d0f2601ac0c2834900ce18cc7b280590b790006030800f03f6001401380250bca011c2d5800100d600b485e8917000d005e59285ab00ee002c0028025002a082c035803d0441003e0078005009a2ec2007c00f00162eb2007c06b0b5600140128557009201dc04c8220800b00fc0058483004601cc01083d50066007c03d80050405003603c8025001e0034030801919e60072006c05d001600ac00689c500f2009400b80e4805300a4020402b818202fc029806c800f01f4003402780be001a012c045000d008e20080308043190c233806880330084005802506ae009c331811700c201e4004802b029e18b400c402180420094030800b00f217940178051020201e40218015008e07ec183878d0ece016c01b80350096018400a802500d600ec011804f00ee082c00d40378a3e00e4146803680b700540fd85e500aa29ec01c901f009a2af2028c025001e130a021c015004a003c023804316362c945a48a6100162d5c4de81c700a2016c08084c280b714dc35181c705e24a3418190a10f0e1e3c84c88152042158421580c680a301e402e802503da009c02880c91d76085c0334009800e01840dc800880730b4c00a4031800e03940228082805301d402d4007807200a40328063090600c40408077000d020604080151936082c5ed408180ea09c400a406380c600a201ec03d167900be017804080fb3edc02c807c80ff30845d68a2f1965000600080ee80570004015400581ae001203ec0d5000901ee0cf800480f32da400240098002002203bca67000901ce45d800480e300040f5406d96de0012035c205000901a696c800480cf4274002406589ca0012031c4e30009018636b800480bf1a54002405d8d06001202dc001187101560008a8a80a700041b5404f80023142026c5f30009012e0008bc2808f000417240458d320012021c001165d01060008c4e807f2224002403b8246001201ac001188900c60028563000a00c401a8fdb08ce11a496c403580b23f52018c03907b6028a014d05100090076002800109ba003c19f86310dee052c00e81ff067e2992012c4dd0009008e007839c8043001401084dd0dae048a010cbb1000a299c26e8b9f0092136445d801b83ca3daa001c001000a002c65986d70d0631040e38b9717ce00540c68b4300060d241a592b10d9e2dbc60a85350c6a0cfc9298011102207d473d4011800a))) (q (ReplayFast.packedGroup 4 0x46002804d00da019c01392d5267207d45ad8163067e0184008400d801a24ca00dc06119e5005e0308070800f01843684003801a32da000c001000e0d1c00180150b5600140358631004a0544025820b16fe00a41104007802e005400285e50006003c0038054802f012c001c003002e29ec2d580150006005c03b820b000a009403585ab00e6006c5584017801a01840008347003248c40dd8b7f003a32cc2498017001e24cc1788673003e1d3454c8ce4803f01840068017002a01ac00083470032082c5bf801d196606ac91881bb0926003c00186a30cfe0bc43398c2100fe0d2c3b187651b3a0424082823905aa3b7c3ca81cd106e1d3c2c2858702c1007600b8001002a18c42d5834702a20064035820b16fe120c002802500ea3dd200bc061001a003c00080150c6216ac1a38151003201ac1058b7f246206ec241893305e200140128c97190607bc7ba8109020a005c02b80731ed500660068005004a01ac5f38bdb001606ac5fe848300ea402200bc20b0cfe124c35184b1096e1fa43f585850b0e42643c9881102c205fc6ce873912aa14dc05e4003801e0054000800d000a1794003800b02de000c08385230b5600641a4801d002e0c0a00ec00d02de000c291865d17fa071c4f88372803300340308005004e05bc00181070032) (q (ReplayFast.packedGroup 2 0xdc41b982cd0ab2120c4db400380020014026800f00320bc40038015009e29045ad8003001a009c46f88c302022af400d8c9b037606ac03a8013081a324c29a80090e9a005a008c001000a013400e400780320034002804d004e003c00a80010692001c29a804f0696308c008801d8f1e20542ae80751935) (ReplayFast.packedGroup 1 0x35800b000a01340008ce3000e00140268077001a009400a8001009e000c3c480110f66)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36427 : (runProg 6 (evenMask 217) (s36427,get4 s36427 0) p36427).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6439 := (m.poolC false [18, 46] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6665 := (m.poolC false [36, 51] [57] 0 0 (by decide))
  have Z6667 := (m.poolC false [36, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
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
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h4 h28 h30 h44 h56 h64 h68 h76 h80 h84 h90 h91 h98 h102 h107 h114 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s36427 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3737,(R Z7801 u98 98),(R u1 Z4 1)⟩,⟨(R u114 Z909 114),(R (R Z4578 u56 56) u120 120),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R (R Z1867 u68 68) u98 98),(R (R (R Z5500 u56 56) u91 91) u120 120),(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨Z2735,Z7082,Z2735,Z2735⟩⟩,⟨⟨Z269,(R Z4062 u91 91),Z269,Z269⟩,⟨Z1105,(R (R Z4976 u56 56) u120 120),Z1105,Z1105⟩,⟨Z2074,(R Z5713 u102 102),Z2074,Z2074⟩,⟨(R u57 Z3034 57),(R (R Z7303 u44 44) u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z440,(R Z4212 u102 102),Z440,Z440⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2334,Z6245,Z2334,Z2334⟩,⟨Z3352,(R Z7476 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R Z678 u30 30),Z4371,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1654,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1654,Z1654⟩,⟨Z2507,Z6925,Z2507,Z2507⟩,⟨Z3546,(R Z7643 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3799,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z4638 u56 56) u120 120),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z1920 u102 102),(R (R Z5569 u56 56) u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2770 u125 125),(R Z7147 u98 98),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4086 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1128,(R (R (R Z5009 u56 56) u102 102) u120 120),Z1128,Z1128⟩,⟨(R u121 Z2117 121),(R Z5748 u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7342,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z506,(R Z4262 u90 90),Z506,Z506⟩,⟨Z1464,(R (R Z5213 u91 91) u107 107),Z1464,Z1464⟩,⟨(R u62 Z2365 62),Z6439,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3390,(R Z7524 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z710 7),Z4414,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),(R (R Z5388 u90 90) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u114 (R Z2607 u98 98) 114) u122 122),Z6959,(R (R u114 (R Z2607 u98 98) 114) u122 122),(R (R u114 (R Z2607 u98 98) 114) u122 122)⟩,⟨Z3595,Z7677,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1046,(R (R Z4712 u56 56) u120 120),Z1046,Z1046⟩,⟨Z1950,(R (R Z5614 u56 56) u120 120),Z1950,Z1950⟩,⟨(R u127 Z2866 127),(R Z7195 u80 80),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z332 71),Z4114,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R (R Z5054 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2187 u98 98) u122 122),(R Z5792 u107 107),(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,⟨(R u127 Z3246 127),(R Z7384 u44 44),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u80 80),(R Z4298 u90 90),(R (R u76 (R Z598 u68 68) 76) u80 80),(R (R u76 (R Z598 u68 68) 76) u80 80)⟩,⟨(R u126 Z1536 126),Z5273,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2412,Z6655,Z2412,Z2412⟩,⟨Z3451,Z7582,Z3451,Z3451⟩⟩,⟨⟨Z762,Z4483,Z762,Z762⟩,⟨Z1777,(R Z5429 u91 91),Z1777,Z1777⟩,⟨Z2642,(R Z6998 u28 28),Z2642,Z2642⟩,⟨Z3635,Z7718,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),Z3879,(R (R u4 (R Z163 u3 3) 4) u12 12),(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,⟨Z1077,(R (R Z4934 u56 56) u120 120),Z1077,Z1077⟩,⟨(R u71 Z2016 71),(R (R Z5669 u56 56) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),(R Z7252 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R Z4162 u84 84),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨Z1222,(R Z5111 u84 84),Z1222,Z1222⟩,⟨(R u76 Z2286 76),(R (R Z5835 u56 56) u120 120),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 Z3306 126),(R Z7428 u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z641,(R (R Z4334 u91 91) u107 107),Z641,Z641⟩,⟨(R u127 Z1583 127),(R (R Z5310 u56 56) u120 120),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2478 u64 64),(R Z6893 u98 98),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3503,(R Z7606 u98 98),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z830 1),(R Z4538 u102 102),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1819,(R Z5465 u91 91),Z1819,Z1819⟩,⟨Z2663,Z7056,Z2663,Z2663⟩,⟨Z3690,(R Z7753 u28 28),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3750,(R (R Z7808 u44 44) u98 98),(R u1 Z12 1)⟩,⟨Z922,Z4583,Z922,Z922⟩,⟨Z1871,(R (R (R Z5506 u56 56) u91 91) u120 120),Z1871,Z1871⟩,⟨Z2744,(R Z7097 u28 28),Z2744,Z2744⟩⟩,⟨⟨Z290,Z4068,Z290,Z290⟩,⟨Z1112,Z4987,Z1112,Z1112⟩,⟨(R (R Z2080 u102 102) u120 120),(R (R Z5723 u102 102) u107 107),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨Z3071,Z7320,Z3071,Z3071⟩⟩,⟨⟨Z460,(R Z4220 u107 107),Z460,Z460⟩,⟨Z1353,(R Z5173 u84 84),Z1353,Z1353⟩,⟨(R Z2344 u125 125),(R Z6307 u80 80),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3359,(R Z7491 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z686,Z4382,Z686,Z686⟩,⟨(R Z1658 u80 80),(R (R Z5363 u90 90) u102 102),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2530 u50 50),Z6930,(R Z2530 u50 50),(R Z2530 u50 50)⟩,⟨Z3564,Z7654,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3818,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z976 4),Z4643,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1925,Z5593,Z1925,Z1925⟩,⟨(R u62 Z2781 62),(R Z7154 u44 44),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4091,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),Z5017,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2131 u107 107),Z5761,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u62 Z3182 62),(R Z7355 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R Z4268 u90 90),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨Z1475,(R (R Z5232 u56 56) u120 120),Z1475,Z1475⟩,⟨(R u126 Z2380 126),Z6509,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3417,Z7533,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z719 7),(R Z4434 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1717,(R Z5395 u90 90),Z1717,Z1717⟩,⟨(R (R u114 (R Z2612 u98 98) 114) u122 122),(R Z6972 u28 28),(R (R u114 (R Z2612 u98 98) 114) u122 122),(R (R u114 (R Z2612 u98 98) 114) u122 122)⟩,⟨Z3609,(R Z7694 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1053,(R (R Z4906 u84 84) u91 91),Z1053,Z1053⟩,⟨(R u7 Z1986 7),Z5628,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2935 57),Z7209,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4139 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),(R Z5068 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2207,(R (R (R Z5799 u56 56) u107 107) u120 120),Z2207,Z2207⟩,⟨(R u127 Z3256 127),(R Z7400 u80 80),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z611,(R (R (R Z4304 u56 56) u90 90) u120 120),Z611,Z611⟩,⟨Z1553,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1553,Z1553⟩,⟨(R u127 Z2430 127),Z6683,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3458,Z7586,Z3458,Z3458⟩⟩,⟨⟨Z778,(R (R Z4504 u56 56) u120 120),Z778,Z778⟩,⟨(R Z1788 u3 3),(R Z5447 u91 91),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2646,(R Z7011 u98 98),Z2646,Z2646⟩,⟨Z3647,(R Z7723 u44 44),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z194,(R Z3911 u90 90),Z194,Z194⟩,⟨Z1083,(R (R Z4941 u90 90) u102 102),Z1083,Z1083⟩,⟨(R u71 Z2022 71),Z5680,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2962 121),(R Z7267 u98 98),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4176 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1232 u120 120),(R Z5123 u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2295,(R (R Z5850 u56 56) u120 120),Z2295,Z2295⟩,⟨Z3321,(R (R Z7446 u28 28) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z649,(R Z4339 u91 91),Z649,Z649⟩,⟨(R u127 Z1595 127),(R (R Z5317 u90 90) u91 91),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2482,(R Z6897 u44 44),Z2482,Z2482⟩,⟨Z3517,Z7613,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4544 u56 56) u102 102) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u4 Z1828 4),(R Z5471 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2675,Z7062,Z2675,Z2675⟩,⟨Z3707,(R Z7760 u28 28),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3759,(R (R Z7813 u44 44) u98 98),(R u1 Z16 1)⟩,⟨(R Z938 u3 3),(R Z4596 u107 107),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1879,(R (R (R Z5539 u56 56) u102 102) u120 120),Z1879,Z1879⟩,⟨Z2755,Z7112,Z2755,Z2755⟩⟩,⟨⟨(R Z297 u102 102),Z4074,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1118,Z4994,Z1118,Z1118⟩,⟨(R u57 Z2086 57),(R Z5730 u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z7332,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u76 Z470 76),Z4228,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1363 u28 28),(R Z5188 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2348,Z6359,Z2348,Z2348⟩,⟨Z3376,Z7499,Z3376,Z3376⟩⟩,⟨⟨(R Z699 u80 80),(R Z4387 u107 107),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u1 Z1668 1),(R (R (R (R Z5370 u56 56) u90 90) u102 102) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z6937 u80 80),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3570,Z7667,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3825,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z986 4),(R (R Z4663 u56 56) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1931,(R Z5600 u102 102),Z1931,Z1931⟩,⟨(R u126 (R u114 Z2816 114) 126),Z7161,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4096,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2157 u44 44),Z5769,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u126 Z3202 126),Z7364,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4275 u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1487,(R (R Z5255 u56 56) u120 120),Z1487,Z1487⟩,⟨(R u126 Z2393 126),(R Z6547 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3427,Z7547,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z725 7),Z4450,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1735 u50 50),(R (R (R Z5409 u56 56) u90 90) u120 120),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2623,(R Z6978 u44 44),Z2623,Z2623⟩,⟨Z3614,(R Z7705 u98 98),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1064,(R Z4917 u84 84),Z1064,Z1064⟩,⟨(R u7 Z1993 7),(R (R Z5644 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2940 57),(R Z7223 u44 44),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R Z4147 u84 84) u102 102),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨Z1187,(R (R Z5084 u84 84) u90 90),Z1187,Z1187⟩,⟨(R Z2213 u44 44),(R (R (R Z5811 u56 56) u107 107) u120 120),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z7412 u80 80),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨Z621,(R Z4318 u91 91),Z621,Z621⟩,⟨Z1559,Z5290,Z1559,Z1559⟩,⟨(R u127 Z2441 127),Z6885,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3472,(R Z7591 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R Z783 u12 12),(R Z4515 u102 102),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1797,(R (R Z5454 u91 91) u102 102),Z1797,Z1797⟩,⟨Z2652,(R Z7018 u44 44),Z2652,Z2652⟩,⟨Z3661,(R (R Z7741 u28 28) u98 98),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4050 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1092,(R Z4952 u91 91),Z1092,Z1092⟩,⟨Z2031,(R (R Z5690 u56 56) u120 120),Z2031,Z2031⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7287 u44 44),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4182 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),(R (R Z5138 u84 84) u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2316,Z6051,Z2316,Z2316⟩,⟨Z3325,(R Z7455 u80 80),Z3325,Z3325⟩⟩,⟨⟨Z653,(R Z4350 u91 91),Z653,Z653⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5323 u90 90) u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2491,Z6901,Z2491,Z2491⟩,⟨Z3524,(R Z7619 u44 44),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z854 65),(R Z4556 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1837 4),(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2691 u56 56),(R Z7069 u80 80),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3713,(R Z7770 u98 98),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3764,Z7825,(R u65 Z20 65)⟩,⟨Z956,(R Z4614 u107 107),Z956,Z956⟩,⟨Z1908,(R Z5555 u107 107),Z1908,Z1908⟩,⟨Z2764,(R Z7132 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z305 7),(R Z4080 u102 102),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1124,(R (R Z5003 u102 102) u107 107),Z1124,Z1124⟩,⟨(R u57 Z2095 57),(R Z5736 u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3117,Z7336,Z3117,Z3117⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4254 u90 90) u91 91),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u76 Z1439 76),(R Z5204 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2358 62),(R Z6411 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3384,(R Z7508 u44 44),Z3384,Z3384⟩⟩,⟨⟨Z703,Z4406,Z703,Z703⟩,⟨(R u1 Z1678 1),(R Z5380 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2551 121),(R Z6941 u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3579,Z7673,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3837,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1025,(R (R Z4699 u56 56) u120 120),Z1025,Z1025⟩,⟨Z1943,(R (R (R Z5605 u56 56) u102 102) u120 120),Z1943,Z1943⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z7178 u28 28),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z328 71),Z4108,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R (R Z5039 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2166,Z5781,Z2166,Z2166⟩,⟨(R u126 Z3209 126),Z7377,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u80 80),(R Z4282 u90 90),(R (R u76 (R Z593 u68 68) 76) u80 80),(R (R u76 (R Z593 u68 68) 76) u80 80)⟩,⟨(R Z1497 u125 125),(R Z5261 u102 102),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2403,Z6579,Z2403,Z2403⟩,⟨Z3445,(R Z7568 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z748 71),Z4476,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1768,(R Z5421 u91 91),Z1768,Z1768⟩,⟨Z2635,(R (R Z6993 u28 28) u98 98),Z2635,Z2635⟩,⟨Z3619,Z7712,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3875,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1073,Z4929,Z1073,Z1073⟩,⟨(R u71 Z2007 71),(R Z5653 u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2945 57),Z7242,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4154 u84 84) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1205 u56 56),(R (R Z5095 u84 84) u91 91),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2282,Z5821,Z2282,Z2282⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7418 u80 80),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z629,(R (R Z4327 u91 91) u102 102),Z629,Z629⟩,⟨(R Z1578 u63 63),Z5296,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2463,Z6889,Z2463,Z2463⟩,⟨Z3495,(R Z7595 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u1 Z821 1),(R Z4523 u102 102),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1815 u107 107),(R (R Z5460 u91 91) u102 102),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2658,Z7026,Z2658,Z2658⟩,⟨Z3670,(R (R Z7747 u28 28) u98 98),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4056,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1100 u30 30),(R Z4959 u91 91),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2052,(R (R Z5705 u56 56) u120 120),Z2052,Z2052⟩,⟨(R u57 Z3021 57),(R (R Z7299 u80 80) u98 98),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4199,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),(R Z5150 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2323,Z6079,Z2323,Z2323⟩,⟨Z3337,(R Z7469 u80 80),Z3337,Z3337⟩⟩,⟨⟨Z665,(R (R (R Z4359 u56 56) u91 91) u120 120),Z665,Z665⟩,⟨Z1639,(R Z5335 u90 90),Z1639,Z1639⟩,⟨(R Z2503 u80 80),Z6921,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3531,(R Z7627 u44 44),Z3531,Z3531⟩⟩,⟨⟨Z869,Z4564,Z869,Z869⟩,⟨Z1852,(R (R (R Z5485 u56 56) u91 91) u120 120),Z1852,Z1852⟩,⟨(R u114 Z2706 114),(R Z7075 u80 80),(R u114 Z2706 114),(R u114 Z2706 114)⟩,⟨Z3719,Z7782,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3738,(R Z7803 u98 98),(R u1 Z5 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4579 u56 56) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1868 u68 68) u98 98),(R Z5501 u91 91),(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨Z2738,Z7084,Z2738,Z2738⟩⟩,⟨⟨Z270,(R Z4063 u91 91),Z270,Z270⟩,⟨Z1106,(R Z4980 u102 102),Z1106,Z1106⟩,⟨(R (R Z2077 u102 102) u120 120),(R (R (R Z5714 u56 56) u102 102) u120 120),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7308,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z447,Z4214,Z447,Z447⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5163 u84 84) u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2336,Z6269,Z2336,Z2336⟩,⟨Z3353,(R Z7478 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z683,Z4374,Z683,Z683⟩,⟨(R Z1655 u80 80),(R Z5356 u90 90),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u57 Z2518 57),Z6926,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3547,(R Z7646 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3801,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z969 u91 91),(R (R Z4639 u56 56) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1921 u102 102),(R (R Z5578 u56 56) u120 120),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R Z2771 u125 125),(R (R Z7148 u44 44) u98 98),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4087 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1129,(R Z5010 u102 102),Z1129,Z1129⟩,⟨(R u121 Z2119 121),(R (R (R Z5750 u56 56) u102 102) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7347,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z509,(R Z4263 u90 90),Z509,Z509⟩,⟨(R Z1469 u30 30),(R Z5218 u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2367 62),Z6469,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3412,(R Z7525 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z713 7),Z4422,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),(R Z5390 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R u114 Z2608 114) u122 122),(R Z6961 u28 28),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3596,(R Z7690 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3858,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1047,(R (R Z4722 u56 56) u120 120),Z1047,Z1047⟩,⟨Z1977,(R Z5621 u107 107),Z1977,Z1977⟩,⟨(R u127 Z2868 127),(R Z7196 u80 80),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4126 u84 84) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),(R (R Z5057 u84 84) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2188 u98 98) u122 122),(R (R (R Z5793 u56 56) u107 107) u120 120),(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,⟨(R u127 Z3247 127),Z7386,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z599,(R Z4300 u90 90),Z599,Z599⟩,⟨(R u126 Z1541 126),(R (R Z5274 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2425 u63 63),Z6665,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3452,Z7583,Z3452,Z3452⟩⟩,⟨⟨Z768,Z4488,Z768,Z768⟩,⟨Z1779,(R (R (R Z5440 u56 56) u91 91) u120 120),Z1779,Z1779⟩,⟨Z2643,Z7003,Z2643,Z2643⟩,⟨Z3642,(R Z7719 u44 44),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3881,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨Z1079,(R (R Z4937 u90 90) u91 91),Z1079,Z1079⟩,⟨(R u71 Z2018 71),Z5670,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),Z7259,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z387,(R Z4163 u84 84),Z387,Z387⟩,⟨(R Z1229 u84 84),(R (R (R Z5112 u56 56) u84 84) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u76 Z2287 76),(R (R Z5844 u56 56) u120 120),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3317,(R Z7437 u80 80),Z3317,Z3317⟩⟩,⟨⟨Z644,(R (R Z4335 u91 91) u107 107),Z644,Z644⟩,⟨(R u127 Z1588 127),(R (R Z5313 u90 90) u91 91),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6894,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3505,(R Z7607 u98 98),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z840 65),(R Z4540 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1822 4),(R Z5466 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2665,Z7059,Z2665,Z2665⟩,⟨Z3691,(R Z7754 u28 28),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3753,(R Z7809 u98 98),(R u1 Z13 1)⟩,⟨Z926,(R Z4590 u107 107),Z926,Z926⟩,⟨Z1873,(R (R Z5529 u56 56) u120 120),Z1873,Z1873⟩,⟨Z2748,Z7100,Z2748,Z2748⟩⟩,⟨⟨Z294,Z4070,Z294,Z294⟩,⟨Z1113,(R (R Z4988 u56 56) u120 120),Z1113,Z1113⟩,⟨(R Z2081 u120 120),(R Z5725 u102 102),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7322 u28 28),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R Z461 u12 12),Z4223,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1355,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1355,Z1355⟩,⟨(R Z2345 u125 125),(R Z6325 u80 80),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3372,Z7495,Z3372,Z3372⟩⟩,⟨⟨Z687,Z4383,Z687,Z687⟩,⟨Z1659,(R (R Z5365 u90 90) u102 102),Z1659,Z1659⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6931,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3566,(R Z7661 u98 98),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3821,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z980 4),Z4654,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1927,Z5594,Z1927,Z1927⟩,⟨(R u62 Z2792 62),Z7155,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4092,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),(R (R Z5018 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,Z5764,Z2136,Z2136⟩,⟨(R u62 Z3191 62),(R Z7356 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R (R Z4271 u90 90) u102 102),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨Z1481,Z5237,Z1481,Z1481⟩,⟨(R u126 Z2384 126),Z6511,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3422,(R Z7535 u44 44),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z720 7),Z4438,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1723,(R Z5399 u90 90),Z1723,Z1723⟩,⟨Z2613,(R Z6974 u98 98),Z2613,Z2613⟩,⟨Z3610,(R Z7695 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3862,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1054,(R (R Z4910 u84 84) u102 102),Z1054,Z1054⟩,⟨(R u7 Z1987 7),(R (R Z5629 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2936 57),(R Z7217 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4142 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),(R Z5069 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2209,(R Z5800 u107 107),Z2209,Z2209⟩,⟨(R u127 Z3257 127),(R Z7404 u80 80),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z615,(R Z4306 u90 90),Z615,Z615⟩,⟨Z1554,(R Z5283 u107 107),Z1554,Z1554⟩,⟨Z2431,(R Z6691 u44 44),Z2431,Z2431⟩,⟨Z3469,(R Z7588 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R Z779 u12 12),Z4506,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1790 u3 3),(R Z5450 u91 91),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2647,(R (R Z7012 u44 44) u98 98),Z2647,Z2647⟩,⟨Z3649,(R Z7727 u44 44),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3919,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1086,(R Z4942 u90 90),Z1086,Z1086⟩,⟨(R u71 Z2023 71),Z5683,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2963 121),Z7273,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5124 u56 56) u84 84) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2308,(R (R Z5863 u56 56) u120 120),Z2308,Z2308⟩,⟨Z3322,(R (R Z7447 u28 28) u80 80),Z3322,Z3322⟩⟩,⟨⟨Z650,(R Z4340 u91 91),Z650,Z650⟩,⟨(R Z1600 u91 91),(R (R (R Z5318 u90 90) u91 91) u107 107),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2485,Z6898,Z2485,Z2485⟩,⟨Z3519,(R Z7614 u44 44),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z849 65),(R Z4546 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1830,(R (R Z5473 u91 91) u107 107),Z1830,Z1830⟩,⟨Z2676,Z7063,Z2676,Z2676⟩,⟨Z3708,(R Z7762 u28 28),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3760,(R Z7817 u98 98),(R u1 Z17 1)⟩,⟨(R Z940 u3 3),(R Z4602 u107 107),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1893,Z5547,Z1893,Z1893⟩,⟨Z2757,(R Z7118 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R Z298 u102 102),Z4075,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1119,Z4995,Z1119,Z1119⟩,⟨(R u57 Z2089 57),(R Z5733 u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3105,(R Z7333 u28 28),Z3105,Z3105⟩⟩,⟨⟨Z473,Z4240,Z473,Z473⟩,⟨(R Z1364 u28 28),(R (R (R Z5190 u56 56) u84 84) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2351 62),Z6377,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3378,Z7501,Z3378,Z3378⟩⟩,⟨⟨(R Z700 u80 80),Z4390,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u1 Z1669 1),(R (R Z5371 u90 90) u102 102),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u121 Z2544 121),(R (R Z6938 u80 80) u98 98),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3572,Z7668,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3830,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z989 4),(R (R Z4664 u56 56) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1935,(R Z5601 u102 102),Z1935,Z1935⟩,⟨Z2825,(R Z7163 u44 44),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z325 71),Z4102,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),Z5032,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2159 u44 44),(R (R Z5771 u56 56) u120 120),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u126 Z3203 126),Z7367,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4276 u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1490,Z5256,Z1490,Z1490⟩,⟨(R Z2396 u102 102),(R Z6551 u28 28),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3428,(R Z7548 u44 44),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4459 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1738 u50 50),(R (R (R Z5412 u56 56) u90 90) u120 120),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨Z2629,(R Z6982 u28 28),Z2629,Z2629⟩,⟨Z3615,(R Z7706 u98 98),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3868,(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨Z1067,(R (R (R Z4918 u56 56) u84 84) u120 120),Z1067,Z1067⟩,⟨(R u7 Z1995 7),(R (R Z5647 u56 56) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2941 57),Z7225,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R Z4148 u84 84) u102 102),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨Z1193,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z1193,Z1193⟩,⟨Z2279,(R (R (R Z5814 u56 56) u107 107) u120 120),Z2279,Z2279⟩,⟨(R u127 (R Z3261 u125 125) 127),(R (R Z7413 u28 28) u80 80),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z623,(R Z4319 u91 91),Z623,Z623⟩,⟨Z1564,Z5293,Z1564,Z1564⟩,⟨(R u127 Z2443 127),(R Z6886 u80 80),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3489,(R Z7592 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z811,(R Z4516 u102 102),Z811,Z811⟩,⟨Z1803,(R (R (R Z5455 u91 91) u102 102) u107 107),Z1803,Z1803⟩,⟨Z2655,Z7022,Z2655,Z2655⟩,⟨Z3663,(R (R Z7742 u28 28) u98 98),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4051 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1095,(R Z4954 u91 91),Z1095,Z1095⟩,⟨Z2032,(R (R Z5699 u56 56) u120 120),Z2032,Z2032⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7294 u80 80),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4191 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z5139 u84 84) u102 102) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2318,Z6053,Z2318,Z2318⟩,⟨Z3326,(R (R Z7461 u80 80) u98 98),Z3326,Z3326⟩⟩,⟨⟨Z654,(R Z4354 u91 91),Z654,Z654⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2497,Z6911,Z2497,Z2497⟩,⟨Z3527,Z7621,Z3527,Z3527⟩⟩,⟨⟨(R u65 Z856 65),Z4558,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1839 u44 44),(R (R Z5479 u91 91) u107 107),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u114 Z2694 114),(R Z7070 u80 80),(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3715,(R Z7771 u98 98),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3767,Z7832,(R u65 Z21 65)⟩,⟨(R (R Z964 u84 84) u91 91),Z4623,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1911,(R (R (R Z5556 u56 56) u107 107) u120 120),Z1911,Z1911⟩,⟨(R Z2766 u125 125),Z7139,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z306 7),Z4082,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1125,(R Z5004 u102 102),Z1125,Z1125⟩,⟨(R u57 Z2099 57),(R (R (R Z5744 u56 56) u102 102) u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z3118 u122 122),Z7337,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z484,(R (R Z4255 u90 90) u91 91),Z484,Z484⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5205 u56 56) u90 90) u120 120),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2360 62),Z6425,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3385,(R Z7512 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R Z704 u80 80),Z4408,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u65 Z1698 65),(R (R Z5382 u90 90) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u114 Z2587 114),(R (R Z6942 u44 44) u80 80),(R u114 Z2587 114),(R u114 Z2587 114)⟩,⟨Z3589,(R Z7674 u44 44),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3839,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1028,(R (R Z4700 u56 56) u120 120),Z1028,Z1028⟩,⟨Z1945,(R Z5606 u102 102),Z1945,Z1945⟩,⟨(R Z2851 u63 63),Z7179,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4110 u56 56) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),Z5040,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2183 u98 98) u122 122),(R (R Z5783 u56 56) u120 120),(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,⟨(R u126 (R (R Z3210 u122 122) u125 125) 126),Z7378,(R u126 (R (R Z3210 u122 122) u125 125) 126),(R u126 (R (R Z3210 u122 122) u125 125) 126)⟩⟩,⟨⟨(R (R u76 (R Z594 u68 68) 76) u80 80),(R Z4283 u90 90),(R (R u76 (R Z594 u68 68) 76) u80 80),(R (R u76 (R Z594 u68 68) 76) u80 80)⟩,⟨(R Z1498 u125 125),(R Z5264 u102 102),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2405,(R Z6587 u44 44),Z2405,Z2405⟩,⟨Z3446,Z7572,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z749 71),(R Z4478 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1770,(R (R Z5422 u91 91) u107 107),Z1770,Z1770⟩,⟨Z2637,(R Z6994 u28 28),Z2637,Z2637⟩,⟨Z3620,Z7713,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3876,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1074,Z4930,Z1074,Z1074⟩,⟨(R u71 Z2010 71),(R Z5655 u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2946 57),(R Z7248 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4155 u84 84) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1206 u56 56),(R (R Z5097 u84 84) u91 91),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u76 Z2283 76),(R (R Z5829 u56 56) u120 120),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R (R Z7419 u44 44) u80 80),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z631,(R Z4330 u91 91),Z631,Z631⟩,⟨(R Z1579 u63 63),(R (R Z5304 u56 56) u120 120),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2469,Z6890,Z2469,Z2469⟩,⟨Z3498,(R Z7596 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z823 1),(R Z4524 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1816 u107 107),(R (R (R (R Z5461 u56 56) u91 91) u102 102) u120 120),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2659,(R Z7045 u98 98),Z2659,Z2659⟩,⟨Z3675,(R Z7749 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z247,(R Z4058 u90 90),Z247,Z247⟩,⟨(R Z1101 u30 30),(R (R (R Z4963 u56 56) u91 91) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2053 u56 56),(R Z5709 u102 102),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3022 57),(R Z7300 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4206,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),(R Z5153 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2325,Z6083,Z2325,Z2325⟩,⟨Z3339,(R (R Z7470 u44 44) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R Z675 u30 30),(R (R (R Z4360 u56 56) u91 91) u120 120),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1643,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1643,Z1643⟩,⟨(R Z2504 u80 80),(R Z6922 u28 28),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3533,Z7636,Z3533,Z3533⟩⟩,⟨⟨Z875,Z4570,Z875,Z875⟩,⟨Z1861,(R Z5486 u91 91),Z1861,Z1861⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7076 u80 80),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3722,(R Z7791 u44 44),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3739,(R (R Z7804 u44 44) u98 98),(R u1 Z6 1)⟩,⟨Z917,(R (R Z4580 u56 56) u120 120),Z917,Z917⟩,⟨(R Z1869 u68 68),(R (R (R Z5503 u56 56) u91 91) u120 120),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2740,Z7089,Z2740,Z2740⟩⟩,⟨⟨Z284,(R Z4064 u91 91),Z284,Z284⟩,⟨Z1107,Z4983,Z1107,Z1107⟩,⟨(R Z2078 u102 102),(R Z5715 u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u121 Z3046 121),Z7314,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z450,Z4215,Z450,Z450⟩,⟨(R Z1312 u28 28),(R Z5168 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2339,Z6271,Z2339,Z2339⟩,⟨Z3355,Z7489,Z3355,Z3355⟩⟩,⟨⟨Z684,Z4375,Z684,Z684⟩,⟨(R Z1656 u80 80),(R (R (R Z5360 u56 56) u90 90) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u57 Z2521 57),Z6927,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3550,(R Z7647 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3805,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z971,(R (R Z4640 u56 56) u120 120),Z971,Z971⟩,⟨(R Z1922 u102 102),(R (R Z5581 u56 56) u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2772,Z7152,Z2772,Z2772⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4088 u107 107),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u7 Z1132 7),Z5013,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7353 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z512,(R Z4266 u90 90),Z512,Z512⟩,⟨(R Z1470 u30 30),(R (R (R Z5219 u56 56) u91 91) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2368 62),Z6471,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3413,(R Z7526 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z714 7),Z4430,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1713,(R Z5393 u90 90),Z1713,Z1713⟩,⟨(R (R u114 (R Z2610 u98 98) 114) u122 122),Z6965,(R (R u114 (R Z2610 u98 98) 114) u122 122),(R (R u114 (R Z2610 u98 98) 114) u122 122)⟩,⟨Z3606,(R Z7691 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3859,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1049,(R (R Z4723 u56 56) u120 120),Z1049,Z1049⟩,⟨(R u7 Z1981 7),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 Z2869 127),(R (R Z7198 u44 44) u80 80),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z334,(R (R Z4131 u84 84) u91 91),Z334,Z334⟩,⟨(R u71 Z1171 71),(R (R Z5058 u84 84) u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2200,(R Z5794 u107 107),Z2200,Z2200⟩,⟨(R u127 Z3254 127),(R Z7398 u80 80),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z602,(R (R (R Z4302 u56 56) u90 90) u120 120),Z602,Z602⟩,⟨(R u126 Z1542 126),Z5275,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2427 u63 63),Z6667,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3454,(R Z7584 u44 44),Z3454,Z3454⟩⟩,⟨⟨Z773,(R (R Z4502 u56 56) u120 120),Z773,Z773⟩,⟨Z1782,(R (R Z5445 u91 91) u107 107),Z1782,Z1782⟩,⟨Z2644,(R Z7009 u98 98),Z2644,Z2644⟩,⟨Z3644,Z7721,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z165 u3 3) 4) u12 12),Z3899,(R (R u4 (R Z165 u3 3) 4) u12 12),(R (R u4 (R Z165 u3 3) 4) u12 12)⟩,⟨Z1080,(R Z4939 u90 90),Z1080,Z1080⟩,⟨(R u71 Z2019 71),(R Z5676 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),Z7262,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4170 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5113 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u76 Z2288 76),(R (R Z5847 u56 56) u120 120),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3318,(R Z7438 u80 80),Z3318,Z3318⟩⟩,⟨⟨Z646,(R (R Z4336 u91 91) u107 107),Z646,Z646⟩,⟨(R u127 Z1589 127),(R (R Z5315 u90 90) u91 91),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R Z2480 u44 44) u64 64),Z6895,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3506,(R (R Z7608 u44 44) u98 98),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4542 u56 56) u102 102) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1824,(R Z5469 u91 91),Z1824,Z1824⟩,⟨Z2666,(R Z7060 u98 98),Z2666,Z2666⟩,⟨Z3692,(R (R Z7755 u28 28) u44 44),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3756,(R Z7810 u98 98),(R u1 Z14 1)⟩,⟨Z932,(R Z4591 u107 107),Z932,Z932⟩,⟨Z1874,(R (R Z5533 u102 102) u107 107),Z1874,Z1874⟩,⟨Z2749,Z7101,Z2749,Z2749⟩⟩,⟨⟨(R Z295 u102 102),Z4071,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1114,(R Z4991 u102 102),Z1114,Z1114⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z5728 u102 102),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7326,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),Z4224,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1358,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1358,Z1358⟩,⟨(R Z2346 u125 125),(R Z6327 u80 80),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3373,Z7496,Z3373,Z3373⟩⟩,⟨⟨Z695,Z4384,Z695,Z695⟩,⟨(R u1 Z1663 1),(R (R Z5366 u90 90) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u114 Z2538 114) 121),(R Z6933 u80 80),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,⟨Z3568,(R (R Z7663 u44 44) u98 98),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z982 4),Z4660,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1928,(R (R Z5595 u56 56) u120 120),Z1928,Z1928⟩,⟨(R u126 (R u114 Z2803 114) 126),Z7158,(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4094,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),Z5019,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2143,(R (R Z5765 u56 56) u120 120),Z2143,Z2143⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7357 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z519 u3 3),(R (R Z4272 u90 90) u102 102),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1484,Z5243,Z1484,Z1484⟩,⟨(R u126 Z2386 126),Z6515,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3424,(R Z7540 u98 98),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z722 7),Z4439,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1725,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1725,Z1725⟩,⟨Z2619,Z6976,Z2619,Z2619⟩,⟨Z3611,Z7698,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3863,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1056,(R Z4911 u84 84),Z1056,Z1056⟩,⟨(R u7 Z1990 7),Z5630,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2938 57),Z7220,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4144 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1182,Z1182⟩,⟨(R Z2210 u44 44),(R (R (R Z5808 u56 56) u107 107) u120 120),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7405 u80 80),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z618,(R Z4314 u91 91),Z618,Z618⟩,⟨Z1555,Z5288,Z1555,Z1555⟩,⟨(R u127 Z2435 127),(R Z6695 u44 44),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3470,(R (R Z7589 u28 28) u98 98),Z3470,Z3470⟩⟩,⟨⟨(R Z780 u12 12),Z4507,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1791 u3 3),(R (R (R Z5451 u56 56) u91 91) u120 120),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2649,Z7016,Z2649,Z2649⟩,⟨Z3651,(R Z7734 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3931 u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R Z4945 u90 90),Z1088,Z1088⟩,⟨Z2024,(R (R Z5684 u56 56) u120 120),Z2024,Z2024⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7278,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5131 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2310,(R (R Z5866 u56 56) u120 120),Z2310,Z2310⟩,⟨Z3323,(R (R Z7448 u28 28) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z651,(R Z4342 u91 91),Z651,Z651⟩,⟨Z1606,(R (R Z5319 u90 90) u91 91),Z1606,Z1606⟩,⟨Z2486,Z6899,Z2486,Z2486⟩,⟨Z3521,Z7616,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z851 65),(R Z4554 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1831 4),(R (R Z5474 u91 91) u107 107),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2686,(R Z7064 u44 44),Z2686,Z2686⟩,⟨Z3710,(R (R Z7764 u28 28) u44 44),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3762,Z7821,(R (R u1 Z18 1) u3 3)⟩,⟨(R Z942 u3 3),(R (R (R Z4610 u56 56) u107 107) u120 120),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1894,(R (R Z5548 u56 56) u120 120),Z1894,Z1894⟩,⟨Z2758,Z7122,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z302 7),Z4076,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1121,(R (R Z4999 u56 56) u120 120),Z1121,Z1121⟩,⟨(R u57 Z2091 57),(R Z5734 u102 102),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3106,Z7334,Z3106,Z3106⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4243 u56 56) u120 120),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1365 u28 28),(R (R Z5193 u90 90) u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2354 62),Z6379,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3380,Z7503,Z3380,Z3380⟩⟩,⟨⟨(R Z701 u80 80),Z4391,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u1 Z1672 1),(R Z5375 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),(R Z6939 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3574,(R Z7669 u44 44),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3833,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z992 u28 28),Z4667,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1936,(R Z5603 u102 102),Z1936,Z1936⟩,⟨(R (R Z2847 u56 56) u63 63),Z7164,(R (R Z2847 u56 56) u63 63),(R (R Z2847 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z326 71),Z4104,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),(R (R Z5033 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2161,Z5772,Z2161,Z2161⟩,⟨(R u126 Z3207 126),(R Z7371 u98 98),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4278 u90 90) u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1495 u125 125),(R (R Z5259 u102 102) u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2401,(R (R Z6555 u28 28) u44 44),Z2401,Z2401⟩,⟨Z3441,Z7552,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4460 u56 56) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1765,(R Z5413 u90 90),Z1765,Z1765⟩,⟨Z2632,Z6986,Z2632,Z2632⟩,⟨Z3616,(R Z7707 u98 98),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3873,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1070,(R Z4922 u91 91),Z1070,Z1070⟩,⟨(R u7 Z1996 7),Z5648,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2943 57),Z7232,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4150 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1199,(R (R Z5086 u84 84) u90 90),Z1199,Z1199⟩,⟨Z2280,Z5819,Z2280,Z2280⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7416 u80 80),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z625,(R Z4322 u91 91),Z625,Z625⟩,⟨Z1574,Z5294,Z1574,Z1574⟩,⟨(R Z2449 u107 107),Z6887,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3491,(R (R Z7593 u28 28) u44 44),Z3491,Z3491⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4520 u102 102) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1813 u107 107),(R (R Z5456 u91 91) u102 102),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2656,(R Z7023 u44 44),Z2656,Z2656⟩,⟨Z3665,(R (R Z7743 u28 28) u98 98),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4052 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1097 u30 30),(R (R Z4955 u91 91) u102 102),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2035,(R (R Z5702 u56 56) u120 120),Z2035,Z2035⟩,⟨Z3018,(R Z7295 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z424 65),(R Z4192 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),(R (R Z5141 u84 84) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2319,Z6059,Z2319,Z2319⟩,⟨Z3328,(R (R Z7463 u80 80) u98 98),Z3328,Z3328⟩⟩,⟨⟨Z657,(R Z4356 u91 91),Z657,Z657⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5325 u90 90) u91 91),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2501,Z6919,Z2501,Z2501⟩,⟨Z3528,(R Z7623 u44 44),Z3528,Z3528⟩⟩,⟨⟨Z864,Z4559,Z864,Z864⟩,⟨Z1849,(R Z5481 u91 91),Z1849,Z1849⟩,⟨(R u114 Z2695 114),(R Z7073 u80 80),(R u114 Z2695 114),(R u114 Z2695 114)⟩,⟨Z3716,Z7776,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,(R Z7844 u44 44),(R u65 Z22 65)⟩,⟨(R Z966 u84 84),Z4630,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1914,Z5562,Z1914,Z1914⟩,⟨(R Z2767 u125 125),(R Z7145 u98 98),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z308 7),Z4083,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1126,(R Z5005 u102 102),Z1126,Z1126⟩,⟨(R u57 Z2100 57),(R Z5745 u102 102),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3119 u122 122),Z7338,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4258 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1447,(R Z5210 u91 91),Z1447,Z1447⟩,⟨(R u62 Z2362 62),Z6427,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3386,(R Z7518 u44 44),Z3386,Z3386⟩⟩,⟨⟨Z705,(R (R Z4410 u56 56) u120 120),Z705,Z705⟩,⟨(R u65 Z1700 65),(R (R Z5383 u90 90) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u114 Z2593 114),Z6947,(R u114 Z2593 114),(R u114 Z2593 114)⟩,⟨Z3591,Z7675,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3840,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1032,Z4702,Z1032,Z1032⟩,⟨Z1946,Z5609,Z1946,Z1946⟩,⟨(R u127 Z2862 127),Z7182,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4111 u56 56) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),(R (R Z5048 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2185 u122 122),Z5784,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u127 Z3243 127),(R Z7379 u44 44),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4284 u90 90),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u126 Z1530 126),(R (R (R Z5265 u56 56) u102 102) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2406,(R Z6639 u44 44),Z2406,Z2406⟩,⟨Z3447,(R Z7574 u44 44),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z751 71),(R Z4480 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1773,(R Z5427 u91 91),Z1773,Z1773⟩,⟨Z2638,(R Z6995 u28 28),Z2638,Z2638⟩,⟨Z3632,(R Z7714 u44 44),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3877,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨Z1075,Z4932,Z1075,Z1075⟩,⟨(R u71 Z2012 71),(R Z5656 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2947 57),(R (R Z7249 u28 28) u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4158 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1207 u56 56),(R (R Z5098 u84 84) u91 91),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u76 Z2284 76),(R (R Z5832 u56 56) u120 120),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3302 126),(R Z7421 u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z632,(R Z4331 u91 91),Z632,Z632⟩,⟨Z1581,(R (R Z5307 u56 56) u120 120),Z1581,Z1581⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6891 u28 28),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3500,Z7599,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z825 1),(R Z4527 u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1817 u107 107),(R (R Z5462 u91 91) u102 102),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2660,Z7047,Z2660,Z2660⟩,⟨Z3677,(R (R Z7750 u28 28) u44 44),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z267,(R Z4059 u90 90),Z267,Z267⟩,⟨(R Z1102 u30 30),(R Z4964 u91 91),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2055 u56 56),(R Z5710 u102 102),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3032 57),(R Z7301 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4208,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z5154 u56 56) u84 84) u120 120),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2330,(R Z6087 u44 44),Z2330,Z2330⟩,⟨Z3341,(R Z7474 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R Z676 u30 30),(R Z4362 u91 91),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1650,(R (R Z5341 u90 90) u102 102),Z1650,Z1650⟩,⟨(R Z2505 u80 80),Z6923,(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3534,Z7637,Z3534,Z3534⟩⟩,⟨⟨(R Z887 u50 50),Z4574,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R Z1865 u98 98),(R (R (R Z5491 u56 56) u91 91) u120 120),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2719,(R Z7077 u80 80),Z2719,Z2719⟩,⟨Z3733,(R Z7798 u98 98),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3741,(R Z7806 u98 98),(R u1 Z7 1)⟩,⟨Z919,Z4582,Z919,Z919⟩,⟨(R (R Z1870 u68 68) u98 98),(R Z5504 u91 91),(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨Z2741,Z7096,Z2741,Z2741⟩⟩,⟨⟨Z287,Z4067,Z287,Z287⟩,⟨Z1108,Z4984,Z1108,Z1108⟩,⟨(R (R Z2079 u102 102) u120 120),(R (R (R (R Z5722 u56 56) u102 102) u107 107) u120 120),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7315,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z459,Z4216,Z459,Z459⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5169 u56 56) u84 84) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2342 u125 125),(R Z6299 u80 80),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3357,Z7490,Z3357,Z3357⟩⟩,⟨⟨Z685,(R Z4379 u102 102),Z685,Z685⟩,⟨(R Z1657 u80 80),(R Z5361 u90 90),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u57 Z2522 57),(R Z6928 u44 44),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3563,(R Z7649 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3806,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z973 4),Z4642,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1923,(R (R Z5584 u56 56) u120 120),Z1923,Z1923⟩,⟨(R u62 Z2780 62),Z7153,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4090,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),Z5014,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),(R Z5759 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 Z3181 62),(R (R Z7354 u28 28) u98 98),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R Z4267 u90 90),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R Z1472 u30 30),Z5231,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2377 126),(R Z6495 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3415,(R Z7529 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z716 7),Z4431,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1714,(R (R (R Z5394 u56 56) u90 90) u120 120),Z1714,Z1714⟩,⟨(R (R u114 (R Z2611 u98 98) 114) u122 122),Z6966,(R (R u114 (R Z2611 u98 98) 114) u122 122),(R (R u114 (R Z2611 u98 98) 114) u122 122)⟩,⟨Z3608,(R Z7692 u28 28),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1051,(R (R Z4724 u56 56) u120 120),Z1051,Z1051⟩,⟨(R u7 Z1984 7),Z5625,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2874 u120 120),Z7203,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4134 u84 84),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u71 Z1172 71),(R Z5061 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2204,(R Z5798 u107 107),Z2204,Z2204⟩,⟨(R u127 Z3255 127),(R Z7399 u80 80),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z609,(R (R (R Z4303 u56 56) u90 90) u120 120),Z609,Z609⟩,⟨(R u126 Z1546 126),(R Z5281 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2429,(R Z6675 u44 44),Z2429,Z2429⟩,⟨Z3456,Z7585,Z3456,Z3456⟩⟩,⟨⟨Z774,(R (R Z4503 u56 56) u120 120),Z774,Z774⟩,⟨(R Z1787 u3 3),(R Z5446 u91 91),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2645,(R Z7010 u98 98),Z2645,Z2645⟩,⟨Z3645,Z7722,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z166 u3 3) 4) u12 12),(R Z3903 u84 84),(R (R u4 (R Z166 u3 3) 4) u12 12),(R (R u4 (R Z166 u3 3) 4) u12 12)⟩,⟨Z1082,(R Z4940 u90 90),Z1082,Z1082⟩,⟨(R u71 Z2021 71),(R (R (R Z5677 u56 56) u107 107) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2961 121),(R Z7265 u98 98),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4172 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5117 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2289 u107 107),Z5848,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3319,(R (R (R Z7445 u28 28) u80 80) u98 98),Z3319,Z3319⟩⟩,⟨⟨Z647,(R Z4338 u91 91),Z647,Z647⟩,⟨(R u127 Z1594 127),(R (R (R Z5316 u90 90) u91 91) u102 102),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2481,Z6896,Z2481,Z2481⟩,⟨Z3512,Z7612,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4543 u56 56) u102 102) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1825 4),(R (R (R Z5470 u56 56) u91 91) u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2674,Z7061,Z2674,Z2674⟩,⟨Z3696,(R (R Z7759 u28 28) u44 44),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3758,(R (R Z7812 u44 44) u98 98),(R u1 Z15 1)⟩,⟨Z935,(R Z4592 u107 107),Z935,Z935⟩,⟨Z1876,(R Z5538 u102 102),Z1876,Z1876⟩,⟨Z2751,Z7105,Z2751,Z2751⟩⟩,⟨⟨(R Z296 u102 102),Z4072,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1115,Z4992,Z1115,Z1115⟩,⟨Z2083,(R (R (R Z5729 u56 56) u102 102) u120 120),Z2083,Z2083⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7329,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u76 Z467 76),Z4227,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1362 u28 28),(R (R (R Z5187 u56 56) u84 84) u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2347 u125 125),(R (R Z6335 u44 44) u80 80),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3375,(R Z7497 u44 44),Z3375,Z3375⟩⟩,⟨⟨Z696,(R Z4386 u107 107),Z696,Z696⟩,⟨(R u1 Z1666 1),(R (R Z5369 u90 90) u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z6934 u80 80),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3569,(R Z7665 u98 98),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3824,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z983,(R (R Z4662 u56 56) u120 120),Z983,Z983⟩,⟨Z1930,(R Z5598 u102 102),Z1930,Z1930⟩,⟨(R u126 Z2807 126),(R Z7159 u44 44),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4095,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R Z5025 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2154,Z5766,Z2154,Z2154⟩,⟨(R u126 Z3201 126),(R Z7359 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4274 u90 90),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1485,(R (R Z5244 u56 56) u120 120),Z1485,Z1485⟩,⟨(R u126 Z2390 126),(R Z6545 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3425,(R (R Z7542 u44 44) u98 98),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z723 7),Z4443,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1730,(R Z5401 u90 90),Z1730,Z1730⟩,⟨Z2620,Z6977,Z2620,Z2620⟩,⟨Z3613,Z7699,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1058,(R Z4914 u84 84),Z1058,Z1058⟩,⟨(R u7 Z1992 7),(R (R Z5635 u56 56) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2939 57),Z7221,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R Z4146 u84 84) u102 102),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨Z1184,(R (R Z5074 u84 84) u90 90),Z1184,Z1184⟩,⟨(R Z2212 u44 44),(R Z5809 u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7411 u80 80),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z620,(R Z4315 u91 91),Z620,Z620⟩,⟨Z1558,(R (R Z5289 u56 56) u120 120),Z1558,Z1558⟩,⟨(R u127 Z2437 127),Z6884,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3471,(R Z7590 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z782,(R Z4514 u102 102),Z782,Z782⟩,⟨Z1792,(R Z5452 u91 91),Z1792,Z1792⟩,⟨Z2651,Z7017,Z2651,Z2651⟩,⟨Z3653,(R Z7735 u28 28),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3967,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1089,(R (R (R Z4949 u56 56) u90 90) u120 120),Z1089,Z1089⟩,⟨Z2030,Z5685,Z2030,Z2030⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7283 u44 44),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,(R (R (R Z5135 u56 56) u84 84) u120 120),Z1235,Z1235⟩,⟨Z2313,(R (R Z5869 u56 56) u120 120),Z2313,Z2313⟩,⟨Z3324,(R Z7454 u80 80),Z3324,Z3324⟩⟩,⟨⟨Z652,(R Z4343 u91 91),Z652,Z652⟩,⟨Z1614,(R (R Z5320 u90 90) u91 91),Z1614,Z1614⟩,⟨Z2488,Z6900,Z2488,Z2488⟩,⟨Z3522,Z7618,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z853 65),(R Z4555 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u4 Z1834 4),(R (R Z5476 u91 91) u107 107),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R Z2689 u50 50) u56 56),Z7066,(R (R Z2689 u50 50) u56 56),(R (R Z2689 u50 50) u56 56)⟩,⟨Z3712,(R Z7769 u98 98),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R Z7823 u44 44),(R u65 Z19 65)⟩,⟨(R Z943 u3 3),(R (R (R Z4612 u56 56) u107 107) u120 120),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1897,(R Z5552 u107 107),Z1897,Z1897⟩,⟨Z2761,(R Z7131 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z304 7),(R Z4079 u102 102),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1123,(R Z5002 u102 102),Z1123,Z1123⟩,⟨(R u57 Z2093 57),(R (R (R Z5735 u56 56) u102 102) u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3115,(R Z7335 u98 98),Z3115,Z3115⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4244 u56 56) u120 120),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1366 u28 28),(R (R Z5197 u90 90) u102 102),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u62 Z2356 62),(R Z6409 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3382,Z7506,Z3382,Z3382⟩⟩,⟨⟨(R Z702 u80 80),Z4402,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u1 Z1675 1),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2550 121),(R Z6940 u80 80),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3575,Z7671,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z35,Z3835,Z35,Z35⟩,⟨Z1023,(R (R Z4698 u56 56) u120 120),Z1023,Z1023⟩,⟨Z1937,(R Z5604 u102 102),Z1937,Z1937⟩,⟨(R Z2848 u56 56),Z7170,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z327 71),Z4107,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),Z5038,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2162 u44 44),(R (R Z5780 u56 56) u120 120),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u126 Z3208 126),(R Z7372 u98 98),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4279 u90 90) u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1496 u125 125),(R Z5260 u102 102),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2402,Z6577,Z2402,Z2402⟩,⟨Z3443,Z7567,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z746 71),Z4462,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1766,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1766,Z1766⟩,⟨Z2634,(R Z6988 u44 44),Z2634,Z2634⟩,⟨Z3618,(R (R Z7708 u44 44) u98 98),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3874,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1072,(R Z4926 u102 102),Z1072,Z1072⟩,⟨(R u7 Z1997 7),(R (R Z5650 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2944 57),(R Z7238 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4151 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1203,(R (R (R Z5093 u84 84) u91 91) u107 107),Z1203,Z1203⟩,⟨(R u76 Z2281 76),(R (R Z5820 u56 56) u120 120),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7417 u80 80),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z628,(R Z4323 u91 91),Z628,Z628⟩,⟨(R Z1577 u63 63),(R (R Z5295 u56 56) u120 120),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2454,Z6888,Z2454,Z2454⟩,⟨Z3493,(R Z7594 u28 28),Z3493,Z3493⟩⟩,⟨⟨(R u1 Z817 1),(R Z4522 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1814,(R (R Z5457 u91 91) u102 102),Z1814,Z1814⟩,⟨Z2657,Z7024,Z2657,Z2657⟩,⟨Z3668,(R (R Z7745 u28 28) u98 98),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4054,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1098 u30 30),(R Z4958 u91 91),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2041,Z5703,Z2041,Z2041⟩,⟨(R u57 Z3020 57),(R Z7298 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4195 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1250 57),(R (R (R (R Z5145 u56 56) u84 84) u102 102) u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2320,Z6077,Z2320,Z2320⟩,⟨Z3333,(R Z7468 u80 80),Z3333,Z3333⟩⟩,⟨⟨Z663,(R (R (R Z4358 u56 56) u91 91) u120 120),Z663,Z663⟩,⟨Z1637,(R Z5327 u90 90),Z1637,Z1637⟩,⟨(R Z2502 u80 80),Z6920,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3530,Z7625,Z3530,Z3530⟩⟩,⟨⟨Z866,Z4560,Z866,Z866⟩,⟨Z1850,(R Z5484 u91 91),Z1850,Z1850⟩,⟨Z2700,(R (R Z7074 u80 80) u98 98),Z2700,Z2700⟩,⟨Z3718,Z7777,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3795,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z967 u84 84) u91 91),Z4636,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1919 u102 102),(R (R Z5563 u56 56) u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2769 u125 125),(R Z7146 u98 98),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z309 7),Z4084,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1127,(R Z5008 u102 102),Z1127,Z1127⟩,⟨(R u121 Z2115 121),(R (R (R Z5747 u56 56) u102 102) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3120 u122 122),Z7340,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z493,(R Z4260 u90 90),Z493,Z493⟩,⟨Z1461,(R (R Z5211 u91 91) u102 102),Z1461,Z1461⟩,⟨(R u62 Z2364 62),(R Z6435 u44 44),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3388,Z7520,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4412 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1701 65),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u114 Z2599 114),(R Z6955 u44 44),(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3593,Z7676,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3841,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1044,(R (R Z4711 u56 56) u120 120),Z1044,Z1044⟩,⟨Z1948,Z5613,Z1948,Z1948⟩,⟨(R u127 Z2865 127),Z7185,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4112 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),(R (R Z5051 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2186 u98 98) u122 122),(R (R Z5786 u56 56) u120 120),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨(R u127 Z3245 127),Z7383,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u80 80),(R Z4294 u90 90),(R (R u76 (R Z597 u68 68) 76) u80 80),(R (R u76 (R Z597 u68 68) 76) u80 80)⟩,⟨(R u126 Z1535 126),(R Z5266 u102 102),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2408,Z6653,Z2408,Z2408⟩,⟨Z3449,(R Z7578 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R Z754 u80 80),Z4482,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1776,(R (R (R Z5428 u56 56) u91 91) u120 120),Z1776,Z1776⟩,⟨Z2640,(R Z6996 u28 28),Z2640,Z2640⟩,⟨Z3633,Z7716,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z162 u3 3) 4) u12 12),Z3878,(R (R u4 (R Z162 u3 3) 4) u12 12),(R (R u4 (R Z162 u3 3) 4) u12 12)⟩,⟨Z1076,Z4933,Z1076,Z1076⟩,⟨(R u71 Z2013 71),(R (R (R Z5660 u56 56) u102 102) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2948 57),(R Z7250 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4160 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1210,(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),Z1210,Z1210⟩,⟨Z2285,Z5833,Z2285,Z2285⟩,⟨(R u126 Z3303 126),(R Z7427 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z635,(R Z4332 u91 91),Z635,Z635⟩,⟨Z1582,Z5308,Z1582,Z1582⟩,⟨(R (R Z2477 u44 44) u64 64),Z6892,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3501,(R Z7605 u98 98),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z827 1),(R Z4528 u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1818,(R (R Z5464 u91 91) u107 107),Z1818,Z1818⟩,⟨Z2661,Z7055,Z2661,Z2661⟩,⟨Z3689,(R Z7751 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z268,(R Z4060 u90 90),Z268,Z268⟩,⟨Z1103,Z4975,Z1103,Z1103⟩,⟨Z2061,(R Z5712 u102 102),Z2061,Z2061⟩,⟨(R u57 Z3033 57),(R Z7302 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z436,(R Z4210 u102 102),Z436,Z436⟩,⟨Z1296,(R Z5155 u84 84),Z1296,Z1296⟩,⟨Z2332,(R Z6219 u44 44),Z2332,Z2332⟩,⟨Z3351,(R (R Z7475 u44 44) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R Z677 u30 30),Z4370,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1653 u80 80),(R Z5342 u90 90),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2506 u80 80),(R Z6924 u98 98),(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3545,(R Z7639 u44 44),Z3545,Z3545⟩⟩,⟨⟨(R u114 Z897 114),Z4576,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R (R Z1866 u68 68) u98 98),(R Z5499 u91 91),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨Z2725,(R (R Z7078 u44 44) u80 80),Z2725,Z2725⟩,⟨Z3735,(R (R Z7799 u44 44) u98 98),Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36427 ok36427)
