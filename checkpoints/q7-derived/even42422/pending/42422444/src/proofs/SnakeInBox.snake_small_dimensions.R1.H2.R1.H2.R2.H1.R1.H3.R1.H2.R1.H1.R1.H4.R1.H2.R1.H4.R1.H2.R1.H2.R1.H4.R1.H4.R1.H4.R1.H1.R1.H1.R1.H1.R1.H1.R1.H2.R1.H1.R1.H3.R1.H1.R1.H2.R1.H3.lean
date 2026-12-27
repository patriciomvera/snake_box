import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s37085 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342667) (lf 1130525563669954602) (lf 90117)) (node (lf 87046201075363972919820304) (lf 112155958018059) (lf 8191264177221939052564) (lf 87046201075363972919820304)) (node (lf 927851487757353094) (lf 12885606464) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 893035) (lf 1026932871938080844) (lf 893035) (lf 893035))) (node (node (lf 9740205143287027277830) (lf 3375485) (lf 6124985639985762959368) (lf 9740205143287027277830)) (node (lf 783720904639398026) (lf 774704900767711256) (lf 882806692772347936) (lf 783720904639398026)) (node (lf 6375989323) (lf 1026915279751774252) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 139646433312854) (lf 2023603) (lf 2023603))) (node (node (lf 3288473609) (lf 981870486713761803) (lf 118759604944904) (lf 3288473609)) (node (lf 3557187619) (lf 1008926169741606936) (lf 999906881764573252) (lf 3557187619)) (node (lf 9224371956933029609626) (lf 102261695397940) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2007229) (lf 1130488178260787212) (lf 2007229) (lf 2007229))) (node (node (lf 85232590831888008332066826) (lf 1116987274916986924) (lf 828759097855049740) (lf 85232590831888008332066826)) (node (lf 1581121) (lf 1026906483659014172) (lf 1581121) (lf 1581121)) (node (lf 107598678076773038304280612) (lf 981886979388637242) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277083) (lf 1130493676758532122) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597573) (lf 3473755) (lf 134703329247300) (lf 1597573)) (node (lf 2885984291) (lf 9329000532) (lf 8560009908611962896406) (lf 2885984291)) (node (lf 15638012103) (lf 139651399532616) (lf 15638012103) (lf 15638012103)) (node (lf 8523735147) (lf 9371954907919625748556) (lf 8523735147) (lf 8523735147))) (node (node (lf 1155085) (lf 85763786211339) (lf 7305586267904576503816) (lf 1155085)) (node (lf 97318390292621) (lf 12885426200) (lf 828759099465662500) (lf 97318390292621)) (node (lf 15101190349) (lf 8412580083304722071596) (lf 15101190349) (lf 15101190349)) (node (lf 8121147495) (lf 9150612004428334268512) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 12886007872) (lf 8560289124092278980616) (lf 10134659219)) (node (lf 1515671) (lf 105563585773596) (lf 1044953874094161990) (lf 1515671)) (node (lf 105785658223678075989245982) (lf 1008918473160097844) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 17249067233) (lf 1044912087619141644) (lf 17249067233) (lf 17249067233))) (node (node (lf 10477894764999764770828) (lf 119856096297012) (lf 828744804740546580) (lf 10477894764999764770828)) (node (lf 141300197695665) (lf 8486511165991677591580) (lf 141300197695665) (lf 141300197695665)) (node (lf 61029942616103) (lf 9371981919621785370682) (lf 61029942616103) (lf 61029942616103)) (node (lf 3260711) (lf 1130500274231050272) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630585349) (lf 3424613) (lf 1103509465343000646) (lf 4630585349)) (node (lf 55528894341157) (lf 136348770959446) (lf 891813891356016662) (lf 55528894341157)) (node (lf 58829979623499) (lf 14630469718) (lf 58829979623499) (lf 58829979623499)) (node (lf 1144045712428351662) (lf 1035947767908483156) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 139275) (lf 112155286503435) (lf 7305631303900850290696) (lf 139275)) (node (lf 1433647) (lf 981879282806915096) (lf 118759605190694) (lf 1433647)) (node (lf 14698569923) (lf 1026915279752036396) (lf 14698569923) (lf 14698569923)) (node (lf 141303956300009) (lf 16443179131) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 29138736029701) (lf 15301927012) (lf 8781316788803793485836) (lf 29138736029701)) (node (lf 11585104749883086422042) (lf 774704903586414620) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 193520556818464) (lf 126450683002932) (lf 193520556818464) (lf 193520556818464)) (node (lf 3514795) (lf 134702523645972) (lf 3514795) (lf 3514795))) (node (node (lf 103914386137229) (lf 102263910203450) (lf 6493974571253223391252) (lf 103914386137229)) (node (lf 14161600707) (lf 123156845821996) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 1144019866924793920) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473717) (lf 138001058660388) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221798021) (lf 3408241) (lf 5460866824533992112136) (lf 13221798021)) (node (lf 11745419427) (lf 1144037459715145824) (lf 7231844337501482516506) (lf 11745419427)) (node (lf 1495254455082893324) (lf 136354475212896) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 974899) (lf 1008926169741606998) (lf 974899) (lf 974899))) (node (node (lf 1695889) (lf 10470121500) (lf 972868788104249352) (lf 1695889)) (node (lf 1958063) (lf 1035933474257109016) (lf 972885283060613162) (lf 1958063)) (node (lf 16644833497) (lf 8412724198492798189612) (lf 16644833497) (lf 16644833497)) (node (lf 1007675) (lf 138001058430984) (lf 1007675) (lf 1007675))) (node (node (lf 10256777031044682629126) (lf 837764092583575563) (lf 972862191302819852) (lf 10256777031044682629126)) (node (lf 12953542831) (lf 7527109337371195686940) (lf 12953542831) (lf 12953542831)) (node (lf 9445746397716005191840) (lf 125351439925300) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3260687) (lf 1130494776001740822) (lf 3260687) (lf 3260687))) (node (node (lf 10805829783) (lf 105562445086784) (lf 6494019607249497178132) (lf 10805829783)) (node (lf 125907840311429) (lf 868404) (lf 125907840311429) (lf 125907840311429)) (node (lf 136904835916005) (lf 9372062987713613070400) (lf 136904835916005) (lf 136904835916005)) (node (lf 3547567) (lf 1103490771497566246) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286727) (lf 3375445) (lf 134702523875376) (lf 286727)) (node (lf 106113677893777) (lf 112157300195339) (lf 8560289130689348747284) (lf 106113677893777)) (node (lf 1035941177349128326) (lf 126456722931776) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 893029) (lf 1144026463994544204) (lf 893029) (lf 893029))) (node (node (lf 109960357789828) (lf 3473789) (lf 7305577260705321746440) (lf 109960357789828)) (node (lf 1417261) (lf 85767544340504) (lf 1044936279357980704) (lf 1417261)) (node (lf 7449862223) (lf 1144008871808237612) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 9150593986731289870426) (lf 1859795) (lf 1859795))) (node (node (lf 11879456909) (lf 1116978477548142603) (lf 7305793433487435923464) (lf 11879456909)) (node (lf 1466515) (lf 1026943867054456856) (lf 999907981276201030) (lf 1466515)) (node (lf 14832853197) (lf 1008911876090232884) (lf 14832853197) (lf 14832853197)) (node (lf 9445858999802391134396) (lf 1130494775330652172) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 120409073885339) (lf 105557411659787) (lf 882806691430170636) (lf 120409073885339)) (node (lf 175926222913568) (lf 1144000075715477532) (lf 175926222913568) (lf 175926222913568)) (node (lf 128108474425509) (lf 1144016568389894202) (lf 128108474425509) (lf 128108474425509)) (node (lf 3440925) (lf 138001058578458) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597575) (lf 3244383) (lf 14497022075) (lf 1597575)) (node (lf 6644097059) (lf 139647037456468) (lf 7231862349700968775702) (lf 6644097059)) (node (lf 14564270277) (lf 125358016593996) (lf 14564270277) (lf 14564270277)) (node (lf 69826438324327) (lf 9150621000632472748108) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 81000834017446539126980612) (lf 1138712) (lf 8559964864919107715080) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 704536) (lf 882806693040783396) (lf 97318390243469)) (node (lf 15101173905) (lf 900814489246040108) (lf 15101173905) (lf 15101173905)) (node (lf 7986798679) (lf 1117015860944126048) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403111059) (lf 13690830859) (lf 5903624713299868942348) (lf 10403111059)) (node (lf 1466535) (lf 10469687324) (lf 1071978771601277022) (lf 1466535)) (node (lf 140202833862863) (lf 1144026463994478644) (lf 140202833862863) (lf 140202833862863)) (node (lf 17248821441) (lf 693635714730115092) (lf 17248821441) (lf 17248821441))) (node (node (lf 1279039888305586188) (lf 126452897726516) (lf 8191029990041315360788) (lf 1279039888305586188)) (node (lf 4765294659) (lf 1035913683316555804) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 900825484362317888) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195179) (lf 1130514567882424352) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483200005) (lf 3359079) (lf 1130525565817438282) (lf 2483200005)) (node (lf 125905692565637) (lf 1008926169741606923) (lf 1071957876451164182) (lf 125905692565637)) (node (lf 99740291233317385855918090) (lf 868438) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7449944113) (lf 123152416637012) (lf 7449944113) (lf 7449944113))) (node (node (lf 253963) (lf 9060401176) (lf 8560009900915381501960) (lf 253963)) (node (lf 3154468903) (lf 1144008871808172056) (lf 972885282792177702) (lf 3154468903)) (node (lf 1531287650685304900) (lf 981879282807259180) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 141303956185305) (lf 1130484879457419272) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 83418980732527781374738436) (lf 15435874315) (lf 6272568601973985820684) (lf 83418980732527781374738436)) (node (lf 12550824091) (lf 774704904928591900) (lf 12550824091) (lf 12550824091)) (node (lf 123710025212121) (lf 1008926169741606964) (lf 123710025212121) (lf 123710025212121)) (node (lf 3227913) (lf 1130514567077117972) (lf 3227913) (lf 3227913))) (node (node (lf 8117414157133615939732) (lf 981886979388424203) (lf 7453205263087864905748) (lf 8117414157133615939732)) (node (lf 8338874188302428700867) (lf 136350985551916) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076843046387410583718) (lf 981890278997311552) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391803) (lf 1130512369127571492) (lf 3391803) (lf 3391803)))) (node (node (node (lf 319495) (lf 3359091) (lf 6051162634893771505672) (lf 319495)) (node (lf 1400875) (lf 1117018061242564708) (lf 7453250302382673575962) (lf 1400875)) (node (lf 14832738507) (lf 139653278580836) (lf 14832738507) (lf 14832738507)) (node (lf 811091) (lf 1117012562409111638) (lf 811091) (lf 811091))) (node (node (lf 1302663) (lf 85765396856843) (lf 828755799051681800) (lf 1302663)) (node (lf 4362477585) (lf 981896874993221656) (lf 891813893100847152) (lf 4362477585)) (node (lf 1794139) (lf 9371954890327439704108) (lf 1794139) (lf 1794139)) (node (lf 1007725) (lf 1130512367248523272) (lf 1007725) (lf 1007725))) (node (node (lf 13745439023113) (lf 94567060373548) (lf 7305631306099873546252) (lf 13745439023113)) (node (lf 1581215) (lf 837755299711893532) (lf 1581215) (lf 1581215)) (node (lf 7181492323) (lf 1144040757645852724) (lf 7181492323) (lf 7181492323)) (node (lf 3227925) (lf 138001058545686) (lf 3227925) (lf 3227925))) (node (node (lf 1302683) (lf 981890277923356683) (lf 972874286467776532) (lf 1302683)) (node (lf 1026930679425286276) (lf 109963645616186) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136355080093924) (lf 981894675970031688) (lf 136355080093924) (lf 136355080093924)) (node (lf 3211591) (lf 138003206160422) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286739) (lf 3490133) (lf 1130512369932877872) (lf 286739)) (node (lf 864779649745649808) (lf 9060401236) (lf 6051252714582900473878) (lf 864779649745649808)) (node (lf 57729259986953) (lf 112163608428616) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693613) (lf 1117004865827684428) (lf 7315693613) (lf 7315693613))) (node (node (lf 106507) (lf 3383707) (lf 5682272789415183171592) (lf 106507)) (node (lf 26941055082509) (lf 1026906483658555416) (lf 8560172043696106668064) (lf 26941055082509)) (node (lf 1958095) (lf 8412553061706957799468) (lf 1958095) (lf 1958095)) (node (lf 991349) (lf 9371972930014716657754) (lf 991349) (lf 991349))) (node (node (lf 1187977) (lf 11543830572) (lf 7453376393276635529224) (lf 1187977)) (node (lf 1387172460461703204) (lf 1035953265466703896) (lf 127557845844072) (lf 1387172460461703204)) (node (lf 14832738461) (lf 1144019866924613684) (lf 14832738461) (lf 14832738461)) (node (lf 1720444884832141422) (lf 1130500272888872972) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 8043618172539944263818) (lf 112155286732811) (lf 7453376395475658784780) (lf 8043618172539944263818)) (node (lf 12953526449) (lf 1035913683047989276) (lf 12953526449) (lf 12953526449)) (node (lf 130307497435301) (lf 8412697184591615311930) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178785) (lf 909811795379175450) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335443) (lf 3408225) (lf 138004682702958) (lf 1335443)) (node (lf 15235063971) (lf 119852807929867) (lf 7231871356900223533078) (lf 15235063971)) (node (lf 128106595131529) (lf 704596) (lf 128106595131529) (lf 128106595131529)) (node (lf 69826438324271) (lf 123151745466452) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 112710479093893) (lf 9328558104) (lf 828747002958528520) (lf 112710479093893)) (node (lf 103915460010125) (lf 15435874328) (lf 972886382169604132) (lf 103915460010125)) (node (lf 113263389507728) (lf 918828887621337132) (lf 113263389507728) (lf 113263389507728)) (node (lf 17114783975) (lf 1117018059967381604) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161240211) (lf 1138772) (lf 6493920523659648335884) (lf 14161240211)) (node (lf 1107986675349635222) (lf 10469851164) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1144037465621479630) (lf 125351037141044) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3219847) (lf 1130491477332590612) (lf 3219847) (lf 3219847))) (node (node (lf 86322065875085) (lf 136348770959412) (lf 828747003763834900) (lf 86322065875085)) (node (lf 6644359235) (lf 11543150636) (lf 6644359235) (lf 6644359235)) (node (lf 131407277777095) (lf 1035933474257272896) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457325) (lf 1130525562998865952) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000343173) (lf 3359083) (lf 134705074339934) (lf 10000343173)) (node (lf 125355399856260) (lf 1117012563684425818) (lf 8560172038198548529174) (lf 125355399856260)) (node (lf 8043708269824413548682) (lf 125358956118106) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 202317522370608) (lf 125351439925332) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 385055) (lf 125353386082328) (lf 828752500516749320) (lf 385055)) (node (lf 11879702695) (lf 125351036878872) (lf 1044953871946678310) (lf 11879702695)) (node (lf 52232641470535) (lf 1116987273641639980) (lf 52232641470535) (lf 52232641470535)) (node (lf 9445854497302812360920) (lf 1130491476527284232) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10000416900) (lf 1138794) (lf 972859992279531532) (lf 10000416900)) (node (lf 12953559227) (lf 900805692213329948) (lf 12953559227) (lf 12953559227)) (node (lf 17248821471) (lf 1117012562409111604) (lf 17248821471) (lf 17248821471)) (node (lf 3178765) (lf 1130531059751780372) (lf 3178765) (lf 3178765))) (node (node (lf 1302559) (lf 102261695397899) (lf 8781370836397368541204) (lf 1302559)) (node (lf 55531042054213) (lf 13422362676) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047274597) (lf 1008911876761583680) (lf 7047274597) (lf 7047274597)) (node (lf 3522875) (lf 1130525563267301412) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1368199) (lf 3408249) (lf 828739306377019400) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 139647037456490) (lf 972886381498515482) (lf 90067113590792198824411146)) (node (lf 14832738501) (lf 16643981418) (lf 14832738501) (lf 14832738501)) (node (lf 2023669) (lf 1117015860944044118) (lf 2023669) (lf 2023669))) (node (node (lf 1695903) (lf 864776894657298443) (lf 8191120055436793167880) (lf 1695903)) (node (lf 864788446912544912) (lf 126450682986520) (lf 1071957878195994672) (lf 864788446912544912)) (node (lf 12765696389844702937114) (lf 1035922479409578028) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2056413) (lf 1130525561388253192) (lf 2056413) (lf 2056413))) (node (node (lf 1261025489527668744) (lf 94567328825388) (lf 972867688861040652) (lf 1261025489527668744)) (node (lf 1532079) (lf 9150449837458353291292) (lf 1532079) (lf 1532079)) (node (lf 15369789603) (lf 8043645209526441345082) (lf 15369789603) (lf 15369789603)) (node (lf 3277079) (lf 1130512368188047382) (lf 3277079) (lf 3277079))) (node (node (lf 1826975) (lf 1116998270033264704) (lf 118759605043220) (lf 1826975)) (node (lf 56630151028807) (lf 125356808634426) (lf 56630151028807) (lf 56630151028807)) (node (lf 59930564976683) (lf 109958277021768) (lf 59930564976683) (lf 59930564976683)) (node (lf 3342663) (lf 1103512761730449446) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 118759067967536) (lf 1106053)) (node (lf 1008911880453079184) (lf 125353386082388) (lf 7231844335302459260950) (lf 1008911880453079184)) (node (lf 13490512069) (lf 123158724870216) (lf 13490512069) (lf 13490512069)) (node (lf 15906480301) (lf 981896876067078220) (lf 15906480301) (lf 15906480301))) (node (node (lf 1155211) (lf 3506559) (lf 6272568599774962565128) (lf 1155211)) (node (lf 11068532859376786292748) (lf 1144000075715018776) (lf 828753601907441700) (lf 11068532859376786292748)) (node (lf 14966972615) (lf 7527136367765052981292) (lf 14966972615) (lf 14966972615)) (node (lf 2040053) (lf 1144034160576118874) (lf 2040053) (lf 2040053))) (node (node (lf 1204243) (lf 425995) (lf 8781541966586139164680) (lf 1204243)) (node (lf 1515699) (lf 139646433312792) (lf 1071984267011932264) (lf 1515699)) (node (lf 69825498701911) (lf 1144024264971190324) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114783967) (lf 1130514566540247052) (lf 17114783967) (lf 17114783967))) (node (node (lf 18143888236565) (lf 9060401204) (lf 6051207677487115059220) (lf 18143888236565)) (node (lf 106115557171377) (lf 8265123215508996046876) (lf 106115557171377) (lf 106115557171377)) (node (lf 9003074083391570215076) (lf 9371927876426256826426) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195173) (lf 1103472079396962336) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1089541) (lf 3539297) (lf 1130534361507938372) (lf 1089541)) (node (lf 12013887651) (lf 9060565078) (lf 828759098526138390) (lf 12013887651)) (node (lf 128107668906121) (lf 15435874388) (lf 128107668906121) (lf 128107668906121)) (node (lf 139654017630414) (lf 136347495612500) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 7526974222789667537028) (lf 105562176487448) (lf 6125039683181291503624) (lf 7526974222789667537028)) (node (lf 8707655931444491223180) (lf 94561490010136) (lf 828759099599880230) (lf 8707655931444491223180)) (node (lf 1728595) (lf 918828889097732140) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583272) (lf 1144040757645885542) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 29139004465171) (lf 15033491552) (lf 7453151215494289850380) (lf 29139004465171)) (node (lf 32439015923739) (lf 6862963500321660567580) (lf 32439015923739) (lf 32439015923739)) (node (lf 1144037465621381278) (lf 139646433132596) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3293443) (lf 1130494775867523092) (lf 3293443) (lf 3293443))) (node (node (lf 88521223348365) (lf 864793387331960843) (lf 8191048004439824875540) (lf 88521223348365)) (node (lf 13624713411) (lf 112161729380396) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526599) (lf 981890277923536960) (lf 131407143526599) (lf 131407143526599)) (node (lf 3260721) (lf 1103475378200330276) (lf 3260721) (lf 3260721)))) (node (node (node (lf 11074117765) (lf 3506539) (lf 1103509466953613406) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 123154362876000) (lf 1044953870872936470) (lf 10847144907794593103878)) (node (lf 981897982089117834) (lf 139652607492186) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 958547) (lf 1144040757645852756) (lf 958547) (lf 958547))) (node (node (lf 1187979) (lf 136347495104523) (lf 6272640657369000624136) (lf 1187979)) (node (lf 1433771) (lf 102261695397912) (lf 8560081977201117233194) (lf 1433771)) (node (lf 12618104422856248672278) (lf 8486484153190006341676) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056315) (lf 1130496974085505032) (lf 2056315) (lf 2056315))) (node (node (lf 47830836387863) (lf 17046757502) (lf 828747003226963980) (lf 47830836387863)) (node (lf 12953559197) (lf 1026906483658752028) (lf 12953559197) (lf 12953559197)) (node (lf 15101304993) (lf 123152416636980) (lf 15101304993) (lf 15101304993)) (node (lf 3326221) (lf 720658412006014998) (lf 3326221) (lf 3326221))) (node (node (lf 2080595991) (lf 1144016568389681163) (lf 8191093040436098662420) (lf 2080595991)) (node (lf 125907571876035) (lf 14630469684) (lf 125907571876035) (lf 125907571876035)) (node (lf 8121032805) (lf 9371972915721065496640) (lf 8121032805) (lf 8121032805)) (node (lf 3440961) (lf 1130500274633703462) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9739988966106397196292) (lf 3506553) (lf 8559919828922833928200) (lf 9739988966106397196292)) (node (lf 102816082665643) (lf 1144050653854679160) (lf 7231871362397781671968) (lf 102816082665643)) (node (lf 15906480269) (lf 94563637559340) (lf 15906480269) (lf 15906480269)) (node (lf 2007219) (lf 1144039658134208598) (lf 2007219) (lf 2007219))) (node (node (lf 1140957193) (lf 85771235786780) (lf 8560081958509419560968) (lf 1140957193)) (node (lf 105564995960976) (lf 119852807929880) (lf 1044953872617766960) (lf 105564995960976)) (node (lf 122610245066907) (lf 102260353220660) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105565) (lf 1103463281961631756) (lf 2105565) (lf 2105565))) (node (node (lf 50031738724379) (lf 1026915279751708683) (lf 828755799320117260) (lf 50031738724379)) (node (lf 17114292383) (lf 918820093004709916) (lf 17114292383) (lf 17114292383)) (node (lf 59930430971941) (lf 918836584336949306) (lf 59930430971941) (lf 59930430971941)) (node (lf 3424537) (lf 1130525562327777302) (lf 3424537) (lf 3424537))) (node (node (lf 53330676293661) (lf 1026930675263766600) (lf 8560172037099036901396) (lf 53330676293661)) (node (lf 98531217785703672605851654) (lf 139650460008506) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176133265261412394) (lf 9150611991234194735176) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3195211) (lf 138001058709546) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 155653) (lf 3375437) (lf 1103509463463952426) (lf 155653)) (node (lf 87046201075363972919787536) (lf 981896874993221643) (lf 999917874464931860) (lf 87046201075363972919787536)) (node (lf 8486430125394151096454) (lf 119859653066816) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742821) (lf 1035940071327039564) (lf 7315742821) (lf 7315742821))) (node (node (lf 79174032212100) (lf 3391869) (lf 6493920521460625080328) (lf 79174032212100)) (node (lf 837765199746654346) (lf 85765396856856) (lf 891813892027105312) (lf 837765199746654346)) (node (lf 7449731147) (lf 1035922479140732972) (lf 7449731147) (lf 7449731147)) (node (lf 2056419) (lf 1144050653250650198) (lf 2056419) (lf 2056419))) (node (node (lf 3288604689) (lf 981870490002604060) (lf 999900281473581064) (lf 3288604689)) (node (lf 3557187603) (lf 1026940568519524376) (lf 1071964475802632260) (lf 3557187603)) (node (lf 9224362949183415074970) (lf 105558753935412) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1941725) (lf 1130491476795719692) (lf 1941725) (lf 1941725))) (node (node (lf 102815008792731) (lf 102258474123275) (lf 7231916387398939181068) (lf 102815008792731)) (node (lf 175926222913568) (lf 1035913683047972892) (lf 175926222913568) (lf 175926222913568)) (node (lf 107598678076771388835266596) (lf 1026922976333430842) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293467) (lf 1130494776270176282) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1138823) (lf 3490139) (lf 138001998348358) (lf 1138823)) (node (lf 6644080675) (lf 136348502523988) (lf 6272631657866327261206) (lf 6644080675)) (node (lf 13490512009) (lf 13690896460) (lf 13490512009) (lf 13490512009)) (node (lf 7449960527) (lf 1026932872340865100) (lf 7449960527) (lf 7449960527))) (node (node (lf 42334217805837) (lf 85771235328024) (lf 7453160220494521352200) (lf 42334217805837)) (node (lf 95119232770189) (lf 13422362648) (lf 7231916400593078714404) (lf 95119232770189)) (node (lf 15101190345) (lf 864785693569187884) (lf 15101190345) (lf 15101190345)) (node (lf 8121147479) (lf 9371972933313251541088) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 12886040640) (lf 8781650052977196253192) (lf 10403094675)) (node (lf 2023609) (lf 109961632350236) (lf 1071975471858434118) (lf 2023609)) (node (lf 123710025195727) (lf 1026932871938015284) (lf 123710025195727) (lf 123710025195727)) (node (lf 17249067201) (lf 1130534357749841932) (lf 17249067201) (lf 17249067201))) (node (node (lf 1279039888305635348) (lf 123154362794036) (lf 7231799298206673846292) (lf 1279039888305635348)) (node (lf 141300197630113) (lf 9150593952646429409308) (lf 141300197630113) (lf 141300197630113)) (node (lf 57731273252903) (lf 1116994970223198266) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309863) (lf 134702523744288) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409392645) (lf 3457381) (lf 1103512763877933126) (lf 1409392645)) (node (lf 10773132750418740527108) (lf 139647037456470) (lf 118759605059606) (lf 10773132750418740527108)) (node (lf 58829979639883) (lf 15033172054) (lf 58829979639883) (lf 58829979639883)) (node (lf 1144045712428351662) (lf 119853881704532) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 253969) (lf 9060384792) (lf 7453205256490795139080) (lf 253969)) (node (lf 3288719403) (lf 1026915279751708696) (lf 999900283486847014) (lf 3288719403)) (node (lf 14698569875) (lf 94565114216492) (lf 14698569875) (lf 14698569875)) (node (lf 136905775456473) (lf 138004682154094) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 46732801155093) (lf 15301640203) (lf 5903633720499123699724) (lf 46732801155093)) (node (lf 12685107355) (lf 8043555121041219354652) (lf 12685107355) (lf 12685107355)) (node (lf 193520556818464) (lf 7114244148) (lf 193520556818464) (lf 193520556818464)) (node (lf 3383707) (lf 101165002874900) (lf 3383707) (lf 3383707))) (node (node (lf 121506572181645) (lf 102263641784378) (lf 828750302298767380) (lf 121506572181645)) (node (lf 15235342531) (lf 125355869110316) (lf 15235342531) (lf 15235342531)) (node (lf 9076870068535266394310) (lf 8265123235300205346880) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3506485) (lf 1103489671851704356) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1105927) (lf 3441009) (lf 5534653800828964536328) (lf 1105927)) (node (lf 15503515811) (lf 1144037459110920203) (lf 7305631313796454940698) (lf 15503515811)) (node (lf 12249124496039062568972) (lf 126459138850916) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1007715) (lf 1026940568519524438) (lf 1007715) (lf 1007715))) (node (node (lf 1302667) (lf 774704900767711243) (lf 8191102041038283653128) (lf 1302667)) (node (lf 1450033) (lf 1116998268757737496) (lf 972886382572257322) (lf 1450033)) (node (lf 16644776136) (lf 8486511174787770613804) (lf 16644776136) (lf 16644776136)) (node (lf 2089211) (lf 1103489669972656136) (lf 2089211) (lf 2089211))) (node (node (lf 10671546515) (lf 864785690750451723) (lf 6272613637970259607564) (lf 10671546515)) (node (lf 12953542815) (lf 837755298369716252) (lf 12953542815) (lf 12953542815)) (node (lf 1859683) (lf 1117018059967332404) (lf 1859683) (lf 1859683)) (node (lf 3293455) (lf 1130496975025029142) (lf 3293455) (lf 3293455))) (node (node (lf 1319071) (lf 105562176667712) (lf 972870987932844052) (lf 1319071)) (node (lf 1026932878649893058) (lf 16643981364) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 128108608659657) (lf 918844282260521032) (lf 128108608659657) (lf 128108608659657)) (node (lf 3195205) (lf 1130512369261789222) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 155659) (lf 3391829) (lf 101166881923120) (lf 155659)) (node (lf 123705863938193) (lf 112159515033676) (lf 5903651740395191353366) (lf 123705863938193)) (node (lf 1646665) (lf 12885770304) (lf 1646665) (lf 1646665)) (node (lf 893005) (lf 981896874993303628) (lf 893005) (lf 893005))) (node (node (lf 109960827576454) (lf 3506557) (lf 972858892499451912) (lf 109960827576454)) (node (lf 26941055131685) (lf 85767678558232) (lf 1071957877122252832) (lf 26941055131685)) (node (lf 1695947) (lf 837764094328520748) (lf 1695947) (lf 1695947)) (node (lf 1859763) (lf 9371954915616207143002) (lf 1859763) (lf 1859763))) (node (node (lf 1187981) (lf 1116978478823964700) (lf 972885280778911752) (lf 1187981)) (node (lf 12550824099) (lf 1035951066443415576) (lf 1071965575314260038) (lf 12550824099)) (node (lf 14832853149) (lf 1026926274868150324) (lf 14832853149) (lf 14832853149)) (node (lf 2089087) (lf 1103475376589717516) (lf 2089087) (lf 2089087))) (node (node (lf 120409073868947) (lf 105562444922932) (lf 891813890684928012) (lf 120409073868947)) (node (lf 175926222913568) (lf 981870486714236956) (lf 175926222913568) (lf 175926222913568)) (node (lf 130307766132933) (lf 102261695627322) (lf 130307766132933) (lf 130307766132933)) (node (lf 3473693) (lf 1130511268944838682) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1204363) (lf 3318163) (lf 138003608961118) (lf 1204363)) (node (lf 11208532131) (lf 139646433132555) (lf 972867689532129302) (lf 11208532131)) (node (lf 15638012101) (lf 13691076684) (lf 15638012101) (lf 15638012101)) (node (lf 61030076833871) (lf 1117004865827848268) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 95118293082253) (lf 94560952975371) (lf 5903651732698609958920) (lf 95118293082253)) (node (lf 130304007577765) (lf 14630469656) (lf 891813892295540772) (lf 130304007577765)) (node (lf 15101141137) (lf 8486403088396713525292) (lf 15101141137) (lf 15101141137)) (node (lf 17114800375) (lf 1144037459111002208) (lf 17114800375) (lf 17114800375))) (node (node (lf 12013723795) (lf 13691347020) (lf 6051198665889813790732) (lf 12013723795)) (node (lf 1466519) (lf 119857237147676) (lf 1466519) (lf 1466519)) (node (lf 140202833862815) (lf 5772050484) (lf 140202833862815) (lf 140202833862815)) (node (lf 1157564758855778496) (lf 1130488178797658132) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 88521223397525) (lf 9329000500) (lf 8559964871516177481748) (lf 88521223397525)) (node (lf 5033730115) (lf 9371981903129110954012) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777123) (lf 9371846814931498893376) (lf 131407277777123) (lf 131407277777123)) (node (lf 3309867) (lf 118757994176544) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630683653) (lf 3408231) (lf 1103509465611436106) (lf 4630683653)) (node (lf 94569074278532) (lf 1026940568519524363) (lf 7305793441184017317910) (lf 94569074278532)) (node (lf 99740291233317385788735498) (lf 16643981398) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315726385) (lf 1117015860944044116) (lf 7315726385) (lf 7315726385))) (node (node (lf 385035) (lf 119852807421963) (lf 6125057697579801018376) (lf 385035)) (node (lf 7449468971) (lf 109955995041816) (lf 8191237165519779430438) (lf 7449468971)) (node (lf 1531287650685304852) (lf 1008900880974135340) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 141303956185273) (lf 1103464381204840456) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85771907383428) (lf 15436177510) (lf 6493929530858903093260) (lf 85771907383428)) (node (lf 12550758555) (lf 9150359765465805717532) (lf 12550758555) (lf 12550758555)) (node (lf 15101321437) (lf 1026940568519524404) (lf 15101321437) (lf 15101321437)) (node (lf 3260681) (lf 134704671129620) (lf 3260681) (lf 3260681))) (node (node (lf 8117414157133615939724) (lf 981886982677020730) (lf 972865490374623252) (lf 8117414157133615939724)) (node (lf 1613893) (lf 139649520484396) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 9150566950839874437184) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440955) (lf 1130514568150859812) (lf 3440955) (lf 3440955)))) (node (node (node (lf 581639) (lf 3391859) (lf 6124949611188743929864) (lf 581639)) (node (lf 58827831877675) (lf 1144039658134208523) (lf 882806692369694746) (lf 58827831877675)) (node (lf 15906480331) (lf 15435907174) (lf 15906480331) (lf 15906480331)) (node (lf 811059) (lf 1144034160575987798) (lf 811059) (lf 811059))) (node (node (lf 1433735) (lf 85771235524636) (lf 7305676339897124077576) (lf 1433735)) (node (lf 11215908654132681342992) (lf 119852807913496) (lf 909828291610361904) (lf 11215908654132681342992)) (node (lf 52232909840411) (lf 1026915280154820652) (lf 52232909840411) (lf 52232909840411)) (node (lf 208915397509228) (lf 1130514566271811592) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 18143619768329) (lf 94567328809004) (lf 7453205258689818394636) (lf 18143619768329)) (node (lf 2089153) (lf 9150422815860589019164) (lf 2089153) (lf 2089153)) (node (lf 106993846205060452603936802) (lf 136347495776308) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3162391) (lf 1103489670912180246) (lf 3162391) (lf 3162391))) (node (node (lf 14966579355) (lf 1026926274868150283) (lf 882806691967041556) (lf 14966579355)) (node (lf 1026932878448541828) (lf 12482936890) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108541542600) (lf 1026930672914825288) (lf 128108541542600) (lf 128108541542600)) (node (lf 3227975) (lf 1130525563401519142) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548883) (lf 3539285) (lf 909823889604427824) (lf 548883)) (node (lf 1008894837821505680) (lf 5772050443) (lf 6125039690877872898070) (lf 1008894837821505680)) (node (lf 57729259970569) (lf 13422461000) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315497005) (lf 1144026463994560588) (lf 7315497005) (lf 7315497005))) (node (node (lf 221195) (lf 3408255) (lf 5903633718300100444168) (lf 221195)) (node (lf 59926672416781) (lf 1035913683047514136) (lf 972886381901168672) (lf 59926672416781)) (node (lf 13893198023) (lf 837764095804915756) (lf 13893198023) (lf 13893198023)) (node (lf 958565) (lf 1035947768177016922) (lf 958565) (lf 958565))) (node (node (lf 11879587985) (lf 11543085067) (lf 972886380290555912) (lf 11879587985)) (node (lf 1387172460461703188) (lf 125351439925272) (lf 130856380727406) (lf 1387172460461703188)) (node (lf 1826911) (lf 981894675969933364) (lf 1826911) (lf 1826911)) (node (lf 1720444884832141406) (lf 134702523580428) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 8043618171440365453450) (lf 9060384820) (lf 972886380558991372) (lf 8043618171440365453450)) (node (lf 12953526433) (lf 85769021210652) (lf 12953526433) (lf 12953526433)) (node (lf 9003074085041039229124) (lf 8486484160886587736122) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211553) (lf 1130514567479771162) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597587) (lf 3440993) (lf 1103490773510832196) (lf 1597587)) (node (lf 11476983971) (lf 123151745466379) (lf 972868789043773462) (lf 11476983971)) (node (lf 15638143177) (lf 14630469716) (lf 15638143177) (lf 15638143177)) (node (lf 69826438291535) (lf 125351037157460) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 112711552835717) (lf 102263641554968) (lf 7305604282303086018568) (lf 112711552835717)) (node (lf 130303739076749) (lf 868376) (lf 828755801064947750) (lf 130303739076749)) (node (lf 123159128408208) (lf 8265060173910305767468) (lf 123159128408208) (lf 123159128408208)) (node (lf 2089207) (lf 1144039658134257764) (lf 2089207) (lf 2089207))) (node (node (lf 7748434236364146507923) (lf 1106006) (lf 828743704692031500) (lf 7748434236364146507923)) (node (lf 16711688377) (lf 136349911810076) (lf 16711688377) (lf 16711688377)) (node (lf 1008928926708908190) (lf 126450682986548) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3252619) (lf 1103472078591655956) (lf 3252619) (lf 3252619))) (node (node (lf 103914386186389) (lf 139647037456436) (lf 7231817312605183361044) (lf 103914386186389)) (node (lf 5570650179) (lf 102266124582956) (lf 5570650179) (lf 5570650179)) (node (lf 131407277777063) (lf 105560230494272) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522861) (lf 1103509462792863776) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074084997) (lf 3391851) (lf 134705745428584) (lf 11074084997)) (node (lf 1026915284114751620) (lf 1144034161180262490) (lf 972886381230080022) (lf 1026915284114751620)) (node (lf 927853687049044106) (lf 126458467762266) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 202317388120112) (lf 1117018059967332436) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 647199) (lf 126452897726488) (lf 7305649318299359805448) (lf 647199)) (node (lf 1450159) (lf 126450682724376) (lf 828759099868315690) (lf 1450159)) (node (lf 65427317907527) (lf 1144008871808516140) (lf 65427317907527) (lf 65427317907527)) (node (lf 9445854497302812360888) (lf 1103472077786349576) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85771907383428) (lf 16644104312) (lf 8191029985643268849676) (lf 85771907383428)) (node (lf 12685107373) (lf 85767544537116) (lf 12685107373) (lf 12685107373)) (node (lf 15101321377) (lf 1144034160575987764) (lf 15101321377) (lf 15101321377)) (node (lf 3195149) (lf 1130534358286712852) (lf 3195149) (lf 3195149))) (node (node (lf 2214846491) (lf 102263910383674) (lf 6272631656766815633428) (lf 2214846491)) (node (lf 55531042086981) (lf 13690830900) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500755045) (lf 9150593972437638709312) (lf 66527500755045) (lf 66527500755045)) (node (lf 3350935) (lf 1103509463061299236) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1630343) (lf 3424633) (lf 7305541231908302716936) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 139646433312779) (lf 828752502127362080) (lf 90068884478223274941366282)) (node (lf 15906480325) (lf 17046683754) (lf 15906480325) (lf 15906480325)) (node (lf 2056437) (lf 1144037459110920278) (lf 2056437) (lf 2056437))) (node (node (lf 1695919) (lf 918820090991050763) (lf 8560054936911655288840) (lf 1695919)) (node (lf 105564995961004) (lf 7114227736) (lf 972885283463266352) (lf 105564995961004)) (node (lf 12765696388194831515674) (lf 1116987273641803820) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2056381) (lf 1103509461182251016) (lf 2056381) (lf 2056381))) (node (node (lf 1269787) (lf 1008900883591462956) (lf 8560027917512914272268) (lf 1269787)) (node (lf 1532063) (lf 8043681221830785957916) (lf 1532063) (lf 1532063)) (node (lf 15504007363) (lf 9150449853951027707962) (lf 15504007363) (lf 15504007363)) (node (lf 3293463) (lf 1130514567211335702) (lf 3293463) (lf 3293463))) (node (node (lf 1318945) (lf 1144019866924613643) (lf 999900282278887444) (lf 1318945)) (node (lf 56630687899719) (lf 126456320278586) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030076604459) (lf 1117002666804428872) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408201) (lf 1130534359494672422) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 1130525564072607792) (lf 1138821)) (node (lf 1008911880453062800) (lf 125351037141003) (lf 7305631311597431685142) (lf 1008911880453062800)) (node (lf 119310502125765) (lf 125357748158536) (lf 119310502125765) (lf 119310502125765)) (node (lf 130307430383788) (lf 9150566957436944203852) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1269899) (lf 3539327) (lf 6493929528659879837704) (lf 1269899)) (node (lf 11068532857727317475340) (lf 11543085080) (lf 828755800930730020) (lf 11068532857727317475340)) (node (lf 16040714439) (lf 864785692092792876) (lf 16040714439) (lf 16040714439)) (node (lf 2007269) (lf 9372063002007264231514) (lf 2007269) (lf 2007269))) (node (node (lf 1543675923) (lf 1138740) (lf 8191264170624869285896) (lf 1543675923)) (node (lf 12416606375) (lf 94568469331996) (lf 972886384317087812) (lf 12416606375)) (node (lf 69825364451415) (lf 112155823800372) (lf 69825364451415) (lf 69825364451415)) (node (lf 17114718431) (lf 134704671064076) (lf 17114718431) (lf 17114718431))) (node (node (lf 18143888236557) (lf 5771788299) (lf 6124994653782087483412) (lf 18143888236557)) (node (lf 106115557171361) (lf 8412697168098940895260) (lf 106115557171361) (lf 106115557171361)) (node (lf 9003074085041038983332) (lf 1026922976736215098) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3162407) (lf 1130493677161185312) (lf 3162407) (lf 3162407)))) (node (node (node (lf 872488965) (lf 3309923) (lf 1130514570432561222) (lf 872488965)) (node (lf 15235113123) (lf 7114244107) (lf 7231916392896497319958) (lf 15235113123)) (node (lf 8560262138234951729288) (lf 868436) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139654017630382) (lf 139646433149012) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 7527046280383705464964) (lf 105557411430411) (lf 6493974564656153624584) (lf 7527046280383705464964)) (node (lf 8707709976289488486540) (lf 918828887084204056) (lf 882806693175001126) (lf 8707709976289488486540)) (node (lf 5839167571) (lf 9150503889449974857772) (lf 5839167571) (lf 5839167571)) (node (lf 1693419988264583272) (lf 9372063008604333998182) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 46732801122323) (lf 15033171979) (lf 972858892767887372) (lf 46732801122323)) (node (lf 1414197357163462698) (lf 7379472334386467536924) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 1144036915530023070) (lf 119852807929908) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3318163) (lf 1130496974890811412) (lf 3318163) (lf 3318163))) (node (node (lf 103914654638229) (lf 864793392365174842) (lf 8781343814799604269076) (lf 103914654638229)) (node (lf 14161584323) (lf 11543412780) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526567) (lf 1008911876090413120) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375413) (lf 1130496975964553252) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221601413) (lf 3539307) (lf 1130534363252768862) (lf 13221601413)) (node (lf 1324114368157466630) (lf 123152416636939) (lf 8560289131788860375062) (lf 1324114368157466630)) (node (lf 1679437) (lf 125359358771296) (lf 1679437) (lf 1679437)) (node (lf 1007735) (lf 136347495776340) (lf 1007735) (lf 1007735))) (node (node (lf 1187975) (lf 139647037456408) (lf 828753600028393480) (lf 1187975)) (node (lf 16040452267) (lf 105558753935384) (lf 882806693443436586) (lf 16040452267)) (node (lf 136904298930377) (lf 981879283881033772) (lf 136904298930377) (lf 136904298930377)) (node (lf 1040507) (lf 1130500272620437512) (lf 1040507) (lf 1040507))) (node (node (lf 10256524826167014998022) (lf 17046790270) (lf 7231817308207136849932) (lf 10256524826167014998022)) (node (lf 12684992669) (lf 1035913683047710748) (lf 12684992669) (lf 12684992669)) (node (lf 17248821465) (lf 1117015860944044084) (lf 17248821465) (lf 17248821465)) (node (lf 3162383) (lf 1130491477466808342) (lf 3162383) (lf 3162383))) (node (node (lf 6375596059) (lf 918839882200645643) (lf 828753600833699860) (lf 6375596059)) (node (lf 125907840311491) (lf 15033172020) (lf 125907840311491) (lf 125907840311491)) (node (lf 7047258185) (lf 1035933474525855808) (lf 7047258185) (lf 7047258185)) (node (lf 3473729) (lf 134702523793446) (lf 3473729) (lf 3473729)))) (node (node (node (lf 79791760533807327459983364) (lf 3539321) (lf 5534689829625983565832) (lf 79791760533807327459983364)) (node (lf 102815948431523) (lf 1144050653250650123) (lf 7305658338692754096160) (lf 102815948431523)) (node (lf 8707854107422429315212) (lf 94563771777068) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056439) (lf 1117019159478976598) (lf 2056439) (lf 2056439))) (node (node (lf 2214731789) (lf 85770967367708) (lf 882806691161735176) (lf 2214731789)) (node (lf 105564995944592) (lf 123151745466392) (lf 1071975470382039088) (lf 105564995944592)) (node (lf 122610245001371) (lf 981886979388424244) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105533) (lf 666609718919331852) (lf 2105533) (lf 2105533))) (node (node (lf 50031738740763) (lf 1026915282369413164) (lf 7453250294686092181516) (lf 50031738740763)) (node (lf 2089135) (lf 9150503880653881835548) (lf 2089135) (lf 2089135)) (node (lf 57731139018789) (lf 8043699252721969889338) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162395) (lf 1103509462121775126) (lf 3162395) (lf 3162395))) (node (node (lf 53330676293657) (lf 1117002667811340360) (lf 972886381095862292) (lf 53330676293657)) (node (lf 98531217821735768226848774) (lf 109964048269376) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 109412288167125515646877738) (lf 1144024264971468872) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3244363) (lf 1130511270018580522) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 286725) (lf 3457357) (lf 1130534359763107882) (lf 286725)) (node (lf 106113677910173) (lf 1008918473160097803) (lf 1044953870738718740) (lf 106113677910173)) (node (lf 1035937878814244998) (lf 123158187999296) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315742797) (lf 112157300260940) (lf 7315742797) (lf 7315742797))) (node (node (lf 900799099506311300) (lf 3416479) (lf 828743704423596040) (lf 900799099506311300)) (node (lf 837764100167843978) (lf 900805692213133336) (lf 118759605141536) (lf 837764100167843978)) (node (lf 6375989319) (lf 94565113954348) (lf 6375989319) (lf 6375989319)) (node (lf 2056403) (lf 8412724223781565628506) (lf 2056403) (lf 2056403))) (node (node (lf 9731940489) (lf 1035913685531148316) (lf 1044936277747367944) (lf 9731940489)) (node (lf 1532083) (lf 119853881704472) (lf 909835988728627270) (lf 1532083)) (node (lf 9224371956382669815962) (lf 105558888153140) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1941693) (lf 1103472078054785036) (lf 1941693) (lf 1941693))) (node (node (lf 102814874558611) (lf 102263909990452) (lf 972874285930905612) (lf 102814874558611)) (node (lf 21475369008) (lf 85769021194268) (lf 21475369008) (lf 21475369008)) (node (lf 107598678076773038304034852) (lf 102261695610938) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3326235) (lf 1130496975293464602) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1204359) (lf 3539291) (lf 138002266783818) (lf 1204359)) (node (lf 2886000675) (lf 136347495596043) (lf 6493992586751244533782) (lf 2886000675)) (node (lf 119310502125705) (lf 13690912844) (lf 119310502125705) (lf 119310502125705)) (node (lf 8523735143) (lf 9150611993433217990732) (lf 8523735143) (lf 8523735143))) (node (node (lf 80999653353768227677749252) (lf 1105944) (lf 972859992011096072) (lf 80999653353768227677749252)) (node (lf 130303739125901) (lf 13690830872) (lf 972874287541518372) (lf 130303739125901)) (node (lf 15101173961) (lf 9150449846254446313516) (lf 15101173961) (lf 15101173961)) (node (lf 8523800679) (lf 1035951066711900256) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013707411) (lf 13422878792) (lf 5534689831825006821388) (lf 12013707411)) (node (lf 12416508055) (lf 112160655638556) (lf 8781695123058330501190) (lf 12416508055)) (node (lf 140202833862875) (lf 112157300195380) (lf 140202833862875) (lf 140202833862875)) (node (lf 17249018081) (lf 1103464382010146836) (lf 17249018081) (lf 17249018081))) (node (node (lf 1279039888305635340) (lf 123154631229492) (lf 7305586274501646270484) (lf 1279039888305635340)) (node (lf 9445602263833815416992) (lf 9371954881531346681884) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 61029808136231) (lf 1144016568390074426) (lf 61029808136231) (lf 61029808136231)) (node (lf 3326247) (lf 138001058627616) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483134469) (lf 3506533) (lf 1130534361642156102) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 139646433148939) (lf 999900282413105174) (lf 10773348923200854310916)) (node (lf 99739700883462732043010058) (lf 15301640278) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449976937) (lf 1117012562409111636) (lf 7449976937) (lf 7449976937))) (node (node (lf 385041) (lf 5637341195) (lf 972865489569316872) (lf 385041)) (node (lf 3288719399) (lf 94565113888792) (lf 1044936279760633894) (lf 3288719399)) (node (lf 119860928987282) (lf 1116987273641623596) (lf 119860928987282) (lf 119860928987282)) (node (lf 136905775456441) (lf 1130480481410842632) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 46732801187861) (lf 15301959780) (lf 6051207673089068548108) (lf 46732801187861)) (node (lf 103916399583387) (lf 8412490002516081475612) (lf 103916399583387) (lf 103916399583387)) (node (lf 193520556818464) (lf 136347495612468) (lf 193520556818464) (lf 193520556818464)) (node (lf 3178761) (lf 138001058529300) (lf 3178761) (lf 3178761))) (node (node (lf 6936696433977169445004) (lf 102260353220619) (lf 7231844334202947633172) (lf 6936696433977169445004)) (node (lf 14161633475) (lf 126455380754476) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394278) (lf 8412697187890150195264) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522869) (lf 1130511269615927332) (lf 3522869) (lf 3522869)))) (node (node (node (lf 73735) (lf 3457393) (lf 5682227753418909384712) (lf 73735)) (node (lf 15503581351) (lf 125353386131556) (lf 972865490777276442) (lf 15503581351)) (node (lf 1495254455082844172) (lf 15301689444) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 1007699) (lf 1035947767908483158) (lf 1007699) (lf 1007699))) (node (node (lf 1433739) (lf 774704907143184412) (lf 8781397851398063046664) (lf 1433739)) (node (lf 4362477615) (lf 981894675969933336) (lf 8781541985277836836906) (lf 4362477615)) (node (lf 136354476007624) (lf 1008900881645305900) (lf 136354476007624) (lf 136354476007624)) (node (lf 2056411) (lf 1130511267736879112) (lf 2056411) (lf 2056411))) (node (node (lf 86871553228934) (lf 864785695783780396) (lf 828750301761896460) (lf 86871553228934)) (node (lf 17114341563) (lf 8043618171436002656284) (lf 17114341563) (lf 17114341563)) (node (lf 6913040483) (lf 1144039658134208564) (lf 6913040483) (lf 6913040483)) (node (lf 3326223) (lf 1130500273559961622) (lf 3326223) (lf 3326223))) (node (node (lf 14966595743) (lf 105558888153099) (lf 828759098391920660) (lf 14966595743)) (node (lf 918844288368394372) (lf 17046683700) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 136904835915977) (lf 9150503904843137646664) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227973) (lf 1130514568285077542) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 286731) (lf 3424597) (lf 138001058758704) (lf 286731)) (node (lf 123708011454621) (lf 1117004867103031372) (lf 7231817313704694988822) (lf 123708011454621)) (node (lf 57729259987013) (lf 136352327729216) (lf 57729259987013) (lf 57729259987013)) (node (lf 892973) (lf 1008918473160179788) (lf 892973) (lf 892973))) (node (node (lf 109960827576452) (lf 3539325) (lf 8191020976244990836744) (lf 109960827576452)) (node (lf 26941055131661) (lf 981870486713761816) (lf 7305793446681575456800) (lf 26941055131661)) (node (lf 1695943) (lf 837764094462738476) (lf 1695943) (lf 1695943)) (node (lf 1728691) (lf 1026940568922259546) (lf 1728691) (lf 1728691))) (node (node (lf 10805715081) (lf 1144000075715018763) (lf 8191237149027105013768) (lf 10805715081)) (node (lf 12550824083) (lf 1117015860944044056) (lf 118760813297738) (lf 12550824083)) (node (lf 15101305037) (lf 105560230330420) (lf 15101305037) (lf 15101305037)) (node (lf 69826975227999) (lf 1130496974353940492) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 6862900449933387776138) (lf 109960223064116) (lf 118759604977676) (lf 6862900449933387776138)) (node (lf 12953559225) (lf 1008892084881113116) (lf 12953559225) (lf 12953559225)) (node (lf 130307766132901) (lf 1116994970223034426) (lf 130307766132901) (lf 130307766132901)) (node (lf 3490077) (lf 1130512368456482842) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335435) (lf 3342687) (lf 134705745166440) (lf 1335435)) (node (lf 11476967587) (lf 139647305891924) (lf 8191093041535610290198) (lf 11476967587)) (node (lf 13490495625) (lf 136353133035596) (lf 13490495625) (lf 13490495625)) (node (lf 61030076833839) (lf 1144026463994724428) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 112710479126669) (lf 94567328481304) (lf 6125012661583527231496) (lf 112710479126669)) (node (lf 103915728511117) (lf 15033171992) (lf 118759605174308) (lf 103915728511117)) (node (lf 123159128408264) (lf 900814490588217388) (lf 123159128408264) (lf 123159128408264)) (node (lf 16712130791) (lf 9372063005305799114848) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 1106004) (lf 6124985642184786214924) (lf 14161207443)) (node (lf 12013854871) (lf 123155772080156) (lf 12013854871) (lf 12013854871)) (node (lf 140202699612367) (lf 119852807913524) (lf 140202699612367) (lf 140202699612367)) (node (lf 3187075) (lf 1103469879568367636) (lf 3187075) (lf 3187075))) (node (node (lf 88521223397517) (lf 136348502523956) (lf 5903651739295679725588) (lf 88521223397517)) (node (lf 6644342851) (lf 1144000075715657756) (lf 6644342851) (lf 6644342851)) (node (lf 128108608643239) (lf 9150503900445091135552) (lf 128108608643239) (lf 128108608643239)) (node (lf 3375405) (lf 134704671227936) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630814725) (lf 3228009) (lf 1130531063375659082) (lf 4630814725)) (node (lf 125355869642914) (lf 119853881704459) (lf 972885281718435862) (lf 125355869642914)) (node (lf 120410416455883) (lf 17046683734) (lf 120410416455883) (lf 120410416455883)) (node (lf 202317522370664) (lf 1144037459110920276) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 647179) (lf 119856096296984) (lf 6272631650169745866760) (lf 647179)) (node (lf 7449468967) (lf 119852807651352) (lf 972886382303821862) (lf 7449468967)) (node (lf 12544308434414017740820) (lf 1026915279752052780) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 141303956054201) (lf 1130485978969063432) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 85771907383428) (lf 1106026) (lf 7231799293808627335180) (lf 85771907383428)) (node (lf 102816351084699) (lf 9371720694350722990108) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101321433) (lf 1035947767908483124) (lf 15101321433) (lf 15101321433)) (node (lf 3293449) (lf 1130525562193559572) (lf 3293449) (lf 3293449))) (node (node (lf 8117414155484147122316) (lf 1008908580441292858) (lf 8191075026037589147668) (lf 8117414155484147122316)) (node (lf 46734412161093) (lf 12482723892) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870067985174806694) (lf 9371927879724791709760) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473723) (lf 134704671260708) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1122439) (lf 3252619) (lf 6272523563778688778248) (lf 1122439)) (node (lf 58827831894059) (lf 136347495776267) (lf 891813891624452122) (lf 58827831894059)) (node (lf 13758980237) (lf 136354877866086) (lf 13758980237) (lf 13758980237)) (node (lf 679987) (lf 1026943867054456918) (lf 679987) (lf 679987))) (node (node (lf 1695879) (lf 837755296490422283) (lf 7453250292487068925960) (lf 1695879)) (node (lf 106114751783085) (lf 123151745450008) (lf 118759605272624) (lf 106114751783085)) (node (lf 12765696389844703002698) (lf 9150611975841031946284) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2105595) (lf 134704671031304) (lf 2105595) (lf 2105595))) (node (node (lf 18143619751945) (lf 94567060389932) (lf 972865489837752332) (lf 18143619751945)) (node (lf 17114341551) (lf 864776896133988380) (lf 17114341551) (lf 17114341551)) (node (lf 15504023779) (lf 139646433312820) (lf 15504023779) (lf 15504023779)) (node (lf 3211543) (lf 1130511268676403222) (lf 3211543) (lf 3211543))) (node (node (lf 1302679) (lf 105560230330379) (lf 891813891221798932) (lf 1302679)) (node (lf 1026932878649892996) (lf 119859250413626) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 136355080093896) (lf 1117002666804412488) (lf 136355080093896) (lf 136355080093896)) (node (lf 3260743) (lf 1103509463195516966) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548899) (lf 3359063) (lf 1130514568956166192) (lf 548899)) (node (lf 1008911880453079196) (lf 119852807913483) (lf 6493974572352735019030) (lf 1008911880453079196)) (node (lf 1477237857281687620) (lf 13422477384) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 15906676941) (lf 8265123241897275113548) (lf 15906676941) (lf 15906676941))) (node (node (lf 352267) (lf 3441023) (lf 6051207670890045292552) (lf 352267)) (node (lf 59926403915789) (lf 85769020735512) (lf 999917875270238240) (lf 59926403915789)) (node (lf 14966972619) (lf 9150422824656682041388) (lf 14966972619) (lf 14966972619)) (node (lf 958549) (lf 9371981937213971415130) (lf 958549) (lf 958549))) (node (node (lf 1319057) (lf 11543863340) (lf 8191246156226359771144) (lf 1319057)) (node (lf 11363716796102272647188) (lf 1144039658134208536) (lf 1044957171689521246) (lf 11363716796102272647188)) (node (lf 53332690034775) (lf 1026930672914726964) (lf 53332690034775) (lf 53332690034775)) (node (lf 1720444884832075870) (lf 138001058463756) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 8043618172539877081226) (lf 5637570571) (lf 8781559983183671934988) (lf 8043618172539877081226)) (node (lf 12953460897) (lf 1116978477548617756) (lf 12953460897) (lf 12953460897)) (node (lf 9003074085041039229092) (lf 981886980462428218) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244321) (lf 1130525562596212762) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597603) (lf 3490145) (lf 134704671522884) (lf 1597603)) (node (lf 12013854883) (lf 123154631229526) (lf 8191102048734865047574) (lf 12013854883)) (node (lf 14564270217) (lf 15033172052) (lf 14564270217) (lf 14564270217)) (node (lf 140203773452495) (lf 126450683002964) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 112711552966797) (lf 102258473893899) (lf 7453178234893030866952) (lf 112711552966797)) (node (lf 6936768500368374268044) (lf 16643981336) (lf 7305676356389798494246) (lf 6936768500368374268044)) (node (lf 123159128375440) (lf 8412634126500250615852) (lf 123159128375440) (lf 123159128375440)) (node (lf 2023655) (lf 9372063007504822370404) (lf 2023655) (lf 2023655))) (node (node (lf 1220629) (lf 1138774) (lf 7231790286609372577804) (lf 1220629)) (node (lf 16644571321) (lf 139648446742556) (lf 16644571321) (lf 16644571321)) (node (lf 1144037465621479582) (lf 7114227764) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3260675) (lf 1130493676355878932) (lf 3260675) (lf 3260675))) (node (node (lf 103914386186381) (lf 139646432870411) (lf 7305604288900155785236) (lf 103914386186381)) (node (lf 6644392003) (lf 105564659515436) (lf 6644392003) (lf 6644392003)) (node (lf 135805324288199) (lf 1116998268757901376) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178801) (lf 1130534359092019232) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221568645) (lf 3441003) (lf 134706148081774) (lf 13221568645)) (node (lf 125355869642884) (lf 1144034160575987723) (lf 8191246163922941165590) (lf 125355869642884)) (node (lf 981897982156300426) (lf 14630600794) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 974965) (lf 1144039658134208596) (lf 974965) (lf 974965))) (node (node (lf 647215) (lf 9060565016) (lf 972867688592605192) (lf 647215)) (node (lf 16040468655) (lf 136347495333912) (lf 7453277332776530870314) (lf 16040468655)) (node (lf 52232641372183) (lf 8265123224305089069100) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445854497302812229816) (lf 1130493675550572552) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10470203524) (lf 16643981323) (lf 8559964867118130970636) (lf 10470203524)) (node (lf 12685107357) (lf 981870486713958428) (lf 12685107357) (lf 12685107357)) (node (lf 141302345490593) (lf 1026943867054456884) (lf 141302345490593) (lf 141302345490593)) (node (lf 3244301) (lf 1130488178931875862) (lf 3244301) (lf 3244301))) (node (node (lf 2214846487) (lf 1116994970222805003) (lf 6493992585651732906004) (lf 2214846487)) (node (lf 97926090784102505085681668) (lf 688180) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8121032807) (lf 9371954901322555981888) (lf 8121032807) (lf 8121032807)) (node (lf 3375425) (lf 1130534359360454692) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1122313) (lf 3449251) (lf 7453115184498247565320) (lf 1122313)) (node (lf 90068884532267570048622602) (lf 139647305891946) (lf 972867690203217952) (lf 90068884532267570048622602)) (node (lf 13758931085) (lf 139654620758136) (lf 13758931085) (lf 13758931085)) (node (lf 2007267) (lf 125351439925334) (lf 2007267) (lf 2007267))) (node (node (lf 7600842271574581133446) (lf 85770967351324) (lf 828759097586614280) (lf 7600842271574581133446)) (node (lf 97318457409680) (lf 136347495596056) (lf 8191237171017337569328) (lf 97318457409680)) (node (lf 104576584825607806998102042) (lf 1144008871808679980) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2105589) (lf 1130531058946473992) (lf 2105589) (lf 2105589))) (node (node (lf 32437673631771) (lf 1008900883859898412) (lf 828753600296828940) (lf 32437673631771)) (node (lf 2089147) (lf 918820091662532636) (lf 2089147) (lf 2089147)) (node (lf 15504007331) (lf 8043681238323460374586) (lf 15504007331) (lf 15504007331)) (node (lf 3326231) (lf 134704671146006) (lf 3326231) (lf 3326231))) (node (node (lf 35736342732825) (lf 109960223162440) (lf 972885281584218132) (lf 35736342732825)) (node (lf 56630687883331) (lf 12483117114) (lf 56630687883331) (lf 56630687883331)) (node (lf 109412288176133265261609034) (lf 981894677043822664) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3457353) (lf 1103478677137915946) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1103509463866605616) (lf 1204357)) (node (lf 1335331) (lf 126452897726548) (lf 972865490508840982) (lf 1335331)) (node (lf 110514274869385) (lf 13422641224) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 1008918473831350348) (lf 1957999) (lf 1957999))) (node (node (lf 1400971) (lf 9059893259) (lf 828744803935240200) (lf 1400971)) (node (lf 11068532859376786243596) (lf 426008) (lf 972870989006585892) (lf 11068532859376786243596)) (node (lf 16040845519) (lf 864785692227010604) (lf 16040845519) (lf 16040845519)) (node (lf 2023543) (lf 8486529217773582450784) (lf 2023543) (lf 2023543))) (node (node (lf 1812111379) (lf 12482723851) (lf 999917873659625480) (lf 1812111379)) (node (lf 12416606359) (lf 10469408796) (lf 972888583474593862) (lf 12416606359)) (node (lf 69825364451359) (lf 112155958018100) (lf 69825364451359) (lf 69825364451359)) (node (lf 9445881521099734106334) (lf 1130525561656688652) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 15944730714125) (lf 9328836660) (lf 6272568606372032331796) (lf 15944730714125)) (node (lf 106115557105825) (lf 981870487788011548) (lf 106115557105825) (lf 106115557105825)) (node (lf 1892455) (lf 9150611983537613340730) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 1130494776672829472) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409359877) (lf 3375461) (lf 134704671539270) (lf 1409359877)) (node (lf 8338730055520019054755) (lf 136347495612423) (lf 972874286601994262) (lf 8338730055520019054755)) (node (lf 1663051) (lf 16643981396) (lf 1663051) (lf 1663051)) (node (lf 131407076245678) (lf 1008926169741606996) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7527046286980976582794) (lf 105562444922904) (lf 828750301493461000) (lf 7527046286980976582794)) (node (lf 8707709974640019669132) (lf 94563637493784) (lf 891813892429758502) (lf 8707709974640019669132)) (node (lf 6107603027) (lf 94563772039212) (lf 6107603027) (lf 6107603027)) (node (lf 206716307161204) (lf 1144050653250650218) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 29139004497941) (lf 15033524320) (lf 8191020978444014092300) (lf 29139004497941)) (node (lf 1414197357163462682) (lf 7527046286976412385308) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 1843297) (lf 123151745466420) (lf 1843297) (lf 1843297)) (node (lf 3449251) (lf 1103478675661520916) (lf 3449251) (lf 3449251))) (node (node (lf 103914654638221) (lf 918836583665713163) (lf 6125039689778361270292) (lf 103914654638221)) (node (lf 15235326147) (lf 11543429164) (lf 15235326147) (lf 15235326147)) (node (lf 127008828350631) (lf 105560230510656) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391797) (lf 1103478676735262756) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 1103512766159634536) (lf 11074183301)) (node (lf 1324114368627269638) (lf 1117015860944044043) (lf 6272613645666841002010) (lf 1324114368627269638)) (node (lf 42336231399437) (lf 126458870415456) (lf 42336231399437) (lf 42336231399437)) (node (lf 974947) (lf 139646433312852) (lf 974947) (lf 974947))) (node (node (lf 1302673) (lf 139647305891864) (lf 7231871349203642138632) (lf 1302673)) (node (lf 1433767) (lf 105558888153112) (lf 891813892698193962) (lf 1433767)) (node (lf 136354476007624) (lf 9150566939844758159404) (lf 136354476007624) (lf 136354476007624)) (node (lf 1007723) (lf 134702523547656) (lf 1007723) (lf 1007723))) (node (node (lf 84023517438318590189256710) (lf 94561490010123) (lf 7305604284502109274124) (lf 84023517438318590189256710)) (node (lf 864795044787617948) (lf 1116978477548339228) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15101272225) (lf 1144037459110920244) (lf 15101272225) (lf 15101272225)) (node (lf 3211535) (lf 1103472078725873686) (lf 3211535) (lf 3211535))) (node (node (lf 6375596055) (lf 105562176651328) (lf 7305658332095684329492) (lf 6375596055)) (node (lf 125907840344261) (lf 15301640244) (lf 125907840344261) (lf 125907840344261)) (node (lf 8121032777) (lf 1116998268758081600) (lf 8121032777) (lf 8121032777)) (node (lf 3506497) (lf 138001058676774) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9740205138888510980100) (lf 3187075) (lf 5682263782215928414216) (lf 9740205138888510980100)) (node (lf 102816082649251) (lf 1144050654123114616) (lf 7231916398394055458848) (lf 102816082649251)) (node (lf 1695823) (lf 981879282806980652) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 1144040757645852758) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 85767678558219) (lf 891813890416492552) (lf 3288473613)) (node (lf 1466419) (lf 125351037157400) (lf 909834889216999492) (lf 1466419)) (node (lf 9224371956933029675210) (lf 1026922976333217844) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2007277) (lf 1130484879725854732) (lf 2007277) (lf 2007277))) (node (node (lf 50031738707987) (lf 1035922481624170540) (lf 972870987395973132) (lf 50031738707987)) (node (lf 2089119) (lf 85767679016988) (lf 2089119) (lf 2089119)) (node (lf 59930162274341) (lf 918836585679126586) (lf 59930162274341) (lf 59930162274341)) (node (lf 3195163) (lf 1130534358420930582) (lf 3195163) (lf 3195163))) (node (node (lf 87045020344130017658339344) (lf 112155823800331) (lf 8191246162823429537812) (lf 87045020344130017658339344)) (node (lf 98531217821735768159698950) (lf 112163071557696) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 109412288176132714901618730) (lf 9372062992111659581512) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3260747) (lf 1130512369530224682) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 548869) (lf 3490125) (lf 101166881873968) (lf 548869)) (node (lf 123705863954589) (lf 1026932871938015243) (lf 1071975468502990868) (lf 123705863954589)) (node (lf 1035941177416278150) (lf 125357211287616) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7315742765) (lf 1117004865827668044) (lf 7315742765) (lf 7315742765))) (node (node (lf 900799099506311300) (lf 3441021) (lf 7231790284410349322248) (lf 900799099506311300)) (node (lf 837765199679471754) (lf 918820090991050776) (lf 999900283084193824) (lf 837765199679471754)) (node (lf 7449731143) (lf 1116987273641361452) (lf 7449731143) (lf 7449731143)) (node (lf 2056371) (lf 1008926170412744794) (lf 2056371) (lf 2056371))) (node (node (lf 10805715085) (lf 85769020735499) (lf 1071957875511640072) (lf 10805715085)) (node (lf 1466531) (lf 1144034160575987736) (lf 118760544862278) (lf 1466531)) (node (lf 15101305051) (lf 981890277923356724) (lf 15101305051) (lf 15101305051)) (node (lf 1810621) (lf 1130493675819008012) (lf 1810621) (lf 1810621))) (node (node (lf 120407060603027) (lf 105562176487476) (lf 8560081960708442816524) (lf 120407060603027)) (node (lf 21475368992) (lf 1116978477548601372) (lf 21475368992) (lf 21475368992)) (node (lf 128108474425541) (lf 1116994970223018042) (lf 128108474425541) (lf 128108474425541)) (node (lf 3375389) (lf 1130500273828397082) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335431) (lf 3211615) (lf 16443441336) (lf 1335431)) (node (lf 3422871587) (lf 136348770959444) (lf 828752501456273430) (lf 3422871587)) (node (lf 128106595147913) (lf 119860458373196) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927727) (lf 1035940071595622476) (lf 7449927727) (lf 7449927727))) (node (node (lf 81000833945388945089052676) (lf 196619) (lf 8191029983444245594120) (lf 81000833945388945089052676)) (node (lf 103915728511141) (lf 688152) (lf 8560081973902582349860) (lf 103915728511141)) (node (lf 13758963857) (lf 9371810775139363586092) (lf 13758963857) (lf 13758963857)) (node (lf 8523800663) (lf 9371981940512506298464) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161191059) (lf 13422911560) (lf 5682263784414951669772) (lf 14161191059)) (node (lf 16577405095) (lf 10469670940) (lf 1044957173837004894) (lf 16577405095)) (node (lf 123710025195679) (lf 1117004865827602484) (lf 123710025195679) (lf 123710025195679)) (node (lf 17249018049) (lf 1130485979774369812) (lf 17249018049) (lf 17249018049))) (node (node (lf 1279038238836817932) (lf 125351036878859) (lf 972859992816402452) (lf 1279038238836817932)) (node (lf 1597507) (lf 1026906484061798428) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 9372062984415078187066) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162411) (lf 1130512368859136032) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630618117) (lf 3539301) (lf 134704671572042) (lf 4630618117)) (node (lf 125905692565667) (lf 1008926172358901850) (lf 1044936278686892054) (lf 125905692565667)) (node (lf 99740291179273090748661770) (lf 15435874390) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449976881) (lf 1144034160575987796) (lf 7449976881) (lf 7449976881))) (node (node (lf 647185) (lf 9328820248) (lf 8191075019440519381000) (lf 647185)) (node (lf 7449485359) (lf 1116987273641295896) (lf 1071957877524906022) (lf 7449485359)) (node (lf 46734814781461) (lf 1144008871808499756) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775325369) (lf 1103463281693196296) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 46732801122309) (lf 15436144742) (lf 6124994649384040972300) (lf 46732801122309)) (node (lf 12550824107) (lf 8486276978811053899804) (lf 12550824107) (lf 12550824107)) (node (lf 23623114784) (lf 139646433148980) (lf 23623114784) (lf 23623114784)) (node (lf 3211529) (lf 1103489670777962516) (lf 3211529) (lf 3211529))) (node (node (lf 8117288054694580748428) (lf 102263910219834) (lf 7305631310497920057364) (lf 8117288054694580748428)) (node (lf 15235375299) (lf 11543593004) (lf 15235375299) (lf 15235375299)) (node (lf 8781695141208057757862) (lf 8486484164185122619456) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359035) (lf 1103490771363348516) (lf 3359035) (lf 3359035)))) (node (node (node (lf 188423) (lf 3482023) (lf 5903588682303826657288) (lf 188423)) (node (lf 1035923583015338118) (lf 125351439925259) (lf 828753601236353050) (lf 1035923583015338118)) (node (lf 13758980293) (lf 136354743648356) (lf 13758980293) (lf 13758980293)) (node (lf 1007667) (lf 119853881704534) (lf 1007667) (lf 1007667))) (node (node (lf 1695883) (lf 85770967089180) (lf 6494019600652427411464) (lf 1695883)) (node (lf 4362477613) (lf 1026930672914726936) (lf 882806693846089776) (lf 4362477613)) (node (lf 136354476007624) (lf 9150593961442522431532) (lf 136354476007624) (lf 136354476007624)) (node (lf 2056379) (lf 1103490769484300296) (lf 2056379) (lf 2056379))) (node (node (lf 18143619768341) (lf 918828887084204043) (lf 7231844329804901122060) (lf 18143619768341)) (node (lf 1581231) (lf 8412553052910864777244) (lf 1581231) (lf 1581231)) (node (lf 7181475939) (lf 126450951569460) (lf 7181475939) (lf 7181475939)) (node (lf 3195157) (lf 134702523662358) (lf 3195157) (lf 3195157))) (node (node (lf 10671579287) (lf 105562445103168) (lf 7305703368091958116372) (lf 10671579287)) (node (lf 8412634141899923931268) (lf 105565599039546) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835899593) (lf 109956934828104) (lf 136904835899593) (lf 136904835899593)) (node (lf 3162439) (lf 134704671277094) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548875) (lf 3473749) (lf 1103489672657010736) (lf 548875)) (node (lf 123708011454609) (lf 1144026463994478603) (lf 7305604289999667413014) (lf 123708011454609)) (node (lf 40136939708425) (lf 139650862661696) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693645) (lf 112157300277324) (lf 7315693645) (lf 7315693645))) (node (node (lf 1138699) (lf 3359103) (lf 8559955857719852957704) (lf 1138699)) (node (lf 24741897609229) (lf 1008892084880637976) (lf 8191237162221244547104) (lf 24741897609229)) (node (lf 1827023) (lf 8043618180232095678508) (lf 1827023) (lf 1827023)) (node (lf 9224480056518695862450) (lf 9150612001129799385178) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11879456905) (lf 11543085063) (lf 8560172030501967134728) (lf 11879456905)) (node (lf 29140480991253) (lf 1144037459110920216) (lf 122060287705182) (lf 29140480991253)) (node (lf 15101304989) (lf 1116998268757737524) (lf 15101304989) (lf 15101304989)) (node (lf 14093884496544902529118) (lf 1103478675124649996) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8043492070650799079562) (lf 109955995041803) (lf 1071957875780075532) (lf 8043492070650799079562)) (node (lf 12953559201) (lf 1026906483659030556) (lf 12953559201) (lf 12953559201)) (node (lf 128108474179749) (lf 1144016568389910586) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522845) (lf 909811794976522266) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597579) (lf 3375457) (lf 130854232694894) (lf 1597579)) (node (lf 12013838499) (lf 119855827861590) (lf 828753600967917590) (lf 12013838499)) (node (lf 119310502109321) (lf 139651667968076) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826438324303) (lf 9372062994310682837068) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 95118293049477) (lf 9060122648) (lf 6272586614173472079880) (lf 95118293049477)) (node (lf 130304007577741) (lf 15301640216) (lf 972885282657959972) (lf 130304007577741)) (node (lf 1008919579920498832) (lf 9371846803936382615596) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2040055) (lf 9371981942711529554020) (lf 2040055) (lf 2040055))) (node (node (lf 12013756563) (lf 688139) (lf 6272559594774731063308) (lf 12013756563)) (node (lf 1368215) (lf 125354795368476) (lf 1368215) (lf 1368215)) (node (lf 140202699612319) (lf 123151745450036) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195139) (lf 720657312494387220) (lf 3195139) (lf 3195139))) (node (node (lf 103914654638235) (lf 136347495333899) (lf 6272586620770541846548) (lf 103914654638235)) (node (lf 5033746499) (lf 9372062967922403770396) (lf 5033746499) (lf 5033746499)) (node (lf 135805726957799) (lf 981890277923520576) (lf 135805726957799) (lf 135805726957799)) (node (lf 3440941) (lf 138003206111264) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9463472261) (lf 3342697) (lf 1130534361910591562) (lf 9463472261)) (node (lf 1026915284114751620) (lf 1117012562409111563) (lf 8191237156723686408214) (lf 1026915284114751620)) (node (lf 120410282221763) (lf 123159932829786) (lf 120410282221763) (lf 120410282221763)) (node (lf 1657385143260479536) (lf 1035953265466703956) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 253959) (lf 123154631229464) (lf 6493992579054663139336) (lf 253959)) (node (lf 11879702699) (lf 123151745187864) (lf 999917875672891430) (lf 11879702699)) (node (lf 1531287650685190164) (lf 94565114232876) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 136904835801273) (lf 1130488177992351752) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10470203538) (lf 868363) (lf 7453160222693544607756) (lf 10470203538)) (node (lf 9224218816401005428890) (lf 864776894657495068) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123710025179297) (lf 119853881704500) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326217) (lf 1103509461987557396) (lf 3326217) (lf 3326217))) (node (node (lf 8117414157133615890572) (lf 1026922976333217803) (lf 8560009907512451268628) (lf 8117414157133615890572)) (node (lf 55530505183301) (lf 12885426228) (lf 55530505183301) (lf 55530505183301)) (node (lf 1908841) (lf 8486511185782886891584) (lf 1908841) (lf 1908841)) (node (lf 3506491) (lf 1103503965503078436) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1237127) (lf 3375481) (lf 6493884492663606050824) (lf 1237127)) (node (lf 58827831861283) (lf 136348770959466) (lf 118759605092378) (lf 58827831861283)) (node (lf 112713566560397) (lf 139653412798566) (lf 112713566560397) (lf 112713566560397)) (node (lf 111830139851395718072385586) (lf 123152416637014) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1433759) (lf 837755301926486044) (lf 972870987127537672) (lf 1433759)) (node (lf 106114751766673) (lf 125351037141016) (lf 1044936280431722544) (lf 106114751766673)) (node (lf 12765696389844703002650) (lf 9371972904725949218860) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2056429) (lf 138003205914632) (lf 2056429) (lf 2056429))) (node (node (lf 1261025489527685140) (lf 94563771711499) (lf 828752500785184780) (lf 1261025489527685140)) (node (lf 17114341535) (lf 8486367050803601473564) (lf 17114341535) (lf 17114341535)) (node (lf 15369789635) (lf 1144050653250650164) (lf 15369789635) (lf 15369789635)) (node (lf 3227927) (lf 1103490770423824406) (lf 3227927) (lf 3227927))) (node (node (lf 14966579351) (lf 1116998268757737483) (lf 909828289731313684) (lf 14966579351)) (node (lf 47834058006599) (lf 123157785346106) (lf 47834058006599) (lf 47834058006599)) (node (lf 136355080077512) (lf 1144024264971288648) (lf 136355080077512) (lf 136355080077512)) (node (lf 3293511) (lf 1130531060959739942) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 134704671359024) (lf 77978150488493595035746308)) (node (lf 8265006124671624773776) (lf 123154631229524) (lf 828750302432985110) (lf 8265006124671624773776)) (node (lf 1477237857281687560) (lf 119860189937736) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 15906676909) (lf 8412697194487219961932) (lf 15906676909) (lf 15906676909))) (node (node (lf 614411) (lf 3473791) (lf 6124994647185017716744) (lf 614411)) (node (lf 11068532859376786292772) (lf 1116978477548142616) (lf 1044953871544025120) (lf 11068532859376786292772)) (node (lf 16040714443) (lf 7379562415175108132908) (lf 16040714443) (lf 16040714443)) (node (lf 958517) (lf 1117012562409242714) (lf 958517) (lf 958517))) (node (node (lf 1450129) (lf 1105972) (lf 8560181037701221892104) (lf 1450129)) (node (lf 1387172460461588500) (lf 126450951569432) (lf 1071978769453793374) (lf 1387172460461588500)) (node (lf 69825498701915) (lf 109958276907060) (lf 69825498701915) (lf 69825498701915)) (node (lf 17249067247) (lf 1130512367516958732) (lf 17249067247) (lf 17249067247))) (node (node (lf 1286173) (lf 9328820276) (lf 5903633724897170210836) (lf 1286173)) (node (lf 17248559265) (lf 1144000075715493916) (lf 17248559265) (lf 17248559265)) (node (lf 9003056068993060733092) (lf 9150566947541339553850) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277089) (lf 1130534358689366042) (lf 3277089) (lf 3277089)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 1103509465208782916) (lf 7158066364012550996100)) (node (lf 15235080355) (lf 125353386082390) (lf 6494019608349008805910) (lf 15235080355)) (node (lf 15638012041) (lf 15301640276) (lf 15638012041) (lf 15638012041)) (node (lf 140203773452463) (lf 7114244180) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 6346382602072256233604) (lf 102263909990424) (lf 8781343808202534502408) (lf 6346382602072256233604)) (node (lf 8707709976289488486564) (lf 17046683672) (lf 8781415882289246978086) (lf 8707709976289488486564)) (node (lf 123158994157712) (lf 8486421102795223040044) (lf 123158994157712) (lf 123158994157712)) (node (lf 2039929) (lf 1117019159479009382) (lf 2039929) (lf 2039929))) (node (node (lf 29138736029715) (lf 14630871130) (lf 7305577262904345001996) (lf 29138736029715)) (node (lf 1531963) (lf 774704901304713244) (lf 1531963) (lf 1531963)) (node (lf 9371954918371161129118) (lf 136347495596084) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3285391) (lf 1103473178103300116) (lf 3285391) (lf 3285391))) (node (node (lf 121506572230797) (lf 864793392096739386) (lf 972862191839690772) (lf 121506572230797)) (node (lf 13356277955) (lf 109962706092076) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 1144019866924777536) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211569) (lf 1130494776941264932) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10000375941) (lf 3457387) (lf 138004682965102) (lf 10000375941)) (node (lf 1324083581831888902) (lf 1026943869671735392) (lf 999917874599149590) (lf 1324083581831888902)) (node (lf 981896882577490058) (lf 136354072559706) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 958563) (lf 126450951569492) (lf 958563) (lf 958563))) (node (node (lf 81605370723245044590002182) (lf 136348502523928) (lf 8560027915313891016712) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 139646432870424) (lf 972874287944171562) (lf 11745452199)) (node (lf 12618104422856248672326) (lf 8412697176895033917484) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9187586568371679461560) (lf 1130494775062216712) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1237015) (lf 16644137080) (lf 6272586616372495335436) (lf 1237015)) (node (lf 12953559213) (lf 1008892084880834588) (lf 12953559213) (lf 12953559213)) (node (lf 15101305049) (lf 1035951066443415604) (lf 15101305049) (lf 15101305049)) (node (lf 3293453) (lf 1103469879702585366) (lf 3293453) (lf 3293453))) (node (node (lf 6375612447) (lf 1116994971498381370) (lf 828752501322055700) (lf 6375612447)) (node (lf 97926681079912863791333380) (lf 704564) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274569) (lf 8486529200181396406336) (lf 7047274569) (lf 7047274569)) (node (lf 3408193) (lf 1130496976098770982) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13745036271621) (lf 3473785) (lf 972854494452875272) (lf 13745036271621)) (node (lf 90068884532267569981440010) (lf 1144050653250650119) (lf 828753601639006240) (lf 90068884532267569981440010)) (node (lf 14832738445) (lf 918828887084269612) (lf 14832738445) (lf 14832738445)) (node (lf 2007251) (lf 1117018059967332438) (lf 2007251) (lf 2007251))) (node (node (lf 1187857) (lf 85767544340491) (lf 972874285662470152) (lf 1187857)) (node (lf 864788446912544912) (lf 139646433132568) (lf 972886382974910512) (lf 864788446912544912)) (node (lf 122610379350219) (lf 9372062976718496792620) (lf 122610379350219) (lf 122610379350219)) (node (lf 2105581) (lf 1130534357481406472) (lf 2105581) (lf 2105581))) (node (node (lf 32437539397651) (lf 1026915282100977708) (lf 7453232280287582666764) (lf 32437539397651)) (node (lf 17114292399) (lf 8412634117704157593628) (lf 17114292399) (lf 17114292399)) (node (lf 1876069) (lf 918836584202731578) (lf 1876069) (lf 1876069)) (node (lf 3408153) (lf 138003206029334) (lf 3408153) (lf 3408153))) (node (node (lf 53328528777241) (lf 109960223178824) (lf 8191237155624174780436) (lf 53328528777241)) (node (lf 98530627489893313900199942) (lf 136351925076026) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 109412288176133265261609002) (lf 1026930673317609544) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3162443) (lf 1130500274902138922) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 1130534360165761072) (lf 1335429)) (node (lf 2617548835) (lf 7114227723) (lf 8191075027137100775446) (lf 2617548835)) (node (lf 14564270279) (lf 136352864600136) (lf 14564270279) (lf 14564270279)) (node (lf 7449960551) (lf 9150593979034708475980) (lf 7449960551) (lf 7449960551))) (node (node (lf 1663115) (lf 85770966892568) (lf 7231799291609604079624) (lf 1663115)) (node (lf 97318390292645) (lf 12482723864) (lf 8560054952304818077732) (lf 97318390292645)) (node (lf 13893214409) (lf 8043645201829859950636) (lf 13893214409) (lf 13893214409)) (node (lf 8523817079) (lf 1026943867457142880) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812127763) (lf 12483387450) (lf 1044953869933412360) (lf 1812127763)) (node (lf 1515687) (lf 102265050841116) (lf 999917877820375110) (lf 1515687)) (node (lf 105785658228184424395685918) (lf 981896874993221684) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 17249067257) (lf 1103509461450686476) (lf 17249067257) (lf 17249067257))) (node (node (lf 18143888187405) (lf 119852807651339) (lf 6493929535256949604372) (lf 18143888187405)) (node (lf 106115288670369) (lf 9371927859933582409756) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029942616135) (lf 1035930175990972474) (lf 61029942616135) (lf 61029942616135)) (node (lf 3227943) (lf 1130496975696117792) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483101701) (lf 3391845) (lf 1130525565549002822) (lf 2483101701)) (node (lf 1351717) (lf 136348502523990) (lf 882806692101259286) (lf 1351717)) (node (lf 58829174317131) (lf 17046683732) (lf 58829174317131) (lf 58829174317131)) (node (lf 139654017433774) (lf 1026940568519524436) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 7527046286980775231620) (lf 109960223064088) (lf 7231844327605877866504) (lf 7527046286980775231620)) (node (lf 8707709976289488437388) (lf 94563771711512) (lf 909828290939273254) (lf 8707709976289488437388)) (node (lf 6107619411) (lf 981879282807242796) (lf 6107619411) (lf 6107619411)) (node (lf 206716307144808) (lf 137998776573974) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 46731190542357) (lf 15301640199) (lf 8559955859918876213260) (lf 46731190542357)) (node (lf 1414197357163397146) (lf 774704903452196892) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 23623114846) (lf 125351037157428) (lf 23623114846) (lf 23623114846)) (node (lf 3482023) (lf 792714906532446228) (lf 3482023) (lf 3482023))) (node (node (lf 121506840682637) (lf 102260219002891) (lf 6272613642368306118676) (lf 121506840682637)) (node (lf 13624729795) (lf 119858310889516) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941351) (lf 1116998268757917760) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424565) (lf 1130500274499485732) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221666949) (lf 3375473) (lf 1130534363923857512) (lf 13221666949)) (node (lf 10847144907794593103878) (lf 1117015862219309152) (lf 828750302701420570) (lf 10847144907794593103878)) (node (lf 1495254455082893380) (lf 15033253984) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 974931) (lf 1144050653250650196) (lf 974931) (lf 974931))) (node (node (lf 1433745) (lf 10469212171) (lf 7453232278088559411208) (lf 1433745)) (node (lf 16040452263) (lf 981890277923356696) (lf 1071957877793341482) (lf 16040452263)) (node (lf 15034163400) (lf 9371927868729675431980) (lf 15034163400) (lf 15034163400)) (node (lf 1007707) (lf 101164197568520) (lf 1007707) (lf 1007707))) (node (node (lf 10256777031044749778950) (lf 94567328546860) (lf 7453178237092054122508) (lf 10256777031044749778950)) (node (lf 1581243) (lf 1144000075715215388) (lf 1581243) (lf 1581243)) (node (lf 17248821409) (lf 1035953265466703924) (lf 17248821409) (lf 17248821409)) (node (lf 3244303) (lf 1130493676490096662) (lf 3244303) (lf 3244303))) (node (node (lf 10805829787) (lf 105558753935371) (lf 972868788909555732) (lf 10805829787)) (node (lf 125907571875973) (lf 15435874356) (lf 125907571875973) (lf 125907571875973)) (node (lf 13282196222757368004680) (lf 1144019866924957760) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3522881) (lf 1130511269750145062) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9740205143286557491204) (lf 3219847) (lf 5903624711100845686792) (lf 9740205143286557491204)) (node (lf 6862972516324592599178) (lf 10469212184) (lf 972874287273082912) (lf 6862972516324592599178)) (node (lf 5302214727) (lf 1008900880973856812) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 136347495776342) (lf 2023635) (lf 2023635))) (node (node (lf 2214731785) (lf 85771235803164) (lf 909828288926007304) (lf 2214731785)) (node (lf 3959857203) (lf 139646433148952) (lf 118760410644548) (lf 3959857203)) (node (lf 9224371956933029675162) (lf 1035930175722176564) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2007261) (lf 1130485979237498892) (lf 2007261) (lf 2007261))) (node (node (lf 85231410240267290920763402) (lf 94567328989228) (lf 8560054939110678544396) (lf 85231410240267290920763402)) (node (lf 1144019870952046750) (lf 981870486714220572) (lf 1144019870952046750) (lf 1144019870952046750)) (node (lf 107598678076773038304280644) (lf 102260353433658) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244315) (lf 1130491477735243802) (lf 3244315) (lf 3244315))) (node (node (lf 87046200935750735069642768) (lf 112159246434380) (lf 8560181044298291658772) (lf 87046200935750735069642768)) (node (lf 127007486189767) (lf 12885590080) (lf 127007486189767) (lf 127007486189767)) (node (lf 1941613) (lf 1008918473160163404) (lf 1941613) (lf 1941613)) (node (lf 3293515) (lf 1130514568553513002) (lf 3293515) (lf 3293515)))))))
set_option maxRecDepth 524288 in
private def p37085 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47ca1481b91f6a50bc0418ef6a85f01a40b5815b04ae50b63b8942b90ba1e82a14cf97023e076403486f30de23d4c0e4937b1dee05a401e8101284f056c03c941d8ed6504e43e87448ecf1e4c43f8766a7273ed41c99030a0af0e44818490f8dce1cf604e94128e6f11b422a4673813e4e4a221c25704df1cec3d140c98dca1b8c5e58bbf019207c482b905a81932f1c3738bb3122a5074802826d04de19cc39e86030ace243c48889130dca2efc3718bcb01921cdc1bf80df05ba0b4c7f9901f04ae1e7c399875f0886035c07e81011e463bdca12c04f0105110e36c940908861c542fa94239126214e44288528e6f40c41c08bc70dce2ecc48a941d200a09b448789130dca2efc06486e307260e447da901f0206503c23e940908861cdc82d904f0a6e12a422a542182120bd2a0fc7a301ae1cec3b154118dce1b94a08541d8dce504e16c828284ab4d8482d40c981923e5c0ec8816849b093400f8254819350647da81d10192030c37386e5013606440d58197035a3d4c7918043014a1d4c39887b72825506e2178caaa82750647da81d101a2030c37386e328260dfc1c0839505d6407aa0cc1d10dce1b940e981d51f2e3df4a0bc09b2821033e06880cf282b089412b541383a21b9437180e501e6504c29d905a902f205c7be54138dce1b940ee81db1efa3e5ca08c1290329503e17580d70f6a1ee643e875a8e6f1b9c37286e302060bac3da87b90e5a1cdc3ad879701ae502482d85370a7a08040cb940d03223e5aa06c1970332066c7a98f232817015c05b54098dca121424090452762413a82bc51b177932ae03680888ce71bbc341867320ae32ac77b806d27f6022421c842f0b2532ae65586ef0dda1a0c33d8673281216542c986d300c20c847be824b00622a6c0b481511ea5502665590570d9e40c2a03c07105ba08ac13353bb912e2196327873f8e7e2192655ccab27762f22a02c3a506fd4fee37786830ce6014c02a8598a777173c36c905f0dc62f2a82fc69f0e2232de99e86b89957415c5e4940520be19cc37786830b2619ec2ea8cab0b86106c9dd4cab8dca32ac4be8cf119b20f741ec93fb196d50162ee905ea80701cc1db8404a803008401a824a885b015421653ff8d4a4ff63888743911e1d0c440c8810dd54fee22b8441209d4fe60868082a7ef1b9c3728ec381360652650c31f2061205e19090308e7b32843728cd70dc633bc76186d927ee416c38a888f112a1d0c39e8809102e415c2a78ccd158633047da86a7097e13640b384caa7ef1b9466b86e327ee33ba650c6e519ae1b8c6778ce10a2e328482d53f78a3633329eac0f106fd08de9ea87c6846b08d411b868ea78b0d6428893c48e831d0443c53f583ee15020d1c17903454fa634f93d6a7cb21c43dec8850f79328666693e519221b842898ca106d633bc3538713111e1d0c4048ac319824fa49f9c6950976132a650cce10a2632849f681fb15854fc635483f309ad4f660f8837f01e614e22a1c6eb0a864f6444153ef8d5e1a6439383330da94fb62a088350e824fae3ee8386a7d3050c64053e7846200da9f2c37519de33842898ccd0d4e4f8e9eb93e1911e1d0c417853ea7bf07ec2a048338a821a5425d8833101a132a9eec1fb070d4f6e40593d9910a20c29ebc6db0e251efe3df83870e7a1f629eac8910f754f4e18993978dd64e5c3df46bd8d221af2991c3f326454f463c4880d90ea203240dc81b11221e1a9e7c809279b224440d4815912220529e5c789279321d43df53c78a2202b410581caa78b082405681caa6b71a0c33a935aa7870d6438453c185ae0a029dfc53f096f21cc43a8832895b12b407084b6a77b1c7c36953bb8bba2eda9dcc695097613229dbc01d00660f92117c22f045a4eb29dad3ad013a08b416c8280a76701b40878082a6cf0efc9b353b1813e124c1df8458a75f1e6c43e87b4869f1b9c1a9834ea75b1b9c1a753ab81ba038429953a98dc61c8c9d3c3570e114e9607080f104254e8e0398400a7431fb49cfc85d0ee14e7607380ed006d4e6e30486930b0a4e663758841272f21d44434231845e08c4347539580e6124c2005393892a11629c8c6ab0a614e3e03986d10d5a10229c6c6cf09cd4e2e0368115086a02129c4c49d01e94e1e09384c4a70b123c9c1c1e50a654e0635686d6a6ff00cc0a9537d8a2e150a9bdc10d26f301b4041421b89d21b8c9b09362842b086c06e8214a6ef01b421b8086a6eb1a6435586d4a6e7154c9b8c48f09694dbe036810f010d4db60368431010d4dae0899369873e0be29b3c09f092611422afc55f0ab21c222a8c5510a961c229b2c48f096a037429b53639dd613ac7784535891a01cc20c83b7080514c629a80f10a614d860f28553091e14da216c06d022210b4042535f8dd60e1444188850fad4d76288835b0e114d6e1ac93598a221c229abc6df0882181427693558dd6206c9a9c89111014d4616d8282a69f1b7c30284410bf14d3634886bb0b024d2e438883f910a20fa9a4c6eb0f62219c44453478a1a1c229a2c6df088213ca9a1c127026207229a0c4a3095603d299fc6910d3e1b6c2e485cd0b9e187435d8711267b21bc99dc891111d4ce634886a30d794cde098818ea66b1a4435e866106214cce306933185ce194a997c6df0a2a12fc276532d8c16117a995c2e70c1a0a5a35cc6910d71) (ReplayFast.packedGroup 6 0x3b649bb848d0b86099a3d3c48d020208ac03886e50d0619ec13385c30f4e3b3c245821b1dd63c8e2f98c548f4f3c8c0434009858e1b94175940f0f6a0024033806b0e5a3d8c7b887a7276209cc2f98f72a883024c04a8f849f0308ac79ac059049504ce16e809904aa01c40bf86f30dde1bb437386e30d0e1a1415b94411e6a0dfc1c0831f065e50141d280f5286a511c0998f811ff23da48068f8905960764049847d01321a143418067281e0404770804f0916123405d939d08ea0f22a28cf8503b23d8a7c0d00d1f023f02a23c0990372502a7c0c28b1ff13d7e43e876a9e6b1bcc37782dd0132095415b817f01ba07440f881ed03d2078ca2480950596511c0388fbf1ebe3e047cd8fd102061224a28943702ce05ac79a8ed500ae020aa28c099032e066405b80571e69511e0bf82dd01320954a2482cb012a078c0f681f103a20374a238fa11eca406c24494511db6013ca29543780ce50daa29c07101055146033803f01fe05aca27c0790f73035c3dc8744a88f05fc16e809904aa512411081e303d207b40f881d101e21bcc37782b705160c7ca23544d89aa0582a25cf692056019c24480d6a88f02643728f6900ce511c39b9024a8930c7c7fc54478596025437284830be6336c13987a90e621d7406b81031efe13ac7d854418de61bbc16e809904aa0adc0bf831f04c63284a2093af1ff1501637986ed0dce1b8c06e8107280951063718c6b283318946394fc59f8a3b542078fc8a75f1b9c371826b17f218a45f94ca18dc62f1c5e58629178909563738233050d05fe650802384aa3f547f9821f00d2008c14486f30dde1b9c371817f018603440e894191f6a1ff480f82b705b20dfc818c3810ef5205e9d782ea82ff09547ea8ff3043e01a40bf80992882008c37386e3102e407c16982a1200a02541649031288e0dfc1c882570f3e21b4064875f01ea11f406b5447804605fc15090050592025403481f120b65024a18c0d70ebe415e399879f282940c60bf8817203e1ff47da944101fe3bdc0279378902f09547ea8ff3043e05fc04c80230de61bbc37382e3056e0b64143803120723e5c04988170886040c7da942f2061205e37382d902fe02641438027288211f4a0480f503e2416a221c2c500d209b622180d684ab05fc01182a30552401480f8095058609540e881f103da078c82d8f7d1f6a5024033810301ae1d7c399879f194250547f9425582fe008c154901f05464014161809505121bcc37686e70dc609b40cb94291f2e205c16e837f063e0cbc1c083a51efa415c03381d91dee040412a481784da065ca209031102e3ed49c9c3930421205e9c988171ded504ea09879a84ab1b94371940f281209529c9c17f00b251049bc4f5383b2056a136c17f00460aa480f94311dee0404032826d1f6a0a8c80282c328821b9c371939306fe084416e81b91fe63d4ca0a803d0f361cb43a28079206205a41908f7ca72709b49c95435835a50a2a18c26d1f6a05fc02c937aa0af05fc02c806d01325104341867b05ba08ac07a808704ce0ffc2e18f238bc60942136c26d01d6415c7918ef6a0af09b416e88179fe605fc01182a9203e0a8c8028225058650c440b4f2382fe0164a2080828ef70bac9d782568a6b21f43cd426d83e605fc01182a9203e0a8c802805928821bcc37686e70dc60dfc1d2853526f23bda0bfc17f01c6415a0bfcf230046510c3fe8fb501f6024437986f10dde1dec80282bd20ae07c40f681e920b63df47cb81cb033605fc0b58167288d05fe08f806728125064371943501ae056c3b5876d0e5a1cc43c8877d03fe06040bf851704da2eb282bc02328860b4c37386e320ad511e7a98ef700ba4eca82bd05706fd511643f877c8ef73c8c01194430ffa3ed407d941905a6024414486e70dca1b8c14f82871faa00c401a804520723e5c0cd80a50ea21cb43bd944506fe03c40f881ed08b2416c7be904f023e13ac0c054458046415ca21c6f30dde1b9c15d82bf013a0b64a1e544180461bcc37786e70dc6036406e80df06fe0bbc08582bb287f0afca1ec22d050d1f9e43e87e6a87721fc3ae47fd83c61b9c37182d3072a0dfa011c02320611e063c0885d0ff950e63c881fea86b047c03394348887110c3b154338dce1b8c1bf80f5070211f40fe80d70f721e42a14c6e70dca503604d819081931a1c33d806f00e20cc2011c90f200a1b9c37180c90046009403680db01d203ac9fb8ef706fe50bc7cb83911f6a503429a901e81931b9c3719429285e032480f839106fe0374178542f8dce1b8c0f1839306fd0326487900501920a2c7ea828d1e46016404c82c328521b9c3728fb5283250cc77b8535032e02dc06e819106420c7c7cb8f7d1fe6047c112942e8a6b019408194190586025429a81f103da07a482d8f7d1f2e50240b59437823e035ca1ac75b0eba1d7c39687310e661e443be876f03fe060428a815c8a6b0b0c04a86e70dc60dfc190831f07023df47f9816b044a14d2a19c059208b0414041503983d24fda29ac103283201a40fe87910f2a1cb4399875b0f361d2406b8259010201e42ce83f10082411429a9038a853037c072890f200a0324169901f05163f541468f2300b202dc16e8ff3044a0b04077832128523df2a18c06904ae1e6c396874502025064a17816b000601e2a14c059049600c49fb8f9703b2)) (q (ReplayFast.packedGroup 6 0x1cb402780532886243c65087319f763c1c786472d810a01b4a34462f80da51a421193fb004201b400486e70dc61a0c33d808b01ba037c070837f08060ccc2f785c48c57122c22c4085810a05fc04483210c5618bc24184871fdd18be0bf80890642021431581030c5e3b6404a80cc8c5f1b9c04e82d9050e00c410e90390886024c767462b82061b9c315809d05b20a0c1439443004e00c401a90390c5e086c04988a702d63d52317c6e508fa120c24484592092042c0f880f48c57040c03486e30e661cc423e8483090e3c8c315872d0e8a50647b9816b156e18bc55954198dca4ec478b8f71007605ac03c4f238dca3ffc9d88ffc8e670254453816b1ec51cc60818069058e1b8c06b875b0ebe1cb439987450f3e03347b1816b00f22adc55980050c520962066c22508850216044817f00121b9437186830cf6525c042949b019a3ea49d885cd1f4e1694635862118dd033603482c7012e120c06b875f0e661e7c0668f9f0437027416c86e7050e087422140cd80d20b1c37185f3283251c2042d49706420b1c37281e3285e0e4c06f80e501e60b641088197019a0214a2180b5286a115439894ab02023b64767821b1e451cc677581012955033637286e3018e03342418489090e515c7f7862b0e5a1d44398936120911cc637284551e2e116c01d80a6810b50bc16c80f301ca01a416386e5010a4ec422c949f006640e4a2080d70ebe1ccc3cf8730a86308942d2825e8e6301a4a0a825d0b4a3ff2042d42f05b201a416380851dd63ffc0808095286106ae436879e810b065ca1782d901e6078c1908069058e06aca1a80850be652ac37281011d9e086c62a40859ec6512c04287308357025c0cb81e300d20b1ca5780d70ebe1ccc3b7879f29663d8ca258731035652c2a59c069058e5052a58cf631e763b640b4815aa95f040407e8ec4a957510403480d70ebe1ccc3cf94151ec6512c3988ffea94b2f2c3108bc69f770a441468fbaa92f01b4a4b81e30726043410880830f4e00749fb549780da5094a34c1110105509637986f1003a013c02980512072510c78181cb1f363cc47bf819d05222c6a3a4c7950c6721b43a4462b80d20b1c371875b0f36035ca38862b0c6631ca7f7c6e51dd64ec47744f3980d2525a044c32100123fa479c86e50dc63d8404481d503ba3e749b08fea9fd31b9c0478093012a3e0c7eb81e928d13ce607b81011dae01b4a12408980123d84033817f29560b1c06b875f0e661dbc3f580891f3a078ca17839301be08642ae8fe88113019ca5594af02d6059c76b8f391fd201b40288089084a10bc9bc84391fc63f7c06e80e11fde0ea4a52859f07f952bea4e94ad80ce056aa55c6e50906121ca54cfe527623f8aa53c06701ae51740b05425820203f476b94251e11527608c811f2939529637286e309aa14ec7f554a3862208dc19e47c791221f1aa50c1150aba0862a4fc10101fa1cdc762549da0723e0a78bc6e5013e4ec422a846d1e2d526e08181011da1514634b831127ca1aea398c0970dca1b8ca288f8501ae1d74398877d030213ac29d9000810b243c07b8103020203f47cf8ed91e1a078c1c9806d009e021404c80bb094a0862a4cc1d503b23dfa783c28b1e0d525e01e8078a92b1a1c33d942f0661524e7f285a520751d4e43f8752a9231b947c18f930b4a4ec47c653538cde1bac9a98868a91f1d0c389548d8d221d0c9f4421b84363b42a45c059016d522643f87a8a8b7516c3cf5487841a0e92a42c06928e151ae24c946aa907074c0cd80d7014e52063ad887d0ea1368604c804f016d2eae3108baa9b3f1b9c3718da10c42367a3d3c6f30de2013c02881cc8e6f122c39b473b8f361e8c396873b0e8a1fbc3d3547f8e6651f63af80d6a8f7035c3ad875f0e5a1ccc3a287eb0f4f1e9c03e547990da1faaa3bc7a310561fbaa3ac21d050d51ce190902aa8e3089412c473781321b9439b546f8d0e19ec198546d875e13541fe546b8dca1b8c29d5469a7ee0b64a33c031050d519616c8286a8c350d47d054118dca120c2439015276240423dbc09b282100260049443121e0c7c3db8ff8a8af1b94371848926c24002a25c119023e40e47c247b782fe0c7c16e80710de61bb437386e3012a51843db83a506fe0cbc06e81d103e207a47b48fa52896515c0b3808300a23d123dbd46102fe002418f944305ba1b9c37181e306fe0cbc3db8f14a8c701e4001815aa6ef014c9bb47b79ed20a34165809500e21edc0ec811f00ce03f414682cb012a518c08a80f508fa035c3af87330ede0584247848d205613548115463813e25fc2f990248f6f0e047c493f728520074018819704963f0407e8045014a0bac3a9887f0f6d518618f900ca80b01440414255813e04ce24580f480130c7c09982dd02fe501400481d103e207b40f481e304a951667c080d6a8a721b43b7425581320954806945328b1517e3108ab6a8a70164a29544b858e3da47d28f8900ce047c081815b289651763b7945b90da1d7aa2cd4411ed2515e7708067058e04047d28f89289605ac08f8f818ec24e7c0ad400985ba5014099805901320954038817f0de61bb437386e306fe03d41c083a5065e50d47c082890dca1b8c004936128ab511c7ca81dd1ea9511e0ec81db1ef10026004900c8f4f001c1fc4009a88211f411580710d0619ec00481010f4e) (q (ReplayFast.packedGroup 6 0x1dce04481e91eaa024c0e880f101c6019437293b108b23dc40198021074e0ee42d28f6d0082103c1fc87e90fd621fc436872f0ebe005c06b811d01fe03e47938f5b1dfe06e40a6408981de038c373821d044a0a1c7b1407781de055c04481f11e1207a4a4a80771efd1d36201840b00f9097e442886b0cdd01de12f808902ae03c407786e3292a01dc1668fb480ef019408f8f151f5213ac240809302ae074407880e900ea1d343d1882b0ec61ce43b9878301ae538c0b08181293601dc7bb84d5032e3e9c781841f043e10041d380169e2b074407880ef01c61b9437393b108b23e9c01a84d5050e05847cf8771059250aca0a4f09a92a3ec23abc0a50eae1e8a3d0c41f0969097e044815701de52547ce408981123edc12f81f11fd63f24a4e8fe903d23e0c0b580ff03a203c407780650dc6538c798877103362174784876129e2035c7eb82cb1fe502267db825f02ae03c407786e31fb251bc31f80888ed701740a5425f83d207447df825f1f0e3e241c8941084bf07447df816b01fe0194049811f29c63cc43b58771032e066c43e885d28221d143b087a11f82097c1c88f149f830194a864f159e2a522c7e0550781e203bc7954fb7870205ac07f81e903a20194a8494111f06024ca71876b0ee221f442e87450ec2541c06b950b1f6e543601f8078aa1703fc06e80e300ca01e401c803b1e12522c05b8fd905465092a83cfc92a0d50460f481d101ba03bc7df941105f23e1aa08c1d11f7e542c0b580ff00ca538c3b5887d0e8a5364788803b00f13efe0b580ff058a0042321c59d0c85097e0e880f101de1b8c7df82250592035c12f94110b3a190c80f5509aa121bcc37881f303d2072ca85c06502d60744a8594e30ed621f43a2877110ba1e840b580ff03a203c407780650dc6004403c82c505920b34002803f1f7e096ca78859d0c864012a85c16b01fe07a40e880ef00220b141648f8729e23e12a84c6f30de207cc0f481cb032e05ac0e880651f06024c08f94e30ede21b43bf81812a121cdc7f2550989d6541e0f88feaaa0b025404880972a073c34a80c7371ffd51d607880ef0dc611fc241903f20b6518e2e086429fe718fc7f9540b80ca0104209807a9f931b94a054fc581e2038c03280750dca3f2c9d884591f920e9c1dc84d51f8a0fdaa13c59d04cd1d3607780e30dce505412b94751f3d0046032874d10561e8c12b8011000a509a3a6c0650e9a1dcca31540989125022a2dd45b04b953fe07782f8a9fb53c477f54fb8dca12042428f7327623dc23d5c82b0f5550f603781ed02c93efe3738fbf1fee0274a1e54f9824253de03781ef02c91f9643687e4a9eb08b415d54f380de07840b247f18fa61fc2a78c0990dce0a8414154ef82420542a76c2d50c7d5206a4080d6a9d70164151822d049553a63ae80d6a9cf0274a5f4fa1a9820e2a780c05d1e013e6e0b48f449e0703fc07c8fa11f36522c78154e58c661d52a71c11f02b5538625f851509dd537e37186e729bb07a4a6dc2d306fd536607794cea9af025413854b98d2252e2a6ac2d3056d534e9fb8123039d53461678286a97f1b9ca5f4fb58c7e3ed23e4c8850f913cc603280ff03aa07f40ad94530f290646379809b0dca1b9c0c886f127ee048c0e780a10f6e3cc4793816d1eb5533e06e82f8a7f301b402893f8a99b044c17c54cb80e612341db8400a99301740a8475790561d5aa63c10905520bc2a62c421080d522e04c81090552522aa61c7fd1f0d530643987d8a97f08cc16b82868d771aec7d7c6eb10e222144414f779eee3ebc0b58eeea97b18fc7be47418e82204225bc4b70a8152ee5b481451b0952e634f86baa96f078c3fe9039286a00c400e9443049552d60448fd8a967224c40ec885103952c621084b090e721d443954af8ec6035aa55c7fd288552a67b494a58f6e3e22a2bc819106e2262389c6e717ea1b9462a86e318e61b6462486a70a361c4c44988850f92515a405c8851015528e34b82ff0625527e1c88f888c7351c42ce8638a9331a9c28c8712a92f0bfc188546981361b9c1428283006203bc9fb47b783ce1eda798c16b02d23cc4a1a8efca8af0cf417f8be0a89b1b8ca25c2e127d3124431f488f9122223c9f440cf8dc6033ca52817ea6c73e142f98f929f2b4d8c767451d82f614747ca40cf85c2033ca2586e3093a18faa25c6e5177e1b8c5e58bbd0a3640aaa1dc49101e9509616182c51fad506603390011ffa512c0ee944ca817121424094a89b4304146d040cf819e0b8c0448491019e0b8c04493fb85c23cae371863e9e0f048c81c4f018456092a40bc0dd01c6502a396c72d102e3bf40cc8f00902f067c0cd8f2a8e5b3cc47bf819d1e05110e34b8f06819f4fec067872d05c250bc48782e30de61bc440b801d009e0144a1290390396040c54d9441121e110c58d8bbb027e3cea40bc06d0dc6020c070863e88870b843718225102e110a9fdc72d05c21b8c9fd80f10c7d4fee39682e1285e526c06782c500d21b8c373837f0702244ca07881788fa18fa067c72d05c250bc162890f0dc61b9c0e880c30e660dfc1c08817019d3eee7d481d51ee53c1e17f94a28e5b1cb45e34ca1a9323d540e98f5a8e6707447cf81d303aa3e143db8f628e5b05fc37186211795021617180848c5f09cc06b943b0f5102160bf80090d0619ec042862f0b9a) (ReplayFast.packedGroup 6 0x1c318862b1e5518c60be944d0dca02249d8940903b6024c3188d8b2812024c0ed817f0596019406b875f10da1e7ca188d8fa96a3f726c5cfe3019a4042318c631011118ae04f86e50c5518c6372809f000e18ae24581171dfe11620bec089289a50240ed8093000e1b8c373817f0c56539c0be82dd06fe002403b832f07021ff47b18f9f023e13543a694a702f2362c3188d8e8c573c5416c8f1501121b9404f86e70c55367e31086251b3e05e45d44f158dca02249d8944d2812076c0498065200a3f5c1668f1500ee51fc7a44f15a89a40147eb82cd0112027c37280f308b20ee478a4f498ede50647b183211ff13cae39b8f1080ef027c00386e701ee03e403b8287004e04ca315c287006a18aa386c03b01510226275944d2812076c04980891e563ffc16e82d31e061c32795d44d2812024c0ed80890582019427582cf202a040407294bf1fca413c07980eb04ea16742d09493298a413213ad45b01ad0226a2684eb209e50240ed809300ca02247ff82cb1e06035c3af886d0ede1e7c13a8f2a9e0703fc0808f031f5109b607082f881135134275904f2812076c0498f4904da02227a4c10101f24054a788f188e1b3f94066901484eb002419787fd04ea1c347d44f2b85963cac7f2408980ca1b9c04e94bf050e3f940138035043a08b41668fcb01ae00fc3ad83b510fa167404494929e570194a0a426d81ce5134275904f2812076c04980650dce52fc1438fe5043a0b341364ebf820211fc75f4f27a8e6511a791c39120551fae032848528fe1faa788c10101f23c423f5c0650fd61e7c1fc840f28e23f7a78ac4eb03b6024c03280771e463fec07c803b090a3c5278bc101090a168c75f4f15881e100620080d69e071ff480a47a98dce027414380270de61bbc373809d05060a1c07a822d0f513bfe01480f49cd70a2c0674817892e18fa3f4c2e10c7d1ea608582be8f071b9c04e82db050e00d4372849708b11df6371877185b618fa200c75f0c6601f2003c1e3000d09c62ae84b482ef1cdc78e4077a0023c342759500800f001c07f8077063e3e92003c07703d203c407786e502ee001c7c693b11dfe3dda003c1e303e201dca7380072a0e05fc1659448800f541c03b81770ee20c7c0f6817f0f061df47d286e5276207a403b94e72882074403280d70eba21fc3fc875b10fa1d141388f6902d6001c7989024800f03c40748065074e001c200840b00f51e0e0bb90228efb01dca738ff88ecb1d9406b427183c609c213acf7909d63dca138c1f102ee07a403b94e728820744032817d0ee207b43be817f0596035c3af886d0ede09c47bc870d1f6109c6138807729ce05dc0be81e903da1df40bf82cb0ee251040e886e509d61e0c9d88fa904ea3dca3c1c17703d201dca73944103a23e9c7b8827582d650da138c1e900ee539ca2081770ee20744032817d0efa05fc16580d70eba21fc3d486e5032e05e41388275207d09c60bc819703d201dca7394410fd205dc3b881d100ca05f40f6877d02fe0b2c06b875f10da1fac3ae887f0f521b94275878327623ea47b9819903363d2478c948b102e0a24138478389d603c47d3903b03363c5a3bec077063e05dc07880ef1dfe408a3b8c0f101de1b947959409207e51d43c142759f624ec40cc819b20923d3478e85f3102e0a2413a417d9e4613ac800417783d201dca73944103a20194a838f1502ee3e5c7c28fb50596035a0bbc6e503c605dc373817d1b2a1b8c6cc95070c4205fa0bec1f103c607b478a950703d201dca73944103a201940bf817d01ae0b2c3b8811f1ec505f60f18f2682ef05dc0f68f152a0e07a403b94e728820744032817d0efa035c0f886e50dc639ac0bf477d83da07a403b94e7288207443ae887f0efa060408f8f0282fb07b478a950703d201dca73944103a201940be8f6d01ae07c43b8c07729ce074407880e300ca1b940bf82cb1f3e3d8c80084d509d63e747ff877108b221741d383b90fda0fdc2078ffa9edb07c4793c75f10da1dbc03b81d100ca0c7c7d2870d03da3c5403b80f101de03a407186e51ef213ac7b984591e4e0ee47b6417782f205dc0f181f12a0e05fc0f6807729ce1b943718fb71cd70b2c7b1900109aa399c3188e6a9f6f07b403b831f1e2a07a4a73944103a2019406b875f10da1dbc7d28f691f3a1354815427183d201dca73944104e209d41108fd51fa217cc7e24fb59e2a541c03b81e901e203bc07480e30dca3ddc22c8f2707723e2a7cec06502d605727bec0dd01de0bd27bbc07729ce07a47aac71326c63e5a798c5f308953c9e3af886d0fd60e9c01a8065081e509c1fc4f15aa0e121c0bf4f09863e40aa781c31f1ed13bfe37194628fd303c407786e30c7e1fa275fc41110d70194a3d47e9801201da3c1d3b120911dce26a94a68e9b05ac798470d82d6538a36cc75b01ad0ecea208f85044a0ed203bc1ed00ed02263a2874c80ef07c403b81e903a203bc07180650dce3d547b08f7901260224a7d83b31ec60a1c01a95071efa0b3436c83b5020203e4a7e8f648db303c4074859d0b4a10247b843b5a83e09621d9c07701e203bc37194bd00ee3d8416481f11ef253ec04481e91eaa024c75f81d101de019437286d90dc61b9c3b98f7309d617cc74c8d950e1a0ce4a4a8f5b01fe035c3ae887f0f521fe413984490896184c1d983b526a5)))) (q (q (ReplayFast.packedGroup 6 0x1c066807705ba0dfc1c0832f02ee06543fe8ca1074e12547d3419582ee188c03b417780ee001c37186e705ba0c7c1bf94e70de61bb40bb8195074a50d4a21821b019e52dc398421b80ee0654004800702ee026c16e807128521b9c371837f0dda1bcc18f83a5041203d424e832f019a3d940ee901a832b05dc03b80070dc61b9c16e832f06fe0e04a7387fd1f4e18ac1d3849d02fd05de03b832f29ce0334a2a81771f6901de00386e50dc61b9c10d809f00ee1edc0ca803308b203cc24a837f292a0e041d340778436027c7db80cd0186034403b80070dca1b8c3738f831f0e0ecc7c282d906fe0a1c1c080350ef611621d9cfb700ee1b9410d93b1087a1c4c341867b076605fc2e69491275e2f1439b944287671b8c17088168437001c37286e70436026c0ca803128ca1b94373821b0136001c0ca801d00621edc7db80770e260ecc0bf8f630c5650d4a2180cf04961cc2315c0cd00ee1c4c39985f31f750ece00387b70dca1b8c37382e106fe52541c08089074f1b94373809b000e065408c9429032e1edc06683a70e9a07747d843a79eb6075c7bc421b9f6e033406180d100ee001c03286e30dce3e0c7c3821b013a243c16c828705120dfc10e903084371b8ca258fb4832312741d340cd819a0ecc10d81910c471e6c0044191819a0ecc10d80070dc61b9c16e832f06fe0e04a73809f0dca1ff43119429032a06447d381970232125c7d482cb02fd188e06683b31b16086a1d9c0070c4618ac788421b819a027c00386e50dce3edc10d819500661164079847d092e18c43c8421b819a3edc37293b100ee0194341867b1f063e347c382c50c7205fc2e684870b4a0ecc4a4821a819b01dc38980070dca1b8c37380cd29ce0b741bf8381065e1d7c7818623013650a40ca8f11032e04643fe8f771f5217cc0bf475f819a001c37186e705ba0cbc18f837f29ce1bcc376875f0ede026ca148f0700120e9410487629e0f1b94373876f0136001c0ca81192852065c371837f07021ff47d482cb1eee05fa3b7c0771f6a3e141618f771f0d1d7e06680070dc61b9c16e831f06fe01c403286f30dca1bb479d809b28520654783811903220e9410480f508fa1d7c06b8095012e3dca3afc31f00ca1d7c436876f1e923e6c0ad4f49863e01dca5441918dca1b9c04d8007032a0464a1481970dc60b74197837f0702539c03880650ffa3e9c0c88fa901c211f404a943301ae3e047ad4f3b819a362e18f80771f110336343867b019a188c3db8f110eb7537c1c883308c47040407f807729863dfa066c0070dca1a1c33d86e30dce0334160837f0702188c04d87b728520654a4a8331032e00c408c8391050e3d247d446238dce001c37182c106fe01dc7c182c5293e3e1a066c0cd00ee1c4c3ad862302fd1d6e7b680cd9b161e4416c80cd012a025c7ff40cd80ee1c4c7db8d8b0f220b641708f6302fe019406b875b10fa1d1479d85f3019a3f923c8c6e50dce026c0038195023200c4a1481970f6e0194371837f292a0a1c1c081911f52025406b875b0ebe21f443687910ede07f40ad8f5a9b173edc03b8f871f263e0c7e2847d0906362a7e2c0771f26025c03280d704361d7c82b8f849f6f01dc00386870cf61b8c37382d306fe0e44a52833082ef12740bb4f8b80ca3e0406b479b892e05da31cc6e5276201dc00380650dc6125c3c187a300660ee49fb8f8b1f0e3e347c18f850082103c080807d0e8a21f43cd86389f0301947c04f63a02a3fdc2f9901e9e23001c07f810128c23c4279dc6e50dce026c003819502461edc79d8f631fae05a479c4fa78de61bc437286e71f4d3ed603b8f549f533d8c3a68f9e9f4f026ca148195004a048c7d380f48ee704643b94fa78212044c0e74fa58fce1d127bbc491074d3dc604d8f709ee701dc00386e50dce3e4c7ff8f71a8ce06523b1c2e1092250bc3b14f6d88fa4fea3bec47d0ef901de03b8f69a89a05fc37286e318b2188462a477b80ca1dea7a6c45b096118c631880228ef703cc07386e7050e0a0c10e82890ef53d26a1282c91fb11d7606b87f90eb93cc61d78f309e573a6474385191ccd3c9e02f814c9e47045c07a4f1585925052784c1171dfd1fe643f87f89dff027416780f488ab027c22a4d8f80ca035c3ad887d0e8a01f400283b49b174fec0bf47eb81ae51740ae462b85a618aa3d1c6e50f3f027c22c4763819203d2318c2c7059a3f6228ec07105a203d21d3c6e329d905de371817682fb038407982f482ef0b7c31f407780ee001c37286e3091e14ea044c49d0a7501de372944d011205f49d8903f00ee05dc793905b0c620b2c243809300ca08942d283b482ef03e40bb4077a89a022482d86e502fa4ec481f848720020e9c044900102fa040403b82cf203505f6044851d01fe04040be451da89a022482d904909060e9c80085f30a3a18c67848fea8a3b5134044905b074e400404981730dc61b9c318901b18e6033428e8bf48c63001c37186e705a63c8c1bf43a78126001c03286e30dce0274a5f82d9121e3fac143837f05120b3410e838104ae1e8c3cd882b10fa1d8c3da80d705d6074c0bed01b0ffa3ec2044d44d02fa0024044817d000e0b44315417d811218c40be82d31e5505f6a26808902fa18c40bf809f0dca03cc22c83b9074e0b049d8940903b6024c1698d8b0fd616946c746318112) (ReplayFast.packedGroup 6 0xac43844fd18216070c23b80b89f971f1c4404fc989aa05827e2c6d928713efe17086409f77153425a4fb7845e092a7dac02704953ec603e94131e293ea63a2853504ad3e9e02993789f3f12340bb4f9d88f202ea15cc7df0dd50ad615c870505693e6e30488368e2f0b8438b837e9f2b06ac12b4f898062094a7c3c3dd0c2a4d6c2c94f818b1e0fa27bfd3cd09d93de601881529ee71d54a2994ac9edb042c23a80ba9ecb1bac7b1c7df070d0ef61de83bb0d1d3d8603c941d1e753d6e38f93749eab1d0c3874f53910620d429f4f49822a12ba798c80711053c5e09081649d7f05ac79d48918d9e17b20e3c4b5038e12c2446c02126fd1d5e0488756832b02440ca43b580d20ed213ac06904e9222e36d948e911303eca414887812e3afa442c2c51e2d1cee035873a90ff025c798487d890251b243ac6db291921b634c938e82b707540ad486983aa3e72433c1d51f7d1c36048870c88871b84221485d800e3e5242bc05d0495214636d905e80fb019403e407980ca01e203fc06500fd01ee032807a8103019404045fd8dba17f22fcc6dd0bf117ee36e85fa8bef1b742fb45f58dba17d227ac6df09e913c636f84f089db1b7c27645838d26160a12bc06904ad02a604880a884e702541394181812606021fcc06b07f1029604880a4888f025c22343f780d60fda1fec06b07f90fee03583fa84b701a412d425980d2096212ec06904b90586033816082bb019c0ae415f80ce057a222c0970889112604b8448814f024405343158d2e0c52189c69706250c5e34b8316899f1a5426744cd8d2a1332265c69509950c4634b831084ef025413b444b812e112a387c6db0e1d0cee370833a89e71b7c27944ef8dbe13ba1a0c6e106810cfe370833e867b1b8419e46bf8d221afa264c69509911c4636d87108e2b1b6c38a45858d2616122bfc6930afd16063498580909b01bca02477990ea1de2420c875108120de44288688fef21b4426476990da1da236cc87d0db11f8643e87f68fbf1f843ef47d18fc21f423e2c7e10f891ece3f087b28f1f1f843c74835906e20d2411c8371045206641b8818902320dc4084807906e201a3c6c8370f19213e4338856900b219c40247f590ce1fd2421c867108519be448866e90932244428482d912221223e9c7d3109d20ae3e9882c8ad720ac2b5479790ba1e5a397c87f0e5d1f8e43f87e28f3321fc3cc46eb911a1baa441c88b0dd521a644186ea907722243754739910e1baa337c8690cdd15ae41d856a802f1ce400b47358e6a005a397c72f002d3c560348f149e77047c0338f529e731a5ca4b4f1d8dbe5382788c6db29313c1e04e93c09e071a649de4ef78d324e0277ac11526e5114604f8450817f026405f40bb813202ea2cac69b0b29114e04f845288af027c22b426780e2099a143c09d050d09fe04e827e850302741404283813a0a0a142c09d05091c76371871c8da31a6436844ff8dca13fa280c6e50a01140e372850289fb1b9427e440380e6100a045c06d011502e604c80b8816f026405b40bd813202f20b2c06f02c9164e34d85928b371a6c2cd45978d36165a2ccc69b0b31021e03680868da71a6436946d78d321b5a36ac6990da93bc604d9336831f026c0c7418d813606320c9c09b032514163728504880b01cc202440780e6101a011c43d00451e6e04e879a9ddf001c7f74eeb877e4e52774c05326dd3b9608893769dc3001c77b4edb800e3bc276cc0071ddd3b5e0038eea9dab001c7744ed1800e3b92767c0071db53b360038ed89d93001c76b4ec5800e3b526cfc0071da12d960038ecc9687001c7644905800e3b12481c0071d9d1ec60038ef48edf1c84384475b85c250ea399c6150e111cb623a84b08e27219c3d8463982023ce20e3c4790abd07160e38707038910262a99384843706e402b8154832307942a7821282ef01cc20440cd8a9e03260f2853880471a1c33d80230f6e1d6a041c5191991008e77080c91e06043c011809d04361e6a011cf030cf61a1c770833103da03243fe86830106008c066946b032217340bf87130de61bc40e5810f0dca1b8ca02872d173a367c5d640cd8ffa1c4c37986f10396043c06486e5280a1cb40668b9c810703240bb40238cf61a1c770833103da03243fe82d30de61bc434181cb004651ac0c885cd02fe3d542f98fd71f3e3c347fe819b0b4a24141d940238ede1ff478182d31dc2032401186f30de2072c08786e5010613ac31c89028107039c371863f0e65008e3fe80831f3e17cc7bb802290031f4c40040839e0619ec3438ee1066207b406480831dc20324781810f0de61bc43fe81cb0dca1bbc3738ff9280a1cb45b2826b16861d8415e408385a6043c07a847d012e13ac2208feb20023c7403482c901f6520c01c80829e071e44770c6e705a61b8c1c894cf06fd1d5e16280fd282a0a343ab4d8b812203f414880450149056e08d816702b5328615e881782120be2399c73320011e6e37394d08f23001c770477b80ce01a47b0476f9eee3d523b1c4810906416a3b0c05327651d7e04e93508e9b01b402980868e6717cc82d4639a80a1cb2315c09d0de61bbc373943f0505035e3b080d68c47013c036904488b3014c9bd43b3822e0e9e24780f48437007c0414195a90202a2046c055011905de0279044819b13ac815407785aa0be2003c6e30dce)) (q (ReplayFast.packedGroup 6 0x141c8d755b790e256d63de94a2ab670c4cad8c7c510f61af2ad7c60512fd51be09a946eab5b026404e82bb056a185cabe55ab90861f02acec3590132026cace55a9826a0732ad3d3c91e7152d6a5a86eaab4b4e5c79c55a390e21ef479c55a1923609044a2559f8ace16028d7c09f013614942805163813a46bc8b1819b033a46fa8b1d1af01320274897819922c55676287820d039551be34888830e722044a374a0b8c0e282aacdc143062656444635599888213b2463c4bd099522c6acc959b11620514463559b827e04f44cb5599914623ac0a188f8ab2f11042fd55958996564e18995918f8a204aac7c0990056006c04d81510389563600d802d0495562e01d8078ab1316ac347558790761cfc3265585a72a0af2ac1c84f0f992196432883aa4bb20ec421857ea35f026404e809b22ae49740cf91aeab03213c2fb557f8576039406c82f8a78311fc9e0557d803600b4128557ba8b617daabcc83b2aef1cfc32855758c02182c50555738dc220daab8c6010c1a25fa2b5c5d90b010cee370833a802f15ac00b556f8c16220aab6c2ff27a555ae28b84eeaad300ec03d94e50e191d063a084caaacf039406c82f4aacb1cfc41d5475a8ea1ce2ab1d4a50991558638383a4aabf1a4435c88712abb20fc41b86630b0145b60ce916caab70b5c1198266aab30b44aa7555780b602eaaaacc3718460f3c60942958d2e1ef441b8295062d4ffe36d86070c524ffa19dc60704d622043e3833a847308e411d868eaaa71a3c11d93acaaa320744188540a95f025416194aeaa9f08ac133554da9520d6c05c554b81ba12caaa4c1170965551e24183af0b4a0ff2aa2c11f0fd5550e04b84810db155060f4953f86960632a9ec6a50e2154ee089953983c603d2a9bc55d09bd54d624d8406aa670b3c17a5531891a12c2a97c2cf053e08b413f552d870e54ae3eb87d90f7a21cc99a54df8c12537aa94c88f10dd549e25e84eea6974d2c35c55258ace160aa91d51701ea026c9d6552185ce4d7aa8fc64f2a3b1cfc43b54b3a96613baa8dc4eb088954662f98446a03f20d4441501b81f200ec80d8553095e065c80f5517813a0b6407a55158236047c893412f825e3b0aa89c72f0e8d1fae03387eaaa2301842c78250aa1f018401b550d8e421c72a85c5732a131ad434755078b32185430b80beaa03121c2cf83f8a9ff03cc070826729fb007c04354b7892652daa7dc8231132208442786210bea197438742fb86fe0d2481242f385f6037c17954f18a2202d40e754ed97c617645ee54e39012538699d870ea9bf15942c0489589762252a68c5191e221504a67c8351131225678884cb101a22520aac7270e11053e0aa801d029d53163108710a9871abc36854c18c122202a5fc84f0bf152f608584b2a96f0efc20154b58f1e069a1f6c69710750f8e1f1802107d9194e41d873f0ca552b63d9932aa953042c05d54a59022220aa1ac6032869527e405883f0afe19a426444f58a3613d22fcc6010bf150de3059436a93b06240e654999076213c2fd54978d1216542c9806107760f923e5c7cb2792528aa3fd47f099517e631085f8a92b142ca4654938f1a220aa48c8491005523e418853ea91b062427f54838ae200daa40c51709e151fe40888790d7951ee0498097285612f440f9475901a132aa39c69f0d7951c616c837ea8df21cc265865f0d7951b63058460a8d715c42b78036a8cf0d4c38454658d461af4a608386a8c7082c10380f4a8c30b9c14c545d828a069aa2dc84f107551563e38786a8931bac32d86bca88f220417f87c7068151064028820a87f0bfc1a05439845a0a02a1bc09701221182a1ac097012a50baa19cfaf0d7950c6049809103f20692a17c5670bf550ae25e84f2a85320143c547ef80d21fbca3c826f284f51f40068258a83f025c24186d8a833026408380f4a82b007412554138a12140aa08c3b708364e8a7fdc1fd1ff60292a02c05b01714fee02e8250a037045480d53c1875e10449dec3f91f4a01f29d9c1e5022a0e9a9d0c06709aa21f49d08160a75f067c05253958d3609429c7c0410202104c03e52f381fa11740238194a32b143c0e751918082103c1fc8fa500f545ae97b840f25e5430e8ca85a5232141d683a90c301f245aa83ac0ff01f641d29c6c4910c794e260f3812903194e1630c847aa703038406f863ea6ff0b4c17a537b814a3fec0ff536d821e01549b65377831a503409884fca6eb0bd49b9c0f309614dbe02b8150a6c710d40454891886622429adc11705e94d4e2478538a6a30b4c17b5337a9fe08421e1c3c307821a3a82fd41304b1416e2ae84aca0af0b4c1c89048a09f0ef41f2439d87460e74384504d891e10d425a4f9d855e3e727d4c21f1f523f02824c11705f1411603781ed01e940fe2a982189ef301747bc8856a0770e643845031a9ca029a815cf5f287140961bf901186aa4042811c2d505e1407e22d80a6a037154c10b50158aba4e32808c3052759401616981f107653fde0f88ff6a0030ea41fb475b83da01bc3ad4fff82ca00cc9d14ffd83fe029c7fdc7530f253f9624e8fe49ff312640bb4ff785c24e227f9c499080d3fbe3b487549fd707b478b47498e9207fa7f4c49927453f9638d8fbe9fc70bfc19d4f959f2a1d527efc03504a13f6624693a28e6b05749cf8734838f041c0e34fd78566) (q (ReplayFast.packedGroup 6 0x1e24f1c073045201bc983967d24851ea6114807300da444c037967d21491cc607680eb01d201b401391fd239a598423a82bf12da278c38487a90e623b3a4f1c5cf0d961ca43908a3f13c6290c999951d297106ee37d81bb0ac159fe394870907361582b2dc06d2c86422cb2191f7081603ac06d967f081e596c8fa9615209247349d382f4acff01cc8fd567d89aa24ca990d31b08264c82b3dc07300da444a97cd2d124b2219c97c5209804a006490445858c22090418b95ab0b0959e62059674acef47f481a54858592521242bc2a710ad59c6012801902a5594e039806f24a556c6a9494b88377009400c81bb0295538601480190a1a0f9297ac353031943ce879828d12d90fc6162821f0522065405483f10eaa06ac12c439987324122904c35b02a5480635586d0a3fb00a400c869b07d139ae7358ecca3ef03b4038806d00521e8c011c0231dad11ae07680db08d612c2114d64304514766ad894a2a39b00a400c83e90c2a0f928dcd05725e946a625886150bdd423633083129f0301cc03892cc845301cc11491fd2cbe15348fd4229881603b406d822908223e049028fbb24113e06b388939081608a42078f8100de15342a991a72c96472a7c0d65b00da2d0c0379203235247dc2ae855b239a538407f967508b611cc233908d240246e423f83af2ca613a422287fb1f0218cc7e091d8aceb03b406d84b0a11b047c0ea80ff08b611d489e8f7383363dca114c06d211a102c114854509ca422a114c06d0a9a422a113c229044e19bab39c6b90cde21bab38c53d2cbd59be2b68594acdb009400c851102a559ae2f785ed0ada1662b34c0eb01b617bc30b82f49113024c444566786b20cd2b32c7f90f39598e2b2857eacc3163c9fd565f881658522e5c7bd062d171e2e5867d0b8d597607480db0431596e01480190d360fa47a35619a47e05ac9404f81805200647c05263804a00640d98152a2d3163cb0c4f7380763dcc0534fef833e3fba8aed15d24c606748b4515d833e06648ae565980e601bc90d8169238d595e34f870eacab0ebc222554583b25512b29c0e9004a063c9ac8ec2aca321c4adbc7bd062142aeadb86bea0fb419c83f9061033641f2833d65120ce06748555651833e0664832563381d2036c10c96449fdf029c7f78148a77b544c03d47bf8f7e528a002c015000a4ef2781c6ab1e051f8e1aa963287af0f5c3f18746ac9f12ec9f8564580de01b4b22564d8c2e4ea2ae7c6af0666573a9f6c6170e1146460a184cea18f0ea48c84545914a151449c8921218e4fb293ad22b21aa05ac93a564b82d622922a2c3330a895926036911c8a8b151498780ed01d2592438f8538ac9303b407486d50d5614e2b22d2172c8a4214037806d2c8f059c84e564580de485c03690bca42f485c0b5816d2341485e8e18169242d058612c942d02c1590e012801902a158f619982188a8b1514b0a528782d64a1aa70c16902d64732863c93903f624822a2c545086658f42a280e901da14e4452806d01b601bc0128019218e429c1998219243e05b40a891a8a18f151407480ed0a722294a708333218d590650881431331431e07480ed0a72036c036802500320864863816702a24232a70c0e901b6009400c816902d60ccc10c8151239920bea70882eac7f18fc2e5563d81d603a4038806f0d5e0cc4ae7830506fd58ee312870eac730e14b1bc7df113558d600c80270c2a186412954f186b653c2b19c50b03120722b18d61d07d158be2d19080ac4b144410948d391a658744684545ac4a22944998939125a0ccc49081fb0a8a20c44059613122d58b607580db05f123d647388f4ac57142c38456298286584cb13d591294558963558f030866137ab11c07300de01b492090fd02d64a0ab10c8d3117e0fcc464561f8c2e166ab0ec07300e2586e2b685c8ac3300640138250ac2f14fc40a882eac2b03b406d84b4ac27050c9f955858e025612b08c4390115583e16283b48e771cec12c560d83ce0592b05c50b039d58261fc80d504b1581e0278104a8370154a0d4403a73a100ab02c49b0805580e07880e10431580616380fd28f957fe27c8ec2a6b30d549ac55fd878e1a3a9b3c4fb26cd04160828086abf70d6c0e5919502463b0aafcc497078e114aafbc43d0a012e0641d884f0be92bbe427882095a32b445778a9102862e02577c13d028a2bba568cad116b204fc69848f5913e230c0a288ae91cf57dc473814311e957de09f813d132557d60388267005a03d240dc81b034957ce37383510e1157c6358871ca74f1ca49d34f9f9f3e10eaaf7c051195557b62b3857eabd7197c3309594abd3078ca8b55e58c02145caf286690cbe17d4a11870eabcf1b8c0bf863b85c218eaaf2c5170c0253ec99644c78cd2131c2c155e38e0a1c0c0e581c900ae02eaae4c56d2b91578641d880508c94cb628b84ec9e633cc499655df8c3e15a42fa55dd86b6186405a82baabb70f641ef8036817f016c05f55d9a606441c207930aabaf1a5cad255d5a1b64aec20792bcaba74acc95f85f3258d218e4208862aba31ab4ae7c7270da5573641b86650995417e82f807cab9704fc9f955c98bc6164aae3c9b1028a242aae2c29122f1570e04f809b0a161402ae0d33b0e2156fe40884c8ab7b0264015801b013656ee0a881cc9417184c50555b9a38646c40cd9132a35f) (ReplayFast.packedGroup 6 0xb9c1c541af93fe01cc20580ed01d6036c013919922d606bc42b84b10c2a18641408f3b12ee25a41e8931a9e7701ccb42919291eb083447a41afacbe154c2ac840b00e601b476a8f3b233259fc0d74f3b8816405481e41af93fe01cc0368ed5081601c40378fb522d640f492992cd02d218e43a28f5f2c2a157c0d78f3b24e13ed62ae965c9edf102c03991cd26410a9e153876893ff0e7cb1649e388ea4c820dec1bd0e11234e2099032871b00440ca838d026a5964452482b8c121baa398c639058a1ee228fc0e901b6009400c81b525ea02da1c6c40b01da03ac07480db00e601bc39881d503a6075c920920f24aa147c4f1838d06860dfc29284b48a3f1cc40ea806f00e6075c92a8f6f032a00440b6806d1daa04d4205965f0aa2152c28f8857039e227a398c40b01da036c25a8195002205b407f803d0e621e5431980788eff155c4ff476980323ed23acc3a105e11cc629e8195002205b407f81ff0a3f00440cb88f48733067c1cc4417812a0894397439981f6029a158c7690efd06be0748025035e0d0c0c641bb833e3ff20cad65f00da01cc03790a1002206548608167037659ec0368073222e43f415888d70d8e175c2ed88d2856301cc03685dd222d06ee03680732cbe065486081bb222508a602180fb1fdd06ee2e7801100da01cc03790a102ce43f43678731082d065603680730aba444a008c40b01da036c25a801103760654036855d2c8641fa0cac3990a7a00440ca81bb0452102c039806d03ae0ac43c88edd210a43f487d84850752155c28f875920e227fc0e096708eb31d6407680db00da018c012809101f6011c3b282c9096243a422d80a7032e066caa090b08a3f01b403990fd00de427426a848501da03ac3f8882b07fa147c2ce85a50e16190488342b1802201cc03682b12c8642224ffc55b0e12215e07680db08f212c2158c22903760654008855713fe0ac4205806f00da590c843907b081a13548478857234527fe11487a30376065400882b113fe21762ad87088f47144c07680e900de01b401480250dca2d943d193f709aa217451749ff80da009400c81511d8d25b635f951d0c99215e036802500321a643678725211e443c3d88a11029a0f441e6850f146e1ccc4ff4749881601bc0368b651d96427c20690a90aae156c3678748856301bc0368857056241ec85496710d9e599a42bc06d081a590c84342b189aa03ac036802712da0ac486b908f20f259c442b920906aa43e413f90f2a1af1c1c38086f30e0a006401386cf04964e9c19a42b18032009c158824a92db1354382840b23521c14036908f21ae166c904896d1332090451b4399802201c4036964321010046039807107320044b2191dc8e93468c3844011a32e01041cc81bb045201ccb2f853d0aba48a40eb801123da59c40378073248203fc0cb87488023590c039806f234a05ac8f380ff002148a60399643238d1d260b5874900f146a6367966aa34703b406d91a8a3370a4405451998aba58528cbc40b01da036c25a8073032a0e640dd806f24961574b25928c8feb15b42c947318fea235c43b86be8733597c1cc840f032a06ec037855d2c86468c0b591c4873308a420581bb032a103c208967907320fc626a88c88733001c07680db00de009400c923f1ed6468c92886cf11ae12d435f853d0a1a15742ad887124321ef407f81d7029622bc0cb94a303fe22cc3ca83550c661c247e0963524510656205802900320f94012801902a206520e3c06f00da075c0ee9092832b06ec3988229038e597cb3e850d00da2d0c22d8485081647f4075806f239a11d42ae855b224a465c38481d7032a0e648cf419580de01b483d80f9007610448d580712336018c00c8027058a0fc40ca9263233140eeb1683a1874240ea931c2890b1e093a919c6cf23eb102c27151e780e201cc8ee82c523ce3dce1c8962c838f06ec114840b2cbe590c2ab807300da3b548fe91cd0ab61c242ae80290032471c0e383e493c703a40128ec306aa063a0e3c06d00e6422403791a502d603fc0ee853d0a2603a422d846708ea44dc01d81c7236a0d0c9bb81971ff9071e0b580ff038d1cc620591fd037608a407680db00e601bc01480190e6247341f2845b08ea278c8f69241231607747b984b4a3bf1f1418b4f7380da01cc87e80f900de49043c8855d0ab6588c941870924c6071c93649e3ac86102c0dd822901da036c03791a109aa12d42ae964511911ea627591b08e63102c014801908e20f920ddc1bb081600a401280190e62143428783e502a61ea2398c1bb081603b406d84af08e21cc43d4c07300da422c8fd840f23e91cc60dd840b01da036cb3684ae88d707e42a341c7823e3dca0ddd65b0452144c20580ed01b601bc03180270f52001c4f1965f038e103c208967708d61cc48d3923d249a49640dd8101239a59842af922b0962487401f845b08ea075c1f891508e6308a4b3e81c688d7144c07680db00e201bc8ef923325924b440dd84d508d5071e0398071259a01cc03792532cb601cc0e392f688d71cc425841c7845207743d4965f000e144c20580ed01d6036c0398063004e0b14b41816b23f640f494981bb0abe473498d81c708d612c49c29193263a120414092f32d0b0a349715683858a1ea4080822903ba00429f2c6b927ca0c4ab40c101058a1b643f587450006))))) (q (q (q (ReplayFast.packedGroup 6 0x27aca2d86dd0126025c04a85f90bf629ac33588810f8e0d041b289ce996f1b749a44929996e244c30c8928996f17fc04a809104820a6c50ec7af27921ecc34b83110cce1baa4bbc9bd06ca283a4b4c85b0f660a62488c031003a094247ac6090afd239e080873a913f1a34198489da83a01ea434c10b01791ee624b82db0c791cee002873a8f030f4ca92477f8c02182c3048e228ed3183466147599ee645b493247498d521a8c3538eba8c73176c31c47318d6a15b42e1472d828a2252363cc1b0c731774633451f87a60f4460844e5826257fa082c04f086e04121f8c4352c0d093e116824e87df1a3c1de83458aea00da1a1c69f196e1c3a121c5b12c09080e1198f06838f07640b5902b1d7d06be58d8b2f04822c720cac10f2c210346307857e8023102cb0a806f01a2080c0ca8011035e071c12192570aa648740b688a48487102c03781c7081e4934a70872d22a204d42898243243a15840cf816d0df6465444f42438816071c037840f249a4734a708f7500da2d94289967f0822496479d923d0e5a454407480db0abe45a4915829104220d6c48841c780de01b485240d181a2597a0ddc19f12d1034610181af032a004420581c7081e0344121803d0aae15342ad855d0a7a01bc0368b6501da036c384877f239a4864927914d01fe05b40eb8f4d0375090e03791fd1ed50346208840f007a15342ae840b00e201bc12180d101860d0c0b681d724b6493c91a91691f5248b21a1c0c300de03a403880252432484c910921f0e5a21a48b481db22864854908920b068606340cb897684871044207803d0a9a1574037840b00e2018c1a292192426488490f872d10d212148a19215012203e416294e90db21d4c3cc874500f245a4908821f052225a409e8242868b1044207854d081601c4037806301fe05b41a2967507de493c9189251229a1214434851f24764834162863901261ee21f7c06f00e2018c396846722aa451c8a9914f10d2121404b873122950d160b680ff007a14f40dd845b2cf1071e2a6855d00de01b41018b65035e0654008840b1d96424c85381c707de2174272834507e2418a272c48500de01b406d80190e5a553428f909f08b611b484883a9214604740cc84eb088a1e040c043f180de01b41018b651d9606540d783ef10ba15742a690a7038e121484985570a7a0044205804301f6067c1f890a909ca0a241ad88e726f51396036820300de01c484b81950b4612147658b65035e03ac06d8769212a407c3ac909a87e301b40378071212e018c434909b058a53a43a98969014a4254144876887df102c38291cd0e91080e47a840b2332004450e8169032a23d420584e5002228740b4889d032a104420786c711ea046c0d7840b01d601c4031853d0ab615342ab906501fe0fc496583ef1f6a080a1f8c011143a05a41f88194a0cb01c4031928f24f24a440ee848509aa21a4b40927c943b1b1c47a8011035e065450e816723ea102c03686cf233241ec20690be943b23d40ca840b143a139683c84e4943b1b1c47a81af032a01b450e88d70d9e23242a684d5221a10348904a1d91ea102c35b84e28d8f23d40d792330d8d26a625e84c88d8f102c47a81af032a004483b906502d200a400c83e91352587436384e2935301c4036907b1352168c8cc90b8935328740a189a8a0f701b48cc90c8a0f30fc42a250778022059c832c8f5035e065420580290032419436396312c41419620584e311e940ce02181baa03f087cb07501b8f3a095a80ad01f0a8d403e27d818e9ffb12d442ec55710b90d160498091012a03ac074806d004a009c7fe906520da0d1413f835b03193ff6049809701b601b400c851f2a9a11b485a4ffba9ae1eaca574fef81f63fea434d1f701da03ac06d86cf209259a425a85ef05ea155c34d93a68407075408d886928a61e540ff8203033e0e0482491829f6b14f40ea80ff000e03ac06d80190e5a21a4a29939f0f2a1d2c0ff82031f82065c1c080b705f2403c7eb92a290d3278c8dc43ef83aa03fc08d8639058a1d143198f5f0a6a21a41f983ef284d3e56262868e91eb23d4008816911493e063a2853504b93dce0cf819922c13dbe41a854691eb065447a8f6f07de23227b7c8f500da00447b790c5035e065444e81d500da01c4870811b081603ac06d806302b61db47b9945901f6040c83b90f70e5a442c1d4804b082e43bc15082f49ee701c403690e1058a3dcc87b4f6f91ea065420580ed01b612d4036855307e2447247ac06d032a004420580e901b6059c86288f50432154c88e84d52c8123d647a9614835f004403688a5035e3dbc0b491009edf06bc0379242835f22940088135035e5912396c0ed01b61cb279dd1cd23fa03b407580db209212c425a82f508e24e9a4ffc4670961278e0ee838d89aa05720cacf3b032906be2059198832b01cc983838d00e627fc79d92f71e76102c0d791fd071a00440ca80730202594c0b48f9513c63e0416291691f524ac24f1c07300da3b5420580ed01b600644f18f6f095e55342af4f95aca6102c03991931f6a05a408080ed01d2036c039807100c64b3498e82c50c720e4c3a287470ea6406c7ca931e9f6b00a400c846707c93e560ee95429e77102c8cc838c92ef087c1628f9512d30a4405241af871a0654039840b035e466499041af832a00440d7838c90af) (ReplayFast.packedGroup 6 0x5902b4bc4bf1c715a569978d2aad2757b4adfd5bf10895a461208bb4ad1f0f4c91a568d8d2a20dab45d3992bd95a260a184caa43f15c490f56778f8a59dab43c60f2d0b0f4cab1568387a213229acc6e726b159fe3038882acfb05cc13493acacf718a4352870eacf312f4ab1549f87a6527ab3bc661062159d60a192a2ace70904aff5671827e2b5a83dc6710cea170a832c4d522793dce3818f7320f6125c832566d84d24ec2ac9d593099d59a628c870eaccf07cc1c356618cd617d2a41c59b0b2a0f84a4155abab560c5ab10c8352c41597e28c888aac43146429f55e986aa1424b10844d03123dac27f86890d1a4ed42cc82d908de0f8414081cb015a009caf4565d8d164ed2b2dc6b50661596611f8594aca7137c36855638d2a558ab25c6952c96220ab28cd5b1a8a3c446b7562d82862a12addc6e706aa0624b1640ad815a56eab25c8112c255916ac99612ac8307cc1c54acf83f207d45674d579aba18a46ab563b8d561c72b1ac71d0c3a17d2b18c69f0db6583a7b5c50b06aa3daaafec3c52bf9477e8ef86ea996b180c65a50798ad218a42fa4c778c0e181463b5077a0ee41e47838355031256eab16c4ff0cee1c22711ce230c22183c65c4e2399d6184c7114cb58c0e181465a5077806200cc83b5623828a4a8eaf592a2a3a318143018e24a37746ec8e8819b22815886261818b09fd584624584528f871f0c3e288110dd619942665151a2a21332b07c697286520ce28c8832ac1b5294267550b8dce0c14a855605877e124c22956018d4e222aaffc6dd0ace180cafdd3990b012e0636e85670c062e02af2c14528f5519e3739466abbf0e7c9bc8790ab5f122c25a45cb8b961af2ac2c51b09d955b6353851b1115553636d9014aa77122c3cf552580661e7aa8ec5191cc553ee1ab8154a9c3215442095eca9bf1a443498d62a9af00444fd4a719472146453854b5acd6166aa4cc2cf050d52360188033050e03cc3cf52cd81de03c4966547f85b207a41bf545b903a523aa1fc173287d49963049264a88f00cc0108150a85f00c476144a7894e03d2a13c6990e4a1c227d0cfa10d794f3e3518e78a763180ca1753af826a05cc0e653a18306072a9bdc3c70f3d4c8e39095f0a6431b742b486a12ce508de11b8fe2a63b1b8434b956ca637204442252f7892e0b6c966501fa03e195c32c85fb15de13ca80fc881239a4f3480f52f58d621732968c23b045a1652966c287006a1e7a925cd2d249634d2965c3dd2b914b260f38129031d4a8e35e928f90e21ef44059152a51b19b4265527d822a12d293cd6510d7d492e9258d38a4e321cc35f52658bb23eba931c8710d7d423641b873910e24f2484686b8a4b7146c7375259a32e132a3fac5e10fe94956a5284cca4a7214c927c8610c994936352963aa49742fc6974ddb8c4a376a920c6251cad48ee0a281431531172e2e58870a46b12f4a1593cf0991483625d920ca467008412852318ce21c221c4c2ef057d055634c815485730ae41c4522d81de0862915c61f1cb148a6a9486bc8b4f0fcc2d345fd8ad218a42fe521f845a166290cc14527e548360a2920ca41f0f742cc48518c422142906c6a328fd350e6b68f111a85482e42788970e2148261f082490b3148063358312a34b1b6c8d251fda7920c4a8fbc6910d2a34da8fac6252a79479e3358340a3bb08fc18b4a8f8286051454751cd8dba52628dcc6db106e21c4a5c498d802226328d4c65b106d46962fc860128b5468e16782f8a33705148ccc4cf232f564418b49f5802227d28c9c69322992a0e0fd8a82a2db10cc8b6518384660b5c143516d883e171a8b4c4210b9a17a28b0c61f264545560ef8216a29b1b74301914ca2a7132c8a8c66d0625453e3709446a29b159ca4c51478d2a0514a5a51218db6445e34f9432a22718247584faf9f5e1afa532c6010c122992886c6a32865340637086dd1a01442e36d86dd1ad940ee0fc90148f471e8c81d50f98a1e57ea3abc0690ead071e07f81c68377040c0dd503381f640ca879c6fd2b0943860489600a1af07749d047818c061e02022c0452335105e0348416a17f1884af250b98c0253ea807c2d32a753ed602193ae89eb12fc27a487f88fe21fa43ec06b10f93e762858fb49f2f07ac807439980860e627c9c1292c193e3630095de9f0b1744a6f4f8382165532765c10b1f39056e033815a8e1b03e4386478381261b9404b8f9327623e3404a8f8529ce3e0c3c18f970d0619ec76550a18dca1b9c84ac1e928191e8e074806d00e63b5437280ed0dc61e8c29d8eda89cb07ac27250878e3e480283fc6132b5d3f4602b8fd09e0f3c1c83c80baa0f711542298035078a52341425079803e008483bc28101e6114a832c7030dee1c7433f834b09fd40ae2d2873aa03f19a42794fb5831214027b9c7050e063dae0c48f4d89fe1a349d64f3b81260254a1f4f0781be0384140803508a53b2e2d285cd129132de24c9410940f069c0a28a1e93d71b6c36f8a5492ef025c51d932f14991186230891892531a5c370883a88c3253c2ff84611251259e2f086d3063e1712230c6dd0d2e025c048883b100a1182494c6970bfe025c04880951252185c30a8a0912ce1b74a2d85f90bf619ac4bb8979a6920a624bbc2e713b60cec4bb492992521a5c2ff8091012a281c30c897914ce1b7465b829905ce)) (q (ReplayFast.packedGroup 6 0x5ccc6938d5b23ee12f46b5972326ad5c2e1ba970aaeb7144c29f56959a4a346c220888310465a52b1ac5132c695c2eb998e4d23ee5c2c692975b060a5d82b2bc62111024cecb2b5761ae6639348fb8d252ec25c94441881110465d92694c17326aa34a2bb0cd1b2dee34e2badd1211ad95c2e69297252dc3443469e569d9ab2348469297252ad7220499d88492dc147360a188c69c9b5ccc7268c5706ea473434b970b2dce220c40884bd099604d4b3c83cb1102212499d88232ad65a74bad8173060a5d8ab4ece1f2dc23ab2ab5d70b110620d47548ebd0a2e14fa8e6d70b0d2e5b9c44188231c96396c70384412d393936b998e4d18660dd465c86972b52473432f94329b8f327c9ff8dc6a39b32e434b95a90e7221cc9e49563079655ac8e686610d423a542b68cb0a39b56a4b074e4dae6639348e683752ec132c635f8cb106215dbe11f8596aedb15b42cb5761aec232e4bb3c305097a1b7c34b88832cf2204441183cb099604d4bb181731c3a3c749a28e80aec332e418284bd0dbe1a5c44196791022208c1e584cb026a5d8c0b99760aec70d54bb157619c3a3c7470951cd86ea0c1436f86971966220c4119767097a0d54bb68441268a05cc9d68269239a197433583552d5e007c34b873910e61ae49e985cf026a5d84ba7576dac623882bb3d7671d555dae92d84eeaecf32ccb184e4d86ea3932b4dc5130e393936bb38e4d0c261b7c34b976b08825a6c34b932caed71a5c72e869f0a2e222abb3ce4d0d2e5d9c1ba8e08aed307ec1c557678dbe184c440933b1c0a1a7c28b96ec9c9b184c36f86971bfe220499d88492ece0dd47265767adc23922b96c4bd079a5b1c4d4844110165cb4a4744ed8a2613b2b63c3cd2d8e13227f7c1d71fdd5b1e22f8805101d32c611f96c68c2732c43098605198532c6702860719615d966928355097a34a4b3c84cb02e60f2c09a9763ae824ed4b578599003e5d8638181069a4b31dc6928c849a533874a158d29088235b2bafcd1b1a5a492e69a84412495041e0e481cd020e02eabaec4b92ac55d6e70e942b1c5e110475e5759897a4d12babc6210c99487e90f82812eab007c01a83e4aea71b7c36e8e86aea3197cab1574fae824ed42ca55098d3615b4a8455a98dba56a2ba6d4490f8a0c443338661286555ae65c96309c3b12f4ab54cb39c3a18143038cb29c3b38743098ce4ae2f15c42b79716ae975ba441b422f86aa5d0430a85930b2a0f6c1179716ae9319343b4c6010ed14cd6264881310221f1443c9334ae8f1b7c36e8e42ae8b164c2cd857104955d0e2888615004202c41f0953aac7758ec72e57418d1615c4b57571d82a25c72b9fc1f126a557a630a95e91f395cf606c80e709695cee25d9562ae73004445f43efadea5c5c01284c507dd5bd601884c52de95cde013823d04fa03d21f7c69b2dea0fbc9ce807100e603ac31f85ccae6b026c01696aeae670dd4b6d973186be1caab97c9a513465c5aaf0c1cf01425782b96cd6d0a2e353ab95c4552e53125424b95b6ae4f15a430f85f6ae4b1b7c36e8d4eae4714546a25721892a14e2b8fd71f1aa614546a3571f8a32145c69d571d86aa5c3cb8dc1e303915c662ee8bd09f5f1a447d74d258c263492b8bc355061600dc186c1852d5d0c2e185830d006d5c5604d809903995c4e10c81caa7a71a5c9e957118dba5482b87c1c9039a041c10c570d85ce33cab85c6df0dba3a5aa24c87b28915c2633386612c1d54eea9d847aae0f11ecb82c10b09695c0e6728dd12e030b9c1c256ff859e0a02b7eccb919ca3a1c6e882e70dbe4d7a3b3c1490ece07fab7dc881279a4d12b7cc3b908a55bde220932cadeb1a6c373830b0ae21a3ab79c441217d5b0630096c0a8b71454a2d932eade31464b77c6a72ddb188438756eb8c5254f2b74c6010c1a336ab61c6012d855b9eb7386050c0e32eab73ccf30c2638aa36bc5e10dad32e63008cb8adcb14649f09656adc714646dc5639ac721c42b70c4412da559762c9965d0b35477609a91dcadbf4cecb3d56dd8b92171424d93a2a597185496556db8d3618549ac532d8dba22049e68517265a5b6632f888aadaf05cc2795585897e5612b6ac6210d4e1c42b69c6210bea197438855a98db61b7c74c54198a1607340e48f07089a506218ac6970e7220ec9e48713062a56a414d56d18e261f6c1c255a9814256a2b67c13503e60722b52c2412d4a557ab3cc6df2cf15b363eb838aad6f5adc0d456cb8c4a5b261738650ad8f173c2cb56c58a163dac83b86152bd15b0e3068cf2ad83183467a563b9c8658ec72b43ef8dce00dc18583eea7eb14649fa56bf85220c5a65cc60b0c1a32e2b1dc517249956de38f963a99d718343048ceaab671a8cb0751fda3fa196c33395b2a69b52e49a688710cd656dab5ec8232d77183c44156b999ea184475956b78d2e1e243c793c90dd6199c189551d8a2e5472b5ac24117815ace35a85750d1d5ac61208bc8ad531a2433f96a8ad5f4eb416c8280a3fb1a448fe56ad8d2250cab55c241177d5aa613185cc8d771a4435d534b87964d2ab53c05f07cd47f6b0787390cc247f2b52c66124f14fae3c693eaa0f318a483c94232a795a8e34c86e7060a1abc347521fa43e0a02b50c4bf19795a7e1208c36a77f4efca5c569da65e38e2b4dc88310464cbc71d534b8c064d2caf6569985c6) (q (ReplayFast.packedGroup 6 0x5bac66c86212d91380e709932d0a2e3874220967b1c0536c6ba1861514e2303c4b984b70c0236c41ee97449b630d5418297351bde0f2cba186152b521a5c7188db11c8e294cb8b8e409b6359e46d84defae861854b0a97170b2536c672c8def0bae36c2718c3550c2a0c14ba781732e6a5d0cad486971c6238f47208f4d2e2d39062c996a307965d7271eccbf27fe3902718c355060a5cd428b88830a8a208cb8b84ef09725a8a709cf1d1c265d6471d4a71981e25cc25b818514e10fbe26596cf0a85061625b86ad0ada0d5434d86e7060a5a8c1f78dd1030a38f471886f70da6131418f83c30b9138f62b696a30d5a525c37b965287df0d5418297350ada1854ba1859307b60fba538d5a90d2e0d545388cb91ba220dc441817310c2224c411963b1c7a38b4bb38e989c7b32e470e8e931b925b2c66d4a7186aa0c14b9a86152e8638f41ee85932e2e29c42a24e3d86aa0c1430a974f02e65d0cb9a8e3d0ed25b04b7485171c3a151440f9717101a164c1e589a89c7b56a441b888310c2224c411963b1d4e38746fd8eb90bae38f2753ce931b9237d466d85d726653886b908502981f3a9c65c8e210dba173c34b883710c2406460793331795406636e8697197220dc43097569b6336c46634ea79c4212dc75395e90c020d540c485132e825b6c36486150dba178431d85e7060a5a8c9d693b5097209a42cc8ff307964064ab18e3b1cb245846f750198dba558c31087151126214c2fb856918713d362a28519145d3a9e25b8e210bc2173c4b983552a7a180436e86971d4e220c4118f4d179638745df4f4d8dba1a5c41b88611e9a4ccc6074f4d8dba220c41193ff1c3a314a753c697177636c636e883710c236c472c8db70c3e395a6d8c6dd106e21849ff86211b62395e173864e9c43388472b835503125d0425b85e7060a5a8c90f96af0986162c00f81512ec5395e25b8e21197217842e789730d2e56a441b88932c76395c0b983552e823d3425b4e21896e0bcc2f083550c2a5b6c36486cb1c423a9c0c490192c8218345e350198db6377c67a82e720315906ba083052d464ed425c85990796558a753c973096e1784b6d86cb1c42173c1aa8ea72a7b05ccba08f4d86aa0c14b5796a31d5b00c401a84c49d4f1a5c72b96c12dd2387428b8823113218349268cf09caf56a441b888310c2208c72b8e3d9c7a33d272bce1d18a938f69998dde9c4318ec1798db31986397472b82e70c4a4bc24b9c37512e538361ef859699c7050cb224cb38d1a296626196af003e5c724b9c35f12e520b6416885e92e70d544b98697096e29646598ce31baa3aac67486dd106e21841738e0d060a3744ba796c52c8207cc15c4e0d8b9e4cca671ca59196625cc34b84b70db6338c41b88931bfe5c44b624dff86aa374618286af2d5e00d4b7a4ce38db62964659835512e65d0434b84b7106e224c67196c50a26493475286ad060a5abc756871499c71a5cb7e4a5992e61a5c25b8a590dba180441b886119c637545308ce9045e0b9c2e785e10c9e339630f8ea699c70d5430a897319c60c14ba74ce3896e25cc34b8a590dba180441b886111261784310953d1b9e5ccc6714a5999ca29647558dd105ce08bc36d860d0b9e178441b8ea510c21894327422f8c2a0d54b2e83dd07c25cf41174bc19782291e1738c0492e70d7c0c4975302e61a5c4b98cb31106208c5238dff1c423834730964b160138c63fa83d90989383625e934509de146c7064e219c425d647454dff9c7a37fc9a284bf1c61291e34b97531966220c4118e491d0e3aac25e976a92e70624ba98697096e30d4b2b8601106e1bac44188610f66208c4b981892e8618540b9809b1baa29846748e8b05ce5c5ca158f4d0c3e17cc753932b0bc259624b9c61503125d0cb2b97530d2e180441b88610136188452396e112e65dc4602497392e65c5c2c983cb2cf15dc6310973385ce3d32b70c5cf0c99595e0c497530d2e33946e8946f85ce18349af4f4d8c1a1942756c61d0c4a3a942f082630b89291e04d81892e86291cb8b8cd51b860b9cb6d8db5031218540c296a30b260f6c2624db58bc21b24179863b25f535ae42f933b0e2912deb998e4d197212dc8fb8db51ab635ac36e8f4c9b6b0dd475683551c9a0624b9984b723ee142cb628513221632e4a378db52216150ab20c1f12bc657360708538a8df442c69a96571a713ab6b9984b71ab21b748fb8cb92dc112de1af84b69b6b07cca3781c8896f1a5c25b8ead06ea36d27a6c837106206242858355202a14fc0f9851303963d3478385009073144c29f95cd2c8220e26dad7331c9a36d4b6256e78db61b7475e4db59b6a0d540c485132dce142c18296af003e041c09a95cd8a7e20c440595cc9b6b5b9c72d8cc51cbe36d436e976185ce1884abc4ead896e5cccb7386971d521b7441b889306ea393475496c51d5a5c4628986210e295c2624a8452a43f4eb416c921e896f0dd425b5641826a1f7ca24d641039132c61e693b8896f0d5472681892e82142cb9996c50a2632c465c84b719721a5c43a8cc71cba5c446db4cb18d2e32cc6588dd51d565c446744cb1996621d225bc6972e124a8ca2481350f8a041c0e681c900b607cc25b8cb0ad8b062428596c50a015c2e36e88369c9b5ccc72691f71a4a5c2c6a89725221a34eab91d1211aa55c2e726970b1a6e) (ReplayFast.packedGroup 6 0x2f2a564c35f159140660b981c8a0274f1417a4f8980ba3e22753ce5528461c526e6c83711263c42277c517275a05cc2774ac9830a33ac5644c9f8d2a327a6e4c1430e724f4c406928c993f145c64f4dc18286477a6dec6930dd61ecc99585f31a41358641b8d3d8fae215a564cac9030a32cc1ba95a9202605cc69e8dbd030a54741ba95a91ac239d469f86210d2e327a6b0c6a71e3a208c44c88830e1e1a5c3108d609b7b0614a8e83752b523a347318d4b0c421a9c34b8f549a7b39e47488f1d1046220c34b8d64993f1d0c38a4ac9a02605cc6598ac91b7a327c0418dc11a7a333c31087151126207470e8cbc9b83020c5608cc919b607ec417c6a70c4220bc2a04c9f993a34f464f4dbd95921a4c809817306ea32ccad48dbd2b5222049e688370fae37046e484efadb213ba6e4c2e7106e224c3eb976915f25bbc5824dc185ce5da47a64dbd9d4e1a4c41b888111264f346e08d3d09de36f432f96ec9b8336e4b778dc89a7b3c7441188991e212b26809869302e60dd465995a9159234f4ad48dc09593334c66f8ca715923c7428a81fb2aa1370641b88810fae4f3442b81fb160e3c7457f4d3d9b9a34f46e0501399660d5434c90128107145c041431584820c52809c3050d5e25ca7a6c5170a322be2753c5172dc53a563108e93a41639562b385f69c9b18842fb429b84820a6c423c8472b3d391e37395532d5d32ce1ba8cb31c793906285818920ee140271ec50b031252542818e3183e25c82675c60119d5388e72a8e331c271a9cb2f4e038dba5a2a423c7b3108d37fe644889518f525e617389789bdf0b9c9998d050709374636f86dd1d1936d62ed8bb69ad707ec7b74d67821a073a6acc83b0ace560269ed3551e3934d6296844d0a01346e24a8532894f125cafe879e893f127c2534d0da8562bbc2fa4cb5899a4c6caf6445f8882117a63fc3d12cf12966086808a948f11041e989a9246a203c0b9884f2cda4eb24d1c3d32e75264e65a8e2292e71b9cb5793ad006200d4262823890731a4caff47818dba1a549cc87808a5f007c0188dd0896f07249b781ca845f050c8cc41858a5e06140c48973096e264c69a83752d8a296469c8513045e18842e785e12e9234ccb6f885e8a5f25cc41c8185096e268c63f8d59031214bc52c8d5d2db608bc3108727148e36d2297c8390dce0d540c2850b096e25cc6ac8c7f0d2a062434d83650e3e34f4b6d87090976346c2978d091022132c09a970e907306140c4897306aa359c25b8c850c1a20e4b6d86150e3e442cb20483992e6359c64286e706aa061428584b70c1a1a540c4869b14b20d9438f8d0d0e120b9c41c8d1a9acf06140c48973096e359cb6d95e90e3e1c9c2898545045e1b2c2f086c90c760bcc6b586212625359e0c2837514b32964b6284b70a161b9c1aa81550e4e06240f8853901c21254af18503072619fc36986d51aa7179c26f4d2f8bce421a68dc50b03123dcc2804d098dba59fa681c6bd267a1c420c2c1851a065b6c38f8e4c9a0b1cfc3ed4d03830a25cc65c84b72e4a340c697869506ca31fca908d089a070d94b928cb91a06321469a8d0d0d2a20dc69088310c3a5d6cadb4d03ae565c946828d2d1a0631e468d82e708825a548099549022e03cc17b4d058e3e1aacb928cb90d2a341463e8d071a42187430f8d4d12cf15b44b34d05ae4a32e45e984bd0d2a11046828d5328b631ea682d45b1a09354e69093570c3a352628995b69a530b9c5ff4c7782ce1502328c691224106164b98c771ab219444b98d2918ee393432885e719720d7c4b98d350d2a32146b695a91a1a348431281851acd31de4b98c771a9219444b98d2918ee32e4ad489731a5a354c34a862106be31f46908d069aaf0b9c6014c778ca225cc63b8d572e86393430a83dd0bce164c2b8856f2e5d355e63b89731a5e357434a969c98ef19444b98c771a530f74ba186151c9a0d542f3965d0b26026cb8b971f0a8931de72689732ebe1a5463b95a91a5237fa328c6511c99347e24584548ca30d7c32885e10b9e56a44b984ad2db61b2468f8d591a1234bc63f86011aae1a546a7c2e710c9347e179863b1ad6347c6838d4f18fa188417392fa9ad718ec6b68c891a2235a4173861f25f5347e179863b0a2e347c6428d0d1ace0b9c31292fa9a3f18ec31093652651345eab293328ca356a44b995cf0ca235746ac8d091a5e31fc30086952ec11946ae789731a2e31e469a8d391a5a340c3b4862105ce145c6b586509a2f573c68b973d1bde0f2cad489730d2a347c6a78d5318fa341cb7497609a430b9cabc4d1f897a132440493cd1a3e145c70e854502e608ba68fd6c12cf1345e68b89731a3e348269dd3cd09dd347e68b89731a36345c4b98d1f0d2a56a44b98d251102220c9e68811060a5d9268bc97308b656a46928d171aba35646978d490d2a55aa68bc45b1a4a56a469d924b08b63494b968e031a2d34ee6a98d2d0d2a220cb108d3a9c07110434a84bd265a5b1c68c4dd182a2041a6d8c519249925ce1af8972996706242858355196525ce1ba897299b3041c607c05b039925ce4b98a5983120d5425b850b2e820c1452c96a292e7303c0c2897294e30f34ab1497394e225cc34b84b71b6233626e3d5db0b253366ad48cb91106208c41b889310c20d546e881731c06336474a8cdf1b9a187cb644cd99b8e)))) (q (q (ReplayFast.packedGroup 6 0x1c424b4cdd52ac615ec92547819d06397c25d8cf71bc25b9c9aa8693015a143c17389691d36342441b881110461f5c26581350f0205cc2798dbd048235ba4b4c0ad0a1e0d540c493ad04d20b644d18527040e3e740e5843d014225a49d84c7fac6e1c42577c6ad193d25ce1b8837313451a761af8aef19d61a7434980ad12e6328c654869318fe55b46f84ca9894a02b2651d67907a212946fd49739c6e55b472e469d99d62bbc357869d097a32f42b386df09d21a64056835512e605cc2528ca30c42343463e8da9195236f4925857b2cf1328e25e8cbd195e12f465e84a5194532f61e885db2d25328e25e86df0d2636ac684882309e636f41208d18993f1c9426d85e50da11a7636f8355193e1a743568ca30c4215ac65e84a11c6915ae28d8c7d0e1e05cc449856b2759328e66384a11cb1327e36f84e9015a1c9434c835512e605cc61f862118fa32f492585cf0bb61b4426d8de698fb1a9c28d84bf29661c3a577c35f15dd0d8e1b0836313452bbe0568ceb15de0dc41b989a32b52300c63e8e670976558c1e884a51be931f63498e8b19be332431086a727f92bbe349837106e6268cad48cbf2a4236ba4d1c3552e6a02b40c496af278e009c07a844d0a463e7243ac3d11bc9211e72d96851c55210673489a31c35186e1aa80ad0a1e1b9c30d94268f6712f4b50478186aa5122314c4bd2d2d12862e8861f24950fbe25484a101e908ee056872106aa5cd428781890a4a5abc1bc8f9d2b760ddc0138f73278e34d407a418595de4d12056c23b030a02b474f86dd19c2181c44d93311d4102b60c2889b047602b475883751d661a7c73a8519245102b61828375015a1b7411d818507de18a43038cef0d3e020c91446298c52583cb1893ce87df061411d837506aa062428583ef0c0e33046778ccd112a5b3ca6843ef86aa0624b57802706e60dc41ba8e3d09724eb42858185047602b434886dd1106388c40884cb026a0724a0c81f307de3e72314c691222e35922e5c691221908ee182823a8af31b74b7d43458ae60d1211dc23b18be08ec2bc80ad06ea180c2e586032c61172e34992fb19d115e611d8bda8a87146c6654315a8ae136211dc23b0a860c5405681850dbe15e46678ceb2b6515e6349861125f515ae13488531ca9150e18a80ad0d2608ec64286110dbe445c1ba8d6c89df1a7c914423b8c0602b4349912104750c561af80ad04761a7c36d84ef062a150c66d86032c1d150e3088e86862b02b434f83550312142c9d68269062a58c43018ccf194614642a185792b61150ea9696cf0b950c5612086110a16062436d869306aa0c5439c866b108215aa277c23b0e1602b434984ef18fa1844b9144ef8e1602b41aa81890a1613bc63d8c7929a25b3c6ff44ef86aa06249d682690a16184438586db0d2620dc41d88751126213c2898d432bee4ec21f7c5130a8508ee1af80ad0d220dd411d95a924c908ee056869106ea061411d8cf52d724bec6b6423b815a0dd411d835503124eb4134850b0d221b743018739229a203421e85031f3a12e428983ee84770d540c493ad04d236dc6638e5d233234e41208846815b02b444d818506ea5b9c75a8ea11ca61a547588ced0c0e373473b40ad860a0d7c44d823b19ce356c1208ea906ea4d5499e86932dce0d546e980ad1d121bac44087b3279a4cac1348e41275902b644d823b19ce356c1208ea926aa4cf405687811c3d08ee1af889b26aa1a4c1ba96e71cf60c1444d8c710d26226c1ba96e726aa4cf444093cd106e224c314835518ea5bac9e28ea71c36349c7148c9f1c3a13bcb3986b50c3a05cc10185cf0b8a08ecb574ea791364cf49aa83750c5231d434996e7110220dc44993cd1d4e05cc70e8f111cd14cae120932a9d4f226c1ba862918ea4d54b738ea6a78b1a4cb7b878104823542753c69306aa4eb4134883711263c442888e690a2e222c33083152ca139060b98dbd285518a644d837526aa1a4cb738e410c5239ee67b883711263c446684e4186ea1a3471e4629913631c40c48355275a5abc00f826911364d5434983752dce4cf439c880d0a164f140568e41020e144c09a88951c220f4c445865f099902b644d83752dce4d541aa9735061a06249d682692d5e007c01393c50476080c9da850b0d2602b41b99737089a504c7ce85131fee126475396a90c52580473d53c58d2635bc6f08241295a1baa9aac6110c0633ca99ec89b2332392c1ba8e5f0d265b9c6e68e38a6631a448868e6ca65b1844349883710c2176499848478bb2211c99552fb84825d32946c7e10ea1492e3088693106e2204aff88611092193c1458e54a417538472a4ffb85863fea8ccc6110c06330a7bfc69324c93a1e34994329abb56442664cb39a761eea564cf7f1079226e56481851136316a42fd5c110bd226e1af8ac91aba32cc1ba8eab1d0e39bc353851b27ae226c3ef97029bab180c36e86931b7a2e026aec35f1ab936ee35384bf0a3652cc9eb4d5d95920dd48cc8d5c861b0d54018830c9abb0d5418286030d2636ec6ea8d5d2ada332c30186dd1d171a4ca904d5d8d261b743018881279a33a47398d5d097e13ccb3e914c9bab3354745920b05ce188490f4dbb9baa370cab68dbaa43f180cabb88969abb180c36e8d5d048236f2905ce612daa3a2a8ccc35f196545864208f8499cb188467250778482) (q (ReplayFast.packedGroup 6 0x135493d4a299ede1f7247dc21903f623ea4d9c1511b5d23ee039806f243a135494948db8d46476245cc2ff0dc21a5c351933910e21ef44058f39118608fc25d910d2772097c2ff857d0796158c2cc88d089df132c07480db0a8a13bc46b933906d621ec10c88b90fbe1384038806f2c924b3c92b929510ce0e12277c0e901b601bc277930f2c92495c0b5929507260862277c54509c1132e26584ef0d6e1382277c933127213bc4d689b30a321512277ca531272151428c8958899703b407485391272590c265806f00da3e74921930e899724e446d8a2928e621bc99d8f111452236ca39887110161a7cb2180ed01d214e406d806f00da26642778a2f142223246d78143042647642658197097223ea514c8db2c8603b4074853900de01b45148a3f119236bc07480db2c7928a649c806f0a321514b249257240605a446b48dbac8626cc52180e901b601bc03688db1b5e08641998a2914f13cc63058f30938705ac94a48fb91f652544e15245a48a4a1c881521f8f9238f2514d33910e2202cb098a2889af12ec26b4a539272487c07680e90a72288c012801911ae05442708143240528be49c8a530a32145c517524391b61464464521f94f2146451f5217a7320342864c16902ce4322904c07100de1a2c33e8330a3ef1b8417f866e99b7544c03e47418e821ae20ddc5c119b5010e02181ba8dd3059c3744c9f816a327a72ac6031ca946e630c9208a34f180caf6404581fa01127dac0fb1f6943e638f90f892e7142c4b94e7f8c2e39fa6ccc6db1b31388e36d8e22a3331a5ca6f519580ce51624b3c6ad12cd46162d2954728ee0972374c1d51b550a5602993e6852746143748293052a5b328c2c8370e721f5c9e496bf071545c634a960ca29f1a4caae514d85de0bb407a512180be413a88fc5ff0e71445e02f93b7029943e635582e10e3943169db8ca8a14b0514a51509b822a50ea43ac5d510e90dbe1b7836d01e94096300860b1c553e768f8910102d2490a7b9c2bf057a0bb4143438981560e227b6c055195537d604d80991be93d3604c809f08f53aae04d809f0a053a66993931f08224472740ce811d56145474c4ec58136027407180e520493aa62cd85950ade0f92753c16d02ce426a750d4450e8d16fe2df868e9d370d6410691949d2b12f42664e8b8a261582744c6b50b913a1ea3881e303d2072a73fc571048e165273ec127039939ee96882869cd7037c9164e6983be3b0a72cc1cf0396391609194c8908f078c0e247498e92211a14bc26b052d390690b90bd2c8e4212067cecf019e241271ec2ff067938a65ea8bd1079a2f4a711c6e10dba36926ccc6df0dc2366270ec2691fc5386e0f18cef043137fe04d809d275937f637d81ce9bf74b4cae2929a84ff50bc13f4df581b2038cb894df39be64b5c8c2828f254937ce6f9828b052245f26f9d171051a4a726b6cecf1ada3b126f8d3530a0125ce0c389729bcf1c24a6981ca9bcb14e42804ddf80c2164a067c90f019e0a347664ddd845a0a126eac1e91d85373601894149b7f1a448dc4dbd88ae15bc1dc85989b5f36a48e5908b02d6469a6d5c11b02b936a66d490a502da48726d4c16702d243126b7c2d9050d35b639e8e6a9ab700c481c4d43a87a0cc269dd2db21d2103c96e4d358d2e47da68cd29725f2447a688c4d52a89321628584c3030e3214b848502990b142c64284ff08a6061c9ce4d0d8d6a33b43474be797ce2f3a684c03d00f5340e17f833a99eb0cc4679c12d0d1d33be06f80dd06fd33b61838cec948f03ac5234ce980b63db266fc6912641334e6748cdf0a2a334a676c309006d3386008892499b70b7c1334ccb8d3e340a530c0692d01294e5308a530a2a290a660c697229d32f60b690f4995f3d34580851b15f52c1e583851515fd32a602f8150994f143ca134be79e722f9a092c125024e1a3a419c1431065328e0f1837e993f14449c24c858a1613f2523c0e906fd268e05581ca92f3518c07a80ab21f125ce26184fe90eb182c35d48478d4239f2420c4c108a500a600c802900da01cc1f5843a853709049a6423b84d210f42fd420786be0c1411d8375040e56a47bf42998dba3dfa11dc355040e062411d93ad04d20a640508ceb05351e0635a85c485371a4c14d878110821b6cb188979190921063498d6d25f633d23c0c5d90dba21449968cd30e1f1a8c35d429b8bb21a4c14d91b91bbd0a6e2ec88511a220a6c653469d8db61b7472e461b87a621d2103c305040d169e00d81512e2914be1208bba86c7187c2d3430d907e493a14cc30d015a143c1aa96af039a007c0a8420786ea081c4c9861b2dce0d5414c8363108218a4b7386930a5e291c423452f9c5e55b4708436386aa0624b5780ad0a1e14ba14cc6931c72397c14c956d1c890a6672d8e5f1c721a9c1aa8189275a09a474a420786ea1a74103836326aa1a4c14c8e7f1d7a55b474b4299840e02b49aa82990e1e18a43c08e39197a12946f949699a7622023c0d3550d2655b2387c36318ad15ae35383150e1d0a6605693551d06397c25d8cbd094a37f2103d3550d2615ac73f8ddd1d7a55b474b970d19e64d54056850f06aa0624b5793ad04fa09a44d1820703960284b6882988ad71e04b73935506aa30f44b98c9f0c5218844b486a70ad525a666889691b7d327e6e58cdd1cd20b9c3538621243e) (ReplayFast.packedGroup 6 0xed44a8811f2236135449a411f8136242c2f99123023e42da485c09d013642cc85743b5876a4ec2396c3b5013e026c2e7906320ea140428295c30df219fc34485c9063e1b4c53e8a4114be289c485872d136141d61da907520c7027c04d85cf0a0e140c33f86892762170a528c3b501ce038c04f809b0b9e294429d85390a0e140c33f86892426170a29dc3b50a7529a60cd81fe94a329441da80e701ca173c35a832f2c7d29462ce8a0d013e00bc00d809b2122429c85184eb090a0ebc52884450ff651e41fc840b081a0fa484f4a51a14e027c851809b212213ac8318a6914a1418e04f90a30132418c07380d9005e006c22d845d213e0f9c57784b2a0eb039c0718538823f047c86b43b58b9e0ed47818a6f013e027487490ff20ea17cc8835075876a027c87f809b2162173c781871b14d2443452843b5941a255c19985cf013a0ed483a809b215e167418f83210b8e426438d90b3823e435c878507581ca036400d802d05f20dd4128906d92a20fd4135891e876b173c843906d063e027404f90ed013642d42ce808f0b9e437c2e382c9044a1c6c88d81db090a0ed2836c09f0132038c83a8393294129a604f809b14d21402755d06d219a0a448734a6981ce036428385090965283604f809d0136173c88890eb21664d8c9cc8a6921fa3aac53785f3278a446438d90c114a214245068a269d574d34755871b22113aae9a693cb1d5614ee07380e30a754f2e33f868926ab0c7c2e4534d813642cc04f934ca2130274875809f222244642f98a6e941b28349aa9108a78b0274875809f222217cc88c93b181ce039431f53998132039406c801b013a00b42e795cf04a2434c9cc82f905694e6604c9073013a43ac1478914a6c7252c2e88944a6ab00bc00d83eaa2130f4c884534d8a02430452853458c2a520a99ec6150b251dbe371876ea6630af408480b898ff1b7430096ac90c7176c431430398fe0e1a09cc30302720c4a993c69b264d4cb6a72870ca65713ec9c1451d8a3a17127efc0611fbe0fa262dd6b518b54c9e154824ca64319ac188531f97761a6cb4f52fb8d361a642f74fc988da042c7e452f98c225a9296ec20d0ac14b6e10f82c504b13e967d2807ea5af11d4a024e038c06380a968cb8702862d72657c1350dfe1c0434c97152b8e289a583ccaf160e2c3a1a0c2ff04d60d02967c6e126bd4a9619881ed19ea059294ec27b069d4a6e36f8738a52f185c2ca49678e3e259a1b1c5d706c50c0618083129adb1bcc37782b71ad9035e03281010586035a94ac7030e0a072a949c22b27f50a6e34f86110535401680295b6862b1a9c18a93d68ecf046c0ea8766a50f141c287818ea4f71c0c38382baa4cb0164a544ac9897a159c1e980d108822b22925c4bf2b31484e24e87e8a2b3492c9099158a4c318542cd525f88da015ca545253813a0b6c84d524b833e4562815c48720550f5e02083ab08ba0f5c921c0f900f9225e16d82868e871b743008897109e17d4b6986570e85225e44b883b0caa1c4291ec48d080d487e08a8560a2cf1764701515ba2b606740cc9166a2b7456c0cf9260a2cb459489b426fa26244b48939129226e44e40348f1503a6040c23f826f295d48767ec8021010d46de89d91b70336472a90dd1b3033647128b2d1c7033646d28acd16503324562909c19d24bd318e6318c670ba231b2908cc672d622f8a631c5d90baa318a8cfd0f702d648f2193c267064e08d28a1c03b014944561ac81caa21b13ac88150c1a22a13ac88850938b1e261a841c23905093f2624584b09f2f42844814f598832532a753c3af08fe0fe26acc03b00f530ae06e80f109612e8624596f882830504753908296df0254049915696db04449b14add80a609441258a8b8c2e164a53ccba1152607ec5b74a53822210dc25a9607095a122c23d4a438ada17842ca4a2fae1e07840e4410d80a2054200ac10d0431003e0078015076927764ee81fb03f22a2a4eecadd03ee2db24dbc5070a4a13fa4d9d3cb0345261e03082529267098c12548e78d5e1b4a45cc5d911671824349955f0cba196cafd4863879e193443180d08fe7494c2fa47d988da52f23bcc72509b61b42337c7d7070d15163498d5889df13ac93344d3858a239a268c6010c1630aa265c60f1c5504ce0ef809b022a04ca0dec1bf03791006032840087eb027404c82b51229060601e811d033203fc0c08ea100f50ec6088806d03e20e9a16bc09d05ae03d2187c47f075e0fda12dc11d03a6060212bc1291f2d089e1cb838f0e1105be0ee8fc8828305b40b5919e826f487c3eb40cb90161fca031c06312650306080807c80c7132c07480db00c6144c2a280cb0432138409b8375018104de037806d004a00644d940cb86d6132a060c8af11ae22e4459406389960dac26588a51272261c03181fb0181018e49c84cb114a261c03180c186ea26dcb1489dc80c713bc06d80e904322294039806d004a006452184ef01b603a410c807300de486c26884d300da424c7ac8939114a261c51786970022018c9ee87d90faa1de4113816f028204dc060807d0e8a14d412b825b01960fd466d40c18d2e01bc7ac822700da424c039921b01d6018c06280c1020203e412b921522861e74a63872f24220ec4187866e930f261c514c1fb14520e1a521c4d5218205a40a891c6945f01cc038806f2426))) (q (ReplayFast.packedGroup 6 0x53ba1c7c6050af10e0e20c859286a31b6c36e8a748353028c0a281a8867305149e9411f823e246a0a5c759236d047e0a5811f003600ac0a880990136071445891fd2546180451042f7827a47f2108c50f0edd052e0a5811f0bb217744a289270c2a038c06c83dd094a58947a6414b923614ec17b81f3023e038c06c814b0422143c1a881352e2a0d541ad882906720e3c1c188bd028627821c7c8ad028625aa1c1c2e707050d4617b8351126e24ac220895086a30bdc49b892b0dbe052c4a88605023e07cc1a8838312450d4608f86910c9220ec9e9884f2cc1052e29d820d1162006c015853b041a052c04c809d005a0d441af839b073e56b4125906d23c2474c897829112290d4629d820d071e0e54ad683508a770bdc0f9811f0d2217c4414853b0bb255d480a8a568a77038c06c82190b4e246c17b85f11052084c1ac8099013a185c15e823f023e55d429d45f181c603641af82188b4f038c06c8213015a0ce417b811f01c6036410c81f30b4e20a42f8893c90531b7c37089ca8be31a4441b88310be223349be836b11b917c632891fd02860dac51645a78d2226944d086df202914ee34895a5123d0e0e34882b886a3006c015814b0132246c470892b1152245409e80a322650ce6505907f17710bde07180d905ee084419c8357072a56b219cc0e301b20bdc108809b013e084c28385030d1a0d444588501032200ac00d814d005a0ce41cf824b20da02748f1433981b20bdc07182130a0e026c04f8501005622c40c8801b029a47c217bc2f7041a46bc76242f78a16038c01580d904320d642d3411f823e255a137c02f005613120a9c0e701c6027c04d8de4823f047c073802f02a605da129c6f90df637d20a9c0e7005e047c9d185cf2b9e054c1c180e301b2086404c809b003600ac0a881c51162027c41482530a760bdc17f85f1139a09bc4e942539052038c06c8219003600ac0a8809901360714458889b04a6228c17f89a511d607e48b183392359228e4c289c71382592c45b489b8132026c0e286e11e523bec797819b11dd20a64c589e7117a2784b1489ba8a77026404d801b005605440e288b105ee0c4c3de87d70be214ec46789cd142e58a451a45f1914623fc47c962911dd14ee0fc838685ef026404d81c5013e269447589ab04df07e48b185f12391094e07180d90432026404d801b005605440e288b127a626744cb8217a7e61a54a5241538706094c13789d701c6036404f80990056006c04d895f12ca25d444d897f042e054c472896b03f205148b191c90be646ea137c11f0b9e107c07380e5210e18fa129c2890706047c07280e301b2173c44d821705ee290414480e701c600bc015801b005a1c1437d886d084a50440a981651162572412988290a7609bc1dac28f051a47521c1c11f01ce00bc4ab93a315de05da1a8c3511bfd0bc63498b8082eb18649ae411f823e05d44ab426f813a458c8df919d02d6228a0bac6af076a1a6400380e501c6036404f80990056006c04d85cf1246242c18f8319123622a434b8971070605d448f835506ea275c470814b0422256c178891503ea04f48b186db052609ba0bac0070d320ed435785cf12160c7c18c89710da20e0c454891b1246038c06c809f0132023c015801b01360cdc4a5835b11c2052c10881f5027a24d48b191ad225247248de847f02ea03e42d182c904e9252e071835d2942563a1c1c0e701ca036400d809d005a173c6ff891f07060be44bd8915049625f4b0d906d129618f4506497d9236247c17f95a106221eec3e3906d1fc525ee04c801b013a00b430b825105690e0e48d82ff124622a40728099013a1c244bd82bd24f608fc17194cd0622563c3de88e10fae07d41c1497b92360bfc34b8915067625424b8c0e501c61bec38f8dff06fd242e35780e501c63c0c369837f0df629021dac5cf2b9d047e4b8802d01ca099c4bd811f013200ac00d809b0b9e255c35783b512161c943688151129615740e289b111c1242e2e783b52b9e0394016826701c6036404c802b0036027452f8a5124f6144410b824b02a620a4485897c94a318545284a5f81ce03642594a51ae7a0f747a64a41860a37fa506ca0d0b42167c95a4a0da5ca168c95b49d7813a026c182834e9363026404d90672c5e24d24bdc0e501b2173c4bd4971823e039406c85cf0ada1cc4744897112f70be4ae7895692e30ed407380e50b9e18fc4bd9571003600b4125882912fe257c456897112d61b74b25497b86ea026404e82b5047e25ec18f8f0292f729bc4eb89b10dba1804aeb490b8132027404d890b141a168c87590d312f64222506c099013a026c86c90cb210225ee147906711c924d68ae9164921741cc2d1906a9053026404e872d9d561cb4834828b20dd1cb6146828f219d14ee04c809d225e44ac145913087cf44ac2bd9134823f047c1dac0d900364de208fc3e7023e28344a589570b3e168c072802d0b9e3c0c13390e50e160c8438d9097076a438a1f3c3e70b9e255c07280e32b9e0dfa1f3c11f141a039400d809d005a026c182834f04a6252c2d183e712f6568413390ca87cf28342d1801b005a094c08f80e5005a099c48d89150482432a1dac09b215a076404f90df075e11fc017801b09aa13ac2908829104e51e43fc83f7088a102c206845b07ce437208fc72d0a7629442ce8a0d013e) (q (ReplayFast.packedGroup 6 0x51f40d5825d1362450212ec98b226e25942d2825c874f0b741d3487f83b2449c4c5913709d213ec43f91388ee7125499543a7801644f40b781d9224e265c89289650232009401580012766123c89480f503aa0444830816b2276153429984fb2272025c7c5416f804a00ac00080f7074d002e005912d05ba265c89281dd131644dc26a81d9224e259408c816f294e0254897834b230505be01889c10b3a099a005c7732262262c89b8957228216940b78997224a077426a89650232270400594a682df262c89b8997224a0464167912f137605ba4abc7732262265c89281dd131644dc26a896502320b544c294a70317076489380330062025404b912f031644e23f7c5a5001d1dce1198997224a07744c5913709aa07648938965006600c400785a522821dcc04a8097225e44e416d818b892e0a1c0c5879e8ee7265c892896503ba262c3b99136801f1fbc00783fc83b300ac4ce91311356009400089cd01ea24f48968997131644dc89281d912ae271a0ecc093127a44b44cb912503b226748988233139616744b28274933b26748a080250056000416a8f23139b26742489140939744c44d5893d225a262c89b8997224a00940158001139611f44ab89c701e9272e8988233133a45044cb912503b2024c4c5913712ca0464a5384d51fca44f24e3c11520c2219c89449ab935626764e39131046626724e3c2d3138d26764c59137090e265c89281d912ca024c49e899d2259271e4c59137090e24f489685a5132e44940ec809312ca09d44e0c98b226e265c8928119004a00ac00080f701ea123c245913d21ae44e24c5c48d0066262c9d149bba85a52124d8c2db1e2a44ba4d5c2e1228126762d28274930f415c8994985804a00ac00080f7287525ee1c6913e92cb24f44b245bf8b7616fa4b2c02512ca44b24b5c031050d25961669141000212444c348cf83ba076c4bd489d83ba25f21c6c4211fb1090e18396a92d6506ee16a836b05f1020616a943a804f12141219136800306ec000912d00d20744013913f03c607b40f481f1071a44a489291272a2a44f407f8093113a020489b82432266415ca659131226a0b14020944e848712242409141048644e2040c1e9224e024c0f1912901fe07c489e81ed224a54541c68001225a0744077848509aa278c5308d11273e44c4164874b225e3f04040912a913b102c2158421226a44dc020889d13c5090e1df824287cf10cc89d417784e244a2040c29f26b5009e01380ff1339009e013913708220e340bb941d0101009e013838d83c607b4894816b2249009e078913b004e502ca089134804f1d147af8026847308e41434245883e48f2119c10103770034830417783a207b40f481f1224a54541c6913c82bb04047e0402783c607b40f4912904664492000c965001a0002001c5b704cd00064ce91252276418407f816b000245040dd822b225600fc03c87451ebe07440f480272a2a0572000d06102d603fc0e889a5048a0004001803f232a44ac16382cb226205dc8974245848a03fc7b081e9224d06ee07782670b6644fc0dd91370b3a074406e913b07ce418420881f1227a12144b2912509aa057c1fd43e7a27e4de4a0d80532eda0f9c5574245a276233c1229128919f05ac0f69124848b2614899913b134a233c896824512d526962438483226e44e44d0c41f1dd5233e16681d1134244940f0912901fe233c2058411082644dca659134934305ac4cec1e3225109160b591292266091489d43fb89aa0fea122c245130b44fc07880dd12eb10cc138424581ba03bc3249369226108ce75f912682ef0dcca97416180e6047c07a82d302c1009e119912f045644ac016802702ee17041228975226d05de01a8177226e135489e913b0f3307c44c241618c9244c2006cb6d2275002e005800d02c10916122811120c10916110823f0b8244dc2d9913f0b3a03dc070803f082201f49e087472272045c3cc9131051609141f383b908ce114a095c12b19e5265e19091329317107c89d415f8fda4e7c0af4987858a0b248988f09225d2616248871b0a9a14e24bfc3bd2a1d25f64b5913292f744947c9912692eb3fdc8324957890a255c89e4971886e022a4b5c325224925961929132927b0c7c899471980c23bf477c81d103ae07540e9913d224a449c247854d00de026c09485390a661c6427c832b046224f24afc649227d256e2338ba092af11fc89c809f0761233e2d088cf0002003482f494b80e616c489f811f276618dc0f284990aa614e249ec3bd006d24de3e58e3c92570aa467445af8b5e5622493c35b0156073a477c6dd11dd247e8ac95b8922b2454147828b229524568a2828d2449242e4518af691f323e44858b3f02862cda485c13d027e31e247ccabd1502051455c48ef8dbe1b846ca48ebac3243ea472c4e1204d238682e90410b4a3fb246ec0f92ad1233e1668d8e919b1a6419a8f40917b2a74553814514fd05de24d8176916f22dc2d085a3208522de7f8859f1fc122c634c83351db9004e00983f6915b07a41a748a995262e0c0a18b5a914748ecb388b5e8a6f14dc44dc89b03f607dc590489b980a07d45964537955a2a840fc8a7e82a714dc0a980f48737153408a839b03ca0862414cbcf2d22301a3acc359029d0236087808c8be3043c04545a787d200d44c34579803e00d41f4453b80be) (ReplayFast.packedGroup 6 0x160634b883b0dd6210c3e2858092fb1844120883f0f7a1606990858092f71a5c6e04975ab4651ca4b2c6971b91257e9dd871492af1b6cb254951886612b24a5c71b242524f60ea81fe830305b40c048cf8d6214a431a871c83d70f749304193831a064c0f584fc819b120c066451f8a3e221461448a980be511c1f4489d814224549118291246d2246050828d1bf5221e1e193a2910b555428f83cd1835147e28f955490ff22a443f813f028a2b4a43fcaf1027a34ca43ec7292be521ae3108e54908f1204a8d47ef81e2552a3dcc1cb00ae07223d1c05d00b2073213bc26b04ed1e7639c86630afd1dce1e98cb48347524c0d147658246063a39dc05701711c661e184048c87014c65543c7878e115a2d2c60f0c0638622a2c6030a8913de34b935e89e331542b38c5081a30f4c06844d38ada178c70644af86b60722237c60b14e1112632d8fae88071a8c3508e6487cf1a8c62043bf827e51d21d9c3b316fe04f469643b3827e050c5aa416182c2461c8b9828b22fd0e9e30c84b08743110485c84f0801701c4005439b822e4dc2153c1452c4e133a13bc6012e4d09d630b859884670f2c21e8c9e835712ec1e984c8831707c429c417b8c3202b20bbc2e12a7105be0a78e4082c3058496c828f254d0586148828d253d056637c8dfc81a707a442340cd87565462015c109054254ca006c46f2aad000649e912d132e4494000800d20c2045408b912910ce44c2007c54f0ee5002e115897e8003002c069913700e61234000800f023e0b8407a400b82b2034c89b816f019a44e48a080d3226e1234000807302b20584a8b912f0be606ac896822500560e9c162800b290a1e74a4487f904ee0cdc258845b089213a40bd818a82c3033489c809702c2034c89b815902df167491e416180560e9c0d5912d058a08cc13a4159a282034c89b83a70842257a066d14101a644dc1df848d000205844bd402ba276265c892847d01a644dc03983a7001a418400089a5228200ac89e84812272107c12a80cd02ed00ae4d29141132e44940699137001a107c015894b2a69034e005800102b2034c1cd415987ce003483083a7046606ac89682c507660a9c00791410e76103c89a913f080605648c2913909160e820acc00b000205640b74403835644b41d9800d20c20e9c16283e704661cec20791352276102c00580011f5244ac38c912902ca44940ee8ef522790f9e0058001073705941cd43b38b4a168c007914087370e9c0d5912d058a00348308233224a44cc1d9859d07ce450400782a7110e121489c913d0056154c2048773227613dc1cd81cd03210f9e0069061074e06ac8969125058a08cc81584870fde102c26a913b227a15349b843b3874e06ac89682c504660ecc8a085a5090e252413a43b3a24a0e9c0d5912d058a0034830800f0922168c208894909a6221c4429139227a00ac2a987b9225e521429a8745271e44ec89a842908ce12ba0d5c2dd03550b5e2ae84e6835701c4000825522720b5c0d5913685af01c4000848d01ea00bc08f913f0b6e108420241ab80e200040d5913d091e0b5c07a912f023e003c1d941ab874e003483083e708161044007913b2282227416383af08fe025c119800d20c20194a3e9479035621f44be41ab858e08cc04b800d20c201943b28801283e1d142ce954f22563f0420181ab2251100e2ae861f095a116c22343e788fe025c03883a70466003483083e7001e4504163889d10d610042ce803f2a9e44aa1f3c3a7001a4184000811f01ea12448a0859f058e233c44343b3a28217cc4a843a7930e44c21d0c42b13fd0db630f8c72846b08d413342a788221cea02ac05526f1097635a85c284b3109c2db94ff080d06ae0b5897c804f16c431e400f801e044483081ab226244fc899825d127a44b416291290466002c00082a70b3a16c489b913b08661b3c2f780270e76103c89a858f2256087c12c85350e8a3f040b5816e804f002c013913d005653dc89242a7a27e44cc448913a801f124489f8001054e06ac89882c5227e44cc12e9129046612440058001227610cc36784b50bda15342ce85b1227a44dc01381d7001e13540b742a7a25a0b7c2d995f484bb44ec0ecc115092225d20d5d13f09223bf477c811705aa0f9c25881ab2266045c82483a10c320bd20d5c4b10a1a12d20c5cec3224d05be0b2912481ab1044a8040c783ae550a013c485226e10840134081822e0202015d12920c205ac0b7802b226201cc89b847f2272031c06a8071225a44cc07580db08fa3bf477c8fa922560bd415382ab0f46154423484b282df062c000816f05aa0eca0c5c00b005a006c017809f023e44e489f847f226e16c42108402805701c4015416fa25241848988867127a44b2066c2df0057219c896400b8066262c89b81d9224e002c23e848508fe255c89e400b874e44b4005913d131644dc000913b005608cc0b7913101e6153416a82cf0a66450489785a5290a599443f402b932e449489d800b227a076489380250056062c0ea91292766153c06f80f3019a4e0c1b6818722a9062e005913d035609748a0818b093a1c6c3218965074e09d4896425d874e44b44c5913712ca169413a800b227a07648938033012e44e424a825c8357002c89e81d9224e00cc07981ab012e255e89c825d89f61e7a0d5c3a7225a265c892806712ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x253407586b12c3a421c2e38a3f01da252c84388d701d2036c037806d24ae00a488e8219138503b684388d7124203a406d802911f624e2014d087002227ec252802881d703ac03980710b8e03b431f494d928e25064d68941129a283484389590ba31a9431285d10c122672506c15b12a525364d689410b9e253430486930c3e5c2c92749ad82b600444d689250bce254a4d6c15b12a63384039806d08760f7406d80ed09661abc3bc499980e601b421d83cb143200a425280e901b601bc03682191b52133a0adc15b0d6e0cd2461c6a1118523263058b2c9187180430f8a0c915f0d6c05a8619057d21d61ad8617194d15962e785d92c3a28da061c0c300f513663078565242d056e4cc88c302b62664457415b9332418443a8921135a018c0a38145081614f446b88c90d464ce425d887b0fbe056c26c8a1101fe04047d04a1180f61d2c3cb838703ae07fa26cc07300de01b484e84d521f9056e99c887b0fbe21bc40a86a30a7a13641c3838503aa040c0ad81fe935b4a8c43a88d7133321d4490807300de01b40128019142205447ce8e412c66153c4cc89ad147e050c511d1a123da13548f94999acea01b40378019004a054472081f313312846490806f00da009400c8a2302a239040f9946514212666a328998944721d45115061a0c2291c09a887529ae263495189f4a0c307cc490887529ae0044a3289f6a0bf138c7ce4a4780de01b4720973890eb01c4037887524125a8c5238f5b20865ce4008892500de01c443a92092d46291c7ad964309b658ca821c4db00c535b6300861f0c99268e10489a2981f017c60742d985b235b281fc3f326491f0e3e183130cce19b492a41078262041a62dc571045616525d2cc5b17b52e665cc8b8d0a362e92811c6fb03911b1e28384c48c7318e42ec86c68c7318e460f4fa5851645ba1fdc3e907ca1854b37425984b2190a0afc1dd09aa057c1fd4add8122025c8af4765813607a42dd87648e8718843a145bd8c164b3a1b6c62506d916ee372868f0987130c260803684b3014c9bc80df2a9e10b411582590b6616ec56e42599f4a09642de4fa580a64de406f954f04563e9412845bd80a64de406f954f085a08ac2de8adca03f2dec2e58b74a0332f241738c0c9fef412407989c09fe31c840bb85608ed71dac79385989fcb01641284fe18db61b846d34fc18c1e3302139c225059209ca750c25b1d4201e27d4c697028a477a7d2c5e30e613e2e06e80f109693e1683b8be4876b0ed40004ebb9d76174475a4f619ec207127b9c1c5039e142c6ea4079807a03fc0b680789e53103c7944f61ac162ee27a4c095058651f24e0c117096926ee4e089ba9e5340040208fa49e4702d430c953a882b45ac87b40cba772032c20a4f1586b62cca784c60b110104de0b9813699f71b7c3708cfa9c071a4c7014efd8286399277dc6912119294e2168a529df3178cb374ebf8fae4f7275bc56d04e904de09b83869d57026415a4e4d85c20dfa5c4c35306ae536c726490b8c022f82451c8a312162e2409e8d389d2756d43eb438388420e0a659c1791966528a566c0f92b150ece1d98aeb028a2b324b8c11112e13a2e0f98e8a9367528c0fa89b29ccb589c4634ad595aa4b4409f813d1a6d2b5657a8a97028a2b5272bc6e11f5d3936a3882b49c33491c913857b247d383609e83bf0cda4f4a6ffd1cf2192488211ac68b0469257e310895e9bfb1a5434b8bd49beb07d43df4dc78c023812184c68b0612371a685cd5516b207e46854de5854e2cc26e4d4bb17c12c4e30486011625110e11f84429b8357e427e4d8f83320e1a6b6c6810cf21a1c346823894d3074c5344d598c1a395a6a8c60f293d05de08a81768303074c0c043fb890a0fea696c6a72cd134863008e4c852f181c14b4d118dce35b206bc09501ad07960f2903e957300c455c438986b20e22103c577040d33d623f965494fb107c53e47198cea1c624f3c72913cd33ce08b9022996b0784a5040cfa886033a642c0f91ab1306e01d92428fb3122c3ec425b8332096a3a4c6b70e91233e39088ce980b10d4af74b6f81222dba5dcc1e7282d2e86371867b0d0618ec2e4849b0fd12e0e08592d6970345a42f7429580da0a525bfc6df203d2d7e1848cf496b70d5c7b94b558c063a4a596c6972e992bc630096d295a7183469047c38d2a1f0a55cc01d1909128636e84a0952704049e047498d3e1d22540c603241529f6246899694eb1a4434b8d5094e301749f34a6981f629a2537c28d228509fe1a580dd01be375413f8123124d227e0f4951685b70b6ca1c48758cfe227a38cc67d0d161a0c38c464f8d4221d2313c2e50c4e193a530c51927c5297e0568a578c324d620adc79528a6056a520c6252b0d28d62f295d0945b182c3264a2184c608f250bc50d0edd25a60bc8968941b547c35c4a0b826a40624ffce59057d0efe34a83be8e8304fc3a049e78a1e4b724f0c61928cd274e34d93ec82ef12440bb49cd8bc2573a4e5c145099d271e96f918f051a4bc24e0c6210c4a3ada4ddcebb0c3e3af24d8c5090c2a113c1ed847a9357124425a49a58aea0a1a186c6090c420c348d3499d90be1932317c0950c5d265e2ae8f48922b017c1f4489d913a24548a4498b822608624c3d5ab1f0908d619882dd0469261693b922f02d6436a0c2c441030a17d24bfc69528e9) (ReplayFast.packedGroup 6 0x15b434d85cf0b2601841dc94972eaa0f94a85824b182e0d5c372850713a50ee654280170b9e15b42c980610d6e0cb419a90910d6a0e0c34d811f0a1a0f6c43e8a47182e417c2dd432dae32005c2b685cf065a42242c9432da1222a143218791002e15b435a83830d361adc2e7901507760ee41db9447077a542cb0d832d182e39047ce85070a9e13f260bd7190bba304c60b8efd17d1417e2b686b520e5405608f8061148e1ad42e787911a0a4054846800b025a417a846c6b52db940560938ca8950b005c2e7976d079659bc30a87050e061bbc2ff856d252e1ad434d811f211a134c1ec8d05148e40542dd8a39270e04c466c96af150942262ff9088a12f177417b8b22a1231774551501584c600a41709014a11b17fcb8c90898bba58c461050778bba2fea1c1c38320ed42062ea8bdea0ff175460450778baa31bc62e8c470db6012283ac5d518d53a6636e8c7297f3037ca0242d184ce0b4415b4af785a24d6a4a1c23f0bfe2cb432889429533099431f4a858ca20a9a273c56d0d6a316c014849b2c350e0e00b856d0d6e173c83b8a990c2e164c21684e725960e0c25993810e61139e2e7856d252e092430b85931cfe41dc35a869b023e3e2c25684b508ea11c41ed8115148e00dc2dd936509ce3b6468281250032221c0988af7095e36bc0a58e9915092a662e7801720ee15b435a869b17f24b2c83a85ff0dde1c0c38284b301be03749c081150222042c80a8731083e10642cb80191e02073c6d78a98a0ef12342488730a0eb2fe42b686b50b9e59bc2c9838307be24ccb0d4bf98b9e12b430a966f0ada4cf4030824b00524e044d542a797ca30fc59a82a717f141ce62d96dca0df047c2e78a3919da164a836c41d04b2586a4a1d10b12852c2e53c81f503f22c2a726c1e91c9941ae5919623182541a688091f102da4a12833c14512fd419628387088ba7174c63450438dc2410a2e9c5d318dd3caeb558bd88ebf0374ae6423d84c600a43af823c819f008c0674d0da4b63caa57fc37b01e92bde9c38daf160d2b5e1b8837301e92a663288aff15ee2b5c9068a989997123444349438b96351a00bc5d9002d24fe0f680188fc7599c3f148db897e32ca452c50711490c5628385610a4e27e20abc51b097e0cc40ab83148c8b1c8468643ad8c164a6a111c06f06be2fc209dc2631d11012628c86910c89005e66586b729da31145f882ff0dc2250c49f85d52672236c43887bd1e7230dc024933910e2202c3518691097604ec9dc8c7f04be0eb41118016a0c754ac1c24ccb86be301c1ba8c6928e621ec3ef885719951916a478645106d418636d93fc9d671b6c36e8eb2a0871b746cd50158d6a171474483ff0c7d191632296e49d170da407a494d8a2225323b3c1670ecd357625e8d5d2945222e7b28e8b1115403e1ad9005816a14440e54ff18c1236fa49cc51112713e8615d82311fc93dae349925c9037206c2794d0d9a1a1c721a2c6b1068a1a3a77fc0df26e504ae09581cc9cfb3b0c88a4e69826a37da6fccd0d2b6d37dea789699115d24861ad89209943328415b4a2f9f2628ba6f6c1e903c630ac23c92949b5307a4b8d4d5193ea58b268ac6091c191d9625d83be817b042405e401180221d922ddc0110b75130e00884c29a1b00447f84a71802229c2184c011061105de0088176913f004444f434580220d1212ac01104a9020600880809a0b00446864ced802251aa0a9c01102a533860089004959700449294a81802245321b7c01106dd2996008909a8267004409943ef80220fba523c01119d925e60088978893f004424f430b80220c2a51fc011268928e600895da946f004477f4a238022545a50cc0112a452846008900e941b0044a3149fb80224eca07ac01101e927e60089340806f004401b49f7a32e584a4fac145027e2b2a496c3751259270e22082f0936f07e44d6c60b202926764f08206908314944db88410a0124b6609892d17d126663058f52931b4ddc2804959ac9634524a9c6192751253600880b529e2327c09981cc92970e1413482e32bb9251eab1865f2d59250630c94fa92730d6c05a8c9f039a10f4b6b492d97a23054b148aa2924b18046fb49218c3202d415e49179aa2498a47dc3570749235e2f58f0291ab1a8435d48d18c123302461c8611ab1186e6f6861b1bf122fe1aa949c914b004429291af1fe21e0242bc64907091e06292950c8357034498d81aa8c9b215c6828d588b8f1b7460e4565808203fc9de436384f6144405a836307760f149c2436380220d5401b834b1cf9056e0088f6b292a09ec261412b9cd2073a076c34b2819036e08991a28053098c3c0401982560592008c0db00520ccc00880db27de00a2008c01101b6410c00c88be81d715a41b140db92a6245c4529675125901ce3948359290d01be0a191d880db136c9f7406384d62a02012d31b11e900664fa801113ee00a406d807300de01b4012801902a226340318a471f3a050c1068191144503a630f8d5880e31754461402980222494031815b0052136c4a94029805200444a0894702b6254c2f28924805300a40398071129a03ac358961d14ca171c30e801100da03a44fb8a39146e159421d864d0796218441f91a681d301cc03686a301d25ce446a88d1087617649a540e980224ce4438887710161cfc32685d9133227e2014c07300e2)) (q (ReplayFast.packedGroup 6 0x394c1e683d11c493aee1e783d11c0d174e2e98ebaa21307dc0fa8dd2a1fb182c3048e24961b2c340fc8ae2a1ef1c9436a50658dca41922eec5dd1f5d43c6207928295c32c2c57050ed8dbe1b846c850eb9376579a710ce2109fd0e8e37c83a3222943a6882928902d6491a873c5ef21cd240e0be89c08f6f074c0ea89030f6e2d92873c6390f6137fe6ff816d02d646aa872c93520fa103c8ad800121ca066c8d950e5a38a103c8e350e380660fa2864d291221e05ac92850a9a19242a22d1c9410bdd168687185a10b464c2a871d2bd0b3e4b1a86fc5c12a69169e2c785a6a1bb4a648ba828f2565436697492e7081e43d2562c60d1589435e6df8c3ea1a712344e043c387864e7444350cf807a00ec00050cd822e4dd275ace771d1e146c75a50cb8222022a860c4d5261542e67f995352b6d42be85792fea16f1784ae850b584d633125d5c61f175542ce08a84b2a15f44042079306931b4e9493e457f8d2a20ec42183d10afe19a4ab140cb879a032a420c6e50a16274a3c0c37d0d66141c1ba85250f02263424b8453108200cc0c650ad8d661e026c7c187006d20fe71e8d8f29451e7635c887110e620fc3ce50a7813a0264abf50a38c123a7a4d4c3cd0b8d24e646389a9026a24e284fd60721b5389e17e8e26a13b1adc2f6509bac0e4db415f44638882118a84cc525264541de36e9076a12f180441b50918c2a59ac930508d8c123192844c60116a1420645780db124141fe21985ee95732ae40c484b69acf0af4a4c82be9aa3022cb0395ef1acd337e3038fae96a31b747d749f593ea35445a84acf8976337a541cacf150541de3038836a0571a4c81550758d2e47da0add5c302b52676288899c93470d5c4d14a6f81f229ba51fc281147d00a62ba802881db07a407648bf8a1622fa839c3bb270d2b7636e8be083cb04540f24ab980662ae2140c56f05011e9e0498adc85b30d1c16c412b82561e9a3cdc6f30dde0afc3cd82bc8257007485086f30de21b9c372804f00a204aa149c6970525418e36e957a8f3b1a4c3ce505f80ca513a66dc06519b51dce3078772a057180c8b347f38c021fca0c2c6050309151636e8544910b116c442489185c62242431c60f10c5243e4879082a02b0b348154b578dc2575a075c6a901d508ee490823b193d2a0e5418b56991b4ee464640b3804202cc02f953a9e4323bc7d745d58baa3eba58cc62116a91d0633286dd0d3a2eb43a08b189dfb388c7d74ed989c24c4250cc37906ee28622eac0170dc2196c33286dd16d236143a08ad881471b8436e85d51e422da40518d7c9d3308342878e9b02464452083c7030dde1a3c092810692730f2c49c4e2784d20d3a6e3c355039d25a625f851b12d134a66948bba914b1ac44524dc18db63a62678c2cd044a17cc3174cd98dc21b745fa4ba79ca2588c5d34cad897a566263dcb250c0a2cc2273c5070cfa139a62dc10b0575305e62d824a9743016c74d4947950a251a5afc6010c1a32b2542c665099125d613595630cd255ea4a1d46f1761175637086dd1925139e34485251b821e02168c35b13a50a9e35186a11a810a061ed933c847b556c1684017854e0dac11e823f09ce173c00b82811cfe185c1538375047a08fc371811f0ada164c1e585d517c25c6468083090c02542425c89428bab173c00b82811cfe0a9c30b856d0b260f2c11e823f0dc6047c2ea897525960c24196950909724cd24bac2a706d608f411f90770c96418a2eac23d047e2cb2140c2a706d608f411f828109cf420483f90630c962cb2140c23d09ce092c115811f002e37346769401054e0dd41b5823f0d66173cb6e92cb19720a02273c23d047e005c12485d509ce42022eac0170b9e08f403082a706d609241ba823f0ada164c2ff82818d222cb46808bcf050219249af44e7965a17542734943965a5ab4ab186a31a550cb63058dc685ef016402e81ce85031a445968be11a025ab432e86a32af633e41358c7a847b0cb42e78017054e1acc371869b023e15b4b37976d252e17fc38187050c2a0f2c14084d307b234145238375047a28e4261812502623364477894311de0bdc4a38bd485ef251c17b96ad0d462df24a1c5cb15510a0600b85cf2eda59bc30a856d252e0a9cb8c975506f60a021c1c56d2c360edcb6e42818502173c00b856d252e0a9cb37837507061854bb686b709c643148f1909102861774609493f8a1e1ca49e141a383ea068a447c617274d139e300860d19e10ee6300860b1c4d0e0e2ee8bb7183a09ac5f442a7854e0cb683a86dd0c0217542e58c46854f0a9c4a18a84854f1ad45428017065a5724030869b023e0f642b685cf07061adc1dc833509ce41b41e5823f054e3b6420d831f2c350a9e68293a70972143c1af82a728e621c440584c917aa25d45f544e7ab9201842b6824b0052139c3f443b98d6a2a1400b832d2b92018434d811f07b2291c2b683b90b7628e42e7906d0f22005cae4888f023e15b435a83830d362d7c13281e313f1223e00b83d90796223c2148ed8911f047c00b856d0d6a1a6c6828125025a390455b8aa715562aa44d4851b111e20221dcc11f2b920f640308a470ada1ad434d85cf18b600a41988ba1127d0cb6542801707061adcb8c9091065a0cd41dc85ff0e061c1430a8617212e08349328e5887730e0c35b832d066a1ca48488a85002e) (q (ReplayFast.packedGroup 6 0x8f402d835b128e0cb40e1405baeaa1ad46b3805b07760f9488582b7076e02ac17c807704ca1732130c35b108108f606d856d037a09d430b8ef90d6a028c34d86e7060a0d4c827805b057a0afc13c9048837b005c06d8261037a0dd489983cb0479098600b86b701460cd465c84e320523eba0dec0db037a44cc00b83cb0d7e21c44058db6837b005c05181bc847b32e40e141bd99721a740de41c388d6070a0dec6bf10e221dc405873f226e2fe206dc3b90c9e0d6c30b80a301b606f413082750ae208f2130c6b70146098400b8b6308562a1211ec37b1ade0af415b80ab05f1070e4f38fae837b1d0406dc3750c9e275c1dc86b7014609841ad861716c6102c31d872b108236f427c823d066a138413a86e705a20d6c30b869b25fe4ab498692c126260eac10f8097090601a416680db015e06f40e1862319da4a1483491010232159206dd2ad009a0af415f918d0696036c22e926f11124a1227cc3b90146193c1ad83cb0d6e098439588412b5213e2542c3351db1193e13083b9002e193a130c3b90a1e0984371872105a232e400b83751e421ae413049a98e424e3438e46b9a15a0dec9c642618772028c34d86b716ea2a1430b835b172209d4345867d0ae208f419a86b91a86058c4d4423d84c208f25c8cb750796388c27cc0170d7e21c440584f91f5d2a1600b8b751c462a125bac3b901463b145b1837306e227e25b1c0a3151b005c35b889789c6225a542ccb91f5d225e2f6833526211ae619a823488d71a4422488710d72196cba8444990162a121dcc0a3002e11241dc832d112e196c36e97470d722e146d9878110f2392441a846a93cf1b8436e8d848773112400b83750772279c351913f1f5e44ec37086dd16d1279e72b89e6928f1afc438880b2772251c3058a8c96b718043058e0e8893005c1dc8448951b3474b118b74944312ec83a49e796c644ec67c49a99ade536c15b43b387662a321dcc32d12160ee489d86a10c1631fc5bc48978d761a8c3508d41172244d471a469d9f5e196c35c88710d7644b44d4869c8ed703cc9ea4741802e388c2688fae8c9f02b435f887119721a448d48cd889f30cb41dc93b90c9e180470740a381461d0477c85ff06d60d7c51042358d121a0c11a4449889213e23a4c62517591d061af836b002e1d2471186b910de4cec35d83b90c02182c8fa8e2c8bab0cb448580bf98f6051405f44f99f5e36fc3a0432387221e4205fc32d2272242a051c6b7014602fc30b94b5276e12b430b83590d36143c106893f207212da05fd0cd017d028e191861706ae028c2b68275017e0bbca0282bd05da5d541af828686470dac68c40bd824a1daa051c0bf0d6e028c30b835705da0c8c2f682bd06be39ea051ccb9017e0d7c05e80170d6e17b40518fae817f1a6c05f856d0baa0d6427c8617056e0afc13a80af07771ad4baa83e507760edca859183112e173227cc36b0baa1adc05f8b5b296a13e40568ba089f31c0c377835900e6083418c835f06d254249a184b71d8613e427189e696b702fc65c85d50d6a005c34d8b5b015a3bf25add3b706b2143c039820d096e0c641af8ca920723dcc02d904e8bab02fc2b6869b0baa185c1ab82b7057e09d402d975507ca2d6c1dd950a9a330d7c5d0ccb91443005c77e45d586be1752434c30714410ec634d85950d061c22191c5ed296a016c75440bf895a005c35b80bf00e60834ace836706420c7c2f684e313ce0ec468c4161841a143c74c8e7c817f1adc05f8161029e0d7c30b86ef002e1a6c2f68eb10d1219f484184e3240a21a46f988f882c302fc84e859a817f1a6c9db80bf06b2143c039820d096e0c641918ca920722e8482740bfaeaa02fc30b8357056e0d7c5ad40bf802e1adcbaa835f050a02fc88b85ed02c2138c47c9204a27b180489e513f9a021aea66cccb919b21aea89ec60b1af944ee0a29139abd64a3c35c51378cca3eba89ac1451df542268448be0a267178cbb65131821e0afa897c51327e144b634888371b7e1b74716512ba65a2b3286bc707057d36de65c894721ad2fe626486131b7e36da542ca85106d0986aad826119412d6e5ad8bf9050d36de6db9333198d175665c85d484ef2acc54d8ab104ee2a7a758c5ed0b2d3a3e3949064958b18045624e259cee3a3c758924b1c4944a604c9128a11b180484642559b420952893c09d224d44a66f983f4a24f047c04c816107e9175600b85d4a24b0df457f512386f60fba59ec6230ec20aea1a2c6e306892cee59e8b4119622cea88ec3db2121446e1358544830b15a40bc8184a23312f425d8b8a89b30f4c26c5113885a11ea888c2e71765323e36f86e1191d3c8e2888f229a9f18346a751098c02444a878d3d12b9542ee300861f20c542a68b087389d7743e431e461b9d76186a83ed15b2436000249ac935082241f26d1c6e10dba368a0a0c141238242ec0b492149f2b0ed48e94ba3877a3e525b8c3cd07a22dda586c0171f5d2b8e56088c715792276884889d03f62e8a265d1d109952276571910916e11cb644e81690e590f3e1e790c8952f2c3454b4dff9bfe42a484742558e0e1c1423d8f8b0222095285ed5af08f542d685e90f12501396e72d90b51b0d397672e86212481443e372962a898f20ec8b895631086131a886c0df01c2190272ed22b1cb93d5636d8f54a2174cc415b4ebb9d76) (ReplayFast.packedGroup 6 0xa4cb5b506984f6081a81cc4410e8539a634b8f6509ee1bac0f982e30f8a53c48ee88ae929708fc3ef8e68826f04dc09a94a30f761ef43e387d712963f8a09bc511016a0d6ca7881cd03e604da3d5c1f30f55110e05a84430fae1ef43e494a3275e38f2221c387070a07cc1719005115e05cc22147c38d2a1f0a815c1f313593f1607f8fc49a474c5c86092488f3b1a6c2cc86ef0d1d0bde48882f70f3a348c128479d8f3a0932814c58f07c5378e300860b1bc52dce6f48d13028a2dca7cac4db1bf134b628c93e11a591cb61d5845d108e4a3405343b58e5a0ed47ca501f849a48447e94ff385ee092a7cdc6b7223a016a7c1d45528b93dce1ac869b0dc61c8c39946d78d5a1b5a7b7c27907dd3db637596770d7508de11b94a29c0b1ab4702483383f620ca788d3dd2c6e3c424bec1431d7e24ce3de880b062619b4b4448c392fa230a1fdc6b50ada0a0499e83e12dba24cc1fd4e019c02301a7a1c8cf224920fe3ef87c50fa220fa6e7c249048e00da2dfc6db11463d0a193c2df064e0c6c2df4a7980d6025c23f947c85d7040c1488d8b03ea0baa086c1cf0396048c086443188623db21f2ca7907ca07dc6e74f6b8bc24a5a7afc1fb1ec9380e056828298ef43fc88184eb216120e630490a88477180c3498e03107220ec1e5823f109e08ea237c4bb08dd15ae28c84bb1a5a15ac4498899101620d463b93f29e9318549074f21847e2d5a73ec69b1cf9154634b91de856701647c192650566154277ec5b12a693bee07e8f489db318ec9454ebb8822177a1a4c349025d004e7af87e709aa121400989e284633ab41184641ac064434916864085570aac1794def955e176c6f74eb9977a0b9c6004eb3a1de4b8c20792e084db03cc1364eb1abfa58424c5c98b01de5332755c01d21c51146afe845099fb1a4c67e4ea98c4644c40454e91ac0649f273ec615268d37be54d8def154139ee35790f69cbf462c838840f2311395e8f69085081e47aa0efcff32a6a1c720acd0d10af643ea00ac6fb0df205640e681df0029394624895b69c97142c7104e498df2558271ad2bd090a4b0a716c8a30c4a21fa112c0690449383e34b8d029c0b17843694e0185ce2f0a6f9d0492bb9379e68c87388c5f2a6c1738aa0859309ec34e4225844a0b2431749ff86b627fa6decebb2b6d36de30b8d66876f145c1db4db39cfe00dc1248a3e9b63179cae745718c2e15c412385989b0b1b9428489409b074df49ed88c69adb1a64371871f02e935669fa94cf1b61257e63a895f18e1353e35787250da520564408d4f102a1874b4d964e90331b7c28a899881d7175c07546638c1a1a546a788830c3a2064331453f8a2e14fa6aac5190a7d1c6638c94030b2514fe29f94cf2499350636d86df1d21348e6ad84b69a3b144430a8de68e6714443994d198c1a18045e34d0b87b60f845234cfd8d2a1a5c6984cf9848225ea3f9c6db19b10c361b3942084670c3411987f299db4fcc9ed93f499b3558c3348f6a99871a943538c46898f1a4c2634c8fa80e350a63dd0bd09592fe65f08241178d0ed600083b5052247825d6caa507a62a9a5bccb79153528be78b8a2e95eb2bd472581f7170d174eafe84568777174c1dd4ba78dee1c141d24ba19f26388256cc6e10dba2b625c8c6af0d321a2434692a489b31a4c26c4b8f8d4e146c7aa485f90be3562520c6db148103ae0758d6c905b1aa43128b8e8cc756dc25d912e8b073baca65847a898f131c33186652b7e160a012c6630cca171cb4185db004903ae41680ea971f14647aa4b8b9c5e0f4c72f4b7984822a725bbc62117c12dd604e809905752d9e1be912296c7006c01783e91e992d4604e8eaa950b02d41ad851129e22a140e54b0b885210ac9884ab9aa4a3b0a31ac52d0c6a57c2542c123195129864a68a709417511c654953a93ef19ec9184975824212da4a6c035246522e611f88b88f57528c5058e3c8f3b3f5c72c42738f5609ca387cb492276330a2e5c837229e33ec1208c8e87cf1a4c7cd43b78a322e2a0e1c6df18b1036e06d805b0b962ddc0e18d2281b7182c2e581bd00b60edc00b80db07ce1a8c35d86dd174d036e00b8d551a16036a1f3c05b0b962e3c69f96231c650ede1db80170c161c3c1f343b78b96016c37083b71d650f9e00b860b1b7e172c02d86911cf239d436e88810d76212432e83e6876f005c2e5805b06ea0edc67e478187a613322e5c781002e1adc2e5879d16f21b74301901e8f3b1e74445814518451e763018e05241a383a2e5cbe10dba180c2e58d1c8afb051418b857d22a11e0600b860f0f3a0f4c61d86dd1619197e00b8b5117c10f9e32f86b30d221c843c083e7088258d49ab479d8d221e7432e865b24b9251e36d873891173bec32d866727c921a608884b09083050c4fb44cb8aee132a3a0c35b12991a762ba88688c9f1bbc37891128acb1b6c44544f98d2a25d2008c68d002111ae218906c87cb0e045854363813a0d8a184c6a714c109fe183830881db09fc07643bba34e598c75c43b9839e048c6ea41bd86d606f21dbcb672276360a0dec017076e06f46178c3f18e60f4c81543b7837a016c63442cd8a162ae20dec05b037908f6b3a8e508387588c70041bd8d3e1b6c3bf86ba81b71afc7b7887881471cfcbab407786b2443a02dc0db0ada06f413a83cb0146185c77c80170d36)))) (q (q (ReplayFast.packedGroup 6 0x1d1c3198753024607f402191db05b6017c7ac92bb0826009c962405f8816436c032803b257a575471a841100be3bec96292b301524a640228d8b08b6065c0cd93b72a82499a054d0290b1e116c127828901510b6e86d92c10076153416d92bd2baa104402f92c512a2116c02280a925320a24146858f049e4aca16dd2c1081632dc95d8efd08264b120fec3e52581048e96081d5258e044486d811524ee042c8ba81172572010c8ed83c9083e07f495f812325861534496875e83fb045c95c810b22ea045493b811121b60754963804323b626841e44123822a49dc0ea92c707ca03dc08b92b9021645d408890db05d6010c8ed874b0f2e1d1403280dd018e0b0c95982db03fa065c0cd9267024654fa16dc11705ca4ae2021c7470ea6067c0218fb514de4a6414482db25650f960eb879925850f2695e82eb03aa4b1c06e87450f324b0c0098f17245d0bae08890db022a49dc06e825683ab044486d810b22ea00ec08a927701ee0f2417592c307ca57540ea807b130a05b4a7c91da83ab0f9495e848705d64b0c08b92b9058e044486d8065021645d4048811524ee03dc3a281d50db2074c93343e5a5820bac96183c92576045c95c82c70222436c032810b22ea00ec08a9277083e126c77592bf09061174444926703aa2b32175c11524ee075c08591750222436c24480f7022e4ae416392c107924aec03290e10c664e3c962843301ba0f94aea82eb071a3bac95f92f30512500224dc111022a038406e8fff13090f9686d9277190a095e4c2816d07c907563a387530e8a0f2495d811725720b1c08890db00ca042c8ba803b0122045493b80f709361b640ea922f0252130c22e92bf09f6095c5dc819714de15a61a592b2898702a4053828d032e5504959449b81ba037c06c848709064af495f936709f60fbc9d543c99eb24af4243811725720b1c08890db00ca042c8ba803b0122045493b80f701ba0f24870863320be01e44c283e59e2e476a175c09121b6019436c87b529d21d4c01d92b925320bac82f43c9822a49dc0e981d524ce3e4c917439d95da07e4544434d8d2653021a2cf511e9e1c22119c56704650b3e34c871f14bd0af634d8732852f0a5cad387ae853f1c9c2f38f8684f318ec98c4275839a09a4a1f427385fe1afc8559279129621ea112c5711cfe179cbaa42098b8a172424d877083cb175c81f4187849a0bcc953417f8d5a1b42067c9f5011b2c9c5ea813d154d021e1f28ae080cf07b45c440238ad242ea001c6832372185c001859307ba11d43798023010e023406f862b0575008e23380cf063e1e42001c6e70006008c1238d6e80471b9c00191830de61a1c341867b0d0a185c3ce83dd213611d415f84670045000e34191b90de6060c30b8003057a11d4a8340038de61bc430b858f1e9a000c03382bb270a122c08b82d301e9019e2c786e50dc6060c22d82892916019c39b8ee526c23b447cb8ecd1dae3b6ca2680090756211c0bf8ec90ffe17cc139406783060a2403340cd8f6e367a033d48b0e6e3b947cb8ecd1d9e367c76b944d03a6040c77080090be6120c1128ec88007185c378858f1e9a060c85087830dca116c07780dd01e2074400180332a761e7ca4581f1208a078c772944d1da23b347678d9f16ca3b6c76b8ee1001218c4066810300ce50243ae40038c2e1bc42c78f4d048e060c1448dcf030e522c0f181d101e2037407786830d0a1cdc77283c91dae3b347678d9f000607c4822944d0ec6040c0bf877b19e23b220c3c0ef0b1e1bcc378818308b6185c15d93851eee10f47728ee1120a3bbc7688f971d9a01ac2438047059622246cf936b0f21060e34d835b016a049c0c390050306295c0ba8d1d1ab603bc1438df28307061ca78835b200a048c04d8127016a060c49095dd1b9e53644d8904906e23b0a0c1c1830dda061ca78835b200a048c04d80b50d3607946e783db1362327cafe834d259a04ba0f2c8af059e049c82441838dda061ca78835b200a048c04d869b0cfe19f48dc8183147e09d436083dd07b634142f6418383ca061ca78835b200a048c04d80b51b9e0f6c4d88c9f03064b347614183830e53c41ad90050246026c6e782810d82079433e91b90d0219fc093869b04f2060c7b7849f0e560d142f641e5824e57741699048830f061c05a835b0c2e1a6ca55855e830f049cb018209053e1e7c093851114a207944b98186853f049c019802107b6045410c80ef02a21d02104c11520e9061e6e79080824f02d4288835b053e061c1ce8249048e163c64f848b098608241028a8101ea577413c879b039a049c0198150824f0d6c28880b5053e0e741248247030e163c64f848b0986081454095dd041203d413c879b039a083434d8953006e3c8c0938e208f372ae44d88d8e89870e741ad94f11c8a40121d8c6e7259a4fda1cec511016a22bc1ce94f106b6401409180b50a22185c5428a0b0ae206246db439d86b6185c34d839d0d0a19ec34186870f36356c3ce8031195207320c3c29f0a220d6c30b81870b360ec41cb8a84853f027c06c80e72b3a41d20c3c28106b636cc0c394f1024640120c3c5110d36185c0c395dd0ffa0e720c3c205041202d41408db31d32092473f85110d36254c30b829f20e203cc83a879f0986061c7255075993e0f7425a50718d3618ac113506d8cca199caca429383ea) (q (ReplayFast.packedGroup 6 0x66e20881be832b436c01d91db001e4afc02b84eb1d4102a60a6819524ce026c0cd81e70152003c95f80570902075c01d91db000a009c032803d01fe01ec3a2874b0fce1f840638797058207fc07a8491091a4b1c95e83af061e3a9c28a862d0895066e02b803b23b60014917842d21b600f407f807b0e8a004c0df419580ae003c95f803b23b613ac0c080a8829b00ec8ed8197033e2e0c8ba413388ba08a202bd2c100ae4b0a06bc0fb01fe427c8ba4057804e123c7dd8429001e4afc02b92bd08fe4aec21a843321b60b6c9624057804e12642a687a0801f4b044d080d722ea003c93b803b23b6067c0cd92bb00964b04002805708b62db486d95d50801035e236800f24ee015c960400fa582009c0079175091611b406b40fd89d21e7a007c19b25822db4007840b1dd65752007c03b2582066c8ed800f24ce06745b690db2576012c002840108b60532007c09103364aec960803b23b600140d8922f0236003c96181dd02660b040dc92bd1c6a278c26a87750fd61fc407c80fd2002436c95c840d032a4b120dcc9a1258106ce4f184d50eea1fc480041b1825253ca0cdd2c1091610a40cd41ad8aa612ca02fc03b23b607840f3805f24ed02c62ae80b124ed066e2338057132e49da0a6c0272582122c06bc55d0965015e245802700ae436c21a84b080af122c01d91db004e03fc02b874b0f2e035c0cb819f22ea02e4010845281af122c01384b30163001429e854d03fe075c961405781fe00ec8ed803d09160014013807b081612c2023c4251ffd00ee0a78047257600ec8ba81b924ee06c493381d3038205340cb853d000a009c7ed8fdd05ca436c02080ff03fe1e54319807b08165754960848d096211e442e4047807645d40dc92770362499c0e981c100ae065c0a68f59008e02a621690da808f14f40028fdb1fba03fc0ff87950f2e18cc023929902ba4ae49608ecb10b9011e67484751fb63f7449582a305664ae49598e3501ad00ee01d9267036602c493b80a921b603e402392bb029a065c29e8005004e3f6c7ee92c10852153442e92c308e6075c7ac83e303fe4af42bb858b0f2a12c496280170fee12442d08eba807702c493b80a921b600ec07c8047257605340cb853d000a29a43ca87930c661d4c64280a70816116c86240b185d60532054c04701524aea023c04701f203ec05890da808f0534960819b245e301402383cb032e14f4002802721b6157493b893d0f2a1e4c3198753190a502c05395d5258a116c24694b083374b040a681970a7a0014013812129ee4b0c42690db0aba49dc0eb81ff0f2a18cc0cd8c84829b00140ed840b04264aec0a68227032e06b422d846d22ea011c1e48401990a03e481841ad835a0532113c14d004e089c236873a844f089c1e4d0db05cb3014960422783b645d40a6848b044e076c2058005029a122c01384b308b623741448f78844f102c8ba8005190a1d1c3a98027253212cc22d88dd008a0a2486e92b91efa28da0a6c2132576076c2058027257e089c090884d21b64b0421992c50792053402b805d05ca45d21e4c2132576009c113884d21b6010495f81db081600140cb83c922ea321407c845d20610f26113812129ee4b0c95f80051fa206c4933850109d62aaa113c1db044e10cc9604227a45e4afc11392c085cb4a642bd83d6844f084c95d81db000a301420f90db257a11fc79481db083e4af426a822725850b6e95e800501fe0b6c863422783b6107c95e82132576301486d8041258a102c11387450fce3a9c16dc7990b41089e86d800500fd084e0ed84292581076e26f92c0835b009c0d641d5800a14c458392c2835b122c2594127891e12ca06ac29122550016960800522ea07f486d81d524ee009c2ae80d5042606440f092c3245e049c205841f08524af471a92bb09aa0ea41fb87f10e9e306a093c1d524ee009c2ae80d51f16084a06ac1d524ee1574002917503fa436c01d80f9004e3f740cb81ad1d2212d425680f308fa1234245849108b6144495e92bf258e029c1d787550ea251e43f080d5088e4b14ae98e03024e168a0dfcf59257906b621492bb083e4af41d48433258a102c0cb81d524ee1574002917503fa436c60d800522ea07f486d803b01f2009c3a287470fce1d4ca8080a7258e116c24884b281634fe493b400583aa49dc16d8005016206b486d938b258106b6002847903aa49dc16d81b923b606fc7ed8fdd02d248bc9608227196900161e484ad03aa49dc16d81b923b60f9486d8169245e4b0465a839503aa49dc16d81b923b60f9486d92c114fa4af421492bb075210cc962840b037e05a491783c9196a0b9471a81ad24ce076c0f0803d0126047404c92b90202336c2008005058229942d043e5ac0e10d496043c983aa0bac93b42db83aa49dc01382db04260bae2ae92c085b7188c86d81d524ee0784917816905b50b960f082e483b7075493b802703c208640ed92c305cb53dc1b5812d174214c216dc21b23b5095eabe8a6082e31ddc0b841d583aa093e86d81fda58210d4013808a83ab01d40f9898503da01d40f982568337048465492bb007601d420595d51dd63f647c992bf111a499c0cb872c82470b6495940a9a58210bcaf7405f8302499a021c58f1fbd009e085811122ea436c1758acd03aa4b1c08890db022a49dc0859175022e4ae407b80e101be) (ReplayFast.packedGroup 6 0x6d635c88a509b606cc2f0892d213216cc367837d0dca1a648d785070d6218dc1f784e70032233c29280f502220dac5c884fd2c22511c4938e411bdd06ce35c90990c6e0df48d783ef09ce229426d86990d621b947818319063e332c2e441b19de606b6820840f206d06765638c87028633120cdc6211a59066631d9324832b2ddc696419195ba1ce20c0c5e100060fea0bfc5e102fd018e3108062829b14344f0414986f604ce1ba897882531aac3bc8f030d321b8c2b6896702520fec099976d07064edc18d8ba282673734a0084c5064e5b72094c96706f61aac3bc8f0306fa1a6437186170fea0e0c193826f07de525a093c1450f85048e9f99191079a305208ecddf0b29046e35286a91d05040e2b7859881f33e1463440d796f22aba067c6210465031e28c882e818b1a5470940c3ac0e043205cc69b111d02de25e89388163242c3008609047a2c4a054c0170d7d01fe288835b016a09d4490407b8a1a509a03cc6431d5101ae300886480bf01e403d806b1166017a03cc82900f20b9c03d805f177a1a8c63f8bf880f7380403cc06b05e60cd4977907f25d901ae00b805fa032093490882f3066a4a8202bc4e120a5013e91390d102d649ca015d37f174d009e312862118d5008654d946f1541003e06f82d50a390016960800f083e0012007c00f004249dc01382712581003e2468005a582013c01092770056003c95f803b23b6001401394f3036204b40c892672586141427583b2809f008493b802b03c24b04a7981b1025a15740109277004e08641b58e4b03a900ae0fe802a808f0d2c6b7402ba45e4af400792bf0076476c00290db007a013c0158047061d00ae027803b23b6436c01e802b245e046c00792bf257a0ebc23f806b004249dc04b80050816104496092c503b24b1c02b92c303ba278c39a876d0eea08743fc87f1088e0ff4ae9862d0fd6040407c92b922ea0a84b7f405780423bd493b404f80ae436c015922f257a008493b84d525864b04027840b1de9013e95e802124ee003c95f80050812013c274847519ea45d43fd86331909015e01d91db21b600f4015922f0236003c95f92bd08fe008493b8005257657540d992c3081213a467a87fb0c6601fa027c02124ee153c0138126805700ec8ed922f0236003c95f92bd08fe008493b8005004e116c01592bb08ba45d41f295d503664b0c24781ac8097005c63340478fda1fc49cf874f018636aa015c45b004249dc960842920b5008602b81d7001e4afc01d91db000a00ac95d804b00be4b04010840b086a107c86d92bd01fe01ec3198a7880434b0402f802b2576015c0eb800f257e00ec8ed800500f2013c010917501f611741cc80cf0eaa1d443a9851528a6031c05486e900ca4af491790db091a079c0234021a58200ac01092bd01620fc4aea402180f2008496040b180be00ec8ed802b2576012c02b81d7001e4afc00280d714f218cc05b404f80f2013c960805f001e4afc01592bb075600ec8ed804b00ae12040eb8005016245d401092bd01ae29e405486330ff211141e680b780f6093a010c00f004e3f6c7ee802081630eac22e8399251a1112010cfd907820084019848d016254c423b8ffd0df606d40c99467016d02c623c83a7295102a602f800f257e015c24081d7012e01ac06b94e880f3013c00792bf00564aec1d580570076476c93384eb04b61e14400884708ba0f348ba8181213d013e01d91db00564aec0258057001e4afc002804f24ce04740cc84eb00f20522027d2c100564aec02b81d7001e4afc01d91db000a3f6c7ee80b10a7a033c8ba80b901fe040c86d92b9009e3b2c42e82ad015102e6002803b23b6003c95f805703ae00ac95d80b10a7a033c8ba92c1017248bc1f880c4819f117481940c5a582155c29e805f0076476c01592bb0096003c95f80570902075c2898097000a436c0328fc528fa065c31992c900f613f4aea84c11fb102e696080b10aae156c29e805f0076476c01592bb0096003c95f80570902075c04b8005004e3f6c08d876702661fac0cb917509aa4af47ec803300420f040c980b913c202da058d2c100be003c95f802b25760eac01d91db0096015c24081d7012e009c25684b508b6123495e806b01ae51f4a7487e50ea60f541cc95d507e245d2054c1b51b4101e6158825a80bf093c062803b23b600ac95d804b001e4afc02b8481000a02c4205807b0e8a02a495e90c700264b04917843300f2017c96292b9023e02042d040b180ea00ac95d8fdb1fba02c420995d5258a123420385b10b6a4b1c44382cb024502c601592c1018a00ec8ed92bb0096001403d874b0f2e137c0588197019d017e00792bf03ce13bc02f40a9883e4b0203cc02705860b1c95992c7013a1d6a015c0570076476c015922f01521ba49cf874b085a01e486d40a989aa06fa015c0a90816053400792bf00ae12040eb8097000a3f6c21690db00ca03fc0ca926703ce066c96292c11eb200ac95e84e9075e4b245dc81291f8a29e429e851528f20ff42ce85ed0d92297c25641298136009c16080f509224b1c165856880573d6495e842d032a499c0f9802b001e4afc054842d21b603fc032840b029a015c24081d7012e00147e294e90a7a1fe467a845b095900ae09481e7013600ec01382c101ea124496382c705964ae49599049069655041ac802b1ec1))) (q (ReplayFast.packedGroup 6 0x2adc0658aaf00422a943078aa7175a1fca0ccc199026a032c5578021154a183c3498aa7175a22f4b3c82a1098e2aac41880d70032142c1ad8aad0a8e2acc0f986dd2bc1067e0658aaf00422a9455a85d9122e2a9a0cdce13155106660658aaf00422a943078a9d154e2eb43e14021953a032c5578021156a066409a91fd0c062aca0ccc1991542008455a80cb155e005c35f887b0fbe2a7497c8a9b033622e46fb419b80422ad406581e5155d00860cc8aa1153a032c55786930d320084556850d0e4a066c55b86db033e278454f813714fe20fc415419f83362adc36d8021155a1c9434c8a9d01962abc3498a9b01ae18445ab8739153e4f244ce88bd062d066e0108aad0e4a1a6454e80cb155e067c0cd8a7e833f00845568019155614343928699153a067c4f08a9f049e2a9a0cfc021155a006455586df03322a8454e80cb033e2aba010c2270041067e0cf8a9a804306640108a7f156e1b6c55080cb155e1a4c304903a8043032c5578609156e1b6c0cc8aa1153a39a40658aaf0d260082113c699153a032c557871f044e066e4ce8d6d153e2a6c06b819a844f066429e853705d6089c36e8ab2844f066455080cb155e1a4c7b2419983320dac55b419b8c222d5a0ccc0cb155e066454d80d70c222a741af819a8333089c55a819914fe032c55786931b0a2aac559860306be2a7c13a8aa8844f032c557819903cb2acc3018017153a22f44454199953a032c5578ab30c06066406b820703372d5c54f419981962abc55985670dba08ec2e780172b9e2ad20c0c5cf0bb61de411440eb8a1e0b42065caa901962ad43518c7f1565032e0758181156e032c0bcc4db1a5d032e0cc8ab102f22a94554822907e6175c0658aa6833305e455280eb03022adc00c8aab0dbe2aa4577822908de2a9a0bcc0eb03022adc00c817902522ac20bcc0eb03022adc00c8aab094a08a430a850d0b3a48f45538aa90bae0fcc34d8a170dbe1b8c3928a9d02f22a843318a9b10ea519c45e8e65153d05e655583592be61d6453f88bd153e42540bc91b48303066c552861501d612941148aa90d4e1b6c392869b154e1a5425d81810b9e1784558923d07e6189454e81e5153618348338b8f14fe2aac03b819883cb03ac25290cb1daa21d40a788bd23f61b3c8f6419990be2a820c0c0eb094a18540f2823f033218543fa83cb01d6129454e818107f6466c43a8a7e83332aa411486150e162ac438c83f30bae18940cc41e584521c2c554859b1486500c013863b03ca2ac20cdc0eb0db61c945548aa708de08a42f384db2985047636f958681d70b6c08e8d5301d50476559819b044e060c54d82e50c2a2ab4553869505b61b740568a9f1076213c13b87f507960ab408e8f52844f2a9c34a82eb15661b741138aa10a6e3d92113d5cf05b5066e5568aa70d2a0b6c552860b033629fc55986dd2076573c550419b955a2aa41138ab703362aca113caa715522a943058aad0d2a089c55986dd1331089e16d871f155a2a9c34a85130a2a56dc555861d04c22a6c55980ad153e09ac19d866b20c5047630e8d4928bd03ae553869505b62aa407582e5044e060c54d811d15620a0455b871f0d5634bc84382cf1ee608a42e78a9f15421b8440a428185ca2ab455386951059047630a856d25961ab42f08a430fea0e0c08e8c16844f03ac1728aad154e2aa434a82db050217848438e13156d03ae55682db14fe03ac55282810d5a178436890870e4e2adc55082150db6089a140caad15520b6c5588d55156e34bc25640eb94fe2ab45538aa905b60c3c55880eb045234bc2f383dd156e07ac14080270c7614647cf932900a61d7c9bc40eb81d62aca187c61514861fd411f83cb23362a72175c60115650b96305860d154a060c54d42db956a0b6c552805b047e182c55a8b2d15390b6e16d8ab7156a2ab4a3988792c422aa216dca9d156a2a9cb118a7f03063dcc19a84e105e618bc97642d5a596347a165c6e5076108d633e8234858300646ea413b8aea04ea08dc6a102350ace2b68f6a856307a41a441078e0a041a156c6dd09f1004633b801085431a54224429d813a44a213ccf4d093d09d636f8968846b19d411a42718c0a117a137c60d28c1096e03085a6849f05140ec423d8bc25db2119c60d0bb908a65e88aa304522fa460a9629182508a65518c1506be2fec1ba8c2104523c4460c422981462f4411483550dce30542e38ca70bfe592c60941298bc204a2114caa318263054591822917f607d4ae58f63102508a65e88c13182a2a8cb14835f17d1089e0fc8fab136d028e1098c11183a181460f8017125a3084a3980a310ed08763488f6c8427084c60f8bd1043a060c835421d983e2edc30685c71619084e1098577125a308460f86391fe1086634b87390f864f241e5976f062d084e57385c7124a30544ac8dea83ff44ec61a41fd8c0a565a0eec6ad0bc20e0c2cb41db9e0609e20ecc179126d067e0ec861104820b9c14e8697272e0c5c0cf8d6083b309043088a1c83ab1a6cb2641d3864237fa0e0c55d1d2106fe67186672c9506e625d9258836b480447a41b3908230d200cc6b9213218dc8d7837d13f2006435c84e31149006635c9099235e05dc8d786b9119e426431b837d01ea229426d86990d621b941f7811109ce00640d986cf0b62178449683e3036a053c72088bd1cad) (q (ReplayFast.packedGroup 6 0x99c8bb408f80460d6c28582b30312072cb01808f03121e9c064808f117e06243d38461288e5c2416540c98a160d6c0c481cb02f60b3c22680c90597142c1ad8189039622fc4b994c914220afa159c2b31ada060c67e82cb0566060c1bb8093012a299c4e888d117c10dde04b809523490b2e04b809514d6464c53942b386b61a64159871f088d0ace285802306b6024c048809505663a1c8ab42b38986024c04a8a0514c62fbc61a860b0db60cfc34a8fca80470d6c34c83a10e3e111c01180b50566024c04a83770596280c4e48fc1133d0b2e04980970dbe0b2ca154377812602544fe89bf1f822652165c69310460b2cb5d8990859720943e888230d263cecb5d89bc8567008c04980970566273c52589a71e761f3c411942b14350ace01183a1059602d41128093012e0254b958d6f24d1008e1d082cb016a023c0498097012a0ddcb9592691f1e3e441518379056625240118a09090650da1bcc08f05960e841bb80b50126025c04a877f09ce292c5bf8a6686ef02ac057837902b614b41bb80f489cf02d43498093012e02543bf972b1f2222048c993cd143e50ac52644bd9e7626d2236c9b91e7626221d0c0b508da0e8453184ef141d0e8623680b5097a29241d0851b146512f604b84e7140642fc504446d859602d428587d90fde37c2165c093012e0254165871f09f206242368a5b14c62fbc2fc9583067d11b60c480b5097a11b21d0c093140a296c53183a1149113e6165871f012613e452d8a631492188463e8a3289f302d423684e709df024c04b809114aa2914a3694411e39139e04b809128da11fc40193cd12ed130e2368189097b024c04b8091012a51b440187c7097a0cfc4e844bd812e0244a36880310921f1c3058093012a11fc2fd91e713b111b60498097012a283c50485f9217e216c50187d103120cfc4de42cb836e0d6c34c82cb08c21c22091c12305960d6c27c42cb8f06356c02395048247025c048809502461e0ca349502824701dc27c8355125e048c4c4895d13061b8434a8091012a09bc30693488247025c04880950246050ca3d84bd139225844dc801913b209bc3d688490bf22742091c091012a22ec45588b51e761f34389826e80ef01dc4aa93ef09b6048c1ac820d0a1e030c04b809509f21b9c37287831d9a3b5ca4682ca824701dc4aa84c31232147423693ef09b61ca4273835709f6048c27744e78126024447188ab09ce25ba28ed0a10f05048e34c846120ca048c45095e51195048e0498091028651ec091890110261e3ca2e44fb8a1a2502277c093012223cc4608a0109cf43c4a2e44c3932a139c462446d88da265446284c309cf23dc09e84bd09cd130e9f784db051213ba236c91927de136c261828908da13bc450446da7de136c2618289028612f423684ef86b2083428780c309de13e62308ca689df02543c194691d99130e0d3878927922034261814522a5130e54e95cb1335069e049809128ba069c09f8a9c891351744d7444ba856289203bc0770896122446c844b00ee122452789af144a126e0a1947a8913126c2618995091220943e88f3b09cf0d7c4df44c789be4fba261c4610126025c04a942b246a51ec41083cb109e130c54e813f11d20d6426389910a2205545f086e3286a26d44d385fd0fea2522263c097012648d41e6968f131e36c44d344c3812e024ca1588250fa22084402881f101a51ec3938699012247340a28f3b116a228452f946d1181126e24d8a30897b1f2c79d449b9196267c50a962906be2722244c093012e50ac9978a12889701dc5248a33097e024c04b84f317b620943e88f3b06be2fba03bc36b09120d7c39386990896276436d849b137e260c0498091228e118403b88ec8937183430589611b0a26f2225c7270d32126c23080771232024c04880951e761f343e788050f1a5174a1b8cc10c1a112a24dc097012a246479d87cd109e287c2fc8a2a89130dac04b809514f626bc536835f13aa3ceca5f87cc8907201cab7447f812e024404a946d292217e2236c35f11d9112e4798d8511c511269f989c4888f11848874445802e184497c865e885f479491c816921e910961b38e8a880f3e8415b4401a67621243888e551d790ff6a7a82be806f00dc185929c87e34a04944857b24e507de5ed8a9d150607dc5a743e5802e56c4b608fae87bb2b548e143d5913a2a5a1d3cfaf0cce0e9a1e4cc57187a2fdc6ae8be287674f4c17f8bf68763368c1799019200e5b0c80c935f18190ebe3b4967515890e9e1889088873b412462d4399a21240940c196c287070c7c1d243499e823d14384422b84563f9216dcb990a320b6a18dc31b1fd10c9e25290ca863712647fc85e510d90c3e0a7862327f20432068c0d10cd21e0203ccd510e0601e2175c6231f4e0afa172c91129910b8e23984ac8107005c34882e3297221c404182e51b7e181c68642e58a863352171d5a9002e334c66f8e8085b714545cf40838a32145c04190771ccd04564b881151b5d0b466ff8020855b0e7456d428182861f0a13bcf3917dd09d62f295ce8093146436d8049277d08ee6728ea4844f016c11f88c883cb1b7484b41dd86661e420cfc69709ee2d5c37582e3047e1f4470e82b6833715b40ee4199811a04fc0a18b1c8043067c0658aaf00422a94307869303322adc35781e50302066c55641e58332) (ReplayFast.packedGroup 6 0x43b46c88e3f2c462e6c1398e170c162c32139c01704e50bae1ba88ef1efd0b2e6f48b7325450a5e62c82cf18ad01c662c82eb06ea0b3c5ec82cb00be0a5c62b805b05664b2c62a807118a50a5e11f82ed19ba365c6e582e7052e3a5a176d6e9047e005c477821c85d70dac62c42cf97b224b416780210d5630cc0a1897d189e2bbc3bc817918a6173c62889870c123cac1ba8bed0dc20bfc26c8339184e35b459542cf86d62b7c167836b1b710b3e619836b2c520dd46b842cb9a2637a45728c152c520dd46ba42b39aae2efa148d7691ad61f72147c14312650a36146828f05223fd2146cfb9051a3ef2158cdfb11220a3c950426f896e053a0f0c1e11595069e7c494c8834b05b4010405589c247c2028d5cf004209bc0d382ef05da1d840d2805526f20144a768b6d23e2050c158874103310ac60de8c3c84df2db498841a786ae2e9c08882ea834b0bbc3b080552c3d06862f48f490bd905ee7a4805a825f07ec61a40c99856058204bc0b51d35025619c866d20cd024619a8090812704d403f4091829e08541ea83dc811f1a54375407787260852011c94f0046005c03b927110a901de36e80230d22025c04a86010bf61974a194023811e068403b808f00461e24406898913be48644f2408f8122023c48940918046024404a82e704de1c4c3ed838b03ea229a011c02311bd023e049809702f61e1c9e687c7025e0324047899f1e760dd44e4417b811e008c0498091034205ec480899f28ba28520d0c02300ee024c04888f1034226220bdc023012602440bd81a5034e07d4462417b91d223dc24d88a0825f50ac27984bf1425032604780230126025c04880c914aa2434515942b104a1e3c1bb40c985620324159808f186a29240498097012250ac412878f28ba2f6a064c08f13d6024c04b80950192216441182cb025e05ec0478097012a464c525412f811e04bc39289eb01922164403885b0fa2008c28e8093012a0b3c19f94371392280c1a98e7c859f023c4f580c910b2208c16588490126025c27986590c022202064c08f012e025406485f90597024c04b8a4d09ea28ea064c097012a4f3406485f9069a299a064c8250fa24f34097872500461474049809505960cfc4e883531cfa28240648a1e8597025c04a85f88567008c04b80950566208442785f9120d0ace04780231202024c04b84f511f90ac601182b3121a241c011808f05622402159c077011e024c04b8091056629544f981f9103612fc52242b3811e27ac0498097056650c43c3878f279a52044cf86970dd6180452642b3811e01dc0498097012226244f49481104a1e3c0d042b1812e42fa047c08f056626d4159802300ee0064474898905622f6a159c08f059e01dc4f982cb0566298ca188789145620340a293f314890ace159808f13b20d4c09780230a3a0d8a167c2b300320b3c1ba8bee859f0b2c159807706ea26e44df9431028a1e24406844885970acc0478023121a0dd447642b380461b8415988e90d2e3cec3e886eb0046180448342b38566024c04882cf00322f6c1658c34859f023c049809114560b3c3e7878d06ef51744da42cf811e12f2159c2b301260254a1887870f8e0cfa159c02300ee024c04882b311e10b2e7c18f3a8567262479d87cf0f1a0686a2e89de811f023c1598097012a17e442d87d10046024c165833f034223b2165c07708d9068604b80950bf2216c3e8878f0126024419f8983004207d40d042b3811e008c0498091012a241c4e8833f0f9e1e345038be0811f04bc011851d06a60acc165808f059e296c1b1c50708c2509a167c097012a17e442d88590f1e201ca1b80230126024447988c103ea24640d0c13d0341023e36d82cf0c0211fc04788f2859f241c5049431285250da047c097012a50c43c5878f109e023a165c2b300ee27b423f89da85671b6c03b8097012a0acc4f686010bf2213c1f6898885671424011851d06a604bc30c9427012e1d0c4838a5b056307e49f59430825f29b4097807713de008c4848097012a1b7430082b1110622043c68849286217e452e801914f50ac634b89ae82f718045bf412f949e28940118909012602442448093012e1e1c9e6844a82470dc407a40c98d2a3c22011c95500ee048c0114047828630d2011c047004602b2023c0470126025448e833f0f921f5c49d93dd114d011e01189631372024c04a8046811f17ec32b86ea808f26243068cc08047025c04880950046023c02380c9025e45ec3d3817b21f209ee4b58dd482f705ec011812f0f4e024404b809522f6011c677889e82f7023c0238023025e1e9c04b8091012a45ec07980f11ee104be023812f01e603c4b94837e825f011c04780230d32024404a812f1e1a2dbc0bd827b0d5635b4158845084f739345b7417b80462dbc04880951e1a0324023808f0d3256dca6e82b12bba1abc2e9412f8192011c04792f72b6e51c4023808f259903260f8808f008e008c68d93910d32025c0488f190f4e3b0c09784e500621a3c2998091012e02548bd80f3093a12644d280c91291011e011808f05660d6c023851102f6024c048809504f6455c80781cd01660d8cb51960326f509ee159869914be008c0488095069645e4366917c808f025c048809522f61e9c13d80468567023c15983c708ae0f14b5142b38046024404b809522f60d2c3d340c9a186))))) (q (q (q (ReplayFast.packedGroup 6 0x2d0459f8acf168d084e61a962917dd07fe3548a20839b09dc5ed41b797be3ce45f9417b8bce1de209dc355284d04b61208362817b4f4c336897e8107198418882a6801704ec041800b017a016a041c083001702fc0bd83fb04260d7c35b83350015020e05f817b02761ad4109835f0dce1a6c2b683050d1e02a443d87df10e2202c3de801700b608fc0418317026a2cb4309913b2802373426287e31675020e64c8c9b193a32c464b400b8d6e002c04140bf8d6a15b4096821313ae1a6c18281cd0b7605ec09d80bf036e0dcc1b883ee839b091c16441b78d6e13740c180a9002e0dd40db81cd0d3e07fc10e83b72a51087689d8c7f1c6d07fe0ff8b8c839b2e5cb118e3a836f14c430b86e70306016400b81b718b207344519202839b14540e641b78306005c0db8519039b07fc16d41b78d4648a205fc1b704260dd409d805b29d61ad42b6812d0426275c34d8305048e16ec0bd8353002e02fc35a83050b761b9c347834b095a143c0e69447270d02fead48faf017e0cb20dbc6b50ada084c18289d70d361b9c096805b048e16ec11f817b209e185c3478353027602a443b873f002e1adc1af8375069e22b40988ef107860874070826d0e9a0aec0db8fd70e56089c12c831f0465096642e90ae84674cfc2e6861d145a30ba113cde3165908761a9837106be275c1ce8ad6842704ec0bd8227043a060c12c86e1015221c43de8f39042618542b6823f0b320f2c40588730d221ce430087692772333a109c6b70466084a12cc21d044e060c30a856d015221c44058259047e16641e5826317d618341504263991a322a12cc0a910e21ef409d817b043a089c0c183110cc2199c00b86bb16be08cc63f8c92844f04ec05488710f7a089c02d823f1e7235e43518c7f1af9089e113813a843b04ec05488710f7a005c10e805b047e3ce412c83110cce198417542599aee44ec5b0424b8a1a000c05c421d843a2fac09d80a910e208743de8691049655cc30094a3027a2bca125c21d16fa1a8c63f8b84843b18542b6821d047e16641f083cb02f63e6c09d80a910e2202c00b913b0ada1a6c26493b90972446447f86e51a09087609d80a910e21ef479c8311062e1984104cc7f1b9105ee2f1856d04122a2c1e5813b02f602a443887bd047e0c4433686672596202c348883709920cb2104c13b0ada05ec96581c3847e005c65c805c831702a443880170d2220dc6df81c28277005c844412d849246e402d4107841a0d6449f81c91ab63fca05ec23f0c1a2cb202ec21d0cb6199ca2840598d3602f2011d01b00461cba014c023281d004624e871b031500162b685770b3a102c2f18351002e041c0148a8b0b261bdc70280111bba01741b58059000a406415592d3290a1e943e985de80b315b42f180290b260d4402e836b020e2a2c37b8e05002e4b2c205857704c60964a0090190556092c97390f500b246041eb92eb05aa18d4229405d820e15b42f18029151600446ee85930dee38141a88017023e4b2c02e826304ca096409d83ff2c0a170479a812d065e0da407a8f010412083e72080208413083c859413b84ca178c9f48730825b406415592e725a64bac978918108ba17cc715405d8bc615b435a805c802315b42f186b506ea0044197805dac3617141ff87e8802315b42f180290b26041c35a8a8b06be0d4438282ab060a4ed4377950906e20dcc37b8e05002e047c198826304b204b402e801113f202b2096d019085e0082014c3d906a2047c1ef8a470d6a1a6c2b685e3005204ec083846b0f2254242c8906f085204b2014c3ff06a2047c2f186b50d3615b400b841b1dee041c235879107b20f7c5239509025a28e40148dcf0fd20dd41b583b0820f0d4408f85e30ada1a6c35a91331df2134c94b83d90dde3414083841b083a04b451c82630d3a1cf41ba8208820f0d4408f91331df21bbc1ec869b0ada134c6828a470e0a178c94b8377002e4b2c35a813b147216ec09881072d5e0f2c56a83c886a3178c1a883c707ba1244585856d1d122a2c1d08af71e064bbc1b59018825b04b40928f9d00410f761e3861d0ada178c965931108522a2c65c896c86a3178c1a843c78bc61cc41a8c41f2621020e35a856d060a1b9c34d92a480171ad41af830525f616dc1ee82f30452020c00583c681070dd41ee85cf010655c41a88fae810717bc1ee805b21220f842d683050d6a4bec13185bb06e6016c1ba826507de56a404183e4801716cc2db92fb0d6a0d7c18286e70b9e3734ac68f0104b2002c72b95d9080642bc1f6862e88073b7c3238fae87db05b40e090b4878f56341e343dd86be40641798bc90c1a173c803900b0ca50f1e8068dcd04b2002c86c43a18d6a3a2454c85c28717467c93f43798a52288a1bbce050dee290a1b1c6110b0100963858024847308e47568286867f020467042ed86ea0b2e5558bd918663104b148bec804b30cc03883d10c12176c205802519b10a5e1bd88cf06fa04ca139cbe11cce390c58296291b29028e71f9623173501c662c8071052e09cc1ba8bd90146060c17682ca81472f641678a750146016c11f833f0d7a21c43de8f3917d90cfe30b865b0d460cfc3e28b5b0dd50bb630b80170d7e21c43de82ed067f19842018311047e3be2176cc7f173a588c721427398b201c4139829685d7182cb56427386d62f641758dc506ea) (ReplayFast.packedGroup 6 0x2040088421083e414a008c081081600b437f87010dea1bf40708011087640dc8208041075200f41a280131ef60c94007901d020241047f6901520ba015c7d8900280af07840d28fb2807b003c80e81010d364a4c0d3814f1fda53241448197018204643a384170ea6400c05282a31e3d004e007901d020241040b48d090e8a004c82c854d00ad0046040840b005a003c34d86750ce21c0437a8699086655f448885e90b3a00f419a94c900ea0e4c1c185cd06d60d9c1b48011062a022203ad03d1e9605a40af9050807b1a6c17286990d3600b42f4859d0102102c01e8f471e4a01040078f3d064a01d479b403d8d321a6c01685e90b3a0204219840b1eea00f4089c00f064a3f9c03a901681c3020477984331dd9020611492fb01021a6c246894d274500b6016902100c30184007869b0e021bf4126894d272a0fac23a83fc805b08fc34d8699049a3b74016902d01c217ba03ac2c51f020302016cec1001e4024144869b0d324e3ca7687470c961d4c00b8c67187a0f4c7d48c2d0e1a2ccc05a8f12801f00b403a800f0d361a642f886391de501d603a800f25f63d640894075801e4bec007869900ea138c8294075801e08a434c841109c640f2028c07500a206b2089c00f04521a6427190350826414a086c041007e3f0a040c1b100a301444698ee680a310342088ee2805b003c97d401b8d361a6431c400f801e006c04e802d013243ccab3400f80a2003c1ca8113266d003e028800f01021a6419a80e18866409a040c699073e0382028c6ff0e020204028806f8c460432028c08102da01bc76980211f32014413c406f801e020434c81630d3601bc90880210322003c0408699066a070c2e781e71a6e351469381ab0ace2f820f3c699187a312c616814309761dcc63841c38d361c0434c8e771ca6358cb099629101236749e68365059a3ad4712406f82da1a640b1833500421a6c04181bd032201bc07c869f0d362f741118c3680df1a6c04180f90d3e173c0e1931f053601bc1af8bb2838711145d84191886653c47d68eed038605ac7ba416382c600820b6c6ff0e024c9c72c416384c6058a040c00f0102053c010819912e23b1a040c0810042053c37f87010dea1bf40b68f2d069205ac1928f2482db05a40b681911f4502060108075029e1a6404084e11f5a05b47a54081829e003c37f869b0cea19c437a8699086615846d781ef01022e020e1c6ff0e023e4c4ba41639f461bfc38086f50dfa3b740e1816d1e2e0d2202bc69900ad038610688e4801f003c070869907220cd2070c0172059003e0ff94d9072a003a028cf990dfe1c040b6821d1e66079c0b1826e801f07fca6c802101c2003c104805104c707b40e14209872253620ffc69901c21a6c16980f505f20dac0ff83ff092241ea070c6990d36037c06e80e1021e044c10482ef04c609dc01092111f323b4c13cc21d02da3c5c79942778dfe1a6c37e81bd04f209dc06b8017052f1bfc38086f50dfa3bcc7d9816d02d60d1429d8f7a84ef005c7e942098226043c06e80210d320cd47d188b102da070c78b88cc82fb1724631400f8d3619d433886991efa05f417a8209001e318a0ffcc6303fd09b600b905284c71a6cabe8a810499087634d816d02d63c941728f5c8387070c7b342098d361a6480f41ff8d3218ec4dd905c83873b740b58fa283471a6463141a1a4223cca0c8c3251ead04fe09f8cec81b7143c06d4129803204a209dc61119f1036e373813a81630b9cb1c408d816230dc00c802519fa008406d860906ea24c400c8beb052e1b7c593808d0345036e26d88d6816330dc1c08bd51776093417982e704824a82041c017015221c43de880b0106036c058819117c205142be888a83230a6404140b1814602c436e8b3081633dfc041c0b101b6020c0a4c0172c46422206dc149002e30ec61c86dd0c022352041c0a3163a2c9c05180a910e21ef400b81490d22020c1ba80db043a20da041c0a3015221bc438814906ea1ef434880db254620dc041823f0342158c0c88601175207fc5c941918c023722041cf39010608220a4c00b014602a443887bd02920dd406d4149815221c41f380b081b71b8433386dd1a02372418940b18d220dd405488710162036a099cbdb1fc62fba06dd043106d02fe30686011925028e05180bf015a005c84480a910e2202c00b83af1f5e19944f3968915b102fe1ba80bf016202a443880170d2220dc84489e7051e2b6205fc0a910e21ef400b818300b608fc12c83a6814702fc051835b01b604cc359814901e614a44d44149817e028c1ad80db00320df40a4413386fa00641bd88cf0265036e28795bc817f0dd4054887100321a4405f8cfb121620da05fc0a910e21a4405f86df075e20da05fc0a910e2006434888ef2e95028e390836b017e1b8c06d80a31cfa0dd41ae40a3816202a443880190d22064441b86df0146352a0c8c0bf002e02a443880190d220dd42e540db81b602fc05488730d2234940c840db817e070c06d405d8d2220dc02e8cfa84b3242c79c913c817f0dac1ba801911de02a443980170d6e096405f8263094a225a131c6910baa1ce212cc375003223bc05488730d2202c439c42478a1a12945b142339bf60ac47d2918083431adc02d81a1252d089e1ac83b92229087610e8b690c0e2ce210ec2ff043a181c598421d8e1e)) (q (ReplayFast.packedGroup 6 0x3c4f04121801e295a08cc00f10f9044e0078242821b003c2d74101801e1dba07bc00f121d0386007817481ab003c14a40cb801e0492061c00f094d03060078e468167003ca3340a3801e217204bc00f274d02260078fd68103003c1de407d801e157a03cc00f0e110196007868e80c3160c2469704807f14240094025801e143c106872906ae186401e809702ea02d48078e8f0166356c1288d668027004c01f806500c201c4012835f06660da403c803f00c2004c032807106b21c9c01282bd095901e6039816110ea0c32012cc51007e019403095cf0b9e0d7c11480250c1236642bf8c3280e307740958caa80df0d6c03c4065807e019426d93ef00c30184601406580423104205807100c201946e18d0717fe050c44a4065881601c401f835f066628d461980650ad6084c5ed406580ca58a43128d4c80cb18946c9406197b20184010806f00ca1b6c09d8c3280df01bc6278065004230cc4198c4080df2efc037807d04520184032801318aa13c42ed8621019e218c613407d807e1c940098061094a169426d8aef0a1e019434b8cc30ac901be2bb806080cb3164012806180c22efc032806f007e004c43a86e70d5e05ec0c182ed18b21b6c114807d010202246bd846f1b01022630b835b0db6067a040c60104e501f6037801303062d6c009806f030600fc03286af02f608a46198021184e0f34140406f9cc601940308cd71d1a01bc70b86051ba22c0cb258e3e80df004c1ad803f0e4a143c221803d1b210196030801300de01f462c86db0102060c0328e150c162c0461a964b1cc1019662c8013030602245758ae90c160192044c01303061b6c34b81fb186620cc4d68e0a8103316466a8ac1197e20cc664407d80de01841c0807d19aa0acc1488ac080fb00fc167840b002601d60c184ac80df018401f801319ae01bc6b682cf1c2e0dd473190ed08de30da037ce8518b2350403786011d1901be34b888126763a34b788e6280cb031457c406185da316462880cb0c1a31044ab8c32807f3154030803f18ae02a4437933b2dd6002c629403f98ae00fc0518012807f56a462b80a9007e21c2030cc590026028c62b405786aa08149d0401380260082028c3d10451012e0fa8f64808b180405e40138026011459581f5180501165ec8013180630cc147866e808318247b2403f8d220f9c0f28e8c807b003c0a6401b851e20c2009c35f059500463dd87bd26761f5c42b8710801f1a6c34c800f0bde003c00d801300221a6c33a86710d3210e421385e90b9a0c94813400f8026003c01f8041007a415201fc69909c61a6c34c804a80371a6c34c801b007e0114025c63920a5011697d803f802210dc00d801320aa003c01ed0170c92414a00dc01b002204442a6904c803700445b6803d002204447ba90510036108c90e401ba0a6004c82a903d20f6006a01ec011022210dc0458010803713542cf8c468027004434d87010dfa004c029824d272a08b459e40138036004421a80130022003c34d87010d321bf47e692110c460afa00dc01b0026004400786ff0d361c0434c86fd0c86581c06182bf15aa053c0d0401b94b20042009c011007a004452c80830c3a004c289801b002e0d0c01f88a28037006c86580108037010401f801a808310d4008403f80221bfc380806e80270044009803d886e10d4136402d986a2a3c5ed401b829e3d2a009c01b0026004200dc0110dfe1bd45b68560802704444d54011802200b47e68013003640d42bd869b0d32012a00dc02d12b6411c00d802d1dda003c80b80111f9a00fc20c903d00262a4c2ce803c8037006c009402d80261a6c34c86390022003c38086fd083e00b4020849105be011415f82b702164fa433c87011432460a022c41f005a080c20f802d00820b7c248863f00821244022841f0026047c008800f0d361a64041817700be48441c0836f1f7a3b4c7e38f991f723f3c07b810b058601940eb84850052003c1468f0f1e0a0a2c7854041883e004c2e7869b0cea19c434c8040808b107c00985cf0d3619d433886990f3201062e18c62807b00f4009402d8026173c34d86750ce21a640be40138082102c02284331de60044214802d001e407406087450fce1a64009854d09c1004e20f8433208210a481b83a908161bfc38086f50d321bf482c848507f20fdc2ce84d51ef607b478b8345002612447df82e1010632bc4fc84e080270cbc00940458082004434d869920a63f3421080570bd1010634d8699008208a4008800f0dfe1a6c34c86fd00c201d403285ef203a3f4c7d9810100fa014481b851f110a09145b1804502ba05ac81683211ef501162ce848d001e40743a287470a6a1d4c96d80451fda3c7c16e85c102163f2482e80f520960b1c0e8941e80fb003c80e869b07c611d414b845b01aa3c7a03ac69b0d3217bc77940618d320b5a02bc40b0b3a003c8298eed202e40f4215803f020240d403e83a90e8a1f9c29a83f9090e41542d98fe7043e5822020c5ef20a500b60868ee3009a3b4a008c0610021004e45b88e0802300b400880130b9e1a6c33a86710d324d54631403d8d36068a009c011010200b4007869b083e3bb480b9035020201049c787470ea6004c7a592932992069c0a78fe702420a240cb8f75014a3c6c10d88671f59004e020840b0d361a64631859d02263dd40b480208023) (q (ReplayFast.packedGroup 6 0x56dc2488081011a014c04e85570aba136c114801900261b7c0e1886906ea073c0e2870517720b049db80c301a639040a086cf1c0236d46ff40d3957e2af42378aba8137026c01040c38fea36f204dc02f0a9a020487c855d0186026604d809916cd026e0e280d301360fba061c02f0a9a56dc248808100a602742ab855d09b600640e188690962073c0e280ed06aa2ee41608dcd07690236ace836f02163a6a040c053005e1534adb809d0aba136c114801901023c0c190808d018600846ff814102fa03c400986df0c1a0b9c2eb85db017a30dc5ff89cd187103c600986df17ae2f5430684bf12fd030e029801911f2030c11f80f1153a465c57140f180a60204017854d2b6e027447c808d1e06030c11f801900261ecc190855d0dbe37fc0a0864b0aa225fc63c40c380a600bc00c88f9011a1aac2a680811e060c84adb84910aba136c11486e3021a03c46de856d033608f452190df079617fc23993b702ea0bf408e8ce90186045208eca9d2b262af208ac0130dbe37fc49a8b3704322cfa086c02f011a020478183210aba136c11480210bb637fa078cac3199a30dc640962906ea3242046cb6d005d0206017854d2b6e136c3678efd0102023204ec36b19e502361148b6d02fa395a040c02f0a9a157436795b70922136c029842d0102096c04683e906ee36f2046c02f0d9e157400e8021287a05ba040c42d0d561b8c040832b041d00be843802f08560274adb8f5b06320dec843802f064202349f780530d560df400c86e300420bcc0408431081236bc83980650b0e0a741f796a6813b0274248908700a64fbc6798f5b06320dec0178321011a1aac39281990042124430e837b06fa173c371813b224a0fbc0b68114813b00bc2159086805f047484386ab0e4a1294254809d071a077c0178f42813b03c402993ef023a12a49a884a5045210540469087021a17ac04e8f42821b4fbc02980f1023a12a49a884a50452105404690870b9e006400986df0e4a0dd468c873d1bfa04340949586823b03c404690870b9e4fbc029801900261c940bb817f02f208a485c82f319720dd439e8415021a2ec40948697023905de7ad81770c3a0c84adb8053132603c404693ef00320084179837508120e2c6d79275026a20a41739111263a2ec20bbc0531326421c2e7801900261b7c67e958682971b7c5698c0682770fd448d89231186251204ec09d021a0fd2094c17f178a187c5e3410d821a3acc14592ae821b04342078eb305164ac2086d0d5051643ba078c971210d030e00c81e9250e0b046e3818e811b014c8438f5b049a05e411493ef05e6163c2c6872502fe50043718ee5080a1054061807d194e3de4190808c8187421c772805327de093417981790452163ca00872502fe101420a8dcd2b1a006435586e30e0e37e4295840902ca02349c3813a811b36bc31740538dc61c94078805301320784044405381e20234843810d1222030cadb81f10032102402985130a9625340b28673025224442e780130376052a094c08d018656dc0788f5b210e04344a681290a960c7c30c84a508f617aca88857525e9043606195b70a9614a4046908701e2185c2c7810d09523d34892410d818656dc371872501d605e404690870a523d6c2588321029e045401040c380a603c4046908700321b8c39281a3021a152c0bb817f02f2185c07585890b1e12447ad86ab0dc618f406f84b108f6030c02c831d0359052e0c7814a82ef03c4488894d00321aac37181a5270e05da0d2c0f1011a0434295891102ca068c02981ac821b068c046849127de1c942b087030e0e429c08684ab2249043604681a30e4a15848438f5b20ae03c40d2894d122249ec37185eb05b21b1c08641a5811a1c94248817f1b79068e046849101e21c942a9855921f237e4abe819982fe18f20bec199117904a6392831a80a703c400c86ab0dc6014c0be825102f2190a046c0f109b6190c2a695b7092204a4078855d0aae1b8c39280890376053c00c84db0a9a068cadb8491045207fc0d886cf03ce12c408b88fb011a0dd484a90e516e242d472b81a521f507fe1f181e78c32091c5b341bb86b639620d8c4db045206c456885db029e3c0c190855d05a106c60a780f109b615340d182290362423c8fc840f23fd06c608f8725003203c426d855d0aae2d9c3718089029e08a461589110a3e063c0f341a3ab6e42e47ac8fd91dfa16e4545894c825304a46de40f18346045c0d182d301e24fbc17c40f1834603c42a481bb2b6d03c60d880e701e20cfa0d8c4db05a612c40a682f8834706c415a81a303de56dc2488b51036206ac15a81a303de3e545b384b083df14ac1bc41a383620ad406f83750d5600640d141e78bb641f4597408d811a2ffa0a5c14f029636bc54a8a9115122b2454341b183622d440f0c10b0a9656dc248912483632d445b381c3036107460b780208387136c2a6810b1ca212c20d8cb511bf214a4295810b15fd06b66d7802083571c0c86b41a38dc6068a0d3c0130dca0382049cf39294608fc04941078032004a022c6dd0089003e00781068347003c11c41a1801e101a0c8c00f05ed05f6007823082f7003c7584177801e095a0bac00f174505b6007912082d3003cafe4163801e08420b0c00f127d057e007899c82bb003c50b414d801e254a09dc00f14e104ae0078a5e824b) (ReplayFast.packedGroup 6 0x1662154c18904b609ea153c74917510a8e373835b0c32062403ec07d201d091e08e819b048e0642150c17304f5043e0bb810f11b603b214ec60d021d0a460a784e323e10726883930304524c2a015d085045247b2007c17d026a143c74d820d06b2567401281c9021607a401586ef28d24fdc00e80bb07de12941699607001e3442015c1350e52083428783591d3600ac1998021013a050c0614109892a0a42015c3a500f20424157802a8537188408e429986aa06249d64229881e08a214bc3f304510a5627484c4852313a422a428d89d25032009c4ff002509ee280801284f3140c00942778a0a004a139c44d002509be227801284db148c00942638a4e004a0c4c18900250986260801284b7142c00942598c025d5a12bc6090fe509460a785be84931a4c41c42478d2a2e3a121c0b10caa198419d423d823a5bc404142398bb608a20c7cd030199057630c815c81033d940c7400b80160202048c00b012108c60058400845b002c1d9419d80160672113c00b07a9088e0058c6c843f002c4af421d80162e2a10dc00b15e9086600584ca8427002c87e42118016396a104c00b1fc1081e0059018840b002c56a420380163c520ffc00b1375079e005862883c3002cb7341df80165b0a0eac00b2211073e0058a3c8387002c51341bd801627c20ddc00b14ed06de0058e388363002c6c641ad801639c20d5c00b1a8906960058d728347002c6e9419b8016381a0ccc00b1975065e0058d268323002c708418f801636b20c5c00b1c3d05fe0058b3282f3002c5bd417780162d2a0bac00b1a1d05b60058c6082b7002c63a4151801633120a5c00b19cd05260058ca48283002c67b413b80162602094c00b1bc104760058e2e8233002c6d3411580163a0a087c00b192904360058d868207002c5b5410180162fda07bc00b175d03c60058c2c81db002c66840e98016312a069c00b190d03360058bc88193002c5ae40c380162f8a05cc00b181902a60058b94813b002c61e409980162e1a04bc00b2049024e39c888127921f1c049408d82864c72042c00b040e5b6c0404083801631c202ec00b0731012630a83db020500661a5947e802f25cc009400b8016020c6e08c730c022c32005c00b002e214461d400ba8e621cc348800b09a2251a005d47310e21b6c005962312165a32005c0190016060ca3988710d220172005c00b0ca218340248bbc80b7026458e400b801602a4438869100b601760f28b3080b7052405488710d22079461d4019815221c404b869103ca3192005c0a910de4cec43980970d6e1a4405c800b00b6017c02e8c29075a004c00c8c690d3e5314632405d86b6143c05488770e7e005c04b8619020231a4632908d2ead016e04b800b002e0dac634885118c9002e05c80a910e61a44005836b004a37046f3400b8172143c005835b0c2e060c02d824900ba0c1405980850312056c9d6855529d6072a042c0130016060c268808480bb002c1ad80b90a1e185c0808e230306016c11f80a910e21ef4439869104b21ce2005c00b0172030c65c805b011a016c11f8cb9015221c43de81b700ba006404e8be680bb02a4438801700b9023605c850f015221cc34880c903120232064c3550f463eda061c0b9094a002c54640b9815221c434881e518bd0276054886f267647d405488770e7e005c5e580e918e5026eb0387070356359c08794fc8133528c58f4097810602a44388dc107cd023694d8012811313f40094085810613a40c54069ab3a01cc6f682d307dd00e61e68228805300e4377835901120afc31180390dde0d6404482b729ce0a241c08ecf0f223b2403482c507260334a4d80850efa00a2044c6ef00720e241ac86e7011a359c044801f2bbd0236311832281131bc437786e71ace356c0e5403980721bc437286e708b2188c11340398f221bc437286e705120e4c1138391063e0c8406682a31d9e5094042949b0ef61b8c1c087e908fa00a2012c50f0e5208340128617017207540c18261023200e406496071b3e1edc04482a900e63b3c042836727d10226287802501721a0c30b8599030600e408c872904c20324b038359041a1e441c882b706ce09ec86281c8807300940c1850f03aa02e430b806d00723be402d90ea8073009428781d5017208340dd8623055200e2012c0252b3a12ac2518424807301cc1068d9f0f6e3b3ca258084804b143c1ac8d5100720234199850f06b2354401c808d0452009410687290642439c04486390bde06f41688021010230b445483ce811b143c0398791055e025a01cc0250a3e0094287820d06b230ac74c808d27de059474d94471fb2354411483e30a9a054401c8289032e0e0419992811cbe4c044758fee811b00941ac850f041a1ca40c881bd07c630ac74c8d51004218e42f7861b02ca4322040ce770042358c88481bf1ca5014e36d84f680774c0497e84eb24d500be01784db0452014c00c86ab0dc61534adb809d010230140a79447032e3f649c3837501ee0234065806519524dbc0a88319065200e472f90d91a761d5c01d408d805e15341b580190102511c9c38feb180a014cadb809d092218742ae84db0452004c046891519fa02642d5824d224e2d9c010851f2192176c0a58bc2813300bc2a695b7092236f2046c68b0dc654246de4081810200bc2a690f90aba026404d802f0a9a)))) (q (q (ReplayFast.packedGroup 6 0x3ce411f80a1014a20ec4278805010609c422083cb07a63e34073800a8143042406182ff012e1b84050820527a502860558109012e1b8469a8883106a5d6c04b80af0156042406182ff0dc234d444087c7107620149e98135014205cc71e40a18dc209ec21e946d014240ac0e240a58186042469a809701561c2c04180f1013a1b8444087c70e72203441d8805016a00e44d6899922e2272c79884652772558c0eb80fb0a26051c21e843f0a4212e441382770ea605cc1a080a4815702ac0b680830192002c8cc810901e2041c22086e11e120bc49e6861d020503263908109012e1b8c07580c9032e039498e40c98dc61c8407581070212020c04b80c9044634d4061856d0c2e1b8441d8f21100a16641e582708193041c22081090dc2025c30f8f8d109e24a441d80c90cb20612055c0ab0212025c06980d9033a4c7206cc0d30106383c08440d382ea042406986e11a6a51ba055c16d010602ac04180c3021209ac00782368157003c0838109012e034c0cc80d9294611043e087bb03b2213c9e681770bea0d64287820d0cd213cc0b980aa80f30d6412d807882130dd408041038e421acc38e81e709d9018601f814c80af4c2493684eb2609013603084ac805700ac8f540238b9e561a00bc15b002e002c04181d503c218843498289066e030c44088370e720bc42a2933b0fae4f24a6286610d4e0c4460081cf0e2a13dc1c3822109020ba402b40178186005c0bf808303c2027407a8697106e224c44088490e724f24430884b028a0ce47d4812702720c043358661047e01341e594c51d6e587c09481bb044607fc2e78f8d0b52189c1d5802281eb180404140e7a266088a072c19b028a05e2071c241018503661b5810708b6187434b83370106110430f822326461cf408482f3040e16f496a826b029103060818145021902ee2888097015f027412d86df017634d444093cd015e32b404140bb8a2203c2057c50f04b61444057818b0a2a0642057c60b015d02d601c9678815f34d4287825b0dbe1c0c0068707015e02d428a81a317de067c5ed40b584b61b7c381800d0e0e06ac0d8819f180102be36f86eb0f8a22043e380af0a2a068c09981cd02960a2c9af40af8356300407682e709ed00361af800d013a1a5436f805f28de02e2055c7b90a1e0834a549114813f1bdc00b808481035004024405f802e0332029c60b00a500360c480810dce096c006809f01b2038c07280e71d8a0aa40b08152801b005c1aa800d0d121a2c33e80c0801b01f41aa825b002e003415482790d1a4ed400b86e702c2017c289805d0dce058404080170b2a173c103821e801b01f405586e702c20d5412d80790102005c006801303e215540e587b9015e4eb4131830b01be09bc05d40af86aa3c1c9e38a22801b01f4055825b002e0d543468261275a4ed4b57845304fa41a49e38a0d0016072c006859881571b9c0b0835504b6020400b826d00260aa4344868d087a09cc2498497275a020c02e93b52d5e3c1c13481130396088c0ff80ab03e641e42ca81410252173c326408186aa058c03ec0ad002f0dd400b405783ae3fea00bc0830186020400b818902e6015c012807d1b7604a203ec0170312020425f81730246002c349838f00fa048c0058603002e062436f8e688103048c0058603002e062436f8057004a045460090391cd2064203ec191023a0a6c63e401780ae1b9c1aa80170c3201f200bc0170dbe015c012812300161a4c10980af03e602d40408f6517fd020602b81230426005c36f802500161a4c1e98080816b015c01280af004207cc0918213002e002c182834f04d2020c2b380b510aa216c42c880d0fbe201c07a8e9508be066a07ac0c302860e1c5ff40af80ae143c1aa81cb095e04d405780a10246084c00b800b060a0d3c04182690ace02d442a8859101a201c74a8463033502d62fb81fd053502be02b850f095e04d400b812300160874182834f010609a443580af10aa1a9c40688c7036d02be58c821c81570754041800b044607fc08d823116aa20f410e83ba802f015c28786e7016a005c15480130cfe1a340bd40378d4e03a200bc057004a3b141aa850f002e072c10580f4802f015c28780251d8a02bc00b826d01562b5a00bc0170026098401b40f584da2b5a05ac2a300af0d5407a818902d2186405a812b0e560e8c5ba805682d30d7c07a825b0e5602cc091800b043203d412d818902b60d5437381ad054a0d1c0e581e302d20aa4b01853882d3020c21e907904461ad40b4960308a506b60c4901081eb06b411e812b01ea1caa11ec15b035a048c00580830c4208f44e1818a847b020c091800b0ace1a4cb7981912de61b6c25f86a7047a224c429825f1c4e34820d6c16d0246002c12381ad02b61b6c34996bc835b091c0b9815b035a020a123c17302b6091cb98812a848f145c0cd952710462264041829b0e2906b622094812b0a06b207ac12b072e403a02bc511016a015c0c4900f06c2268c4fd80f504e60aa2091c12306ea0d7c041818300ba0d54123862106ea056a123c0c30c2e091c22086970dba4a6c44093c9109217d49a7866b04d20c4411f94d51941098e1aa93ad03e20bea091c37506be3b141aa86e70312096c15589d30e56098c1368555039602ac09142ab84b606241aa82a9002e004c04f8689078a185c01b8dcf181e) (q (ReplayFast.packedGroup 6 0xac0c6915900d22d243a18b4c807f3e2c256800708d200fc724828d0736015a034c093138d00a67c584ad000e11dc23c87d90216023c9b8848d26ee015c13d4025a5564aa411490d0800f0dac1af8006802f011c3128016800f00940f980030d2e01a400386db0042025c03889ad1aee00a405f8e131afd01c601281f3041a001c0348021012e1b6c0018697135a308c01487690109001e0108003000e36240a180451b49001e0058069004a07cc1ac80030d2e1c9c3708007010636c403882bd135a30ba003c00b0dc2573c2e780030d2e0244005800305fe1b8434b8727028601dcacd94a3000e01e49e4911e8107002c00182ff0e4e30dc04680772b36020a034c025041a000c61a8bef05fe01a45878ce31ce501a6012820d03e600840058003186a1a5c393814300ee01a4a51800700f24f242ff8946812f002c36d80030e4e050c03b8d83017a020e0038082812304b44d68cc700523822042c0030d2e0234aa68c3480db000c61b8bf12c523112034c003008e399461a4025801601b49f78069004a137a034c00b06b21c9c1d2806900da433203dc24d009e0244922406d80da002a034c00b0e4e0d641d282d30a2201a4ade807b03d2127a03dc00b06b21c9c1d282d30052404a034c00b00d2131a001c00b000601b69f784332b9d000e0058333001601b40a793ef09be003c03d91eb000638a203dc00b00da053c9f784df001e000c1f190b717be500c5eb8073852e47b2036c00b27de137c0018025013e4334039400380164fbc001806d09be0ccc034c00b0a220d64042806900f501b60058bd700062a740368bdb00522f8404b8c790132320c30f856b06d6322204cc2750015025e005806d17b62f5c001829f19fa2f8404c81e511265bc404b4099801601b4393800302562f84250809904ea33fa04cd11b0c420282014c00b0e4e00a40704003801602640018db100162a740368bdb1a7e34c45ac813f012f0dac6b240038016000c04c89cd17b9000e005809d014a02a404b8003049625045ed803f0156351c29f8c46815702ac0ca8d68812f02a404e80991a7e357c6b28d5517b6143404b40ab8a2a1aa414b961709ad0296005809d01324fbc698824b09bd02765ea800b27de029404e40a980164fbc052c02f09bd027634a8be517be2f5c5d8860d0db612ec416897f001e2f6a04cc099013a2c74005806d17b62a745eb813f01430dac5f2409f8666002a04ec00b01322d4c199800b1a562a740368bdb146a34cc1b58d591a71026611c809900a22f5204bc00b029e250486580968133002c9f784df001e2f848d388451022133c5ea4047808e2f6a04bc17d1685024e5d582a6812303e428b8ba4811f5c1c256405780ae00ea042cd510f21020e2ff807880ff1a5436d807f11024f4c99d8661298a3a7a03fc6011d3d01f661a8143008a317a03bc143051e05c2030c02706da31ba02ecbff025e0ab202bcc770452015a02ac23f0c02154201bd10125fe08a498340178d4e538c9f9400d90761ce4421880d01a1002e0618055002e0034060800b006d005e1af801680ab003407a82052639003634b801700aa1b8c04b872301c2020c0c78055001a025a01cc0392771015600b805500fa078400780f5013a085c074405581ea02740308100806f082407a822c802f030c005809d01ea015400b86950106079444980372989005e04186dd01ee023c3e280170232429406140178252005c0a0869528dd015602a809702b60174041405f8db61bac7b287c50fa21eaa02ecd3500ba015407a80f10c421b6c05d8f0926761f1c424805f15e2418481c8715087a198428982a10679017e02f810080c30234010405d8172030c34b80830c421b6c56940559a6a003407a805d00aa030a02ec083001a017405c815b019a1884121400d801a040202ec00b018501563708092801b027c006400b80ba01540308365020e002c0d88077036d018602e820500aa041c36f87210016008404b8061007a02a460080ed03be0a4a030c05d040a0154083800b004201840d8810700ef093c0544061821a2ffc4d9809880bb01540058021036e025c39086e301c2021402e40558016008402a806100fa017602e808d036101860108055028601841b2814f042a089c27091ca80c3002c0d8802100aa050c04b8e65011a077c030809080ab06dc005c0210d2e025c050800b00fe30d402a807d03063dcc086815117fe1b8430681fb1ac10156050807f09c208140a7821b00aa01dc8e5407f8042050c022808280170084005807f0c1206fa03fc0a109c2182403f8205029e086c98e91cb021a0d9410a407f8c12025c03e810d0dc24c745ab834d026a08fc07187c700fe0542050c097094a028408381e7012e1434390802109c6158428984a903de0294102814f23c6472c1b583750156057410181f519660692055c1070dbe043c30680bd0421029604b8721014214342b0852b00421b8c07080a5012e1c8437180e1010a041c36f80ab2c520a7410b40ab812e070c89140a5820e1b7c0108697001e050c0ce946f17fd028639086b3012e1b8c0f980a109c6029410680e11dea025c28687210c8a1c7408f81bd0276187432640a589c6025c286820505223bd4390921f03c64e4a050c4a5012f0dac07880a1015634d404b8819036d025e08486e11a6a025c39c93c90186) (ReplayFast.packedGroup 6 0x840b58167003a005402e80c2803b056488240098096048c00080fd0212027411a810f04ce556c0188035060e00240328111052a0a62000c033010a3e4c000801f003a10cc095401d8df21bec4ba801c803f03e4019401d8df2408a000c013029e02741288609003a470c00080bd023100760a7801d013a228c7168ed9005a3554076401d813a21fc043401b806610a404240178096022c65580df01ba007c00e8267025e350a009c013003600a4661801700fa07ec0638be100fa20cc72e8d2c80fb029c2b5862101b1005e0828519002e397457986011ea9005e06286011aaa2c5a009cbdb002601f4587401397b6006c00b803309be023c09586f70df218ec01b8117023e09fc03f859b0b2608fc009955925e2107c3258b5717de0dcc19793531a45004e344804b0662055c7c9801280ff10a4019401b80362bec5ed8c35008e0114737401b8052008402b81fb1986311c02b86250605005e00b8afd1c6634fc0a180451ce9005e03f80990a26005c58a8ea3010230dc00d8d64802f355400b407f820e00a428c8bdb186a2c24023807e802f30d400b8b08820f021401984330132041c98493150b3e18ec98b4107848a00ca04ccc471abe3a7404c8eaf162220cc72741058c761a5472e902e810f021c8e140158c46017400a401b80364f7a06bc24d01ae045495040c3813a030a074c14f013a05f4061c079238502ae02886090f85021626f80328087190c4a680431fb200aa026cbc505ce024201bc625047500ce01980e9026202ac08380c3010a025437b86f90df604149768f8b095a294c0269353006e4c3c23a802902363f7c15f41058262030c04a8104826304c498780e92e7d04c60748131188e00a428c8c5c826303a431d81308237049c28c811a82634c4c074836c825f0c1404f40fd86620c1407e412d97c237945fa405d8df21bec187400180020172017c0011941002e017800a8257239c00540db81b6002a043c001010d04a6000876a824f000475c401980020062091c0011cd504760008d28823700045e04119800207da08bc1db00150456000862e8227089400541118002386a087c001131504360008816821700040c3410980021902083c6d7001500560008014820b00047fb41039a9e002a080ce05001503fe0008a2e81fb000465140fb90ea002a07cc001196903de000882881eb000444d40f38002094a078ca43001503b600089dc81d33d6c00540e78ef2002a072c00119dd038ea13800a81b300046ed40d380025282068cf030015033600090488197000438b40c980024f62061cef70015030626d800a81771b4400540b98d96002a05ac725001502be362800a81571ab400540a98002301a053c00117fd02960008bfc81430004590409f80020dfa04ec0010429026e0008c0a813300046eb40978bc2002a04ac5e50015024e00082f281230004604408f8bce002a046c6cf0015021636a800a810700045da40818002376203cc0010a6d01de73c85171cd901c628d802880db002c0c080698d2e1b6cab282591875000e0018b2680b30c240008a9d1452300202bc001180101560008bce80971abc0054013802638c413c403f995222a400586c30b0e032a019ce7b001500965f28033028a0092019cc4d17ca00fc6348609006500fe59a8be5007e30bc0c18bcb0c1a00ca01fcbe50c1600ce0df802080532f940108c3f028600960228c72800f180461d40038002002c5ea869717fe053c0038c35042a0174010813d00063cbc8e191cb136e1b3c26f8c37184607ac02a8c3a800f0084000800b005e053c5ea869717fe009461f80070db6182c0254007800e308a012c00b17aa00bc01284a5184500960008bff0d2e182c61f86db0095001e000800b027a2ffc0fa87251bea2fac01e82f31a5247040e091e8800700043048bff03f21a4c797804b004100060058333000e05f4010836b000e09441af800100160d7c0018db100da182405e931d17d5003e30680bc8003000400593ef0aba001c4c640018016001c9f78025001e15342ab814f16da00a4015800127120742000c00b000e053c00793ef16da42145c190cf0002470c07f854d23e6075c29e83812362247c0e3820123421e4c3a980a708b64edc6158164805347cc7758fd923de00cc1e081930f520222012c00b095a009417184712e7a11d47c580070d5e573c01481dd128201644e0803f0b0e342c032873d00ae04c40c6403f800e3aac2bc818d050a00fa02cc00b000e12b40128471005207744a095cf0d5e119c23a82e31f1603cc247828326ee240c02bc00b0b9e0dac00380030d2e00fc2c785870466016448f8b49169a180452090b7168d00fe2e783cb06d6001c75585791e4e424c48f8233168a2cfc12b8b4c805310b4012c00b095a001c3938025022212d4079803f074a00a4ae7403f86ae0952014c00b1dd2044425a848b095a041432789031282186404d4025801612b4012890321a60d5c30c803f03ba0552012c00b005242dc1b5800700061c9c47d824d00ae009407c8ba5035e1b6c1848c3119d6025202bcba71c920132014c029091a434ca5b8e49174e023a014c00b0d5e002c01f80291f1612b41b580070e4e1b4c2f5861508f631ec21e848b022e443447d80810e7a03f402b85990d1208d49c493530025015e00580070e4e23ec1b58f791b9a))) (q (ReplayFast.packedGroup 6 0x50c0084007801200a40008019002e025c0c1817d029e001c04886250c76481a003c021001a005c0c18003029e05f4002823f0092000404b801d00320094300897d000e0c9c01e8405211647ec114812c804b005c0c180230005005e00085cf211a008c00b8c368047008400fc143003d00360048001012a023c84680610019005e00480290006033c61d40138db6259461b400d9bfa173c00480290db6561a003c60118bd00160048029000e00042e7800d023a37f40028c3a801b00a436d80070042003402a8083028618342a8400d8002001c0148021001a2ec44208bbc801b1a5436d85cf0c1a345a003c0070db6003a003c0010b9e001c5ea800900162f74124939b17be0254028400b805237f4000809717be18944858022800f003c00380210002173c846858112f630da003c70b0002023c04b80070016000c00c802102fa25c40a7822f211608a491e91fa8017000404b808f01f618ec0308ee10c863f52003c001011e01d4000801902fa01e40a7809d2395001636d862100d500060108001001a050c025800b0026039c0038005023a009405a80a71776005cb6d802a802f1a5c5f582ff067630ea003c04b002602d405d800b000200340a18135000e005c00140078096029c34b817d1846143c1ad860b005a017c0038bea802f1574a784013800200340a180a7008e07ec005869700261b6c0538041186d004e0098001001a050c053804703f6002c36d869702fa060c4d68c22802700040068143014e011c0fd800b0db61a5c3b48012801700340008143001500360048029001a01645ed400d801a002400b8028800b001447c40178db637f44a18054801b003c5eb8bd517c21a9ca6280011126202c006804b01ce00e45e9400d912602d40be881d101602dc0d3400180022f5400480290db600045eb84bb121625fa003c617016a012c05d86e706a6028a000c001001a029a000c001004e001c0188001004e001c0078009002e180473740178bfe1a9c0d9828f047e224c01980f1002d00ce01b8710806306fc621400180620004013800f0db600145de8b1b1a321d92018c001004e007c02285ff0c1a333c06d9629017d000605a80270002143c1ad80310c32048409b818313ee039c05580451b3500c60008027006258a40df913d0bfe036a018c02716b6007a000c027000201146244001816a009c00786db0d4e012c07380110a1a04940008e0d1bea18045fa401189a2007a000c14f024a432c02d8b1f0f7e07cc0088000804f009c0188bbb17d63a4cb804031800e30d4007804b0062009c0038c35001e012c073800318622fac287806f06b61a9ca5180e300221ec2013c007186a003c02580270062036c00140318bfe185c016c06d186d00ae0298c22804f04741c287d70faa1ef499d83130cc2531461d4025823a30dc29782390215001e007897d0d2e1b6c0fd8025000e20da012c8310a821464618401fa0da02f2000c1d30001007605c8000803702bc0004019811a000200bc6012145005602882568027029c08e82b8801f0024014400b987e0026005800f18be1804004400f8026180461d800f17c1004e6fe80210026003c0538c3b0dba3d7a009cdfd00422b747af8054801f008414781431d7e0036022809a801300845ed8c43037e30d2002c14f02fa0014010828901260b9c79f80030012003c58e40098c1a07d4b468d3c800b00840008005013a053c0be80a700aa0a2407a80a12396023400480572c2606e4409823f01ee1e3c0f581a90149002626f91ca800b029c02a800b0142009436d860d1c190006019800101a210cc000800b0109000600081030b9e00cc06080210052001400b85eb0f2200240be80fb0126004c0a18c39014e2eec08e86250019004e5ef805517621894173800d997a1932004c001006603040148005002e1e4408185eb00420024006803f288e101431d802703910036049803301824794122804d00e6049a004c7910002040c01980c1016a185c075814f048a00ac2c795371706028c033816e800b1b6c01080b502020014004800d186e2f74846964a801b040c2e78609001a01a45ea400d8c121b6c05a8101000a002408185cf0066030425d8051001a5a1cb3c8bd31ed203840af8bb1179a018c5f0400d8066030402880210206173c0a184cd101e204c42187c5036900266fe80330042040c2e780c1016a30c46228bd702861824028800d0b0a59e461281a71779001636d8021000600146228bd71a2a2ca2002c03302fa053c06081030086475c00186db1bfa00842e780b5097600143048051001a1d942668b25035e204c01e87c500b500160be80030db6008405a8b2f01522f741df8df50efe33ac01e8bf0800303a40008085012a04ac37d86f9000a002400a812901ca044406484b3003203bc0f681e91b52072c807925f04f604340094019812a04ac019809f019609948b64015806602142148001012a04ac07986fb0df21bdc00280090f22012c182837106e6127c06980ff26a6596c06680150d1215ccb0880ad011227fc0d0822b003200ec0108001012a001400490e9248a013c038857b00ed00560008033083e02549f4825c802701ec06b400996da00ca000c04b002615dc0008009002a2534abe8911191e5324346868701aa083a00ac0010012006c0428033002610cc0958e1907e2) (q (ReplayFast.packedGroup 2 0x1c0538bbb18721a9431280b0800f000c68c8022800b000400280090006001c0108ceb001a007c61b400d8a5e0144140400780521b6c010808f19d6001c4b2852e800f33ac0094003801200a4002823f0002007400d800d000e00440018c2306b6182c2568eff005a143c30b811301660a1c01740118042) (ReplayFast.packedGroup 1 0x3c000800317aa173c0028bdd000e025400a40078ba22f7a002c70b0db6002c001c001001200a40018005012e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37085 : (runProg 6 (evenMask 217) (s37085,get4 s37085 0) p37085).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h44 h46 h56 h64 h76 h84 h90 h91 h95 h104 h106 h107 h117 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s37085 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3670,Z6484,(R u1 Z4 1)⟩,⟨Z782,(R Z4519 u107 107),Z7160,Z782⟩,⟨(R Z1813 u107 107),(R (R (R Z5118 u20 20) u84 84) u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z5711 u106 106),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R Z166 u20 20),Z3873,Z6735,(R Z166 u20 20)⟩,⟨(R Z1072 u117 117),(R Z4734 u76 76),(R Z7445 u28 28),(R Z1072 u117 117)⟩,⟨(R u7 Z1992 7),(R Z5202 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),(R (R Z5813 u107 107) u117 117),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4091,(R (R Z6844 u28 28) u44 44),(R u7 Z340 7)⟩,⟨(R u57 Z1244 57),(R Z4876 u76 76),(R Z7745 u28 28),(R u57 Z1244 57)⟩,⟨Z2345,(R (R Z5336 u90 90) u117 117),Z2345,Z2345⟩,⟨(R u126 Z3206 126),Z6040,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z621,Z4248,(R Z6982 u28 28),Z621⟩,⟨Z1606,(R Z5015 u106 106),Z1606,Z1606⟩,⟨Z2582,(R Z5543 u106 106),Z2582,Z2582⟩,⟨Z3446,Z6240,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3738,(R Z6538 u28 28),(R u65 Z23 65)⟩,⟨(R u1 Z817 1),(R (R Z4576 u106 106) u117 117),Z7200,(R u1 Z817 1)⟩,⟨(R u104 Z1850 104),(R (R Z5137 u20 20) u84 84),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u56 Z2827 56),Z5737,(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨Z247,(R Z3975 u76 76),Z6757,Z247⟩,⟨Z1105,(R (R (R Z4755 u20 20) u76 76) u84 84),(R Z7512 u28 28),Z1105⟩,⟨(R u104 Z2058 104),Z5241,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u57 Z3020 57),Z5841,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4138 u20 20) u84 84),Z6881,(R u65 Z415 65)⟩,⟨(R u95 (R u91 Z1373 91) 95),(R (R Z4908 u20 20) u84 84),(R Z7828 u44 44),(R u95 (R u91 Z1373 91) 95)⟩,⟨Z2427,(R Z5366 u90 90),Z2427,Z2427⟩,⟨(R u126 Z3293 126),Z6095,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z673 u30 30),(R Z4284 u90 90),(R Z7043 u28 28),(R Z673 u30 30)⟩,⟨Z1650,Z5037,Z1650,Z1650⟩,⟨Z2620,Z5580,Z2620,Z2620⟩,⟨Z3503,Z6308,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3778,Z6646,(R u1 Z39 1)⟩,⟨Z882,(R Z4616 u107 107),(R Z7250 u28 28),Z882⟩,⟨Z1879,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1879,Z1879⟩,⟨(R Z2876 u120 120),(R Z5763 u106 106),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4007 u76 76),Z6786,(R u7 Z302 7)⟩,⟨Z1129,(R Z4776 u76 76),(R (R Z7593 u28 28) u44 44),Z1129⟩,⟨(R u121 Z2126 121),(R Z5271 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3102,(R Z5915 u28 28),Z3102,Z3102⟩⟩,⟨⟨Z454,(R (R Z4166 u20 20) u84 84),Z6900,Z454⟩,⟨(R Z1472 u30 30),(R Z4928 u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z5385 u90 90) u107 107),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3337,(R Z6130 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z695,(R Z4384 u106 106),Z7071,Z695⟩,⟨(R u65 Z1700 65),(R (R Z5066 u20 20) u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,(R Z5624 u107 107),Z2658,Z2658⟩,⟨Z3568,(R Z6364 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3827,Z6713,(R u65 Z71 65)⟩,⟨(R u91 Z954 91),Z4670,Z7299,(R u91 Z954 91)⟩,⟨(R (R Z1948 u40 40) u46 46),(R (R Z5176 u20 20) u84 84),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u57 Z2941 57),(R Z5789 u107 107),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4052 u20 20) u84 84),(R Z6814 u44 44),(R u71 Z322 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z4833 u76 76),(R Z7663 u44 44),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z5292,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z5992 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z519 u27 27),Z4199,(R Z6928 u44 44),(R Z519 u27 27)⟩,⟨(R u95 Z1581 95),Z4968,(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨Z2503,(R (R Z5404 u90 90) u117 117),Z2503,Z2503⟩,⟨Z3386,Z6184,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z736 71),(R Z4432 u106 106),Z7107,(R u71 Z736 71)⟩,⟨Z1757,(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),Z1757,Z1757⟩,⟨Z2694,Z5652,Z2694,Z2694⟩,⟨Z3620,Z6422,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3707,(R Z6494 u28 28),(R u1 Z10 1)⟩,⟨Z798,(R Z4539 u117 117),Z7170,Z798⟩,⟨(R Z1817 u107 107),(R (R Z5122 u20 20) u84 84),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z5716 u106 106),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3877,Z6741,(R (R Z191 u76 76) u84 84)⟩,⟨Z1076,(R (R Z4741 u76 76) u106 106),(R Z7451 u28 28),Z1076⟩,⟨(R u7 Z1997 7),(R Z5207 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),Z5821,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4115,Z6856,(R u71 Z363 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4883 u76 76),(R Z7751 u28 28),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u126 Z2382 126),(R Z5345 u90 90),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u126 Z3210 126),Z6052,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z635,(R Z4263 u90 90),(R Z6993 u28 28),Z635⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),(R Z5020 u106 106),(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨Z2590,(R Z5550 u106 106),Z2590,Z2590⟩,⟨Z3454,(R Z6256 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3753,(R (R Z6555 u28 28) u44 44),(R u65 Z27 65)⟩,⟨(R u1 Z827 1),(R Z4586 u106 106),Z7207,(R u1 Z827 1)⟩,⟨(R u104 Z1855 104),(R (R Z5142 u20 20) u84 84),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2836,Z5745,Z2836,Z2836⟩⟩,⟨⟨Z270,(R (R (R Z3980 u20 20) u76 76) u84 84),Z6762,Z270⟩,⟨Z1114,(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R Z7523 u28 28),Z1114⟩,⟨(R u104 Z2071 104),(R Z5249 u107 107),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z3032 57),(R Z5848 u117 117),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4147 u20 20) u84 84),Z6886,(R u65 Z424 65)⟩,⟨(R u95 (R u91 Z1378 91) 95),(R (R (R Z4912 u20 20) u84 84) u107 107),(R Z7850 u44 44),(R u95 (R u91 Z1378 91) 95)⟩,⟨Z2435,(R Z5372 u90 90),Z2435,Z2435⟩,⟨(R u126 Z3306 126),Z6107,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4294 u90 90),Z7050,(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R Z5047 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,(R Z5589 u107 107),Z2635,Z2635⟩,⟨Z3519,Z6328,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3784,Z6664,(R u1 Z43 1)⟩,⟨Z909,Z4623,(R Z7256 u28 28),Z909⟩,⟨Z1895,(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),Z1895,Z1895⟩,⟨(R u56 Z2885 56),(R (R Z5770 u106 106) u117 117),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4014 u76 76) u107 107),Z6791,(R u7 Z308 7)⟩,⟨(R u7 Z1141 7),(R Z4783 u76 76),(R Z7608 u44 44),(R u7 Z1141 7)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5277 u107 107),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3114,Z5960,Z3114,Z3114⟩⟩,⟨⟨Z462,(R (R Z4171 u20 20) u84 84),Z6905,Z462⟩,⟨(R u95 Z1485 95),(R Z4933 u117 117),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2481,(R Z5390 u90 90),Z2481,Z2481⟩,⟨Z3353,Z6148,Z3353,Z3353⟩⟩,⟨⟨Z701,Z4391,Z7076,Z701⟩,⟨Z1706,(R (R Z5071 u20 20) u84 84),Z1706,Z1706⟩,⟨Z2663,(R Z5628 u117 117),Z2663,Z2663⟩,⟨Z3591,Z6376,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3833,Z6717,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,Z4688,Z7337,Z1023⟩,⟨(R u104 Z1952 104),(R (R Z5182 u20 20) u84 84),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u57 Z2945 57),(R Z5794 u107 107),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4059 u90 90),(R Z6819 u28 28),(R u71 Z327 71)⟩,⟨(R u56 Z1202 56),(R Z4851 u76 76),(R Z7690 u28 28),(R u56 Z1202 56)⟩,⟨Z2295,Z5297,Z2295,Z2295⟩,⟨(R u62 Z3181 62),Z6004,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z548,(R Z4214 u106 106),Z6939,Z548⟩,⟨(R u95 (R u91 Z1585 91) 95),(R Z4975 u117 117),(R u95 (R u91 Z1585 91) 95),(R u95 (R u91 Z1585 91) 95)⟩,⟨(R u57 Z2518 57),(R Z5411 u90 90),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3415,(R Z6196 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z4439,(R Z7124 u44 44),(R u95 (R u71 Z745 71) 95)⟩,⟨(R Z1762 u106 106),(R (R Z5103 u20 20) u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z5664 u106 106),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3644,(R Z6436 u44 44),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3713,Z6508,(R u1 Z15 1)⟩,⟨(R Z805 u76 76),(R (R Z4554 u106 106) u107 107),Z7188,(R Z805 u76 76)⟩,⟨Z1828,(R (R Z5127 u20 20) u84 84),Z1828,Z1828⟩,⟨(R u62 Z2790 62),(R Z5723 u107 107),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3881,Z6748,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,(R Z4745 u76 76),Z7466,Z1088⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5229,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z5827,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4122 u20 20) u84 84),Z6863,(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z4889 u76 76),(R (R Z7764 u28 28) u44 44),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u126 Z2394 126),(R Z5351 u90 90),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R (R Z3233 u31 31) u64 64),Z6060,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z649,(R Z4271 u90 90),Z7016,Z649⟩,⟨(R u95 Z1637 95),(R Z5024 u107 107),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨Z2605,Z5560,Z2605,Z2605⟩,⟨Z3469,Z6271,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R Z6568 u28 28),(R u65 Z31 65)⟩,⟨(R u65 Z847 65),(R Z4591 u107 107),Z7219,(R u65 Z847 65)⟩,⟨Z1860,(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),Z1860,Z1860⟩,⟨Z2840,(R (R Z5754 u106 106) u107 107),Z2840,Z2840⟩⟩,⟨⟨Z291,(R (R Z3988 u76 76) u90 90),(R Z6769 u28 28),Z291⟩,⟨Z1119,(R (R (R Z4763 u20 20) u76 76) u84 84),(R Z7548 u44 44),Z1119⟩,⟨(R (R u104 Z2079 104) u120 120),(R Z5258 u106 106),(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨(R u121 Z3055 121),(R Z5858 u117 117),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4152 u20 20) u84 84) u106 106),Z6890,(R u65 Z431 65)⟩,⟨(R u91 Z1391 91),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2448 u107 107),(R (R Z5376 u90 90) u106 106),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3320,Z6112,Z3320,Z3320⟩⟩,⟨⟨Z683,(R Z4308 u90 90),(R Z7058 u28 28),Z683⟩,⟨(R u1 Z1675 1),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2645,(R Z5612 u106 106),Z2645,Z2645⟩,⟨Z3531,Z6340,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3801,(R Z6690 u44 44),(R u65 Z63 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4644,Z7270,(R (R Z914 u84 84) u90 90)⟩,⟨Z1919,(R (R Z5166 u20 20) u84 84),Z1919,Z1919⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R Z5775 u106 106) u117 117),(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4026 u76 76),(R Z6796 u28 28),(R u7 Z314 7)⟩,⟨(R u71 Z1161 71),(R (R Z4793 u76 76) u90 90),(R Z7628 u44 44),(R u71 Z1161 71)⟩,⟨Z2200,(R Z5283 u107 107),Z2200,Z2200⟩,⟨Z3118,Z5972,Z3118,Z3118⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z4176 u20 20) u84 84) u117 117),(R Z6913 u44 44),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u126 Z1530 126),(R Z4940 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u104 Z2488 104),(R Z5395 u90 90),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3372,Z6164,Z3372,Z3372⟩⟩,⟨⟨Z705,(R Z4407 u117 117),Z7081,Z705⟩,⟨Z1726,(R (R (R Z5076 u20 20) u84 84) u90 90),Z1726,Z1726⟩,⟨(R u56 Z2667 56),(R Z5634 u117 117),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3596,Z6392,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3859,(R Z6721 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,(R Z4718 u117 117),(R Z7379 u44 44),Z1044⟩,⟨(R u104 Z1961 104),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z2949 121),(R Z5800 u107 107),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4071,Z6826,(R u71 Z331 71)⟩,⟨(R Z1229 u84 84),(R (R Z4863 u76 76) u106 106),(R Z7696 u28 28),(R Z1229 u84 84)⟩,⟨(R Z2319 u46 46),(R Z5303 u117 117),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u126 Z3198 126),Z6020,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4220 u107 107),(R Z6955 u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u95 (R u91 Z1590 91) 95),Z4989,(R u95 (R u91 Z1590 91) 95),(R u95 (R u91 Z1590 91) 95)⟩,⟨(R u121 Z2542 121),Z5513,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3427,Z6208,Z3427,Z3427⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z4464,(R (R Z7133 u28 28) u44 44),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1771,(R (R Z5109 u20 20) u84 84),Z1771,Z1771⟩,⟨Z2729,(R (R Z5676 u107 107) u117 117),Z2729,Z2729⟩,⟨Z3651,Z6446,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R Z6519 u44 44),(R u65 Z19 65)⟩,⟨(R Z809 u76 76),(R Z4566 u106 106),Z7194,(R Z809 u76 76)⟩,⟨(R u104 Z1845 104),(R (R Z5131 u20 20) u84 84),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u126 Z2818 126),(R Z5728 u117 117),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3885,Z6752,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1100 u30 30),(R Z4750 u76 76),(R Z7491 u28 28),(R Z1100 u30 30)⟩,⟨(R u71 Z2021 71),Z5236,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z5834 u117 117),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z387,(R (R (R Z4127 u20 20) u84 84) u90 90),Z6868,Z387⟩,⟨(R u95 (R u91 Z1368 91) 95),(R (R Z4900 u76 76) u117 117),(R Z7768 u28 28),(R u95 (R u91 Z1368 91) 95)⟩,⟨Z2407,(R Z5362 u90 90),Z2407,Z2407⟩,⟨(R u95 Z3256 95),Z6080,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨Z653,(R (R Z4278 u90 90) u107 107),Z7039,Z653⟩,⟨Z1643,Z5029,Z1643,Z1643⟩,⟨Z2611,Z5565,Z2611,Z2611⟩,⟨Z3489,Z6294,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z35,Z3764,Z6628,Z35⟩,⟨(R u65 Z854 65),(R (R Z4606 u107 107) u117 117),(R Z7238 u28 28),(R u65 Z854 65)⟩,⟨Z1864,(R (R (R Z5152 u20 20) u84 84) u106 106),Z1864,Z1864⟩,⟨(R (R Z2872 u117 117) u120 120),(R (R Z5759 u106 106) u107 107),(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩⟩,⟨⟨Z295,(R Z3998 u76 76),Z6780,Z295⟩,⟨Z1125,(R (R Z4768 u76 76) u90 90),(R Z7578 u28 28),Z1125⟩,⟨Z2083,(R Z5264 u117 117),Z2083,Z2083⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z5865 u117 117),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z446,(R (R Z4162 u20 20) u84 84),Z6895,Z446⟩,⟨Z1464,Z4923,Z1464,Z1464⟩,⟨(R Z2452 u107 107),(R (R Z5381 u90 90) u106 106),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3325,Z6120,Z3325,Z3325⟩⟩,⟨⟨Z689,Z4371,Z7065,Z689⟩,⟨(R u65 Z1692 65),(R (R Z5062 u20 20) u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2651,(R Z5617 u107 107),Z2651,Z2651⟩,⟨Z3548,Z6354,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3808,Z6702,(R u65 Z67 65)⟩,⟨(R Z940 u20 20),(R Z4658 u117 117),(R Z7288 u44 44),(R Z940 u20 20)⟩,⟨(R Z1923 u117 117),(R (R Z5171 u20 20) u84 84),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2936 57),(R Z5782 u106 106),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4043 u76 76),Z6806,(R u71 Z318 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R (R Z4822 u76 76) u117 117),Z7641,(R u95 (R u71 Z1169 71) 95)⟩,⟨(R Z2212 u44 44),Z5287,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3124,Z5984,Z3124,Z3124⟩⟩,⟨⟨Z500,(R (R Z4186 u20 20) u84 84),(R Z6922 u28 28),Z500⟩,⟨(R u126 Z1542 126),(R Z4946 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u104 Z2495 104),(R (R Z5399 u90 90) u117 117),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3380,Z6175,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z716 7),Z4419,Z7092,(R u7 Z716 7)⟩,⟨Z1741,(R (R (R Z5080 u20 20) u84 84) u90 90),Z1741,Z1741⟩,⟨(R u56 Z2677 56),Z5642,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3616,Z6408,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3863,Z6729,(R Z162 u20 20)⟩,⟨Z1051,Z4730,Z7415,Z1051⟩,⟨(R u104 Z1966 104),(R (R Z5198 u90 90) u106 106),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2953 121),(R Z5806 u107 107),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4084 u106 106),Z6837,(R u7 Z335 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z4868 u76 76) u107 107),(R Z7728 u44 44),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2334,(R (R Z5331 u90 90) u107 107),Z2334,Z2334⟩,⟨(R u126 Z3202 126),Z6030,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z609,Z4231,(R Z6972 u28 28),Z609⟩,⟨(R u95 Z1595 95),(R Z5008 u117 117),(R u95 Z1595 95),(R u95 Z1595 95)⟩,⟨Z2573,(R Z5533 u107 107),Z2573,Z2573⟩,⟨Z3434,Z6224,Z3434,Z3434⟩⟩,⟨⟨Z774,Z4490,Z7150,Z774⟩,⟨Z1788,(R (R Z5114 u20 20) u84 84),Z1788,Z1788⟩,⟨Z2743,Z5696,Z2743,Z2743⟩,⟨Z3663,(R Z6456 u28 28),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3671,Z6486,(R u1 Z5 1)⟩,⟨Z783,Z4523,(R Z7167 u44 44),Z783⟩,⟨Z1814,(R (R Z5119 u20 20) u84 84),Z1814,Z1814⟩,⟨(R u62 Z2777 62),(R Z5712 u106 106),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3874,Z6737,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1073 u117 117),(R (R Z4735 u76 76) u90 90),(R Z7446 u28 28),(R Z1073 u117 117)⟩,⟨(R u7 Z1993 7),(R Z5203 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2958 121),(R Z5816 u107 107),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4092,(R Z6845 u28 28),(R u7 Z342 7)⟩,⟨(R u57 Z1245 57),(R Z4877 u76 76),(R Z7747 u28 28),(R u57 Z1245 57)⟩,⟨Z2346,(R (R Z5342 u90 90) u106 106),Z2346,Z2346⟩,⟨(R u126 Z3207 126),Z6044,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z628,(R Z4259 u90 90),Z6984,Z628⟩,⟨(R (R (R Z1627 u28 28) u30 30) u31 31),(R Z5016 u106 106),(R (R (R Z1627 u28 28) u30 30) u31 31),(R (R (R Z1627 u28 28) u30 30) u31 31)⟩,⟨Z2585,(R Z5545 u106 106),Z2585,Z2585⟩,⟨Z3447,Z6244,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3739,(R Z6544 u28 28),(R u65 Z24 65)⟩,⟨(R u1 Z821 1),(R Z4582 u106 106),Z7203,(R u1 Z821 1)⟩,⟨(R u104 Z1851 104),(R (R (R Z5138 u20 20) u84 84) u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u56 Z2828 56),(R Z5739 u117 117),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z267,(R Z3976 u76 76),Z6758,Z267⟩,⟨Z1108,(R (R (R Z4756 u20 20) u76 76) u84 84),Z7514,Z1108⟩,⟨(R u104 Z2061 104),(R Z5243 u117 117),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u57 Z3021 57),Z5842,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4140 u20 20) u84 84),Z6882,(R u65 Z418 65)⟩,⟨(R u95 (R u91 Z1374 91) 95),(R (R Z4909 u20 20) u84 84),(R Z7829 u44 44),(R u95 (R u91 Z1374 91) 95)⟩,⟨Z2429,(R Z5367 u90 90),Z2429,Z2429⟩,⟨(R u126 Z3294 126),Z6100,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4286 u90 90),Z7045,(R (R Z675 u30 30) u46 46)⟩,⟨Z1652,Z5040,Z1652,Z1652⟩,⟨Z2623,(R Z5582 u117 117),Z2623,Z2623⟩,⟨Z3505,(R Z6310 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3780,Z6650,(R u1 Z40 1)⟩,⟨(R Z885 u20 20),(R Z4618 u107 107),(R (R Z7253 u28 28) u44 44),(R Z885 u20 20)⟩,⟨Z1885,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1885,Z1885⟩,⟨(R Z2877 u117 117),(R (R Z5764 u106 106) u117 117),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4010 u76 76) u106 106),Z6787,(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),(R Z4778 u76 76),(R Z7594 u28 28),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),(R (R Z5273 u106 106) u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3105,Z5950,Z3105,Z3105⟩⟩,⟨⟨Z456,(R (R Z4167 u20 20) u84 84),Z6902,Z456⟩,⟨(R u95 Z1476 95),Z4929,(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z5386 u90 90) u107 107) u117 117),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3341,(R Z6131 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z696,(R Z4386 u107 107),(R Z7072 u28 28),Z696⟩,⟨(R u65 Z1701 65),(R (R Z5067 u20 20) u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2660,Z5625,Z2660,Z2660⟩,⟨Z3569,Z6370,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z88,Z3828,Z6714,Z88⟩,⟨(R u91 Z958 91),Z4671,Z7300,(R u91 Z958 91)⟩,⟨(R Z1949 u46 46),(R (R Z5178 u20 20) u84 84),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2942 57),(R Z5790 u107 107),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4055,Z6815,(R u71 Z324 71)⟩,⟨Z1182,(R Z4836 u76 76),(R Z7669 u44 44),Z1182⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z5293,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z5998,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u91 Z531 91),Z4203,Z6934,(R u91 Z531 91)⟩,⟨(R u95 Z1582 95),(R Z4970 u107 107),(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨Z2507,(R Z5406 u90 90),Z2507,Z2507⟩,⟨Z3388,Z6188,Z3388,Z3388⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z4434 u107 107),(R Z7114 u44 44),(R u95 (R u71 Z739 71) 95)⟩,⟨(R Z1759 u106 106),(R (R (R Z5086 u20 20) u84 84) u90 90),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2695,(R Z5659 u117 117),Z2695,Z2695⟩,⟨Z3633,Z6424,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3708,(R Z6495 u28 28),(R u1 Z12 1)⟩,⟨Z799,(R Z4540 u117 117),Z7173,Z799⟩,⟨Z1818,(R (R (R Z5123 u20 20) u84 84) u117 117),Z1818,Z1818⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z5717 u107 107),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3878,(R Z6744 u44 44),(R (R Z192 u76 76) u84 84)⟩,⟨Z1077,(R (R Z4742 u76 76) u107 107),(R Z7452 u28 28),Z1077⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5225 u106 106),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2962 121),Z5822,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4116,(R Z6859 u44 44),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u121 Z1279 121),(R Z4884 u76 76),(R Z7753 u28 28),(R u121 Z1279 121)⟩,⟨(R u126 Z2384 126),(R Z5346 u90 90),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3211,Z6054,Z3211,Z3211⟩⟩,⟨⟨Z644,(R Z4264 u90 90),(R Z6994 u28 28),Z644⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5021 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2598,(R (R Z5555 u107 107) u117 117),Z2598,Z2598⟩,⟨Z3455,Z6264,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,(R Z6560 u28 28),(R u65 Z28 65)⟩,⟨(R u65 Z840 65),(R Z4587 u106 106),(R Z7211 u44 44),(R u65 Z840 65)⟩,⟨(R u104 Z1856 104),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2837,(R Z5748 u117 117),Z2837,Z2837⟩⟩,⟨⟨Z287,(R Z3983 u76 76),Z6764,Z287⟩,⟨Z1115,(R (R (R Z4760 u20 20) u76 76) u84 84),(R Z7524 u28 28),Z1115⟩,⟨(R u104 Z2074 104),Z5253,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u121 Z3045 121),(R Z5849 u117 117),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4148 u20 20) u84 84),Z6887,(R u65 Z427 65)⟩,⟨(R u95 (R u91 Z1379 91) 95),(R (R Z4913 u20 20) u84 84),(R u95 (R u91 Z1379 91) 95),(R u95 (R u91 Z1379 91) 95)⟩,⟨Z2437,(R (R (R Z5373 u90 90) u106 106) u107 107),Z2437,Z2437⟩,⟨(R Z3315 u120 120),Z6108,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z679,(R (R Z4300 u90 90) u117 117),Z7051,Z679⟩,⟨(R u1 Z1666 1),Z5050,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2640,Z5597,Z2640,Z2640⟩,⟨Z3524,(R Z6333 u44 44),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3786,Z6666,(R u1 Z44 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4627,Z7265,(R (R Z911 u84 84) u90 90)⟩,⟨Z1897,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1897,Z1897⟩,⟨(R u56 Z2891 56),(R Z5772 u106 106),(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4019 u76 76),Z6793,(R u7 Z309 7)⟩,⟨(R u7 Z1145 7),(R (R Z4787 u76 76) u90 90),Z7609,(R u7 Z1145 7)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5278 u107 107),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3115,Z5962,Z3115,Z3115⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4172 u20 20) u84 84),Z6906,(R (R Z487 u76 76) u90 90)⟩,⟨(R u95 Z1487 95),Z4935,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u104 Z2482 104),(R Z5391 u90 90),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3355,(R Z6154 u44 44),Z3355,Z3355⟩⟩,⟨⟨Z702,Z4392,(R Z7078 u44 44),Z702⟩,⟨Z1712,(R (R Z5072 u20 20) u84 84),Z1712,Z1712⟩,⟨Z2664,Z5630,Z2664,Z2664⟩,⟨Z3593,Z6380,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3835,Z6718,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,Z4691,(R Z7354 u28 28),Z1032⟩,⟨(R u104 Z1953 104),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u57 Z2946 57),(R Z5795 u107 107),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4060 u90 90),Z6822,(R u71 Z328 71)⟩,⟨(R Z1203 u20 20),(R (R Z4860 u76 76) u106 106),(R Z7691 u28 28),(R Z1203 u20 20)⟩,⟨Z2310,(R Z5299 u117 117),Z2310,Z2310⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6008,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z551,(R Z4216 u106 106),Z6940,Z551⟩,⟨(R u95 (R u91 Z1586 91) 95),Z4977,(R u95 (R u91 Z1586 91) 95),(R u95 (R u91 Z1586 91) 95)⟩,⟨Z2530,(R (R Z5413 u90 90) u117 117),Z2530,Z2530⟩,⟨Z3422,Z6202,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z746 71),Z4447,(R Z7129 u28 28),(R u71 Z746 71)⟩,⟨(R Z1763 u106 106),(R (R (R Z5105 u20 20) u84 84) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z5666 u106 106),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3645,Z6440,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3715,Z6509,(R u1 Z16 1)⟩,⟨(R Z806 u76 76),(R (R Z4555 u106 106) u107 107),Z7189,(R Z806 u76 76)⟩,⟨Z1834,(R (R (R Z5128 u20 20) u84 84) u106 106),Z1834,Z1834⟩,⟨(R u62 Z2792 62),(R Z5724 u107 107),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3882,Z6749,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1092,(R Z4746 u76 76),(R Z7470 u44 44),Z1092⟩,⟨(R u71 Z2016 71),(R Z5231 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z5828 u117 117),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4123 u20 20) u84 84),(R Z6865 u44 44),(R u71 Z368 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z4890 u76 76) u117 117),(R (R Z7765 u28 28) u44 44),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2401,(R Z5355 u90 90),Z2401,Z2401⟩,⟨(R (R Z3234 u31 31) u64 64),(R Z6062 u28 28),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨Z650,(R (R Z4274 u90 90) u106 106),(R Z7018 u44 44),Z650⟩,⟨(R u95 Z1638 95),(R (R Z5025 u107 107) u117 117),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨Z2607,Z5561,Z2607,Z2607⟩,⟨Z3470,Z6272,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,Z6602,(R u65 Z32 65)⟩,⟨(R u65 Z849 65),(R Z4595 u107 107),(R Z7223 u44 44),(R u65 Z849 65)⟩,⟨(R u104 Z1861 104),(R (R (R Z5149 u20 20) u84 84) u106 106),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2842,(R (R Z5755 u106 106) u107 107),Z2842,Z2842⟩⟩,⟨⟨Z292,(R Z3994 u76 76),Z6772,Z292⟩,⟨Z1121,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R Z7568 u28 28),Z1121⟩,⟨(R (R u104 Z2080 104) u120 120),Z5261,(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z5859 u117 117),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z436,(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z6891 u28 28),Z436⟩,⟨(R u91 Z1427 91),(R (R Z4919 u20 20) u84 84),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2449 u107 107),(R (R Z5377 u90 90) u106 106),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3322,Z6114,Z3322,Z3322⟩⟩,⟨⟨Z684,(R Z4310 u90 90),Z7060,Z684⟩,⟨(R u1 Z1677 1),(R (R Z5059 u20 20) u84 84),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2646,(R (R Z5613 u106 106) u117 117),Z2646,Z2646⟩,⟨Z3534,Z6342,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3803,(R Z6694 u44 44),(R u65 Z64 65)⟩,⟨(R Z915 u90 90),Z4646,(R Z7274 u44 44),(R Z915 u90 90)⟩,⟨(R Z1920 u117 117),(R (R Z5167 u20 20) u84 84),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),(R Z5777 u106 106),(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4030 u76 76),Z6799,(R u7 Z315 7)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R (R Z4794 u76 76) u90 90),(R Z7633 u28 28),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2206,(R Z5284 u107 107),Z2206,Z2206⟩,⟨Z3119,Z5974,Z3119,Z3119⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4182 u20 20) u84 84),Z6914,(R (R Z491 u90 90) u106 106)⟩,⟨(R u126 Z1535 126),(R (R Z4942 u90 90) u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u104 Z2489 104),(R Z5396 u90 90),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3373,Z6168,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z707 7),(R Z4408 u117 117),Z7083,(R u7 Z707 7)⟩,⟨Z1729,(R (R (R Z5077 u20 20) u84 84) u90 90),Z1729,Z1729⟩,⟨Z2668,Z5636,Z2668,Z2668⟩,⟨Z3613,Z6394,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3860,Z6724,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,(R Z4719 u117 117),(R Z7401 u28 28),Z1046⟩,⟨(R u104 Z1962 104),(R (R (R Z5189 u20 20) u84 84) u117 117),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2950 121),(R Z5801 u107 107),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4079,Z6827,(R u71 Z332 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z4864 u76 76) u106 106) u117 117),(R Z7708 u44 44),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2320 u46 46),(R Z5308 u117 117),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u126 Z3199 126),Z6022,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z599,Z4226,Z6957,Z599⟩,⟨(R u95 (R u91 Z1591 91) 95),Z4994,(R u95 (R u91 Z1591 91) 95),(R u95 (R u91 Z1591 91) 95)⟩,⟨(R u121 Z2547 121),Z5519,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3428,Z6212,Z3428,Z3428⟩⟩,⟨⟨Z758,Z4467,(R Z7134 u28 28),Z758⟩,⟨Z1773,(R (R Z5110 u20 20) u84 84),Z1773,Z1773⟩,⟨Z2735,(R Z5678 u107 107),Z2735,Z2735⟩,⟨Z3653,Z6448,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,Z6524,(R u65 Z20 65)⟩,⟨(R Z810 u76 76),(R Z4567 u106 106),Z7195,(R Z810 u76 76)⟩,⟨Z1846,(R (R Z5132 u20 20) u84 84),Z1846,Z1846⟩,⟨(R (R Z2821 u117 117) u120 120),Z5730,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3886,Z6753,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1101 u30 30),(R (R (R Z4751 u20 20) u76 76) u84 84),(R Z7502 u28 28),(R Z1101 u30 30)⟩,⟨(R u71 Z2022 71),(R Z5237 u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z5837,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4128 u20 20) u84 84) u90 90),Z6871,(R u1 Z389 1)⟩,⟨(R u91 Z1369 91),(R (R Z4904 u20 20) u84 84),(R Z7799 u44 44),(R u91 Z1369 91)⟩,⟨Z2413,(R (R Z5363 u90 90) u106 106),Z2413,Z2413⟩,⟨(R u95 Z3257 95),(R Z6086 u44 44),(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨Z654,(R (R Z4279 u90 90) u107 107),Z7040,Z654⟩,⟨Z1644,Z5030,Z1644,Z1644⟩,⟨Z2612,(R Z5573 u117 117),Z2612,Z2612⟩,⟨Z3498,Z6296,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3773,Z6632,(R u1 Z36 1)⟩,⟨(R u65 Z856 65),(R (R Z4607 u107 107) u117 117),Z7240,(R u65 Z856 65)⟩,⟨Z1868,(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117),Z1868,Z1868⟩,⟨(R (R Z2873 u117 117) u120 120),(R (R Z5760 u106 106) u107 107),(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩⟩,⟨⟨Z296,(R Z3999 u76 76),Z6782,Z296⟩,⟨Z1126,(R Z4773 u76 76),(R Z7589 u28 28),Z1126⟩,⟨(R u57 Z2086 57),Z5266,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3093 u28 28) u64 64),Z5868,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z450,(R (R Z4163 u20 20) u84 84),(R Z6897 u44 44),Z450⟩,⟨(R (R Z1469 u30 30) u31 31),Z4925,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R Z2453 u107 107),(R (R Z5382 u90 90) u107 107),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3326,Z6124,Z3326,Z3326⟩⟩,⟨⟨Z690,Z4372,Z7067,Z690⟩,⟨(R u65 Z1694 65),(R (R (R Z5063 u20 20) u84 84) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2652,(R Z5618 u107 107),Z2652,Z2652⟩,⟨Z3563,Z6356,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3809,Z6708,(R u65 Z68 65)⟩,⟨(R (R Z941 u20 20) u27 27),(R Z4659 u117 117),Z7290,(R (R Z941 u20 20) u27 27)⟩,⟨Z1924,(R (R Z5172 u20 20) u84 84),Z1924,Z1924⟩,⟨(R u57 Z2938 57),(R (R Z5784 u106 106) u117 117),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4046 u76 76),(R Z6808 u28 28),(R u71 Z319 71)⟩,⟨(R u71 Z1171 71),(R (R Z4828 u76 76) u106 106),(R Z7644 u28 28),(R u71 Z1171 71)⟩,⟨Z2285,(R Z5288 u117 117),Z2285,Z2285⟩,⟨(R u62 (R u57 Z3125 57) 62),Z5988,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4188 u20 20) u84 84),Z6924,(R Z514 u27 27)⟩,⟨(R u126 Z1546 126),(R Z4947 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u104 Z2497 104),(R Z5401 u90 90),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3382,Z6176,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z720 7),Z4427,(R Z7097 u28 28),(R u7 Z720 7)⟩,⟨Z1744,(R (R (R Z5081 u20 20) u84 84) u90 90),Z1744,Z1744⟩,⟨(R u56 Z2678 56),(R Z5643 u117 117),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3617,(R Z6410 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z163,Z3864,Z6731,Z163⟩,⟨Z1054,Z4731,Z7416,Z1054⟩,⟨Z1975,(R (R Z5199 u90 90) u107 107),Z1975,Z1975⟩,⟨(R u121 Z2954 121),(R Z5809 u107 107),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4086 u107 107),(R Z6840 u28 28),(R u7 Z336 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z4869 u76 76) u107 107),(R Z7729 u44 44),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2336,(R Z5332 u90 90),Z2336,Z2336⟩,⟨(R u126 Z3203 126),Z6031,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z615,Z4232,Z6976,Z615⟩,⟨(R u95 (R u91 Z1597 91) 95),Z5010,(R u95 (R u91 Z1597 91) 95),(R u95 (R u91 Z1597 91) 95)⟩,⟨Z2576,Z5534,Z2576,Z2576⟩,⟨Z3441,Z6226,Z3441,Z3441⟩⟩,⟨⟨Z777,Z4506,(R Z7154 u44 44),Z777⟩,⟨Z1790,(R (R Z5115 u20 20) u84 84),Z1790,Z1790⟩,⟨Z2744,(R Z5704 u117 117),Z2744,Z2744⟩,⟨Z3665,Z6464,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3675,Z6492,(R u1 Z6 1)⟩,⟨Z787,Z4527,(R Z7168 u44 44),Z787⟩,⟨(R Z1815 u107 107),(R (R Z5120 u20 20) u84 84),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u62 Z2780 62),(R (R Z5713 u106 106) u117 117),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R Z189 u76 76),Z3875,(R Z6738 u28 28),(R Z189 u76 76)⟩,⟨(R Z1074 u117 117),(R Z4739 u76 76),(R (R Z7449 u28 28) u44 44),(R Z1074 u117 117)⟩,⟨(R u7 Z1995 7),(R (R Z5204 u90 90) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2959 121),Z5817,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4104,(R Z6846 u28 28),(R u71 Z361 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4879 u76 76) u117 117),(R Z7748 u28 28),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2347,(R (R Z5343 u90 90) u107 107),Z2347,Z2347⟩,⟨(R u126 Z3208 126),Z6046,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z631,(R Z4260 u90 90),(R Z6988 u44 44),Z631⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R Z5017 u106 106) u117 117),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2586,(R (R Z5547 u106 106) u117 117),Z2586,Z2586⟩,⟨Z3449,Z6248,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3741,(R Z6548 u28 28),(R u65 Z25 65)⟩,⟨(R u1 Z823 1),(R Z4583 u106 106),Z7204,(R u1 Z823 1)⟩,⟨Z1853,(R (R (R Z5139 u20 20) u84 84) u107 107),Z1853,Z1853⟩,⟨(R u56 Z2830 56),Z5741,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨Z268,(R (R (R Z3978 u20 20) u76 76) u84 84),(R Z6760 u44 44),Z268⟩,⟨Z1112,(R (R (R Z4757 u20 20) u76 76) u84 84),(R Z7518 u44 44),Z1112⟩,⟨(R u104 Z2067 104),Z5245,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u57 Z3029 57),(R Z5843 u117 117),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4142 u20 20) u84 84),Z6884,(R u65 Z421 65)⟩,⟨(R u91 Z1375 91),(R (R Z4910 u20 20) u84 84),Z7832,(R u91 Z1375 91)⟩,⟨Z2430,(R (R Z5369 u90 90) u117 117),Z2430,Z2430⟩,⟨(R u126 Z3302 126),Z6102,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4288 u90 90),Z7046,(R (R Z676 u30 30) u46 46)⟩,⟨Z1658,Z5041,Z1658,Z1658⟩,⟨Z2632,(R Z5583 u117 117),Z2632,Z2632⟩,⟨Z3506,(R Z6312 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3782,Z6652,(R u1 Z41 1)⟩,⟨(R Z887 u20 20),(R Z4619 u107 107),(R Z7254 u28 28),(R Z887 u20 20)⟩,⟨Z1893,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1893,Z1893⟩,⟨(R u56 Z2879 56),(R Z5766 u106 106),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4011 u76 76) u106 106),(R Z6789 u44 44),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),(R (R Z4780 u76 76) u117 117),(R Z7595 u28 28),(R u7 Z1135 7)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5275 u106 106),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3106,Z5956,Z3106,Z3106⟩⟩,⟨⟨Z459,(R (R Z4168 u20 20) u84 84),Z6903,Z459⟩,⟨Z1481,Z4931,Z1481,Z1481⟩,⟨(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R Z5388 u90 90) u107 107),(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z2479 u40 40) u44 44) u64 64)⟩,⟨Z3351,(R Z6132 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z699,(R Z4387 u107 107),Z7074,Z699⟩,⟨(R u65 Z1703 65),(R (R Z5068 u20 20) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2661,Z5626,Z2661,Z2661⟩,⟨Z3570,Z6372,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3829,Z6715,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z961 91),(R Z4678 u117 117),(R Z7303 u44 44),(R u91 Z961 91)⟩,⟨(R (R Z1950 u40 40) u46 46),(R (R (R Z5179 u20 20) u84 84) u117 117),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u57 Z2943 57),(R Z5791 u107 107),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4056,Z6817,(R u71 Z325 71)⟩,⟨(R u56 Z1191 56),(R Z4841 u76 76),Z7672,(R u56 Z1191 56)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z5294 u117 117),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6000,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4204,(R Z6936 u28 28),(R (R Z541 u76 76) u107 107)⟩,⟨(R u95 Z1583 95),Z4971,(R u95 Z1583 95),(R u95 Z1583 95)⟩,⟨(R u57 Z2509 57),(R Z5407 u90 90),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3390,Z6192,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z740 71),(R Z4435 u107 107),(R Z7118 u28 28),(R u71 Z740 71)⟩,⟨(R Z1760 u106 106),(R (R (R Z5087 u20 20) u84 84) u90 90),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2700,Z5661,Z2700,Z2700⟩,⟨Z3635,Z6428,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3710,(R Z6496 u28 28),(R u1 Z13 1)⟩,⟨Z800,Z4548,Z7180,Z800⟩,⟨Z1821,(R (R Z5125 u20 20) u84 84),Z1821,Z1821⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z5718 u107 107),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3879,Z6745,(R (R Z193 u76 76) u84 84)⟩,⟨Z1079,(R Z4743 u76 76),Z7461,Z1079⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5226 u107 107),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2963 121),(R Z5824 u117 117),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4119,Z6860,(R u71 Z365 71)⟩,⟨(R u121 Z1280 121),(R Z4887 u76 76),(R (R Z7755 u28 28) u44 44),(R u121 Z1280 121)⟩,⟨(R u126 Z2388 126),(R (R Z5348 u90 90) u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3228,Z6056,Z3228,Z3228⟩⟩,⟨⟨Z646,(R Z4266 u90 90),(R (R Z6997 u28 28) u44 44),Z646⟩,⟨(R u95 Z1633 95),(R Z5022 u107 107),(R u95 Z1633 95),(R u95 Z1633 95)⟩,⟨Z2599,(R Z5557 u107 107),Z2599,Z2599⟩,⟨Z3456,Z6268,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3757,(R Z6562 u28 28),(R u65 Z29 65)⟩,⟨(R u65 Z843 65),(R Z4588 u106 106),Z7212,(R u65 Z843 65)⟩,⟨(R u104 Z1857 104),(R (R Z5146 u20 20) u84 84),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2838,(R Z5749 u117 117),Z2838,Z2838⟩⟩,⟨⟨Z288,(R Z3984 u76 76),Z6766,Z288⟩,⟨Z1116,(R (R (R Z4761 u20 20) u76 76) u84 84),(R (R Z7527 u28 28) u44 44),Z1116⟩,⟨(R (R u104 Z2077 104) u120 120),(R Z5254 u117 117),(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,⟨(R u121 Z3046 121),Z5852,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4150 u20 20) u84 84) u106 106),Z6888,(R u65 Z428 65)⟩,⟨(R u91 Z1381 91),(R (R Z4914 u20 20) u84 84),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2441,(R (R Z5374 u90 90) u106 106),Z2441,Z2441⟩,⟨Z3318,Z6110,Z3318,Z3318⟩⟩,⟨⟨Z680,(R Z4306 u90 90),Z7053,Z680⟩,⟨(R u1 Z1669 1),(R Z5053 u117 117),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2643,Z5606,Z2643,Z2643⟩,⟨Z3527,(R Z6334 u44 44),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3795,Z6668,(R u1 Z45 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4635 u117 117),(R Z7268 u44 44),(R (R Z912 u84 84) u90 90)⟩,⟨Z1899,(R (R (R Z5164 u20 20) u84 84) u107 107),Z1899,Z1899⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),(R Z5773 u106 106),(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4020 u76 76),Z6794,(R u7 Z310 7)⟩,⟨(R u7 Z1148 7),(R (R Z4791 u76 76) u90 90),(R Z7614 u44 44),(R u7 Z1148 7)⟩,⟨(R Z2161 u46 46),(R Z5279 u107 107),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3116,Z5964,Z3116,Z3116⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R (R Z4174 u20 20) u84 84) u117 117),Z6909,(R (R Z488 u76 76) u106 106)⟩,⟨Z1490,Z4936,Z1490,Z1490⟩,⟨(R u104 Z2485 104),(R Z5392 u90 90),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3357,Z6160,Z3357,Z3357⟩⟩,⟨⟨Z703,Z4396,Z7079,Z703⟩,⟨Z1723,(R (R (R Z5074 u20 20) u84 84) u90 90),Z1723,Z1723⟩,⟨Z2665,Z5631,Z2665,Z2665⟩,⟨Z3594,(R Z6386 u44 44),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,Z6719,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1038,(R Z4715 u117 117),(R Z7355 u28 28),Z1038⟩,⟨(R u104 Z1954 104),(R (R Z5185 u20 20) u84 84),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z2947 57),(R Z5796 u107 107),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4067,Z6823,(R u71 Z329 71)⟩,⟨Z1210,(R (R Z4861 u76 76) u106 106),(R (R Z7693 u28 28) u44 44),Z1210⟩,⟨(R Z2316 u46 46),Z5301,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u126 Z3195 126),(R Z6014 u44 44),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z557,(R Z4218 u107 107),(R Z6942 u44 44),Z557⟩,⟨(R u95 Z1588 95),(R Z4982 u107 107),(R u95 Z1588 95),(R u95 Z1588 95)⟩,⟨(R u121 Z2535 121),(R (R Z5414 u90 90) u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3424,Z6204,Z3424,Z3424⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z4455 u117 117),(R Z7130 u28 28),(R u95 (R u71 Z748 71) 95)⟩,⟨(R Z1764 u106 106),(R (R Z5107 u20 20) u84 84),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z5670 u106 106),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3647,Z6442,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3716,Z6512,(R u1 Z17 1)⟩,⟨(R Z807 u76 76),(R Z4559 u106 106),Z7191,(R Z807 u76 76)⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R (R Z5129 u20 20) u84 84) u107 107),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u126 Z2815 126),Z5725,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3883,Z6750,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1095,(R (R Z4747 u76 76) u117 117),(R Z7483 u44 44),Z1095⟩,⟨(R u71 Z2018 71),Z5233,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z5831,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4124 u20 20) u84 84),Z6866,(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1312 u28 28),(R Z4893 u76 76),(R Z7766 u28 28),(R Z1312 u28 28)⟩,⟨Z2402,(R Z5357 u90 90),Z2402,Z2402⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z6064 u28 28),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨Z651,(R (R Z4275 u90 90) u106 106),Z7026,Z651⟩,⟨(R u95 Z1640 95),(R Z5027 u107 107),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨Z2608,(R Z5562 u117 117),Z2608,Z2608⟩,⟨Z3471,Z6284,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3762,(R Z6614 u44 44),(R u65 Z33 65)⟩,⟨(R u65 Z851 65),(R Z4596 u107 107),Z7224,(R u65 Z851 65)⟩,⟨(R u104 Z1862 104),(R (R (R Z5150 u20 20) u84 84) u106 106),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2868,(R (R Z5756 u106 106) u107 107),Z2868,Z2868⟩⟩,⟨⟨Z293,(R Z3995 u76 76),Z6773,Z293⟩,⟨Z1123,(R (R (R Z4766 u20 20) u76 76) u84 84),Z7571,Z1123⟩,⟨(R (R u104 Z2081 104) u120 120),Z5262,(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z5862,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z440,(R (R (R Z4156 u20 20) u84 84) u107 107),Z6893,Z440⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z4920 u20 20) u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2450 u107 107),(R (R (R Z5378 u90 90) u106 106) u117 117),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3323,Z6116,Z3323,Z3323⟩⟩,⟨⟨Z686,(R Z4311 u90 90),Z7061,Z686⟩,⟨(R u1 Z1678 1),(R (R Z5060 u20 20) u84 84),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2647,(R Z5615 u106 106),Z2647,Z2647⟩,⟨Z3545,Z6348,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3805,(R Z6698 u44 44),(R u65 Z65 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4647,Z7275,(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1921 u117 117),(R (R (R Z5168 u20 20) u84 84) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2933 57),(R Z5778 u106 106),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4034 u76 76) u117 117),(R Z6802 u44 44),(R u7 Z316 7)⟩,⟨(R u71 Z1165 71),(R (R Z4797 u76 76) u90 90),Z7637,(R u71 Z1165 71)⟩,⟨Z2207,Z5285,Z2207,Z2207⟩,⟨Z3120,Z5976,Z3120,Z3120⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R Z4183 u20 20) u84 84),Z6915,(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u126 Z1536 126),(R Z4944 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2490,(R Z5397 u90 90),Z2490,Z2490⟩,⟨Z3375,Z6172,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z710 7),Z4415,Z7084,(R u7 Z710 7)⟩,⟨Z1734,(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),Z1734,Z1734⟩,⟨(R u56 Z2671 56),Z5637,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3614,Z6400,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z141,Z3861,Z6725,Z141⟩,⟨Z1047,(R Z4720 u117 117),(R Z7407 u44 44),Z1047⟩,⟨(R u104 Z1963 104),(R (R Z5192 u20 20) u84 84),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2951 121),(R (R Z5803 u107 107) u117 117),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4082 u106 106),(R Z6829 u28 28),(R u71 Z333 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z4866 u76 76) u106 106),Z7709,(R (R Z1231 u84 84) u120 120)⟩,⟨Z2321,(R Z5309 u117 117),Z2321,Z2321⟩,⟨(R u126 Z3200 126),Z6024,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z602,Z4228,(R Z6961 u28 28),Z602⟩,⟨(R u95 (R u91 Z1592 91) 95),(R Z5003 u107 107),(R u95 (R u91 Z1592 91) 95),(R u95 (R u91 Z1592 91) 95)⟩,⟨(R u121 Z2548 121),Z5524,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3430,(R Z6218 u44 44),Z3430,Z3430⟩⟩,⟨⟨Z770,(R Z4474 u106 106),(R Z7148 u44 44),Z770⟩,⟨Z1779,(R (R (R Z5111 u20 20) u84 84) u117 117),Z1779,Z1779⟩,⟨Z2740,(R Z5683 u117 117),Z2740,Z2740⟩,⟨Z3656,Z6450,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,Z6526,(R u65 Z21 65)⟩,⟨Z811,(R Z4570 u106 106),(R Z7198 u44 44),Z811⟩,⟨Z1848,(R (R (R Z5134 u20 20) u84 84) u117 117),Z1848,Z1848⟩,⟨Z2825,(R Z5734 u117 117),Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3895 u76 76),(R Z6754 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1102 u30 30),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R Z7508 u44 44),(R Z1102 u30 30)⟩,⟨(R u71 Z2023 71),(R Z5238 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3018,Z5838,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4135 u20 20) u84 84),(R Z6878 u44 44),(R u1 Z392 1)⟩,⟨(R u91 Z1370 91),(R (R (R Z4905 u20 20) u84 84) u90 90),(R Z7819 u44 44),(R u91 Z1370 91)⟩,⟨Z2417,(R (R Z5364 u90 90) u107 107),Z2417,Z2417⟩,⟨Z3258,Z6092,Z3258,Z3258⟩⟩,⟨⟨Z657,(R (R Z4280 u90 90) u107 107),Z7041,Z657⟩,⟨Z1646,(R Z5032 u117 117),Z1646,Z1646⟩,⟨Z2613,Z5575,Z2613,Z2613⟩,⟨Z3500,Z6300,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3775,(R Z6638 u44 44),(R u1 Z37 1)⟩,⟨Z859,(R Z4613 u107 107),(R Z7244 u44 44),Z859⟩,⟨Z1871,(R (R (R Z5155 u20 20) u84 84) u106 106),Z1871,Z1871⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z5761 u106 106),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z297,(R Z4000 u76 76),(R Z6783 u28 28),Z297⟩,⟨Z1127,(R (R Z4774 u76 76) u106 106),(R Z7590 u28 28),Z1127⟩,⟨(R u57 Z2089 57),(R (R Z5268 u106 106) u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z5871 u117 117),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z452,(R (R Z4164 u20 20) u84 84),Z6898,Z452⟩,⟨(R (R Z1470 u30 30) u31 31),Z4926,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨Z2454,(R (R Z5383 u90 90) u107 107),Z2454,Z2454⟩,⟨Z3333,Z6126,Z3333,Z3333⟩⟩,⟨⟨Z692,Z4379,Z7069,Z692⟩,⟨(R u65 Z1695 65),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2655,(R (R Z5621 u107 107) u117 117),Z2655,Z2655⟩,⟨Z3564,Z6358,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,Z6710,(R u65 Z69 65)⟩,⟨(R (R Z942 u20 20) u27 27),Z4667,Z7295,(R (R Z942 u20 20) u27 27)⟩,⟨Z1931,(R (R Z5173 u20 20) u84 84),Z1931,Z1931⟩,⟨(R u57 Z2939 57),(R (R Z5785 u106 106) u117 117),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4048 u76 76),Z6810,(R u71 Z320 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R (R Z4829 u76 76) u107 107),(R Z7645 u28 28),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R (R Z2289 u106 106) u107 107),Z5290,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z5990 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z515,(R Z4191 u90 90),Z6925,Z515⟩,⟨(R Z1547 u90 90),(R Z4950 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u104 Z2498 104),(R Z5402 u90 90),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3384,Z6178,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z723 7),(R Z4430 u106 106),Z7100,(R u7 Z723 7)⟩,⟨Z1750,(R (R (R Z5082 u20 20) u84 84) u90 90),Z1750,Z1750⟩,⟨(R u56 Z2683 56),(R Z5648 u117 117),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3618,(R Z6412 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3866,Z6732,(R Z164 u20 20)⟩,⟨Z1060,Z4732,Z7436,Z1060⟩,⟨Z1977,(R Z5200 u90 90),Z1977,Z1977⟩,⟨(R u121 Z2955 121),(R Z5810 u107 107),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4087 u107 107),(R Z6841 u28 28),(R u7 Z337 7)⟩,⟨Z1235,(R (R Z4870 u76 76) u107 107),(R Z7742 u28 28),Z1235⟩,⟨Z2342,(R Z5334 u90 90),Z2342,Z2342⟩,⟨(R u126 Z3204 126),Z6032,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z618,Z4236,(R Z6978 u44 44),Z618⟩,⟨(R u95 (R u91 Z1598 91) 95),(R (R Z5012 u106 106) u107 107),(R u95 (R u91 Z1598 91) 95),(R u95 (R u91 Z1598 91) 95)⟩,⟨Z2579,(R Z5538 u117 117),Z2579,Z2579⟩,⟨Z3443,Z6232,Z3443,Z3443⟩⟩,⟨⟨Z779,(R Z4515 u106 106),Z7155,Z779⟩,⟨Z1791,(R (R Z5116 u20 20) u84 84),Z1791,Z1791⟩,⟨Z2745,Z5707,Z2745,Z2745⟩,⟨Z3666,Z6468,Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3677,(R Z6493 u28 28),(R u1 Z7 1)⟩,⟨Z788,Z4531,(R Z7169 u44 44),Z788⟩,⟨(R Z1816 u107 107),(R (R Z5121 u20 20) u84 84),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u62 Z2781 62),(R Z5715 u106 106),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z190 u84 84),Z3876,Z6740,(R Z190 u84 84)⟩,⟨(R Z1075 u117 117),(R Z4740 u76 76),(R Z7450 u28 28),(R Z1075 u117 117)⟩,⟨(R u7 Z1996 7),(R Z5206 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2960 121),(R Z5819 u117 117),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4107 u117 117),(R Z6847 u28 28),(R u71 Z362 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4882 u76 76),(R (R Z7750 u28 28) u44 44),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u126 Z2377 126),(R Z5344 u90 90),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3209 126),Z6048,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z632,(R Z4262 u90 90),Z6990,Z632⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z5019 u106 106),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2589,(R Z5549 u106 106),Z2589,Z2589⟩,⟨Z3451,Z6252,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3752,(R (R Z6554 u28 28) u44 44),(R u65 Z26 65)⟩,⟨(R u1 Z825 1),(R Z4584 u106 106),(R Z7205 u28 28),(R u1 Z825 1)⟩,⟨Z1854,(R (R Z5140 u20 20) u84 84),Z1854,Z1854⟩,⟨(R u56 Z2832 56),(R Z5743 u117 117),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z269,(R (R (R Z3979 u20 20) u76 76) u84 84),Z6761,Z269⟩,⟨Z1113,(R (R (R (R Z4758 u20 20) u76 76) u84 84) u106 106),Z7520,Z1113⟩,⟨(R u104 Z2069 104),Z5246,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u57 Z3030 57),Z5846,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4144 u20 20) u84 84),Z6885,(R u65 Z422 65)⟩,⟨(R u91 Z1376 91),(R (R (R Z4911 u20 20) u84 84) u106 106),(R Z7849 u44 44),(R u91 Z1376 91)⟩,⟨Z2431,(R Z5371 u90 90),Z2431,Z2431⟩,⟨(R u126 Z3303 126),Z6104,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4291 u90 90),(R Z7049 u44 44),(R (R Z677 u30 30) u46 46)⟩,⟨Z1659,(R Z5043 u117 117),Z1659,Z1659⟩,⟨Z2634,Z5586,Z2634,Z2634⟩,⟨Z3517,Z6324,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3783,(R Z6658 u44 44),(R u1 Z42 1)⟩,⟨Z897,Z4622,(R Z7255 u28 28),Z897⟩,⟨Z1894,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1894,Z1894⟩,⟨(R u56 Z2882 56),(R Z5767 u106 106),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4012 u76 76) u106 106),Z6790,(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),(R Z4782 u76 76),(R Z7596 u28 28),(R u7 Z1139 7)⟩,⟨Z2145,(R Z5276 u106 106),Z2145,Z2145⟩,⟨Z3107,Z5958,Z3107,Z3107⟩⟩,⟨⟨Z460,(R (R Z4170 u20 20) u84 84),Z6904,Z460⟩,⟨(R u95 Z1484 95),Z4932,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R Z5389 u90 90) u107 107),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3352,Z6138,Z3352,Z3352⟩⟩,⟨⟨Z700,(R Z4388 u107 107),Z7075,Z700⟩,⟨(R u65 Z1704 65),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2662,Z5627,Z2662,Z2662⟩,⟨Z3589,Z6374,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3830,Z6716,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z966 u84 84),(R Z4679 u117 117),(R Z7322 u28 28),(R Z966 u84 84)⟩,⟨(R u104 Z1951 104),(R (R Z5181 u20 20) u84 84),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z2944 57),(R (R Z5792 u107 107) u117 117),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4058 u90 90),Z6818,(R u71 Z326 71)⟩,⟨(R u56 Z1197 56),(R Z4843 u76 76),(R Z7689 u28 28),(R u56 Z1197 56)⟩,⟨(R (R Z2294 u76 76) u106 106),Z5296,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6002,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z547,Z4211,Z6938,Z547⟩,⟨(R u95 (R u91 Z1584 91) 95),Z4973,(R u95 (R u91 Z1584 91) 95),(R u95 (R u91 Z1584 91) 95)⟩,⟨(R u57 Z2512 57),(R (R Z5408 u90 90) u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3413,(R Z6194 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z742 71),(R Z4436 u107 107),Z7121,(R u71 Z742 71)⟩,⟨Z1761,(R (R Z5102 u20 20) u84 84),Z1761,Z1761⟩,⟨Z2706,(R (R Z5663 u106 106) u107 107),Z2706,Z2706⟩,⟨Z3642,(R Z6434 u44 44),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3712,Z6502,(R u1 Z14 1)⟩,⟨Z804,Z4551,Z7181,Z804⟩,⟨Z1822,(R (R Z5126 u20 20) u84 84),Z1822,Z1822⟩,⟨(R u62 Z2789 62),(R (R Z5721 u107 107) u117 117),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z194,Z3880,Z6746,Z194⟩,⟨Z1082,(R Z4744 u76 76),Z7465,Z1082⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5227,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2964 121),Z5826,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4121 u20 20) u84 84),Z6861,(R u71 Z366 71)⟩,⟨Z1296,(R Z4888 u76 76),(R (R Z7763 u28 28) u44 44),Z1296⟩,⟨(R u126 Z2390 126),(R Z5350 u90 90),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R Z3232 u64 64),Z6058,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z647,(R Z4267 u90 90),(R Z7000 u28 28),Z647⟩,⟨(R u95 Z1635 95),(R Z5023 u107 107),(R u95 Z1635 95),(R u95 Z1635 95)⟩,⟨Z2602,(R Z5558 u107 107),Z2602,Z2602⟩,⟨Z3458,Z6269,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3758,(R Z6565 u28 28),(R u65 Z30 65)⟩,⟨(R u65 Z845 65),(R Z4590 u107 107),(R Z7217 u28 28),(R u65 Z845 65)⟩,⟨Z1859,(R (R Z5147 u20 20) u84 84),Z1859,Z1859⟩,⟨Z2839,Z5752,Z2839,Z2839⟩⟩,⟨⟨Z290,(R (R Z3986 u76 76) u90 90),Z6767,Z290⟩,⟨Z1118,(R (R (R Z4762 u20 20) u76 76) u84 84),(R Z7542 u44 44),Z1118⟩,⟨(R u104 Z2078 104),Z5257,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z5856,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4151 u20 20) u84 84) u106 106),Z6889,(R u65 Z430 65)⟩,⟨(R u95 (R u91 Z1384 91) 95),(R (R Z4915 u20 20) u84 84),(R u95 (R u91 Z1384 91) 95),(R u95 (R u91 Z1384 91) 95)⟩,⟨Z2443,(R (R Z5375 u90 90) u106 106),Z2443,Z2443⟩,⟨Z3319,Z6111,Z3319,Z3319⟩⟩,⟨⟨Z681,(R Z4307 u90 90),Z7056,Z681⟩,⟨(R u1 Z1672 1),Z5056,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2644,(R Z5609 u106 106),Z2644,Z2644⟩,⟨Z3530,(R Z6336 u44 44),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3800,Z6672,(R u65 Z62 65)⟩,⟨(R Z913 u84 84),Z4643,Z7269,(R Z913 u84 84)⟩,⟨Z1902,(R (R Z5165 u20 20) u84 84),Z1902,Z1902⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z5774 u106 106),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4024 u76 76),Z6795,(R u7 Z311 7)⟩,⟨(R u71 Z1158 71),(R (R Z4792 u76 76) u90 90),(R Z7627 u44 44),(R u71 Z1158 71)⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R Z5281 u107 107) u117 117),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3117,Z5968,Z3117,Z3117⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z4175 u20 20) u84 84) u117 117),Z6911,(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1498,(R Z4939 u90 90),Z1498,Z1498⟩,⟨Z2487,(R (R Z5393 u90 90) u117 117),Z2487,Z2487⟩,⟨Z3359,Z6162,Z3359,Z3359⟩⟩,⟨⟨Z704,Z4399,Z7080,Z704⟩,⟨Z1724,(R (R (R Z5075 u20 20) u84 84) u90 90),Z1724,Z1724⟩,⟨Z2666,Z5633,Z2666,Z2666⟩,⟨Z3595,Z6390,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3858,Z6720,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1041,(R Z4716 u117 117),(R (R Z7358 u28 28) u44 44),Z1041⟩,⟨Z1957,(R (R Z5186 u20 20) u84 84),Z1957,Z1957⟩,⟨(R u57 Z2948 57),(R (R Z5798 u107 107) u117 117),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4068,(R Z6825 u44 44),(R u71 Z330 71)⟩,⟨Z1222,(R (R Z4862 u76 76) u106 106),(R Z7695 u28 28),Z1222⟩,⟨(R Z2318 u46 46),Z5302,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u126 Z3197 126),(R Z6016 u44 44),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4219 u107 107),(R Z6949 u28 28),(R (R Z569 u28 28) u44 44)⟩,⟨(R u95 Z1589 95),Z4986,(R u95 Z1589 95),(R u95 Z1589 95)⟩,⟨(R u121 Z2541 121),(R Z5417 u90 90),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3425,Z6206,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z749 71),Z4463,(R Z7131 u28 28),(R u71 Z749 71)⟩,⟨Z1770,(R (R Z5108 u20 20) u84 84),Z1770,Z1770⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z5671 u106 106),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3649,Z6444,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R Z6518 u44 44),(R u1 Z18 1)⟩,⟨Z808,(R Z4564 u106 106),(R Z7192 u28 28),Z808⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z5130 u20 20) u84 84),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u126 Z2816 126),Z5726,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3884,Z6751,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1098 u30 30),(R Z4749 u76 76),(R Z7484 u44 44),(R Z1098 u30 30)⟩,⟨(R u71 Z2019 71),Z5235,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z5833 u117 117),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R (R Z4126 u20 20) u84 84) u90 90),Z6867,(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z4894 u76 76) u117 117),(R Z7767 u28 28),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2404,(R (R Z5359 u90 90) u117 117),Z2404,Z2404⟩,⟨(R u95 Z3246 95),Z6076,(R u95 Z3246 95),(R u95 Z3246 95)⟩⟩,⟨⟨Z652,(R (R Z4276 u90 90) u106 106),Z7038,Z652⟩,⟨(R u95 Z1642 95),(R Z5028 u107 107),(R u95 Z1642 95),(R u95 Z1642 95)⟩,⟨Z2610,Z5564,Z2610,Z2610⟩,⟨Z3472,Z6292,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,Z6622,(R u65 Z34 65)⟩,⟨(R u65 Z853 65),(R Z4598 u107 107),Z7227,(R u65 Z853 65)⟩,⟨(R u104 Z1863 104),(R (R (R Z5151 u20 20) u84 84) u106 106),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2869,(R (R (R Z5757 u106 106) u107 107) u117 117),Z2869,Z2869⟩⟩,⟨⟨Z294,(R Z3996 u76 76),Z6778,Z294⟩,⟨Z1124,(R (R (R Z4767 u20 20) u76 76) u84 84),Z7577,Z1124⟩,⟨(R (R u104 Z2082 104) u120 120),Z5263,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨Z3071,(R Z5864 u117 117),Z3071,Z3071⟩⟩,⟨⟨Z443,(R (R Z4160 u20 20) u84 84),Z6894,Z443⟩,⟨Z1447,(R Z4921 u90 90),Z1447,Z1447⟩,⟨Z2451,(R (R Z5380 u90 90) u106 106),Z2451,Z2451⟩,⟨Z3324,Z6118,Z3324,Z3324⟩⟩,⟨⟨Z687,Z4370,(R Z7064 u44 44),Z687⟩,⟨(R u65 Z1689 65),(R (R Z5061 u20 20) u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,(R Z5616 u106 106),Z2649,Z2649⟩,⟨Z3546,Z6352,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3806,(R Z6700 u44 44),(R u65 Z66 65)⟩,⟨(R (R Z938 u20 20) u27 27),Z4652,(R Z7287 u44 44),(R (R Z938 u20 20) u27 27)⟩,⟨(R Z1922 u117 117),(R (R Z5170 u20 20) u84 84),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2935 57),(R (R Z5779 u106 106) u117 117),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4042 u76 76),Z6804,(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),(R (R Z4798 u76 76) u90 90),(R Z7639 u44 44),(R u71 Z1167 71)⟩,⟨(R Z2210 u44 44),Z5286,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3121,Z5980,Z3121,Z3121⟩⟩,⟨⟨Z493,(R (R Z4184 u20 20) u84 84),Z6920,Z493⟩,⟨(R u126 Z1541 126),(R Z4945 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u104 Z2491 104),(R Z5398 u90 90),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3378,Z6174,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z714 7),Z4416,(R Z7085 u28 28),(R u7 Z714 7)⟩,⟨Z1735,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z1735,Z1735⟩,⟨(R u56 Z2672 56),Z5638,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3615,Z6404,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z152,Z3862,(R Z6727 u44 44),Z152⟩,⟨Z1049,Z4729,(R Z7413 u28 28),Z1049⟩,⟨(R u104 Z1965 104),(R Z5197 u90 90),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z2952 121),(R Z5805 u107 107),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z334,(R Z4083 u106 106),(R Z6835 u44 44),Z334⟩,⟨(R Z1232 u120 120),(R (R Z4867 u76 76) u106 106),(R Z7714 u44 44),(R Z1232 u120 120)⟩,⟨Z2323,Z5312,Z2323,Z2323⟩,⟨(R u126 Z3201 126),Z6028,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z605,Z4230,Z6965,Z605⟩,⟨(R u95 Z1594 95),Z5006,(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨Z2560,(R Z5532 u106 106),Z2560,Z2560⟩,⟨Z3433,(R Z6220 u44 44),Z3433,Z3433⟩⟩,⟨⟨Z771,(R Z4478 u107 107),Z7149,Z771⟩,⟨Z1787,(R (R Z5113 u20 20) u84 84),Z1787,Z1787⟩,⟨Z2741,(R Z5694 u117 117),Z2741,Z2741⟩,⟨Z3661,Z6452,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,Z6532,(R u65 Z22 65)⟩,⟨(R u1 Z814 1),(R (R Z4575 u106 106) u117 117),Z7199,(R u1 Z814 1)⟩,⟨(R u104 Z1849 104),(R (R Z5136 u20 20) u84 84),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u56 Z2826 56),Z5736,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3974 u76 76),Z6756,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,(R (R (R Z4754 u20 20) u76 76) u84 84),Z7510,Z1103⟩,⟨(R u104 Z2057 104),Z5239,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u57 Z3019 57),(R Z5839 u117 117),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4136 u20 20) u84 84),(R Z6879 u44 44),(R u1 Z398 1)⟩,⟨(R u95 (R u91 Z1372 91) 95),(R (R Z4907 u20 20) u84 84),(R Z7827 u44 44),(R u95 (R u91 Z1372 91) 95)⟩,⟨Z2426,(R Z5365 u90 90),Z2426,Z2426⟩,⟨(R u126 Z3291 126),Z6094,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z663,(R Z4283 u90 90),Z7042,Z663⟩,⟨Z1649,Z5035,Z1649,Z1649⟩,⟨Z2619,(R Z5577 u117 117),Z2619,Z2619⟩,⟨Z3501,Z6304,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3776,Z6644,(R u1 Z38 1)⟩,⟨Z864,(R Z4614 u107 107),(R Z7249 u28 28),Z864⟩,⟨Z1874,(R (R (R Z5156 u20 20) u84 84) u106 106),Z1874,Z1874⟩,⟨(R (R Z2875 u117 117) u120 120),(R Z5762 u106 106),(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩⟩,⟨⟨Z298,(R Z4002 u76 76),Z6785,Z298⟩,⟨Z1128,(R (R Z4775 u76 76) u107 107),(R Z7591 u28 28),Z1128⟩,⟨(R u57 Z2095 57),(R Z5269 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z5886,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z453,(R (R Z4165 u20 20) u84 84),Z6899,Z453⟩,⟨(R (R Z1471 u30 30) u31 31),(R Z4927 u106 106),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R Z5384 u90 90) u107 107),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3335,Z6127,Z3335,Z3335⟩⟩,⟨⟨Z693,(R Z4383 u106 106),Z7070,Z693⟩,⟨(R u65 Z1698 65),(R (R Z5065 u20 20) u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2657,(R Z5623 u107 107),Z2657,Z2657⟩,⟨Z3566,Z6360,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3826,Z6712,(R u65 Z70 65)⟩,⟨(R Z943 u27 27),Z4668,(R Z7297 u28 28),(R Z943 u27 27)⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R (R Z5174 u20 20) u84 84) u117 117),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u57 Z2940 57),(R Z5788 u106 106),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4051 u20 20) u84 84),Z6812,(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),(R Z4830 u76 76),(R Z7651 u28 28),(R u71 Z1174 71)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z5291,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z5991 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4192 u90 90),Z6926,(R Z518 u27 27)⟩,⟨(R u95 (R u91 Z1580 91) 95),(R Z4951 u90 90),(R u95 (R u91 Z1580 91) 95),(R u95 (R u91 Z1580 91) 95)⟩,⟨(R u104 Z2500 104),(R Z5403 u90 90),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3385,Z6180,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z733 71),(R Z4431 u106 106),(R Z7103 u44 44),(R u71 Z733 71)⟩,⟨Z1754,(R (R (R Z5083 u20 20) u84 84) u90 90),Z1754,Z1754⟩,⟨(R Z2690 u20 20),(R Z5649 u117 117),(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3619,Z6420,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3868,Z6733,(R Z165 u20 20)⟩,⟨Z1070,(R (R (R Z4733 u20 20) u76 76) u84 84),(R Z7440 u44 44),Z1070⟩,⟨(R u7 Z1990 7),(R Z5201 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),(R (R Z5812 u107 107) u117 117),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4088 u107 107),(R Z6842 u28 28),(R u7 Z339 7)⟩,⟨(R u57 Z1242 57),(R (R Z4875 u76 76) u107 107),(R (R Z7744 u28 28) u44 44),(R u57 Z1242 57)⟩,⟨Z2344,(R Z5335 u90 90),Z2344,Z2344⟩,⟨(R u126 Z3205 126),Z6036,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z620,(R Z4240 u117 117),Z6980,Z620⟩,⟨(R u95 Z1603 95),(R Z5013 u106 106),(R u95 Z1603 95),(R u95 Z1603 95)⟩,⟨Z2581,(R (R Z5542 u106 106) u107 107),Z2581,Z2581⟩,⟨Z3445,Z6236,Z3445,Z3445⟩⟩,⟨⟨Z780,(R Z4518 u107 107),Z7156,Z780⟩,⟨Z1797,(R (R (R Z5117 u20 20) u84 84) u106 106),Z1797,Z1797⟩,⟨Z2772,(R Z5710 u106 106),Z2772,Z2772⟩,⟨Z3668,Z6472,Z3668,Z3668⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37085 ok37085)
