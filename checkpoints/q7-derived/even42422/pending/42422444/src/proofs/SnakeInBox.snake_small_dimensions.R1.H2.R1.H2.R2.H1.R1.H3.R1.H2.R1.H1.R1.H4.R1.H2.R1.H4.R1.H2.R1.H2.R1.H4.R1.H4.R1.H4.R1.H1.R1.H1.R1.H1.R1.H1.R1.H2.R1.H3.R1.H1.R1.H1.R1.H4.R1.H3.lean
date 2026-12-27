import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s30602 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424633) (lf 57349) (lf 57349)) (node (lf 11208532131) (lf 7527136358968959959068) (lf 11208532131) (lf 11208532131)) (node (lf 1017924579749298371) (lf 7674512144379207122956) (lf 1017924579749298371) (lf 1017924579749298371)) (lf 13355938164705535279146)) (node (node (lf 79174032212100) (lf 102263909990440) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941055131661) (lf 864785690750517292) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132727140427) (lf 6493992586751244533782) (lf 51132727140427) (lf 51132727140427)) (lf 16712130743)) (node (node (lf 5436219409) (lf 123151745466379) (lf 5436219409) (lf 5436219409)) (node (lf 97318457409680) (lf 8412634131997808754742) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232775721031) (lf 7305658340891777351716) (lf 52232775721031) (lf 52232775721031)) (lf 3162391)) (node (node (lf 18143888187405) (lf 105565599039546) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685107373) (lf 5460866824533992112136) (lf 12685107373) (lf 12685107373)) (node (lf 1859683) (lf 972886383511928902) (lf 1859683) (lf 1859683)) (lf 3473729))) (node (node (node (lf 1335429) (lf 3408255) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 94561490010152) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369609413) (lf 7305604284502109274124) (lf 15369609413) (lf 15369609413)) (lf 130307430383788)) (node (node (lf 81000834017453136398098442) (lf 1116987273641295883) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 103915728511141) (lf 8412580083304722071596) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306155323589) (lf 7305766419586253045782) (lf 130306155323589) (lf 130306155323589)) (lf 1121531562716496056)) (node (node (lf 3422740499) (lf 1117018059967332363) (lf 3422740499) (lf 3422740499)) (node (lf 1387172460461703204) (lf 8486421110491804434490) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 16711950553) (lf 1044957170347261988) (lf 16711950553) (lf 16711950553)) (lf 3522845)) (node (node (lf 1302559) (lf 125358016593996) (lf 1302559) (lf 1302559)) (node (lf 96111964126363120197550110) (lf 6051252706886319079432) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 107598678076771388835266596) (lf 7969885257028256448574) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375437))) (node (node (node (lf 2483101701) (lf 12482723851) (lf 2483101701) (lf 2483101701)) (node (lf 56628540203047) (lf 837769590141796392) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564335815) (lf 855785093665898508) (lf 14564335815) (lf 14564335815)) (lf 131407076245678)) (node (node (lf 385035) (lf 918834384642424843) (lf 385035) (lf 385035)) (node (lf 7449485359) (lf 1035927976698888244) (lf 7449485359) (lf 7449485359)) (node (lf 6375989319) (lf 891813891624452122) (lf 6375989319) (lf 6375989319)) (lf 3187075)) (node (node (lf 1237015) (lf 704552) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 112157300277324) (lf 105015642742935) (lf 105015642742935)) (node (lf 6376054815) (lf 1044939578295173158) (lf 6376054815) (lf 6376054815)) (lf 3195179)) (node (node (lf 12819095707) (lf 15435907174) (lf 12819095707) (lf 12819095707)) (node (lf 175926223028256) (lf 828759097586614280) (lf 175926223028256) (lf 175926223028256)) (lf 13208400242012121219110) (lf 3318163))) (node (node (node (lf 13221798021) (lf 16644137080) (lf 13221798021) (lf 13221798021)) (node (lf 1333091880732508196) (lf 1026926274868150312) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1044953874766020804) (lf 828747003763834900) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 1859763)) (node (node (lf 1433735) (lf 918839882200645643) (lf 1433735) (lf 1433735)) (node (lf 16040583343) (lf 1026943867054456884) (lf 16040583343) (lf 16040583343)) (node (lf 6510223437) (lf 7453250305681208459296) (lf 6510223437) (lf 6510223437)) (lf 3178765)) (node (node (lf 10404224882845128286218) (lf 12885426228) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 32439015923739) (lf 999876090942701580) (lf 32439015923739) (lf 32439015923739)) (node (lf 12986944727638820388896) (lf 999900284157935664) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3473717)) (node (node (lf 123705863954589) (lf 864776894657495068) (lf 123705863954589) (lf 123705863954589)) (node (lf 9445602264933595545776) (lf 8191291192222633558024) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 9076870068535266394278) (lf 3391851)))) (node (node (node (node (lf 548869) (lf 3539321) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 8412634117704157593628) (lf 11476983971) (lf 11476983971)) (node (lf 11953940561512599404548) (lf 8781316788803793485836) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 7315742821)) (node (node (lf 352267) (lf 112155286634507) (lf 352267) (lf 352267)) (node (lf 11068532859376786292772) (lf 94565113954348) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 51132727140421) (lf 8191102048734865047574) (lf 51132727140421) (lf 51132727140421)) (lf 1693419988264583256)) (node (node (lf 14026940557) (lf 136348502523990) (lf 14026940557) (lf 14026940557)) (node (lf 3691421747) (lf 8412724203990356328502) (lf 3691421747) (lf 3691421747)) (node (lf 47834326425623) (lf 7305703376888051138596) (lf 47834326425623) (lf 47834326425623)) (lf 3293463)) (node (node (lf 10478164982626875817996) (lf 125356808634426) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12684992669) (lf 6051207670890045292552) (lf 12684992669) (lf 12684992669)) (node (lf 6778806307) (lf 999910180299456586) (lf 6778806307) (lf 6778806307)) (lf 3227973))) (node (node (node (lf 1335431) (lf 1105931) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 94563771711528) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630279) (lf 7453205258689818394636) (lf 1630279) (lf 1630279)) (lf 7449960527)) (node (node (lf 95118293049477) (lf 9060401204) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915460010125) (lf 8412634126500250615852) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062963875027697860) (lf 8191246163922941165590) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 2105581)) (node (node (lf 12013707411) (lf 102265050841116) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 1026922976736215098) (lf 1499191) (lf 1499191)) (node (lf 14899822746) (lf 7969786164642314584102) (lf 14899822746) (lf 14899822746)) (lf 3277089)) (node (node (lf 6375612447) (lf 15033172054) (lf 6375612447) (lf 6375612447)) (node (lf 106115691372703) (lf 1044923083607244808) (lf 106115691372703) (lf 106115691372703)) (node (lf 130307497435301) (lf 1071984267414585406) (lf 130307497435301) (lf 130307497435301)) (lf 3178833))) (node (node (node (lf 4630618117) (lf 13690830859) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 1008906378532012072) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564253833) (lf 127555697999884) (lf 14564253833) (lf 14564253833)) (lf 202317522370608)) (node (node (lf 647199) (lf 1035927978913873974) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 918839882200645684) (lf 4228243495) (lf 4228243495)) (node (lf 14027448519) (lf 7674737332057157451802) (lf 14027448519) (lf 14027448519)) (lf 3260675)) (node (node (lf 10256777044238822162438) (lf 868392) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653869361651925142) (lf 9150593979034708475980) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123160269275294) (lf 1044953871946547238) (lf 123160269275294) (lf 123160269275294)) (lf 3375405)) (node (node (lf 14966841503) (lf 85765396955164) (lf 14966841503) (lf 14966841503)) (node (lf 106115691421857) (lf 8781442887394336833544) (lf 106115691421857) (lf 106115691421857)) (lf 135805726957799) (lf 3490145))) (node (node (node (lf 188423) (lf 864776894657298443) (lf 188423) (lf 188423)) (node (lf 58827831877675) (lf 1008918473160097832) (lf 58827831877675) (lf 58827831877675)) (node (lf 1044953874766020744) (lf 855785094202769428) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 958517)) (node (node (lf 1695919) (lf 1008911876090232843) (lf 1695919) (lf 1695919)) (node (lf 4362477615) (lf 125351439925300) (lf 4362477615) (lf 4362477615)) (node (lf 15101206735) (lf 882806692772347936) (lf 15101206735) (lf 15101206735)) (lf 3293453)) (node (node (lf 10671595675) (lf 15301640244) (lf 10671595675) (lf 10671595675)) (node (lf 1414162721943142426) (lf 999887086058979360) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 141302345490641) (lf 8781541988576371720240) (lf 141302345490641) (lf 141302345490641)) (lf 3391803)) (node (node (lf 123708011454621) (lf 1035913683047710748) (lf 123708011454621) (lf 123708011454621)) (node (lf 9445602263833815416992) (lf 5534689831825006821388) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 9076870067985174806694) (lf 3539307)))) (node (node (node (node (lf 548875) (lf 3391869) (lf 548875) (lf 548875)) (node (lf 15235113123) (lf 85769021210652) (lf 15235113123) (lf 15235113123)) (node (lf 13758931139) (lf 7674521151578461880332) (lf 13758931139) (lf 13758931139)) (lf 893005)) (node (node (lf 1400971) (lf 126453166161960) (lf 1400971) (lf 1400971)) (node (lf 97318390292645) (lf 8486322023603420708908) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132458639373) (lf 8781442895090918227990) (lf 51132458639373) (lf 51132458639373)) (lf 141303956300009)) (node (node (lf 11879587985) (lf 1026943869671735392) (lf 11879587985) (lf 11879587985)) (node (lf 3959840803) (lf 8486529194683838267446) (lf 3959840803) (lf 3959840803)) (node (lf 103367511432038389123694614) (lf 891813892295540772) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3244315)) (node (node (lf 86322065875085) (lf 112163071557696) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592315) (lf 7010438362724686807048) (lf 4362592315) (lf 4362592315)) (node (lf 15369789635) (lf 127557308973136) (lf 15369789635) (lf 15369789635)) (lf 3227975))) (node (node (node (lf 1597579) (lf 327691) (lf 1597579) (lf 1597579)) (node (lf 1026915284114751620) (lf 94565113888808) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027736550504854511622) (lf 7453232280287582666764) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 7449960551)) (node (node (lf 6346382602072256233604) (lf 123151745187851) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707655931444491223180) (lf 8486511174787770613804) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 1044953870872805398) (lf 1695823) (lf 1695823)) (lf 7449862207)) (node (node (lf 801725406134829203) (lf 126454307012636) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 101717107957927) (lf 918839884214009920) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321693) (lf 882806693175001126) (lf 6510321693) (lf 6510321693)) (lf 3162407)) (node (node (lf 4228112407) (lf 16643981398) (lf 4228112407) (lf 4228112407)) (node (lf 864796144299327662) (lf 7969732104954111623176) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1062975421309026468) (lf 1044953874094030918) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3359063))) (node (node (node (lf 10000343173) (lf 15033171979) (lf 10000343173) (lf 10000343173)) (node (lf 1035923583015338118) (lf 864793387331960872) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027366537) (lf 1044943974596919308) (lf 14027366537) (lf 14027366537)) (lf 958563)) (node (node (lf 1187975) (lf 864793387331960843) (lf 1187975) (lf 1187975)) (node (lf 11879702695) (lf 1035933474257109044) (lf 11879702695) (lf 11879702695)) (node (lf 14966972619) (lf 1044949473094664218) (lf 14966972619) (lf 14966972619)) (lf 3482023)) (node (node (lf 819742003734659206) (lf 105564659515436) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136902151184567) (lf 1117018059967332438) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690018337) (lf 999900283755282474) (lf 53332690018337) (lf 53332690018337)) (lf 3522861)) (node (node (lf 53328528777233) (lf 1008892084880736284) (lf 53328528777233) (lf 53328528777233)) (node (lf 141300197744817) (lf 972878683709308936) (lf 141300197744817) (lf 141300197744817)) (lf 135805324288167) (lf 3424613))) (node (node (node (lf 1237127) (lf 1026906483658555399) (lf 1237127) (lf 1237127)) (node (lf 90068884532267569981440010) (lf 125351037157416) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291179273090748661770) (lf 828747003898052630) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 8121147479)) (node (node (lf 2214731789) (lf 1116998268757737483) (lf 2214731789) (lf 2214731789)) (node (lf 4362477609) (lf 8412553067204515938358) (lf 4362477609) (lf 4362477609)) (node (lf 1008921229322190992) (lf 972878685319921696) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3244303)) (node (node (lf 102815008776339) (lf 102266795671606) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911211163) (lf 936853183950094398) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709622460577) (lf 972881985465417790) (lf 123709622460577) (lf 123709622460577)) (lf 3162431)) (node (node (lf 8265006124671624773776) (lf 8264961085922410414108) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5033746499) (lf 6124985642184786214924) (lf 5033746499) (lf 5033746499)) (lf 16712016101) (lf 3441009)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506557) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894275619) (lf 9150593952646429409308) (lf 55528894275619) (lf 55528894275619)) (node (lf 15369609413) (lf 6272586616372495335436) (lf 15369609413) (lf 15369609413)) (lf 7315497005)) (node (node (lf 42334217805837) (lf 94561490010119) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119232770189) (lf 8412553061706957799468) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114897932) (lf 972878684648833046) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 136904835801273)) (node (node (lf 1204243) (lf 1117015861950873696) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 8265006138411358617658) (lf 12282388627) (lf 12282388627)) (node (lf 189124053827673) (lf 127555698196516) (lf 189124053827673) (lf 189124053827673)) (lf 3375389)) (node (node (lf 846764701413228692) (lf 126456722931776) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 4228341815) (lf 7010456377123196321800) (lf 4228341815) (lf 4228341815)) (node (lf 1035953273856082082) (lf 1071975470918910040) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3162443))) (node (node (node (lf 7158066364012550996100) (lf 1105972) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 112155286732840) (lf 1368103) (lf 1368103)) (node (lf 14027382981) (lf 8191120057635816423436) (lf 14027382981) (lf 14027382981)) (lf 16040902830)) (node (node (lf 253969) (lf 7113965579) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 918834384642424884) (lf 1433647) (lf 1433647)) (node (lf 7449747535) (lf 828753601236353050) (lf 7449747535) (lf 7449747535)) (lf 17249018081)) (node (node (lf 1243022085866012676) (lf 12214255656) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 101717107859607) (lf 8486529200181396406336) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510338135) (lf 972878685722574886) (lf 6510338135) (lf 6510338135)) (lf 3309863)) (node (node (lf 10805829783) (lf 136354475212896) (lf 10805829783) (lf 10805829783)) (node (lf 860289795624386718) (lf 7969741112153366380552) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 56631493189671) (lf 1044957173300052048) (lf 56631493189671) (lf 56631493189671)) (lf 3277145))) (node (node (node (lf 11074117765) (lf 15435874315) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663461) (lf 102261695397928) (lf 26940786663461) (lf 26940786663461)) (node (lf 15638143185) (lf 1044946173620207628) (lf 15638143185) (lf 15638143185)) (lf 679987)) (node (node (lf 1302667) (lf 1035930177937129530) (lf 1302667) (lf 1302667)) (node (lf 12819226795) (lf 1035940071326974004) (lf 12819226795) (lf 12819226795)) (node (lf 16040845519) (lf 6494001599448057430048) (lf 16040845519) (lf 16040845519)) (lf 3227913)) (node (node (lf 819742003734659206) (lf 125355869110316) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16644571321) (lf 1035951066711900256) (lf 16644571321) (lf 16644571321)) (node (lf 53332555735073) (lf 891813893100847152) (lf 53332555735073) (lf 53332555735073)) (lf 3309873)) (node (node (lf 87046201075363972919820304) (lf 6715389547731715719196) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115288670369) (lf 7674737322161552801800) (lf 106115288670369) (lf 106115288670369)) (lf 127008828350631) (lf 3408231))) (node (node (node (lf 9740061023700435124228) (lf 94560953106443) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 783720904639398026) (lf 1035953265466703912) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13893198019) (lf 1044919786011836438) (lf 13893198019) (lf 13893198019)) (lf 974903)) (node (node (lf 3288473609) (lf 1026932874287022156) (lf 3288473609) (lf 3288473609)) (node (lf 106114751783085) (lf 8412580088802280210486) (lf 106114751783085) (lf 106114751783085)) (node (lf 1769620) (lf 8781587015776552484896) (lf 1769620) (lf 1769620)) (lf 3424531)) (node (node (lf 1286173) (lf 123157516910646) (lf 1286173) (lf 1286173)) (node (lf 855787295844155546) (lf 999910175803162698) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1013431976446263456) (lf 999906881764573252) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3326271)) (node (node (lf 2617548835) (lf 7084387479601361141788) (lf 2617548835) (lf 2617548835)) (node (lf 15235326147) (lf 7010429357724455305228) (lf 15235326147) (lf 15235326147)) (lf 61030076604459) (lf 3473779))))) (node (node (node (node (node (lf 90117) (lf 3449251) (lf 90117) (lf 90117)) (node (lf 11476967587) (lf 8265006121918684200988) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 7969660049559096819724) (lf 1613893) (lf 1613893)) (lf 13355929156955920744490)) (node (node (lf 1138699) (lf 105557411561483) (lf 1138699) (lf 1138699)) (node (lf 59926672416811) (lf 918828887084269612) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535388921869) (lf 828752501456273430) (lf 44535388921869) (lf 44535388921869)) (lf 16577781943)) (node (node (lf 9731940489) (lf 125351037157387) (lf 9731940489) (lf 9731940489)) (node (lf 105564995960976) (lf 8486421108292781178934) (lf 105564995960976) (lf 105564995960976)) (node (lf 52232775720983) (lf 7969741127546529169444) (lf 52232775720983) (lf 52232775720983)) (lf 3211543)) (node (node (lf 51129505521685) (lf 112162668904506) (lf 51129505521685) (lf 51129505521685)) (node (lf 12685107357) (lf 7453115184498247565320) (lf 12685107357) (lf 12685107357)) (node (lf 6913040483) (lf 999907981276201030) (lf 6913040483) (lf 6913040483)) (lf 3522881))) (node (node (node (lf 1597573) (lf 3441023) (lf 1597573) (lf 1597573)) (node (lf 55528894275589) (lf 819749693805658152) (lf 55528894275589) (lf 55528894275589)) (node (lf 13758931077) (lf 7453178237092054122508) (lf 13758931077) (lf 13758931077)) (lf 1957999)) (node (node (lf 95118293082253) (lf 100064618266676) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390243469) (lf 8486367059599694495788) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 7969849206241004863510) (lf 114912724033677) (lf 114912724033677)) (lf 1153058409375531192)) (node (node (lf 82814444134824463330082835) (lf 136347495776267) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1387172460461703188) (lf 918836585679126586) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14966939803) (lf 828755801064947750) (lf 14966939803) (lf 14966939803)) (lf 3178785)) (node (node (lf 2214846491) (lf 126457528238156) (lf 2214846491) (lf 2214846491)) (node (lf 106115691405495) (lf 6125039683181291503624) (lf 106115691405495) (lf 106115691405495)) (node (lf 13134604257418382180388) (lf 8191246185913173721150) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3391821))) (node (node (node (lf 4630585349) (lf 12886007872) (lf 4630585349) (lf 4630585349)) (node (lf 88858040197222780681601030) (lf 864791188308672552) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638077639) (lf 891813890684928012) (lf 15638077639) (lf 15638077639)) (lf 7449976913)) (node (node (lf 647179) (lf 100064618528822) (lf 647179) (lf 647179)) (node (lf 3154468903) (lf 864793387331960884) (lf 3154468903) (lf 3154468903)) (node (lf 7449731143) (lf 936849887898239002) (lf 7449731143) (lf 7449731143)) (lf 3195139)) (node (node (lf 47830836371475) (lf 15033172008) (lf 47830836371475) (lf 47830836371475)) (node (lf 135801968320663) (lf 8412724216084984234060) (lf 135801968320663) (lf 135801968320663)) (node (lf 12913153249393488019486) (lf 8191246172719034187814) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3244331)) (node (node (lf 14966579355) (lf 136354877866086) (lf 14966579355) (lf 14966579355)) (node (lf 175926222913568) (lf 7305703361494888349704) (lf 175926222913568) (lf 175926222913568)) (lf 131407277777123) (lf 3342687))) (node (node (node (lf 7231862348606289805445) (lf 85764591550475) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1333088032240467976) (lf 1035933474257109032) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 972891882010476680) (lf 828750302298767380) (lf 972891882010476680) (lf 972891882010476680)) (lf 16510632114)) (node (node (lf 1695879) (lf 105562176667712) (lf 1695879) (lf 1695879)) (node (lf 1450033) (lf 1035951066443415604) (lf 1450033) (lf 1450033)) (node (lf 5436448785) (lf 828759099197227040) (lf 5436448785) (lf 5436448785)) (lf 3195149)) (node (node (lf 10404224882845061103626) (lf 13690830900) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1414164371814629418) (lf 936831193717538838) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123710025179345) (lf 127555698294832) (lf 123710025179345) (lf 123710025179345)) (lf 3522869)) (node (node (lf 123708011454623) (lf 918820090991247388) (lf 123708011454623) (lf 123708011454623)) (node (lf 9445602264933595545760) (lf 8191327221019652587528) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 8781695141208057757862) (lf 3441003)))) (node (node (node (node (lf 286727) (lf 3187075) (lf 286727) (lf 286727)) (node (lf 12013854883) (lf 918820093004709916) (lf 12013854883) (lf 12013854883)) (node (lf 1459221259480481796) (lf 6272568601973985820684) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 7315742797)) (node (node (lf 614411) (lf 9060401192) (lf 614411) (lf 614411)) (node (lf 11068532859376786292748) (lf 7527091331768779194412) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 59928820162629) (lf 1044926383081701398) (lf 59928820162629) (lf 59928820162629)) (lf 206716307161204)) (node (node (lf 10805715081) (lf 136347495612427) (lf 10805715081) (lf 10805715081)) (node (lf 3959857203) (lf 8486511180285328752694) (lf 3959857203) (lf 3959857203)) (node (lf 65427317907527) (lf 7969786163542802956324) (lf 65427317907527) (lf 65427317907527)) (lf 3326231)) (node (node (lf 10478164980977407000588) (lf 126456320278586) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564735) (lf 6124994647185017716744) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 1071967774337515594) (lf 7181492323) (lf 7181492323)) (lf 3342661))) (node (node (node (lf 1597575) (lf 9060024331) (lf 1597575) (lf 1597575)) (node (lf 125905692565637) (lf 1008900880973791272) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027664488512300269574) (lf 7453223273088327909388) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 909415)) (node (node (lf 112710479093893) (lf 5771788299) (lf 112710479093893) (lf 112710479093893)) (node (lf 130303739076749) (lf 8486421102795223040044) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062963875027697804) (lf 1044943975268007958) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 2105533)) (node (node (lf 10403111059) (lf 105563585773596) (lf 10403111059) (lf 10403111059)) (node (lf 34638307581975) (lf 8265060184905422045248) (lf 34638307581975) (lf 34638307581975)) (node (lf 1654938) (lf 1044931881713664038) (lf 1654938) (lf 1654938)) (lf 3326241)) (node (node (lf 2080595991) (lf 15301640278) (lf 2080595991) (lf 2080595991)) (node (lf 105015911309487) (lf 6493992579054663139336) (lf 105015911309487) (lf 105015911309487)) (node (lf 1062977070778040516) (lf 7674737355146901635140) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3211601))) (node (node (node (lf 4630683653) (lf 1106006) (lf 4630683653) (lf 4630683653)) (node (lf 127005338427555) (lf 1026920777309929512) (lf 127005338427555) (lf 127005338427555)) (node (lf 15637995657) (lf 7453340366678639755276) (lf 15637995657) (lf 15637995657)) (lf 202317522141232)) (node (node (lf 647215) (lf 100064618692662) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 105558888153140) (lf 7449468967) (lf 7449468967)) (node (lf 14966989007) (lf 8191246166121964421146) (lf 14966989007) (lf 14966989007)) (lf 3318163)) (node (node (lf 10256777044239291965446) (lf 16643981352) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076626847213796245654) (lf 8486529206778466173004) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843297) (lf 1044957170481479718) (lf 1843297) (lf 1843297)) (lf 3391789)) (node (node (lf 1318945) (lf 819740897712603164) (lf 1318945) (lf 1318945)) (node (lf 106115691389105) (lf 855785093397463048) (lf 106115691389105) (lf 106115691389105)) (lf 131407277777095) (lf 3514795))) (node (node (node (lf 319495) (lf 918820090991050763) (lf 319495) (lf 319495)) (node (lf 90067113590792198824411146) (lf 1026932871938015272) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1044953874766004360) (lf 936849887495585812) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 2023543)) (node (node (lf 7600842271574581133446) (lf 1026926274868150279) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35737416605737) (lf 7527109351664846848054) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101206733) (lf 891813892027105312) (lf 15101206733) (lf 15101206733)) (lf 3326221)) (node (node (lf 102814874558611) (lf 15435874356) (lf 102814874558611) (lf 102814874558611)) (node (lf 105016045559979) (lf 101166210785318) (lf 105016045559979) (lf 105016045559979)) (node (lf 123710025113761) (lf 8781623053369664536624) (lf 123710025113761) (lf 123710025113761)) (lf 3440955)) (node (node (lf 864779649745649808) (lf 6863008536317934354460) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1597507) (lf 5682263784414951669772) (lf 1597507) (lf 1597507)) (lf 136904835916005) (lf 3285391)))) (node (node (node (node (lf 286739) (lf 3416479) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 8412724189696705167388) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311491) (lf 1044917586317459468) (lf 125907840311491) (lf 125907840311491)) (lf 892973)) (node (node (lf 1663115) (lf 7113867275) (lf 1663115) (lf 1663115)) (node (lf 103915728511147) (lf 819749697295401004) (lf 103915728511147) (lf 103915728511147)) (node (lf 100344827939109294114947140) (lf 855785094336987158) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 136905775456441)) (node (node (lf 14027071633) (lf 1035951068658057312) (lf 14027071633) (lf 14027071633)) (node (lf 3959840787) (lf 1026920777712959542) (lf 3959840787) (lf 3959840787)) (node (lf 1777753) (lf 936849888569327652) (lf 1777753) (lf 1777753)) (lf 3277083)) (node (node (lf 88521223348365) (lf 12885606464) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362592311) (lf 8191029983444245594120) (lf 4362592311) (lf 4362592311)) (node (lf 15369789603) (lf 1071971072872398928) (lf 15369789603) (lf 15369789603)) (lf 3260743))) (node (node (node (lf 1335443) (lf 11543830572) (lf 1335443) (lf 1335443)) (node (lf 125355399856260) (lf 1116987273641295912) (lf 125355399856260) (lf 125355399856260)) (node (lf 98531217821735768159698950) (lf 1044926382410612748) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 61030076833839)) (node (node (lf 7526974222789667537028) (lf 123154631229492) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707709976289488486540) (lf 1008900881645305900) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436465227) (lf 1071984264730230806) (lf 5436465227) (lf 5436465227)) (lf 210014640652382)) (node (node (lf 1220629) (lf 136349911810076) (lf 1220629) (lf 1220629)) (node (lf 105015777091751) (lf 1026926274868330560) (lf 105015777091751) (lf 105015777091751)) (node (lf 6241755165) (lf 891813892429758502) (lf 6241755165) (lf 6241755165)) (lf 3211559)) (node (node (lf 6375596055) (lf 125359358771296) (lf 6375596055) (lf 6375596055)) (node (lf 864796144299327646) (lf 1044925282630533128) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1062977070777794724) (lf 1044957172628963398) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3408215))) (node (node (node (lf 11074084997) (lf 15033524320) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981061849222) (lf 918836583665713192) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15638143173) (lf 7674755338759085572108) (lf 15638143173) (lf 15638143173)) (lf 974947)) (node (node (lf 1302673) (lf 918836583665713163) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 112155958018100) (lf 12819243183) (lf 12819243183)) (node (lf 16040714443) (lf 6125057710773940551712) (lf 16040714443) (lf 16040714443)) (lf 3383707)) (node (node (lf 86871553228934) (lf 112161729380396) (lf 86871553228934) (lf 86871553228934)) (node (lf 12886417590) (lf 126450951569494) (lf 12886417590) (lf 12886417590)) (node (lf 53332689952801) (lf 7453367404769078444074) (lf 53332689952801) (lf 53332689952801)) (lf 3178801)) (node (node (lf 53330676293661) (lf 1026906483658653724) (lf 53330676293661) (lf 53330676293661)) (node (lf 141300197744801) (lf 999900281473581064) (lf 141300197744801) (lf 141300197744801)) (lf 128108608413863) (lf 3457381))) (node (node (node (lf 1368199) (lf 85769020735495) (lf 1368199) (lf 1368199)) (node (lf 102816082665643) (lf 1026943867054456872) (lf 102816082665643) (lf 102816082665643)) (node (lf 12175328513094792527882) (lf 7010456384819777716246) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 8121147447)) (node (node (lf 3288473613) (lf 112159246434380) (lf 3288473613) (lf 3288473613)) (node (lf 3288670225) (lf 8486340043499488362550) (lf 3288670225) (lf 3288670225)) (node (lf 5839151123) (lf 999900283084193824) (lf 5839151123) (lf 5839151123)) (lf 3260687)) (node (node (lf 12550660251) (lf 105565330604086) (lf 12550660251) (lf 12550660251)) (node (lf 102816351084699) (lf 936857581996605510) (lf 102816351084699) (lf 102816351084699)) (node (lf 141302345441441) (lf 999903583229689918) (lf 141302345441441) (lf 141302345441441)) (lf 3244351)) (node (node (lf 1008911880453079184) (lf 8412535038512355262492) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 6644359235) (lf 6272559594774731063308) (lf 6644359235) (lf 6644359235)) (lf 136355080093924) (lf 3457393)))) (node (node (node (node (lf 1106053) (lf 3539325) (lf 1106053) (lf 1106053)) (node (lf 29140078370853) (lf 8486529180390187106332) (lf 29140078370853) (lf 29140078370853)) (node (lf 1876165) (lf 6493947545257412608012) (lf 1876165) (lf 1876165)) (lf 15906676941)) (node (node (lf 80999653353768227677749252) (lf 94561490010123) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739125925) (lf 837764095804915756) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724082885) (lf 999900282413105174) (lf 114912724082885) (lf 114912724082885)) (lf 1153058410315186392)) (node (node (lf 1543675923) (lf 1117015860944044043) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 8412580091001303466042) (lf 12550824099) (lf 12550824099)) (node (lf 1843417) (lf 1071957877390688292) (lf 1843417) (lf 1843417)) (lf 3391773)) (node (node (lf 846764701413228684) (lf 12885770304) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4228341807) (lf 7305604282303086018568) (lf 4228341807) (lf 4228341807)) (node (lf 1876069) (lf 127558248497246) (lf 1876069) (lf 1876069)) (lf 3195211))) (node (node (node (lf 1089541) (lf 12214919222) (lf 1089541) (lf 1089541)) (node (lf 30239321546787) (lf 123151745187880) (lf 30239321546787) (lf 30239321546787)) (node (lf 14564253893) (lf 828759097855049740) (lf 14564253893) (lf 14564253893)) (lf 131407076245678)) (node (node (lf 385041) (lf 136347495333899) (lf 385041) (lf 385041)) (node (lf 3288719403) (lf 100061329932340) (lf 3288719403) (lf 3288719403)) (node (lf 5302214727) (lf 7453250302382673575962) (lf 5302214727) (lf 5302214727)) (lf 17249018049)) (node (node (lf 10537312403) (lf 12482723880) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669479) (lf 1026926275271098432) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332690001951) (lf 999900283486847014) (lf 53332690001951) (lf 53332690001951)) (lf 3326247)) (node (node (lf 12819112095) (lf 126459138850916) (lf 12819112095) (lf 12819112095)) (node (lf 1581121) (lf 1044926382142177288) (lf 1581121) (lf 1581121)) (node (lf 61029808136231) (lf 1044957173836922968) (lf 61029808136231) (lf 61029808136231)) (lf 3342681))) (node (node (node (lf 13221601413) (lf 1106026) (lf 13221601413) (lf 13221601413)) (node (lf 22542605918217) (lf 918839882200645672) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564335753) (lf 8781559983183671934988) (lf 14564335753) (lf 14564335753)) (lf 13651122103079349665842)) (node (node (lf 1433739) (lf 102261695397899) (lf 1433739) (lf 1433739)) (node (lf 16040452267) (lf 112157300195380) (lf 16040452267) (lf 16040452267)) (node (lf 8781650092566125297862) (lf 828753601639006240) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3260681)) (node (node (lf 1269787) (lf 11543593004) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 1035953265735155812) (lf 1531963) (lf 1531963)) (node (lf 53332287299617) (lf 909828291610361904) (lf 53332287299617) (lf 53332287299617)) (lf 3375413)) (node (node (lf 10625756967207516225552) (lf 8264916049926136627228) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 141300197695665) (lf 8191246156226359771144) (lf 141300197695665) (lf 141300197695665)) (lf 135805726941383) (lf 3424615))) (node (node (node (lf 1188959098322862084) (lf 3489988619) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 837765199679471754) (lf 126450951569448) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 927853687049044106) (lf 6125039690877872898070) (lf 927853687049044106) (lf 927853687049044106)) (lf 7986798679)) (node (node (lf 5435957257) (lf 112157300195339) (lf 5435957257) (lf 5435957257)) (node (lf 106114751766673) (lf 8486367065097252634678) (lf 106114751766673) (lf 106114751766673)) (node (lf 1605780) (lf 1044953871543894048) (lf 1605780) (lf 1605780)) (lf 3195157)) (node (node (lf 18143888236565) (lf 125356540198966) (lf 18143888236565) (lf 18143888236565)) (node (lf 846779546229620890) (lf 999913474338046032) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1153045214564909216) (lf 1071964475802632260) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3350935)) (node (node (lf 2885984291) (lf 7527109337371195686940) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 7231790286609372577804) (lf 13624729795) (lf 13624729795)) (lf 58830516477995) (lf 3252619))))) (node (node (node (node (node (lf 155653) (lf 3473785) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 8412580074508629049372) (lf 12013838499) (lf 12013838499)) (node (lf 55530505150531) (lf 8191020978444014092300) (lf 55530505150531) (lf 55530505150531)) (lf 1941613)) (node (node (lf 106507) (lf 112155286634503) (lf 106507) (lf 106507)) (node (lf 26941055082509) (lf 1008900880973856812) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132458688581) (lf 6494001593950499291158) (lf 51132458688581) (lf 51132458688581)) (lf 136356019617974)) (node (node (lf 10805715085) (lf 126452897726550) (lf 10805715085) (lf 10805715085)) (node (lf 105564995944592) (lf 918834386655871030) (lf 105564995944592) (lf 105564995944592)) (node (lf 48934106488855) (lf 1044926384021225508) (lf 48934106488855) (lf 48934106488855)) (lf 3227927)) (node (node (lf 51129505521677) (lf 12482953274) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953559213) (lf 1044912088490803208) (lf 12953559213) (lf 12953559213)) (node (lf 7181475939) (lf 127556637884486) (lf 7181475939) (lf 7181475939)) (lf 3547567))) (node (node (node (lf 1138823) (lf 3473791) (lf 1138823) (lf 1138823)) (node (lf 88253503491431971867082756) (lf 864785690750451752) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125907840311429) (lf 8781343810401557757964) (lf 125907840311429) (lf 125907840311429)) (lf 7449960551)) (node (node (lf 112710479126669) (lf 105557411659787) (lf 112710479126669) (lf 112710479126669)) (node (lf 130304007577765) (lf 9150449846254446313516) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323533) (lf 8191210135125922136086) (lf 130306155323533) (lf 130306155323533)) (lf 893021)) (node (node (lf 10134659219) (lf 10469310492) (lf 10134659219) (lf 10134659219)) (node (lf 11363716796102272647188) (lf 8412724206189379584058) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1818826) (lf 828759099599880230) (lf 1818826) (lf 1818826)) (lf 3211553)) (node (node (lf 2214846487) (lf 13691076684) (lf 2214846487) (lf 2214846487)) (node (lf 106115691405487) (lf 6493974564656153624584) (lf 106115691405487) (lf 106115691405487)) (node (lf 130307766132933) (lf 1044943977952362558) (lf 130307766132933) (lf 130307766132933)) (lf 3457357))) (node (node (node (lf 1409392645) (lf 12885426187) (lf 1409392645) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 918834384642424872) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027382921) (lf 936849886958714892) (lf 14027382921) (lf 14027382921)) (lf 7449747505)) (node (node (lf 385031) (lf 1008906381149601846) (lf 385031) (lf 385031)) (node (lf 4228243499) (lf 1008908577555300404) (lf 4228243499) (lf 4228243499)) (node (lf 7449862223) (lf 999900282681540634) (lf 7449862223) (lf 7449862223)) (lf 3227907)) (node (node (lf 10256632915856606773254) (lf 15301640232) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 7010591510958326464662) (lf 8486511192379956658252) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101321423) (lf 1044943976341749798) (lf 15101321423) (lf 15101321423)) (lf 3260715)) (node (node (lf 12819095703) (lf 16643981418) (lf 12819095703) (lf 12819095703)) (node (lf 106115691421881) (lf 7969786148149640167432) (lf 106115691421881) (lf 106115691421881)) (lf 128108608643271) (lf 3408225))) (node (node (node (lf 1105927) (lf 774704900767711243) (lf 1105927) (lf 1105927)) (node (lf 1333091880732491784) (lf 1116998268757737512) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1044949476048404616) (lf 828753600833699860) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 991349)) (node (node (lf 1433759) (lf 105558888153099) (lf 1433759) (lf 1433759)) (node (lf 26941189365801) (lf 1117015860944044084) (lf 26941189365801) (lf 26941189365801)) (node (lf 12396644407632502292496) (lf 1044931881311010848) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3244301)) (node (node (lf 87421711769747) (lf 704564) (lf 87421711769747) (lf 87421711769747)) (node (lf 1414164371814629402) (lf 936833392740794394) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 141302345490649) (lf 1071957878195994672) (lf 141302345490649) (lf 141302345490649)) (lf 3359031)) (node (node (lf 106113677893777) (lf 1008892084880834588) (lf 106113677893777) (lf 106113677893777)) (node (lf 9445602264933595480224) (lf 1044953869933281288) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 9076843046387410583718) (lf 3457387)))) (node (node (node (node (lf 155659) (lf 3219847) (lf 155659) (lf 155659)) (node (lf 15235080355) (lf 9150503880653881835548) (lf 15235080355) (lf 15235080355)) (node (lf 1614019) (lf 828744804203675660) (lf 1614019) (lf 1614019)) (lf 7315742765)) (node (node (lf 1155211) (lf 123154362794024) (lf 1155211) (lf 1155211)) (node (lf 11068532857727317475340) (lf 819749695953223724) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535388872717) (lf 828759098526138390) (lf 44535388872717) (lf 44535388872717)) (lf 1693419988264583256)) (node (node (lf 11879456905) (lf 1026943867054456839) (lf 11879456905) (lf 11879456905)) (node (lf 3557187603) (lf 1008906379203444790) (lf 3557187603) (lf 3557187603)) (node (lf 52232641372183) (lf 1044931881579446308) (lf 52232641372183) (lf 52232641372183)) (lf 3162395)) (node (node (lf 88521223397525) (lf 12483117114) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356244527) (lf 6493929528659879837704) (lf 35738356244527) (lf 35738356244527)) (node (lf 7181459491) (lf 972891881070067792) (lf 7181459491) (lf 7181459491)) (lf 3162439))) (node (node (node (lf 1204363) (lf 10470088732) (lf 1204363) (lf 1204363)) (node (lf 94569074278532) (lf 1026915279751708712) (lf 94569074278532) (lf 94569074278532)) (node (lf 12027736546106338197510) (lf 1044925282898968588) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 909391)) (node (node (lf 112711552835717) (lf 123151745187847) (lf 112711552835717) (lf 112711552835717)) (node (lf 6936768500368374268044) (lf 918828889097732140) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062962225558880396) (lf 7674755344256643710998) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1941693)) (node (node (lf 12013723795) (lf 10469687324) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578662) (lf 8412634137495366893632) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14899822746) (lf 8781442903887011250214) (lf 14899822746) (lf 14899822746)) (lf 3195173)) (node (node (lf 4228112411) (lf 15435874390) (lf 4228112411) (lf 4228112411)) (node (lf 105015911309471) (lf 828752500516749320) (lf 105015911309471) (lf 105015911309471)) (node (lf 1062977070778040484) (lf 7674755370644922777670) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3244369))) (node (node (node (lf 4630814725) (lf 15033171975) (lf 4630814725) (lf 4630814725)) (node (lf 127005875298467) (lf 1035927976698888232) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564335813) (lf 7453376395475658784780) (lf 14564335813) (lf 14564335813)) (lf 202317387923504)) (node (node (lf 81605370723245044590002182) (lf 100062672109579) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 1008911876090232884) (lf 7449600047) (lf 7449600047)) (node (lf 16040730831) (lf 7674755346455666966554) (lf 16040730831) (lf 16040730831)) (lf 3350935)) (node (node (lf 84023517546408279781031942) (lf 11543150636) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651826838) (lf 1026932872340865100) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690051153) (lf 855785095679164458) (lf 53332690051153) (lf 53332690051153)) (lf 3440941)) (node (node (lf 35736342749213) (lf 864776894657396764) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115691389089) (lf 891813890416492552) (lf 106115691389089) (lf 106115691389089)) (lf 131407277777063) (lf 3375461))) (node (node (node (lf 581639) (lf 85770967367708) (lf 581639) (lf 581639)) (node (lf 90068884478223274941366282) (lf 112157300195368) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 7674755343157132083220) (lf 1663051) (lf 1663051)) (lf 991351)) (node (node (lf 1187857) (lf 1026926274868150283) (lf 1187857) (lf 1187857)) (node (lf 3288703017) (lf 837769592020877366) (lf 3288703017) (lf 3288703017)) (node (lf 14027432081) (lf 909828290536620064) (lf 14027432081) (lf 14027432081)) (lf 3162383)) (node (node (lf 10537361555) (lf 868404) (lf 10537361555) (lf 10537361555)) (node (lf 105015911276715) (lf 999895882152001584) (lf 105015911276715) (lf 105015911276715)) (node (lf 141302345490593) (lf 891817192172601406) (lf 141302345490593) (lf 141302345490593)) (lf 3473723)) (node (node (lf 1008894837821505680) (lf 7084369465202851627036) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 4765294659) (lf 5903624713299868942348) (lf 4765294659) (lf 4765294659)) (lf 15638257893) (lf 3375473)))) (node (node (node (node (lf 548883) (lf 3441021) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 8486511165991677591580) (lf 1351717) (lf 1351717)) (node (lf 15369543875) (lf 6051225687487578062860) (lf 15369543875) (lf 15369543875)) (lf 7315693645)) (node (node (lf 1155085) (lf 9329000488) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 7527109346167288709164) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114947084) (lf 891813891356016662) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 141303956185273)) (node (node (lf 14027202705) (lf 123154362876000) (lf 14027202705) (lf 14027202705)) (node (lf 12550856883) (lf 7527136375461634375738) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769431) (lf 972878685588357156) (lf 66526963769431) (lf 66526963769431)) (lf 3293467)) (node (node (lf 103914654638221) (lf 123158187999296) (lf 103914654638221) (lf 103914654638221)) (node (lf 4362592303) (lf 1044917586049024008) (lf 4362592303) (lf 4362592303)) (node (lf 15504007363) (lf 999917876880851032) (lf 15504007363) (lf 15504007363)) (lf 3293511))) (node (node (node (lf 1597587) (lf 11543085067) (lf 1597587) (lf 1597587)) (node (lf 1026915284114751620) (lf 100059182432296) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893165251) (lf 7305676342096147333132) (lf 13893165251) (lf 13893165251)) (lf 7449927759)) (node (node (lf 7527046280383705464964) (lf 125351036878859) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 8486529189186280128556) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436465223) (lf 6125039693076896153626) (lf 5436465223) (lf 5436465223)) (lf 210014640652350)) (node (node (lf 10182836931262867980292) (lf 11543085096) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105015777091735) (lf 8412724209487914467392) (lf 105015777091735) (lf 105015777091735)) (node (lf 1567305453124812828) (lf 909828290939273254) (lf 1567305453124812828) (lf 1567305453124812828)) (lf 3227943)) (node (node (lf 6375858207) (lf 126458870415456) (lf 6375858207) (lf 6375858207)) (node (lf 864796144299262110) (lf 828753600028393480) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1892455) (lf 1071984267951456326) (lf 1892455) (lf 1892455)) (lf 3178841))) (node (node (node (lf 13221568645) (lf 15301927012) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981531652230) (lf 1008908577555300392) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14564237449) (lf 7969903243938975268876) (lf 14564237449) (lf 14564237449)) (lf 974899)) (node (node (lf 1433745) (lf 102263641784378) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 1008918473160097844) (lf 16040468655) (lf 16040468655)) (node (lf 14966972615) (lf 6493992592248802672672) (lf 14966972615) (lf 14966972615)) (lf 3178761)) (node (node (lf 100065692762246) (lf 11543429164) (lf 100065692762246) (lf 100065692762246)) (node (lf 16644513974) (lf 8486529217773582450784) (lf 16644513974) (lf 16644513974)) (node (lf 53332555800657) (lf 855785096081817648) (lf 53332555800657) (lf 53332555800657)) (lf 3211569)) (node (node (lf 10625612834976808796176) (lf 85769020833820) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115557171377) (lf 127555697967112) (lf 106115557171377) (lf 106115557171377)) (lf 131407143526599) (lf 3539301))) (node (node (node (lf 1630343) (lf 85769020735499) (lf 1630343) (lf 1630343)) (node (lf 102815948431523) (lf 1035951066443415592) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893214411) (lf 7674539171474529533974) (lf 13893214411) (lf 13893214411)) (lf 974951)) (node (node (lf 5435957261) (lf 112155958018059) (lf 5435957261) (lf 5435957261)) (node (lf 4362477585) (lf 864791189785149494) (lf 4362477585) (lf 4362477585)) (node (lf 14564237461) (lf 127555698163744) (lf 14564237461) (lf 14564237461)) (lf 3293455)) (node (node (lf 12550627475) (lf 112162400469046) (lf 12550627475) (lf 12550627475)) (node (lf 855787295844221098) (lf 999907976779907142) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 141302345375905) (lf 1071961177267748926) (lf 141302345375905) (lf 141302345375905)) (lf 3277119)) (node (node (lf 1008911880453062800) (lf 8486322014807327686684) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13356277955) (lf 6493920523659648335884) (lf 13356277955) (lf 13356277955)) (lf 59930564976683) (lf 3482023)))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 1138821) (lf 1138821)) (node (lf 55528357437477) (lf 1026906484061798428) (lf 55528357437477) (lf 55528357437477)) (node (lf 1613957) (lf 828747003226963980) (lf 1613957) (lf 1613957)) (lf 15906676909)) (node (node (lf 81000833945388945089052676) (lf 864785690750451723) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915460059277) (lf 864785692227010604) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724082829) (lf 127555698081814) (lf 114912724082829) (lf 114912724082829)) (lf 1153058410315186360)) (node (node (lf 1812111379) (lf 1035953267681312868) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 8486367067296275890234) (lf 12550824083) (lf 12550824083)) (node (lf 16711950553) (lf 8191327236412815376420) (lf 16711950553) (lf 16711950553)) (lf 3473693)) (node (node (lf 846763051944411276) (lf 136352327729216) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228341791) (lf 7969687068957837836296) (lf 4228341791) (lf 4228341791)) (node (lf 13134604257418382426180) (lf 1071978769453793374) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3244363))) (node (node (node (lf 872488965) (lf 12482723847) (lf 872488965) (lf 872488965)) (node (lf 56628003282983) (lf 125351036878888) (lf 56628003282983) (lf 56628003282983)) (node (lf 15637995717) (lf 7453277316283856453644) (lf 15637995717) (lf 15637995717)) (lf 16040706222)) (node (node (lf 647185) (lf 837769595309211702) (lf 647185) (lf 647185)) (node (lf 3288719399) (lf 1008906378532012084) (lf 3288719399) (lf 3288719399)) (node (lf 6375989323) (lf 7674611231267590848538) (lf 6375989323) (lf 6375989323)) (lf 17248821441)) (node (node (lf 10537312389) (lf 12885426216) (lf 10537312389) (lf 10537312389)) (node (lf 105015642841239) (lf 1008918473160179788) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510338079) (lf 127555698212902) (lf 6510338079) (lf 6510338079)) (lf 3457321)) (node (node (lf 14966595743) (lf 15301689444) (lf 14966595743) (lf 14966595743)) (node (lf 35738356162593) (lf 8781397851398063046664) (lf 35738356162593) (lf 35738356162593)) (node (lf 65427854647335) (lf 1071984269562069086) (lf 65427854647335) (lf 65427854647335)) (lf 3178845))) (node (node (node (lf 11074183301) (lf 16644104312) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663433) (lf 105558888153128) (lf 26940786663433) (lf 26940786663433)) (node (lf 15638077577) (lf 8191291194421656813580) (lf 15638077577) (lf 15638077577)) (lf 2023651)) (node (node (lf 1695883) (lf 1116994970222805003) (lf 1695883) (lf 1695883)) (node (lf 12819226791) (lf 123151745466420) (lf 12819226791) (lf 12819226791)) (node (lf 1712209) (lf 7674593220167616217120) (lf 1712209) (lf 1712209)) (lf 3293449)) (node (node (lf 85231410240267290920763402) (lf 136350985551916) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576115755) (lf 999873891919446024) (lf 34638576115755) (lf 34638576115755)) (node (lf 12986944728738600517712) (lf 936849889374634032) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391797)) (node (node (lf 10625756967207516209168) (lf 8412490002516081475612) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 141300197630113) (lf 1044943974328483848) (lf 141300197630113) (lf 141300197630113)) (lf 131407143297191) (lf 3457383))) (node (node (node (lf 9740061023700435124228) (lf 100064618266664) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1417261) (lf 819749693805723692) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 828750302432985110) (lf 1679437) (lf 1679437)) (lf 7986798647)) (node (node (lf 3288604689) (lf 1117004865827602443) (lf 3288604689) (lf 3288604689)) (node (lf 864788446912544912) (lf 864791191127326774) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14497120404) (lf 1044957170078826528) (lf 14497120404) (lf 14497120404)) (lf 3227925)) (node (node (lf 18143888236557) (lf 12214681654) (lf 18143888236557) (lf 18143888236557)) (node (lf 855786745484361882) (lf 1071971068376105040) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1153045214564843680) (lf 909835988728627270) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3408193)) (node (node (lf 2886000675) (lf 8412553052910864777244) (lf 2886000675) (lf 2886000675)) (node (lf 15235342531) (lf 7305577262904345001996) (lf 15235342531) (lf 15235342531)) (lf 13355938164705535475786) (lf 3375481))))) (node (node (node (node (node (lf 286725) (lf 3506553) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 8486367050803601473564) (lf 15235063971) (lf 15235063971)) (node (lf 1459208065340948484) (lf 1044916486805815308) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 893035)) (node (node (lf 221195) (lf 112159246352424) (lf 221195) (lf 221195)) (node (lf 11068262641749675245580) (lf 1035922479140732972) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 42336231399437) (lf 828753600967917590) (lf 42336231399437) (lf 42336231399437)) (lf 2039929)) (node (node (lf 11879456909) (lf 7114244107) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 1026920777310191670) (lf 1466419) (lf 1466419)) (node (lf 52232641470535) (lf 828759099465662500) (lf 52232641470535) (lf 52232641470535)) (lf 3277079)) (node (node (lf 51129237020685) (lf 123157785346106) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953559197) (lf 5682272789415183171592) (lf 12953559197) (lf 12953559197)) (node (lf 6778806339) (lf 1071965575314260038) (lf 6778806339) (lf 6778806339)) (lf 3195205))) (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 918828887084204072) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15369543813) (lf 828750301761896460) (lf 15369543813) (lf 15369543813)) (lf 909419)) (node (node (lf 112711552868493) (lf 112155286732811) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577741) (lf 8265060173910305767468) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886822541) (lf 7674737329858134196246) (lf 130305886822541) (lf 130305886822541)) (lf 208914994790492)) (node (node (lf 10403094675) (lf 10469408796) (lf 10403094675) (lf 10403094675)) (node (lf 1387172460461588500) (lf 1008908578226700346) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1818778) (lf 7305703377987562766374) (lf 1818778) (lf 1818778)) (lf 3244321)) (node (node (lf 4228128799) (lf 136353133035596) (lf 4228128799) (lf 4228128799)) (node (lf 106115691372719) (lf 828750301493461000) (lf 106115691372719) (lf 106115691372719)) (node (lf 128108474179749) (lf 8191327250706466537534) (lf 128108474179749) (lf 128108474179749)) (lf 3490125))) (node (node (node (lf 2483134469) (lf 13691314252) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952419553286) (lf 100061329932328) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15638143175) (lf 999900281742016524) (lf 15638143175) (lf 15638143175)) (lf 202317522370640)) (node (node (lf 385055) (lf 1008906378532012043) (lf 385055) (lf 385055)) (node (lf 7449468971) (lf 1026922976333217844) (lf 7449468971) (lf 7449468971)) (node (lf 14027448523) (lf 7674701303260138422298) (lf 14027448523) (lf 14027448523)) (lf 3252619)) (node (node (lf 10256777031044682629126) (lf 15435874344) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076653869361651925158) (lf 1008918473831350348) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101321375) (lf 8191327237512327004198) (lf 15101321375) (lf 15101321375)) (lf 3309867)) (node (node (lf 14966579351) (lf 774704900767809564) (lf 14966579351) (lf 14966579351)) (node (lf 106115691421873) (lf 1044931879700398088) (lf 106115691421873) (lf 106115691421873)) (lf 128108608643239) (lf 3440993))) (node (node (node (lf 73735) (lf 837755296490422283) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 112155958018088) (lf 1400875) (lf 1400875)) (node (lf 1044953874094915720) (lf 7453250299084138692628) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 958565)) (node (node (lf 1695903) (lf 1008911878707740736) (lf 1695903) (lf 1695903)) (node (lf 3288719401) (lf 1035953265466703924) (lf 3288719401) (lf 3288719401)) (node (lf 14027448525) (lf 855785095008075808) (lf 14027448525) (lf 14027448525)) (lf 3260685)) (node (node (lf 102815008792731) (lf 15033172020) (lf 102815008792731) (lf 102815008792731)) (node (lf 1414164371814563866) (lf 936836691275677728) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123710025179297) (lf 8191246178216592326704) (lf 123710025179297) (lf 123710025179297)) (lf 3359035)) (node (node (lf 123705863938193) (lf 1026906483658752028) (lf 123705863938193) (lf 123705863938193)) (node (lf 9445602264933327044768) (lf 8781650052977196253192) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 9076870068535266164902) (lf 3506539)))) (node (node (node (node (lf 286731) (lf 3375485) (lf 286731) (lf 286731)) (node (lf 12013887651) (lf 1026906483659030556) (lf 12013887651) (lf 12013887651)) (node (lf 15369543875) (lf 7453160222693544607756) (lf 15369543875) (lf 15369543875)) (lf 893029)) (node (node (lf 1269899) (lf 126452897726504) (lf 1269899) (lf 1269899)) (node (lf 11068532859376786243596) (lf 8412535047308448284716) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 59928820162573) (lf 8191147084731138834454) (lf 59928820162573) (lf 59928820162573)) (lf 206716307144792)) (node (node (lf 14026940553) (lf 1026943869403299936) (lf 14026940553) (lf 14026940553)) (node (lf 3959873587) (lf 9150593966940080570422) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151174) (lf 855785095276511268) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3195163)) (node (node (lf 88521223397517) (lf 136351925076026) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356244511) (lf 828744803935240200) (lf 35738356244511) (lf 35738356244511)) (node (lf 15504023779) (lf 999913478834339920) (lf 15504023779) (lf 15504023779)) (lf 3211591))) (node (node (node (lf 1335435) (lf 1105960) (lf 1335435) (lf 1335435)) (node (lf 125355869642914) (lf 1035922479140667432) (lf 125355869642914) (lf 125355869642914)) (node (lf 12027736550504384708614) (lf 828753600296828940) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 909359)) (node (node (lf 112711552966797) (lf 123154362794036) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709976289488486564) (lf 8412724198492798189612) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062963875027648652) (lf 8191291199919214952470) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 17181802684)) (node (node (lf 12013756563) (lf 125354795368476) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091763) (lf 8486421113790339317824) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510321741) (lf 855785095410728998) (lf 6510321741) (lf 6510321741)) (lf 3227941)) (node (node (lf 6375596059) (lf 868438) (lf 6375596059) (lf 6375596059)) (node (lf 7084410014100092207262) (lf 7305649318299359805448) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1044961022799544484) (lf 8191291226307494019142) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3342673))) (node (node (node (lf 9463472261) (lf 15033491552) (lf 9463472261) (lf 9463472261)) (node (lf 819750800901554310) (lf 100062672109608) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15638077637) (lf 7674737324360576057356) (lf 15638077637) (lf 15638077637)) (lf 974965)) (node (node (lf 1187979) (lf 1116992771199516683) (lf 1187979) (lf 1187979)) (node (lf 11879702699) (lf 1026926274868150324) (lf 11879702699) (lf 11879702699)) (node (lf 13893198023) (lf 8191291202118238208026) (lf 13893198023) (lf 13893198023)) (lf 3449251)) (node (node (lf 100615985488019) (lf 102266124582956) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653868811560468630) (lf 125351439925334) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690018385) (lf 936849888971980842) (lf 53332690018385) (lf 53332690018385)) (lf 3457325)) (node (node (lf 53328528793629) (lf 918820090991149084) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115691323553) (lf 936849886690279432) (lf 106115691323553) (lf 106115691323553)) (lf 135805324288199) (lf 3391845))) (node (node (node (lf 1122439) (lf 1008892084880637959) (lf 1122439) (lf 1122439)) (node (lf 90068884532267570048622602) (lf 123151745466408) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12175202411205714526218) (lf 6125012669280108625942) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 8121147495)) (node (node (lf 1140957193) (lf 105560230330379) (lf 1140957193) (lf 1140957193)) (node (lf 4362477613) (lf 8264979114614571089974) (lf 4362477613) (lf 4362477613)) (node (lf 15101206673) (lf 936849888300892192) (lf 15101206673) (lf 15101206673)) (lf 3211535)) (node (node (lf 12550643867) (lf 16643981364) (lf 12550643867) (lf 12550643867)) (node (lf 105015911276699) (lf 130854232694894) (lf 105015911276699) (lf 105015911276699)) (node (lf 141302345441489) (lf 936853188446388286) (lf 141302345441489) (lf 141302345441489)) (lf 3522875)) (node (node (lf 1008911880453079196) (lf 7527091322972686172188) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 5033730115) (lf 6051198665889813790732) (lf 5033730115) (lf 5033730115)) (lf 16712016103) (lf 3408241)))) (node (node (node (node (lf 548899) (lf 3473789) (lf 548899) (lf 548899)) (node (lf 55528088969251) (lf 1008892085552283676) (lf 55528088969251) (lf 55528088969251)) (node (lf 1679557) (lf 6125012663782550487052) (lf 1679557) (lf 1679557)) (lf 7315693613)) (node (node (lf 42333143932933) (lf 136347495235595) (lf 42333143932933) (lf 42333143932933)) (node (lf 130304007577771) (lf 8264979109117012951084) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827939107644646129676) (lf 936849887629803542) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 141303956054201)) (node (node (lf 7674638256168252833928) (lf 123152416636939) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282388643) (lf 864793388808405050) (lf 12282388643) (lf 12282388643)) (node (lf 189122443157590) (lf 999900283352629284) (lf 189122443157590) (lf 189122443157590)) (lf 3326235)) (node (node (lf 720662262378037388) (lf 125357211287616) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 34638576148527) (lf 828747002958528520) (lf 34638576148527) (lf 34638576148527)) (node (lf 15504007331) (lf 127557845844056) (lf 15504007331) (lf 15504007331)) (lf 3342663))) (node (node (node (lf 1597603) (lf 425991) (lf 1597603) (lf 1597603)) (node (lf 125355869642884) (lf 105557411659816) (lf 125355869642884) (lf 125355869642884)) (node (lf 1035941177349128326) (lf 7453250294686092181516) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16040902862)) (node (node (lf 139275) (lf 126452897726516) (lf 139275) (lf 139275)) (node (lf 8707709976289488437388) (lf 1026915280154820652) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6376005711) (lf 828750302701420570) (lf 6376005711) (lf 6376005711)) (lf 210014640521278)) (node (node (lf 1243008891726479364) (lf 426024) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 135802505339063) (lf 8486511185782886891584) (lf 135802505339063) (lf 135802505339063)) (node (lf 1826911) (lf 936849888703545382) (lf 1826911) (lf 1826911)) (lf 3260711)) (node (node (lf 10805829787) (lf 15033253984) (lf 10805829787) (lf 10805829787)) (node (lf 864796144030826654) (lf 7305658325498614562824) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 61029808365639) (lf 1044953874765119568) (lf 61029808365639) (lf 61029808365639)) (lf 3227993))) (node (node (node (lf 10000375941) (lf 15436144742) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 1035930175722176552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15637979273) (lf 8191264172823892541452) (lf 15637979273) (lf 15637979273)) (lf 811059)) (node (node (lf 1695889) (lf 102260353220619) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 1026932871938015284) (lf 11745452199) (lf 11745452199)) (node (lf 16040714439) (lf 1044925284241145888) (lf 16040714439) (lf 16040714439)) (lf 3211529)) (node (node (lf 100066162565254) (lf 123156845821996) (lf 100066162565254) (lf 100066162565254)) (node (lf 136352328261814) (lf 1026943867457142880) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332555800609) (lf 882806693846089776) (lf 53332555800609) (lf 53332555800609)) (lf 3260721)) (node (node (lf 10625756950164884652048) (lf 774704901304713244) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115557105825) (lf 1071957875511640072) (lf 106115557105825) (lf 106115557105825)) (lf 131407143526567) (lf 3359079))) (node (node (node (lf 1122313) (lf 1116978477548142603) (lf 1122313) (lf 1122313)) (node (lf 6862972516324592599178) (lf 123152416636968) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13758980291) (lf 7969687076654419230742) (lf 13758980291) (lf 13758980291)) (lf 974935)) (node (node (lf 2214731785) (lf 1026932871938015239) (lf 2214731785) (lf 2214731785)) (node (lf 91880723694654925561987088) (lf 8265006136212335362102) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1769668) (lf 1044949473497317408) (lf 1769668) (lf 1769668)) (lf 3326223)) (node (node (lf 6862900449933387776138) (lf 12214517814) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855787295844221082) (lf 936859781019861066) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1153045214564909264) (lf 891820490707484740) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3309887)) (node (node (lf 1335331) (lf 819740901202378780) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 828743704692031500) (lf 13624713411) (lf 13624713411)) (lf 61030076801099) (lf 3359091)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 1035913683316555804) (lf 55528894308389) (lf 55528894308389)) (node (lf 15369543813) (lf 7231817308207136849932) (lf 15369543813) (lf 15369543813)) (lf 15906480301)) (node (node (lf 81000834017446539126980612) (lf 94565113888779) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739125901) (lf 8265006130714777223212) (lf 130303739125901) (lf 130303739125901)) (node (lf 112713566560397) (lf 1071957876451164182) (lf 112713566560397) (lf 112713566560397)) (lf 1153058410315055288)) (node (node (lf 1812127763) (lf 125351439925259) (lf 1812127763) (lf 1812127763)) (node (lf 837769598262853778) (lf 8412634134196832010298) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 2040025) (lf 1044953871812329508) (lf 2040025) (lf 2040025)) (lf 3490077)) (node (node (lf 846764701413179532) (lf 13690912844) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 4228309039) (lf 8191047997842755108872) (lf 4228309039) (lf 4228309039)) (node (lf 13134604257418382426148) (lf 130857454469230) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3342667))) (node (node (node (lf 1409359877) (lf 12483354682) (lf 1409359877) (lf 1409359877)) (node (lf 56628540153895) (lf 126450682724392) (lf 56628540153895) (lf 56628540153895)) (node (lf 13356277897) (lf 1044931879968833548) (lf 13356277897) (lf 13356277897)) (lf 131407076245678)) (node (node (lf 253963) (lf 864791193073483830) (lf 253963) (lf 253963)) (node (lf 4228259887) (lf 1026920777309929524) (lf 4228259887) (lf 4228259887)) (node (lf 7449731147) (lf 855785094605422618) (lf 7449731147) (lf 7449731147)) (lf 141303889002688)) (node (node (lf 85771907383428) (lf 13690830888) (lf 85771907383428) (lf 85771907383428)) (node (lf 100617327796375) (lf 1026932871938097228) (lf 100617327796375) (lf 100617327796375)) (node (lf 6376054863) (lf 1071957877524906022) (lf 6376054863) (lf 6376054863)) (lf 3162411)) (node (node (lf 10671579287) (lf 136354743648356) (lf 10671579287) (lf 10671579287)) (node (lf 175926223028272) (lf 7453250292487068925960) (lf 175926223028272) (lf 175926223028272)) (lf 13208400242012121219142) (lf 3277151))) (node (node (node (lf 13221666949) (lf 16643981323) (lf 13221666949) (lf 13221666949)) (node (lf 26940786647049) (lf 1008911876090232872) (lf 26940786647049) (lf 26940786647049)) (node (lf 15638143113) (lf 7674521155976508391444) (lf 15638143113) (lf 15638143113)) (lf 2023603)) (node (node (lf 1302663) (lf 918839882200645639) (lf 1302663) (lf 1302663)) (node (lf 16040452263) (lf 126450683002932) (lf 16040452263) (lf 16040452263)) (node (lf 6510223439) (lf 1044926383752790048) (lf 6510223439) (lf 6510223439)) (lf 3326217)) (node (node (lf 10404098780955983101962) (lf 12482723892) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 34638576050203) (lf 666609718516678668) (lf 34638576050203) (lf 34638576050203)) (node (lf 12986944728738600452128) (lf 972878686393663536) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3424565)) (node (node (lf 106113677910173) (lf 819740897712701468) (lf 106113677910173) (lf 106113677910173)) (node (lf 7121298999747529801888) (lf 7969903241739952013320) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 9076870068535266394310) (lf 3359083))) (node (node (node (lf 1188972292932182022) (lf 100059182333963) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 26941055131685) (lf 837764092583641132) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921925) (lf 6125057705276382412822) (lf 44535388921925) (lf 44535388921925)) (lf 16712130791)) (node (node (lf 5436088337) (lf 123154362794070) (lf 5436088337) (lf 5436088337)) (node (lf 105564995961004) (lf 8265060179407863906358) (lf 105564995961004) (lf 105564995961004)) (node (lf 48934106587207) (lf 828753601907441700) (lf 48934106587207) (lf 48934106587207)) (lf 3326229)) (node (node (lf 15944730714125) (lf 136351656640566) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559227) (lf 1071978764957499486) (lf 12953559227) (lf 12953559227)) (node (lf 1153045214162190496) (lf 936857586492899398) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3440961)) (node (node (lf 6644129827) (lf 837755299711893532) (lf 6644129827) (lf 6644129827)) (node (lf 15235375299) (lf 7453151215494289850380) (lf 15235375299) (lf 15235375299)) (lf 13355938164705535475754) (lf 3408249))))))
set_option maxRecDepth 524288 in
private def p30602 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d1a7a6c0d701d20c023f0c7e110263d2e41086b29e930cac39c4f47823e3d161958eb49e8700f404f4f4181ae0c0a79fc4b300ce0fc42164f3d80ce10b279dc2db0c793ce6033800900f51bde37b80cc9e6f019c0a34f3581a603941804f338bf211ca798c6d90f591b1e03386c69e5f1bb40664f2d846e0912795c39114813ca63d484e495db0e4c5764f2781ee01fe033807e9e4b019c12d804100f13c8e07380e50c793c86741807e9e3f03dc12e82bd0e713c762da86409e37019c03d4f198bba190278bc0e701ca39a62e686408e73019c74b87c10e72090c00980071cd13a5e03386dd0e123a5a746ce8d048d1dd63f587749e2b09f417e4f138e0a1c4273ac019019a39d436147478f821d1a788c1251e1d055603881549e1f01c40e381529e0f01c40928f068f131fec3c44f0d84060aca785c1251cad3c260388f078372054a3cbc77b0f2d1b3636680cc9e0b080c11646ef8dde033273bc35f019a39dc0ae4f039d6e0752740c2011d013c0603380ef013601ec77fc6d90dc93bf608f814484d70d7c1354e4b80e6392a77dc1c11df30b4c1da4eeb81ca3baa77bc08904d53bd676982610e7a2012769c6651da53bce08883d91dc93bc61c883be8ed3204c3b44eef8e0a1c9a776c7eb0e893bae06983029dd301bc0288e409c0b01bc0288e049dcf044418146eb8f5e1dec37546e98e8e1f043744ee585a20c0a771c8010efd3b86168824e9dbf1a2c76ec6a70ffe204c4084edb884216c276cc7610e7b1fd439e4e53819a394c03d4ed781a6037c74a4ed580e204940aa4e4b85a2392a769c66d0d153b4617883be9003200c40046f58dea0332767c66906160c8a766c6770a721ada765c30b06413b260e083b89d8f0c3c1cc83649ca304147284ec5899a18f240ec81f103a38d2761c4d90c793b0626680ea9d7f0b8431e4eb38cd23aca72bc071038a395a759c30b1d653af603586f30e6e033431a82489d7709b40668e750e811cfe405873e94f7189c53d4eb983fa16ec12447358ff61cd275bc7270db31fec36c415780e2055a75ac069019a3a3c0a64eb3864238941b24767903e1d9a371c80d0dc5374632d86a71ba21fda758c6d30d6d3abe6e087cc9cbf196c72f87cc9d3f022403581fd1d3e09b43998ead901a1d02746ce8d0e693aae0f483e89d1301ac74f4731834605f4066809d0d9b1bb440586e08d971e5c06686cd0ded1b0639887390d821b2c36a87951d113aa637880cc8d8f033437686f10d821b1c36a87911d133a2403e4ea787da3a96066842d0de23a8e3fd87909d431ce43e087949d3f07f41224e9d832607aa74dc3f10a1a10ca74cc11f1d153a5e03c800502891d5640687549d2b01440404e938126131c0754e919d1e0332745ce8b01991c163fd87049d1f1c14746c7fb0de13a2e37985cf02891d6636587589d1300242164e51811a064c728470190161c02743c069008203dc742c0791d070334729ce530da93a0616e80730666093a73fc7eb0e2539f622b845f09ed399673287309cf706ac0a24e7990161cc2387c80d0e1d1e36405878c9cef1c3c73ac80d0ddd39ce39181d69ce303f40ea80cd1ca61c8a737c3b905a60fa2736c103010139ae09281508e0f1c1c3f587369cd3051403c8e678e02399640586d49cc71c94730c80d0df5397e40f87f69cbb1b2c39c4e5b9042396640987e09caf0cd40a842378e72033436586f4845f08bc01082369cab07f4121475385ee03343a98e5390161bb2728c0570161393e06980d50771393603982dd1c9708041274e4980e60b7410082508fe71924368c6d10fe5391e33686b51c8b370c3444e438d6a1b4e40e86d3101f203c3534e418216020271fc41b09ed371626e84a8876719b46e243b1876603941d84e3d81ce0ed2712ce250ecd38ee105820d0cc538e628f8e378bde1a6a052c0a5095d38d633686b69c47388c3b34e338ffe1d76409875c8f8b105c27b46cf90021b3c3bf83be8abf1a9c2af87c5102138c634086bb06a21a7a717cdeb007138b61018059046138ae33c86b68ecb207c3b24e2981d215223e2c8130f89389e40e8e25903e1d6a6f6c3230ebf1a9c6f6875e9c47207c3fe4e2183d215fa3d8c81f0f61387e1bb8379063609e270ece190cc5386e401875e9c3300cc01a85989c2f02940f3819a9c2b0b6413b4e1385ae09e2708c61b084212a2707c51d0d721a6a706c6b30c8e207440f87ec8f8f157440088030f8d382e102820306f538261bb837b0122080c16c82789c0f01bc702c10d0101380e092813e9c031ae43514dff827e00cc1194dfd87020dea3b8c80b0ee137ee1c286ae9bf3035c07381ec9bef00240028001096a141421581471beb1e4c2e7c7eb0e0d17162e285cf0cc537ce06e80e3007137c630786670b4637be35387d11bdb200c40a4deb840a081c3314de980ea1a6c33f84369bcf13640754de58cfe1a826f1c10b03eb01bc04041ef83ea034c0f74de18a421a8a6efc11107b20c0a6eec2d50c7d15d62ba86ae9bb715a43574dd98d7a1aba6ebc6a7077e2044409877c9bab0e243574dd3870e1aba6e8c81f101d373e332868b0b3e37363ff87cf90261f3a6e5c6a70e9e1fd440b4dc98c3e1aba6e3c4e909de03aa6e2c68b0d6a370e3fe8dc1903e2072346c6650ce61a326dfc20905ae095a249c6110a5e124a344c6650d11) (ReplayFast.packedGroup 6 0x17542ed86629fcf394415383d687fb0ff43314e7781120b1473b4e659cca09121eec2d307963f820cac19507af0f741eb86ae832b06542ba8303060a03a405784f085630a9c1584fe59bc606e400f81529fc70b4c08883cf05f93c960fc8f251cca090a7f0c11506053f060888fc09fbf05f40ea4fdd896e1e627edc071038a03aa3f5c7eb1fb300cc09f4fd787aa1aba7eac32902ad3f4e01e848d1e363f4677f809c9caf395c7e7c01f03e939ce3808e729f9b071416983cb066a0eba7dec3b5076e0e0c7de4fcb85aa0bf27e4c2d506013d9e0388f669f8f160c2d04fc585a63b9a7e1c2c71d513f061e783029f7f0d7c0d6815c9f7b0c541bd4fbb87963ee616983029f6f0b4c0e48f5e9bcf07246f34fb58ab613927d9c3ed08553ec637187249f5f13647c84fad89aa10da6f3c2e11bcd3eae79884e49f533adc0eb4fa786160d8a7d2c48d01393e8e190875d0efa0efa7d0c55b03ad3e7e2e584368033051c2e780189f3b035406983b49f371e6437b86d50f2e01e4004842a826b3acc09a4f998a1a05327cbc7991ce53e56705822c9f2705e409f4f9185c218fa7c7c1471e273c4c0af4f8d87ea10da7c5c35b075d3e262da84369f0f37ac11a4f858db201e27c1c05303e93e061f6842c9ec315d40f944a5899210da158c4a501690ab615886ad05593d5630787ca9e8f1bec78d4f43838a055a79ec109094602d2374c09b0dd209b279bc6e50dfa04da799c6a70f060f021fcc3f90cc53cbe02c82ab094e02d2796c1af0f313c7e03c8e671cf53c0617083b69daf01440fa4ebd8ff21f242ae4eb9824a3b5c0a94ea18f4e1fe21a6c12502a507ae02b819303d50d161a2865f06993a7e750842c8d9b02143664e9b80d63cb2746c06b1d193a561658ebc8e6303c439846cb89761b2a360c06d0d813a1e0d28e8684d702241354dff81f6139240fc08b1e65206e0458f5490330b247a3481780da3ae240ac4bd1d35204e0428f00902301746ff480d80ea3d82405c1a51e6d200e0d28f1e8ff712d479e47f7810a3d0a3fac2c31d3d1fae02e822c80f3019c03c45a18cce16820aec08702b9090e0358242813f021404f426d811209b20afc08702bd058e0438162885f01b4217442d80da10b204dc085013511c60458470885701b4215443380da10ca218c06d086105860438160849301ac124424580d60912123c06b048d0536034814c828f01a40a3414980d205220a5c06902950516034814488df022c237409d810a0272050c0850141124e2708492864b19a419243238cd20c8a193c669064d0c86334832084e302241384473811611ca345c6650d151a3e332868e84df022413745a38cce168a2cec6670b39167e333859e8fcb01c474a41239006048a3edc8030fb51f4640187d08f97204c3fb47a390261e8a3a5c8130e951c6e409871a8d8b1fec36247b78ff61eda397c7fb0e5d1bf63fd86fc8f33202c797478590161e623c1c7850f051dbe3c2876e8ec71e143b147518f0a1d42390c7850e411f263e587c88f4f1f2c3d3471f8f961c7a3efc7f50fc91f763fa87dc8f4b1fd43d247d38fea1f4a364c81f0d911f5e40f87de8f87207c3eb477b8ef61f0a3ddc77b0f751ebe3bd87ae8f171dec3c547bf8fd61efa3dcc7eb0f711ca63f587288d8720343614787901a1e1a396c80d0e591a9e40d86a68ff3206435347f790221a9a3dec8170d4d1be640a86a68cb71fe432d46c98fee196a29ac7bd0a69048e37c812280331b2400c46c58d8a0062361c6c300313c0e07b80671e053dfe1af81ad058a0e8272ac06b1ca939ee08f80691cf53dee0d18f7a9dc301cc7704ecb8cd23b2a71cc67f1c71384e0488e129c2b024470a40b5811a02d2127c073049d11ee049847a84af01cc12b425380e6094a128c07304a10956039825484f7024413d4277812209da13cc09104f1056603881588167023405940b1811a02c20a9c07102a505de04781769b7f01cc6df46fb8dae203437d81369efb186c3574f039e0601e2735c0711cd53dee043811d02f605723a7c76105531fd43a741eb820a023405980b103d60aa430f8385055d3de60dc81568553041404680b3016207b40f5861f055237620a8c07103720542720c2bf01fa0ef417b475580e206e472047418eaa1d027bbc0d50c7d3dd630f84a89dfb06b4035832b1df91c4e04387129ee706f42b381ec9ee3159c0f7443780ea10da7b7c7050ee51c4e0b1871304e13bb62b387c1837a15223bbcdf90a911c4e776871287cf1f043bb43df87ce1aac1ef479f8ef61e7a386c80b0e193db604280f3050a011c04d4f6b856a041c1814f69811e070c7af4f67837203aa78cc4d71e313d960298e068c830b6c32046f389aa17a2066c6f3019939b6027806f1cd93d8e0298de29ec3045426480ea9ebf04544fcc4cb01d50206014802101011b36366809e93d727ac1c989f89c83054400f8e409ebb0b541814f5b877a07527acc78d0da91b2e033808b0d963cfa7abc70f0f1d3bbe77781da9eab0fc47994e8d9d1a033272ac2c31ca937462998dd09d1f0454376479b8f1e1e46406879a8ddb024416780ea80fb019c06686ed10161b5403e80071e591bc60668e8f028d01ee06686ed0de2202c3fd86d50f2201ec004842a9ea7041c7a74f51964618c45904f4f80e60b440754f1985be3c627a3c1ad010e)) (q (ReplayFast.packedGroup 6 0x20bc41d823f1c72215a471c075109614146d7851f118620bc03980751a86038412e8fe11acd230e03a807100de2f8c5c9850517b5222e28f919b00e201d40398d951b1e360c64d8d3b0a0a238c33f8681120a230c11f888a91c7365403a8d8300e2326c28280e10d3e1aec4718fe111160bc46b0519b81c6037c2a44dbd84921c1c0a64d4b9a9636ce6d985bb1b7946666c185bb1b39465e31586b2a32b0e4c7159193877e46463c18826978f09645e3508f8712423a8c7c16f0331463611f8856a31703840688302a313097412d8d06a30f09746ac5185803600a4119518383ea00841274f398db61e4c79c842aa00f069c8035181857a3a6a8bfc6c1048945f61c08376a2f706fc0a9517983f245de16582449f0b13947c287aca2eb12cc23f917388de101c3c4879ca2e3174c8764ce599ca097466f516f81ce035c0f9516d85ae45ae14b8300a2d3035c7bb5167858203cc75451659c76093a8b1c3830d5d458603481b30de9457e1ff8662a2bb008409f515b858609228acc4f508d1455e26983ff08f545562368528a2a71ef43ef85fca2a3054c1a7509186fe42428a7c07304a200bc075514d8ffe1f3c2ce4dfb8d7a37ea252c467094a11aa8a5c51f0f89452632b8324a28f16142ce5145a28a1f4c2cf86530cae1a2c7198324a28b1d8440283250caa1a2a8a1c1bb21591f863f085fca263163c898456f8d5212bc2b784f6a0db183c313858520da17f2750c52f1d42124a8a0c6250b1617f289fc3890c3e02bc159513d881e107c01c513b87260f0289cc3e105c619223afc6690ebd44de6918d350bf234fa89ac7d10fe11a7635d869c9ccb399403c51338a3a1a7a898c5ed0b5544be10e85a2a25b0fc473a512b805e093a631cdc10d6931866318c6102fa2fda894c7ff0eba3b3a893c76310121a22892c61d0d5d448e3038edea203023404882b3055a187488051218a3613da88fc7d30ec144761848322a2230e1c046808f2221446e70d8ecaa23319941cc83b2a0df41bc353475f8ebe3b2a88bc0dd01b2024c04785490a5144563ff875d1d95444e3398edf8cca3b7a888c1e90335443e2c2859ea21b024c047852aa21714bc37c5109811a023c0cd45c38b86198a883c7bd0da2191a882c7df0ed91fce3f987bca2071ef43e9859c81b70acc06d80cf0605440600e802f046543fe81785fea1f31d8c87c4eff807a3c6c77f87f6a1fb036c0678300a1f7199481050f990121a2a87bc2d70412094287ace67028943ce16890eca1e3016c05a4211841e084433150ef81120aec37a50ed84020942875d067071202ca874c54921cf034c27850e589760fc4219879b8f3611ca871c11509e143862dd8430a1bf047c37850dd811612f43cc50db859206d475450d980ae435e0838295016943560e0837102ed434e33a86b4a1a304440dd80eaa19f0f6417f50cd8222432e0de80eaa1930b3c14890c7840609da862c60f2115207640e87fca187373434550c18b0a168285fc48308fe2fea85ec2ef1bad42ee81185fea173192485bc6d110093ffe7ff842aa16b044c0828c00a16700f4241809ca16306ac08f815ca15f012c09b50ad81220b6407550ab8236047c5f546f180d21bc2854c28103fa3bda853c061214b169c11950a380c200e2850c595213f1a0c331474185760bdc3a08ef6a13b0aec0fd827f04d9426e0df812b02b13a460d28e91029542660e0837105b20eba70ac3711c29425e2ff90958716099c1ba4fbd876a0dbc7de5093854e0c1608380b485ff0c1406a82fe8eff386c3bf509187460c541ba508f815e067a846c3e91f6e15fa845c5830b3d42263158d3ea10f1704842c7c30f99420e35d86aea103049c0bb507f8c4e1ad283ec41709f941ee3ef904ea0f30b641db50778a8a11ea83ac51d09f141ce26c863ea0e30424278506f8e42062a836c59d0fa21f8a835c6690f7941a63de86d10c99419e08480b4a0cb1ffc76950638c124092827c607209d0d9e1c88366a0c33b4c40086650c221be282fc0af02de067282ec41b09f5416e21084fa8c03183440787d70c01416620d84fca0af1af42bb50558f7a1f7c30150538fae1d22828c76b1c363b3a827c6270c0141360f483e2a0971f5c3d05049880613da823c5930071411620c84aea0871e1c3d5504189c240fe3088494a07b04f427d503b8b26164401c41898a62062281cc16f0a4d40de04580890c0e180281ac2ef051540ce1c086aea063146c71f502f8fbe1ef2816c80f06161d9c1b4502b86fe1aba814c30b06d1409e1018278a03f022c042901ea04b022c044901aa04720043f150219dba1a2280fc4e109290626043808503a6062280ec8010d11406e2c286029d930b641b88ec8a0331e9438e501780d61e547518e5d1d52003c1225015811a0414075465b8b821f7432d4fb183aa3ec404d501380b602ca808c05d0465403e2168f5900f140360de811313f1402e034850d102a37d40a650098302026a803c2bf077a0e82802c2bf077a1bd41f383a0a00703cc2438049013d4006021842d1fff3d6478d4ffd98b616ec6264ffb809e02ca7fcc2d51fef133431d4ff5837e04ac0bb4ff38c3e12b27f8c0d701aa18f27f7c09b1f62075a7f6c1b1065605127f3c127036e06340bb46e9858607f43744e9d82223f9c74e4feb838a054a7f4c1150601176e26585488bab) (ReplayFast.packedGroup 6 0x3ec7c24fef81e23fba73bc1ad1ced39ce07b8e72a3d303f48f451d78cea475a79cc0fb1e7145d61f79174a2cf02148b351458c1e451286dc06b21b5491e07b81d6a1d3132c874500b8366402a365c0fb0d95226e307889aa3bb011c8ee4e9d80d63a72922c1af02c5438626190e09f4b03d47d250d185a64342804c0452011407e308901ea0bf0e0c82f4fd381ea3f4a135c2c504d5207e25f881e903712ec40d4817858e205a40ac06d1029490e01e8812876719941d9521f8416487a904c0612411480e2599202a4030b449004e51808a3942920c2d51bbd430630490c0a2f704ac8bd523f8c0e450291ec3931c553c060e48f00a1d7042487542b182120ac272bc10d1cad1fde07787f69bc31ae46f051fd8b8e47f291dc47b07ee13ea91cc5bb22fd48de0438089205148d606a80d704f200dc23d487989b20b6c075449590f21252919c4e10ab922e609984fa90f322e443c86690c0a022c04287bd0f4a407c24b9231122d48be110828ca45b227c30e891ea45704cc193522783d215f245cc08b011222e482750258402093a45cc6050cd240ba43cc6690c0a022c04488790c3623ec817904e916b372c145487990f219a4302891f205e22ae0458089209d21e630288ab10f2187c47d90250b0a1f8c3e8889b111122ae3028089010a088414687510cd21a9a43cc605113e40942c287e30fa2226c43c48a7862a0d1a44dc21f0b3d21ee3138646892b21ec24a92270c0a0bb444d861d0c3e22d445c88a7204a161429787e311621f4428d8601a09247e224ad227092a229c30f922c892b180491788b50c0a022c04284950f421f5c9154601a45e22d4302808b010a180445384e1116222ac3d284972463100c8904601a44e1914333808b0112187c44d8601117122ae4128805244e191426e86a9115548be913861d245b226c176887a915748b42bb85130a4222ec8e988aaa45b14dc45586770d6548ae81288b8a44f22e4313922711361814045808501120a2c3a492298fae413a913c6050c3a22d445c90251cb21fbc3245225843a185c845522385a20952910c033003e08ca03dc07b000600447ff521f8662094a90ec20104a5486e307859ca433408c34450b78c9a42dc347521781f245fa733ce671e3548561f6842ea427134c320517f9be245fa8adc1fd22b5484630386110c1e2d322efc6830b1e177a907c10d060538261bd82911c11483689a8648a41707e416482429ff7040c7fd52098522169c118c2030461481e0e19080a40b165c01c43378cda0cda901c3ef08fe11ba8f1c3b9076e0dfc1bd4e138412384a693cd2704ba478a739c1ab1ce639ea900c5cd04a947fe8ff920113ae087c4ee5201843608744f351ff938e274c11089c88c73024c0388343067e38ec33183ff007118de31b80e90c71421e2c190c50c56421a8fec65d1c7647ee16882508163016c0585043880e410c2724e75810e047c0d58e74a3f318542ce514d8cde160c8a6868aa2ef16ec8bb51e9830247a28fbc0e301c218f28fac18f016539163078646866f3914359432f866e0cbc33150ef9dee1d1c87751f3865242627d8c18101e23ec28f8c13309f947be1c591c6a3db06cc8f5c50d028d47a6142809aa3cf0bbc1e151e5836246aa8f1c25b1a1139460c08e509d3b02240fe86c29ca303c404e41eb9d3a394414f81eaa3c31a3c85b8646a3bf0cac40151dd850a027a8edd18b1faf0f6c7eb51d983f2090a8ebc62b0b7d4756315839321a5474e3388688a3a31a2c7198322a39f143447f51cd83fa3a6a8e5c61704420c9c8e4d11f0b453a261618e889e4b096c79251c7903a3b4a8e2c1a503b5470e41f91c1a24e3b3a8dfc21f115d46f632a8322a3771ffc3ae911ca3731a2436487fca36f141442551b58f263a8c2e78ea9001a051a8d9c327047e1d8439e8262a3631614304859e978f163c2d64bbb978e2eea398c0870e6146be3c88732a35b160c2ce51ab85923d222f3c75d064d178e2f3865d0bc532d60d28cb4a3531c040a251a78cda1aca8d2c61f015e12ba71ac3911c69463e1f8846ea1bf06ac86f512f8eba0c82894d1290d1d403e11086170b453cde79b809c9be3005c003900e97c70e0c8c748f980863c6c461c4090f0e1b5a445c617225d213e28f884e8d3b1a041a8869c910f4494119484f9116137403a806f08d2221c718884f0be217bc48288e2910f23e4427888b09ba01d4037888708d20384068801b0052210c2f883030466238c17888c291f3213c037919b17c5221e26e807500de221a427c88b09ba01d4037884f110f2234231841709c2221a427c88b1072213c26e807500de11a423185f1121e138420b88f8909f087c26e807500de118c201884f0aaa37c27d1c3091f45468e17883c2a343141463f500187da4002693cd0104be349a6a3c21f1a3922fe17888be978b096412d8bc49a3b431488f8320991f0fb420348e3907220bc039801b005208cc42a821f1a05222e8cd888a9187096c685488b8a3e01cc00d80291096230c4458d47105e096c6dd8d1d0be208ca445c51f109601c44718caf1116323a8cfc6d7233b1e1c2034c8f918601c40398c8901c220bc12e8fe1191d222e039807111c6322428f888b0d760d44482918d8cfe38da6b3c8c5122608fc4464905905e463441d48e39096222c03a80730a0a350c47186bb06a2))) (q (q (ReplayFast.packedGroup 6 0x151401490ac8adb0e0c9bd87c50c421abc2b69078a6ff357c6c686451b314df620884f6a0f30e0c0b790391b6e41e283bd03920ee14aa9bdc51b262d4de62368602a6ef035406983b6a6eb16142fe537385a60eda70fc62721721a3a2b6d3170d7a0c541c1816f207214ac2a385450ada024c23d819b1c3e008c06a80b4a4fb1f3c93e4db78706059c6db4e378cfe1ae42908e36a6e314544d55249826613e2902c6652491430611092ad218116562ca9204a6bb18249ae536f882213ea9b6d25b21a5255628a8954a6d704cc9b252d38b0a1824969481d8cda20729b4c2bf02021d4a80ececd203a208a9b3c6f90fa2386c9abc327064204cc32b935709f54d9620184fc9b9b18246e652918c4e4a429b1c6eb09c94a860808740a523185c33387cb101e4a843f787d70c9209fc9a94c6398c61a3a877c2bb21dd46e633991b8a21f199c9484dcd8d12318e6e6910e8fdb318c3f652c38726189c96147bf819a1efc2a152e7862a4b9c45353618156067a9afc15b03314d76757910ea6b70bc432453598f961df48f35357880616829aac6771e95389e91e8e272575497e92f93538b0a17fa9a8c6270bfd4bc630392f0916b0bbc45a534f843a24da9a2d345077d4d362c5867d0c4a4a3611f85c089cf139c946534b82de14aa967c21f1a3b0c2468e52b38cce4b3a958d2b125654d2610f894887fb0ff421b53478cce4a829a2c6d10f014d0e08981f301ce13c26e2c46d1b894d061768648a16f0bb485b533f8c4e4c1299ec539232d44f689e85aaa677189c944533986660dd299bd3290a5541e61bd907906ed4cd61778648953f4ccc54f82f114554cce17782ed14bd4cc631386790d653d2e3e58f4a9c3f0edc70f532f89a211ea95cc80f1b82469a3a1c1fb0d8a1d0c77b4adb8b1e16ba544d2b915b62a22996c58f213d4c0635387630642195481050bba1761a2a144c2ed05110cb61848673065936ee17583be9b6f03649804025811e00949924cfb9b6e33ec2a98dbaa6574c7c1ba531787064c5a994c4d10a914c9e4b3851512c9492e332924a95b7186456d532586ee0de4048931ea647023c0488378a643033c06c81f322114c7e18d831d007148ce2979232a63b0bc44a54ded8cd237b298dc199033a04140f95319859e09e2200c40100714c5e886903902de14ac26893010a914c56270852f1d794c4e1fb847aa623147c27b4e9980d23a62987c5390cee189c35950d38c4e469a84bc58b0c62425c869530d8bd61a82556c60715594c2e0f283e4a51f19649475309a3261ad28a8c3a3062a4542983c21b06411fc63f888010d154c1685c8ed2a60718ac323530181ca072470f52838c364a0a97fc5390a2a0cda97ec6730d154a3e94784faa5f7189c2fe86530d694be610d92baa5ef19cc95252f5844244be336912ea5e714c42978a0a955b18443098aaca5e3184c3078ab6a25f3b4c6e787ff0cae44ba977d2770d1d4bb629c89aea5d70e4c76652e98442087c51545978d06165c33152e79c260dd2972c37b06ee0b6413c4b49843e28ba5a1cdcd0d112866099911c942b14bc50a4a0d843629ca504ca09141a14bc50c4a098a6614c45a44a03968614bc2988a0894032804595853314052806297853114014b8e29989d096872d0c2998a12a5c34b8456a853313c94b86297853113c54b7e56b853313cd4b76030805d09f54b6e18a86810cc51b3e367868a8f8f1f1c34752d9862a0df27d1c3931f45430e30490c3228d396e8a08e5b25a94b5e30b87ca944b088410f8a249bdf37bc8a352d18ec64b4296ac6310cea1aca8dcc30923714b4e10e8dcea5a3195419052cf84424a82966cbfd0a1a3012965c26721214b2629c86b2a58f1f0c3fe52c58b0619bc6e750478b6616b42129046a23f447c19352c3a3264a22960c315257f1a0c1a55095a12a1ad295ec22125770c2419052b18c124ac295cc60d0c162a0a95bc099092d4ad61bf831507460dda959d2b30c2e185455652b3956e18645a652b18c1a182c5544f3383a63cca957c3931e654ab688f8324a557131c2bb52a9898e11ea953c61522994a963349020a5470fec267847a88c3118402a8468a54316143048def0b3d454e2c2860922a54a7e24d84f69c6738cc347529d81ce0eda80ec66d2039420e1c29082a537049c09f5299882e04fc27d52498ce2492294bc2cf04f54a5616c929383820ed2814c15b20514a46307924aa51f04cc191528d89da03aa945c6b90d5d406e304901aa51319e41c986b49c470e447698e231f4d4a1e7678e331da548663379219247d4a168cb925ba4b6208a941c41922614a0610a85b0a37b1f2c37c87ff1c3646f4345527f9cb249f63f78646a32f19d48cb527b8b0a226a93cd0c50c9209642e052778bce1ffa93acdc1247949ce0118232a4e300a4070827aa4df03940f94e25a0523894765481d903a1a22936c627066d49ae6e092589c8f189c72352698c0e1fe2933c061095d49963b18322a37746ec34652638ec64472930d04f0c4e497e3ef88250d69497611585b0a4b7200476952598c56434a832c7cb20c93a460348e90a4af183c353502fa05e48fa92ac66d1dbd494e827902f8c0e40ba928c66d1b9d493e1678302a047408c82750558cce4152926c20905ae09ea82ac6090b0a4152925cedd0d1d492628a902095d3183c3038ae89f0b) (ReplayFast.packedGroup 6 0x213c289806523a61ff46e087ff0eba19c434380df00ea01cc038802706b20d548a885391d9a0cdc1c58623069e19842f488d9111e47047658133043e417448e450f8836187489845098b6e207424989191096213c032868701c6037c2a483550a26474c3fe87b11b8219c4332807500e601c429c8ecd066e0e2c31182cd0c6a0d3c18385090b7636cc5ed8ca90a1e11640d884f31b5e03ec4148e8a8b6f124c48c884b117a213a284c07500e601c46a18c890b6e142436448bd92320ca4454c68706a9213e289806523a61ff46e080e301be1524427851300ca474c3fe8dc100e601c429c8ecd066e0e2c1a286271195213e0398539109e3b32249c49309f121b63088ea0909f34b469d449381c6037c2a4849310da20e4427806510ba19dc28a8133004e006c09f9039238521b642781331152242446a886d117a44a246ac02700363e4a249c0e301be15240328133004e006c29c88a91f2614e4292846d09ee100c436830b06461d843e287a5092623ca45ec8bd00c921b6436903911a9446629787caa10f35d42dd8d6c9b6b05bc1c18376977b130c0fc93e0903b019448c881d117b1454425481d923244645de866b0d1220743ff875d231222f41cc883e917b037c6da802702ee421c45e518981c6037c2a485250056009c00d9188a233038c06f85490a4a2464335802b004e006c34186890ffe1ff43ae8dc12232462681c929908f5446606f8db5177a009c0bb9087232e2362843c0e301be152441c802b003600a4767813309f6105c8c44eb78ed2359a6dac0e301be15242934be7882e13ea5edc07500de2f6c2dd8be69acf0c2c1b24bbd977a0192696c0710656326a659c0f703aa2f2675b8f1a977b14e4425491990ba24568cd914b01c600ac489c47b0a49243e194835491ff01cc03886610cba0d2a473c75d06164a3c364488d976a16ec5e6406580ca223210bd353042a099c1574065a3ee019203dc2e307c1019603d80651232213c10b89130c5601d403888e7121e17c465991cf1b69239e10b89130cea18ac45792590716239c6b391bf210d239e039807106a20d12457c5830c1e208441188250f9e1f6c3689278842f01d403985ef0bc5019610b89130cde1a2c3fe8dc1100a1b443ee87ff1cb21d748cb862b24b206d44628065115e3b3c7658133043e4174487406580ca2454315866f0c0e48fc2c585ff26064c1425e85c103fa2ef2462c2ed0c264c1210bc07500e601942f185ed121e239c2f488ff0d06231448a8ed30ffa370440286d10ffe39643e7866d0c1e1614313907f21a64b4c8d893050bfe191c88c81b50a7e085c5dec10121dd239e336807300ea178c2f6890f0c1e01bc2c08dcf122a189c982825f04b22ef203dc8e705e201ec03980750bc617b4487860f0bde246498286271229192e34185e880f7239c17880d101c20c0c4898d2d047a4f8c48c866f0d1620143fe86d11b8201d4038806f232e18ac92c8d6919222f2432581b10a1a130403d53e385e201d4038884f0c5635a48e78c909a5b244c47382f101a2038418180730c5634b2729c0431ca5421e33a9086a3d301148f44ff3815e3fca9bac60926e94d4e3049352804b007401252278d7a489a8a3c609228d3b6e30d8edaa3bb03cc8ee500981e2402280fc52f203d4f1630e93c49d1701a47455005834e40120cac109032946d603491b4a7c316ec74f91769fff010c78d4f398e6e1b6c03c80070489202e79c85cf101600540028ffea7bf014c71752d78cce4b5a9eec6670f954f6e17d82f901d54f6628d857a9d83044c76053d785aa43329eac2b7056a0be413d53d3811a024c25653d18cbe04c29e7c70f0dad4f361c381e9033d4f2e1c88970a79307241da45e58d0617929e3c52f24094f162c982290b5949be06a926ea78700e40b593249a3f347c5f2825b1a914f062978a38a7730c2c9dc53bf84fe3e9a9dec6b11a1d3e760dd8f9d03e54ece04993b2a77707241bb53b987220d92294c5db0a514ede0b68526a76b0e2c1d94fa580923e929d9c3f7007133e62a886b10a9e33e29d8c11b028d4ebe16c827aa75b17e41364feb86963fac1a353ab97a2357c12e8d3882cb05940cc81b90261437e28690dea7530e441e053a788ee12a29d2c35f12754e8e6b893a19b2a1ac46cc539f82da46249ced32f0a554626292852708f605b46f94f2b82d2149a5e0c6832726198a528ca511e56290a5d6cbc1175a462467f4261843609829cdc21b1d954e4e18b939aa4b701cc070925a9e7b016c79e4bc1a7262f029cdc319007129461c9839914a14e66295819109f14e5e29b852495fb07141da463195fa18c457d5395993634ec6b08bd31ae6477c679539384be09645da539197aa358c9c7c25d1a794e3601c813b09f14e2e05784aaa05b19a48164aed87222bb29c4cd711abe0ef4678538785e228ea5e0cd2523122f0203dc0fb00da01ea9c2c1c706894e063409380a70704a4331538186320d1a9bdd1151da54de61789194a5cb0e4492c525b80e2037c1da8344a0d318448345079a4b6469a83bc6271c19385e26a84688adb472419044a1a62e0e0c2b686bd0d5e188498b851b262e0e0c35e86af03d215fc25084f688c311a423081f49b6f099c9bc456d8ada0c546db9317070605bc972803720ed36de2b68315262e0e0c0b7903906ee4b941bd8e171b6e)) (q (ReplayFast.packedGroup 6 0x44b625d912ca81718746fd54098c3610649e9540787323ac2a02c17d03ad500e751842ca8031e5c65f53ff81ba03642a453fd8122023c1c083789eaf0dfc1bc4815902a3d5c92250478c36411a93bd2771da54fee31388c4a7f3186c2d553f78c1614cc3e55265a28e430c3ea865524c94ab601a852b255a14925a1cb43228d41b625784ab080611b483653f587024fd413a932aa7eb00e40ba932488eb11d42a28524a4bb1874213925ca7e7041c05950fb8c0e43ea9f8c5310f9518d631a93a8a7df26e427089a68293046c0a450f98ce643e495d52e994762b8410e8a84941b4ba45068aaea7db195c19047b58f1a1ed29f5c16f25694fa6307912ea7cf3d6442753e583d215ea72fce5f0b394f662519012a7af06c49d853bb81f63ffa6f7c6091bdd4e0e4b78221137d4da60258c8ea6bb0c2c1348368a51b4d7483f50bb843e4dea33ec67d25193b662c586252175098676c8260a5f71f0c3ad421785c6085a97ac21d2361481e29592070a494ae610f912ea473186c21085aaa42f18742d64d2b884213da682c4d927ad2eee0e193ba976734145dd8bb29a0b341412e825b1a193416682825f1a5547262a981d8a38b019c07c82bb019944ee356819aa25700dc017802900420e0c995506780b2419a75fc66d2185307602f84f6963b136475f4abf963a2afc60e50118c5619d47064ec181220b6c7604b1d8302307257dcb1d07322bea785c4c32471230e02183ef090e230c701c0ef00f132fe0d380ff0ded31e616d827a8c9f181c32787df0bfa4bec32886d28c9f20943de864f0d6931de68c8d6304b234f2639d1912275309e26183ed27c13076613817b18392f961f681fd17bb130c9f04abf82fe32da3f8c7f10c992a3e5ee8abf04362a3a5eec21f043a29f25cdd12b01d52e5612e8c32878b01041e24b8780823c6a3abc1d90e521d5a192d1c906491ede01e809a83bb047c0a340258776152c01280f103ba1c9c36c8b9b03961af45c384f50afe485c2278439279e152c1dd81dd0e4e1edc5ca8be51cd62f72638d383027d2f7e6f59010973b047c0af4b9b83962e1c35e84f51e2215ea5ccc38703352e5e1088276970f072c35e92990d7a2e1a5c8c1a519652e1e0e593d90ac613e228cc2090b9a094224dc49b26d108d62d38234878b097c03c4025878a1ab497a86bd03964ed40be8c77004a0f941f48f0b0a32113c63c4519a76a017c0bc929a804b152c0789217276a017c27a8c7725ea0f1435686050d7a072c2bd84cb030a05f40bc8085022a103421c8025279e1b6c94d83bb0e52076c0d38519079631ca28cccbf18e10096012929b1735009635e81cb0af6152c01283cb25362e5a012c3bb172200949038e03170d0096012851901be070c9924b9197322e44095813e8a3304542658f4f034e076c39387290f6e146415c82c91ebe01c45c5451980da14dc06684bb09862e7428c866525712e765ce852317bd31de97a93b509ea017c0bc92170776152c94d8c769cd7141428b4c77834a05040be80f118ee076c39386d90f6e4f3c28b850508722e6a1e2d2f50d7a072c9da84f50af6017c0be817901e2485c1dd854b2056481c35784391cd631dc1e291c50e4e1b643db93cf0a2e14145cd4e6b82f2380a65fc1c707761ca40ed81a71cd632fc1d3910d1fb50f161dd817d02f203c45c393cf0db61ca40ed81a718e20f14639ce0318e54f8e1f884bb08594f3e01e8f1a98ef03c45ce8c77007a06945e481daa76b146c27c5369898e4c4a98dc46d0a494bd60e586bd25310d9604c895c861f0c3c1b252ad838605da955c1c702ad4a6628d857e983302240438c18a4ff12e42618c4e8e8307ec13f87409ddf06947778144a4f3022415d827f0ea5485e0e586bd242d403e956900ea47f07e4122521f9a660cac6b6521788a211542bf51fd80a608cc116861d0b5547de4b3853912c9473e35c857e9f4303fc7d051c384120b5c12751bfa04a014c06a81f4a37309540728156a3374c6c0dc8198a327133c1fd8436a313004400b8e9aa27349641789192925b264c0e9892ca2630b547a08ddca18b47f487985b0a1170fdc997455d898a12e42ae507185be0952832c5452556149281bc669237108d60308234a03b145480e4f998a4e14ac1ff932e9f27184c97a4b0f8c4e469c9988b0e9e8f18ac8458db30f9e0e2c3f791389d6f2c941cc8b0880f70ecc982838b00f53a8625b81b526d10e7e0da839f1a8536ce92c8eaf218936be332853320c916fe313866d0cca162c76983b320f24c143ff8805036a0b9c1798e590fba1b4481b923f0b7e4c0c25e806d07e21bdc3cf9065090211ba6a1c101096e1d4a10bc5850fa61f7c10b859e9a5b189c9da83e505c64c12644d27f0bf92f6e03093b2893b127483849f98b76361248ec2bd242d246613993169213019c74248f39c76094a46cc03f023a05ec07b88d582be4f3c78d48cba43e10dc1fe80370676094a45ec4c11f6522de25a85051f65228e087806f039227e2447c09105ae03aa427c4bb07e210aa414c5510352491a40ec03f1e8d0f261e983c90d5d1ec60d98f988c6b3adc3be45b79a720cac6b8450981f201e2249c6712381019640e806500ea01cc03884930a26246442591d30ffa370428485391d9a0cdc1c586230b6e228c1a786610bd2465c45b45098a12207424989191096) (ReplayFast.packedGroup 6 0x143460281c317d642aca53c0871d1552968da8e91011200445f984330b6a43da853cc07170203dc072820122e243b45fe85b50b9a30242619001214e2feaa51ce7b17d552868e1808917e5527e1488300a93b0ca4127549b81f624220a1c20917e602241008bef17d2526c16e850d180a07240fb85b500ee527460484c3293e52845ff8143180242d408a8bed17ea097c74354a1849a082410582dd0392148c8f1549f97de2fa42868c0503ee00bc014802101d6132c2688c0117fe050c361c1f51701050e1f8806d00823cfc365878f02861b0aa4ed47304122fcc1008bef006e00bc014941f17fa14342828c05180613646f381c928f63bb42b18116a93708245f9820117de00dc0178029058e3024a4c8de7180a14345fe85dd283d52661638c0905762fd4a39947aa92f07140ac5495857e0b345fa8c09022a13347a75493a3862fcaa48c24f00660552a24c2d121e609548518bee9ecb04447b3422589660fbc238401d980e112c5fe801d1812524411284b52855089622b8bfb1eca2fc400e8c090a3251247d982250f2a2fa472e875506523d8c5f781f904860964a48cbf724822fd2a46d48d18020b5c5f9808905a22fd416f8c0900d20ae43cc872301d203943588c050a92152c2b58bed291f0ef40ed548d85a22fd416f944ea91706c4034832b1b7a3aa475a8735002609226dec00d001e36f291fc25b247d52261de87990e461bd41f383290672401c7bf8be906b62fac745942902325182a43c1a5034e52165f4948386822fe2a3fc12d0cc551ee08a8c0128fa03b40868b81022a30040888bed28f62fc406a948317fa51fc128548382222fb40868b81034a02240338115180203b4405850d170e301436a86d90f3251741638bf929033ebc604547f806e035c21b547d896612d45ff919317f951ee04481a50586096c7928e8723560ca425b84b917ee2fe46028c0928f30f2c78054778a1a378aa3ad43d1b7e51ce2e68c06a8e33004a37c443180d51b66e3944ca8d7024c5ff8c0708ba3004225920117f951a6037810d01d5519e5f9946585220bfaa31c35b28c305e40bb545f834e0afc3cc545d81120b147544e8f857a0b0c5fa8e8f17e5158e2668562a8b742d425a84b309722ff45ff8c09260e464a851c25b17ee0ce45f843f987f2428a1e2c073078a01e45f7803b0402010c01c83f917f551665fb944586722fa2900d44524022fd2a22d445180a115c85f8bfb021a03fc259845f03ea300c00f8fb50f5a3a8c45b8f0f17d1511622b90bf01fe12cc2a984e50f5a3a8ca22884ea8af18fc6045201a40206940d1945197d2512e8bd8beaa4031464036808b096603fc3cc87a908be03fc2598c0324023ed228cc2b905760af41608bf317e21464604520188ae42fa828c1b3035e41445f44fc18c8a2fd273ac10b216a2e0412f8b9b80825102125c24b0416082410082ad07020dd47e0820904020e0415a861f055a2fcc125824d0b6a00dc019802f00e639d460081151ebe4aa45cd8c0517fe13340ac8c0917d217e428690e49ceb08240198bed04fa2fcc126835b03ee12d407f920118120b1c73a520184120804156824d2402301aa16c3cb17ed39d603680891dee3ab437781a51bc705645f448a38896301a396c4c111463012112cf6517e20af4036845f08ae300c5fd83ed17ee3d8c6f18bef007611740fc8259180212d408088b71cea1e3c3ca8beb1d5a1cb472e824306520cac5fc8225079a42645f94f65803a302416f85cd04a200846f1401d8c4600745f48f65285a2fd27b2c45717f6130ca258fb30f2a39747b28bef28a20b44a2a545197e20b2c2dd81f904922fdc19583d91f8a2fe200ed42b1812042c0dc944f17ea378c00e945101d25156773945387b22fdaa28c06f1e9e1bb45f88e5717e5513e3228c08a89b1914600544b88be300c282944aa8935124a25cfe517d1512628294479806115427d54458a02510e22f8c02a88303ec03c543f86722fdaa1ec33317ed50ee1f883ef17fa10fc5fd51cd81124732a1cc329286f2fcc84c8bea8ac7158c2a454358112022c5f98bff098e42b2a19c45d180d50c612e942f980e2e04a16c64528571174600540182020b2c12e8f0a914712ec25a8bff1802024c4514e658006003c73253078b96301a7a4cf4917d149fe87b8bf2a0a3426c5f54e9f8342055a72bcc0708ae2fec225845d17fa49fc2dd83ed1d3e115c5fd8089059601ac2dd881709860fb4194875517da2fdc72b8bf908ba10b4a008c00844b07ec13f82251dee36ee8288d668eaf39041de81a70ead31861518f3c8b8717242e14b198712028c0cf4afb9b761dfc9834abf957e318257ccafb15f20e6458d4afb87260e445784af395f60e4c1c88af295ef2bdc1cc8b18a85303dc0ea4c6da85231b42438c00a853123423f8bfea84f0694282814aa84b046c745540f8112503a77fc0ef1dfd508e3d5879108e150861948816a83f135c21b541da1ee43cc15a541b8de246d468cc015085530fe68c8d3d04b62f525cacc3f172a2e129e5d3cb12e533966728ba8a8330e441c98aeea82f250c49e81d3124950560978176a82728dc5128a608ac313842b0523d811a023c5cc50598a364162639cc732479504604680910d521aac15a540f858a3a2a8a9c66722a5503630f8dd4806300c421b50bd8c2642f2799c5311e65)))) (q (q (q (ReplayFast.packedGroup 6 0x399c0dd8bed01022fc403581a1059203343948fab17d2071c602855303b63fb606980e507760ef41818bf49f5702045f8806b1d0e300411e8e6703420b247548735065609240098e8a9ccf3a1c600823d04162ff40408bf1010e03045f581bf0382070c5f48bf9180a522c28185d18892300a126ce87180208f40408bf1049a021c001800d17d606fc0e08be917f2399c7f6424d980e06ec5f68e87180208f41058bfd01022fc41268c090b9610f45fd85d105920b0c5fc8bf30392484c6028fff18da154c7d545d184162ff421e8bfb1d0e300411e808117e201ac0d08e52849b3a1c600823d04162ff40408bf100d606841658ea90db209067ff843d17f506ee7438c01047a02045f881a1037206dc0dd945917d108f607d80ff049903661058bfd01b2228c5c040d9a14e02045f882c9048208f45fc85d101b1429e1058bfd214e2fec8c1c43d180d429e0408bf100d606840218fff23061b5411f87010f32021c0068beb028a06fc5f44431888e301a105ce87180202045f8806b0342039c07284b504162fa40e281bf038e06e45fc8beb180a2fb4164808701fe3aa475184310a02300c8538c091e3a10b41f68c0708a62fea853ce871802429c5c0808117e201ac1058be903722fb407f84b5037e2fac04381a1038a2fe41648ea90db23a8c2dd90e19e360024216443181022fc41058be9038a2fe416481a1037e2fac0438e87180206e45f680ff00d612d47548ea301ce039421850a79d0e300425a820b17d206fc5f58087034202045f8806b03722fb407f81c517f20b247548ea3038e301407380e52416300c2808431886243842da945684173a1c60084b501022fc40d090a717da03fc105850d180a07240e1945997f22fac85582c90656529aa23d20b1701509e79d8bf284173a1c60090a717da12d407f880b1702082ca23520b88be301a853ce87180212d40408bf1003a06dc0de81bb17022fac6028bf901f6143440c420b9d0e300425a808117e214141058bed003a06dc0dd8b8117d62fe407d8818841714147438c010ab6082c74ac70b0f76145a743ce87180d082e0408bf1284e082c8534e879d0e11745c04e87980e3a1c5fc81bb038a07040e48bed17d242ac60280f7089e110c5fd8bfd0086399c8f64e87980e02045f881a101ca0b2474a8be9037e071c0dc8beb180a2fb404380f71d0e2fd4a2c94a30e46482aa51c08117e201ac0d0879929231304a3ec44317f951661dd8fe09d0f3a545f481b917da03dc0e38c05180e02045f881a104ba0ef4743920b83b6154477ec45918053a1e74a8be903722fb407b81bf17d6021c0e38c0501022fc4164806b03421c8c39487991e7213042da8e8717f93a560408bf10656068474a8efd02962fac0e18c050a061434601844117f93a560408bf10656068407380e50e12173c72e920b04b609745f78bf517ee3fa46ef829117da2fcc07b808903fa456c74a85b51bba3022905c08117e20cac0d080e52356482c72a80f917de2fcc5fa93a585223fa28c1c08117e201ac0d08e85010e2fac0df81c1230547ae108827aa3073d245fc50a786562fe278bc35b02c53a1e25e919317fd37d607e80f9049b2fb400e8b80841706840e281c103922fa485591eb180903660e281c129462fa2040c08101ca52445fb408181022fa478b8c0901b20934743820a81b30364603414fa87a2fe206cc0d90652053c5f4433f8ba60942126cbe9010206845c0820b01ee0cfc126814b0ba3173c36d807e84172fb40dd8bf9037a301410594b30d623022105cbed03762fe40db8beb0102082c10493a517e50cfe19f8b81295a174402090a717dd17460408e8701ee06842e88079001a43d22e8c0670102068407b8e871e3e3a145f582cd03822fe2126cb810102039460185030a0a30145fe81c3037a3c645f58bed180e302407b91711d0e3c7c0208bee81b3034c07291828103034c07280d923065164126808101b10cfe78b8c08849b0394127802101a607d406c4081810216d460385cd0ba630245fe845717f60ca400e8bed2856130c1f680ff294a10b45fc8793038207242e790ab0f623012040c0d301ca0204128414f803a2fb422f8457089611746018bfb17fa3004a138df5116d03660d080e51702036487690f704aa2fbc78b8bf30652097c8518c0901120b1c5fa8be917ee52e41998fe1295230045f6947d01f606dc8558e8a81b3301c5c080670342034c07285b50b9a174c2e88c0917fa130ca5a8be9038a06fc0dc8bf917d62fb4166808701ee40043778bfb1d5a036412791c303ee2fcc135827d05da0c045fa40d981be036412690a3067e053c1fc8beea96b301c2e68c090ba62ff426194bb296a30140e481bd296d52ee5c080d301ca093c1008bef04be2fd418194b997022fdc12f8bf507b20f2ca5bd4a917d952d65fe850d0b6a0684194814b0e161e5ca5554b381ca52c6a398250a42b48545fd53a586fa4e9278bcf17180d52be3588c04a9230ce4a4854ad898612e45fe8441180152ae28684309d0f0ca48e18bf3058e0224072824f04022fbc010825501a607d45c08e87180e130c2e98bfca953301c5c080f717f20684072806729520ca481291c304aa2fbc5f985d30b9a2ff460484c328ba1b645c354a9980e2e0407b8bf901ce2fdc78b8c09294a2ff42e988caa94b068416684c3294a) (ReplayFast.packedGroup 6 0x13642698c0517fe06bc1f880cd1d521bdc74d8e7f1d461e7c2dc85bd248a057c427847308de0d842fac5070bea374239dc1fd096204ac5f580c522ee16ec39d91cd0f2e06bca018c0507e213445ff541d825608f460084cb098e14b23a2c3dd17ed1cde13c8bf90e6e2fdc19a8e9e8e6f12c406b827917f2053c5f8806b02562fac04380c5019a1bd47548e7f1cba3a8c39b8c090e8a133c5fe85bb2806005c8bb943117ea50b41815403896210b23a2c12b17d6021c06284b1029e2fc403580cd1cfe1cdc6048ea91d4604640198bff04f60d6c9228c0509aa2ff42dd83f108591cde08c803309b23014704924484f304ac5f5812d023200cc1c587450e6e39fca0184d9180a49141af8278a8071d1409694030b86301aa01c63f0e891cde3a28e8f02562fac0d6814f17e201ac043812d018a033439b84b509662ff45ff85d523251cde096874502562fac0d68087018a053c5f8806b1d1e03340168027010212c40759403180a1cdc1c5803318023d7c0878bf51702097431f85b51d1209e2a01c4b709824eb6a388bfc9d1f009c016808101da08f407584cd18011d16013802d010230243a280ed047a03ac60084cb295d09e613c8bf28e8b30240958beb035a0e2c0a78bf100d6021c09680c5023200cc13c8bf303fa0d7c3a282710bf22ffc9d68e8f01994eb601a8027005a020425884b908f6139c600474582321d14747ce7f02c509e613d917d04f1053ea1f814e9c130d6c13d47178102055a362c03304a1053e019824e818b031415c8033049e03143628c09059a053a362c0c5057200cca58436ba2fa384c1be40c585722fc41658c090c7a2fc41618bf3057200cc13d82cb1812134c5ff84d717fa0fc426c8c05004e3a3c60082c317e60af45fa82c917f203140608119006a007c016835b263e0dc41b58beb248a1c4438b879f24062fec7048bef03f21b140208b8108ae301a747c2cb181202042668e8ea74b06d474f833517f13bce0d981af28a1394e03384b7047a394a636c4b909ba2ffc6368ef30bf20fbca1150bf806e10dc8c9941f096213545ff8c09180a4e945f8820917e617e46038447089610f46018b8117f642fc2a783ef284637fa9d2c4d5180a12c46038447089610f46018b8117f642fc2a783ef008637fc7c287ab04b61e445f78471040617e45f9527f8be6301a2cbc3170b2d482e25c84c3097e30045fe8bff01262032781c1a50232001485594611e0546d60d886d900d208f4a2e8bf30daa00343cc82c917e251cc87b4f19836201a411e90a7219e1b5436c878d0e02051400680152146302478c8bfd096a1feca2e85b524fd433e11e8f1aa14f06c4034823d000600240028041028a2fbc385870521e61e5c2da87fb17fa177460490a389720b347544fed80d62fcc04486d50f323f165fc8fab83622fa40d6944a9d3b02040a94e878daa1e3436b83dd0886113c5fc8bfd17f60b241f6890117e607f474e81191d0e0b5460484c30b7610b2743c90117e60f745fc86db0e521b5439f80811fc23fa46ef83bb04fa2fb477b826b034e0d6c5f5946103a9240616793a48a13097428441bb8b6a06ea2bcc62b0aa6072c29b8bfd096a1374603845f180615e4280862f12023a1a31ccbfb17fa0fb425a806d012608f404084d11f5630247e28bed0c7201bc08694691e9e1bb41698bf117e62fe42dd81a72806517231cc09309a23eac6048bfd17f602045c08fed0b6a16ec5f890f305a23d3c5f7806321ee488c1288bf3006651ec31c8be89fdb12d411e90009f8b1374040801d0222118c2b3945303e53eae5fe8bfb05aa3eaca2a8bec9f57020426882d528d22e0425a823d1f5616d48004fab896a01b411e92131f5e2fcc5fc8089034e0b147294f618b96464a779c23d09ba2ffc63684b309c93bbe1f684c30b6a10b43cb86df00863a9c5f68eef17e22f94a188bf49ddf010c1f684c30b6a10b43cb86df1dde2fd407c8f1a9ddf010c7538ef317d93a9e07b8f1a97cb00745c0811501022fc45f2825b17ee2fbc86783d905430a941508f6097cb2fc42da8bf71bbe433c167827d17e61fd45f285f917f6126c5ff4e959d2a06d40d48bf917da50b47e24e95847a130c03682c7011203343cc86f70b9e1b543cb8e951d4e16ec5f890f324462fbc194804100f251245f4850d1a321ec2753c089058e130c74a806d047a1bd472e86f70f2e020436394ab17d251245f8942102ad3a56036823d0dee1e5c04085b50d8e52ac5f4815302ae0c64851932d24422fba743c23d00da007422b8bed17f606a47534ddd85a20c0418184d104162ffc79f878f0f223774733c81b17e537762688bff1e7e1e5c36f8385047a0a448e18209052e2fbc9ea8041074601e45fc90a3059a2fa40d886ca8ba32fcc0fb824d858e4eb2105c5b504162fc4168922306060c041c2941d0c3a17cc1a88bf6841716d42dd8c0909b237720ddc5bb034343dc5f840d9a36a10aa040ce87180208f41058bfd01022fc406c84b7180a071c0e481c317d22fe45f5832b03422e0473d85cf180e1b6c12041a184162ff42e8808117e23a1c60080d9096e30140e48bf9038e2fa419581bd17da070c855823d0ab63fb477740d99d0e30040d081bb17da03645fc81c5038207245f490ab180a154c1268c030a063a540a3424d849a511a06cce87180208f406c824d1702)) (q (ReplayFast.packedGroup 6 0x2fc42dd814f17d20464013802d01020cd438a80ed047a37d412280eb18022fd419584cb098e2fe45fb8c0517fe0f2c7c588148e2b01f45fe84c302622fc40a78be90356021c03480c50dea397438a8bf528620d848bb8b81000e3a1238ac14f17d204c45f886c517ee0cac5fc833501021cda362c07d17fa130c0a78be90356031404380690dee1e5c37a8e5d02622fc42dd8016866b01f45fe84c302622fc42dd814f17d206ac0438069018a0ca412282578dea1bdc72e8797002f092400b842c848b01f45fe814f17d20464013802d010203b411e80eb1802132c2638c0520162ffa098c033048a04c46fa91fb17e904c60ad8245026200cc12b82d705ba0b445f98bf917ea0cd42184257848a1b12098c07d17fa053c01984c318120b7c12b831902610916019824505ba1c4ea1e824e848b053c0ad93d10066301c122823d1bea30045fa8ee105a211747f0831906922e041ec80f717d9091660385c7006a007c013802d006609145fa8bc11dc109165fc8c070b9a3024122807d17fa130c2188bf302ba0d6c926415d80fa2ff40a78be9010e06ac08c80c51d6a1414601850d180a01a437a83e70dde1c3c80283a102ba2fb41dd81791ee110c603e8bfd029e2fa404381ab0232031475a85051806143460280690dea0f9c377870f1f7e0d7c7bf8179200a0eec7b88bec848b01f45fe8c090986053c5f481ab010e01a40628119065217145fa8df523861bbc5f9870f06be058a120c4c9180101f64518b81086216d41208329029e2fa40628027005a1c545f8832b17f22fdc03e80b9036606940d58c0517da2fac26a83cd213243445f98bf503fa09741228e790daa01fa03ec14f17d2090438a8bf117ee0cac5fc88a317021c4c21885b506520314040871700fa2fd439bc3cb076d01f64518b810e2610c42da80c51bea0974732807c8e2f0b4c16c8bf517e637d412e91cc8e2b10c42e98c068e2710c4a378c0109721c269838c088beb053c5f48027005a02042fa4431806a10c421b45f59f6e04545fc8f4f06562fc22eec6452901170e1b88bf28863053c5f480c5023212c426a84cf099230145ff8c010366022c11e86f10992300411e814f17d201a425884d5180a06cc06284cf17fe022c3cc86d50a06300c21d844917f63ffc5c04241829e2fa40628119048212c426a84cf099230145ff8c010366022c11e8eb50a0610c460142418bea173c36d88a317021c245f885c317ea37d412045c3806602042e182d10bb91c264518b810bea173c36d87091cba0314284824117ea02f42e142418482301a383c70700f1142612e85090e0f001c12145f5829e2fa42fa80c903562fac09794710b862fd401a84370baa513a2fac14f17d204640a245c3829e2fa403480c5006a17d416882d3059e2fc45fc8bf3036202242e18ea9047a51c2361c70722b517d60a78be9018a0464013802d010203aca3480ed02222e045f681a5028a3a2c2e780030db63c6a2eed20b1812177412845c585a200cca4e45c38e6a3e248ad43358652094a17ec71507ce1d1c388873503fa0cac135824305d63dfa0a7c14f066a302416f8bf105fa0b6c5f9801f01aa0b545fa85b91caa0ca438b45b984ba1b0a17ec14f066a30240958beb05c22fe416d8bf306be0bf408c837d8b721cca19ac2fd029e04ac5f58087025a031419a8bf5059e0b445f98bf10b860df472b8b81180e17d42e28bfc8beb2fc403584c30dde08f407b8c0117ca2fb21bec14f066a2fd41688bf102562fac1698bf9059e2fcc1af812d06fa17d45fe85bb131517d60a780e9006a10da2e1c12b17d6053c19a8bf505a62fe41678bf306be0bf408c85b98e1e058a19ac33517e22fdc19c8716866b50c419a84b909864eb2296d46f17f90cd66fa8335285d0d86322942b180d0cd617e812b17d6021c062814f01d200d4040833517fa16ec7ea8e8c866b10dc2da807c85fb053c07480d502562fac09680c5006a009c01680b9035e068c0d68c0517da2fe46f3801d21a20b746048b8117ea2fc412e82fd1e162ff217ecc070b8a10da0a7c02d004e020417e80eb029e2fb485a836118123d947e0414f86c2302401680270102053c26284b9241630146008bf528da139c874427984f22ffa0a7c12b17d6068c2968bfd0b722ffc0a782798b6a464a0a7c14f17e201ac0958beb010e0314016802701020bf407580ed019a39fc19a827917f2046474685bd86523c5c1dc452d86c2302419a802d004e020417e80eb01da09e45fc814f17e204ac5f580c50b76130c2de8bed034614b22dec0ed003a3c2c5c045b988da04ac295452d810e3a341948f42866b00b4013808105fa03ac13c8bf9029e2fc41b08c0928622fd45fb833507964dda1b0c2fd180e04b42e1863e85fb09e45fc814f17e201ac0958beb010e04b4062811916be035c258941d0e6e2fcc296871317fa0bf460484d909a630145ff81af07e2033475486f71cfe3a8c3cf924502be500c427847308de0d842dc85bd0be90bf6a188bf517ee3f341e58dfd05f91c4e296814f17e2507439b8bf303fa12c413c8bf900d604ac5f58087018a046426a84cf09ae30145ff8c09035e17e437b87130f3e0d6c40f943b170209745fb8fcd17e914b6095873b17fa1354267852c8e77053c5f8941d0e6e2fcc0fe84b100d604ac5f58087018a04645af873b1812) (ReplayFast.packedGroup 6 0x2ff40988beb002e130425d85b91809005e00b823b17d9005e03e8bfd0b8a2fc40168027046e30240b18c051a0a2fd412b801d170224742da814f17d203140348017029a091419a8f9b03623ebc5fc4257846e30242e28bf102c63014013802d04762fb400e8d05170209745fa423b829a0cd40b18c05048a005c0a78be9018a04640d286f0846f058c602814d048a005c0988beb00fa2ff40a78be9003e009c11b8bf51ed2300411d8bed1016381c5c0423b829a058c602823717ea005c0a78be90b8a2fc412280c500fa2ff42dd837c846f01f45fe85c517e216ec0b18c05029a091400b814f17d20314013802d286205740d28bed003a40345c094011801053600b85c517e2058c602813117d6053c5f480c50232148c5ff808b029a08dc60482e117f206c47a24237829a04c45f58163180a148c5ff80170b8a2fc403e8bfd029e2fa406285bb291643945fc85f905b22fca0a6c0e9002e058c602814f17d2046405c823d1bea30045fa85f505aa0b3c0a68c0917e61c0c3c885c6802f17145f88163180a01f45fe8017047a37d41228c0117ea03a42fa82d5059e30245f985bb22b646bc2e3401780fa2ff40a78be90a0a300c2e28bf102c63014013802d002e06940d88bed17f200742b383611702302411b900d180250045fa90cd079e45ba11bc0e91dd9005e2e28bf100fa2ff43838bf9002e0b4c16c82e117ea2fcc604808903fa16eca189180802f1b0c0a78be90b8a2fc400b8bf706521c1c5fc807d17fa14146018163180a04c45f58069018a02043778ead046e095c11d871517ea0f2c84c83af17e60d6c77b827d05fd1c5612e944684af17145f8813117d6053c5f48069018a00cc8e68e9b17e607e41b88e1521322fbc864827d07761d4c5fa42378b6a16eca40401782c6301411b825718120cd426c8f1d002d1c1e0a78be90b8a2fc40628119065608dc19a8e8a8d8b1c1c3624017829e2fa406280691d521cd475185c517e201f400b8bfc8d8b117c5c042578b8a2fc403e8bfd029e2fa403480c50b76095c361c163180a04c43618bea846f058c602813117d608dc361c08b0b73148c5ff4237846e2fd406a85c517e2053c5f48069018a007c75487350d86302416d8bf30b723952361c07d17fa03142dd9431048d08de2e28bf100fa2ff40a78be900d2031416a82cf18122fcc2dd8089046e456a2e2c163180a171416b8bf305be302404480c505a22fd46fa814f17d201a416e8bf903621bdc3cf85c782622fac03e8bfd0a46206c5ff45c5806a007c013802d0066093c1288bc10b8e301a1b0c4d91dd90916013802d010203b411e80eb099630020b1c03302c62fc41b082dd293a058c5f8836105ba053c5f481b300fa2ff4286813117d6031408c82451d6a02245f985bd86e24932122c03304890d860b18bf100662fe41b085bd1bea2fd41688245848a16d412845bd97f201f45fe8119029e2fa41b087b10e0a058c5f881b30a1a01a40628eb528ba2fcc16b833486c3058c5f885c517ea37d4194814f17d206cc019948d049d058e0a78be902c60cac3618bf882c70d845fa807d17fa058c60485bb0b7a053c5f481b30a1a031408c82451b7a3ad2361c36117ea01f45fe8163181216ec2de808106521cdc5fb45bd80fa2ff40a78be902320b3c1698bf317f20cac36187b088631d145fc437da9162fe45fb83cb1dcd058e1b08bf505aa058c19ac13117d600cc044833517e5058e1b08bf505aa3a3c0b14361829e2fa40d9807d17fa143406281191bea0d845c0801d17da10c460486f1006602245f9837d18f110c66fa814f17d206cc03e8bfd0a1a03142dd943102b90df60988beb00fa2ff40a78be902320d6c1b88bf906561ec47b7900686c337d40a78be9036601f45fe850d02622fac062803304ba05742dd8c0902c602245f982db066b05d413d4163829e2fa406281b300fa2ff428681190de1057680b9189086504c60ae8bf9005a1b145fa8163004e02046fa843101d60cd4604813117e2053c0ad807d17fa2fa401a801f06fa12d439690b517022fb440183291e760d821bec15d17f21b145fa8163010237d40a78be90356021c03480c502321bbc38785bd010e04c45f8814f17d206ac3628bf51bea0df42da807d17fa031408c8eb51d1a141412e9447180505763628bf502622fc40a78be906560572362c335181204c45f8814f17d206ac043807d17fa031408c8027005a020416a8e8f086203ac08a8c01096a2fdc86f8e8b180a0ca4195947917f110c619a8c09029e2fa40d5808700fa2ff403480c50962134c26c86f717fe30143cb86c486fb0cd4604814f17d206ac043807d17fa01a40628bf51bea10c437b879706fa134c26c8bff180a1b161f8850d08550df6040833518122fd40b1802d004e0df2218cbf502c60cd46048027005a0204258837da2d203aa1b0c3b9263e478a17ecfaf180905760b18df502622fc401982fd086205747048bf285fb01f45fe814f17d2009c0168081096212d40758c01021e42d45c091df17d9058e19a8c0902622fc40a78be90356031408c82e105b62fe45f9835f05fa058a19ac13117e2053c5f481ab00fa2ff406285bb09860cd41be8bf51bea0d843628b8106561c5c5fc437d866a01f45fe813117e2053c5f481ab02320b3c1698bf317f20d7c195837d102d0cd603e8bfd0262))) (q (q (ReplayFast.packedGroup 6 0x2e0411e803100ce0b2c105825b17de2fdc1ec83cb17da2fe40d383dd17e63fb4a2e8ea321c108dea168bf8841700745c0823d1e1505368e18e4b0569052e5fe80e902960c0425880e9003a2e040338017010209f410586ad06060a5c1528bf317de02240fd825b17e22fdc6ef83cb17da067c5fc80f7034e053416286f524463b843a3824b04d60d82105c0e90481052e0188bfd003a2e040a58c0104163f247ae84d317fe3cfc3cb86df288201045f782a5046d082e2588bfd003a2e04018814b180208f43608df101d230248bb8bf104162ffc2688c051d2a2fcc8b68241860608de7eb8bf6841712c45fe8031003a2e040a58c01047a37c43608c0922ee2fc4603846d1bba136a0a5c031096203a407180dd010201fc7af84c718120c046028bff04fa052c5f8820b17de24045f985f90fe9052e1f8824108661e3c3c98ead0b9e10d41948333046e052c5f444359dc2470c2e84241802e02042ab420b87e22ef20ddc50b17f100c61058bf100623d7460485bb17fa082c5f88c0700623d7460482cb0886111c21e8c0117f606ec04080750dda2fcc60185b5232630040408c6d0a96156c0f98bec837713542678c0517fe022c21a403184162fc4603801d170200c47e4830118120ae416982cf0b762ff421e8bfb0086301c00e8b810886300411e84b91fda018e75381ba8063082c5f885b5180e020417c8241180215e45fe807500c62fcc04482c3086a301426a803101d510d621e8bfb003a2e047798e5280c7301c21e8075003a005c04082910dda018c21a90bf1be515e61058bf10b6a16ec31b8c088483301c03f8c090b7651f2105c5b5180e0b4487990f72446082c6008fe106020e1415a861d24fe1164718420b8b6a301c87b8bf3010218dc60482d1229e09045fe801d17023a541058c048aaf2fdc286944528ed090616882470481146671d82508a170f3c5f6405580aa07d200ec01d180d10c65fa8bef07bb0b3ca4f43c5860209f4126401d803a112c5fe401d878a2fd428c845d180208f400e8bed02c62fa4a21835d896a0694282835d0022506a1e2c01d17da51ac1e283dd18110f1622e8c01003a2fb404088a3078a2ff49008bfe87bb115c22e8c01003a2fb42258bfd0af24804602863917fd0f1626982d528d10d860bb8bea86bb069428280d8868712d47c0433f97fa2fc415e806d047a12c400b80810c8a302426984d917fe301404583f11de61bd43cc8ea91cba1b547518c07085651dc28083290d8a300a0fbcc0909a62ffc26c8c0507e2022c0fb806d047a12c400b808116be08e4100820917de2fcc15d827f066a1bd475490ef0e8e3a8c84e842b085a17eca3b850b0a0e143432d8be906ba520a19ad051066706cc0da9484848f301c85f833e829b2fdc1998bf505a20b14044948701ee0ca403980810672091c5f48c01029a3a44a0790ab011e3da440692cc829b045404084b1029a3d3a199c2c504ce0224a4380f70652019c04082e30666097c5fb8c0717de522410083351e3601cc00b803b00862fec9d9843d17fe12ec5fe4335877a1b5419a877106b6401a19ac01701021b5436d87710e523dfca14946117d50ccea43832917ea37d400b8081287a2fe41de833506662fdc19c833b06622fa41e28f0321e90cd65fc8bf3011e2fac96c835f11010ccea4383291bea005c1ad8315200e1dcc1f386d91d2e0f141a18be885072fdc123c32906720ccc5f48f1917f108ee5f481b11e91054626182c11bea05445f9808904762fc4a188f0a8477300c740921d17f20ce45f485050362506a0a8c2c11bea054487b943117e106865f981a728b9054678581a080ff301c1b08efd180e172c5fe85b50506043c5c0823b17ea13340a8833517e2097415e8bed1bea188c26e8b5f00fe3ce448e86d50dba1ca406494911cf21d641ee8c05048e0eec1de83291e022fe21b0c283099a3dda19ac0d51cd10a0e2668c0701020cd46038efd180e08ec5fa836108ba2e0415e806b02a22fb46fa84cd0c4613740408b5f00fe1b6c36e87290eb2113c5fd8043050610c45fc882f01d6155c04781a317d5155e266808101d650d40a68e8487bb0f7417b4431834e39041de83dd8c260f72141cdf50c462d7c17082db17f22fcc0d38e41077a0a0c1eec1db0aae441a1bec1a7291d0d862668081048a2fc412e9433170105462668081003a044c5c0815104ba0cd65f8824585be17348a741519bea1334122833517e61b540a88bf105be39a219ac01d04af01fc5c04151802e39e47448e550b6a0ca40a88be906563e445fc4245803a2e0408984cd0102024416d8ec11ece01d45f48bfd08b2300c282807f1eb2213c5ff92130b6a126c90a423b980e3fe42e68bf108ba2e042da844f17f6010c5fb924107ba2fb45fc80f71d4e0b2436a8e871cf248fc5f7423786821ac45fc41bba8a62fb20b1c0171d39053e1688712818b1e1473383f1097e1e340dd842c817b06a486e407d97da2e0403e80c517ea10c405e80cb00e62fc45fb80e101a20cac7928bef06020a948ed407d829a020403e82d51ebd05360498bff180e12eca3e40c5817a0324040807317e2200c8ef825d06522fe403f8f010db60eec39481db0a96031203ec07d17e904c639386d91d4d01f65f68b810962020403e85490102371a062c4b10a9101f616f82e117e2477c5fc401780fa) (ReplayFast.packedGroup 6 0x2e04033803101da3a140a8c14517f2058c5f4803101aa0224001800f17e605445f7820303f207dc36a8e7903fa40945f841fd8656090a0fcc03101aa00745c0825d049e2fc20fbc03101da007403c8b8082a305140b18be917f200745c0825f02a22fc4195887e82a352840a2cbf9028a2fc40a8800d00060ca40b18be9036200c4076801d1702068687a8f1a82a30ca40b18be9036200c407680d5003a2e0403387991d521b543918ea30e0a07dc0a881a117ea2fec0dd825f180e2fbc8b890ed17fa16d41a141f782c62fa40d8803101da00745c08067002e020460090b5022a2fb45fa8e7b077a40145f59463285106860b18be9036200745c08067006203b43cc86d501a2033c00b84dd02a22fd408b8bf706620cec0d08e7517dd068610083f882a300741418b80828b0ca40b18be917f206c401880ed003a2e0403391ab1e4a09745f78c0717ea031603187991d161b540028f1a80c700c40b18be901da00745c08089001a2fcc0a292090b9e2fec36d8ffe8063018c0d08c01018a2ff403a803102c62fa40d881ab03662fe45f58c05011e379ca27406382a203145fe803100c62fc415e801d170209746fa81f717f6010c4848e65011609e20fbc0c523062ff20ddc043288106b60d28bec82a305440d08c0082a30544602803100c62fc415e8df5003a2e0412e816304762fe40628bfd00ea12e42598c0917fe024c6f341a1818a14b20a8c03100c62fc415e8df5003a2e0412e816304762fe40628bfd00ea020425b84c5097a30046048bff05c23a4a062c0c51802054403fc07f1811054600e8b810062018c5f882bd04ba37d478540c5885200c40318bf1057a00745c0825d1bea0204a00833f096a30248bf85b5018a2fcc04882db01d601c45f481511056052a0a8c1b103422fe2062c06317e200745c0803104ba0af425a8df522fe16d4a008c0908520cfc00b80c517f20b840a881a117d23f6c0478beb035e3c3c60241a183660bf20a8c06317e2022425a801d170200c415e825d1bea052e0338f20818b018c5f881fd011212d400e8b8100620af412e8df500ce005c0408fab1d521cd4199824280c700c403182df1812513403182dd17f20b5c5f982df18120ae40188df5003a2e040a58bef018a301c5fb844308b2113c5fe8bfb1dde0542062c2d717e6022416e8bf905be302415c8df5003a2e046038443089e2ff45fd84c3008601e448486d5036a06b40628c050b722faa0a5c08900ce010412f827f03f601e436a86dd0e7e1d6484e8ef705ee0e3c314879880c701cc0188df5003a2e04033808100c630047498bff011606845fe814b09760fc412f807f17de2fdc60490ed1d02409419c82c10b6a2fe45f481b11d49068603194708297018c60080730102052c60284cb111e03ac5f9807f0375052e25d808b00c630040188df5003a2e0403f8c0905820cd436389090b6a01048768bee80c7301c01880630b9a513a031c1a117fa00c417180811f8209440fb914e80632fd46038063029630040188bf105a206862e982468063052c6008bf500c601d4040820b006212e42598c0917fe0b5404980ea8063082c5fa806300ea02040188c0905aa4434075403197ea00c40d08bf30586052c600823d003a2e04033823701123aa439a915b0652082c0318075002e02040fc8bff012603ac169826b17f107e65fa803103422fcc161814b180208f400e8b8100ce08dc0448ea90e6a456c37a874703fa07e42fc82d304e20e645fc423797ee2fd47dd8fc4841706845f981fd058600745c08bf70296300411e8bf500c6019c07484b109aa133c26b8c0517fe30240fc93a503662fa20fcc0890dea1d1c1e241a1803a2e040d0825b086106860a58c01047a2fd40318075006202045fb820b0dda068425884d5099e135c5f78c0517fe30240fc808b22f20b2c72e82411d35082e5fb814b180208f45fa806300ea00c4603801d1702019c0408bf301120b0c74487351cba08dc10580eb0962135437a8c0504834e948b08be884172fcc049889104162ffa11bcbf3011208f400e8b8100ce0b541698c0917f23f14851420b8b9606ee60485f9112906861ee8bf482972fd4603844300c700c46038bfd029601fc60481a1089e2fec1f6801d1702113c5fd8043098610b43cb86df00c506862198bfd180e052c2278bfb07da01fc60484c3006200745c08067085a06ec751874504160c0c5fc8bed059e03dc0d0420b829600745c0808104b60bfc1508bee8377130c9f08bbd03fa2fbc4808bf28297052c5fe8031010230041058bff04822fcc04886ed1e9e2fc4125807117d200745c081bb0d960b2411b41bb834a06c40dd424197fa00c400e8b811802082c5ff8f3f0f2a39741b0824517e20b0c8ad82410d960ca474f8be8848b2ff4018801d170230041058bff1e7e1e3c3c8814b180e0204122881b18110d861058bff17fa30041b084339dca2fc21b0c031003a2e0479f878f1d5a07f416186cb1eba30247e2824d05a63c52105cbfd180212d400e8b81047a052c03380170102024c7a78bf10416092c5f983031eba0b4c6048bf91f8a517439a881706670ca4135c32b1bc5092e040918b0dd9082e0a5808101263d3c5f88bfd0062082c60482d501d601c45f49427048312d400e8b81047a019c5fb83cb17f23f14195945d0e6a456a105c4b5003a)) (q (ReplayFast.packedGroup 6 0xe149ea47b78c12497a3dac66926011ec60de81528f2b007c9cf47778c2e48ba3b8c52f20811d4e08290128e9f04148fa474580ba38ba39dc0f128091ce660e813e83bb06ac0ee473785021eda396c06903621bd238bc1c121590f1e1e383d10d5d0b6e16d90268e2b147435c85768e270b7412a47098a8e0da22b0c52f0ac11c1e29b90388e0b11b49cb430f861e056c29346f18a72501a2b6c62b0ad91b1e29886f88d8b11ac7c684688d87034c2a446c1837a1dda33ec1d318e5095e30882568cb718ac45791968c7319dc1c88ef123221ada314c7cf0b021672311c6bd070e42340fe45fba1721a2a2fcc3151b6917d6099935e8bbb0c5499645d189ee126c29245c78c3e40ca2e2c5830cf9170e2f5869c8513184c14445bd8c0e387a256c61b08ee104c25645b9813214cc6e5828e84d70bb413545798c1e189c93e91468adb1fb432345578c5606b22a3c0891d7514b61a4834b05ba1462285d26b0f99142629b852689b714bc2709068899f087c25844b98a6e465a258c66926cd10d630b82210f9e10ce3ae93568863445434744238a2a474a200c3911d990fe667f8d0f0656320a1eec13d09ea10021e2c4b510150ed60d281d6871f08dc2cc8e1922b90d8e185856c86c34cc419fceaf228d0cee35e902a8673189c9a9433589821544280842b0f6a145a098c13110510cce7d08e63215d0cc608e881c85fb039c87342d78336015c0cc42d180ba01640ce42cb811644b2161c5ff220a0d8a150c6411f220dd2149c1050523015c059428795da2bd2141c16f17c643645cc42798a8e3caa138c27104f22e9412d8cd884f3097c12c8ba284e333545d0825d19a509ae309862b241a489212bc4e10c8d092e3e7875d2292167a123c6111b5d09163348dd68487108c27d42418712066211ec60f257108ee9a28648846f00d4011813e8417024c26890ca83fb1af41c3904c83f31a040fbd17b069106b630785830c8e44d42ce41638cda13e427d851308062d0a0a8c2870e9e0c820a7c6250c8d031e18a80c6829718742d8414582664702063c383018d050e08f8f8e8197100c2368ff2818f40e49a58bbb265103160e485488103187c9c5407f8cc219741a3407d896e06d43cc4063a7960e4c1cc898080830e1c1f2403181fe3f7200ec05b2765005e00b8329018a2fc40b18be900c600c400e8e4b17de5264a49401d803a01f403180410061005e00e807d00c600c400b804197ea045c160807e802f03145f8806302c62fa401880c717f2005c5f9949917de08040a74017818e2fe40628bf10102058c5f4801d170201f401880ed002e08240a18beb1e3e00ec0208bef052208b2063c031022a30040628bf10102058c5f4801d1702018c06580c701da0b348538c0900f21b548da91a88287435458c8e14818b2fdc0b18be9003a2e0403e803101da03145f7804100c60b245fc82bd17ea0f2c1618bf30102005c17f829306a60ca478f8beb033e4352062c06305922fe415e8bf507960b0ca33408180c600745c0808117e20af416482c304b62fd45fc8bf317de2fdc1e594648103018c0658031019e00745c08081018a2fe415f949517ea300414181f6818b018c065814280fb018c018811117ea0afc5fc82bb17e60b0460482bd28ea2fc2031c03100c6516c031801d018a00c408b807d0a590316031807d17fa00c406b80d5010204549058c01181212cc5ff83fb1f3e301a03ec16317d200c400e84b50986130460090b5181201f46024063818a018c5f88145028750f40b18be9006203b406a801d1702093c12a8e4d17de097c5fa8c07022a04442e98c0117da2ff40a1880a828b058c5f48151035a03140318bf1028a052c5fa8031216a00c43228ff118110546062806317e205140b18be9006203b400e8b8100ce3a1400280411d162fbc19481fc828b02240438bf30b7a2faa031c063018a058c5f4803101da00745c0806716be05445fa81450776082c36a86db0dba07e4394875917da0bdc0d2942903b6184c3cc8531010e41ba105c063041507e61e68bf6828b05445fa8063018a058c5f4803101aa00745c0808103f205140d581b3034a2fac6028bed216a082c36a8e79046e2ff4a008c091e020ca41da8e550b8508de018816317d206945f690b50366301406286450e121772105c03101da007412b414580c6051401841f982c62fa401880ed003a2e040448087017e2fcc5f591f30e71054603180c502c62fa401880ed003a2e040888bed034a1ce45fb83290796052c0448087286d052e0b18be9006204445f681a5028b03b400e814b1701018e062816317d200c4076801d1702019c12e825b17ea301c5f78bf7022a04441e58c0117da069403187991d521b547518fff028a2fec00480051d1608fc3fd843d17f9018e0b18be9006204445f681a50112021ca1c8062828b00c4076801d1e362e02062c16317d200c4076801d1702019c5fc81b102a22fd40a28bf106563c9460380c517dd05160a88bf5028a2fe40fbc01d1702392c5f780410062058c5f48115180206c4076806723862fcca2e86d9219d05460a2801d1702054412f825d03f22fbc1008bf082a300c4076801d1702019c0b18be917f206c40a88ea90e6a1e6436a81f717e20cac28441f7828a00745c081f700822fbc0fec2010062035412741f782c62fa45fc81b1003a) (ReplayFast.packedGroup 6 0x3aa195c01b1b8d00e600d8038863b18649e34301a2ea191a13dc3bf04ce0b8c89f42718c3e420a10bc61f015e0ad2071c6d10c1e085c32440e189b2152203ac31d027d01ce28e857a80e31e7c23940658222493a013d47f02a5006e032801b004e210c039807101c20d4441c884b105e38dc482807501c6141463f821f10aa17c464540e39086009c070835100ca38dc4828c9900e6238c2f88d4880eb006c013807500e6340410f88550be23512070cc99004e210c35d869f0cfe0384071863f1c6201cc42b89052111006e42180270d76006a013c027105d08f629b91ee845b360469c85bb1b31034635e83871d5501be303924a805314dc44a4027804e019200dc01b0052192c116402790861af42a580e101a201cc038806f003600a4195823d1076009c180822d106620e441682ed043607a40208c81175609c41c583a31ce63acc41f40df8afe00ae22784f6804f210c6fd88430d7a18f4325807500e601c4037802707b20a9c28d84f70afe113c46480251a3e304c8db8c50804f00ac30f80e308f6210c35e883b0c960384014802703d201041d1827b055a146c9cc40278c3a01cc0378bb30be61a0c30f884301be0344013801b01660ab48a892708c97210c1c2801b0052221a31ec83b10861af4039806f003600a432583850d5e187431e8db88c970384068807300de006c0148301045a2eb231ec8ff01c6038403a807300de0a9431e8c3f0c9617ca41dc32b107508f6423885510ba08f441c485ba18625b2423c01b004e05e4642432b921e146c42e86730656210c35e807300de15fc26e84eb108e18443f882e309ee113c9c8432b9096210c039806f03d2335c42a832b230a2eb2195c60f0ce6210c07080d100e20b8c18083cf07ae1fc430f82a70656216c4238c0d091a430a66bc0270036321609f905897531484718491584b63212464c07300de21f666b8ba904b6337a421cdbd122a36b4707887d1b7a212c41788430d3217bc8c5885705e223226d6c87d1b7a38dc42b86810d2636b26e5c4b50855370e30e8dd49b7b0d6443e4dad81c2037c1db85b501c618fc421883b0c560e4c6d44ca58cde32926d5c7cf0eba4fb444d4ca58c0e18942fd4c95992a32926b5c389015e187c15b4c918712187494540b981723c6a464c0e301c201d4038862b0c7e324243ec0650a3613dc43e885d0806106c20b8855108e4a9c42b80651096146c0398071119220ec960925a9ad306a40eb48c99086038406f832907260edc4644c998a3601922dbc5b719310cae464807500e6487c19585051a71232603888c9192614146b8487d90fa23fc96d925a994336ac68848c980ea01cc0388ca0917f19fc34f487d9b5a17bc07080e30c7e03441818d69119221f431588bf1ac935a64218dad0bde038406f83b701c618fc0688303072636f2648cc911ad214146b54dbd80ea01cc0378d551aea35b45e58d2f05e20ba417a8f0a9943487c6504db984662eb26d6cde100c936ae2dd8d1a829f181c0a74bb984be2ee2651cc9519452e5e3318373172d2fa616c8be88917122c3234c3b8a3e38fa506ca0d25d103ce0798c45020230ea079c0f301ea357267eccfd0ab636e2627cc4f1b5a121c6d540d98a0a506c00880d8984702140458c229b4f021c74c464f8c4e193a6d1c38106e91bae259848309ca1bac04f4c37811202140458c369b43146c27e4d9f87da177a64acc950a1a140c6d04c959b4614146d345df80da130c75245d7992e175c64645d98a0232522ebc645193d173602981f501aa43b46cf82010bb217342eb91fc8bb3177c22585d88bbf46fc02981f501aa43b410085df0465176602981f501aa43b46cf82010bb247f2532cd590a0a3232519ca3305de29926cfc0530402106c1194d058966033267bc053046509fe34587ff1cb217ec13f85fe99b319bc76c4cb580b208ca63dc52f25c51b0e06b86c298df31bc0d181ab18f531be65a8c6e8bbf17b42ef44d389a611ea43cc09110f133560438f2c99a7140c0ee436f83820dbca0a448b891611fc2fe468d8d1a370c9444c83990633dc2a78cfa9907154467d49f99b3e27e469e4c6d876235ba61ac2ff1ab9306604482bb1d5130260448085186917862808503194112ae32f86610bc102c625580b10951301e11b923a980b1844407463582b618d2601c5131c7d30063338f5497ff199c6f74bfd89c219325fdc66523792f1e2f68bc687830e441e04bf99a2a357c12c8d388a8f03f42a34bf381ea2fca1e0c3c11dc63b4a5fbc60712d92fd630784ce93db4f1489e4363843e0d8a4f5c9eb07220e644f64bf3890612cc3664bf1871636ea5f7c1d327512fb63078a6a8593183c30389bc858b0b241628d2297d705ec9d44be98cbe47aa5f2c12d292d2ef61cc8ecc974b0e64715473b83461cea5d1c61326692e8615e90a891b3068c46c4131808604c22b1c1c90ac50d7607f835c970319dc9644b5f88ee4ab258cc38726152bd63039350923b183c8084909811247123cac0330f29240630d90448943166c25048bd8a361f12451c4bb231d089623f8224912b1af49f24891896a3eca447c2991c59220608a8fca90ff02347a9482b81de4f3a40ec03d1c051276263849c9037134c79d48178a0222f240ac073111d0a4e0c98292901b021460c480b82124f62401c06f27bd1fd61c193c28fdb))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35ac89f91a50102080c9db88e295a318445824ac3a7722fac76749d58b024a022b0c68b1002398a06dc091011a036a2aec1ef13a9095e270861104ae1584919864d0aba0b040d48e7094bf1afc2e3497d8a5e3b7a3a1d06326ea406c163874292e7464c231492fa73a149a0b8c92f12fa24bc0b886730d161ffc3ae8513065a25b2497ca5f12e605c44bb8671125e25ea54ec60d0c16254a4b9c97314bf300c0b8497382e219cc34587ff0eba144c4b9832d12d125ce339892f8a261d9682490c28d1b1a2c3ff875d065b492488e417182e20cb44be45f385e23bc2196c1711336252433986890ffa1d943ff875d065a25b21a1c05d04610cb61c9832c83df087c95d417182e225cc0f7893881c7187c07141ef85e216f20b8c34303de19cc34487ff0d1a199449593f702e22582196c67325761b3c12c832c89270bb454e40659ad6019410b43438d1a07bc1a184930ce61a243fe8dc11c8e434c1cc853720722b0a249c6730d121ffc3ae911d026641621abc42123490d0e30381ef0ce61a2440287dd0ffe1d741a1934d21f60d5c56892831b8d0d5e88e813320b90d0e33986890ffe1d7451b8a5f25ee4474297813320b6296a0f7c68d132e07bc33986890ffe1f3c918914685930ad494b82b683df1a1c1ab849303de0b241a192b9124e39a44b34343925e39a44d941ef83de505c67a8cf10be6117c22c8453088e16d45d38cef19d233ac0dd8f5906852b262ac91a289271a3449e86730d121ffc3e78e810eba2f6c5a18acf1666181c88e8493278e04cc58d905f165a49ec5644e81966a49ec5664e79827a04ec42e4e7584ba338a739c25d1aa939a6298924a97b72f6c5308aa125f22b3a5edd1b1144b2894a09821d15012d0e33986890ffe39644008b4317b5373675086468c4b189412b4b438c1237342c28b43042a100c6db4e678a5e444a5edc6090cca2f6c6e386f89ccb18349f8416582aa055c096816482e346ec099905b132100b601681709caf19a49fb4e558cea196a39bc0ef0e6d33663038cd89c4303fc72b4c2381fe39521e2c0f7078916fe30385be9073164441c4be98d7a38825c0c60f23591e5601a87948b2316445c04be5810e308a1b6c36d17d1239e19e8be486a319a447341f986a207e2731c6670df10b2e03682ca9913181c6444e5d81fa517a018c1a900611d5e07e87569caf12d47da4e5583524722464d3fd1191215699188549ca7183c3038b129c9b181c59d4db7842e36dc7f94bdb8d1e1ffc3ae87cf0b0a2f6c8a34c71a40e11ec073908118e1178e63c85e29c973b4c07188049c833b7c338867312ed285e9798a170a662d1a71fc1e9279a049c5cc4e2f9b723b12716c51b06aa188a715c52f0f69387e9b889b29c13283c2998b3e9c0f28742998b4c9c070e6483f468d8c4e1a326fed3c114750b5e06982d69beb1aa435582ae860b0a8c1824df19daa13e26f7c51b09ee1f1483293131bbd274e4e9853314d527ce580853313e51ce609387389bcf24bc29989a098f7197c8b284aa907704fc01c840d09f505c61c08035003e215441d827302e203aa24dd2a30936119a4f7c9ef0a6214cc57f49cf98f629a429889ce94374a8c8ac49ef93de14bc4f84a17a5e6285a50aca6d0a662752419ca1b0a662d2a2b9c53314290f4e1c4816b0fea06746fe8199014615cc1e9916f1065378e8698705209d377e90384f8980f301c39c84f88773041c1dc8c62980f05d4293852b0a8a301a6eecb250a5e2c7a6e8c66d0d69371e566852f159136f620a88469703104c9fc46d38a5e1b4c5c049318d7a374a482c61d120914b60748436838b1974330852d024a054c07281c5126136e606a80e909e10eb61d685ae958b2b141c88acc9263164c128807e83a724c40e989b49b5b109c42e44318d1e20243c187ff0ed20e4421893bf1de1360620688469a93185488c4c718a4e1344903438f871e31c216bc1df070e05a416b80b51731119670992b502e645421d6c5cd08c90eae1d583ad01d535162a48d1f838614aa1b5c315114e07dc1b54d01855e32d41594c1d983a13e266fc1c901d516e630c85b88eff3b2c3bf8ef099af0fc42ef44758a8a149423a922708f24aa22cbc59709f6107420b840d0f2a00e264cc38b0bf1124e9e38493165a04cc5f347f1875203aa014c1e90d7a19b4014857f0716137463182e30fe1322e3138256990b0e2463fc0af03350c3e1cc8dc10ece38ac29b830e98c71af40f4804098a3183c92a40e38c4e038a311c1e92222188c44a40298052471a603cc07265d30fe1598deb19691dae33391028b43161430b876b0eda1f4415487df0b421ddc2438602982714c476f4c0d8f9a1f5c9a9419f89fa067c02d909297b7100c9479036978344bc631896c842f0e2410b4bab9ed60aba4f6d17b2335243e01e8cb290f319c476f401b803621e23a2c01b0e89241600d89ec8e2f006c38b46238036188a1eec01b07b9082e00d820a8b2b006c2ca48ff80363a4a00ec01b0039238e00d8bda9193006c9fa488780362f0242ec01b2075215e00d8ec090ab006c995484b80364f6a3fac01b0fe9211e00d938c9087006c9c944e78036139a41fc01b263d20ee00d93249073006c82348338036450a376c01b0dd920be00d90cc905b006c856479f80364052325c01b201918fe00d8de68c7b006c7db40eb8036) (ReplayFast.packedGroup 6 0x10520dbc689100a1b443ff875d262e0b8c556838707b217ec0db88b9083f2ab4193912914ae3d44696821b0a5e2aca18ec955264e3a3418e8e6287ab106c03f8c63262e0e1c88685930b621aa41f281df07a713ec7f38d28836f4cfc4b6407f883601bc03f83a3081d01fe20d862508362764818868700de06dc1718a0907aa0f4c30e807f0b650f4e21383d287ab06dc1ea83db224a40c434381b707aa0b8c504806f1e6a3d341e983151d5600dc20f41b788362764818806f12260dfc0db885c9227106c20741b78836276418a837f256a2a748bd834f0cba16c435483e509f637e40db8237083d01fe30e807f0295217618a909121ee2ee23fac607267d1ed66ef84f909ee0fdc63847398e7213e2213c31506fe0e8c8488e1317710f4e9258e3307a5107e2a48912882b0f8c35685b10b6601fe862807e87a70f4c4ad440f9d8a13ea1e9ca89154a183430c939b14d90c7610d937a85af114c73840a9a23228e2037c68700de05c40548e2d222e21720a2c61d070e0b5a054c0a900de277c98b89cb063a106c72084f709f619b41e9851302890f4e575852f15dd0f1e2979254863b2ae453e8abd063a2aea16ec41f081e1fd216bcdd528221a3420a842705ae09d415783c710a90b5e41f8847007213d41e940a985ae01bc3ca817107124494a0882dd01521ed216ec16f1f322f6c0a542d780de0b5c16e8aad0ce61a2c76f87ff0eba27bc27d8133223a37f24f7c673262e1a2c40286d10ffe1da45ed815b1d8e29645298c8b14a922a692e8dbc85af01bc16b851302e222a431142d785ae18746fd817085af01bc0b881e90ce61a243ff875d13e20b5c3ff875d13dd27c603781710d7a07a41dcc387155a34b44b642d794320b5c27d83b9279927be50c8be2877343c406a83b893b7113c229857690bb106c346c14b0b2739e427d42dd85ba19cc2c985130d19164e886806f19d21e5442e89df05ba164c3dac41b0295164e3398689100a1b4476c93170b262a6c54a8c8b152d164e3398689061e1ff2054c61d0b26217405487ec85bb25b416e87b51d1e143c56c47b58ce601bc0b882dd0d16201436889db12da143c64587b493a3106c4ec42dd8ce6277c4b689d105ba14bc9fd8a8493bf01bc0b886871c59276e4b68607070e1af40f48d2c93a34fec54149cb8c0e2b424a9c6bd0d0e189c03dc35500f501be20d806f0c4b144c27b42dda24625b2037c41b13b240c434382dd0c3a052c2d9865d11e618945fc82e30d1e1ffc40286d112a627bc4e589d100de2c147608bfc93a327c457f49cb958232944b649538d1e20143688bc312a6181c7478bfd1345254e4d2861117f91ed67478ae28c4b106c4ec90310d1e1ffc40289d10da218943da8a451396395c52747b588362764818868f0ffe274440286d10c4a273c76092f68c4b28e44b68625147d0b76818841b0f6a3b8476686ad0d5227640b8868709ee254c1aa82dd154e31da4ecc5ed15b51ed655686650d1e1ffc3ae8a4913b6277c3da8a9313b2395c54549df94fa277c732896c9493288c52489cb1cca293a766cbc7083616c432e88f30b6640c43438ee117f2254e17186730d12201436887ff0eba2ab44ed8ecd0f6a1934270895297f32a9c1aa8bf8954f117c1aa8bac93b71d743328ee50f6a2acc4ed8e57154d3b964f28ad527ee25b2770c673155a273c76f49d1947627447708a6893e327c472b8b0c9dc71b445fe4ee19cae29da76cc673224e4be23dac21b25f227bc3da4ecd95124b849254bd19a2a2f4412f8d5e9d8b08dc6384ec18c0e18444d24ebb8a9a191a75ac6650f95125e29984969d5b070c0754ba38a664ada58acb15152a3d445d14a9da1ee4ce24adca9d12b5273629989cc9d574c641e583749d4b185430b8a8a9d43185430b8a2693e73b4c3fe866d13e64ac476f49f3963e0c3c4f94e9f8cda3b4c76f87ff1d3a4b5c30a8a269d3b28b430c8a6a954b184c3088a9494672a9451944e789ce12ba4aac95512b93a6e6dc8fe09d330a5c6314e979cc6252a5e1c9b7136a3a3c4bc4bb79a4e2edc12c8bc29d2b138449f4aa585e22a92606cc0d23613a4e911804087e70fcc2ef430580b20c12552c2ed15492fb63088bec9d1b3a344c34e918c26183c5164e8fa5fa4b1c9a64a5794aa296452b862514a50cae195857e9d1b14544c24957955a492a4aac95512ad398e4a1851512810b76911825505ba398a740cee91d0207d2731ce6307c9385e70b86c485c30b846e24bb997720dda6e2d2932792149a0a7c14f1b8a4862744c5830b8125ce4b984a895ef506457b4e87926614c44dc45e3a49a178a0e0d02706ea0edc1ba81c106f53a1631389c49d0313bc2bf4e71889e15fa58bd147235a2702576c0e925390a1e143839915da2c5a4ccc6b90d3d074e0e989989cd314dc942456d8cea15b2694d3370a4d282650b85bd1411342e8f582ac838b163c0e24d03843a16e25e2c53325ad2ee68bd834480e301c437b48bf8d7622fa5d8cbb9178a2ec412e8d0a977334a45dc8d029cc7035407281ec802f00fc01e80169c8f03dc0ed4ce5899615ea5cacce5004a2e52070cf2301c1371e08984f099e30bc41778a2699d3109c81e4beba58e1a2a58fcb1f0a6627f25edc92f07ee14aa29ac5350f0a11ba2cad0a10b2a221a5a1cd6b042e0b3c8f54b338d4a450438292d48103)) (q (ReplayFast.packedGroup 6 0x3e4c8978533043216842c48ebf10e619b47118391078228448e383b30d9e06a429f82c70a8d16860b189fe8b2f25b40b1cec502c5162620188b9250d161e30a9254891300a42448615257227842998edf0ce22b2a244c029139a1854244924b0806144c51b91f117f5158631585c4891700a40b844898cca1584329910288cb1ffc4028e590da2122a219c2ed1a0510c68cb850123ad109e56c853313d10f3628d86bd079a037a13fc60d04fd1056308931487d3199c72f43dd8cee1bc21eac13b07b90f463038d2c878f183c7a3419f8d5a067a1d4c2210b410d8e886859684cb06ac6d3424b8c1e0d8a124c537190501362c2804d21850666184830b14810136201835080530134014827d077600bc76987ff0f9e0f440cc82492422092c13283c707a9099676987ff0eba1f3c13290bb1d9e29dc099816284cb295493d8b268497484476987fd1b822014368866d04960f1c5a6862721a63aec76f424b9da61ff46e087ff0eba19b44888a7316ae2c9483f85bf1d9e3adc5aa81330b2d09260cc83d11da61ffc3e7804d005209f41dd802f2422092412583e9043e46c44d2424b9da6201436887ff1cb219b41258ed3100e1f24132934b207214dc84586252465099676987ff0f9e099453b42499da61ff46e089bd0e0e434a0ccc3d11da61ffc3b4875d009a00a41c2802f0d7a07a490883a9033210541248d2d14b106660f486bd070a3b3c09993cd0332056c6b3838b18c60a9c6ea43a98d0e0ea471644159a5a2ca21e8c3d1084e183c92a8415139d109e336802f14063b7c20fc02f24210f4635e83d11bdd0f561f490bb043e46c459143d1809a00a413e83bb005e48441e883d525720fa676987fd1b822014368866d14da2224442907f267e4db43138dcc87ab3b4c40286d10ffe396433692b924aa2854125c5850496430a1e8d2111da61ff46e087ff1cb20e141ea83d116990f561c283b924223b4c3fe8dc10ffe39642998a1d07a3254c9658de2877319b49088ede87531af48b183a31d324242180c9b70a2a26ba054cbbb0a910136054802f1da61ffc40287cf1cb21b444b68ae9228e46c4026862706024dd2125c627091502a6014802f1da620143688ad70152092c5708c8b12d9092e0178ad7070a1af40f4896d0c1634b2054c02f15ae091c4f3402987720ea401780291f26092c0548a2721764fac54a40a9805e02a47c983d1083e28aa1e8c02f25624ae2132c21f0865092e054843125621052054c3e9015109263e7821f0496168c09984031b4102a67c980a9144e4ac41ea40a99f2618540548daf138d02a630a8f9307a900a61d48ed3100a1cf43ff87cf0cda0ee419483d10c2e00a40548a39043a222c9128dcf0b0e162417688c50c5e3bd413282490086467439940a98c2e3b4c3ff86650152185c76987ff0f9e222c9938427091242da213ced325ae1ffa014c3b907a2185c01483b907a23b4c3ff87cf084e1bac51c44279da61ffc3e78bc50dd627221e8ced310021994541861507a2442c54243d1950618540148a830c2a0f5451043cfa1224ad40ba846487730ea476987ff0eba1d2c336802f07720f4495883cf005e0fa695880298a3600a21e7c42707d2086c9cd8edf079e37721f4cad7078e2b821e8c02f07520ee476987ff0eba1d2c33692b11dbe274c96f821b27362c7c1e7d09104ce0a221dccaa907a22aa428d92b1005216ca1d4c3cf005e19941f483b907523b4c3ff85af1456289c7338a22877300bc1e783e90b623e4c4b1866d07d23b4c3ff875d07723e4c4be89668b6300bc1e783e91da61ffc3ae83b90b624ae454145b1805e0f3c1f48ed30ffe1d741dc866d12fa28348978a8487d3109c76987ff0eba16c41f48aa88b633b4c3ff875d0cda0f4430c897d141a2b8495d8b0887a32abc29785b0879f0f4401786871c5a0f3a1e8c6871c5a1ad476987ff0f9e00bc1e886eba462222a35ac6871c5a3b4c3ff875d005e25641dc83d48b6736bc4ee45b1a56249522d7cf93015302a451d4431939e3a7a213ca7314d6107e2978e9e882b495495c92e087d32b5c97c8b00879f0ea476987ff079e24d421a8a39178a27221ead2b924aa275c2998a8287a327cc1e7860506750f3e6f392548773185c752861503de2a0a1d4cea11d3906de30e8bc6805f2744017406fa21a221a017c06f005e40c40db838908364c8434641b7a06200bc34381b7264e255417f83591cc60bb410d8d06836f106c818806f005e44342c985af0d0e0d6417f868f0ffa370440286d10ffe396498b895709f613dc0db813308b214bc1d493331aba12246ab43a9950a4a1c54b432f81ea1baa0dbcb15036e2ccc9728b30838b33942bf406f980600bc343868f0ffe40c40378eb51402282417889ce80df106c017868700de18142d88359038a13ea18ec17517b506de5558b2115b210c459741458a9203149c2407f81d238f2017c9d100fe106c0db861d028a1a34017808d0fd906de20d807f070e01bc0db838b074e0e8c1d4866d07aa0c744ab8689065e1ffc40287fd079e0f4427d875d0da2370409983b9083e1ad218ec68706390cbe03f806f074e0ea41ea83a308360e1c886859307a616c4354832f07d10f5635e81e92222146c19541b7883601fc3439121262e0c7403783d500fe106c79a90fd0b26448498b866d0b621aa44ab81b707a6) (ReplayFast.packedGroup 6 0x24e256822a80cb01941c4861d0aea0d5a032c0930c6a17c42c8940902da024c115806482db024c8b787c1276d024e049816d0b4e0d4427b4093812616820b6c16d0127024c4e4416d8b220e242d9816d211e049c63f416d83be02bc2c885b31c7e05b469449c988323fca4e3d37d183a232231ac6bf281909ee31a81331d9e1d6c3ae87670efa09ec7d34635815e0e24847819d039618d2219c6670865266630e893092fb04cc9da428984360a2235ac6b5176117862f08ca28b5f14e42d7495b809e0ac46ed84eb21d5255e2658cde92ab00847ec495381123f0a48cc6651231254633f930c925b184c9a049198d4e4b4476f4915842a00a2130c2ed047e098497c4913843e1dfa488c3151b45243e1788fa291c74ddc7dc48c58a02143465848b985e229ba2fac5f514c20bb455048998f061d8c3b78ac2845708ac114803891170d4c3408358802f005c78d46398a7218e2444c6631bd604bc471488580da022c25d8ea890e70af412c91d890df1aa425743db87b6504c567821b1541010635d804090bb1aac35482ff1dd61bb415a48398bd6485a419c06100b60b223dec6090cce2ffc9a387bd080608543ef8db6882310448cb477f85e21dfa403c2211f8d09a64ae8269131d1fb69a692fb22390aae02c90eb20ce0aac6ed47d9896611fc6ff47438e021e3428684c11a3247b23a0c0431e364eec07b8cdc803f05540ab801f01a607d2399c2ed05e2254235ac6b50e661d0412c8bb70a0a2e2a3a0cbaf0a0a2e22399cd2704be09748d0470792f20e4c4ca46b58d6a14146408915171917862f08c948de724b44d44493892628a41778a5c89270bc424946f181d23d02375d1c324460ab235acbb71a111a3634089988d0b019c0368bcc8cf713142618d828ce70c6470e4643a7062572314c4d90de5189669984c11a7517d617882ef1459179e49a82ef1279178e28f8e308b674f1401c822b107116c630e8021045602b43f645afa40a4bfc28a86430f8d1686210868c8abb1a04285414f8d122014368814e88ef11dc2ae45978a6e1f822c4cdad0b25161e29b93b683ef0c540fb83768af319a451e455da74e176c29245478cce3522285c6b92265032e2bc80cb191112ae3138c0c89172d2454343499fd63924876834901ca054a18bc3170632307427c831f027d1226340851906890f8e1f18935043e2532242c34d13d910c60138e1902a507e618a83a303f24ad2170d2c1257e0d1417084aa884f142c5c0441f8cce183c202433f867e41fa202c67b0c561012208ceaf1701101629c8f4a87c708849a743db8b3628921e9c62712d90ea613483a926b90ee613a912a86d71f644108430863f360427b422382ce05c2055c0ab24cd086627680a483cb39bc1f14167844622f4111841701c6059c0f281df0446086430f8ff3234a4f4c26388ff109644fc48c83d282cf088c07182191da61ffc3e78387247a423c1b581330276059c2018411228e00e43ae896d0bce087c7678215042e09d452c416781c6088c10c86871da61ffc8d28ff3098e11b48478133015e2e6491e8e59063e059c425913f1ad6099c10a901b0bce25b218fd1a5211e3fcc94f845b015e2e6484d813b247a0eec0bc83510882503418f868507720f6c89f8d6b0406178a1dcccf517aa327462481a5121d0c7e5a18deb0e8a0c7c8af436b827a4d821a8c45308b24692111c029042a4fa401482150c1e19b4111430f806e49ca13fcecf0bea359a12bc8070f92201436887ff0f46407c12b4247889e116427b41ff845e00a20f7cda50b763502071c1711da607bc10c8385100a038c0ff41ef9da61ffc3ae859b12da091c13f830f03de183c92a853114ed0c3e5868e53061b14c492a427f84320e140ff861f1bb1091e4fb896d1da61ffc3ae855c8433166c9788ed30ffa370440286d10ffe39643e7866d077608641ad824704fe16148d8862726da4cfc83f8af50c8e04040da81fb096e1d04877927b113109fe1238ed30ffe1d744b68a9303de28c210cc59b25e23b4c3fe8dc10ffe19b4123827f0b0a430c20182191c060d4453e42199da61ffc3e791b10b0a20143688e5914fe189c99f927b15ea0864950864684ff2a6c1878a92848f3b4c3ff87cf1f2625b42c291b10cda189c13f41ff83fe058c10a93e883ff183c0ff8ab90ce6058c10a82239b9e16144b641ff82c6085430a8ed30ffe1f3c2d18403225e4f7489092e082c7091c01783b8809b18440268029005e1a1c111848b20c214cc4388a0f143a19c476981630ffe1ff41ad8e591b820c3429b85410a7e1494236933f0c4e378c17a82ef0bfa07fc877430da5aa1adc419838b0d060d641b54247805e01346f34223805200bc02682471409058e3fe8dc10ffe1da44f389fd277238d40ad8508809b088c026841f02c64ae44e792b90619058e20f8223009a4b840b18ad4861b3b7c3388a6682c74814569404d844600a4026851b180d013676988090f061ffc3b4875d0ffa19b4026899112c62b0c0b18b22809b282c4f1804d13f50b1e10e828c8447122c16383150c2a161c29984270446453475f8a1f1da61a0c3ff86290cc5088e30a912f04463e4c299852f06b6100c20284852242285c437866d1da613ec3ff81331cb247441868742884f18549708ed30ffe1f3c918914d0b3a109c2c0909e858f165c30a84890b0e))) (q (q (ReplayFast.packedGroup 6 0x114c6984031813e34dc69d84b7044a34cc0538c2f0062336c0858111176a349401e81bb1a6a120c2c8832f05ca3e120ddc10b176a00f40888d250376027c69b84b701da0a842728f850f562eb437187f704fa0a042d942a1813e34dc06b847d091a0a82050cf07190d00c6042806d013e34dc25b80ed01ae028401887a909ca11f4241848d054234d2050c1bb013e34dc25b85c9176a043469282bf057634bc69184ed0f561e4437180a11a6a0fc4241846e8143027c69b80ed01aa134c8ee8cff0406409c63c827d06e2274405044d388fa123426944ed813e34dc07684e508fa120c69e84ed1a6917260dd809f1a6e12dc07686cb0f5a139423e8483091a34d4269cd3107ee134a0ddcd3f03763494086811100da18bc2e446cb8db220aa2e4ccdb010a027c69b8031039b1b540e641bb813e191469b40a7844a34cc69d809f1a6e041c69280a703760a763228d3e837734ec69a810519b606a40838d2502062ed404f8d37053a348c15d81bb0d950a7669a810702062ed404f8d3701aa0a7423d8299204d11ee5da8bad173633fa14ec09f1a6e1b543c681bb1e7d029e0838d25013e34dc25b80ed014e1b5436f878d0f5e0a74272864507d611f42698d3e814f041466d81a9020e3494036809f1a6e12dc07680a709ca191423e8d3d1a7e13b46918c1908f63a8c14e44eda2ae484c2e4866288f7035c1f682a1a62634c214ec09f1a6e041c69286451a7e040c5da87fb037716d48b440a7820a336c0818bb5013e34dc07687ad1d46272c0838d2502062ed404f8d3701ae0b0415d8d3f1a46029c23d9235006e0fac14e8c790ff616d415040a7820e349415d8d23058234fc0818bb5013e34dc053849f05b634c45d681ba844b34ec11284ec8bab3ea44154225844a34d431791930baa34fa4e8c17d1971089604f8d37096e27343d687ab0db21e243c882251a4a041c08681cd185d089604f8d3705820aec1128c2f240634c421e8409139f10fc5da4409a71e2072112c103176a34f404f8d37087a34c4021847f03760fbc112840904be30324e6c09f1a6e03b4272847f13931edc69844ed813e34dc69d84ed185e040c0838105176a34944e689c91a7a34d421e87d91a6127365da8cdb013e34dc07689cb80ce1eb43d486d90062000c78d49c9813e34dc3228d3f1ec234f2276c09f1a6e34ec25b80ed010a13b4643806903661e6437b87a90ef613942468d310a86140c3acc43b1a7113b604f8d371a7612dc07680d701aa033c2768cdb02163d945da8d2500ce1d64461ccd522f632e23dbc43d1a791d6601e809f1a6e03b436a87a900f213949c7848d0dbb10f46984591976a00f40338d25010a027c69b84b701da0354241832f09ca3e1413e82810f522eb46918cd500fa431c65c83711a5d13b6042809f1a6e34ec25b84ed0b2200c231ac27d050a0a0467f90271a4516460338bb50ac7112c69e44ed813e34dc07686d50f5213942468d31087e4f3c5da44ad80d2321a24dc6551a690d0e3228d24813f03b4084810f185e2ed401e8f1b0226336c25686db0e521b5c37186d50e1a043c5da811319b6042461781151a4a03b406a809f18ca06048f4900903aa1cdc67f827d077a348c86382031a5e0d6c70a8f7b1971027e2b18d390dae1b8c36a878d013e34fc0878bb5021230bc01e811319b6045469280ed068613b4699859108fa126c2278d31102e34ec32a809b1eda18d232ac17d0a4632e22c8ceff23ba09f414085b319fd13b61fd809f1a7e13b426943438dae1b8c0878bb5021230bc08a8d251a6a1644699844308724e4469884872006230c8ee827d0502166c67f83431a4516462b18d390daa1e3404f8d3f021e2ed40338109185e02140898cdb022a349425d884f27c6397428085b51a5e3ebc69d4563822a34940848c2f0226336c0878bb5013e34fc2b1865518ca11042c846558dae1b8c0c091e9201218d639b8cff04fa16ce16d8d228ac706a40d38d3b0ac634ba2c8cd330db61ca404f8d3f021e2ed4033811319b6042461781151a4a03b406985910976189469a85630a4634bc65c83bd1fbd164636a80851cba34bc2b18d3b0e860d361a68c868aeb34e4262c4591a7907364158bb4813f045469282c1021e2ed40338109185e00f4042811319b603b475386d5013e34ec26281a90f31027e0768115021e0424617811319b615d46988bb5007a3a9c0e686d70dc6349406a809f197205f439b809b1a4609f4813409f8dae1b8c36a85751a62045469282c1021e2ed40338109185e00f4042811319b603b42c88e5d0f3234bc0d28c870256027c2d0c48705ed027e04f809d050205e486a8d228b2312fc17bc5231a69073636e87590dae1b8c36c8d2505822ed40338bad19fe47747b68285090e05f417b8d35197207348b38523098a34ea2bac1151a4a0b040878bb500ce0424617803d010a044c66d80ed087234cc2618ea70daa1e64256c1a3034a0d5e65c8351a2f6321a167c72301f2156c17881da81971614057906d09ba032a161c6a50c4e3aec869419d833a099c814416d8b0a1a943db86550585052e313860721fd024e03e8f2880cb0194847838918fe049c04780af02da0194847838918fe049c04780af012635ac167838900ca31fc0a5816f23d5052e32e83510832052a1a8c065211e0e2463f8127011e02bc049416d842e) (ReplayFast.packedGroup 6 0x28c5da874100861b5436b870d0dc6029c65c801d1f4a32cc0238c2e803b0294617823119b6029c65c817b18ca015c0028129003a04fa053c0071a62027c11880a3176a1d0436a8785053a34da052c0071a62027c11880a3176a1d0436a878519b634dc32a8160814700741188cdb000a034c0818c2f014605f40c08cb918ca505403ac05100e9028e0038d31013e34dc0818c2f003a00141188cdb009a3e94370870d0146239c1b78c87173a32e2051c09f1a6e040c61780071a623e943738729021a3494002823119b601340768f5b1a5d00760038d31000a08c466d804d013e34dc0768179003a32e4051810d02063494617913b009212347d280a50dce1ca43228d3f163a34bc1ef83bd057e237c0ec87310ab612d469c84491a65028e00e8cb902f2001c69880050462336c026809f1a6e2ed43a080431fa61b546598c2f0e1a011e0838d25077a34bc473802782be047c643401d82f2001c69880050462336c02686610cbe027c69b80ed01aa00745da80670e823f4c36c8c2f020e028c6928b970a46348c69a84b3183100760bc80071a6200141188cdb009a198432f809f1a6e03b4069810d020634946178049091a3e9401886e70e52191469f8b1d1a5e0ef415f81d909be009c25686cc800f00745da800708aa34e2003c01d176a040c617810d1a4a00141188cdb009a027c69b80ed01a6156c023817902fa195465c8d3500625054259832f06b60dcc000800721de348a023c01d176a040c61780050462336c026809f1a6e3e8439587af014e011c1fa83f71a6634d42418e20814f027c69b823119b600140268fa10e4a1b8c2ad801d176a040c617810d1a4a03b47f7809d04ee120c1fb8d34809b069c0d28d2f11ce321a023c103185e001432f80cf008e011467f8c650252200a00ec23119b6001432f809f1a6e01dc1428c87034a029c69c855b022e34cc21e86a100121b6c36f87290f5e491c0bc820f1a6a19546178107003a127c9c882051296013449f420f813e34dc25989cc822f14141e2401d800a0074094812f18ca236465c40a78462336c1428c87034a01dc0338005013e34dc076843b1a6612d408b810700b6349415086d91832348c10780a70116021c69a8cb9025e0072053c00500ee08c466d843b1a66045c0838d2500ce0a1464381a5013e34dc25a80ed00b60a8436c8c191a46029c1b68d2e854301dc002809f1a6e11ec00482052149029e03b823119b610ec6998117020e349404f8d37096a0a1464381a500ce0ef472e8723014e391a142c005025a3c3a118c2a11a62033c06b80d5105e3494069879f185e042c5da809f1a6e08c423e8483211634d213bc00501aa033c13e8285050233fc691820500c220fc13b42a1819e035c06a882f1a4a034c3cf8c2f02162ed4002865f013e34dc076848d054232e47e98eff02fe09f41428c6519fe04a402e87451f0e0fac2cd88f88543034c06a80d70f3e30bc04f8d37091a033c4178d2502162ed401887f70dc21e1414ec52302c100c600286610cbe035413e8281006105869018d3480632e5c6914009976a20ac7938c2f020e4e42002c161185e027c69b81071a4a0a7404f8d37054234cc25a8161185e001469c8009176a041466d81071a4a00c416d8ea71e4e000c1678b1d1a5d0b3e03381a71cba0b3a16dc09f1a6e058461780051a72041466d855b020e349401880ed0db61ca458e837d1a5d0a864e480051a7200245da8161185e041466d809f1a6e156c0838d250062100c15087410dbe1ebc32287d91a7e34d41fd8fad0b9611aa0b0c2db019e035c01880d502c2336c4178d2500122ed431a8efe84633bfc13e8285050233fc69180610462169c69e42e9896634d216dc47d0062027c69b84831a6a12348458d3082c300245da803d000a34e4018809f1a6e156c75386d70db61b7c37187290f5e1cec65c816109060bda0b0c09f1a6e03b404e84e50966126a004c0090ac634ca004c103185e02140858cdb021a34940028d390062027c69b80ed0012120c69a8523197205f40d1816102be046408f8f0f190d058625a806d0ab639fc38680cd0e460ba40ec4009813e34dc25a810b19b6040c61780051a7200c40698e210f5a1eac75187910dc639446328161001210ac282834c82c3040c617810b0812336a002c031037634cc16d8c2f02c2114c698809f1a6e1234002445388aa0582002c10b19b6027c69b84b501da1b0c2a584e50f561c3c3c886e30812228c72880051a6a319429186551e2232e4637815e82c30b6c0dd8d330062035c08b8eed19b5045e6178bb5007a027c69b84b501da072c36581170dca1c44393879d0f5a0b8c41586d502c2139439d844789060e3617b8cb882c3021404f8d37096a01b40768b6b0ab21024241848f1a6a148c65c817d034607540b08799071a375a204c0ed013a228c24d42db83760a8469882bb88a634f2150c1071a4a040c5da809f1a6e34cc25a80ed01ae035480085b50c8a18ec69f40a78a961b0a018c09f1a6e34ec018854f1a72029c112cd330377111c69e40a7813e34dc69d84e101a6035406b809f1a6e154c66d879f185e044469280a704fa0a141408cff1a460b6c14e40a781a6035406b809f1a6e154c66d879f185e042c5da803d00ce0444692854f1a7212dc07687f70dca3a8c36c8409103a0b9c366853b1122)) (q (ReplayFast.packedGroup 6 0x202c69b80050522009c2a580fb0139011e28d80268013009c2a58179008e30bc02b81930322336c65c81a3014234c408f8d3701fe075c39386d9277600245da411f814234c40238c2f0326336c0c88cb90346009c0bc854b00ea2ed402180a381ee2f240eb40a1808e30bc0c98cdb032232e40d18179004e028421c80a3014f11445da40a38a9603dc0eb87270e521b640518b8719fd028e79e84a318c20a641558d251a46189448440a1808e30bc0c98cdb032232e40d1808702f2009c2a58d3701fe075c393872b0db21ebc0508d3300da12d47cb80a3176a3c9c5c3809d05ce33fc1828d24814734dc0508d33096a011c617819319b6009c2a5817901fe001422a812f1a7102864e78047185e064c66d81911972068c013854b02f234dc07f81d70e561ebc39386d900ee3c9c5c38cff013a0c1421e9390813b11f424f82e909c9011e01381790a96028c5da80a119b6011c69b80ef1056029c36d8d3b0e5235a2023c09d1972028466d80a3176a011c6988027023e13d469c411f811e03bc0bc854b000a20ac36b86db0dc61ca40eb8829034e34ec69784cb0e2e18f469187371a4902760508cdb01462ed4013854b013a1cea050c0a3008e34c40bc8027031a07840f48cb9014206ac08f856b0ae234ec69c8cd30e061c3c5ce411f976a03bc03380851a6e34f40e680c9096a10f469940c983561c0438687991cf642c415c839706520d6c1d78d2e8147028c08f8d37004e011c69880c9000a115469c81790a9610fc69984b5025f04943f28c86824b06941da8505002a1c8a08fc04708a234c2064c0f50093114469b4047808e03bc07880a31769011e0bc80270a96012469c80c9190e047c22d84491a6e34cc25a8046823f05e42a58bb51fa634dc2b88cdb013a0ed2064c0491a72009c0bc854b000a04947878d3b0fca2ed47e98d370ae2336c0d485d4813b1b2c3934049800a02746438049019232e4013854b10561b6c394873b1e0e336a024c09d190e05e4002818d19b601242438d350fca2ed4098810b8a4634ea024c049000a04bc064c7e517690276289804902f2009c2a580c90a0a140c6998d3b0216063466d83b50e4a1b8c2d0809c821732e408f81ab004e01240bc810b013a1b84386815e821705043118049012a05e45b5848d090e124469b8d35088a15ac2b49193176a336c89d916308860b849218b9100c642f2064c0270a26188c0248179028e1e4c37380c91f4a02746998d37090e34d40858cb90356050a085c1790a46063469d8cdb0262042a0a3c179004e152c2e7872903ba0ed465c818d19b503261f680490a9622dc40b842f0856213c69b8d3b0b6a03242618d350ad634fc66d8fef04fa220469282812426348a097c82b01de3f4200ac78d0e0210ac00a8146814f03fc41586d70db61b8c39490b30e760e32013c02709ee34f40138d39014e34dc20b8457087a2ed46998105185e0a4c66d855b025226a2082c82b0db61b7c39487af020a14042828d3b190e3c1c66d855b0e76111c710410590561b6c3dc86d50e02034c28b8d350ab6153c66d8d3b1e0e148c0828c86825314042828d3b1e22321a013c0a71a6e001427a8d31004e11f40948ed7176904a602193bb0dae1e1c6478224804f13d469880a71a6e06ec69983ed004e04a45da8043233e4eea094c0051dad009e27a8d31000a1234617829300ae0a4466d8179032232e401381f51769009e0d180ff27761b5436d870d0e52075c2a98d3b1e22009a085c4451769029e053810b0a49029e0538005098e13c208bc4cb09e1042e68f85da820f110c69e410583ba32e2081c50501a74f9c41540a7898a1f12052c4391a65028e7748cda813f34dc03ac45d1a7901361dd8bb501f6021c02683c907ae34bc6928e77057e348ca4d9391175a169c447404d80b6001479784a719fe43c4849829f1a4a2eb493c8d228063001402a401d9e12321a004c00503e9001e0028fcf08aa34c465c8c6502f63c3c69d845b089234dc31280ff0aa6011c7368c2e800b001c293800902f2027c69b80071a7612dc00280d3025e0dbc0bb8d2f06e606d4691801d185e040c0838105176a349466d89090aa60ef43948e46803b0014004817906de34bc09780d302ee0dcc69180071a7606d404f8d37096e03b400e8d25021a2ed403386cb28b90076002800902f204bc069817706e6348c044836f1a5e0b140038d3b036a0b8c140801d176a042c66d818100ea319200ec09f1a6e001c69d84b7000a198432f80ed00ee019c01e949b17e61b345d68d35091a22246984009813e34dc0038d3b096e00140768009185e007466d810b02222ed4692804d0146321c0528b9d006232e2052c03d00ce02143888e7f0db21b9c066881d05ca026a018c1111a4a042c5da80312485028e0968f08809b001c69d8005035e06cc0da8cb9190e34bc19e909a803b0024617809f1a6e001c69d84b7000a03b42a981a9003a34bc4738c87008e34c402685430ef61cac0eb404d800e34ec28685030eb234ca023c48d26c63e9200ec0071a761ac47f88d3e8013027c69b80071a7612dc00280ed0206041c0828bb51a4a336c033800911ce34bc1de82bf1846230c3914009813e34dc0038d3b020a336c2a98103176a03b464383b50e4e1c8c36c87430e82002436e8d32800f001404f8d370462336c02680071a62) (ReplayFast.packedGroup 6 0x11f400c8d37002a34c407a8d3b09960502023c04b1f6600c63c987970b9e1b7c05c93b0802b321c00c8d371a66005461780a7002e34d422681031a71005664380191a6e005c69a8d330976001c66d800918ca202c0c78cb9035600c46928451176a00fc07c8015089a34e200ac5051e36005436a40319016016c1588194803311f40048c650236005c69a8d3307e201b40038cdb01160014241847f185e34c402d875321e21d3c0bc8cb9035600c407d8101176a349422a8295054634e46918cff0a0a37dc0fd8018806306ac0048c6502363c4c0d5800918ca046c00b8d351a6612ec036800719b6022c9d891ed0a0a34ec69c81bd08aa2ed401f8f1b009a032436a40078062013c69b855301fe005c69a84bd001231940038d3100960fbc23f9042800f001c3db8d32800f013c0988c2f006234dc2a980ff0352005c69a800507e2001c69882bb1a7214046e587931d461ca43d6809d1f41001e00b8d3507e200c40278d370aa603fc25e847f008e13945da87ad000e3a8c6e5404f806206a400b8d35001231940278d31009601d4050845b08822ed469980f71e361b6444240a19a72005c69a808b009e34c401884bd035201d40138bb507de111419a8d32800f00c40048501014214340038d3880eb01d401881071a6614042ba4075817601d45da800918ca013c698804b002e34d401884bd1e361b5436d878d0f723ecc69984411a72154428b4075802e34d40278d3107de00c4222845b1a660cd469c404f809e32e40478075037e029c00b8d35006212f40048c65000a019c01f80f71e361b543c68785017a0ae407584cd099234fc69983f127c618cc2394075806200246328c8708a22ed401f80f71e361b543a180a4809f002463288d9014d012601f80a28063005c69a8031097612cc69981071a6d00c60248d3f006234bc0d38d3b002e34d4045800918ca00140278bb5007e03dc09a82c50036070c65c817b0661013e03a804e813f1e2c37f404f8012319469d80491a7e00140188d2f013e02cc02782c50036070c65c817b023a071c64381a7025e34e469b855b06660494698843f1a6502ce00b8d3500da34cc0598d37087e34c423f80b4816701b408f409f9a761364097800901fe03c407e8d37185e34944ad907d21c5013e69d80491a7e13640188d2f034e04bc69c80171a6a022c0048c65000a3aa437787990f121b8c3918105185e0234027809f02f205ec0598cb908fa070c07582d51a4a0ef40ed855b1a6e11142288d3326d234c204fc1a7002e34d404587990e463e8404f4105834e002463281810262402408281d504fa34941dd8880809300c469781a7002e34d4045800918ca0b3404d8d31009230bc02280f10262029c09ac067026901260188d2f059a069c00b8d35011600246328049176a019c01f80f7026b3a0c7534049813634c40188d2f059a04bc69c843f1a6601b402481a7002e34d4045800501fe156c65f8f970f5e02760bc809d202502d600b8d3507de0024632804b22e5026e097800926c9009e03380f71d06009a018cd3b002e34d40048c65000a072401884cb105a348c04d8d3100960fbc05a8bb5004e1b5436b87850f0e101c2438c2f011a18fc40f8d3e816b01d4018409b8062029c07b800918ca00fc69d81c9000a00c4265882d1a463a9c36b86e3016a30bc0c0809b0e6e09f469282d31fd102d636b8e610daa1cfc36c80f70012319401f806703920014265882d1a460e2c00b8d35011a3cf4405863f12ae18f413e81791a7e44dc15c8d25049a254c137909d0026068c09a4031825e34e469d80171a6a002463280051a6e04c407f855b185e023431f8d3f00622ed401f80471d4e34c436a86df0c8a016c39f87af1a4a027405a90d7060a09f46918cff03f60932018c131185e04bc69c8d371a76005c69a800918ca050c69980311a6211fc09b847f26d1050e002808d0c7e34fc0e484d501d60b4c1a14131801231940c08128825f0aec2628d31002e34d469b8d3d08be2ed4085d3bb0daa1e149014017802e002427d4007800e321a00ec00918ca046408d801c81eb47b4286870b0f2e3eca00bc0d3001231940978c2f087634cc0988d37025203d40c0817f19b632e422a8bb5002e1b540958c870e86042a095c12b1e1104be069800918ca001424f805b016605e40188bb5007e113469b80fb1e361b5c730812e828315ac27841378f121eb47104131889e34f2094c00918ca04a40048c65008a04c45da86fb105504c6098843f1a6e04c40a08d390286002463280451a66051c23e81370dfe1eec8458d3b0a02153c28b41479a6e03d40048c65008a3cda0a1cd3701ea002463280451a6a120c79b414182822ed469b80f50012319402280950df6005a0a0c455026334dc0048c65008a34c47d286e50dfa04be09b800918ca04a608d811d06ad047e2228d32820b03f47ad40d3801213e2050c50d06a1011e9dd8f310fb1009e0218ea68013002402384f68013011c69c80090f6e34cc0508d37101630bc0138d35020a2ed409480d2820b02840244027814234dc2288bb50012202c61787b71a6620ac36d87290f72011c69c80270a9639ac28b8c870a023c1c69d8523020902863db80a0820b32e439d8cda814334cc004800500622ed405087ad0db220ac6178417052102860238d390142041461740a18012)))) (q (q (q (ReplayFast.packedGroup 6 0x36bc56a85b116be221a0a1ced30ffa37042c788b312da434c2f68587120905064c383bb0d161ff46e088050da209f445688b115c6465c92c862b036a0e6c5fb85fb2606350c2df896c82632b9456e867115aa25b43138130826f100c988412f95aa189c0978ae5026219c456e41318b0a1844345846510b504be2c286110a3e28ec17886490fde1f3c300412b8b0a162c570928315c50496970896d0c0e0eec09286510b02194c2c58e4315c62b141c98abd0d0604a618a8662824b2b74970896d0c0e21e433b8ae5023a199c08fcc3b15c104764078f4b0fae14dc98d85fc822f045c30b822105de0a3c334811d064e06040c39358823b1d8c3ae86a70efa06148f341178442185c334874d0ea20aa470d8781064e479c0c186a682171ccc2f341078c1e087c192410597021f3c3f787cd1b82183c31592590aae465c8ea839f0c9103de35d8af6817718ac982407d8eb637043b087d3162e26cc4bd807d135502ae5f489310562318a053c38702d206340f2409580b6147c04a89a70a36144c00e810527de26e4308852f0cd23af204ac10701ee016c28f8861082e007408589bf0b260194941861b014e3b6c4ae89c30432116410a80ab12963c143098e1112020984176852309a202544bf828f01761d3488d898e8217147c28d80f7082e041402d89b1137227142c2860f1d0a19dc98787e1104211b472c934b1fe609a419c41078a3e016c4e2931b00b6147c303810501ee146c4dc89b11d0a19dc9878e5b0fc220844e185851cb240e44df904f0a1e09a2082c05b0a3e26c428d8539137103de02d851f1362146c4dc853900b6147c28d89b11d0e03dc4df860f0cce3a149aa40ff8c0e271207bc05b0a3e146c74380f70f9200743349269138903de20d84fb00b6147c28d8e871372144c07b92dd003a03fc09f86690a6e049c919852b134e11b494189c3205e271207bc41b00b6147c28d89d91386271474389b9136200743038669080901f65de898880b7146c07b89b70c0e144c4d491d30ffa37043ff8e590ce22144426809d21a6189c2de907f09ba12dc29b82bf0202149403e846d0f5248649ba85fd09ca26d44d9858108fa17b420d92a300b60eb42f240fd8c2238aa050c607014103de289866d01ee1a243fe8dc101fa0414987933d134a4a0c4e041058836144c4cf89af0c364a0c0a789ac81fb144c07e89af0cda1a243fe8dc1100a1b4416190fa81fb03f4289866d0d121ff46e080f7261e040e4d28be7026600749a4914481fb144c33686890ffa37044d5930f137903de28984e10a5e1f1c04e92ec80b7146c4bc89b3005e085487c801d81fa25bc00e896900b603f44b7801d01ee25a207fc52709f64b7494d40fd926e03f426e8c3b12d203fc4b391f709c239544b1896b0a3e17bc20b8e3908d639b443740ff926e30ec4b480fd09ba1c5429b8e551c6e25aa07ec0fd187625a207ec96d0c1e259433b86270b0a41dc3828c8880eb0e0c9459316803b1a1c307896d003a161403a9251070a0854725861f005100764b7896112da1614304822300ea3b4c3ff87fd1cb23704313801c80eb25bc3368075129903ee2e290852359016e07e8179083644844b2867112c6184441b8967264e1a2407d880500b63b8a07ec9650ce2258c3088665124e14cc8189327204103ee297825681ef186c941841912d619bc07b814f12d903de28984192506186c99384eb095e39b44b940f582ea24ba075c663108623ca069cc2d1866096c5c240cba77a345a064c9a706ca24ca05ece73179502ee1d592d88173096c65040b5951e28d45118221149500c61f180308167189c30f80ca815b3b540b240a7a4721084a048592814b0dfc13983a506f1028e30d833b256a42441d1817304e6028c464841308ed028e30d8425015a139a050c52f24950276303862723c1015e02b8127032204fa04dc5d10e2901d64b692d3126d00766e8801d0bfe0e2c4af82671221016e1788936809f0e24057819d042d01363378beb0b81012e31589f4808f2f5c12e8d64807f22345eb401d87220eca00cc2ff045e007401f804700963e4c00c82ef05da28da025c01d007e183c023804b045e0bfc1ac8d0705e244bc540404ba25e2882023c3e3007f17d411782ff06b2341c018c95912d2086c4a2401d85fe08bc519864300330d646834015910e4592004c24919fa33ea003c62b14f50016002809b139100160698009000e336c00a81b9000a146c0f64009800e336c00a81b9001231940bc8019176a00fc069801d025632e469485670ae234ec69b81af01f6235200cc00719b63f9400acd33000e336c0028c870032005428685051a7634e47b981791cda30bc22d8128802f0dc49d74015802e34d46998c87002a213c0048c650236005c69a83f1097600143c787930f22173c238814923da07749eb83291a7632e4697808f0c7e3b2489b4019990e34cc00b8d35001231945da803f003200c44274019808e2ed400a8c871a6614342828d3b1a720024632803f002e34d469980191a6e03ec78d86d50f0a228a00ccd33002e34d400c84a3114630bc365879c808f00246328bb5190e046c00b8d351a6612ec0038cdb1a6203d40238d3b0a0a06f469c85670096176c69b404b802e042c69a4019800e336c2b38005022d00560048c65190e046c00b8d351a6612ec0038cdb000a) (ReplayFast.packedGroup 6 0x332a0bbcca9088a2e4a0bac51107e61b22091c5390c5e18ac33b8659062214446cf82cb10d904862798313024504660bc835b023202640be8ccf1fea32bc009c72d1d161d1c009812104da0da208cc47d093231740138ffb17c101a623e817906b643a436180690a92134426a811902fa126420180271b3e313c7fd8bd8823304640ba8ff5199a335c6644175995a335c65341198a0a3a2c664811902ed01a623e81c3038e05d463a8069284a3a2c0c5801302420264384417582f205ec0be826518be0a446084071829211f430884e102e618bc316854b0cee14e429880e102ea43a40c281d1039e01c4062854916e2070c0e3839916ca09945b1407189a213545bb8b73011601b41f88070830b152c0ba814908fa43a427081790d822d9a0bac14908fa184427081730c5e18b4315854b0cee14e429880e116f605d45b48dc70992131c5ba8b7907e21e6c9f141758a9607440e781750992131c5ba8b7907e2022c2ef417589e2438c087810916da2d745b0806710561b648b341738a7219dc70640e18c4e3d2c0b990e901c22df20b9cb7f1c5e2dea0a4c1730a6214e433b81750cce183c7588f4b0722189c4cd814917ea25b20bac18502ea26fc8a58172830b05cc0c0c0951a5505ce0c281810a6214e40b9818703262e944108c011341064e4d185ef0d3a25d20c3c187080226420c3c5311042209c600878317de2cb20c2cc3b0303269c0bac5310b5d05ce99e88231002108c4d38531083e30ec4d041698c4e2d620b2ce4f03e904be04a815f025e30ec4c4412f825e00745fa805a825f00740af812f130238c44b8830902c2261c297898304e213dc27c8d2b129e100c099898921822632097c98502c2261c33b853900b604bc0af85f102ca2622097c15f02c205a44b8805b05e204bc34089870a720eec0b98c3b17be13e20b9cd211a1a3bac3788548825f00740b0898702be085410f821b1312253c097898b0c564cf441286d10c92181c4c6416982c2261c29c801d0cd24bac713867d232a370410a892905c60bbc4a78d6b130614bc602416582be17bc32d898a82c3057c0b08ba912e238dc4c5805b003a0c241308d47129e502c4c4416182be38dc4c581611312160c00e89810c1e18ac02d889b05e248320b0c15f0a421ae42f8869b11161a8a0afc15f0ffa370440286d10ffe39644c2898f107a05940b0898d0c4e434c303904f0fea17f429f85410c8e04042c690ee82c326340af88050da2189c0b04165931e11b40af87fd1b8226349cb90d282c324b402d415f9da6263a0a5c7c50f69050e00e821f00b5024e3038ed30cda189c3fa9255100a304c1d99079057e14cc36880930c8d047617887f4822f185429784ce81fb2eb402dc0fd0062016c4a28117127e14bc0a189431c6e251a08bd14b01fb02544a5805b128a252433687648063250402d89450cce00c449f86150cee25242c28627023900c607e80311296016c887894481fb144c07e813320f903f602d89450062252c00e860f17f500c60a4893d003a016c4a2866701fa250c35c80310b8e24ec1c8827b124a226492b4031803a016c4a289350062185c25840fd829224f400e805b128a03f4492814b022e24d20a5c1490a9603f4a0b8925127a016c4a286670c1e3ccc957838b072224e449d83151b4625241338585029505260af894b003a016c4a2866702c224d401886170d4e1d8c0a492bd1271052600e81f9029105860af82711295057e02d8c51128903f600e805b128a252430480fd006212840a4c75f127503f602d8945129216143de405ba06230ec74b894b003a250c02d8215029203f449f41499296007434787ff0eba052202dc02f00b634aa0a7c2150266416c0174149a456108402d84fc8287147c2c181430d7218ac27b8403243606b43e684dd1b8212e42bb414388fa250c74a84f70806155a0a0d11f028103de35c80f68283185c4034137a43a1baa098c619174504be2c7883880a30144740412b8c2640d2092c1e90d7a037a049c101096e024a08fceeb1df104165858393166d03ee4b6812501f604142f18ae4820b04145708149024a0e1434381310c3e392a082c0fb0652181c09283bb115a22c408285c314762b9408f835b2122099c313933f076641e476982f305ce06d43ff8805074239643688775209e3414323411f81f6049408285c315ca050c0a4410582921874092810521062b92082cae301f604940a4866f19b24b2c0a040fb94762af40828ae501f62b847478ae30a1e0522082c11f01f72af4092816715ca049435d8607029209f445688b10c4e38e409b8ae301f60412092c12515c225b4095812f15990496566812b12da189c092814f15c60524459858f14760bc43fa8ae50bd61e54482412b959a04ac55e8a3b05e24b0c4b6412b92da189c3038149159a057c324823b0fde0e2c5628e5907020c541ba826702562bd20afd3871599053e0a78ae502e2053c5728ed30ffa37043ff8e59159a0524972898707020c544b68607212d053e566814f157a475441187db18762b842b08a3a829f047c3158675159a05243078a3b05e244e44578649158a1fbc1c0831512da396484b4149828e2b941e98a8514760bb44b6860d0c921fbc3e792f5023d051e4b68a8527f628ea0a1ca3b130e3b4c404878317ee050c2f98acc8287163c459814313ca)) (q (ReplayFast.packedGroup 6 0x23740908c6305c6021404488a1112e086c0a883071b69051e91b876d0fbe0224045904f12450486090813f8a3e0022098c5310a5e21aa090c08b011222ec491812111ba48dc093d07b0ed90486491812110ee0e1c48d931727d6233c33c816f010e022c04280890c4e049493088fd071602bc9a5837910363092092c08b010a02243b8904b209d048645d891b0a6219a4083c08b0112494c49140eb8806022c04280890eee2484098842111f9037e0d181a91989034e2cd86870031033e7c9827d028e3b4c3fe8dc1100a1b444b682c3252102b61d387f081570074767812e814f048407d407d987e0aba03bcf0d056d018696e823280ab0c8407d405187724c5a020c06100a6118a012c2011969002627b8e310082029c00486bb0d26463420e840d04a6443410680ea80131aec8c680a70082115c3498403001201447188107070e02b401287c500b61aec21e86b51ba60f641e586050b4a44240cf8133027a103418f821110aa0074097807d1d9d01060048051070e1aec718869b0cbe197433f86af09f230740208e6d00aa3814774840d019e2c6489d8127108e05941b88212808338c402d802500a2002435d869b0cfe13e409d8c1d081a01dc0558041031a077c69440ab80a21aec60e83870d361abc32e865f001200943e280a71c620f640698115221213c47a68847052e084a03bc0510d760e1c34d86af0cfe197432f800900b6029c71886c508d203a406b8df30156084c8b58bb2801301441c386bb001213dc2d486ae801313dc05380610466081410380090d26198a004c6bb0f8a463401284f9001201dc8748e1680ef14942e88a1a80131aec028822f231a13e409983870d5e0a9410a802500ee3d8c7c1845107ca1b0c1c586bb0d3619ac012805b1c62002407d8979236604fa069d18d244502ae0be867f0ba61a6a028c7390f8a05d2012c6bb02ee15ec2bf8c3b014e0094117838521060a941f28e371c6248743e282ab00a2016c27b83cd1729009635d817701be014409281850d7605dc2bf84ef020e38c4053817b1c6e1f1402d84a509f2107406986b5004a0f2c055829081a7049c4aa8252804b21f401280d280a31aec0289074824b103401186bb02ee15fc27781f5030a119c27e8125046d061635d81770afe10e48904177987641d40f480a707b238c435d810702f638dc02d8051046e255440882530d6a2ecc0bb844320ad05f612a80e9119505ee7bc92ab0af505de26a8fad0bde37a20bacbdb09ed041e02d81070d764632083ce31187600744bb81071359049e3898e9280832ecc3898040820f4b3c4d540a7803a029c92484f70806049c0bd81750a6e049c27b80a724921aec45f86a31c6217c40838a710a72276c5394175814e465c410875d065a049e053862b09ee492435d86a3117e38c42f88457087a05dc0be8a4b030a465c41088250eba1b447678af106fe049c0ba86370c92001412e803e830b14dc29c89db161105f671886bb014e1a8c2f8817709ee115c31584030d3e19ac2c1860f170210443e687cf1b821f0c3f7836b24b23a248eb8649071608e428382e307d24eac1f0837f033105ee5c092630fa905de5238b0704d6087c5468385078d049e30786110f8a2c02083c309047e09840028175070a1fb46a38ab6814f13dc053812702ee492435d86a3117e38c42f8844f045e100c0be817b156a2a445178309020d05ee2018185149a05ec53c41858c26100c10d818523962c420c2c3091bda34542aa8d1282fb2c2c5aa8ab102f70c24110900e827f2d549468b58814f1aec05383851b924c4c0938d450a49029e35d8e31024e039c20e84f91a524a6c0b780a6824f1aec311907509ee017c09f817b024e0e146e48bda82f705dc35d84f70d4641d4311805f027e00cc11a817b249222fc718805104a6016c5d682d708063f8c1eb85a5117a05f458889f5160610cc548417d86120fe4083821b156905de0bb86bb0d4622fc7188ac109ee100c61d8ae713b614dc1b0896c82f738c46f84177917e05dc61d8ae682ef22fc3e28ad901f605dc29c86bb0d3e19ac30a84e107a638320bbc8bf15bd05d6389922307c105ce4458e0e8297199c2bc414988a213da091c91912d9046609181190c0e4952091c301024640c44de412398a204660a481190a26048c27c84f702662f6c0b7866d0d161ffc3ae801d1d9e05820a4c8bd0231048e28981230ce213e427b87c50266100c20d814921864b7c0b1821524ed05260b1821512da381c352912e826b4ae44b641238a26443427c84f70f8a052c02f8403081a106c0b1831d00721d14103866b1c121a9407190c300de45345a941198a26046427c84f7026603ec20183010836499470f41219d9e261a08cc5130a5e14543e2899e81c30c8c4b6409985e2265a04bca2705de296a038d333145501a67658986802714c429c86770a96052423e861109c203840b9862b0c5a18bc03884151d62203c3fc83dd0abe0e743b3871f0f4e074480f80690026056c0be91550ee1004e29c8531029218442708071082a1fe43d3871f0a26004c24c936b0315004e29c853102921844270854b0cee11f407081730c5a18bc03884151d620f742af839d101e1d9c3fc87a703a2407c315871f00d204643e587b307221be40bc835b012e02647d8813500260484091817509fe05dc7fa8b9f088a) (ReplayFast.packedGroup 6 0x27c43a818b0266416c47d408b8ffe1e8c40080030cca022c04289170ee2027c3638874813f019447d409b9cb222aa041c7ff1cb2022c044904f0006059c3ff875d0e96021404488cd123e227c309896d223a053c146401b80221ffc00d80498c1e3964831800312da4ae4449401b802e006c00b896c80371ffc00d804906fe026c916889f0106376448b40838f46020c04580850ee2028c47d409b8ffe1d2c04280890c260a2c176889280931da491b88da8037247c00bc003011602248118ed28023022c04480170ffe3964008401780061a2c33888e4801f3b4c001c00f01d6022c04480030e921f5c008d04f11dd000e075800f1106000c44e80850112184c176828a801f003c0018834801f003c41880170022007200bc21b0039004633482ef010a022409582a90f020f0c3a68e1b064e060c00b400f801e03ac434800310ca022c042808902561d243eb904f10e900362998c048007000c007808b011200340088875024e006a008c08701160224298801103121c7438c87df0ece413c1b388da802303ac043808911a223bc30380be801b000c008800c8037003c07580870112219c1b388688023022c044904f0fd21dbc00880eb003500460458089209e1fa43b7808706ce05844c3400d81d6000c05780870112236c477891706ce0e443b78907104e19dc35b85370a3a026a001c0af001e0e0405b80c10092000c43a88fb122e14cc24a928a8007003c04580890c0e413c31387e90fce1f7c72c87210f4e1fbc424800326b6218a001c607002200340018087011602140448533092e41ac82a818b0816027c09c40498262030c3038125009221aa061c87511f6062480c901e8093022c04481890e3a1c843ef8048818302dc1c080eb11de2384075800f10d214cc30580af01160214044904f0c4e04943f388e90f4e1ae481f912511ca137428e88ed0cee15dc2c28596816f452c057c00f01d6022c04488f110ee02bc2988533123623f4485867702ca2284491926107160e4446e851b138d02be08386691175003e007885e802f021404480ae801f03ac0078016815f184c45a4017802e4c5c0578017010e0224097836707221da43be83bf10620bac41a40af802e2274468808701122294712821b110501ce0428089025623ba024c6030ca21a9a00bd14b002e0e24024819b0a4e06f4694404980e6012200dc8d1246e229200bc017015e006c06180af010e022405b80c101b2048465e8cc705b23712090c0870112138446983670ede209c20088f481b302bc06c84e10722234a06cc389010e022465e829f0d5e330c34a8cd08187127417e85288183021c04488e111a214bc30880bfa05a229205bd0391f3214dc96d80b711c2049447740b78116022405b88fb118219e41c99260816f407c09287a124ea233200dc017015e022c04488e900363e6448b8627209e4b6c3ef88c7104a4a2200dc8e9010e022c044801a802f021c045808902de005c474801b922e261c827910506cd005e0b780af0036005a039c01702de006a024c087011602244748917209e1fa43b7836702de261a00dc0870116021404487710f421d9c09288db06ce23ba00bc0870116022447088fb209e1fa43b7816f06ce234a007c17901d602dc00680bf010e022c044854b0d7204841c4928b001e0a7c00b8cbb0322063c6338ce10a3a15fc02481d7177e1c9c22886fd215e354a00bc6b9281a005c8459120802f0e24945801703c207ac83a40178d7201ca007c6b9281a324404580850112003c4068c37254630240b78523187245ec605850d11ca240c46b89070722193c313816c801f14740a38be5011602141c4928b053630ac14b8c3d0d7231540078c570af615dc0f0885718b6006c6268501018230c410480170d62312a060c08b010a313405b80c3017e030412c8ffd02b9006e045808508863162007c0850116051c5f2838925160a6c6158297187a09f435c854b02f2070c0a88c4b001e313406c87571852079c2b5801b18a6191462d40d98116021412f8b8308963162007cbe5038602140458c550a9605e40078c31249a05ac06c8c29038a15fc3ab881504be043c5c140d9816e030c05f80c1011602143d880d9181d003e2a581790116021412c800f0eae30a20a8c2d921320dc43408d0a801f2f940e18011001e022c04281e700362f7462d414787124a2c14d82970d7250340078087010a4a8c0a38c1b0336305461081e103ce05449268c1704b2149c00d908b184a309c60f415183ce0784139820b11fe1c520a3c16f0d72148c83a8fe700e5048607588bd024230ec3104121a5160e0c00e80850112211441a8841246e1db4154812a81d7048407580098a3a0022075c14710ee05dc4508923024205d4490860702a2021c045808501120cec45d88dd26ba1db415487a50fbe03ac14689d50c0505de0a88dfb024105d60a88923024205d46fd88a082eb418c3f487510c1205d444b41519246051c43b81210d7a1ab445d84950a6623f46e48f7d114205444904175810a02241634147924622ec0a3838b011602240ba892120c61fa43b7923711ba0e8c467867924c105d60ba8999024105d645081659246225c45d860d010a022410d81650e920a320b2c08b011248a20a8c0850112418c8298776828f22ec0908089028e502c44b8921043e12ac4914147828e))) (q (q (ReplayFast.packedGroup 6 0x3704040809c806305bc0528db5269601447ab865f0cc2206c12790390c5200c43e08c85265d020676987fd1b82201436890d30fea181c43d80810125027633680290d0e2c3c83f853720723ada049c0290141015676987fd1b8200a45898bbd169d013e0148b2927f62a6200cc6870032016c02780290126393476987fd1b82201436880290126015459d404f80b6013c049c66d02e23b4c404878305e21b3c778838b0bf2024a027c66d242205c476987fd1b82201436887ff0eba0ca4014805b167623ac56787f50b7e21ec83f90d305ce2ce40da804f07ce0e84767813306c5024e0148b29023a2c6a037c2c324a9015643d87f50102434a026c16f07060b447ca402984463b4c3ff875d0f9e00a4037813300aa13dc2019147009a47e202ac06f09ea4484066805502c6031c03784f502663b4c3ff875d012600a2037c06f02323b4c3ff87cf0052185427d84f90806451c8fc896d0ca6087c952852f0a3629da049d1210a8e029a037c0290c2a04645e040558052185476987ff0f9e08542d184032242167c32b875d0a8e0152026c65701c100a6066859b009a01bc02681671da61ffc3e780cd0052085410191b12122033a037c0610051013630780cd009a058c10a80e31da61ffc3e785a30806167c2c080b7258a4b7427d8ed30ffe1d740b18215015a08dc037404d8c1e033405b8ed3012649542a587ff1cb21f3c026838902f2046405991470c4e02749369375096e0fbc29a40938ffa37043ff8e59016e033408c80d30c4e024c93640d381a62cc205bc1711da6040c0268381062a200405b40d396822d1c2008b22816f19b405b40d19cda0ada067cb2312da42ec53640b39da61ffc3b4875d164625b40598b30815b2c847658ad8809b3b4c3ff8e59009a189c9b680938e0a4dd2026c60f009a04d4518408b819a07fa026c04d1da61ffc21a83d2809b034c0b38ed30ffa370440286d1234e14dc026892d1c8a137406980cf244e1af40b38ed30ffe10d430b87cf0b3607fc51f86830afa078c293808b01264202045d10d09f64dbc1218403108604ac2ce400f819a022a004c00f18c602b429b838b0012471c00640ad801e002463180d12222489c27784e9015a0d52007c2f905f644440f483871bf60a9c0cd851b17d2003c44a412b8b02198a093c16f05063d5a092c60716a2199408c8627013a0cdc347854d1db9028631392ff0232028459f412187b6290c5308a371a3a298a083c221028100467658ecf042a004207fc003142503ae0728d2881b3464c29284d51a89033604a87c48197115c27b40bf843e02fa040c2e309ba14dc04040c9843e36aa057c62723621f4405740c3865205c2041c1b50982205c3cb80828183189c5ad40bf8c1e0bc46d58bf50efa1fbc564864c8177032c68d40b78c4e02ba059c3c103960e4413f40af8fc6208c84a833880d3283403440a38bc226b40f78da8813f39d45d3406980d203ea04dc6650d1e1ffc40286d10ffa37044b68bf705861f2a042c1731bc1013e08084b7009d013631585830c1e0ca4769804d250a02ec96283b3100a21cc3ee86d10e6a475c98184b502020212049c683079d022e11781628007000c04940278006009a044c0031cb9021e00187be810b000c86d408380061bda039c00301990196001879880af000c754404f80061bd2024caed018900c61fd83ff0bd1003e2658eac801b00344dc801d0cd2271400789a70c1614bc3538763006211b4295809509f21ce4099934b015500c600689b9001e269c00e8669006221b2007c00d138a00743348e850c0e06044df800f1d0e4acc8838bff22a6257426e8048801f06044df8e85001a271405993170c8609a4606400d917a269c02789330a6600744e2860b001a267435e86690df21f4402b8385224a003c4df4057938a189c45e89a7009e24cc299801d0c1619a402b815b136219dc2848f4a80af013c45e80c9134e24cc299801d0cd2271430586a70e4225f40c5404f917a00344ce86bd009e370c02b8bdb2241015e00e895d138a056c0b7812f04d24d743b682a90512252a027d231276a04cc4df800d133a22f44d389c5003a218423a8279009e056c0b7812f075225744258bf118c5013e006899d070e1af435793b5027a26fc0f488bd138a066c84989b118c619dc1c5833e809311b42018f748063100c00dc09509ed0046099804e801b3a144e2800d137e26c433b80110fc6208c9ba87050d6500464df801d0fa2003e93d894a801b4c74006800f02be26c433b89c51d0a4b0c4bf8c9926110036007815f077600440068a5f001e057c008800d0c3a0e0435784211a56416c2b78565002f015c293400d801e057c0088381126603fc00e83bb0cd2269c0068533138a37043eb86a726761e0c4bf8315212e270c341803106b23b441c581f6802324cc00e866912ba0bbc0c089a70b72086c4a5400f929600741c8830b15f625743bf9139122608544e181b7137d000e00787ff0092000c00883bb002e247c76987ff0e361d2c00d8073113e019443a81892062245a00dc01b10b2000c00b88fb002219b431586110bf60bc4449401b8006005c48f8011077605c404380891da61ffc3b483670bba236a008c00300221a2c33680028023004400d87ff0136000c0b3891f01061ffc04d87ff010a502c04540858e36021c04286a50c22) (ReplayFast.packedGroup 6 0x3aa0bfc17b2756365c0bec45d26fd05ee29c8a7482f318dc3158d9882bb094c12a80370a59041664d8cf31b0614140ae40f787161aac07b810506ea36fc4fc40c180de41ca00cc0c1014604c409f80191a9503f611780fc813b3e3427b409b813a026a090c09d153d00a604e8028802302740084075813a0482001c09d0005000603a800082ef02740e9407f813a01fa0bac09d0925003e04e800e8133027404c4071813a01c204bc09d012d03de07b8000820b02740824173813a4dca0b8c09d10b905be04e85f482db02749a1416b813a1bc20b3c09d0e0d059604e8a5082c702747754161813a07020afc9510001057604e86f282b71a340004151813a12120a7c4890001036e04e80da828f027474d4141813a2bb209fc09d050d04f604e8ef8827702744f541398e2a000209ac09d15f104c604e8af280c70274031412b813a483a093c09d07b5049604e91308247473c000411f813a4a4a08ec09d26ed046e04e916e82334e04000410b813a18c2081d28b000103fe71c800081eb380400040ef9bca0002075c6a30001039634d800081c71ae400040e18d26000206cc6810001034e33f8000819f027459b40c7813a281a061c09d1655030604e83b0816f02740f840b3813a0c0a056c09d076d02ae04e81f2814f02744c840a5813a265a048c09d1329023e2f78000810b027417f4069813a298a033c5f10001017634c800080b31a8400040558d3e0002028c6970001012604e88e2807702741a94033813a0122017c09d1325004e00080131a2636442f785f1003a016c10f80548027000400985ef0a3e3792009c01322f6000404e8d910be20c3c10a8c97005e007402d8033012a36342818993121e25da019c0011b2217c402a8d8f1f5a35fc019850500a100ce48e89ac805f325c000868106520c3c91082150026056c047801d06920c54421880317be04bc01d8059179e31ac7598c4501de046c0d881a08027000400e805b002600cc017827d070236442f88055043e344c705823300a600ec02c805d179e3114034881280ab027402d80991376357431591311b2500ce00080131c6e17bc01983150a4e01bc7618c7a8067000471b802f002645f4293852b09a20312009c0550026021403380eb0002027418c80330d0209441a58afd2701019e00085ef1b21004e000809d00aa0214340802f025e016c661806719de0034379801305e20e446ae811f1add004e04e892b00262652033c09d00aa02147ce80671add02162ae800080cf04bc1af80671a9d003600082410a3e003435040678002027404880550d02147c0528317183a49bc7f585950a31015604e806318d9014628f8d8c805f02740858c34802f00dc41f82751b45003600084f700a20e2409d910d00aa1aa4348800d005e169c1088016801b01441c4813d221a003400b8211063d005e04e8bab056a01bc00b40558002027427b8051027a04cc8868dc31baa5034027831f081a24bc0ad819100aa1a040334055800202748bd910d0d3e2f7c1088e3b06a60ab418b8efb069d014604e80010d72147427b8085281a01540c682d6809f02740b790390a5601bc02784d10f820142052c50b000102860218078813b04fc000409ba27236cc59a4093993e36742818d988117001411691990a061762013c02719d5020e3588d6081032e3c5e6803f00f714144d6401b8836006a039c20b00df0394714406b9a0208046fa4069988a330c0bf8c6a80cf007409780631b750156293852b09ee15149894051853e44ea017c589005d013e1c1837b06f207247de404d80da020a018c0211065005600a8518805f22a427b402993260e4c5234019918a32ac2818db0802328341ed8f3323fd00366f5806080030004006400f86e24a52005c62b0181002627080cd1695000e17682f115450006066800120620004017800304524b7410a910d1da61ffc3ae86870836143c27d84f70232036409980090f2a370c2c983d504561afc23c800b014e4bbc04d400ba7d640e41aa8eed018a049c1ef4009a21a20ec207823701e9000e000800308360004017804d1da61ffc3ae84fb026602aa001c001005e4b7420d87eb09f500060008009001d0006000800900522874066816324222d3410a853302450006001838106b600442a58ed30ffa370440286d10cda09f4004805b0d0e434c3fa860710f6189c83f811d05e60b9c25b81b500020e8419480c30d7a01ea000ced3100a1cf43ff80290ee61de43ba872f0f5e01cc272806b00ce000400588711cae0062001c009019a058c10a92110052000c58f8919158d000e0b1821524223b4c3ff875d00523b2c4f380291b5e23dc00140119da61ff46e0800900520044303930f061a283a00cc22704c500460048029121a03fa004c01900624fac0278019005200244b6801116510026027805b003200c40048ed30ffa3704014868700aa0044028898680ab3b4c3fe8dc100521a1c07d8051a61e0492008ced30ffe1da43ae937b00222452027c05b003200c40048ed30ffa370440286d10ffe1d749789317009e01a4037805080133b4c3ff875d070e07a400486bd27d6013c1e88051805225b49cd8ab6806300643438031001207fc2758355244e08f40fe40318032022c014805100322d5c02a8b2901020e2c0188b5b1cd240e2040c029203a2d3a028ced30ffa)) (q (ReplayFast.packedGroup 6 0x36402c80670192015435586a90c8201f2004c00701b2015435486ab01b6032402c8067001200d4231840d01b219cc03e82110b3200e409480308013001c06c805900ce032402a86ab0d52005c0ad81630012464c7c6843707fa12a401b8023061e0c54164813d27e605441a24009800e056c06c805502c61524064812505c6004c02c80670d521aac06d80b3002e00142318403001a00248cc803f0a9e02e412d830f0082210c1a3838b0135002600380d900b2019c064815b003200245aa4019800e03240ad81630a92006402680fb019e03344898b45130e40e42b9401985c6183c3338bf507a61fca006c00701b201640338017128a00341c583450232054a006c60f0192056c2138069147e29d40268244800f0084003909b0032005c002815502ae04b40b1917d001900867a180078032032400b800702823e44024805b000a4eac010843700ae02044d6825d14c9001e00380c90c6d003602d80630179001e0648007001a0272010d391175a019c187400d800e006400b80d701ce05ac26484d500264e8c00680ab000a016c9ca80bd0a9e059a006c4d5099204e2003c019002e001406480250042001c9d180290101001e00680e701ae008400b80c9005a0014012801909961344003934b000a02dc02d8045013d001e1c080e300aa197c6d18103002e001414d829f175a03cc00385d723ca2f5a006c017019200b41c0800d01c6015432f83771b6a1ce2006c021002e03240168381000a009400c80b3010200a405485490f82197c0e1805b013e0034022c05702ed00a6014804704ba020a010c017019200b41c09323000a009400c816302d601143768da30cbe015407180b30a920204014805904b6019c05d82a3004100a60038093005101160b5816301aa044408a8013008a038c19540458166152400f8166804305ac0b186ed1b46197c18d805500c205c200cc0c9002e00640b1816b024a04340b986ed1cda0084022802d1b46197c18d805500b205c40338cf6808b00640b5803581920272016c005004a04fc098816513f2022c03385371caa04d2012cc93210e35b403d8d70804339b400c810d02d6058c3768173019204941718017000a09f475c909b0eaa05640cb8abf006a00b409d84371a9a339c6ba908718d2310402580c701e2011496186e8803f156c2a78cf28033032c00c80eb0d521aac06840198292032406580eb0d56440427b843f01ea02cc02c865f0d52014c00b8461003e39b47b19169023a1b0c0518077003203dc67c823305ba041200bc08700d6470c044801701a6057c02a80251be9005e043806b0112470c04682530e2648740ae9071237200846fa801701d601cc05080651b3234540478d70814301cc6c38d111ada023e1e9821f00ce04d2032c07300ca0f4c0478d0f043e04aa047c62b026101966ba8065193d01ce003807280d7021c035808982c605ac43f406b8112036402a86ab0d520164033806a811303640478058810f021c06c805500b21aa43558089011f023c87b4089856a0acc04790f2810f470c09b80d302be015435486ab029a01aa039c1651ae901b6066800e80cb141409f4057800a011c01f85bb230d01362aa80b28017019c9588005019212fc026802707e216ec216878f0f2211cc901846f0bee12043b5800a809b019c22580fc802b03241288255004200dc10680d9002900f62dd8d9b085a1174227879717a635e436f825d0141003e013806d019202cc026805700e643a46dc82fd1b12042c47f849d0cf60b04076810f0226311c5e98087007a3c6c36a873f00ca02240d280df1ae6326c007811f015a0d046a8835b17420012039c0b30192009c02680570026040425a80c30212001415e810b0d8603046c5807309a2021c2a4835d038e327a085c6371b390426084806f05be3672084c0c904a200dc31b8d8b265e3672061c01301660324013804d0c8a015a043c0b319e633b403784d10a4603142a48cb719ce071c0a78c7d04aa141440c800480af356c6b084d10d8643a403980c1018a15240098ce31aca35540e382cd06ba3232026c02700da032405984c10a0226b40268057002636e47fb862b1ac9015e017854f167a29bc2719139072a06d4043404d8192009c0598501135a00bc0ba804d0026153c45c404d819213746dc8ff700ae00144fc82bd0b76019c22e844f17ae011c6bd80f917da01342b64057a1ee095487680d91bea0152013c0c91ab2042c00990e91b720bf46c18ff71b0e19ec16080271afa127447f8c4301da043c0898685179a33ac01e81a91e361b6402b40279b0a43a46c180c9018636e47fb8d87058219ec22e844f179a35dc29e80268187030c6dc8ff71b0e0b046c284bd05fa11742278bcd1aee121c6218109004e06a40d78ceb1982063c05b402782da009a085cd590c8a36146c3808f0c6d030e53482f1018503be2808174816702cc064c08f01dd02ce0648d950d8601bc06080b31b32042c9bf412b80ce002a085c6c300de02cc9ff85db12ae192c0e39389029e09542db810a819305e431b817d02d604ac0648013019a051a064c9ad09ba032403386c4819305ec29b853901f6033c5aa80c927421df4768412b82fa18dc29b812b05a64e8a0bec63702f226b40bd853702fe05f45e88e49274505f60bc89ad0c6e05fc87b817b1abe000c2e68df502fa) (q (ReplayFast.packedGroup 5 0x400d841d01fe0e3a001c003001a001400482d722c6013c98b400d801613da002c00b000a13da001c0950006003c00291208007003c004800301b2025407282470019003e04a801b025e13dc02d801d0806092c05289b31356026431c400da532002600180cd001a016c00e80e30012024408b80a68013003c33b800d00b6050c00e86ab01c600243bf80bf130e214c18b80af136d003e00680e3005e00744d480bf00b5003600d80e3003a016c4d089b3013219a426d4005800a13e2000c0e10001002e02e8000801301440004005881a017c0668005125d001e06c8002800b063494d40038076000604a8001000603d422791208007000c0158000800702cc064800101d60164355865f01b2001400184290a02001c6cd84cb0066176c06080a9038e00b2003c0050166000c280850500b203640648255237201bc64d400380060034064800109920272002c003000a05d46b14003800a0212000c0c90002001c07a80670012002c0014009800a000400380f500ce002403a400b81c614dc2bb400981c615dc27c84f7024614dc0998403039631cc51a8a23149a041c52540078026000400d8007000a02141178009000601d40a58e91019a002c68391950169002e0ba8071012e19143694003800a08bc042800302de341c05a9379024d000e00280851caa000c683821d0915001e04e84d709aa0504074815d000a0214003806701d6016435486ab0cbe19742d685ab02c210fc9c88072800f02cc002822f017602d40938a0d0726153c6b940018026001406c815b00b202cc033822f000218dc04e84d50236007c50680071a35000600280d900b2019c117815b010a004c00080090016358468b8121019a049c2708cf08017056c0378549018a071c0a74009800a08bc05980850a9e283468880ef1a0d00060ad8005010a0004236806c8003036402c80670c6e039c06b80e901ba000403f8431029d00060ad800501b2016403392f100aa1aac354808500264b9c000838b0162003c004801500150026002822f16de004468d40078c5605a2002c00501ce001c06c805900ce032400b800900fe0c54218834a8013001c06c8055000a05ac074805900ce1aac3548017114e47ac03e4005800e056c0118009000a03348714005800e036402c80230012110c0ad8005001b03340134005800e005c002815b0166032406c805900460024221844f001a006401280210a02205c01789ad0f2e015c01f85bb0dbe010c6b282f500f100966c18d9d17a635e46b083ed0cf603e401e400d819204940064023800e036473e8058804335dc6bd85010b7626b200cc00702b6005c0a2400d800e) (ReplayFast.packedGroup 0 0x80950012001c0724001801613e40018009001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30602 : (runProg 6 (evenMask 217) (s30602,get4 s30602 0) p30602).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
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
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h52 h56 h63 h64 h76 h84 h90 h100 h106 h107 h109 h110 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s30602 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3860,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z840 65),Z4980,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1706 u105 105),Z6896,(R Z1706 u105 105),(R Z1706 u105 105)⟩,(R Z2743 u61 61)⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4136 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1079,(R Z5195 u90 90),Z1079,Z1079⟩,⟨Z1926,Z7204,Z1926,Z1926⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z344 7),(R Z4595 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5458,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2194,Z7494,Z2194,Z2194⟩,Z3422⟩,⟨⟨Z663,(R (R Z4813 u12 12) u76 76),Z663,Z663⟩,⟨(R u126 Z1535 126),Z6713,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2507,(R Z7750 u28 28),Z2507,Z2507⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3882,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z882,(R (R Z5057 u84 84) u90 90),Z882,Z882⟩,⟨(R u106 Z1755 106),Z6925,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R (R Z2821 u117 117) u120 120)⟩,⟨⟨Z271,Z4247,Z271,Z271⟩,⟨Z1113,Z5241,Z1113,Z1113⟩,⟨Z1962,Z7258,Z1962,Z1962⟩,(R Z3121 u122 122)⟩,⟨⟨(R u1 Z401 1),Z4687,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5537,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u100 Z2285 100),(R Z7564 u52 52),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3458⟩,⟨⟨Z705,(R (R Z4853 u12 12) u76 76),Z705,Z705⟩,⟨Z1574,Z6779,Z1574,Z1574⟩,⟨Z2585,Z7778,Z2585,Z2585⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3995 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z935,(R Z5088 u84 84),Z935,Z935⟩,⟨(R u100 Z1849 100),(R Z6992 u28 28),(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R (R Z2877 u117 117) u127 127)⟩,⟨⟨(R u7 Z309 7),Z4327,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1139 7),(R Z5322 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1995 7),(R Z7355 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3318⟩,⟨⟨Z493,(R (R (R (R Z4759 u12 12) u76 76) u84 84) u107 107),Z493,Z493⟩,⟨Z1384,(R (R Z5721 u107 107) u117 117),Z1384,Z1384⟩,⟨(R u63 Z2420 63),(R Z7603 u52 52),(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3519⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6829 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R Z2635 u52 52),Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4044 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5121 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u100 Z1865 100),(R Z7058 u28 28),(R u100 Z1865 100),(R u100 Z1865 100)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z328 71),Z4427,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1175 71),(R Z5397 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u56 Z2044 56),Z7428,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3372⟩,⟨⟨(R Z623 u45 45),(R (R (R Z4786 u12 12) u76 76) u90 90),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1464,Z6089,Z1464,Z1464⟩,⟨(R Z2480 u64 64),(R Z7694 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3568⟩,⟨⟨Z788,(R Z4939 u90 90),Z788,Z788⟩,⟨Z1654,Z6875,Z1654,Z1654⟩,Z2661,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3864,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),Z5006,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1735 u36 36),Z6900,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u62 Z2777 62)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4147 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1098 u30 30),(R (R Z5204 u90 90) u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1935,Z7224,Z1935,Z1935⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u71 Z364 71),(R Z4614 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1239 57),Z5488,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2204,Z7515,Z2204,Z2204⟩,Z3428⟩,⟨⟨(R Z676 u30 30),(R (R Z4820 u12 12) u76 76),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u126 Z1546 126),Z6750,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2516 57),(R Z7756 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3895 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z897,(R (R Z5064 u84 84) u107 107),Z897,Z897⟩,⟨Z1765,Z6940,Z1765,Z1765⟩,(R u56 Z2828 56)⟩,⟨⟨Z290,(R (R Z4278 u90 90) u107 107),Z290,Z290⟩,⟨Z1119,Z5262,Z1119,Z1119⟩,⟨(R Z1971 u110 110),Z7275,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u65 Z421 65),(R (R Z4737 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,(R Z5573 u117 117),Z1341,Z1341⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z7584,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3472⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4869 u12 12) u76 76) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1585,(R Z6791 u52 52),Z1585,Z1585⟩,⟨Z2605,(R Z7796 u52 52),Z2605,Z2605⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4007 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z943,(R Z5095 u84 84),Z943,Z943⟩,⟨(R u100 Z1853 100),(R (R Z6999 u28 28) u52 52),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z315 7),Z4350,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),(R Z5341 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2010 71),Z7378,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3323⟩,⟨⟨(R Z517 u12 12),(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1390,Z5736,Z1390,Z1390⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7628 u52 52),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3527⟩,⟨⟨(R u71 Z751 71),(R (R Z4905 u84 84) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1635,Z6838,Z1635,Z1635⟩,Z2644,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4071,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,(R Z5141 u84 84),Z1032,Z1032⟩,⟨(R u100 Z1869 100),(R Z7128 u28 28),(R u100 Z1869 100),(R u100 Z1869 100)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u71 Z332 71),Z4443,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u56 Z1191 56),(R (R Z5404 u90 90) u117 117),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u100 Z2061 100),(R Z7445 u28 28),(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z3378⟩,⟨⟨(R u109 Z629 109),(R (R (R Z4793 u12 12) u76 76) u90 90),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6337,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2488,Z7717,Z2488,Z2488⟩,Z3591⟩,⟨⟨Z800,(R Z4947 u90 90),Z800,Z800⟩,⟨Z1658,Z6884,Z1658,Z1658⟩,Z2665,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3874,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),(R (R Z5025 u107 107) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u106 Z1743 106),Z6912,(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u62 (R u56 Z2786 56) 62)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4172 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1103,Z5217,Z1103,Z1103⟩,⟨Z1942,Z7247,Z1942,Z1942⟩,Z3102⟩,⟨⟨(R u71 Z368 71),Z4652,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1253 57),Z5494,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2215,(R Z7524 u28 28),Z2215,Z2215⟩,Z3445⟩,⟨⟨Z683,(R (R Z4827 u12 12) u76 76),Z683,Z683⟩,⟨(R u63 Z1557 63),Z6755,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u121 Z2541 121),(R (R Z7761 u28 28) u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z3979 u12 12) u76 76) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z913 u84 84),(R (R Z5069 u84 84) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1790 u36 36),Z6965,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u63 Z2836 63)⟩,⟨⟨Z294,(R Z4287 u90 90),Z294,Z294⟩,⟨Z1125,Z5293,Z1125,Z1125⟩,⟨Z1977,(R Z7288 u52 52),Z1977,Z1977⟩,(R u63 Z3231 63)⟩,⟨⟨(R Z436 u105 105),(R (R Z4746 u12 12) u76 76),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1369,(R Z5604 u117 117),Z1369,Z1369⟩,⟨(R u62 Z2364 62),(R Z7589 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3498⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4874 u12 12) u76 76) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1601 u127 127),Z6802,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2611 u122 122),(R Z7828 u52 52),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4023 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z966 u84 84),(R Z5102 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u100 Z1857 100),(R Z7020 u52 52),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u57 Z2935 57)⟩,⟨⟨(R u71 Z319 71),Z4371,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),(R Z5347 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2018 71),(R Z7390 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3335⟩,⟨⟨(R Z540 u76 76),(R (R Z4771 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1427,(R Z5805 u107 107),Z1427,Z1427⟩,⟨Z2461,(R Z7649 u28 28),Z2461,Z2461⟩,Z3534⟩,⟨⟨Z773,(R Z4914 u84 84),Z773,Z773⟩,⟨Z1641,(R Z6844 u28 28),Z1641,Z1641⟩,Z2648,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4097,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1049,(R (R Z5159 u84 84) u107 107),Z1049,Z1049⟩,⟨Z1894,(R Z7178 u28 28),Z1894,Z1894⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z336 7),Z4463,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u56 Z1200 56),Z5425,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R Z2080 u120 120),(R Z7449 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3385⟩,⟨⟨Z637,(R (R Z4799 u12 12) u76 76),Z637,Z637⟩,⟨Z1487,Z6581,Z1487,Z1487⟩,⟨Z2498,(R Z7737 u28 28),Z2498,Z2498⟩,Z3606⟩,⟨⟨Z808,Z4959,Z808,Z808⟩,⟨(R u1 Z1672 1),Z6888,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u100 Z2706 100),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3878,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z873,Z5040,Z873,Z873⟩,⟨(R u100 Z1750 100),Z6920,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u62 Z2792 62)⟩,⟨⟨Z267,(R Z4189 u90 90),Z267,Z267⟩,⟨Z1108,Z5229,Z1108,Z1108⟩,⟨Z1950,(R Z7253 u28 28),Z1950,Z1950⟩,Z3117⟩,⟨⟨Z387,Z4666,Z387,Z387⟩,⟨(R u121 Z1277 121),Z5514,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2268 u12 12) u36 36) u42 42),(R (R Z7529 u28 28) u52 52),(R (R (R Z2268 u12 12) u36 36) u42 42),(R (R (R Z2268 u12 12) u36 36) u42 42)⟩,Z3451⟩,⟨⟨(R Z701 u110 110),(R (R Z4833 u12 12) u76 76),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u63 Z1566 63),Z6770,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2556 u117 117),(R Z7765 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z3986 u12 12) u76 76) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z917,(R (R Z5077 u84 84) u90 90),Z917,Z917⟩,⟨(R u100 Z1845 100),Z6979,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨⟨(R u7 Z304 7),(R (R Z4299 u90 90) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1129,(R Z5316 u90 90),Z1129,Z1129⟩,⟨(R u7 Z1987 7),(R Z7322 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3302 126)⟩,⟨⟨(R (R Z464 u12 12) u42 42),(R (R (R Z4753 u12 12) u76 76) u84 84),(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,⟨Z1375,Z5638,Z1375,Z1375⟩,⟨(R u63 Z2407 63),(R Z7593 u28 28),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3505⟩,⟨⟨(R u71 Z736 71),(R (R Z4887 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1605 u127 127),Z6814,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2629,(R Z7846 u52 52),Z2629,Z2629⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4031 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z971,(R (R Z5111 u84 84) u117 117),Z971,Z971⟩,⟨(R u100 Z1861 100),(R Z7025 u52 52),(R u100 Z1861 100),(R u100 Z1861 100)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z324 71),Z4402,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1169 71),(R Z5368 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2023 71),Z7412,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3353⟩,⟨⟨(R Z545 u107 107),(R (R Z4778 u12 12) u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5843 u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2469,(R Z7690 u28 28),Z2469,Z2469⟩,Z3550⟩,⟨⟨Z782,Z4922,Z782,Z782⟩,⟨Z1649,Z6864,Z1649,Z1649⟩,Z2655,Z3786⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4123 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1072 u117 117),(R Z5178 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u109 Z1908 109),(R Z7186 u52 52),(R u109 Z1908 109),(R u109 Z1908 109)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u7 Z340 7),Z4530,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1210,Z5437,Z1210,Z1210⟩,⟨(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122),Z7482,(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122)⟩,Z3405⟩,⟨⟨Z652,(R (R Z4806 u12 12) u76 76),Z652,Z652⟩,⟨(R Z1497 u125 125),Z6661,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2502 u110 110),(R Z7745 u28 28),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3612⟩,⟨⟨(R u1 Z814 1),Z4966,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1695 65),Z6892,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2735,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),Z4984,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,Z6897,Z1712,Z1712⟩,(R Z2744 u61 61)⟩,⟨⟨Z194,(R Z4139 u84 84),Z194,Z194⟩,⟨Z1080,(R Z5197 u90 90),Z1080,Z1080⟩,⟨Z1928,(R Z7205 u28 28),Z1928,Z1928⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z361 71),(R Z4599 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5459,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2196,Z7497,Z2196,Z2196⟩,Z3424⟩,⟨⟨Z665,(R (R Z4815 u12 12) u76 76),Z665,Z665⟩,⟨(R u126 Z1536 126),Z6725,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u57 Z2509 57),(R Z7751 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3883,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z884,(R Z5058 u84 84),Z884,Z884⟩,⟨(R u106 Z1756 106),Z6926,(R u106 Z1756 106),(R u106 Z1756 106)⟩,Z2825⟩,⟨⟨Z287,(R Z4254 u90 90),Z287,Z287⟩,⟨Z1114,Z5242,Z1114,Z1114⟩,⟨Z1963,Z7261,Z1963,Z1963⟩,(R Z3123 u122 122)⟩,⟨⟨Z410,(R Z4715 u117 117),Z410,Z410⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5538 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u109 Z2336 109),(R Z7568 u28 28),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3469⟩,⟨⟨(R u7 Z707 7),(R (R Z4854 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1580,Z6780,Z1580,Z1580⟩,⟨(R Z2586 u52 52),Z7779,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3998 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z938,(R Z5089 u84 84),Z938,Z938⟩,⟨(R u100 Z1850 100),(R Z6994 u28 28),(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R u56 Z2881 56)⟩,⟨⟨(R u7 Z310 7),(R Z4334 u107 107),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1141 7),(R Z5327 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1996 7),(R Z7357 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3319⟩,⟨⟨Z506,(R (R (R Z4761 u12 12) u76 76) u84 84),Z506,Z506⟩,⟨Z1387,Z5732,Z1387,Z1387⟩,⟨(R Z2423 u45 45),Z7615,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3521⟩,⟨⟨(R u71 Z746 71),(R (R Z4896 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6832,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2640,Z3757⟩⟩,⟨⟨⟨Z87,(R Z4051 u84 84),Z87,Z87⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5122 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u100 Z1866 100),(R Z7072 u28 28),(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z329 71),(R Z4434 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1182,(R Z5398 u90 90),Z1182,Z1182⟩,⟨(R u56 Z2046 56),(R Z7434 u28 28),(R u56 Z2046 56),(R u56 Z2046 56)⟩,Z3373⟩,⟨⟨(R Z625 u45 45),(R (R (R Z4788 u12 12) u76 76) u90 90),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6213,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2485,(R (R Z7695 u28 28) u52 52),Z2485,Z2485⟩,Z3570⟩,⟨⟨Z794,(R Z4941 u90 90),Z794,Z794⟩,⟨Z1655,Z6878,Z1655,Z1655⟩,Z2662,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3866,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z851 65),(R Z5008 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1736 u36 36) u42 42),Z6905,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,(R u62 Z2780 62)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4154 u84 84) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1100 u30 30),Z5211,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1936,(R Z7225 u52 52),Z1936,Z1936⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u71 Z365 71),(R Z4615 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1242 57),Z5489,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2206,Z7518,Z2206,Z2206⟩,Z3430⟩,⟨⟨(R Z677 u30 30),(R (R Z4821 u12 12) u76 76),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1553,Z6751,Z1553,Z1553⟩,⟨(R u57 Z2518 57),(R Z7758 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3903 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z909,(R Z5066 u84 84),Z909,Z909⟩,⟨(R Z1787 u36 36),Z6953,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u63 (R u56 Z2830 56) 63)⟩,⟨⟨Z291,(R (R Z4279 u90 90) u107 107),Z291,Z291⟩,⟨Z1121,Z5263,Z1121,Z1121⟩,⟨(R Z1974 u110 110),(R Z7276 u52 52),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u65 Z424 65),(R (R Z4738 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1358,Z5601,Z1358,Z1358⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R Z7586 u52 52),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,Z3475⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4870 u12 12) u76 76) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1590,Z6795,Z1590,Z1590⟩,⟨(R Z2607 u122 122),Z7798,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4014 u12 12) u76 76) u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z956,(R Z5096 u84 84),Z956,Z956⟩,⟨(R u100 Z1854 100),Z7003,(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z316 7),(R Z4354 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),(R (R Z5343 u90 90) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2012 71),Z7380,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3326⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4766 u12 12) u76 76) u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1391,Z5738,Z1391,Z1391⟩,⟨Z2454,(R Z7630 u52 52),Z2454,Z2454⟩,Z3528⟩,⟨⟨Z758,(R Z4906 u84 84),Z758,Z758⟩,⟨Z1637,(R Z6839 u28 28),Z1637,Z1637⟩,Z2645,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4079,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,(R Z5142 u84 84),Z1044,Z1044⟩,⟨(R u100 Z1870 100),(R Z7132 u28 28),(R u100 Z1870 100),(R u100 Z1870 100)⟩,Z3018⟩,⟨⟨(R u71 Z333 71),Z4445,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1193,Z5420,Z1193,Z1193⟩,⟨(R u100 Z2067 100),(R Z7446 u28 28),(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z3380⟩,⟨⟨Z631,(R (R (R Z4794 u12 12) u76 76) u90 90),Z631,Z631⟩,⟨Z1475,(R Z6409 u28 28),Z1475,Z1475⟩,⟨Z2489,Z7729,Z2489,Z2489⟩,Z3593⟩,⟨⟨(R Z805 u76 76),Z4952,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1659,Z6885,Z1659,Z1659⟩,Z2694,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3875,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z859,Z5036,Z859,Z859⟩,⟨Z1744,(R Z6915 u52 52),Z1744,Z1744⟩,(R u62 (R u56 Z2787 56) 62)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4175 u84 84) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1104,(R Z5218 u117 117),Z1104,Z1104⟩,⟨Z1945,(R Z7248 u28 28),Z1945,Z1945⟩,Z3106⟩,⟨⟨(R u71 Z369 71),Z4654,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1254 57),(R Z5495 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2242,(R Z7526 u28 28),Z2242,Z2242⟩,Z3446⟩,⟨⟨Z689,(R (R (R Z4829 u12 12) u76 76) u107 107),Z689,Z689⟩,⟨(R u63 Z1560 63),Z6761,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u121 Z2542 121),(R Z7762 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3982 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5071 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1791,(R Z6969 u52 52),Z1791,Z1791⟩,Z2838⟩,⟨⟨Z295,(R Z4288 u90 90),Z295,Z295⟩,⟨Z1126,(R Z5294 u117 117),Z1126,Z1126⟩,⟨(R u7 Z1981 7),(R Z7292 u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z440,(R (R Z4749 u12 12) u76 76),Z440,Z440⟩,⟨Z1372,(R Z5619 u107 107),Z1372,Z1372⟩,⟨(R u62 Z2368 62),(R Z7590 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3500⟩,⟨⟨(R u7 Z723 7),(R (R Z4883 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1602 u127 127),(R Z6804 u52 52),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R Z2612 u122 122),(R Z7830 u52 52),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4024 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z967 u84 84),(R Z5104 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u100 Z1858 100),Z7022,(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z320 71),Z4379,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),(R (R Z5364 u90 90) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2019 71),Z7398,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3341⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4773 u12 12) u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5807 u107 107) u117 117),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2463,Z7661,Z2463,Z2463⟩,Z3545⟩,⟨⟨Z774,(R Z4915 u84 84),Z774,Z774⟩,⟨Z1642,(R Z6845 u28 28),Z1642,Z1642⟩,Z2649,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4105 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1051,(R Z5172 u84 84),Z1051,Z1051⟩,⟨(R Z1897 u45 45),Z7179,(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z337 7),(R Z4518 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u56 Z1201 56),Z5426,(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u57 Z2099 57),(R Z7450 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3386⟩,⟨⟨(R u109 Z641 109),(R (R Z4800 u12 12) u76 76),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1490,Z6633,Z1490,Z1490⟩,⟨Z2499,(R Z7738 u28 28),Z2499,Z2499⟩,Z3609⟩,⟨⟨(R Z809 u76 76),Z4960,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u1 Z1675 1),Z6889,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R (R Z2714 u84 84) u120 120),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3879,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z875,Z5042,Z875,Z875⟩,⟨(R u106 (R u100 Z1752 100) 106),Z6921,(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,(R u126 Z2815 126)⟩,⟨⟨Z268,(R Z4191 u90 90),Z268,Z268⟩,⟨Z1109,(R Z5231 u117 117),Z1109,Z1109⟩,⟨Z1951,(R Z7254 u28 28),Z1951,Z1951⟩,(R Z3118 u122 122)⟩,⟨⟨(R u1 Z389 1),Z4667,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),Z5515,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 (R u100 Z2279 100) 106),(R Z7530 u28 28),(R u106 (R u100 Z2279 100) 106),(R u106 (R u100 Z2279 100) 106)⟩,Z3452⟩,⟨⟨(R Z702 u110 110),(R (R (R Z4834 u12 12) u76 76) u117 117),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u63 Z1568 63),Z6772,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2560,(R (R Z7766 u28 28) u52 52),Z2560,Z2560⟩,Z3663⟩⟩,⟨⟨⟨Z35,(R (R Z3990 u12 12) u76 76),Z35,Z35⟩,⟨Z919,(R (R Z5081 u84 84) u90 90),Z919,Z919⟩,⟨(R u100 Z1846 100),(R Z6982 u28 28),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R (R Z2874 u117 117) u120 120)⟩,⟨⟨(R u7 Z305 7),(R Z4307 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),(R (R Z5318 u90 90) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1990 7),Z7337,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u106 Z473 106),(R (R (R Z4754 u12 12) u76 76) u84 84),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1376,(R Z5639 u117 117),Z1376,Z1376⟩,⟨Z2408,(R Z7594 u28 28),Z2408,Z2408⟩,Z3506⟩,⟨⟨(R u71 Z739 71),(R (R Z4889 u12 12) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1606,(R Z6816 u52 52),Z1606,Z1606⟩,⟨Z2632,(R Z7849 u52 52),Z2632,Z2632⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4034 u12 12) u76 76) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z973,(R Z5116 u84 84),Z973,Z973⟩,⟨(R u100 Z1862 100),Z7026,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u71 Z325 71),(R Z4407 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),(R (R Z5369 u90 90) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2024,(R Z7413 u28 28),Z2024,Z2024⟩,Z3355⟩,⟨⟨Z599,(R (R (R Z4780 u12 12) u76 76) u117 117),Z599,Z599⟩,⟨Z1447,(R Z5853 u117 117),Z1447,Z1447⟩,⟨Z2472,(R Z7691 u28 28),Z2472,Z2472⟩,Z3563⟩,⟨⟨(R Z783 u12 12),Z4930,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1650,Z6866,Z1650,Z1650⟩,Z2656,Z3787⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z4127 u84 84) u90 90),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1075 u117 117),(R (R Z5183 u84 84) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1920 u117 117),Z7189,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z341 7),(R Z4539 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1222,Z5438,Z1222,Z1222⟩,⟨(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),(R Z7484 u52 52),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122)⟩,Z3413⟩,⟨⟨Z653,(R (R Z4807 u12 12) u76 76),Z653,Z653⟩,⟨(R Z1498 u125 125),Z6677,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2503 u110 110),(R Z7747 u28 28),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3613⟩,⟨⟨(R u1 Z817 1),Z4968,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),Z6893,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2738,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3862,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),Z4985,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1718,Z6898,Z1718,Z1718⟩,Z2772⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4145 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,(R Z5201 u90 90),Z1088,Z1088⟩,⟨Z1929,Z7216,Z1929,Z1929⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨(R u71 Z362 71),(R Z4602 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5460 u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2198,(R Z7499 u52 52),Z2198,Z2198⟩,Z3425⟩,⟨⟨Z667,(R (R (R Z4817 u12 12) u76 76) u107 107),Z667,Z667⟩,⟨(R u126 Z1541 126),(R Z6729 u52 52),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2512 57),(R (R Z7752 u28 28) u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3884,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z885,(R Z5060 u84 84),Z885,Z885⟩,⟨Z1757,Z6931,Z1757,Z1757⟩,(R u56 Z2826 56)⟩,⟨⟨Z288,(R Z4263 u90 90),Z288,Z288⟩,⟨Z1115,Z5245,Z1115,Z1115⟩,⟨Z1966,Z7262,Z1966,Z1966⟩,(R u62 Z3191 62)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1312 u28 28),Z5566,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R Z7578 u28 28),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,Z3470⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4855 u12 12) u76 76) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1581,Z6782,Z1581,Z1581⟩,⟨Z2598,(R Z7780 u52 52),Z2598,Z2598⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3999 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z940,(R Z5091 u84 84),Z940,Z940⟩,⟨(R u100 Z1851 100),(R Z6996 u28 28),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u56 Z2888 56)⟩,⟨⟨(R u7 Z312 7),Z4342,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1143 7),(R Z5333 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1997 7),(R Z7359 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3321⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4762 u12 12) u76 76) u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1388,Z5733,Z1388,Z1388⟩,⟨(R u109 Z2429 109),(R Z7616 u52 52),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3522⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1633,Z6835,Z1633,Z1633⟩,Z2642,Z3759⟩⟩,⟨⟨⟨Z88,Z4055,Z88,Z88⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5125 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u100 Z1867 100),(R Z7097 u28 28),(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z330 71),(R Z4435 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1183,(R Z5401 u90 90),Z1183,Z1183⟩,⟨(R Z2052 u36 36),(R Z7442 u52 52),(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3375⟩,⟨⟨Z626,(R (R (R (R Z4790 u12 12) u76 76) u90 90) u107 107),Z626,Z626⟩,⟨(R (R Z1470 u30 30) u61 61),Z6273,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2486,(R Z7696 u28 28),Z2486,Z2486⟩,Z3572⟩,⟨⟨Z798,(R Z4945 u90 90),Z798,Z798⟩,⟨Z1656,(R Z6879 u52 52),Z1656,Z1656⟩,Z2663,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3868,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),Z5010,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u106 (R u100 Z1740 100) 106),(R Z6907 u28 28),(R u106 (R u100 Z1740 100) 106),(R u106 (R u100 Z1740 100) 106)⟩,(R u62 Z2781 62)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4162 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1101 u30 30),(R Z5213 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1937,(R Z7238 u28 28),Z1937,Z1937⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u71 Z366 71),Z4649,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1245 57),(R Z5490 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2207,(R Z7520 u52 52),Z2207,Z2207⟩,Z3441⟩,⟨⟨Z679,(R (R (R Z4822 u12 12) u76 76) u117 117),Z679,Z679⟩,⟨Z1555,Z6753,Z1555,Z1555⟩,⟨(R u57 Z2525 57),(R Z7759 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3974 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5067 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1788 u36 36),(R Z6957 u52 52),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u63 (R u56 Z2833 56) 63)⟩,⟨⟨Z292,(R Z4285 u90 90),Z292,Z292⟩,⟨Z1123,(R Z5264 u117 117),Z1123,Z1123⟩,⟨(R Z1975 u110 110),Z7278,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4742 u12 12) u76 76) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1363 u28 28),Z5602,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),Z7587,(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,Z3489⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4871 u12 12) u76 76) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1591,(R Z6796 u28 28),Z1591,Z1591⟩,⟨(R Z2608 u122 122),Z7818,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4021 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z958,(R Z5097 u84 84),Z958,Z958⟩,⟨(R u100 Z1855 100),Z7016,(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z317 7),(R Z4355 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),(R Z5345 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2013 71),Z7383,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3328⟩,⟨⟨Z519,(R (R (R Z4768 u12 12) u76 76) u90 90),Z519,Z519⟩,⟨Z1392,(R Z5739 u117 117),Z1392,Z1392⟩,⟨Z2456,(R Z7643 u28 28),Z2456,Z2456⟩,Z3530⟩,⟨⟨Z761,(R Z4908 u84 84),Z761,Z761⟩,⟨Z1638,(R Z6841 u28 28),Z1638,Z1638⟩,Z2646,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4086 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1046,(R (R Z5144 u84 84) u117 117),Z1046,Z1046⟩,⟨Z1871,Z7158,Z1871,Z1871⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z334,Z4447,Z334,Z334⟩,⟨(R u56 Z1195 56),(R Z5422 u107 107),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u100 Z2069 100),(R Z7447 u28 28),(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3382⟩,⟨⟨(R u109 Z632 109),(R (R (R (R Z4795 u12 12) u76 76) u90 90) u117 117),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1484,Z6521,Z1484,Z1484⟩,⟨Z2490,(R Z7734 u28 28),Z2490,Z2490⟩,Z3594⟩,⟨⟨(R Z806 u76 76),Z4953,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u1 Z1663 1),Z6886,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u100 Z2695 100),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3876,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z864,Z5037,Z864,Z864⟩,⟨(R u106 Z1746 106),Z6918,(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u62 Z2789 62)⟩,⟨⟨Z247,(R (R Z4176 u84 84) u117 117),Z247,Z247⟩,⟨Z1105,Z5224,Z1105,Z1105⟩,⟨Z1948,(R Z7250 u28 28),Z1948,Z1948⟩,Z3115⟩,⟨⟨(R u71 Z370 71),(R Z4658 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1274 121),Z5510,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2248,(R Z7527 u28 28),Z2248,Z2248⟩,Z3447⟩,⟨⟨Z692,(R (R Z4831 u12 12) u76 76),Z692,Z692⟩,⟨(R u63 Z1562 63),(R Z6762 u52 52),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u121 Z2547 121),(R Z7763 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3983 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z915 u90 90),(R (R Z5073 u84 84) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u100 Z1792 100),Z6975,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u63 Z2842 63)⟩,⟨⟨Z296,(R Z4291 u90 90),Z296,Z296⟩,⟨Z1127,Z5298,Z1127,Z1127⟩,⟨(R u7 Z1984 7),Z7294,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4751 u12 12) u76 76) u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1373,Z5632,Z1373,Z1373⟩,⟨(R (R Z2370 u42 42) u45 45),(R Z7591 u28 28),(R (R Z2370 u42 42) u45 45),(R (R Z2370 u42 42) u45 45)⟩,Z3501⟩,⟨⟨(R u7 Z725 7),(R (R Z4884 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1603 u127 127),(R Z6808 u28 28),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2613,(R Z7832 u52 52),Z2613,Z2613⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4026 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z968 u84 84),(R Z5108 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u100 Z1859 100),Z7023,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z321 71),(R Z4386 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),(R Z5366 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2021 71),Z7400,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3351⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R Z4775 u12 12) u76 76) u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5838,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2465,(R Z7688 u28 28),Z2465,Z2465⟩,Z3546⟩,⟨⟨(R Z779 u12 12),(R (R Z4917 u84 84) u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1643,(R (R Z6846 u28 28) u52 52),Z1643,Z1643⟩,Z2651,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4107 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1054,(R Z5173 u84 84),Z1054,Z1054⟩,⟨(R u109 Z1899 109),Z7183,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u7 Z338 7),(R Z4519 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u56 Z1202 56),(R Z5434 u107 107),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u106 Z2177 106),(R (R Z7451 u28 28) u52 52),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3388⟩,⟨⟨(R u109 Z644 109),(R (R Z4802 u12 12) u76 76),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1495 u125 125),Z6641,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2500,(R Z7740 u28 28),Z2500,Z2500⟩,Z3610⟩,⟨⟨(R Z810 u76 76),Z4961,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1689 65),Z6890,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2729,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z877,(R Z5043 u117 117),Z877,Z877⟩,⟨(R u106 (R u100 Z1753 100) 106),(R Z6922 u28 28),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,(R u126 Z2816 126)⟩,⟨⟨Z269,Z4203,Z269,Z269⟩,⟨Z1110,(R Z5238 u107 107),Z1110,Z1110⟩,⟨Z1954,(R (R Z7255 u28 28) u52 52),Z1954,Z1954⟩,(R Z3119 u122 122)⟩,⟨⟨(R u1 Z392 1),Z4674,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),Z5516,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2280 106),Z7561,(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3455⟩,⟨⟨(R Z703 u110 110),(R (R Z4836 u12 12) u76 76),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u63 Z1569 63),Z6775,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R Z2581 u52 52),(R Z7767 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3993 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z924,(R (R Z5082 u84 84) u90 90),Z924,Z924⟩,⟨(R u100 Z1847 100),Z6986,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨⟨(R u7 Z306 7),Z4314,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),(R Z5320 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1992 7),Z7338,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u106 Z484 106),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1379,(R Z5718 u107 107),Z1379,Z1379⟩,⟨(R u63 Z2411 63),(R (R Z7595 u28 28) u52 52),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3512⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4890 u12 12) u76 76) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1614,Z6817,Z1614,Z1614⟩,⟨Z2633,(R Z7852 u52 52),Z2633,Z2633⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4042 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z976,(R (R Z5118 u84 84) u107 107),Z976,Z976⟩,⟨(R u100 Z1863 100),Z7028,(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z326 71),Z4415,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),(R (R Z5383 u90 90) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2030,Z7418,Z2030,Z2030⟩,Z3357⟩,⟨⟨Z620,(R (R Z4782 u12 12) u76 76),Z620,Z620⟩,⟨Z1458,Z6017,Z1458,Z1458⟩,⟨(R Z2475 u64 64),(R Z7692 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3564⟩,⟨⟨(R Z784 u12 12),Z4931,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1652,(R Z6867 u52 52),Z1652,Z1652⟩,Z2658,Z3789⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4130 u84 84),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1076,(R Z5193 u90 90),Z1076,Z1076⟩,⟨Z1924,(R Z7192 u28 28),Z1924,Z1924⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z342 7),Z4547,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1229 u84 84),(R Z5439 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z7486 u52 52),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,Z3415⟩,⟨⟨Z654,(R (R (R Z4809 u12 12) u76 76) u117 117),Z654,Z654⟩,⟨(R Z1499 u125 125),Z6685,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2504 u110 110),(R Z7748 u28 28),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3615⟩,⟨⟨(R u1 Z823 1),Z4973,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1701 65),Z6894,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2740 u61 61),Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3863,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),Z4986,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z6899 u52 52),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,(R u62 (R u56 Z2774 56) 62)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4146 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1097 u30 30),(R Z5203 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1931,(R Z7217 u28 28),Z1931,Z1931⟩,Z3071⟩,⟨⟨(R u71 Z363 71),(R (R Z4607 u107 107) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,(R Z5475 u107 107),Z1235,Z1235⟩,⟨Z2200,(R Z7512 u28 28),Z2200,Z2200⟩,Z3427⟩,⟨⟨Z670,(R (R Z4819 u12 12) u76 76),Z670,Z670⟩,⟨(R u126 Z1542 126),Z6748,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2515 57),(R Z7753 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z889,(R Z5062 u84 84),Z889,Z889⟩,⟨(R u106 Z1758 106),(R Z6936 u28 28),(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u63 (R u56 Z2827 56) 63)⟩,⟨⟨Z289,(R Z4271 u90 90),Z289,Z289⟩,⟨Z1118,Z5261,Z1118,Z1118⟩,⟨Z1969,Z7273,Z1969,Z1969⟩,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4735 u12 12) u76 76) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5568 u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z7581,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,Z3471⟩,⟨⟨(R u7 Z713 7),(R (R Z4857 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1584,(R Z6783 u28 28),Z1584,Z1584⟩,⟨Z2602,Z7791,Z2602,Z2602⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4006 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z942,(R (R Z5093 u84 84) u107 107),Z942,Z942⟩,⟨(R u100 Z1852 100),(R Z6998 u28 28),(R u100 Z1852 100),(R u100 Z1852 100)⟩,(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z314 7),Z4343,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),(R Z5334 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2007 71),Z7365,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3322⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4763 u12 12) u76 76) u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1389,(R Z5734 u117 117),Z1389,Z1389⟩,⟨(R u109 Z2431 109),Z7627,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3524⟩,⟨⟨(R u71 Z749 71),(R Z4904 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1634,(R Z6837 u52 52),Z1634,Z1634⟩,Z2643,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4067,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,(R (R Z5139 u84 84) u107 107),Z1023,Z1023⟩,⟨(R u100 Z1868 100),Z7112,(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z331 71),Z4442,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u56 Z1189 56),(R Z5403 u90 90),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u100 Z2057 100),(R Z7444 u28 28),(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z3376⟩,⟨⟨Z628,(R (R (R Z4792 u12 12) u76 76) u90 90),Z628,Z628⟩,⟨(R (R Z1471 u30 30) u61 61),Z6329,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2487,Z7715,Z2487,Z2487⟩,Z3589⟩,⟨⟨Z799,(R Z4946 u90 90),Z799,Z799⟩,⟨Z1657,Z6882,Z1657,Z1657⟩,Z2664,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3873,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),(R Z5023 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1741 100),Z6911,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u62 (R u56 Z2783 56) 62)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4170 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1102 u30 30),Z5216,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1940,Z7245,Z1940,Z1940⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R u71 Z367 71),Z4650,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1248 57),Z5492,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2210,(R Z7522 u28 28),Z2210,Z2210⟩,Z3443⟩,⟨⟨Z680,(R (R Z4824 u12 12) u76 76),Z680,Z680⟩,⟨Z1556,(R Z6754 u28 28),Z1556,Z1556⟩,⟨(R u121 Z2535 121),(R Z7760 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z3978 u12 12) u76 76) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5068 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1789 u36 36),(R Z6961 u28 28),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u63 (R u56 Z2834 56) 63)⟩,⟨⟨Z293,(R Z4286 u90 90),Z293,Z293⟩,⟨Z1124,Z5292,Z1124,Z1124⟩,⟨(R Z1976 u110 110),Z7284,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,⟨⟨(R u65 Z430 65),(R (R Z4745 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1368,Z5603,Z1368,Z1368⟩,⟨(R u62 Z2362 62),(R Z7588 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3491⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z4872 u12 12) u76 76) u107 107) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1600,Z6799,Z1600,Z1600⟩,⟨(R Z2610 u122 122),Z7824,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4022 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z964 u84 84),(R (R Z5098 u84 84) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u100 Z1856 100),Z7017,(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R u57 Z2933 57)⟩,⟨⟨(R u71 Z318 71),Z4363,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),(R Z5346 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2016 71),Z7389,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3333⟩,⟨⟨Z531,(R (R Z4770 u12 12) u76 76),Z531,Z531⟩,⟨Z1393,(R (R Z5803 u107 107) u117 117),Z1393,Z1393⟩,⟨Z2459,(R Z7647 u28 28),Z2459,Z2459⟩,Z3531⟩,⟨⟨Z762,(R Z4910 u84 84),Z762,Z762⟩,⟨Z1640,(R Z6843 u28 28),Z1640,Z1640⟩,Z2647,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4093,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1047,(R (R Z5158 u84 84) u107 107),Z1047,Z1047⟩,⟨(R Z1893 u45 45),Z7175,(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z335 7),(R Z4455 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u56 Z1197 56),Z5424,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u100 Z2074 100),(R Z7448 u28 28),(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3384⟩,⟨⟨(R u109 Z635 109),(R (R (R Z4797 u12 12) u76 76) u90 90),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1485,(R Z6565 u28 28),Z1485,Z1485⟩,⟨Z2497,(R Z7736 u28 28),Z2497,Z2497⟩,Z3596⟩,⟨⟨(R Z807 u76 76),Z4955,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u1 Z1666 1),Z6887,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u100 Z2700 100),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3877,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z868,(R Z5038 u117 117),Z868,Z868⟩,⟨(R u106 (R u100 Z1749 100) 106),Z6919,(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩,(R u62 Z2790 62)⟩,⟨⟨Z265,(R Z4183 u84 84),Z265,Z265⟩,⟨Z1106,Z5228,Z1106,Z1106⟩,⟨Z1949,(R Z7252 u28 28),Z1949,Z1949⟩,Z3116⟩,⟨⟨Z386,(R Z4659 u117 117),Z386,Z386⟩,⟨(R u121 Z1276 121),(R Z5512 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u42 42),(R Z7528 u28 28),(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R (R Z2264 u12 12) u36 36) u42 42)⟩,Z3449⟩,⟨⟨(R Z700 u110 110),(R (R Z4832 u12 12) u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1564,(R Z6769 u28 28),Z1564,Z1564⟩,⟨(R u121 Z2548 121),(R (R Z7764 u28 28) u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z3985 u12 12) u76 76) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5075 u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1817 u107 107),Z6976,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨⟨(R u7 Z302 7),(R Z4294 u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1128,(R Z5299 u117 117),Z1128,Z1128⟩,⟨(R u7 Z1986 7),(R Z7297 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1374,Z5633,Z1374,Z1374⟩,⟨Z2401,(R Z7592 u28 28),Z2401,Z2401⟩,Z3503⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4885 u12 12) u76 76) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1604 u127 127),Z6811,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2625,(R Z7844 u52 52),Z2625,Z2625⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4030 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z969,(R Z5110 u84 84),Z969,Z969⟩,⟨(R u100 Z1860 100),Z7024,(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z322 71),(R Z4387 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),(R Z5367 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2022 71),(R Z7409 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3352⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4777 u12 12) u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5839 u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2467,(R Z7689 u28 28),Z2467,Z2467⟩,Z3548⟩,⟨⟨(R Z780 u12 12),(R Z4921 u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1646,(R Z6847 u28 28),Z1646,Z1646⟩,Z2652,Z3784⟩⟩,⟨⟨⟨Z141,Z4115,Z141,Z141⟩,⟨Z1070,(R (R Z5174 u84 84) u117 117),Z1070,Z1070⟩,⟨(R u109 Z1902 109),Z7184,(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u7 Z339 7),Z4529,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1203,Z5436,Z1203,Z1203⟩,⟨(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122),(R Z7481 u52 52),(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122)⟩,Z3390⟩,⟨⟨Z646,(R (R (R Z4804 u12 12) u76 76) u107 107),Z646,Z646⟩,⟨(R Z1496 u125 125),Z6653,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2501 u110 110),(R Z7741 u28 28),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3611⟩,⟨⟨Z811,(R Z4962 u117 117),Z811,Z811⟩,⟨(R u65 Z1692 65),(R Z6891 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2731,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z879,(R Z5047 u117 117),Z879,Z879⟩,⟨(R u100 Z1754 100),Z6924,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u126 Z2818 126)⟩,⟨⟨Z270,(R Z4239 u117 117),Z270,Z270⟩,⟨Z1112,Z5240,Z1112,Z1112⟩,⟨Z1957,(R Z7256 u28 28),Z1957,Z1957⟩,(R Z3120 u122 122)⟩,⟨⟨(R u1 Z398 1),(R Z4679 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1282 u90 90),Z5536,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u106 (R u100 Z2282 100) 106),(R Z7562 u52 52),(R u106 (R u100 Z2282 100) 106),(R u106 (R u100 Z2282 100) 106)⟩,Z3456⟩,⟨⟨(R Z704 u110 110),(R (R (R Z4850 u12 12) u76 76) u107 107),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u63 Z1571 63),Z6776,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2582 u52 52),(R (R Z7768 u28 28) u52 52),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3994 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z926,(R (R Z5083 u84 84) u90 90),Z926,Z926⟩,⟨(R u100 Z1848 100),(R Z6990 u52 52),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u7 Z308 7),Z4318,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1137 7),(R Z5321 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1993 7),(R Z7353 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4757 u12 12) u76 76) u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1381,(R Z5719 u107 107),Z1381,Z1381⟩,⟨(R u63 Z2418 63),(R Z7596 u28 28),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3517⟩,⟨⟨(R u71 Z742 71),(R (R Z4892 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6823,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2634 u52 52),Z3754⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4043 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z982,(R Z5120 u84 84),Z982,Z982⟩,⟨(R u100 Z1864 100),Z7048,(R u100 Z1864 100),(R u100 Z1864 100)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z327 71),Z4425,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1174 71),(R (R Z5385 u90 90) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u56 Z2038 56),(R Z7421 u52 52),(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3359⟩,⟨⟨(R Z621 u45 45),(R (R (R Z4785 u12 12) u76 76) u90 90),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1461,Z6029,Z1461,Z1461⟩,⟨(R Z2478 u64 64),(R Z7693 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3566⟩,⟨⟨Z787,(R Z4937 u90 90),Z787,Z787⟩,⟨Z1653,Z6870,Z1653,Z1653⟩,Z2660,Z3801⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z4131 u84 84),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1077,(R Z5194 u90 90),Z1077,Z1077⟩,⟨Z1925,Z7202,Z1925,Z1925⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z343 7),(R Z4594 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5457,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2191,(R Z7491 u28 28),Z2191,Z2191⟩,Z3420⟩,⟨⟨Z657,(R (R Z4811 u12 12) u76 76),Z657,Z657⟩,⟨(R u126 Z1530 126),Z6705,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2506 u110 110),(R Z7749 u28 28),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3616⟩,⟨⟨(R u1 Z830 1),(R Z4975 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1704 65),Z6895,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2741 u61 61),Z3859⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30602 ok30602)
