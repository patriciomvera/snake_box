import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s27152 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 123158724870216) (lf 155653) (lf 155653)) (node (lf 8707709974640019669132) (lf 1130496975964553252) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311307530389) (lf 101165136855062) (lf 119311307530389) (lf 119311307530389)) (lf 69826975096895)) (node (node (lf 5436219409) (lf 8486511182484352008250) (lf 5436219409) (lf 5436219409)) (node (lf 135802505322663) (lf 1103490773510832196) (lf 135802505322663) (lf 135802505322663)) (node (lf 1126020867820241098) (lf 891813892295540772) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3277119)) (node (node (lf 102815008776339) (lf 9371981937213971415130) (lf 102815008776339) (lf 102815008776339)) (node (lf 7084410014100092207262) (lf 972867685371379720) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 61029808136231) (lf 1071975470918910040) (lf 61029808136231) (lf 61029808136231)) (lf 3408249)) (node (node (lf 8338730055520019054755) (lf 1103472078591655956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120437257) (lf 7969849200743446724620) (lf 44535120437257) (lf 44535120437257)) (lf 2056437) (lf 109962706092076))) (node (node (node (lf 2483101701) (lf 136353669906516) (lf 2483101701) (lf 2483101701)) (node (lf 16040468655) (lf 138001058676774) (lf 16040468655) (lf 16040468655)) (node (lf 6376022087) (lf 936833390257373210) (lf 6376022087) (lf 6376022087)) (lf 3514795)) (node (node (lf 14161207443) (lf 8265096213702441074752) (lf 14161207443) (lf 14161207443)) (node (lf 34638576115755) (lf 1130534362313244752) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101305045) (lf 882806693175001126) (lf 15101305045) (lf 15101305045)) (lf 3342667)) (node (node (lf 10478164982626875817996) (lf 134700240912392) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115624304816) (lf 118759604551688) (lf 106115624304816) (lf 106115624304816)) (node (lf 1892581) (lf 972888576495386698) (lf 1892581) (lf 1892581)) (lf 3408255)) (node (node (lf 127005875298467) (lf 137998775877654) (lf 127005875298467) (lf 127005875298467)) (node (lf 119860593516738) (lf 7010456383720266088468) (lf 119860593516738) (lf 119860593516738)) (lf 958565) (lf 8043645201829859950636))) (node (node (node (lf 4899086345) (lf 8486340043499488362550) (lf 4899086345) (lf 4899086345)) (node (lf 11879686289) (lf 1130514568553513002) (lf 11879686289) (lf 11879686289)) (node (lf 991321) (lf 101166881308704) (lf 991321) (lf 991321)) (lf 3162395)) (node (node (lf 100615985488019) (lf 9150593976835685220424) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953559227) (lf 909808493555515400) (lf 12953559227) (lf 12953559227)) (node (lf 53332689952801) (lf 972878685991010346) (lf 53332689952801) (lf 53332689952801)) (lf 3277151)) (node (node (lf 2214846487) (lf 134702925594632) (lf 2214846487) (lf 2214846487)) (node (lf 8338874188302428700867) (lf 666609712812425228) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1630362445313294378) (lf 125354795368476)) (node (node (lf 3959808043) (lf 1130534358420930582) (lf 3959808043) (lf 3959808043)) (node (lf 14027448523) (lf 7969741118750436147220) (lf 14027448523) (lf 14027448523)) (lf 17114800375) (lf 9371981911925203976236))) (node (node (node (lf 1433745) (lf 7822320309438543102010) (lf 1433745) (lf 1433745)) (node (lf 65425170161687) (lf 1130534360165761072) (lf 65425170161687) (lf 65425170161687)) (node (lf 136354476007636) (lf 114355518177312) (lf 136354476007636) (lf 136354476007636)) (lf 3522857)) (node (node (lf 1261056276323024916) (lf 136354475212896) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 96114251527134608588390430) (lf 1071939182068416520) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15369789603) (lf 891820490707484740) (lf 15369789603) (lf 15369789603)) (lf 3359083)) (node (node (lf 4362346513) (lf 1130488178260787212) (lf 4362346513) (lf 4362346513)) (node (lf 6912811079) (lf 828747003226963980) (lf 6912811079) (lf 6912811079)) (lf 17114718415) (lf 123155772080156)) (node (node (lf 11068532857727317475340) (lf 137999849668640) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1728595) (lf 8781623037976501747732) (lf 1728595) (lf 1728595)) (lf 2089211) (lf 123157785346106)))) (node (node (node (node (lf 548883) (lf 139651399532616) (lf 548883) (lf 548883)) (node (lf 3288719399) (lf 1103490771363348516) (lf 3288719399) (lf 3288719399)) (node (lf 121510599237829) (lf 7969885235038023893014) (lf 121510599237829) (lf 121510599237829)) (lf 1720444884563509310)) (node (node (lf 114361021636748) (lf 9371981919621785370682) (lf 114361021636748) (lf 114361021636748)) (node (lf 9076653869361651925158) (lf 1130534361507938372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126020317460381850) (lf 7674737337554715590692) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3408193)) (node (node (lf 981871590655615122) (lf 9371981940512506298464) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9371810785588483047582) (lf 972868784883023880) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16040911075) (lf 7674737355146901635140) (lf 16040911075) (lf 16040911075)) (lf 3506553)) (node (node (lf 125905692565667) (lf 1130500273425743892) (lf 125905692565667) (lf 125905692565667)) (node (lf 119310502125765) (lf 675621310113693716) (lf 119310502125765) (lf 119310502125765)) (lf 2056439) (lf 123156845821996))) (node (node (node (lf 4630618117) (lf 136354072559706) (lf 4630618117) (lf 4630618117)) (node (lf 12819226791) (lf 1130514568285077542) (lf 12819226791) (lf 12819226791)) (node (lf 12618104422856315781142) (lf 891813891624452122) (lf 12618104422856315781142) (lf 12618104422856315781142)) (lf 3195149)) (node (node (lf 5704491029) (lf 9150593972437638709312) (lf 5704491029) (lf 5704491029)) (node (lf 1414164371814563866) (lf 666609712007053320) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6510338139) (lf 972878685722574886) (lf 6510338139) (lf 6510338139)) (lf 3342673)) (node (node (lf 121506572230805) (lf 16441933832) (lf 121506572230805) (lf 121506572230805)) (node (lf 4765294659) (lf 936856480001851400) (lf 4765294659) (lf 4765294659)) (lf 16711999689) (lf 3539327)) (node (node (lf 126456052375714) (lf 1130496975025029142) (lf 126456052375714) (lf 126456052375714)) (node (lf 119860593516738) (lf 738671705165398036) (lf 119860593516738) (lf 119860593516738)) (lf 2007253) (lf 109962706092076))) (node (node (node (lf 1206980094371930116) (lf 116560447045686) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 3959873587) (lf 1130534359763107882) (lf 3959873587) (lf 3959873587)) (node (lf 66526426865737) (lf 114361557975072) (lf 66526426865737) (lf 66526426865737)) (lf 3293467)) (node (node (lf 12215107735) (lf 123159530176596) (lf 12215107735) (lf 12215107735)) (node (lf 12953559197) (lf 693636807732150280) (lf 12953559197) (lf 12953559197)) (node (lf 123709890961617) (lf 891813893100847152) (lf 123709890961617) (lf 123709890961617)) (lf 3490145)) (node (node (lf 4228112411) (lf 138001997414408) (lf 4228112411) (lf 4228112411)) (node (lf 11953940559313576148996) (lf 6493920523659648335884) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 892973) (lf 100066027552796)) (node (node (lf 837765199746654370) (lf 1130496975293464602) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 16040714443) (lf 882806691967041556) (lf 16040714443) (lf 16040714443)) (lf 17114783927) (lf 1490998))) (node (node (node (lf 1695919) (lf 9371846811632964010042) (lf 1695919) (lf 1695919)) (node (lf 105015777091763) (lf 138002669437008) (lf 105015777091763) (lf 105015777091763)) (node (lf 1794139) (lf 6272640672762163413028) (lf 1794139) (lf 1794139)) (lf 3326251)) (node (node (lf 1269787) (lf 136354877866086) (lf 1269787) (lf 1269787)) (node (lf 106115691372719) (lf 909811792090447880) (lf 106115691372719) (lf 106115691372719)) (node (lf 1876069) (lf 107764488323140) (lf 1876069) (lf 1876069)) (lf 3506539)) (node (node (lf 2617548835) (lf 1130500272888872972) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177416278210) (lf 747674506507845644) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 16040960209) (lf 139648446742556)) (node (node (lf 130304007577771) (lf 16845832224) (lf 130304007577771) (lf 130304007577771)) (node (lf 14698586323) (lf 6125057705276382412822) (lf 14698586323) (lf 14698586323)) (lf 208914994790492) (lf 139650460008506)))) (node (node (node (node (lf 1335429) (lf 1867876) (lf 1335429) (lf 1335429)) (node (lf 4228243499) (lf 1103500666968145956) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834406084) (lf 8781587010278994346006) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 140204511707326)) (node (node (lf 3422773267) (lf 8265042170506912530496) (lf 3422773267) (lf 3422773267)) (node (lf 9076653868811560468630) (lf 138001997611078) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869853) (lf 972867685774458916) (lf 6241869853) (lf 6241869853)) (lf 3195205)) (node (node (lf 1286173) (lf 137999045009434) (lf 1286173) (lf 1286173)) (node (lf 175926223028272) (lf 891809487940616200) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040911047) (lf 7969903275824812474438) (lf 16040911047) (lf 16040911047)) (lf 3375485)) (node (node (lf 1026915284114751620) (lf 1130511268542185492) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564270279) (lf 7305586274501646270484) (lf 14564270279) (lf 14564270279)) (lf 2056419) (lf 139649520484396))) (node (node (node (lf 13221601413) (lf 136354475212896) (lf 13221601413) (lf 13221601413)) (node (lf 3288719405) (lf 134701315244070) (lf 3288719405) (lf 3288719405)) (node (lf 5973385289) (lf 792723697592205344) (lf 5973385289) (lf 5973385289)) (lf 3162383)) (node (node (lf 85771907383428) (lf 123158724870216) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015911276699) (lf 747674506507681800) (lf 105015911276699) (lf 105015911276699)) (node (lf 8523604059) (lf 7969885243834116915238) (lf 8523604059) (lf 8523604059)) (lf 3490133)) (node (node (lf 846763051944411276) (lf 134701314785288) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13624713411) (lf 108857959956488) (lf 13624713411) (lf 13624713411)) (lf 136354878750920) (lf 100066027552796)) (node (node (lf 2617548809) (lf 1130507970141470742) (lf 2617548809) (lf 2617548809)) (node (lf 6376005711) (lf 891794094777696276) (lf 6376005711) (lf 6376005711)) (lf 991351) (lf 125355869110316))) (node (node (node (lf 95118293049477) (lf 9150593966940080570422) (lf 95118293049477) (lf 95118293049477)) (node (lf 12550824099) (lf 1103490772168654896) (lf 12550824099) (lf 12550824099)) (node (lf 8120967257) (lf 972885277557686304) (lf 8120967257) (lf 8120967257)) (lf 3211553)) (node (node (lf 5972877333) (lf 139652204838996) (lf 5972877333) (lf 5972877333)) (node (lf 35738356244535) (lf 765694402843820040) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101264080) (lf 7969849220534656024624) (lf 15101264080) (lf 15101264080)) (lf 3424613)) (node (node (lf 6375858207) (lf 134704670638088) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182341) (lf 7305577262904345001996) (lf 125908377182341) (lf 125908377182341)) (lf 15906676909) (lf 105563585773596)) (node (node (lf 102266259726498) (lf 1130511268944838682) (lf 102266259726498) (lf 102266259726498)) (node (lf 12396644407632502259728) (lf 101165002637332) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1693419988264583256) (lf 125356540198966))) (node (node (node (lf 2214731789) (lf 136351925076026) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091735) (lf 138004682702958) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909905947) (lf 828755800930730020) (lf 52232909905947) (lf 52232909905947)) (lf 3309873)) (node (node (lf 10404368998033204142098) (lf 9150593983432754987092) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 140200686117023) (lf 96760244731912) (lf 140200686117023) (lf 140200686117023)) (node (lf 13134604257418382180388) (lf 972886383511928902) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3482023)) (node (node (lf 11476967587) (lf 1130514566540247052) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 828752500785184780) (lf 1646665) (lf 1646665)) (lf 1941713) (lf 8486511165991677591580)) (node (node (lf 97318390243469) (lf 138002265882656) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569875) (lf 6494001593950499291158) (lf 14698569875) (lf 14698569875)) (lf 2007277) (lf 119859653066816)))) (node (node (node (node (lf 1597603) (lf 119860995244116) (lf 1597603) (lf 1597603)) (node (lf 7449600047) (lf 1130496976098770982) (lf 7449600047) (lf 7449600047)) (node (lf 9003002018649834291348) (lf 747682203089240090) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3252619)) (node (node (lf 12013707411) (lf 123158187999296) (lf 12013707411) (lf 12013707411)) (node (lf 16644513974) (lf 1130534361910591562) (lf 16644513974) (lf 16644513974)) (node (lf 12839366271999406669852) (lf 828759099599880230) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3342663)) (node (node (lf 15944730714125) (lf 138002266234954) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691421873) (lf 107764488110088) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407143526599) (lf 972886377472131142) (lf 131407143526599) (lf 131407143526599)) (lf 3473789)) (node (node (lf 1368103) (lf 1103500665894404116) (lf 1368103) (lf 1368103)) (node (lf 972891882211819716) (lf 6125012668180596998164) (lf 972891882211819716) (lf 972891882211819716)) (lf 1859763) (lf 8043618180232095678508))) (node (node (node (lf 882795696851353733) (lf 139653278580836) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 11879702701) (lf 138001058709546) (lf 11879702701) (lf 11879702701)) (node (lf 8120967257) (lf 101166210138144) (lf 8120967257) (lf 8120967257)) (lf 3293455)) (node (node (lf 954848892909928580) (lf 9371900862525073948744) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227824150620029082) (lf 81366008102920) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690051153) (lf 828759099868315690) (lf 53332690051153) (lf 53332690051153)) (lf 3391835)) (node (node (lf 8117414155484147122316) (lf 134701985955848) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14161600707) (lf 118753564753928) (lf 14161600707) (lf 14161600707)) (lf 7449698347) (lf 1277980)) (node (node (lf 162730942447624) (lf 1130517865746268182) (lf 162730942447624) (lf 162730942447624)) (node (lf 7449731147) (lf 7674584206371291693076) (lf 7449731147) (lf 7449731147)) (lf 8523800631) (lf 8486484153190006341676))) (node (node (node (lf 94568470151309) (lf 9371981917422762115126) (lf 94568470151309) (lf 94568470151309)) (node (lf 34638307680295) (lf 1130517867491098672) (lf 34638307680295) (lf 34638307680295)) (node (lf 136903762026697) (lf 1071965570347876384) (lf 136903762026697) (lf 136903762026697)) (lf 3309863)) (node (node (lf 2214764553) (lf 136354072559706) (lf 2214764553) (lf 2214764553)) (node (lf 69823216705591) (lf 891795194289242120) (lf 69823216705591) (lf 69823216705591)) (node (lf 827491) (lf 8781623053369664536624) (lf 827491) (lf 827491)) (lf 3359079)) (node (node (lf 104464276209814) (lf 138004682096648) (lf 104464276209814) (lf 104464276209814)) (node (lf 8412670170696942895236) (lf 666609716973174796) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 13503584176538181550126) (lf 8043681221830785957916)) (node (node (lf 59926672416811) (lf 137999044821018) (lf 59926672416811) (lf 59926672416811)) (node (lf 15101206735) (lf 7674737328758622568468) (lf 15101206735) (lf 15101206735)) (lf 16712130777) (lf 109963645616186))) (node (node (node (lf 3288473609) (lf 8412697184591615311930) (lf 3288473609) (lf 3288473609)) (node (lf 105015642841255) (lf 1130517868430622782) (lf 105015642841255) (lf 105015642841255)) (node (lf 12765570287955624935450) (lf 7305703376888051138596) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3359035)) (node (node (lf 120407194837147) (lf 8486511200076538052698) (lf 120407194837147) (lf 120407194837147)) (node (lf 140200551866543) (lf 118753161641992) (lf 140200551866543) (lf 140200551866543)) (node (lf 15906676901) (lf 972888582535184458) (lf 15906676901) (lf 15906676901)) (lf 3473779)) (node (node (lf 12013854883) (lf 1103464382010146836) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852103) (lf 7969759128750899150860) (lf 48933703852103) (lf 48933703852103)) (lf 130857723101360) (lf 9372062967922403770396)) (node (node (lf 6936768500368374268044) (lf 16845094944) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 102762974726248130400632852) (lf 7969786155846221561878) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1941693) (lf 136352327729216))))) (node (node (node (node (node (lf 286725) (lf 125357748158536) (lf 286725) (lf 286725)) (node (lf 8707709976289488437388) (lf 1103478676735262756) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510330785989) (lf 1071957876451164182) (lf 121510330785989) (lf 121510330785989)) (lf 69826438225983)) (node (node (lf 11879456909) (lf 9150593969139103825978) (lf 11879456909) (lf 11879456909)) (node (lf 135802505322647) (lf 1130517868833275972) (lf 135802505322647) (lf 135802505322647)) (node (lf 1126020867820241050) (lf 936849888569327652) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3309887)) (node (node (lf 120409073901723) (lf 9372063002007264231514) (lf 120409073901723) (lf 120409073901723)) (node (lf 9371810785588751548590) (lf 101166210138120) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 13208400242012121219142) (lf 7969903271426765963326) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3424633)) (node (node (lf 1351717) (lf 1130493676355878932) (lf 1351717) (lf 1351717)) (node (lf 48933166948361) (lf 7969885229540465754124) (lf 48933166948361) (lf 48933166948361)) (lf 2007267) (lf 1409068))) (node (node (node (lf 4630585349) (lf 123159932829786) (lf 4630585349) (lf 4630585349)) (node (lf 11745452199) (lf 1130507971215212582) (lf 11745452199) (lf 11745452199)) (node (lf 7986733127) (lf 828752501724708890) (lf 7986733127) (lf 7986733127)) (lf 3547567)) (node (node (lf 12013756563) (lf 9150539929242110165056) (lf 12013756563) (lf 12013756563)) (node (lf 34638576050203) (lf 134704670687320) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101304989) (lf 891813892429758502) (lf 15101304989) (lf 15101304989)) (lf 3178833)) (node (node (lf 10478164982626875768844) (lf 137998775795720) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 106115624272048) (lf 12348801032) (lf 106115624272048) (lf 106115624272048)) (node (lf 16711999717) (lf 8781623067663315697738) (lf 16711999717) (lf 16711999717)) (lf 3441023)) (node (node (lf 127005875364007) (lf 1103472078725873686) (lf 127005875364007) (lf 127005875364007)) (node (lf 13826089154) (lf 7231817312605183361044) (lf 13826089154) (lf 13826089154)) (lf 958549) (lf 8412580083304722071596))) (node (node (node (lf 598025) (lf 9371783759039157452854) (lf 598025) (lf 598025)) (node (lf 12953460881) (lf 1130517867088445482) (lf 12953460881) (lf 12953460881)) (node (lf 53332287332425) (lf 104465953177632) (lf 53332287332425) (lf 53332287332425)) (lf 3195163)) (node (node (lf 100066162565266) (lf 9371954905720602493000) (lf 100066162565266) (lf 100066162565266)) (node (lf 12685107373) (lf 936830091722391560) (lf 12685107373) (lf 12685107373)) (node (lf 12986944728738600517712) (lf 7969849217236121141290) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3318163)) (node (node (lf 4228128799) (lf 138001460477960) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 6051198665889813790732) (lf 1613893) (lf 1613893)) (lf 1630363544824922154) (lf 126454307012636)) (node (node (lf 10994520702001000833058) (lf 137999044313114) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 14027448519) (lf 6494019607249497178132) (lf 14027448519) (lf 14027448519)) (lf 16712130791) (lf 9372062976718496792620))) (node (node (node (lf 1695889) (lf 8043681238323460374586) (lf 1695889) (lf 1695889)) (node (lf 11437512784544503578662) (lf 138001461477438) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136354006204616) (lf 118753564753952) (lf 136354006204616) (lf 136354006204616)) (lf 3195179)) (node (node (lf 1261056275651919880) (lf 139653010145376) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 96114251522628260181950494) (lf 84664543035400) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15504007363) (lf 909834889216999492) (lf 15504007363) (lf 15504007363)) (lf 3391851)) (node (node (lf 6510092321) (lf 137998104789004) (lf 6510092321) (lf 6510092321)) (node (lf 6912794691) (lf 7231817308207136849932) (lf 6912794691) (lf 6912794691)) (lf 17114718383) (lf 125354795368476)) (node (node (lf 97318390292645) (lf 138000118136864) (lf 97318390292645) (lf 97318390292645)) (node (lf 696403) (lf 738672804677025814) (lf 696403) (lf 696403)) (lf 2056411) (lf 125356808634426)))) (node (node (node (node (lf 548899) (lf 1736788) (lf 548899) (lf 548899)) (node (lf 4228259887) (lf 1130512369127571492) (lf 4228259887) (lf 4228259887)) (node (lf 121510599237781) (lf 8781541974282720559126) (lf 121510599237781) (lf 121510599237781)) (lf 140204511772910)) (node (node (lf 1204243) (lf 9372062984415078187066) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 1130514570432561222) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 7969885242734605287460) (lf 1810525) (lf 1810525)) (lf 3440961)) (node (node (lf 981886983952629915) (lf 9372063005305799114848) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9371806279240076607646) (lf 101166478606344) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15504007367) (lf 7969885260326791331908) (lf 15504007367) (lf 15504007367)) (lf 3539321)) (node (node (lf 125905692565637) (lf 134702523645972) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490512069) (lf 6493929535256949604372) (lf 13490512069) (lf 13490512069)) (lf 2023651) (lf 125355869110316))) (node (node (node (lf 4630683653) (lf 139652607492186) (lf 4630683653) (lf 4630683653)) (node (lf 16040452263) (lf 1130517866820010022) (lf 16040452263) (lf 16040452263)) (node (lf 12618104419557378146326) (lf 936849887898239002) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 3260685)) (node (node (lf 10182981046450943836164) (lf 9371981922920320254016) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105016045559979) (lf 693631310173929480) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825498701915) (lf 101166210596902) (lf 69825498701915) (lf 69825498701915)) (lf 3391829)) (node (node (lf 121506572230797) (lf 16844587016) (lf 121506572230797) (lf 121506572230797)) (node (lf 5033730115) (lf 972885277557686280) (lf 5033730115) (lf 5033730115)) (lf 2040037) (lf 94568469331996)) (node (node (lf 126456052433063) (lf 1130500273559961622) (lf 126456052433063) (lf 126456052433063)) (node (lf 1695823) (lf 747678904554356756) (lf 1695823) (lf 1695823)) (lf 2023543) (lf 7822320301741961707564))) (node (node (node (lf 1206988890464952324) (lf 136351656640566) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 12550856883) (lf 138001058758704) (lf 12550856883) (lf 12550856883)) (node (lf 5973385289) (lf 118759604551712) (lf 5973385289) (lf 5973385289)) (lf 3391773)) (node (node (lf 100066162565266) (lf 125358553464916) (lf 100066162565266) (lf 100066162565266)) (node (lf 12684992669) (lf 82465519747080) (lf 12684992669) (lf 12684992669)) (node (lf 123709823844560) (lf 909828291610361904) (lf 123709823844560) (lf 123709823844560)) (lf 3514795)) (node (node (lf 6375596059) (lf 138002265882632) (lf 6375596059) (lf 6375596059)) (node (lf 117111478853827) (lf 828743704692031500) (lf 117111478853827) (lf 117111478853827)) (lf 7315693613) (lf 8264961085922410414108)) (node (node (lf 95669055742114) (lf 1130500273828397082) (lf 95669055742114) (lf 95669055742114)) (node (lf 16040714439) (lf 891813891221798932) (lf 16040714439) (lf 16040714439)) (lf 16577781943) (lf 116560447045686))) (node (node (node (lf 113261375897744) (lf 116560715481146) (lf 113261375897744) (lf 113261375897744)) (node (lf 101717107957927) (lf 134704671424600) (lf 101717107957927) (lf 101717107957927)) (node (lf 52233044189259) (lf 828753601907441700) (lf 52233044189259) (lf 52233044189259)) (lf 3522861)) (node (node (lf 32437539397651) (lf 139654620758136) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115691372703) (lf 84668703784968) (lf 106115691372703) (lf 106115691372703)) (node (lf 13134604257418382426180) (lf 1071964475802632260) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3285391)) (node (node (lf 2885984291) (lf 1130507969470382092) (lf 2885984291) (lf 2885984291)) (node (lf 126457260597442) (lf 101164465258508) (lf 126457260597442) (lf 126457260597442)) (lf 1958097) (lf 8412697168098940895260)) (node (node (lf 103915460059301) (lf 138001460477984) (lf 103915460059301) (lf 103915460059301)) (node (lf 14295916739) (lf 6493992586751244533782) (lf 14295916739) (lf 14295916739)) (lf 2056429) (lf 109964048269376)))) (node (node (node (node (lf 1597573) (lf 1884262) (lf 1597573) (lf 1597573)) (node (lf 7449468971) (lf 134701181026340) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834406036) (lf 972859989193064470) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3187075)) (node (node (lf 5570256915) (lf 9150485886046581620800) (lf 5570256915) (lf 5570256915)) (node (lf 136902151184567) (lf 1130534361642156102) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321749) (lf 8781623046772594769956) (lf 6510321749) (lf 6510321749)) (lf 3227973)) (node (node (lf 18143888236565) (lf 137999716098084) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926223028256) (lf 936845484885409800) (lf 175926223028256) (lf 175926223028256)) (node (lf 16040911015) (lf 909835982688829510) (lf 16040911015) (lf 16040911015)) (lf 3391869)) (node (node (lf 125355399856260) (lf 1130512368053829652) (lf 125355399856260) (lf 125355399856260)) (node (lf 119311039013061) (lf 7969669061156398088212) (lf 119311039013061) (lf 119311039013061)) (lf 2056403) (lf 9371765739143089799212))) (node (node (node (lf 11074183301) (lf 139653010145376) (lf 11074183301) (lf 11074183301)) (node (lf 4362477613) (lf 137999850127398) (lf 4362477613) (lf 4362477613)) (node (lf 8120901717) (lf 101166075904032) (lf 8120901717) (lf 8120901717)) (lf 3211535)) (node (node (lf 954848892909928580) (lf 136352864600136) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015911211163) (lf 792710503452475400) (lf 105015911211163) (lf 105015911211163)) (node (lf 8523604047) (lf 7969930279830390702118) (lf 8523604047) (lf 8523604047)) (lf 3359063)) (node (node (lf 990878240020267148) (lf 137999849668616) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14161584323) (lf 1071965570347876360) (lf 14161584323) (lf 14161584323)) (lf 7449976875) (lf 102265050841116)) (node (node (lf 3288653833) (lf 1130511268676403222) (lf 3288653833) (lf 3288653833)) (node (lf 7449747535) (lf 972858889278324756) (lf 7449747535) (lf 7449747535)) (lf 8121147447) (lf 126455380754476))) (node (node (node (lf 774704907479523460) (lf 9371954895824997842998) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12550824083) (lf 1130512369932877872) (lf 12550824083) (lf 12550824083)) (node (lf 8120901705) (lf 909835981346619424) (lf 8120901705) (lf 8120901705)) (lf 3244321)) (node (node (lf 2214780937) (lf 123159932829786) (lf 2214780937) (lf 2214780937)) (node (lf 69823350956091) (lf 792716001010696200) (lf 69823350956091) (lf 69823350956091)) (node (lf 123709823844560) (lf 7969885249331675054128) (lf 123709823844560) (lf 123709823844560)) (lf 3457381)) (node (node (lf 10671579287) (lf 138003205521416) (lf 10671579287) (lf 10671579287)) (node (lf 1026937276696404162) (lf 7453151215494289850380) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1957999) (lf 8486367050803601473564)) (node (node (lf 1417261) (lf 1130512368456482842) (lf 1417261) (lf 1417261)) (node (lf 1513254010252492816) (lf 7969849205141493235732) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 206716307161204) (lf 126456051843126))) (node (node (node (lf 3288473613) (lf 139650460008506) (lf 3288473613) (lf 3288473613)) (node (lf 135802505339063) (lf 1130511271360757822) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232909840411) (lf 7305676355290286866468) (lf 52232909840411) (lf 52232909840411)) (lf 3359031)) (node (node (lf 10404369013426501156891) (lf 9371954912317672259668) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 105015911309487) (lf 12348293128) (lf 105015911309487) (lf 105015911309487)) (node (lf 15369789637) (lf 108863999950918) (lf 15369789637) (lf 15369789637)) (lf 3359091)) (node (node (lf 12013838499) (lf 1130517865075179532) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453701) (lf 7305649320498383061004) (lf 44535120453701) (lf 44535120453701)) (lf 1941681) (lf 9150593952646429409308)) (node (node (lf 130304007577741) (lf 138002668584992) (lf 130304007577741) (lf 130304007577741)) (node (lf 981901281160872082) (lf 828753600967917590) (lf 981901281160872082) (lf 981901281160872082)) (lf 2007261) (lf 123158187999296)))) (node (node (node (node (lf 106663500726404) (lf 123159530176596) (lf 106663500726404) (lf 106663500726404)) (node (lf 11879702699) (lf 1103478676869480486) (lf 11879702699) (lf 11879702699)) (node (lf 6376071239) (lf 101165404782618) (lf 6376071239) (lf 6376071239)) (lf 3318163)) (node (node (lf 14161191059) (lf 126456722931776) (lf 14161191059) (lf 14161191059)) (node (lf 136352328261814) (lf 1103500669920936016) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305051) (lf 7305703377987562766374) (lf 15101305051) (lf 15101305051)) (lf 3457353)) (node (node (lf 18143888187405) (lf 137998104625160) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691389105) (lf 108863999754248) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805726941383) (lf 8781623065464292442182) (lf 135805726941383) (lf 135805726941383)) (lf 3506557)) (node (node (lf 6912663591) (lf 137998642167828) (lf 6912663591) (lf 6912663591)) (node (lf 1663051) (lf 6272586620770541846548) (lf 1663051) (lf 1663051)) (lf 1728691) (lf 8264979109117012951084))) (node (node (node (lf 73733) (lf 136354877866086) (lf 73733) (lf 73733)) (node (lf 12953460911) (lf 1130507971483648042) (lf 12953460911) (lf 12953460911)) (node (lf 794713) (lf 972868784883023904) (lf 794713) (lf 794713)) (lf 3326223)) (node (node (lf 116558702747780) (lf 8412697192288196706376) (lf 116558702747780) (lf 116558702747780)) (node (lf 9224227824150619963546) (lf 792714901499052040) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332690051105) (lf 7305703380186586021930) (lf 53332690051105) (lf 53332690051105)) (lf 3440987)) (node (node (lf 990895282651824268) (lf 138000520839176) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 15235342531) (lf 1071975465952673800) (lf 15235342531) (lf 15235342531)) (lf 6644391979) (lf 116558702215196)) (node (node (lf 162730942431240) (lf 1103500666028621846) (lf 162730942431240) (lf 162730942431240)) (node (lf 6375989319) (lf 7969732111551181389844) (lf 6375989319) (lf 6375989319)) (lf 974951) (lf 9371954890327439704108))) (node (node (node (lf 94568470126724) (lf 8043645209526441345082) (lf 94568470126724) (lf 94568470126724)) (node (lf 34638307680279) (lf 1103500667773452336) (lf 34638307680279) (lf 34638307680279)) (node (lf 136904298930377) (lf 936859778536783904) (lf 136904298930377) (lf 136904298930377)) (lf 3408169)) (node (node (lf 5972959253) (lf 139652607492186) (lf 5972959253) (lf 5972959253)) (node (lf 69823216705583) (lf 909809593067159560) (lf 69823216705583) (lf 69823216705583)) (node (lf 843875) (lf 882809992917844030) (lf 843875) (lf 843875)) (lf 3408231)) (node (node (lf 4362346525) (lf 1103463281961631756) (lf 4362346525) (lf 4362346525)) (node (lf 1026937276696404100) (lf 8781316788803793485836) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 17114718439) (lf 9150485866255372320796)) (node (node (lf 24741897609229) (lf 1130534358689366042) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206729) (lf 7969903248337021779988) (lf 15101206729) (lf 15101206729)) (lf 16712130745) (lf 1523770))) (node (node (node (lf 5435957257) (lf 8486484160886587736122) (lf 5435957257) (lf 5435957257)) (node (lf 105015642841239) (lf 1103500668712976446) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765561280206010400794) (lf 7969786163542802956324) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3391803)) (node (node (lf 102814874558611) (lf 9150593986731289870426) (lf 102814874558611) (lf 102814874558611)) (node (lf 140200551866527) (lf 101166075904008) (lf 140200551866527) (lf 140200551866527)) (node (lf 15369543845) (lf 972891881070067792) (lf 15369543845) (lf 15369543845)) (lf 3506547)) (node (node (lf 15235080355) (lf 1130485979774369812) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453641) (lf 7969786150348663422988) (lf 44535120453641) (lf 44535120453641)) (lf 811091) (lf 100067101294636)) (node (node (lf 8707709976289488486564) (lf 138004682096672) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 102762974726248130400518164) (lf 855785094336987158) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1810621) (lf 139650862661696))))) (node (node (node (node (node (lf 548869) (lf 126457259802696) (lf 548869) (lf 548869)) (node (lf 1433647) (lf 1130500274499485732) (lf 1433647) (lf 1433647)) (node (lf 121510330785941) (lf 8781532967083465801750) (lf 121510330785941) (lf 121510330785941)) (lf 1720444884563640414)) (node (node (lf 14026940557) (lf 9371954898024021098554) (lf 14026940557) (lf 14026940557)) (node (lf 135801968320663) (lf 1103500669115629636) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126020867820175514) (lf 972878685588357156) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3350935)) (node (node (lf 120409073868947) (lf 9371972933313251541088) (lf 120409073868947) (lf 120409073868947)) (node (lf 9371810785588751548574) (lf 891803990382395400) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 13208400242012121219110) (lf 972881979425620030) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3449251)) (node (node (lf 6778363941) (lf 1130494775867523092) (lf 6778363941) (lf 6778363941)) (node (lf 48933703852041) (lf 8781623033578455236620) (lf 48933703852041) (lf 48933703852041)) (lf 2007251) (lf 116559775957036))) (node (node (node (lf 1409392645) (lf 125358956118106) (lf 1409392645) (lf 1409392645)) (node (lf 12819226795) (lf 1103490771497566246) (lf 12819226795) (lf 12819226795)) (node (lf 6375923735) (lf 828753601236353050) (lf 6375923735) (lf 6375923735)) (lf 3383707)) (node (node (lf 14161240211) (lf 9371927879724791709760) (lf 14161240211) (lf 14161240211)) (node (lf 1414164371814629418) (lf 1103512765085892696) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832803997) (lf 909828290939273254) (lf 14832803997) (lf 14832803997)) (lf 3211601)) (node (node (lf 86322065875085) (lf 134700509380616) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115490054320) (lf 130854232637448) (lf 106115490054320) (lf 106115490054320)) (node (lf 2040039) (lf 972891875030270032) (lf 2040039) (lf 2040039)) (lf 3473791)) (node (node (lf 100067236438178) (lf 1130493676490096662) (lf 100067236438178) (lf 100067236438178)) (node (lf 14631420107) (lf 7305604288900155785236) (lf 14631420107) (lf 14631420107)) (lf 2040053) (lf 8486367059599694495788))) (node (node (node (lf 1155085) (lf 8486367065097252634678) (lf 1155085) (lf 1155085)) (node (lf 864788446912544912) (lf 1130522265135022122) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769429) (lf 107764488110112) (lf 66526963769429) (lf 66526963769429)) (lf 3244315)) (node (node (lf 10604437650) (lf 9372062992111659581512) (lf 10604437650) (lf 10604437650)) (node (lf 12685107357) (lf 972858889278226440) (lf 12685107357) (lf 12685107357)) (node (lf 12986944728738600517664) (lf 8781541985277836836906) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3408225)) (node (node (lf 6375612447) (lf 138001863180296) (lf 6375612447) (lf 6375612447)) (node (lf 55531042054213) (lf 6124985642184786214924) (lf 55531042054213) (lf 55531042054213)) (lf 1941613) (lf 136349911810076)) (node (node (lf 102816082665643) (lf 1130493676758532122) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040730831) (lf 7969759133148945661972) (lf 16040730831) (lf 16040730831)) (lf 16712130743) (lf 105565330604086))) (node (node (node (lf 1433759) (lf 8265042167208377647162) (lf 1433759) (lf 1433759)) (node (lf 11437512784544503578646) (lf 138001998348358) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136354476007624) (lf 1071975465952673824) (lf 136354476007624) (lf 136354476007624)) (lf 3260715)) (node (node (lf 1261056276323024904) (lf 126459138850916) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 106115691405495) (lf 101165404733448) (lf 106115691405495) (lf 106115691405495)) (node (lf 15504007331) (lf 936856486981271620) (lf 15504007331) (lf 15504007331)) (lf 3441003)) (node (node (lf 87046201075363972919820304) (lf 1130494775330652172) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12027736546106405347394) (lf 7305604284502109274124) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 1144045712428351662) (lf 126454307012636)) (node (node (lf 103915728511147) (lf 138000520839200) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107603027) (lf 101165136347158) (lf 6107603027) (lf 6107603027)) (lf 2056379) (lf 126456320278586)))) (node (node (node (node (lf 1161964990027153412) (lf 1785946) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 7449485359) (lf 1130514568150859812) (lf 7449485359) (lf 7449485359)) (node (lf 119311307415701) (lf 7969903249436533407766) (lf 119311307415701) (lf 119311307415701)) (lf 1148555360443678910)) (node (node (lf 1812111379) (lf 109964048269376) (lf 1812111379) (lf 1812111379)) (node (lf 9076626847213796245654) (lf 1130517868967493702) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321755) (lf 7969903257133114802212) (lf 6510321755) (lf 6510321755)) (lf 3522881)) (node (node (lf 981886983818403986) (lf 9372063008604333998182) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1581121) (lf 972870983906312200) (lf 1581121) (lf 1581121)) (node (lf 15504007335) (lf 7969930296323065118788) (lf 15504007335) (lf 15504007335)) (lf 3187075)) (node (node (lf 94569074278532) (lf 138001058529300) (lf 94569074278532) (lf 94569074278532)) (node (lf 119311039013063) (lf 828744804740546580) (lf 119311039013063) (lf 119311039013063)) (lf 2023635) (lf 126455380754476))) (node (node (node (lf 10000375941) (lf 125359358771296) (lf 10000375941) (lf 10000375941)) (node (lf 16040583343) (lf 1103500667102363686) (lf 16040583343) (lf 16040583343)) (node (lf 1777753) (lf 7969885237237047148570) (lf 1777753) (lf 1777753)) (lf 3293453)) (node (node (lf 117108525670547) (lf 116561655005256) (lf 117108525670547) (lf 117108525670547)) (node (lf 105016045559963) (lf 76967961526280) (lf 105016045559963) (lf 105016045559963)) (node (lf 8523620447) (lf 1071957877524906022) (lf 8523620447) (lf 8523620447)) (lf 3424597)) (node (node (lf 103914386137229) (lf 134701180551176) (lf 103914386137229) (lf 103914386137229)) (node (lf 5033746499) (lf 936857579513495560) (lf 5033746499) (lf 5033746499)) (lf 1876169) (lf 94568469331996)) (node (node (lf 1035927981531652258) (lf 134702523662358) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5436465227) (lf 101165002129428) (lf 5436465227) (lf 5436465227)) (lf 8523817079) (lf 119858310889516))) (node (node (node (lf 86321394720901) (lf 8486457137089800208438) (lf 86321394720901) (lf 86321394720901)) (node (lf 12282388643) (lf 1130507971886301232) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769417) (lf 12348801056) (lf 66526963769417) (lf 66526963769417)) (lf 3490077)) (node (node (lf 2214780949) (lf 126458065109076) (lf 2214780949) (lf 2214780949)) (node (lf 864795044787617948) (lf 738672804676943880) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15101296856) (lf 972878686393663536) (lf 15101296856) (lf 15101296856)) (lf 3375461)) (node (node (lf 4228112407) (lf 134704133701640) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 7010429357724455305228) (lf 125908377182403) (lf 125908377182403)) (lf 1941733) (lf 9150404801462079504412)) (node (node (lf 102266259734699) (lf 138001058578458) (lf 102266259734699) (lf 102266259734699)) (node (lf 1071971074416656582) (lf 936849887495585812) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 1144050661371723958) (lf 119858981978166))) (node (node (node (lf 1187857) (lf 123157785346106) (lf 1187857) (lf 1187857)) (node (lf 101717107957911) (lf 138003206307928) (lf 101717107957911) (lf 101717107957911)) (node (lf 52233044189211) (lf 7305658340891777351716) (lf 52233044189211) (lf 52233044189211)) (lf 3211569)) (node (node (lf 50031738724379) (lf 9371927890719907987540) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200686117047) (lf 90162369658888) (lf 140200686117047) (lf 140200686117047)) (node (lf 13134604257418382426148) (lf 909835988728627270) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3309935)) (node (node (lf 2886000675) (lf 1130511268005314572) (lf 2886000675) (lf 2886000675)) (node (lf 126457663258823) (lf 882782497342226444) (lf 126457663258823) (lf 126457663258823)) (lf 1958065) (lf 9150566931048665137180)) (node (node (lf 95119232770189) (lf 138001863180320) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 828752501456273430) (lf 14295916691) (lf 14295916691)) (lf 2056413) (lf 1572928)))) (node (node (node (node (lf 1335443) (lf 2031736) (lf 1335443) (lf 1335443)) (node (lf 4228243495) (lf 137999715909668) (lf 4228243495) (lf 4228243495)) (node (lf 9002984002601856041108) (lf 8781623039076013375510) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3195139)) (node (node (lf 10134659219) (lf 116561118134336) (lf 10134659219) (lf 10134659219)) (node (lf 12886417590) (lf 1130517869235929162) (lf 12886417590) (lf 12886417590)) (node (lf 6510321693) (lf 828755801064947750) (lf 6510321693) (lf 6510321693)) (lf 3342661)) (node (node (lf 18143888236557) (lf 138000521404464) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926222913568) (lf 972874282441244680) (lf 175926222913568) (lf 175926222913568)) (node (lf 16577781959) (lf 7969930297422576746566) (lf 16577781959) (lf 16577781959)) (lf 3416479)) (node (node (lf 1026915284114751620) (lf 1130514567077117972) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564270277) (lf 675621314274443284) (lf 14564270277) (lf 14564270277)) (lf 2056371) (lf 7084387488397454164012))) (node (node (node (lf 13221666949) (lf 126459138850916) (lf 13221666949) (lf 13221666949)) (node (lf 11215908654132681342992) (lf 1130534359494672422) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 729173) (lf 972867685371379744) (lf 729173) (lf 729173)) (lf 3244303)) (node (node (lf 116558702747794) (lf 8265096218100487585864) (lf 116558702747794) (lf 116558702747794)) (node (lf 102816351084699) (lf 675621309442588680) (lf 102816351084699) (lf 102816351084699)) (node (lf 105785658228184424664121374) (lf 972868785286086694) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3490135)) (node (node (lf 990895282651873428) (lf 134701583253512) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 15235326147) (lf 972891874627551240) (lf 15235326147) (lf 15235326147)) (lf 7315480619) (lf 105563585773596)) (node (node (lf 3288637449) (lf 1130512368188047382) (lf 3288637449) (lf 3288637449)) (node (lf 5302214727) (lf 7231862348601457147924) (lf 5302214727) (lf 5302214727)) (lf 8523800679) (lf 136350985551916))) (node (node (node (lf 85771571798148) (lf 8486529194683838267446) (lf 85771571798148) (lf 85771571798148)) (node (lf 837769598262853778) (lf 1130514568956166192) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123709622493385) (lf 936857579513495584) (lf 123709622493385) (lf 123709622493385)) (lf 3227941)) (node (node (lf 5972959255) (lf 125358956118106) (lf 5972959255) (lf 5972959255)) (node (lf 69823350956087) (lf 101165136265224) (lf 69823350956087) (lf 69823350956087)) (node (lf 1859683) (lf 8781541988576371720240) (lf 1859683) (lf 1859683)) (lf 3506533)) (node (node (lf 12819095707) (lf 16442441736) (lf 12819095707) (lf 12819095707)) (node (lf 954873085387358340) (lf 7674512144379207122956) (lf 954873085387358340) (lf 954873085387358340)) (lf 8523735143) (lf 9150449837458353291292)) (node (node (lf 26941055131685) (lf 1130514567479771162) (lf 26941055131685) (lf 26941055131685)) (node (lf 1513262256791076880) (lf 855765299369590804) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 1693419988264583256) (lf 139650191573046))) (node (node (node (lf 5435957261) (lf 8265096210403906191418) (lf 5435957261) (lf 5435957261)) (node (lf 101717107859607) (lf 1130512370872401982) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765570287955625001034) (lf 7969759141945038684196) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3424567)) (node (node (lf 10404369013426501148690) (lf 9372062998708729348180) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 105015911309471) (lf 108856349032456) (lf 105015911309471) (lf 105015911309471)) (node (lf 15369789605) (lf 1071965575314260038) (lf 15369789605) (lf 15369789605)) (lf 3391859)) (node (node (lf 15235063971) (lf 137998105296908) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964805) (lf 7969732107153134878732) (lf 48933166964805) (lf 48933166964805)) (lf 15906513073) (lf 8486529180390187106332)) (node (node (lf 103915460010125) (lf 134704670638112) (lf 103915460010125) (lf 103915460010125)) (node (lf 1744981) (lf 7674593214670058078230) (lf 1744981) (lf 1744981)) (lf 2007229) (lf 125357211287616)))) (node (node (node (node (lf 872488965) (lf 125358553464916) (lf 872488965) (lf 872488965)) (node (lf 11879702695) (lf 1130500274633703462) (lf 11879702695) (lf 11879702695)) (node (lf 6376071191) (lf 882790193923620890) (lf 6376071191) (lf 6376071191)) (lf 3350935)) (node (node (lf 10403111059) (lf 136352327729216) (lf 10403111059) (lf 10403111059)) (node (lf 16644571321) (lf 1130522267685158992) (lf 16644571321) (lf 16644571321)) (node (lf 14832853205) (lf 7969786164642314584102) (lf 14832853205) (lf 14832853205)) (lf 3162443)) (node (node (lf 51129505521685) (lf 134700106678280) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115557171377) (lf 111063023042568) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407143297191) (lf 1071965570348073030) (lf 131407143297191) (lf 131407143297191)) (lf 3359103)) (node (node (lf 10847144912193109418018) (lf 1130534358286712852) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 6107521091) (lf 6493947549655459119124) (lf 6107521091) (lf 6107521091)) (lf 9224480056518695862450) (lf 8486340038001930223660))) (node (node (node (lf 4899020805) (lf 139653412798566) (lf 4899020805) (lf 4899020805)) (node (lf 106114751766673) (lf 1130511270018580522) (lf 106114751766673) (lf 106114751766673)) (node (lf 8120901705) (lf 101166478606368) (lf 8120901705) (lf 8120901705)) (lf 3227925)) (node (node (lf 1237015) (lf 9150566955237920948296) (lf 1237015) (lf 1237015)) (node (lf 9224218816401005428890) (lf 101165002031112) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690018385) (lf 7969786166841337839658) (lf 53332690018385) (lf 53332690018385)) (lf 3490139)) (node (node (lf 1302559) (lf 16443179016) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 5534689831825006821388) (lf 14161633475) (lf 14161633475)) (lf 1630363545496207434) (lf 119857237147676)) (node (node (lf 1400875) (lf 1130522263792844822) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 6494001592850987663380) (lf 7449731143) (lf 7449731143)) (lf 7986798647) (lf 9150611975841031946284))) (node (node (node (lf 1216014783430770704) (lf 8265006138411358617658) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 34638307581975) (lf 134701986332720) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867454554312) (lf 972888576092618784) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3424553)) (node (node (lf 5972860937) (lf 125359358771296) (lf 5972860937) (lf 5972860937)) (node (lf 96111964126363120197550110) (lf 972859988789870600) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504023779) (lf 891817192172601406) (lf 15504023779) (lf 15504023779)) (lf 3424615)) (node (node (lf 6509830173) (lf 1130484879725854732) (lf 6509830173) (lf 6509830173)) (node (lf 1630279) (lf 6051225687487578062860) (lf 1630279) (lf 1630279)) (lf 16040911055) (lf 116558702215196)) (node (node (lf 26941055082509) (lf 134701180551200) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206673) (lf 7969930269934786052116) (lf 15101206673) (lf 15101206673)) (lf 16711884985) (lf 116560715481146))) (node (node (node (lf 3288604689) (lf 9150566947541339553850) (lf 3288604689) (lf 3288604689)) (node (lf 100617327796375) (lf 138001460740158) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439179) (lf 855785095276511268) (lf 121510733439179) (lf 121510733439179)) (lf 3211583)) (node (node (lf 120407060603027) (lf 9371954915616207143002) (lf 120407060603027) (lf 120407060603027)) (node (lf 140200551833775) (lf 891802890870751240) (lf 140200551833775) (lf 140200551833775)) (node (lf 9003074083391570215076) (lf 114361558089808) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3252619)) (node (node (lf 12013887651) (lf 1130488178797658132) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964745) (lf 891813890684928012) (lf 48933166964745) (lf 48933166964745)) (lf 13651122103079349665842) (lf 102266124582956)) (node (node (lf 8707655931444491223180) (lf 1103473179177041956) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510599237843) (lf 936849887629803542) (lf 121510599237843) (lf 121510599237843)) (lf 1126034063100707004) (lf 1638472))))) (node (node (node (node (node (lf 286739) (lf 136352864600136) (lf 286739) (lf 286739)) (node (lf 3288719403) (lf 1130507971080994852) (lf 3288719403) (lf 3288719403)) (node (lf 117112149942421) (lf 7674737329858134196246) (lf 117112149942421) (lf 117112149942421)) (lf 1720444884563640382)) (node (node (lf 14027202705) (lf 9371972912422530613306) (lf 14027202705) (lf 14027202705)) (node (lf 7010591510958326464662) (lf 138001863393348) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224362949183415074970) (lf 1071957877390688292) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3375425)) (node (node (lf 837756402579759250) (lf 9150621011627589025888) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9371810785588751483038) (lf 936839987327189000) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13208400238163494748198) (lf 8781623061066245931070) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3473785)) (node (node (lf 10773348923200854310916) (lf 1130496974890811412) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12101460469257547055112) (lf 5682272796012252938260) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 2007219) (lf 119858310889516))) (node (node (node (lf 2483134469) (lf 126458467762266) (lf 2483134469) (lf 2483134469)) (node (lf 16040452267) (lf 1130512369261789222) (lf 16040452267) (lf 16040452267)) (node (lf 12618104422856315781190) (lf 882806692369694746) (lf 12618104422856315781190) (lf 12618104422856315781190)) (lf 3178765)) (node (node (lf 1220629) (lf 8486511185782886891584) (lf 1220629) (lf 1220629)) (node (lf 1414164371814629402) (lf 138004682096734) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1008927827197329564) (lf 936849888703545382) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3244369)) (node (node (lf 103914386186389) (lf 137999044263944) (lf 103914386186389) (lf 103914386186389)) (node (lf 1597507) (lf 891820483057057800) (lf 1597507) (lf 1597507)) (node (lf 1892553) (lf 8781623070961850581072) (lf 1892553) (lf 1892553)) (lf 3506559)) (node (node (lf 126455515504802) (lf 1130494776001740822) (lf 126455515504802) (lf 126455515504802)) (node (lf 14631395522) (lf 693635712783958036) (lf 14631395522) (lf 14631395522)) (lf 2007269) (lf 9371810775139363586092))) (node (node (node (lf 9887652997286160605188) (lf 9150449851752004452406) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1466419) (lf 138000118562858) (lf 1466419) (lf 1466419)) (node (lf 6510288981) (lf 108863999754272) (lf 6510288981) (lf 6510288981)) (lf 3277083)) (node (node (lf 12215050386) (lf 119860995244116) (lf 12215050386) (lf 12215050386)) (node (lf 12953559213) (lf 81370168852488) (lf 12953559213) (lf 12953559213)) (node (lf 12986944727638820388896) (lf 855785096081817648) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3440993)) (node (node (lf 2080595991) (lf 134703462531080) (lf 2080595991) (lf 2080595991)) (node (lf 11953868501719538221060) (lf 6272559594774731063308) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 893029) (lf 139648446742556)) (node (node (lf 102815948431523) (lf 1130494776270176282) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893198023) (lf 7969786154746709934100) (lf 13893198023) (lf 13893198023)) (lf 17114783975) (lf 109963377180726))) (node (node (node (lf 1695903) (lf 9150485882748046737466) (lf 1695903) (lf 1695903)) (node (lf 11437512780695877238806) (lf 138002266783818) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1117015867454554312) (lf 130849266450464) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3309867)) (node (node (lf 1261056276323008520) (lf 139653278580836) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 140200686117051) (lf 855768595756695560) (lf 140200686117051) (lf 140200686117051)) (node (lf 1035953273856082082) (lf 972885284000301124) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3457387)) (node (node (lf 1335331) (lf 1130496974353940492) (lf 1335331) (lf 1335331)) (node (lf 113263121064130) (lf 738667307118886924) (lf 113263121064130) (lf 113263121064130)) (lf 1958125) (lf 136349911810076)) (node (node (lf 97318390292621) (lf 16443179040) (lf 97318390292621) (lf 97318390292621)) (node (lf 745555) (lf 972859988789952534) (lf 745555) (lf 745555)) (lf 893021) (lf 136351925076026)))) (node (node (node (node (lf 1204357) (lf 1835104) (lf 1204357) (lf 1204357)) (node (lf 3154468903) (lf 1130517866685792292) (lf 3154468903) (lf 3154468903)) (node (lf 121510330671253) (lf 936831192174034966) (lf 121510330671253) (lf 121510330671253)) (lf 140204511772862)) (node (node (lf 1812127763) (lf 7822320312737077985344) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651826838) (lf 1103500669249847366) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869909) (lf 7969930278730879074340) (lf 6241869909) (lf 6241869909)) (lf 3547567)) (node (node (lf 981886983952621714) (lf 16845283336) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738356162593) (lf 101166881308680) (lf 35738356162593) (lf 35738356162593)) (node (lf 16577847527) (lf 7674755370644922777670) (lf 16577847527) (lf 16577847527)) (lf 3219847)) (node (node (lf 125355869642914) (lf 1130507970007253012) (lf 125355869642914) (lf 125355869642914)) (node (lf 14027399367) (lf 7010438369321756573716) (lf 14027399367) (lf 14027399367)) (lf 2023603) (lf 136350985551916))) (node (node (node (lf 11074117765) (lf 126458870415456) (lf 11074117765) (lf 11074117765)) (node (lf 1450033) (lf 1130522264866586662) (lf 1450033) (lf 1450033)) (node (lf 6510288981) (lf 747687700647411744) (lf 6510288981) (lf 6510288981)) (lf 3326221)) (node (node (lf 117108525670533) (lf 119860189937736) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015911276715) (lf 738667307118723080) (lf 105015911276715) (lf 105015911276715)) (node (lf 6376087631) (lf 7674737338654227218470) (lf 6376087631) (lf 6376087631)) (lf 3473749)) (node (node (lf 121506572181645) (lf 137999715434504) (lf 121506572181645) (lf 121506572181645)) (node (lf 13356277955) (lf 972886377069330440) (lf 13356277955) (lf 13356277955)) (lf 2040009) (lf 8043555121041219354652)) (node (node (lf 3288653861) (lf 138001058545686) (lf 3288653861) (lf 3288653861)) (node (lf 5436465223) (lf 882786895388737556) (lf 5436465223) (lf 5436465223)) (lf 8121147495) (lf 123156845821996))) (node (node (node (lf 95118293082253) (lf 8486511180285328752694) (lf 95118293082253) (lf 95118293082253)) (node (lf 12282388627) (lf 1103489672657010736) (lf 12282388627) (lf 12282388627)) (node (lf 6510288969) (lf 130854232637472) (lf 6510288969) (lf 6510288969)) (lf 3178785)) (node (node (lf 1543675913) (lf 136353669906516) (lf 1543675913) (lf 1543675913)) (node (lf 1564735) (lf 747680004065902600) (lf 1564735) (lf 1564735)) (node (lf 15101296848) (lf 1071957878195994672) (lf 15101296848) (lf 15101296848)) (lf 3391845)) (node (node (lf 6375596055) (lf 138002668584968) (lf 6375596055) (lf 6375596055)) (node (lf 125908377215173) (lf 7231790286609372577804) (lf 125908377215173) (lf 125908377215173)) (lf 1941677) (lf 102265050841116)) (node (node (lf 102266125508770) (lf 1130507970409906202) (lf 102266125508770) (lf 102266125508770)) (node (lf 1712209) (lf 972878684514615316) (lf 1712209) (lf 1712209)) (lf 2039929) (lf 123157516910646))) (node (node (node (lf 1140957193) (lf 126456320278586) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091751) (lf 16845832286) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909905995) (lf 7969741127546529169444) (lf 52232909905995) (lf 52232909905995)) (lf 3244337)) (node (node (lf 10404224882845128286226) (lf 8486511196778003169364) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 140200686117039) (lf 91262015504392) (lf 140200686117039) (lf 140200686117039)) (node (lf 13134568224772871192612) (lf 936857586492899398) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3342703)) (node (node (lf 11208532131) (lf 1130512367516958732) (lf 11208532131) (lf 11208532131)) (node (lf 126457663250626) (lf 891789696731185164) (lf 126457663250626) (lf 126457663250626)) (lf 16040730801) (lf 9371927859933582409756)) (node (node (lf 130303739125901) (lf 138001997414432) (lf 130303739125901) (lf 130303739125901)) (node (lf 14698569923) (lf 7969732112650693017622) (lf 14698569923) (lf 14698569923)) (lf 2056381) (lf 116561118134336)))) (node (node (node (node (lf 1597587) (lf 2080894) (lf 1597587) (lf 1597587)) (node (lf 7449468967) (lf 1130534359360454692) (lf 7449468967) (lf 7449468967)) (node (lf 9003002017000365523092) (lf 738675003700281370) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3227907)) (node (node (lf 10403094675) (lf 119859653066816) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261814) (lf 138002266046538) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241820701) (lf 7969759143044550311974) (lf 6241820701) (lf 6241820701)) (lf 3227975)) (node (node (lf 51129505521691) (lf 138001863581764) (lf 51129505521691) (lf 51129505521691)) (node (lf 106115691421881) (lf 104465953177608) (lf 106115691421881) (lf 106115691421881)) (node (lf 15503777959) (lf 936857580453101638) (lf 15503777959) (lf 15503777959)) (lf 3441021)) (node (node (lf 125355869642884) (lf 1130517865612050452) (lf 125355869642884) (lf 125355869642884)) (node (lf 14564335817) (lf 6051225691885624573972) (lf 14564335817) (lf 14564335817)) (lf 1859795) (lf 7379535393577343860780))) (node (node (node (lf 13221798021) (lf 136354743648356) (lf 13221798021) (lf 13221798021)) (node (lf 106114751783085) (lf 1130500274902138922) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510288969) (lf 792724797103849504) (lf 6510288969) (lf 6510288969)) (lf 3260687)) (node (node (lf 116558232961156) (lf 9150539933640156676168) (lf 116558232961156) (lf 116558232961156)) (node (lf 9224227824150620029098) (lf 693635708220506120) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843297) (lf 8781623047872106397734) (lf 1843297) (lf 1843297)) (lf 3359067)) (node (node (lf 990895282651873420) (lf 138000118136840) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 13624729795) (lf 114355518177288) (lf 13624729795) (lf 13624729795)) (lf 7449894955) (lf 109961632350236)) (node (node (lf 162730942447652) (lf 1130514567211335702) (lf 162730942447652) (lf 162730942447652)) (node (lf 6375989323) (lf 7305649324896429572116) (lf 6375989323) (lf 6375989323)) (lf 1040503) (lf 139649520484396))) (node (node (node (lf 94567664820356) (lf 9150620988537844842550) (lf 94567664820356) (lf 94567664820356)) (node (lf 1499191) (lf 1103496269726875696) (lf 1499191) (lf 1499191)) (node (lf 136904298930389) (lf 972886377069330464) (lf 136904298930389) (lf 136904298930389)) (lf 3227943)) (node (node (lf 5972877321) (lf 126458467762266) (lf 5972877321) (lf 5972877321)) (node (lf 69823350956079) (lf 855766396733407240) (lf 69823350956079) (lf 69823350956079)) (node (lf 6913040483) (lf 972874282844225584) (lf 6913040483) (lf 6913040483)) (lf 3539301)) (node (node (lf 12819095703) (lf 16845094920) (lf 12819095703) (lf 12819095703)) (node (lf 1026930679425286276) (lf 7969660049559096819724) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 8523735119) (lf 109961632350236)) (node (node (lf 26941055131661) (lf 1130517866014703642) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396644407632502259728) (lf 7674728321559367811092) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 206716307144792) (lf 105565599039546))) (node (node (node (lf 2214731785) (lf 8265123232001670463546) (lf 2214731785) (lf 2214731785)) (node (lf 135802102669479) (lf 1130514569895690302) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765570287955625000986) (lf 828759099465662500) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3522871)) (node (node (lf 102815008792731) (lf 8412724223781565628506) (lf 102815008792731) (lf 102815008792731)) (node (lf 140200551866551) (lf 114354578259976) (lf 140200551866551) (lf 140200551866551)) (node (lf 15906676933) (lf 936859785516154954) (lf 15906676933) (lf 15906676933)) (lf 3424627)) (node (node (lf 11476983971) (lf 1130534357749841932) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 828753600296828940) (lf 40136939708425) (lf 40136939708425)) (lf 1712305) (lf 9371972895929856196636)) (node (node (lf 130303739076749) (lf 138003205521440) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762974726248130400632900) (lf 7969741119849947774998) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1941725) (lf 126456722931776)))) (node (node (node (node (lf 1409359877) (lf 126458065109076) (lf 1409359877) (lf 1409359877)) (node (lf 12819243183) (lf 134702523793446) (lf 12819243183) (lf 12819243183)) (node (lf 5973270551) (lf 891797393312579610) (lf 5973270551) (lf 5973270551)) (lf 3449251)) (node (node (lf 12013723795) (lf 139650862661696) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 138002668699728) (lf 1531963) (lf 1531963)) (node (lf 14832853149) (lf 855785095410728998) (lf 14832853149) (lf 14832853149)) (lf 3195211)) (node (node (lf 10478164982626875818004) (lf 137998641561608) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115624304824) (lf 114361557975048) (lf 106115624304824) (lf 106115624304824)) (node (lf 9076870067985174806694) (lf 936859779476357194) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3383707)) (node (node (lf 100617059360931) (lf 1130488178931875862) (lf 100617059360931) (lf 100617059360931)) (node (lf 1486237360290619458) (lf 828747003763834900) (lf 1486237360290619458) (lf 1486237360290619458)) (lf 991349) (lf 9371783753541599313964))) (node (node (node (lf 139273) (lf 139654620758136) (lf 139273) (lf 139273)) (node (lf 12953460909) (lf 1130512369530224682) (lf 12953460909) (lf 12953460909)) (node (lf 729161) (lf 972870983906312224) (lf 729161) (lf 729161)) (lf 3490073)) (node (node (lf 450583) (lf 9371927884122838220872) (lf 450583) (lf 450583)) (node (lf 9224227823600260169882) (lf 891794094777597960) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690018337) (lf 891813892698193962) (lf 53332690018337) (lf 53332690018337)) (lf 3178845)) (node (node (lf 2214846491) (lf 16845832200) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 5682263784414951669772) (lf 15235375299) (lf 15235375299)) (lf 1630363545496207402) (lf 123155772080156)) (node (node (lf 3959791659) (lf 137998776385558) (lf 3959791659) (lf 3959791659)) (node (lf 7449862223) (lf 828753600833699860) (lf 7449862223) (lf 7449862223)) (lf 974903) (lf 9150620983040286703660))) (node (node (node (lf 1302673) (lf 8486367067296275890234) (lf 1302673) (lf 1302673)) (node (lf 65425170161703) (lf 138000521216048) (lf 65425170161703) (lf 65425170161703)) (node (lf 123159866671304) (lf 972891874627551264) (lf 123159866671304) (lf 123159866671304)) (lf 3457321)) (node (node (lf 5972959241) (lf 126458870415456) (lf 5972959241) (lf 5972959241)) (node (lf 96114251527134608856825886) (lf 82469680496648) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15369789635) (lf 972881985465417790) (lf 15369789635) (lf 15369789635)) (lf 3457383)) (node (node (lf 53330676293661) (lf 1130485979237498892) (lf 53330676293661) (lf 53330676293661)) (node (lf 5302198343) (lf 6125012663782550487052) (lf 5302198343) (lf 5302198343)) (lf 16040911023) (lf 119857237147676)) (node (node (lf 11068532859376786292772) (lf 137999715434528) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1008921229322158224) (lf 972858889681436692) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1121531563521802424) (lf 119859250413626))) (node (node (node (lf 5436088337) (lf 9371927876426256826426) (lf 5436088337) (lf 5436088337)) (node (lf 105015642742935) (lf 1130534361105285182) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510733373595) (lf 882806693040783396) (lf 121510733373595) (lf 121510733373595)) (lf 3244351)) (node (node (lf 120409073885339) (lf 9371972930014716657754) (lf 120409073885339) (lf 120409073885339)) (node (lf 140200551833759) (lf 936838887815544840) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892455) (lf 118759604600920) (lf 1892455) (lf 1892455)) (lf 3375481)) (node (node (lf 15235113123) (lf 137998641659924) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852101) (lf 972878683977744396) (lf 48933703852101) (lf 48933703852101)) (lf 2023669) (lf 105564659515436)) (node (node (lf 8707709976289488486540) (lf 1130494776941264932) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119311307530437) (lf 972878684648833046) (lf 119311307530437) (lf 119311307530437)) (lf 2089087) (lf 116561655005256))))))
set_option maxRecDepth 524288 in
private def p27152 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x383e1dd83b71c1d38b62f085e502ae09c41854e2b845e030c11685e10bca05546e1830b002a003c1378933031a388e0da89fe9c3f025c6e14daf80be36ba4bece1f12fa2574089896092fb046c08a897c9c3f25fc4e1811912c5065e0cb800f1b7206cc70b892b124600cc6e7c0cd123d065e70f81971b73055c6dc41979b9e08b47038e23041206cc70b892b124603544a985dd032e0a7418685211c5317844b4c9690ac9387e00a8e1e9c47373c11685e10bca04f418582711c45389e1d48e25878215e26e7c619027a373c711c14f1a7200540078e1f831a385a6e7c619027a36cc6e7814b1baf04fc4fc4dcf8366249a30cc22f0c3119c62f58d8c8c3329c406181b30c320ee41de8e108c3329c40618e1f036601f41068e23126e017431a86190cae19c46eb81d71b9e246a6ebca71041a017431a86190cae05b42f285e10a723844280819d04ae186c18683029b9f385c2f5802f1bad19c60b6820d0bca17840e98539129638446fc85010ce2373c0ce4e238bca08940e68dcb03da385a710c5e31482357c51f4e1f818606cc4954e1d8dfa195a70dc9a9130e033c49b4e1980f201cc48d4e17835e06cc4974e1582ae09c40644e118bc6252c6af8948818729c439785e50bc238540ab8271061601a41128a190186178c00b83a91c2138563978e13934e278406989329c2314e45144e0f9452357c5134e0d877e28ca705c079126538262128a329bcf37e46f34e0780fa01e44954e0588e6291a701ca290a022a2a314c70f0c5135162f189c713aa14046af89d28de715f42f48d450de5189631286089c03167c3128d8e9bff00bc0294dfd8e1e198a6fdc6310e1a189a6fcc3c11bd937de1dc83bd15151a6634c861d80ba187431d4df58c6a01726f9c6fd0d2d37c60b381d09bdb178c1d24deb8bde17942f085950b120a3419283029bc308940e84ddf8bc60ee41de8a551abe294a6e9cd5f15211cbe5388dd30e5e37aa338c6710766253a4b4c3ab0c351cbe6e58dbf045217bc2f685e50bc61784137830b034a019c0aa801902de04dc1d48ddf13ca272c4b48a05146e297c52a811508e6076c3974ddf9bc214e46ef8a0c9bc317bc2f681370bc6259c50089c913c6290452381dd022a11cc3974dd38452374c0b78de11bd737ac0ab8dec9bdf10944d74ded935e24fc06989e89bd708a42f785e50bc23682338c20d1bce186e02e8639046a186c338414f9bd227640a7899e9bd3051c0a589be9bcf020403c894e9bcb05bc017818c9ba708a42f785e50bc2374c183830b04de0c926eec5550f19374e6e9822902ae37940d2826f1bb937964d289df01a624ba6f1c2291bc309bc0d246478dd6191a6efc1b50a72252a6eeca4b036a24fa6ecc539136d374e2f785eb0452374c0fd8dd89bb717bc2f285e100be36826ecc0110bd6375e2bc8dd5810a015a6e9c5e502ee07426e8c5e50bc20c6c13783029b9f0c3412b83029b9b1c3c3214dcb8bde17ac2f281ff040608946e04dc9840637060b881d094e337045384dc78bca178c0854dc580be09126e0cdc113f625646e381571b89371e2f285e1061609c46e2c0d31381370e0aa8d389b8301946e089fb12b20364069899d138202540614dc184e227044fd80d312b136fe2f28db48cb3186c32c4dbb88e636ea6dec7210dc71c543714dbb874a2a626dcc271018536de32c805d0c3618e26d9c5e50bc636ca6dac2250399063e0c78011032d36ce04e810e9b6304440898115133a25dc6d7c02d00a536b62f183bb076e36ae5498d5f153136a62f285e100be01841854da782de06926d2c2291b4705bc0d34da1864a0c1a6cfc5ad0c0e34de69b85d09b3b0cbc1b54d9b802600640c64d998b6a181c312c71d0c4a1c4638885e89a7317942f1810e860b16b469c4303860a01941814d978bca178411685651b2b019c18346778ab61832311c6230ced05ee0bc817b0b39364e24a815d098936462d785d09b1f16b4304461f8e06187c34583108c27184c35183d2884f16ec1b084269b1b0f3c2bc4d8b8b8a169414985de9b1305cc00d4d878c4a1a1a2dcc5b90c11361618982651b071a1c339c71f0ce536060af83129aff187c3454d7d817e099237bc6f70af91ab638286ac8c7f17842e0860c8c43188431f4d7b808610fc56e46b78e3e1ada33ac61f0cea0992359c71f0d6535e62f282b9057609440e54d7789ce16726bac243047601aa2b3c5670bf9139e00a801709cd35ce2df843b017e10a26b8c2c90bf935be11181ca8987174426186c78e061c143634d6d801e005c1aa4d6b806a0d6a6b4c2b91ab205c46b3c225039535960b881eb0391358e17382b89ac302640584d5f878e0cdc1d44d5d812a02c26adc0b1002a064a15ec5e505860af26acc5e50579355e2f08d55858e17f26a9c3690a2b142c28a859c9aa317a436887050e2d05ce0b981750b39353e1e383669a9b16942e085de9a971c343514d49929611cc4ab43a186620f041d045d58b6611442ea4d478bd21adc6a2c71f0e21350e11381cc9a8305dc0e44d3f8b3e174c2768d3d8e021b3e38a86ce9a77166c2c6815302aa0a2a69cc5d30c0e34de37f8d358e3e1c72699c59f0b6211042ea4d31814a0422697c59f0b661752696c3eb07da006a152c24905a20a920d6c177044606b2695c48d09520f9c23a4d29833606da2e8c59f0ba1) (q (ReplayFast.packedGroup 6 0x2a2a74bc21914913a5629c856f13f53a4e06989f09d2301946d34e8d86ee0d92743c4ff034d395e26083d6940b36cc42989a71ca226a403385e31306270429c83a5136d260e03380650bc225ee289856490a705546d9813d00ce01942f185950b1217842f28199052225ec42989a1136226fc03b821513063a1c502805d12be18c431a801d0e1a1bf431386570362269473789a902da395c0ce810d09fe04442b28047138206fc30188429d0f36cc42981b3135539fe03b8e0713c9214e42981b301a6279273dc3bf1b59214e0aa81b11cf6214c0698e5e90a706c473f806712f636cc0aa85950b120664148885302da178c29c8e871d130e9454b4e87842a25ec09e85e3077e017431a86fd0cae067428080d313e2357c4f748538bda17847408e870bda178450a856d0aee285c4298a0e9d0f39bc523856d0aee29245218853899e180c26088529d0718dc37586809d03278c73789de9cff01dc03d857713e525ee0aa897b04ba06cc0d88a4d1cf7281c7378a3b00ce178c2b68a7f0a720e9453b497b9b6626fc4c18155136208544d08077027a178c2f2805d0c621c343138a0512be007472e897b012e043408880489cb30c340e982449caf36cc4d0809712f6046c0244a059b66268471880d912f5260e2f183b7077626dc6af89b48cff17842f2821f1c6900ee01d8231846227a2333c6c30ccd08c62ca858901b2034c4c689af012a03140638157051100ee01d81b1036608c41028215041e0b844c1867f140d260e7378a3b0cff0c6c7268e5885c317945028dc1146d08c601d81b30b9e17bc17089e501b2034c4c489ab032e08c2170c5cf007606c4170867f140e277c72689828cff1a0c06c89830cfe393613883028cff36cc2f785ed0cfe263a4c1c0d3137a26c418d8e568d0727ac18d829c85c300ec0d885ef0bda179417080a701b239744ef8db31cde04d44e189e31bfe0a8c4be874e85c3173c14e8983059e173c2ca858905c225fc14c868305210b864c185cf007600fc14c82cf0b2a162412b829105c2266c341cdb30bde17b433f42e19b6639bc0a1830d0bde17b473d82e1130e19fe01980951c990b860b6867f05ba0b8415186030ada276a33fc5e10cfe1a0c37e86c30cae18e40ce805d09fe0efc6d682210ac939ee737830d02860eac02e86370dd61a0416e82e10c0615b473d89da9cdf05c473749838b9e00ec0d8803f1306277c0698143134a025450a80c704ae0a741868e7f0d061b0c31c805d077e15b46d64e7f85c2180c2b68a169cf70a8c5244e75829239fa349c6fd0d2527fe0b881fe836f086c50c403b9cf628840db8a23007608641058a3512cb15b450e41b79d06065e04a8db88077065c4b28e7b13fe271c510803b007e173c2f78a231cea27840db8e8904630c8414e41b7822a025411885e500ba18c431b870d0dd6189c340804703a60314063806504ae073450c81db03ae0a8c0db82e29ceb16542c48291053127fe6d98e82846308c45118149029a39d2118ce1f0462271a0cbce7b144238c44e381971d0208c609f89e0832f3a1c50e81b5041608c470989ff144607b40cb4e87840a3a1450c82131d0d3a162f281e703993a0673d8e31138e28842e785e10bca3a344ff8e79053a0a6450c8e8514463a04151822f036e1fa2746c03f008606d450e8e8900ba18c438686a31d193a3e1ca84629d1b3a242bb8a2b1d170f5c4f084c114653a267068e878ada28d2742c2711d07278406989a69d0317bc1904e7f85ba03bc34186c30c9139f66fd805c9cf7261406c89e09cf300bc0f68171031939de319805c9a9701741eb8d4b0c6139d64e38db3134d39ce51b82a3149939c634583149cdf17940f181ce9cbb033c72e4e4384de0c826f1c16f1bc526f672189bc9cdb0a8c0e14e6b891a0f9c25484769cd312a44824e678bc217940aa821f060d06de71f81b70cbe1c1a71fc59f1c7d399669c80970275398e11983149aff17bc2f685e30bca003c019802f0276043232ecd7f0cb9398616983109ca317947284e5f8ada27ea33dc7150cf538be69c80971b6638bc4bd8e5d81b2268272dc521032539667218e571379393605881370106393272bc5dd053939561e1832f06cd18b633386c30c59394e1c7836c9bff020c0f88dfe8d171c0c345461d8c3a1aa2728c17704460742727c9bf0c062702726c1f100ad392e10e81a49c93174c723c5e90e021c54389465f8de2197a722c6eb0c6d390e72189a101be248a721c0d701aa24aa4dec9bd13ee034c4a94e41812a031a181c5e10bca0c6c1814e3f8b5a174a35cc7150d711c0e38287029c7b18e402e4e3b939e36cc4d84e399b66273235ac6b50d961c9a355c7150d55361e1d48a768cf3361c33c46098b6e12b43044e3794ee0ee453f4e338bca38ca71ac155061538ce0e781cd002a019469c4db382a636ca718c5e30bca025c092810c9c5f034c067897e8e3b1c7c38e8d8e9bd7272429c89d49b4308bc6d0872f032e28840d9893e9a9335244934da19bd6178411685e5032e17bc1178da09bd708b40cb822f0bc2019c0ab85651bd614745328def9bde29ba715c3c500d5384e10382091431382e5238425147d065e1178197018608b47168e0b04de384a705c197045e030c715822d1c5a053c6df85e30bc21794181830b061a019c2b285131432382c51982070c36) (ReplayFast.packedGroup 6 0xd4016896702ce25b24f6c61d1ca2259472f86a904c204f4033805f00ca178c4fd89e302ce25fc4f68ebf86620ea275ec1110c3a214c032816f1bfe069c4be80331cb53aae2bb82609cb3187472886a9027a259472f805d0c6e1bac34086350dfa1a5c130805f00ca0d9427f82dd8356091412b830d05b9059e02e86370dd61a0431a86fd0d2e18cc387866306ee0ca41b284ff034e06ac0b382570386396416e4e9f861a091274cc5e30bc2179443f8e9788e63a4621289b69d1b187472888531d0f37ac4ed476f8bc6178430184730edd397e1088e969bef18d437e8697064e00641bb8e8706c91aa64b283bd07762a9a353c5e30d4e1aa437e86850d2e18ec1b2805d064e0cb410883a91481352e2608d4a93073744537485d9ba226ba130c61d04c2217452689830e5d217630e826100ce01942f1885d1bbe29845438a53076a0e9452a4a878bc23a7a1cec2a300120e7407a485d8c3a39441308a37042204f402e86370dd61a0442982611396187409e806700ca260c5308a5f1ca228dc10882a30bc617842f2860310fe0b8c239825714aa0ea400c81a484c318744c182608f3f37b4545426190ba27ec429861d10ba1cbc728868313d604f44f185390f3e017431a86fd0d2e2a1c13089c2950f1e7c301855500ce178c54b8d5f07522a441938331150d1e7e2f183bf1d550986151885d0c3a04f402e86370dd61a0417182571ca217bc2f085eb0bca3a444ef81fb03aa1e7a12dc26104b61bca6c3cd5f152d258e30e8e511476019c2f1802102d6003419385391b0d217630e8e51027a01942f785eb12c62594397857906421a0c42e81d303f605bc6fc81a70a2e379430d830f14f937966fb8a93076a2a6242ec8530c3a394409e8a7d148e379472f81d510b9397e0eb8de58bc217941878a010c361e9c2ab89da942b18c402e485d8c3a379450a885d14dd383e6fc8a769bcb034c4af8de51349280618782a30f29258e30e806700ca178c2f08e9910a61874728813d00ca259439781590d06017431b86eb0d0206d44b1830f0c36074c7078a17138a280430182a305bd383e0b781a70a42063a4b1c963140d25964c1861c92c7298c42ec2751d211a0e754820b14751876429813d00ca17bc2f685e50d06055c4b189650c3a271c4f08a231466383c03b8e5f06422874187861b03a607342b58a19099e28ac15184c110b9397e2b689628c3b18744b181b30ada297a6ddc51114a518764b185530366397c2b680770ad618741d88a588c3b258c2a98e5f12ca04f430e8dba9cbf397c4f24dbb80ce178403289630aca15b4288856b14a62964260837b07ad36b6151887692cb258c341815712ca0854104856d149925964b1868302ae288c105896492c71a0c0ab8963147b28f410b8219144528f651a821514fd258e4b1868302ae01942f28a3d146a27ec53f8aa71b5a29240e881710362285a6d6c85313b604f46d6805d0c661c3c331864300ce017c2f182a302da070c0e98db11b7603ca51ec9630bc628f45198e8d07723aae1de8dd39ba62a5a746ceab148e04f403385e300ba18d437e86970a722a5c6af83a915220c9c1988501150f3a345434eab80ca17940e88e5d82e206c450a4a3d92c61a0c0ab813d0bde178c2f083bf1cba0c847558ebd00ba18d437e8697147a3b0c4f08a23145228743018ebe9d8701940d98ec183620b8275fc30f08e6229275ec8531d753aae72e88531d563aee4e381b3139539761df896310a604f403385e31cba271c75d89c91bd6017429c8d5f075218d46a289d3064e0cc437e89d10d2e3a3275dc8531d6f39bc0d889c49cbb3aac72e89e103623a0272ec3bf12c604f402e86350dfa1a5c7558a3d0c6e1bac36086310e1a189c341815700ca179475d86031d6e11cc52081cd1d0a074c72e89709d7701942f28a3b039a3a140e98e5d12d53ade09e84b509823adc75cc57714853ade42980650bde17b42f185e11d0a04dc0ae876e947b019c03285e30bca0e6c1d48019064e0cc40e88a3d14323adc7104eab877e258c09e805d0c6e1bac340868302ae019c2f183a51d553ade2808e8c9d5704f412f8e9b8a7229da12fc5e30bc2179430182a310fe0b8c239847108da14dc2998a291232096612f82590de5258e032807700f201bc03d89fb13ca258c4f98e851bf2278c4bfc53913e11a0e34180650bca269c4bf89a903a205c40d889a492ff1a0c4d3897f138206cc2b689aa92ff1a0c4bf8dd89d0701942f2816702da07444d449f79d060172341ceab1d36034c4fc81b313d2279420e89f70bba1a0a75ac7151d671bd42be4eb183a6070a755c2cf1d553abe01980b09d5b08fc1904eab817a214c0ac4ea7822604544c7896b1d4b00b402a4e5d803a397274ac4ff0ac9397608a80469aff29247378a16940b10944ec497f80ce37b2429c853140a3a6c03380650bc617847528e991ca228144bf80d313c525fe50281551b6604f42f185e51d2a397406989eb1d4e25fc108801d012e0174086863102221c34313804703a6076c6bf89de9d2b01dc7038e9513c93aa6108820714993a9e4b18e3112fd3a5603b807b13e637e474a89f09aff05bc6bf818c9d4b2814751c0d313f13a8603380650bc20ed41dc8a91154e3a7e28e85649d3b14e454b4e9b81a62782707c5e31c1d3a661db83bf077636b42b2851d074a))) (q (q (ReplayFast.packedGroup 6 0x29f418589f91d3e3a9e1d6832d1d2d3a8e2f0856509fe0eb403d821100ba18cc31a870f0dfa190c34b839d1d2e3a7e2888a909d2f0dec1b24e5990e62802702c873152e2a7c1e58a911c0a29f45008a471cb23a7c6f44e598bca03ac2f0830706f621cc54b807b1cb2081c52f8e8d863629ba72cc3ad0c2527e654b83ad00f61a5c37e863500ba083c519827f13f2034c6d74e0590e60f2c548837b075a01ec0a48a01148e0844309c05d0c2618c2500c5e51ca23972439c8730456088403484730bc60e944f6ca55036628a2439c5e313da0e9443984731d1a3a4a4f6c87308e60f2c1e48a8b1d1a3a5a439c47301d621cc1e2856f13da37b4035897194aa290416785ef0bd6179404289f1064225c40ff81d7140127b62f785eb0bca07340e8806b02e23962439c9ed0bc638141088def08e6052c2f08a9500f60ec402e86310e1a1a8c43985651d3214445454e99876201ec707c37b09520f5a439c473152a01ec0a583b100ba18c438686a307962a2c1bd8a95076217842f2887309560f42506ce51141927b670789ed0bc637bc74c4ea183aa368274cc4731c1e3a4e7498dae9c1f383c74c8a7d045a3a7e7168a6e9d3317941518a471ca2089c72ec1d11cba28ca707c4731c1e178c6f78e8d94ee08b47168a669cb302141014e4f8bca089c0e880190bc60f241d44e0f8546381623985e31bde37fe2f28a411ca2089c5064def87920e92506c1d1145205c40d88a0c93d3145c1b649b3950e294c2b78a8c92ff2a9c21289c092cb37e454f48539bf22a8230eca99152e180c74c44bf94fa29e42398e0e84c3291c52184731bf22902075c0eb00ee01ec4f98df90c3a39444f1896512fe27ea075c61d10a6019c03285e301d609844e98d5f150e3a3216fc9c114fe023c15180f484c3187472882df12ca019403380eb1b5629c410982611ba228e216fc9650c3a098407589b305be394409e805d097e37440ab896d93d2034c4d744bf8c6e1bac36086330e1e198c321813d00ce017c2f1896d01e612fc1518a4594ea29fc6af8e9a897f18dc37586c1147628fc4f18a471492180c25a84b7098212fc5218a45071a0f7a4b6c13d00be04446f78db112da3a9c4f5496d8bc617842f282a312da21fc6af8df78c063a726d8c9fb14fe36c415181d301ea001c0e14def9476278c5238a490c06057425a463b8c7601726d7c9bf08e626da6d5cdab0422084c53a8a8714fd36ae7288a3b147e2a1c72f4a9d9cbe37da4b6c11113de044c08a899312de37fc6d78eb114150b7e16f896d13db3a8c4df496d85be178c239896d1abe27c406989b692db03ac4b1c9ef01a626d216fc61d04c203ac4d98e5102b204f42f181570d520a8c108805d12c618cc38786430cc6259407780070386074c4b6813d00ba18dc375868101d6098402f806508e621743018e9f05bd26ce03380650bc626cc73d8a911d42361a4d9ca870ade2a441d88a8c92c7187472880eb02b2055c3548211027a178c02e86370dd61a044b2896312db2a444b3caa71abe3a724b1c6a904220a8c2f1847310ba180c16f815b13de357c4bf485d8bc636aa354c5e314ea29f46af847314ed05667028e2081d7214c30e8e51027a259435480eb13b627244b6821300b903ae2f180eb0bca26cc2f0887f153a1aa44b2826110a61874728813d02b227b4538805d0aaa217443d89630a4e023c2bb886306f626e2075c0eb153a1aa44b288530c3a394409e89b310ba27b402e485d953a259c130861d027a18cc387864301e2023c42e89b093672a743548965027a26cc6f7805c9bef28ec1098a7e9bdf1874728885313db05644f68a7093672a74130861d10a605646e889e901a62a74354861d00ce01942f189bf08e626dc1d48df7066226ca54ec96712ca18747288157147629fc74d861d1ca21aa409e896712ca29fc51d821300ba019c03285e315070ea46fb833114e503ae075896293db084c4c8496392c6055c130861d1ba237ba4b1c11112ce1aa44b282610c3a394409e8a3b14fe27ac109811500ba25ac3198dff0e1e281c30a896292cf1aa44b2861d1ca204f472f805d12ce25b24efc5e30bc217944ef887f01ea023c72749df854626464d48425148d25b635489650c3a214c03380650bc63a341d48df7066227424b3ceab0c3a3944354813d12ca397c02e86370dd61b044b38a491486278c4b68a470c06130425a496792ce3aac30e8e510d5204f44b28e5f00ba18dc37586810c661c3c331864304c2017c03285ed0546059c0778009000e070c0e98e5906e20df41bd8a9d15060b7429284cf12fa02344cb497d881a119a4b6c61d1ca2019c2f18a4708e60e94520496790a6187472886a9027a259472f805d0c661c3c331864304c2017c032811113da259c4be896d0546059c07a8007011a070c4c881d30062014a4b6c9e30226261a4b3c9ed02223aac30e8e510d5204f44b28e5f00ba18cc38786630c86098402f896705463af407a89df0012001c4b681c303a6014c72c837b12e5259e088861d1ca2017c4f181151d4a259a4f6ceab0bda133c4f64eb182d63ac24efc11513c6277c761c16b03b6070a4f6c9651d5603b408889ed02260454762896d1d853b162f085e5132e26744cd84c10c062212761c06700be178c1d2805512e211cc4ba496d8c3a39444b28e5f0d52098409e805f00ca) (ReplayFast.packedGroup 6 0x97c53e82598d5212fc12c425f8ce20524151825e8ce301ec4b2425f8bc6097c3388ec9153d097e2f18d5f154e2a441de821300ba18d437e86970cae214c31b86eb0d0203ac10e8ebd153e097c74b84ff0356095c2aa82e284bf178c12f4853954e084c54880eb146605b4280819d04ae097406489be88e301045238e511466096410d8a0082b301040ac807914be01ec2bb8a9e84c3086c742415990e601045538a9702b229f423882608d5328cc4c1872e897f03ac2f085e5043e3a3418344718bca39441128e5c82b321cc0208aa702b23944130415990e60104553815904c314e45234159808228cc4398aa70772052410c805d02b209660d98a5e82b318c438686270082179410d8e85039a25d40e98970808321cc075825902b2098402086a900ee01ec25f822908e21cba354c15910e60964130804114fe084c73d814b0bc60174318870d0d46214c39786a91c1e3b2453c485390e639ec0a5815904b209840208a7f04260174318870d0d4603ac10e8ebd10a621a40758ebd0bc6357c2f685e10bca12c470788849233178c72c485381d6087475e814b042603b4429886994f237445344853843a0174318870d0c9e178c6af80eb1d323a4a020c14b0546010410e8e530bc6010403483a9003208741088e7b00ba363431b86390c061bac36186810dda0b8c2ac825709fe06a2020ce0300f6214c30189190bc2179444480410a4e21a2701c2111c0637e42364e5984be3a5a6c6c5eb1b1a214a701ce7b00ba18e436186ed0c6e1bac3408e590c060b8c12b8e030ab139660758ebd1cf6178c6af8a931d322a82701c4ff0355098612c8e5904b203ac130807700f201ec70184719d7a27ca130c15910e6098453f82130bc609646af8e7b0296017431a86fd0cae11c44f78eab1d8e3b261e083a49d5739ec0a58a7f04263a6602e86310e1a1a8c74c40c3818628824f7ca270366294a238c8731cf6052c0ac826114fe084c02e86350dfa195c318870d0d4616242f182591abe164428f80eb0bda17842f28ebd1d9212c423888891d5622164f784cf11093aae1bd85011cae2782238c14b0426017407684711d553b267638a8c88e318c4386864f01d611c4749ce93098227ba755c0eb0bc217945118eab060d11c631c86c30dda084c2384ec7842603ac2f085e5145629e40b685010616095c0ce4e938bc2179453a8307061a05944f7426190e616242f182591abe164428f8159029617842f282a30422098430188891bf23b1c03d8e929d8f180c73d805d0c6218dc38686eb0d461a0417185e3074a180c2f085e50b12178c6af85910a3e222473d83c11d8e14047078a2a9d8f066c513426184c201ec4294261946a08442c485e31abe164428f8e7b00ba18dc375868104c13b1619883a684c312c41304ebd8782382e043806a84c317842f2888903360b8a12fc327074d056607585e10bca098412f8e5102b228ec114830b04fe10944d4425f84c2382c12f822504363ac651181b31499097e705825f04b13aae18d8a2084bf178c2f2825e9d2728ac2808a8c94ff29c453f4e0b84c2178c12c8d5f1476382c12c8e598bc63962705ce0b135238b451c426184b2178c1308e5980d20e92729c07900f6380e6fc8a5888db17ac2bc426184b221cc1308a9908d9096e2f285e110d2149c12d4a999ca239ec0a58e5f00ba18e436186ed1492180c2ac891989fe096e2f1825b034d0986075806d00f201bc03d826100d60f0452c8e8512e511b643985e304b21794236825f123125c600e804a9233180c4398e7b02960b3c51e805d0c721b0c3768159143211c6280855888db178c2f28a4904bf074412dc019074d096623989711d6211cc12f8a4112e208144398a99123211b42388e7b029603ac15186030a6614dc12c821d14aa01e402e86370dd61a04171825704b6380a12cc87308e62a6412f8a4112e2081473d814b04b200fc02e4e03819236ba12cc4731452180c15185370a6624642368471029618dc375868104b20b8a12fc8731cf6052c4b8820508e6086c52a80791ca22a641128a770c0601a412f8e0509fe394c7014e0580ba18e436186ed0ab125c612f887308e62a6423684711cf6052c07585e10bca381452082131d5625c453b830b1d7a017431986370e1e1bac33186811d26396275ec07713e125c6035808712e13aae439847315323814520821304be39ec0a58eab00ba01e42bb8a549d5721cc2398e051482097c07585e10bca187453b830b060e299c7498a288c3b18dc375868107862a2c54c821302960a8c30182e30c3a3a7e12b80c884bf21cc2398e7b02962a5403d8e9f040a017431b86eb0d023aac520825f1d6329dc114821f13d9097e2f5825f043a15e212fc47304be2a62755c5eb043615e274fc473152a01ec4398a9908da11c473d814b01d617842f28a0d1482084c02e86330c6e1c3c37586630d02396474f8a7706163a4e13f8e929d3f2a641518603152a17b42f085e5099e27c4442c4c11109396607585e10bca28a472c8a7714ce0c1a72cca2902da084c48c814b0546180c0e182e30a9214dc12c4a678366299c18d8a5484bf052c109825e9c0b11cc506c5e5141921ce2f18def10e527e61e48dec90e715ac43989f9044208ac6ebca5f036628ca4fcc873153e381472c8a471bae17842b284ff10e62a5c07585e51d46)) (q (ReplayFast.packedGroup 6 0x3a72340c005043a394453e85e3148e3a8c74441c185ba001410e8e510bc6070454e805d0cae28ec53f8539150629da32bc6370dd61b040028e510082178c2f085e50d0227c20e0c37b000a3944020865713d607046a54657800a087416e85e10aca13fc728837b0bc61a9c32b805d074a0b7a353c6a71cad0b76002821d01d617842f282dd0616374413f896c93c70f2c53249e18bc617842f2887f095a21da4d2c32d073d0b7644282dd000a39442b685e3134a26c65228a3a934b0014728856d153a017431b86eb0d820b7402085e30bc217946d689a5148e0a8c43f855510f6145c54849a59ca2178c2f085e50d03180c43f84b5054613044f142dd800a03ac16e8149028e26944d842dd800a39442b68a9d13c229f40028e510ada2a7402e86370dd61a0431a86fd0d2e18cc38786630c862784031821d008227ec15180f50012001c74b81c309fe074c16e49fb9ca2291a4f0c56d000a03ac4f089fb134b269453149fb884a26c24f0c3cf06ba0f340318005043a01042f185e10bca2784151887f02ce180c7628a8893c3001410e8a98934b09d47258015019522160a4814b14f907061e785ed0982133c0e0465793d608444f141c18bc617842f2887711fa070416d8a3a85bf18d437e86970c661c3c3218ea71d2e363453b4231875e0b7a0dbc56f14d1001607585e1000a087c2f28307063608c2002c005036e15dc53c41b7808203ac32b81b68ce3178c1d583a51bc9195e1d585e30ada39ec55383bd0772361c4d241b7800a010407585e30bc2179432b856d0ce228cc5158a350c06021c43f806b054606da338c149000a195c2b68a3d00ba01042f185e10bca27841ae8d5f0ce236ec2f18d5f06ba03ac4fd88851c42086c50649fb953e291c1b1c08706c52216075888500d6086c75c488581d217bc2f68087010622144f981370edf04543b7467182920174319870f0d3e190c0208671073a21724f0ca3d000a010407585e30b2216242f085e50a3e26944f0850110f62404151860312d6291a4f0c6330e1e198c321814900822a843388087054636c40794657800a01042f185e10bca15b451e865713f60f0c54f8a2b1542180c43f82a3148639bc0d88a0e8caf01042f185910b1217841ae851f0cae28cc5158a350837180c480841b06c228bc1cb88be8caf052402e86350dfa195c03480410bc617842f289e10a0221ec48082a305b2180c5238df1033927860a4805d0c661c3c34f8643008203ac5538aa10ce20f0430e839d873a0e7a1e9c70f0d3d0d8e10d806a800b01042f1836305be001453e8a2314ea052c6af8a770ada28f402e86330e1e1a7c503839e85bf178c1d883ad1ba500160a4800506c60104075856d147a017431b86eb0d8226944f085e31abe052402e80410bc217945058a7307a60a8c43f8df702920104319870f0c860a8c07a808b01d6031416f43d38c661c3c34f804107a619c2539c371064e0d9a505c5e31abe01042f085e5141629cc151887f1bee27c2539c6330e1e1a7c02080eb12d60e7c7104a0b8c661c3c32186310e1a1a8c0a48a0a934b178c2f085e515222a4c301887f054628fc4b5c21b0bca0734005c24100d500161b180410bc601a41d5800b14fa29d40a58d5f079629dc51e8a7f00ba18c4319870d0e1e189c34f839f000a25ac29c8a3a92d7179413081cd134a25aa503c5e31abe29dc193832b14e606c4503838b09f625be01b835680170eac1b180410bc605244b78a3d00ba18cc387869f13f6357c6d6800b07a536ee151853910fe180c54b43d38bc617841e9860311b50f4e1cf8a9680170d8c020896f0756052451e805d1b5a27ec319870f0c8618dc37586c11b760f4c1b886390d861bb431a86fd0cae0c9c004800b01ea0dac27f819d05b215626d6c6330e1e190c0a4885d0ce20e746d64dbb82920eac4f0ca33146a180c25a84c113c10f4e318870d0d460eac1e94dad8c661c3c34f83ab00820e7c42e4a0b8082002407a80f103620a8c740815d07ad27ee02085e30bc217945488a271526180c43f82a3147e39bc0d88a0a92df05241d580690bca0f241e58a8b144e085402e86310c661c3438786270c861a7c1cf8005073a28fc13081cd12de26960e9804a86c701042f185910b1217841ae83af06f615b451e851f06c629f45118a7f029636ea1b1c9a50ada28f41d7814900ba0d742b686350dfa1a5c319870f0c8618c438686a3029216242c8851f0bc627c41d283cf0bda133c1bd83af06c63a5c2808e8a93e30f3c2f684cf0082178c2f28aa713f619c42608dac86c701042f18009065a0d8c07889f102ba23e24d2c37b075e0d7402085e30b2216242f089a514fa288c0a5856d14fe28f428f8dbb8a02017448086310e1a1a8c25683d6934b0ebc1ae83cf01d615b451e83cd134a178c0628a01802e0e9a4d2c14900ba18cc387864300d201044ef8a011cde10944d281b1134d36360a4804100120cb407a82a31bfd35fe2f0822d0aca2a1e2888dbb130706cc513497581d217842f2813f029e27ac4b8c27f061525962f183a890df1554437488592e60984521487387020f42434c22b150d1aa62f086a890a706cc6dd46a9845625ea338ca491ca228d40d88d7e897f12fc54583ad0ad62a3225fc3b5075e15ac54a44718416085450e41598bc2089c2888564808321cc020815908e2) (ReplayFast.packedGroup 6 0xee4049c5e31ba502466ef8a6080a700ec02980911c420edc52340918776291a029c3ab1c9e056425f403b800a024402980930e5e00ea049c053001203ac2f085e5045a0c2c0e0856b145609fc35489b902ce109430e40538186014c00485e3012629e453f85391d9229da049c0c300a62214048800501263944341805d0c661c3c331864300820a8c07a80f3000e023408881c303a6075c0ea846d04621a9c12f4231933a25dc50b80330461030e00480931ca201045218a39018625d451f81d9871e27a2061c0931ca228ec029888501220014341805d0c661c3c321804101d6030c06489de8187394413a899080a700244428091000a024c728868300ba18cc38786630c86178411581d900a6030c53c40538012010415180f501e6001c04681110386074c0eb81d50ad6265c4b98a0f0d5200cc031805283b308ac72885e11486030e1e2897a8127024416f81d9001222140498a3d00ba18e436186ed038228d45138a2b0786030c5194231810a014a0ecc09105be0104002809308da16242c8835d0a3e178c2f081c1146a106c51941c183660242049c56b012200240d98a2a812300240028a590122024c3978a1d14c206c40e085391bf229520e0ca37044a0b82048c009000a296452681490126298410c805d0c721b0c376809114a60f0c5268a610432297c061c6030ab20e3c27f836c812300145268149012601040e08e510121024e00280090ad62962048c2dd146d002611883cf000a17ac0048578807706cc0614009801203ac2f085e5007608b418580910d5209bc4f14091800a02443408d7e8123294c1e588691afd00ee004800500820ecc01d8e510d521a0c1e483cb110a2a2c53a8a3f00ba18cc38786430d3e0e7201dc88500120ecc16f80090766154c00280410bc617842f2820b00ba18cc38786430cc6195c151887f007603d41c08007012602440e181d903aa2a1c43d84db0b6a140c36c86db0e3e1c5436686f509de15f443c891309f6245a32bc00500120ecc340865702b227ba340c3cb13050ece2a980050082178c2f085e5149a294c48a81491abe0f2c0ac8a5510d228dc7398a1d08e221fc429805d0a7621ec31985b50e1e140c32186db01ea1c5404980911d6500261e780050bd600242bc41c186ba16242c8851f0bc617845268a1d14c2297c301850112010026004837b0082178c2f0855303820b3c11685650a4e148429288bf117622f42d0830483830024354888506f6070416e803b05460b7e0d98a22807701042f185e510c614bc01d887c85bb0014754805d0c661c3c32181bd008203ac73980f50116023c4b141c1800a070416e84710412288a16ec1c10012178402e86571c9e089c74a82de838300145268a371c9e0eca004c3cf000a17ac2bc81c100d203ac2f085e5001222144b88de880130f240e08e5100d2001407585e10bca0024183830b061a09bc13f89910d02081c16e4681800a0b74537885d1d210b7652f8425135500261bd800500120f240e08e51000a010451d8a371482082c16e41c1879e00142f58579000a07040a58dd6838300146eb80050d0206f40e08e13041e28720e0c68101d6178403485e503820c1c18683c9000a1e7c42e8a671451217602e86350dfa1a5c318870d0d460dec0208ea709fe38a40df83d7096e27823cfc0691496109471689aa8d03179403481c1000a1a040e8817110ba1e7c1048e228f3f01a4002879e92c703144d5485d80d2179407585e1060e0c3434081cd03a60f2402e86350dfa1a5c42e8e2909fe06cc7538a2890bb01a43cfcec114391a0651b8657836628620e0c3c9000a070475883b3800a01042388dff05bb0174196865683830dec00280099d52184a002c0eb045e0014728821d00120eac0e082dd136639ec34042dd83820eac10e835d076a0b7475e856f1bc90b766f68a9483830eac1d783b3075a2174434879e8013001410e80eb05ba0704002821d01d617842f2800912ce0c2c13f89631c1625b24b1c96d0786258a4b6c9f301a626e24b3c0090382001410e8e51045e01040758975136626c44b3896d134926c67058a7892db1a9c4b649a59c16290a4bac167036e09644ba86a70d0125d653c83c314e91a9e2f185e10bca0a8c301887e84b3059c55083c3152506de52183c3147d059e1e283cb151900260e08005001237440db8a7102ce109412c41678012001407585e1043a1794185827f038239444dc89a91d7a3762004c1c1000a087472880eb0ada059c35380051ca208740e080090ada2a7402e804101d6178c2f085e512ea0a8c43f860312db01ac0438aa08013002453e81c10d4e18761e28a9e80130704002821d1ca20104075896d153a00240b3ca3b14f229fc75e8e9a80130174319870f0d3e190c03181c1000a087402080eb0bc617842f28975054621fc0b380f50c062a240048aa107420e7c30e49758c661c3c34f81c1000a0874728804101d6290c75e89a5148125b61e483c5152a29e4521832d0422017432bc6330e1e1a7c1cf41c1800a087407581c105bb05244ba41c18382001407585e1043a179418382dd1ae9070616e80050382195c35489679ca21a062f18a9112ce291a32bc2dd000a08740e08dab00ba39442f1856d0cae26c20e0c2dd000a39440e086810d4e28ec53f85391bda29da353c0051ca2097e5538a4704be)))) (q (q (ReplayFast.packedGroup 6 0x25641dc8539126e38cc737826103a624bc48d8071004e012a02ec0eb01260974151825b00ba3944150814c85bf05bc12f42dd800a3522150c05d1ca2001449d85ef0bc617ac2f2825f02de24bc0fd81d51a921e6212fc22b00a5097602e8e51003d096e02e856d1ca2053202ec0eb00ba024a0acc2270ac905360488005126e35243538956812300144ac405d846205340ac805d0bde05341908159000a178c2f08959125635244ab830f0c06229202ec5ef064227940488a6100ba297a0b0c5ef0bd617946e481cc80bb11c40a485e30bc211cc30188a502c6058425a805d1c8a1b020acc14d02b2089c2f281d102e209660db80051c2e24ca118c005129506de002893a82cf18dc02e41598bde053419080050bc6179449b893b125635241518158829b00144938005128600144a5856d000a17bc2f689591a92255c49586a7126e098409b876f123503ae0028926812700144a1404b9cfa012a020c6010542053200fc937000b024c00f804101d617842f28229061609bc00289cc8187399c33f831b05190106020809381d638ba020c0c3003e001407585950b1217842f2821f060e0c2c18d8e390519007e002801f1c76273c2f185e501d6024a00fc041003e27e42f18d5f000a03ac2f585e502ce274c08780171c4d059e2f180eb0bca059c0db8a01021d06de0028a05133d059e075816712ca005c06241678bd6389200fc01f036e39440b385e30bca03ac08780971b660b7c00f81b71ca2059c2f185e501d6043c04b8db31ca200ec12f85391c3506de02080c30bc61794075810f012e36cc0db81b3134e033c4c241b79356033c4c4403b84b6270200fc03b0d52010401d801f018603ac2f185e5021e005c0db8a27038314441b741b7808200ec00f80c301d6178c2f2810f002e06cc0208a5310a60dba0a6c46f08d61bca00fc03b0d5200ec0a681c1008239fc0db8227003e27b20e0c005007d007e19683b508e236cc02e86330e1e18540e0801f1c12269a00fc5e30bca03ac0878097011605b4006801f036626220e0c5e30bca03ac08780971b6608c20dbc0eb0bc2159403584ff00da15ac2388005007e27b41da8009145606cc52c414d80761aa402080c3800a3aea01dc04101d6178c2f283cb018636cc0878097073a01042f280690bc603ac061810f002a00ec029c513034d00ee2f285e301d60104061810f012e36cc1e2803b1372033c4cb403b808211c41e280530075030e002803f078a014c1e583ab1396275c4ec89d304160dec02e86310e1a1a8c72b89c28083001407585e30bca01044e78e3b0127043c04b80cf131d01062b680eb0bc6030c0498e51043a01041d281668127030c00280eb0bc617940a680931abe0ea44e98017021d024e0a6856d018603ac2ca8589036e36cc0208291043617946d985e1038209647108093145226dc301825d108606fc11c879284b3178c2f280eb021e025c6d985390463261c06789a88383178c2f280eb021e025c6d982dc836f03ac4b58166829b15b451e80c3000a03ac2f1803f029a0e6c1d48017064e0cc469c89d113b635141bb83bd06ca1a5c37e863500ba37e4029414d8b1215b406180eb0b2a06dc0e08db300820a4410d814d046214e47488a96846336cc4bf41c1800a03ac4eb836302cd06de2b68005007e28f406180eb0bc616542c485e5036e36cc08780410522025c10d814d03820b742128dd8836f01ec1ae8de5000a276c4e389d50a020022020c5ef0bda178c2f2804082cf001474340c381d6178c03480c302ce39441188259036e14e420d8a8b07862a52118c0690ada39441708db301d60d741d98ebd04622a7a1d9c57707990b8600280eb13ae276c75e8dea82cf001406180690ada03ac2f185e502ce0ecc6d9810f002a025c0e882e10837357c75e8a8c8767275c1e189d282cf030c034800501d6059c75e89d7153e36cc118c4251371059e2b6806901d6178c2f282311b66043c00a809703a20b820a6c5890b220d7428f8a4702ce0532118c00513b6271c75b8dea818701a42b6800501d6178c2f280c3007e106c7288e5f046236cc0878015012e069c1d983cf0a2e0f3220dc005018600fc2b68a3d00d203ac2f185e5046236cc0878015012e074417083b39abe0e764da80cf13250b8670d82dd0a720b7e4db80cf13290b764e0825f819e2672118c07b075601a400285e30bca274c4ed8d5f1bd639bc13081cd138a25840e9805d004237ec02540c38ada08c4061425b8a7226a2118c35d0bca178c075810f002e0f3c1d383cc838326fc067899a82cf29242808a18829b17845248a191352180c12e885881870dec03d83ab00d2001448889db0432030c72889c91bd614dc299803f13b2017430186310c6e1c3437586a30d82383c12d84b5054212e421184210de5030e00289db138e14041ae821900f60f3c1d5803f079a017431a86fd0d2e2462020cdc7021e025c020806a80a701dc03d89f28077001401f83ab00750106041813a807f05340a889bf1b66276201dc37b0c25002634c8ea6800b00fc002803b00820024538872f012206cc7064041807601042f185e10bca014c0048e7b01860a8c43f8557154d0566187885a818700ec00485e31c6e357c33840098ad600ec00485e301862a346af8a95076e2a7a061c03b00120eec54f40538076014c73d8aa7077a) (q (ReplayFast.packedGroup 6 0x26c61a289ab89b213aa4d4c4a3099d269e2e482ed090d26962fc83208d5b124c35649a1891a12ac23a499f8062016a4cecb0319420ddc651499b992a329429c8cac932f17042434995892e02a433a44fd8b8e13f24c9c18509e114ee0cd853a932315b4244498f84aa16724c4c93309891c562d887148aaf155c31983f6827302dc09c4987975a2e7c08a8b4a930b11542084983975204545a1497f89b213b24bdc3e507f125de2df8d7c8ceb0f8c21a83f88a1314242ce42658b660992311c6750e45099613285d10c461c2a4bac4ab08ed21f643e83f692e717ec19249718b3e1c124b6c22302ee069a4b5c21d1b45259e2a485551b3105f60be817f0b39258e695843909521ae436284c492c33754165805492bf0edc32b49598106079c02b49578b6a181a4a9c3a1090610242648466929f339c1c08cfa92970f2c1b6471d8e3a1bfa4a4cd3d0ba525167238d2e92872d5c06b8b3c927f0a54236466988e60e7a0e1c1d70385183e30786689277075c0254937806602da0e1c0470c5a070a499c6370bd124be01b801a9257138c2e5859c924f054c04e80ca921f0f1c48749238a7e0b3c0de82b6923f0c1c15886bc9237020c02b491985ca092c15b491789ae13b2356c3e3085e18241fc86ad0e45245625085fc9227128420840bb812e041a05ac0bb001e02d2488c3e90821243e19b8368917f178c2fe48bb8a9a17f2452c5a506b70b2c2a785fc86a70d4c009835a910b00dc1ad487f80620cc41aa487d8c6617a243dc49d07d2104a43cc3e9082d21ce16982a88a8315f430e854090d30b3c15c4863893e217607f848290b71b1c2e84479895611e2429c7090ba1210e2d685d08f4f089418346018c021a923d0c4e109be006a3cfc3e908e11e562c68470801708e40054793858617f223dc48f08f51dbe2b185610e3f01ac38dc3dd099d1c662b1806a8d171a2c1894717885a174238ac4330e091c4e16783128e1f08fc2bc470d8e061b92382ce470ba104860af81208dfb39ac37dc6bb0e06174237cc4d90a8111ee1f2847a8def08941598e348deb003c0c64389865e0e241b3453b8a0a185c29d46f180620152171c2a305c51bbe0198192809701cc014804a8ddb128c09d40a5820e042c05284708dd700c402b46e782ae031228dc51b07620eec687451b9a3e0ebc68945198a32146c2ce46e1894a17f236fc5c909110cee19d83390b391b761e183688db7158424446d9802a02c2369c31d0bf91b460ab821f063609c418046bd860e0c2416286bc8d97088412246c98aea17f2361c2450d8301a41ef46bf86121af61258d588d630a0c13d859c8d53055c34646a79a460efc69046a187860d9a34fc3c307bd07de2b885fc83eb07dc0fa85fc8d3b00641ab469b8b4a17f20fec1fd06011a66197836e8d2f00bc02a41fd845a12220fcc1fd0bf207e20cac01503291a560ab80c88d2300bc347c08500a90cd6016805a86670cd4199859c8d1b0254062428f87220db2143c2870b1e0a3a004c3b500111a1603d88728d0700cc6ad46818bca35a233fc033031919de0308dda8ce317946b143fb8b460fea1fcc5a307f1174e2cf85d28baf167c2eb43f78b460fda278c5a109e113ae2d084ea89db1684276466b8e0a1bda331c7050db9198638286d08bbf1c542ef464b8e2a192a006c6fd0019195637e86548c7b1bf431e46578e1a2852326c70d0d39190e347868c8c831a3c33546398d1e198231bc6cb0d9118d636586bc8c671b2c35846318d96193230ec6f10dcd185e37886de8c2b1bc434d46138de21b4a308c71f0dc1183e34286ee8c1b1a1434a460b8dd61b0229bc70f0a6d180638786908bd31c6c2f445df8e2617a22bec7190bd115be38b85e88aaf1bec2be453b8df215f224cc6bf0931003630b800c8a6f185400644bf897e37920ecc3c303b113f62f0867689df00cc6b044b98bc21842257c5e10c190ae62f282b88913178430544878bc2183a209c5a90825120e2f18482890b178c24244818bc6121a238c5e3090111be2d384fc883316a420c44158b521052208c5a90821105e2d4841688db16942ef42bf8bca0afa15dc5e505750ade2f282b68847178c244403b873600ea01fc149007d00160028e1088430cdc6a7441b800a255a1eac00512a50ece002894e873b00144a44363800a25121aec00512650c9e002892e8607001449542e1800a248a150c005123d0986002891a84bb137c1a04133858e07ea098c1330bf604c20a6c6a307a9030e25884af13ee0b8a01dc0410b2a162401d8db3018500ee020803b0606096a02ec6850d4100ee12d825700760104726814f00ba39bc1308dbf03a60014493892b1a9224bc48d808f004e0454038804701e2189c03fc70d0c810176002825c807701042f2821f0bc20c6c18380671c9a053c4d389a11d0626fc1db803b008239344cf8daf134217bc2f685e304c204dc4af81150ebd00ee2f089a90076083c2b78565137213fc03f8db70339010612d8005128600144a5814d054239442f7832100ba36cc002893b124624ac1878dcf000a24dc49d890f0bde178c2f085eb0bca38c448d81ff03ae1e843d387950a6a14ec0208956854301746d985950b120a442f7814d06420a520a6c14d1ca200144a5825d926e15b429c895884b7001449f414d812601740028933129624ac10a81430ada) (ReplayFast.packedGroup 6 0x32a205cc55b017208bc40787ed102616bc6e740b99c46169c6c383a3002e004c19f852d017236c42c7866708ba0a5c17d80cb1a8a203a6a7ce1b0a56353c4054e338c060c42718c49b0f25373e222815f1b9d353e70d85a7037a1e4c24d8d4e9b0f0f046c34d4f8736205c40a880f088a353c717c521102538a61f881050905389e2f282e71b32121c23f8e258b1e19c24e2c3c107450abe2f285a50b82265c34d8489055e11f44e24e2385ee38862e484869c370e6c707c1bd1c1d385e21985d09c231794125892a9c1f35244084d6f893e03fc6b746bf82121afa56dcadb090d38362a385de9c17154c4dc4e098b4e1e4a701c4d90a8e37fe6a884ec9bf7151c69c49b989b2151c4dc4df98ad612226fbcd2d0822104c19880ad003537c62d487938bca1e4a68ec5551a3937b62db84b10c4937962ea87d49877006c0588c3a9b5b37943a08dad0fe9216e42d84c49bd7004c19884171bd3025c0584de58b3e168441b4ddf85a235926edc2d51ac937662d88d1e9baf05541834dd3802e004c05b4dcf9ce217426b4c1bd1a811be62a386f88df71bec4d04d619ac21c8a374c5b50aaa150c374861d059e35a2374c3e509b616d42a186e50dd219ac31a82471b9e11ea6e8c153013a0422555c5ad15561b926e7c0e90ccd37262ee8af29a3b12c41b08d1c9af702fc6bd49a187ca26826e3c5c10db536ee69a86089b6f363436d453b8b46209441c88350fa20f9426d85b50aaa14ea6d8c5e50b3a0abc2434daf8bca0bec6cc4c678aaa319a4a7c94f164136b66a08825105a20dc0af89629b57004c0c94d99890e36362bf85fc9b0f0f242bc4d85847a080a6c1c6c70bad1c7638e85d09aff0d84281454389b615542a14d7d82e211ba6b7c4830b0a178c3c94d698e4a181a6b2c68b1a5d358e0c5846e9ac31c0c71f4d5b8b3e168c4104d578bbe1c0471f4d4f8b5a155426d8a8d0a85352e3868d909a9316846a0411f82be047a6a2c447150535062a38d4097bf2ecc5ee84c117bd350626c85409a7316b43824d379c8e175a690c29714d5347e21c8704898f057c26349c38946270a000c20b0001272e22889ca85c70844171400980f600224e9c14b13a526c62a389b088f3123423c4b9f842239b2182c59f060926162508984954f127c5cf426b893a2a9a0bcc17904d50e7e1d6839e9a27151c2784649813a19224b0c08512c119de04186768ce30b043384d0f8bc6179408680170216019c1d48155008117562cf85d4875f14341d74a59844a2962672c2231a81326e5718c1f00ad31b61d283a307d230ee198841690bb0e941d18019067a21740e74c1f8022004c5f4c1cb00d20e8a5e8c5f7091212e42c682b309052e7e07f8484971b17e42fb8b6581fe120c2cd8d58955b17dc5564ae380c2018c0e5801907452b6e2c782b6955b11542654aab8e06174a553c0ff14e92a861258288953f115c2364a9d8df634aa54cc2ed00052a5e0c2854b122d2a5610e81aa8cb71b3c32d4a93802a003c0c9426b84d606a2548c16f03512a3638685d09517166c1464a89810a01624e7c16d139d2a1e24784970ebd2a0e4f88b2094ff1284209490d8b7616c42db890c94fb27c456a89f101aa2bca53ccd5903c61a0253bc49b14eb0fa42414a7389ca006a531c5ad14c50e7e195839e94e30c2c18482c11ab129be28880ee948f05dc6b74a05940a06cc5234a69860e1b7c18046018e5606143a0435b89460d6a1d7c58b0b0616442cb817b043a069a03ac3af06520dfc0148075086a10ec1a3860107a123c621a843b088223c2533c47315b5299624783e507ed298e69b86049267187c2eb44c79266131a530c27304d2167252fc4c90bf929661558d6494ab06342374a5387e61672526c58d0b360a42525c25b0bf929261698a3c948f06c463c453782da14da522c597082d0a960df82a494870b140844a4186f633ea51fc38519dd28f638e8e3e829b195c0a64a3b9d42007a01dc03b046128e607f824b057125ee247897a946f13642a384ec946b0ddc6724a339466307c08c8b6e9467046c0898b64945f169c45d4a2b8b5a1812514c2d31b1d289e5138ab91552045455b4a27944e2ab408c8ae2944f046c0898aaa944713dc1ab4a1d942a2c6a50cc4930989264e2a58992884f0f8c2134a17858e08fc1924a1586f60e046704a0f8aa2355a506c5510bf9282e1f183f6940f107c5f44a0598da06d464d4a01835e06c458a49fb97de2c040698c3493f32fdc0698c3a93ef2c8406a8ad493e7033456a49f193e2034c06c8b8c93e32eb40678be493df034c62649ed964630040678bd093d70c44394c6430e5127a62fe84a506a9279617382c10641278e24f85fc93c306cc0d88c7693bf06cc66449db8a56064a0a3c147029236124eccd830625275e2cb859b03012756125866785860ae2324c153018918ae25284108387004c00c8d2d082903be1e58368800f05dc0f48d6e8007172425740018546075c00180ef0002001c0e140038c92191c333862b1cda000c02349d388e603d20e1c2070385274619f859c939f083c0ce49cd86a200cc23749cb82c6272634585d6938f049c05d49c5938216724e1c2cb026e1bb404b810e93830f2419f83a2937f0e6c24249b98afa187429e49b7818a0a4248cc2c1123126d63a080a9103926ce2f282c10bf9156e2ad85c70911))) (q (q (ReplayFast.packedGroup 6 0x1ddc3b585430ee91af61cd85250cd714bc5e8454387ca168c26d85550b6a14f42a186e50e4219ac7228606855f11d42d2853b0b4602e41cd82c30f26122c1d283a700d2019c1e083c9002e14ac38782af09461afc0de8d410ec50abe2d2879309160b0c1cd83a5074e01a403383c10792005c38785250d7a23542d188dd11ca268415788de91cb151c2d18d4691bb0abc46b48d591aa237447284ab0b6a150c3908e3a8d7b1af446d4bd19a9e205c4088bd10d9a307a5e8c6b70c222f4223ac0b90df611d470585a71d920b0c3c984a3074a0e9c03480670792361c00b833f06621c3c35f81e308dd11d605c84750dd3123c40644758dd21bec29d80b907360e941e087390946132c2168815101a0f9442187010d7212c423a46e981721ba424788da8dd31bec05c83a5078223ac64d85a30bbe1c042eb842d09a11af664d85a30dd217a40de86350d7e11ec07486bd0575326e2a388e68a87136c1f285a30d721b8c75a847b1936150a71dc5550b6a181269fc3e510f91abe0c28d3e87ef38ec35783f69caf361c1d24e45859e091c15b46fb902e02e41cd86fb102938be247849311a51bee40785ad088a1bec40648fd891e124c47e4e0b8e3e0e9a6d7cdcf0749326e0de8c9a8f4715243d146e99a92239a29dc0b90a761ba264dc0e9048e356229dc2c1092e04446af839b074a0e9c034806707820f2400c8017067e1c3c0e581090e3e24646ac81a5048e163c28f8daf0a751ba63748547092e168c1cd89b90ade326c72b46bf82121afa374c0b90dd12f4629e8827134220ba5c6c71f1b9e0ea2374c39b02220e940348067074e005c37484970b460e6c3888611102e204429e8e2e8dd304242d18d4f1b62205c40685210586204c37481bd0d7f1afc15d40b9901602e472c8e0b1c8921762fb8b8d10ba0f245e84e458bee17c472f855b0a9a0e6c40a88110e72214c5c68701037a3912571c54f0bf212e456d83c90ac62b8c0354e5f8bca17044cb8dc709120e8c4e0833d09060ac42ce4e0b817239641cd84970ab6168c2a685450bbe1c044298e0a9cbb06147014e598172153c72c8e5d0a9a0e6c39c84971b5d39762a688109cb712b43024e598bee04e45c64e57902e15544094e538a9e1e0a726c361087a174438386170a051f4e69787d29c8f11144174e458dc61be26bfc4db0aaa35fa71cc5cb051921f62d1887c9b3317946cc4a8d837a2a3437c4e27907e155441d4d459a8a1fea6eecddd0f212d962aa882e82ff170424440b9817205fc713896716ca202a4b3c71f12cd2d9605c817f1c721ce42f2849f058a2d946db885c9c7305fc05c8e389c77184c4d54e278582389a71cc55b073638e424b85a31c17205440885c11c16122271cc7b1092e168c2ef870110a7204c2d785d282ff214c0bf880b16ca38d624b873890a7214c4054e318aa615e270dc02f00b5385e3b4853d0ec92d9624f82c516c9274619e89d092cf373c1d147b18a8e1ec2429c5a302fe02e4429871f0746386c70b85fb08fe0aec2958521059e1e3c41f89671075386e6d885a3073615f430e85210a5a205c29e8d390892201270bc5a71366373a38fc01900261c7a6e7c06900c6359229ec4db0aaa14f26d8c5490f05214e429839b0b46205c40a852508f936be6a78dae90a7353c429839b1b5f168c40b847d0ade326e3308527183f26c43fe48538b4638d441c417f82fe202a09cc853183e326c09c4d99858a03fc24185850bf905fe05c817f1936307c429848b092e04e439c4d6f8582092c17282b88f6315243d84139858a03fc09c4d65848a361a5f4c3c1099d05fe05c885302fe386a429c015002e2fa20bfcc1f02fe006438fc33f066229520bfc01b02fe05c417cc46f0a5a0d5205cc0b909160b0c2f28d6f10a636646d782f90e3e276e465875d092a2322465c493092e1d82429cd6f0bca0b0c05c848b0d360e6c4298db11aca233c44a875d0586179c24a88c911a238c42c385a7056e232c16784d913b638fa6b2c5e50586122c34d85e70926125c3b087690ece1d4471885ad0b0e169c15b8763059e136470b89db8e021c2c37186430a7a0c442a9822f0af207ec0ff83dd0d2d214e6b780b9073606f42f282c309161a6c42988cf0eba125446488d11c62169c4658aab0df1214e2f282c309161a6c24984970ec21da43b38e310b5a169c3b186f90dca1c0c70b40b9858617946b780b910a61a6c23f82bb1ab209441258d651b9e371c1d180130016276c0fd4dcf9b9e36c41844d6580be019c1d1801300aa276c10048539016179416180b91ade373c4298adb05f61c7c6b287388e3f126c6db871e9acb214c05c82c31c4e1fb41618adb059e388c40a880f02be11146b287c88fa736443e94e378782132a429c8531c62169c2d18815102e353c71ac4331a71353e2a3881090a7203c16180b91ade36c44298d4f0e69373e030806904720e8c0ff801300a936c611f8d8703f607fc1d1802f0032015403080850e1e396c2b24d4f8e8a11143a385ad0ba21bfc69a8d4f0e620b543044d4f8586092c15b82cf0c11214e42987ec9a8b15543fb4853902a111440b85ad10a6057c31b84ad09891d262a3876288fb204440982af8aaa26e205ccd6f0586386c2d38e311a9e0abc713879308fa11fc40588150ab6388c0d680b9052e156c3a487610eca066c222852d08ba) (ReplayFast.packedGroup 6 0x3ec52389b6855f16bc4b8411f8a9e1e4a081c0b90206047c250845709960f0476483a307d20cc4489411f820611f41d285250a5e14ac6e3839b1022151c40b811f101a12ac157881288fb040c05c85a9093a397c05c849d04d6040c1f484831bd616a41d185030a4a151423e411f91be047c458447d8172040c135852b073621a427288170b4211f2281c9b30f26373a272c839105a20d425682ae8207040c40a447991b21234470433f8b9613942ce433d810615e2081c10301720e941e083c908f21b6c25c858f0b560b3c17388e5074e0cc419e8013002e00641d2833f0a8e140c2528df7085a25c444b89cb101d140e2a380670b3e0e6c39e81090dca18c44d0433f8b5217941cd833f094a0b142fe854d105a208c41289630fe90cfe198833f002e019c1cd873d021211ec2a782bd1b0e06f40f1846f1b5911ee2cf8db11c9111e608183a7067e0cf4009801700320e941e483c100d2357c05c839b0a060b04387877512ce353c0e589190a7612946fb842d08f211ec35e885b0b3e29f46fd447b905620cc23d8de488f320b441288390fa212ac2ea82af0e0611e441a453b874a01a41d3801907920f043ba81cb12321c3c6a782c1067e005c0338d5f07361cf40848d790a760b3c2a088dd0eee20bc41384ab1c01150641c87771069140e08183a5078202e44728103074e0cc419f833d002600641d283c900ce01a46af80b90736140c3638541094a37dc216870d0b5a1af42a1871710b7149c23247178b5a1fdc41788270956058c42d4543951a150a386c7fb129226e22a0c4d90a8e0b0c1d38017074a019c034859f07361cf42a046c782060e9c198833d002600641d283c901721c3438b84a51bee10b440b86c70a4220343f6880f102612ac0b18c668d8f20943fa882d0956058c26286c71c7d039e02180e68e2f040c1d283a7002e140c161806700d21afc1d38331067e0e941e483c11022153c23781e30af11c361cd85e70916252441184110b5a148453e853d0e1a1c5a281c103074e0cc419f833d0026005c00c83a50792019c0348d5f017216a41cd8db10e3e072c49585430a0612946fb842d0ade1fec4dcc82b1066258e0b189628a07019c03180690a05150e00c85a9091621a44a48411058a10b435e854314f924ae2f28823104a20e441689b90956092c49582af10692a0e52382b694fb20bc24688269373167c41288390fea20b43e884ab0b5a0b54312453b9342163c28f853b148e08a415d49a19ab2359c15c4823904a1234416473d8e7a1cfc24888228e7b123424a873c92cf12844d48c3a88f314ec2c784789293238c24688da91cb128426748979132123444b46e59ad20af22a0c6bf037a1502318c5fb082210b44b845038d7e17e46b241038206205208fc5b709b2155429e83610dca198c2814103823e040c05c85a9093a394c4d94103817212742d489b30a9a040c318881091bb1e44318c59f1cb9156669e85d0820702e41f4849d0906040c13585a9136621a42a6863111ba10b440884d90ab2153c2a288170f0616b42e887010d9e061427648dd893a0fa4208887b06621e8e01a83568cc32aac29e463187b62ab22acc2e715c5047e05c849d0ab2047a307c54d12cd15be2cf8d388ab315344b3854d1be1047e40a811f01720fa424e8e2904d6239443441218a8e1e8a08fc11f017209ac39c411f91ba02e413583e9093a120c714829f0f62167c074839b11ca15bc2f487030cc218c440787ed0242047c40880a713723524209841718da084c21683430756364469c8d130ab2183c76148e597d20e8c00c8013187523762a780b9093a37c246ac767092a23822dcc2d51a5e376c37f84bb1a6a16e2434c80f092a1ce2429c49d07d21aee01b8033082d11e625586bb0e4611e43e9cd8f01d221a238fc54d0e3d1dde2aa853d1b7a255a23ac47503951c3e2a683a5074e0f041e4870f0e3d1dd62a7870e8c3f187c2e9476b8a8e25244d546bd8a8e352c29e447b8e021ae469540b98172202a157c53d1b7a38ea05cc2af0eea02e435e877708f6169c2a6876b05861e4c1d283a70946019c36d8d87002e0cfc198858f021229e4237477781721dda1fbc34507ed11ee05c86bd1d920abc1d283a700d2006400b885303961ec436d858f1c46156c1cd86e911aa17dc2fc84cb1ab210b407485a30bd2177c31a870108f61f4c41448d58db6163c03385e511aa0b142518db691ab04246ac85fb099d214e15780b9074a0e9c36d857f0b1e1af400b80670736153c3c9848b0946042470782bc8ed715345c646bd8d7a0abc05c876b0eef371c1d2476b855e1dac3bac0b905ce37bc25c476b855e388c05c83a5074e019c00b80130a5a032c14b845d016e1d8e53e8a828d7b0abc2ad80b9074a0f2436d8dc70972163c2bf85ab05ce1af237dc12b04011af61d3801300320e940348e2f0b460e6c6a786bd039617a431a8dcf0bf23564074847b10191af61cd854f05861e4c25381930d7a1bec37286f9037a08040958d588df71c0c42988148d7b20b441b8825088a2a72335cd5113550abe05c82af074a0f042fb84cf01720abc37d85250a9a0e6c33545439c220c2415b858f0a77069428f447589c235f2157c4750a7602e41cd82af1c161af47648daf058226a41d283a70f6201a400c8525039618042a184d909da1b343088e168a87)) (q (ReplayFast.packedGroup 6 0x16841628139091e17a440b41398aae181409c86fd105518162ab880b08fa18d42d085470c0a123c45046058f0e18943e6447d8b920bdc23e45578c0a2054281859b10c614bc16284a30bca1a6c2a2824b048e136440586e90aae0f946a045578dd216843e686b50aad1816363860501fe1ec440685a1058a205c37c880a8c0b140c16284a30d1110a62db84290c091be624785e88d4b0f4c35246c78c6a1b1c37c88d9091e233a37cc2fb0a06170433842fb858a0bec07b82b88d8f1ec436385c10f6a17042e385a111d215f43098a968d8f205416286350b4a317407b86710a051ad61a288ae8ce3128c3b784888c6b140c2518aa710ba36622f4c4b10bd117562cf8dd88a07140c389453b87ce3ad2281c5d50a76140c12587890f9e18962d986ae8b73023473a453b8c6a1754281824b0b72225c29d45b98f0e10e42dc453b8c6a1754281824b0c4a34f4489853a8c6b1a0428144e389c629ca2f4c3e70bd237b431a82cf0d8e11da318c4b10c61140e28184410ce1140e33885030f1216c44d046718a0623f2214c6b50851140e2ea84510a0518c638086ff0d7234d43e984768a0718c428185d50df2151c24685a10ce234e43c846718b6219c237cc5d50df21bf62d689a08df318c428185d50df235bc07488ec8df318c428185d50b621be433887d48df317542d886310a0612a437e86718df219c237ecde507ce23ca357c4d90a8e1aba37cc0e90df918c6318862512251ab62d6871c8c63140c2ea863104a6151c2d086ad0a8e12342d087168d5b123469c46318a0614ec2ea45b98ef612a41f388f31a5d14ee2a3848d15c5140e28185d50c4a14ec2d484a504d6251449585b9112e20ac2d08dfa8b731e1c16282e70c620adc3e681bd1a5e1c0436786e30a7e154c25785c7152e209a29dc503101a0b1407f8d5901fe127c4318585128a06f4372849f0b71140e2ea85a10c4a140c2ff853b04d61e1c495854b112e2aaa29dc5030bfe17542d086250a761e1c4958a8d0a962aaa29dc5ff058a03fc24f82b9059e1be43c2853b0d591be616280ff1ab206f424f854b0dca16e62d0857d0c3a26fc37c45038b72140c1358e23105516e663385d50b42189440c826b0f0e24ac3f887cd0a9616e240cc5d50c4a351c40c8e2f0f0e34f64958d3c9a8f03fc24f8d4698cf140c2ea862504d61e1c49588971a7925162a289b28b7316e44a248ed8872319a281c503102d1a062cd8862827303fc16281391ab1140e28188ed1a96140c340881d0926167c3d887149a97140c3408625106d34f62a585a1128a1f32326c64d0c4d25fe4bf85d69343151c0c289a08a07140c40748fd8c4a20c2281c6810f62140c2ea85b1088a124c47e4ae38b4222822eac6251029140e31288210a8e140c7118a8d0ba9140e2a382c501fe140c37285d58b4217524d0c5d112ff34f44bf48fd8b421c12479cd730d661bfa2abc5bf0aad23b6340882c8de723f44794625901e1a0431288108d6f124c24688ec8d132b8c4d046258d021a2435b82c50f62189440646b782062a9a344c689102d1896255848d0b4213642db83e70c4a1adc37982cf01d2091c15c4d49814e03825fcc0cf17f11e962aa87a48a7f136429f4d478172121209cc49f01fe04e424246ad8d5a1e42546c4931519248e0cd85048d13248c34487138d022042344c7130d11326e05f80e48e2717942d282c5091617f42468c9b10191a2634087b10fda16842ef868902c61c4c4cb4d4190fa34fe1a287fc87ef110c1fb4c5d8bca26846ac801518b934ae19d836e98bb00641f9817c981b16847014bdb97b630340668c5c95c7004400a8ae29a3f04d409b8d13805a02da2abc3e30aad326e24f80ff10ba1212633c5b10df91a0629586809877019c1ef4c1f844e12e25f4c0a1018d2f4606684c488d711ac3304b8d8022005405b4ae3816e04d2556c3e7095235ca3e5c01500320fca2eac5d50f951b96249880a8d031a0424f86e4955734e44154a9d8aa612224bac7ad1a7118c616286308e0738bc54e4681902a1c0c340880f11e2225c6ad8db1114325143e446318a0603dc07d86308d03388c38188f11556203c6ad86e91b62092c2f486330c6a20346d882c507ca25d469f83f901d20d0c05388a10d0211bc2fb813492eb25d440b4aab8e06202a48cc01100320d52318c919148e17243184a9d91922a3624688c68f5b15243d6497587ca25d2541c5490f5d22e6479844d117122862cc84e11341223e44788a094ab08cc18849eb900e20c42218820911f113444749b99182242c48383610aaa346a4dbc251056d26265ff8b2101a6312a4b3cd01198214e467c4963818a0a1a4a4c0190026137c52a492b887220a2491c5c11045244e220843b10612386232841091bf12b4254882a91bb12a440648bb8b3e34da44bc48d1019216e12882b884a70b1428180fb058a140c42d80f701890946128825300351c4671288228d6f1c4435b8e6a90b7092c17b85c915060a42411c2e7090d1ede19883a28eef15243db4717895226240b1889e8e1b136c2aa892312ad1c0e25286e5858a169c2f288ba8d8f03a415c46bd93d6181a318c2e5049626da235ce3f1aae1bfc69a846b1c7517562d98d1e8a8712b421c8a628a8305cc0c6447d858a11f229dc0a70269140e12582f70571139612582f7056d11f615c82b701ee) (ReplayFast.packedGroup 6 0x15344158465094a104445cc5930bf922861f488e0905701342528159025a119420c47cd896212b447d404d809a17942a685a7058a1a04478804d02b219e42a685210f9a11bc2cc84df09c2014400d80fb057a079c45047cd809a19e42f2854d0b4e0b14340852108ba1f32413c305147a040c553882716c91f363e6829d10511f360f881ed024a0af4125829715221ee65908ccd036632a233cc5e50a9a169c16286810a05013633c804c8e2715543dc46798946118c266430f84220c3a330c2d315c50aa611481a6809b23c44a488b90a420aa402645b9961a2f1406c8c3e861f0a8c2dc42af9c7e1c2c3218a54855300bc0c6816f1cf2015c031808312361eac1d1845d102e0abc45b82a919b232dc0d98b3a855f0c3c15486791a0d0aa63018a2a809b056429088b90e2625242a6846f09c2205c2cb849f119e1c74241804d07360e8c07c8069048a0c1c154845d055e12b454188a90cc2229a157c29d0f990aa615780e9116e228c44582a88fe712b43f9467988ba0c3c1698679095a20aa3e1c4ad0f351efe3df87c28e271c4c01788b90a4215344accdd500ae22fe04189128e271fb429088b91292300445f854d02b2148423784e10e26300245fc22f010615b4122821f11e201a41b4845d12b226e425688be92b338fc451870b0c8638cc4ac8d068e271c4c2bc808507be01a40d3829d0f4d1c4e2a988f10e26228c4ac8d9e980322e435bc7cf0d6e1ddc45d883e97c30b4c1894ae394aa1e3a4a4c8b902b215344a44aab9672335c0d98cb4949315246ab491f97c22cec0678c14861f318c682830f19ad22fe43882d31a0922e60ac85210a9a169c16588bf1172128c34085910bc611bc1d381ed0f8208c400f8539012122e6478891f09ea247c27082cb0a9a22e40fd83af137d22e602782cb03ce074411388b8923f23c42a6815908de062445f80510a42292448f4a8d99be33fc3018d009493233c1f8801a923f07b41d38815102e1fb44518959060a154c52448cf893e120c07e801a917f0b2c2a685a711fa23c42d3854d02b2148426f846f03da07c446782cb117e247a539cc6519b20c3c1824a4988ba0a744b348cf809e233c40a845d102e1fb44518959060a154c2bc83df00d2019c1838a2b9a0614e4661495985a612b4436491f902e1fb440a88f1114623d646f880e919f127c72b482789561554413482b90560c1215dc4ab0fbd05662a685a702b2179416286e10a4205642f2854d0b4e0b14340850302b215342d382c509f60aec2bb81fb11430a744b687a6857700c41aa832f003221fc2f282c50d02233c2bc823912b223d40d3812b057a0aec125891f052e04f423388f1198232a46788d0119f233ec59082131141233e01883550032179416286811256233a0acc52102b127be2e589e190ba1672441c2d31b3d19e6256888285531f9c1698a550cf20aa23d3c7a715f62784635486187d21c72379c44d10c11ade35b86f293d30a344a2c0a10b39246e030805f060d244e3d58578911706fc3f347bf837e222a0acc03102b2246c3df461f85a6187a3d2c7a514c5217612689448f83244c2fe47bf82b21eec2a689e90af11eee0188dd48f4b1e9452487b58aaa1e72157c2af0f6a1e9445185550f7d1ed653187b4855f1eec3e187c10eee217415749e982b200c43d58056937f117446247ab80c2018c2b2426b84d627aa3d3c7a70f55056627d8158928b093c00d492b8456069a489cd970081241e46f880082b30b2c2a685a702b221fc19884a5117e0e9a47ec681053a096a0acc159094a0b2c2a685a7053a292a479c4a507d21204092887a91db2c8c4f78c0082b300c40ac82cb0a9a169c1aa801911da23d40fd88f303a21a04112804091eb08e40d3803b0bf923ce018835500320b2c0fd81d100ca119c6b688f1018a0a744c448ed80620d5400c804f0596128c45c823911d3069c467c46711e2231614e88c3995232140d88b20917307ec2bc86c103a122de6a286350ff1228e5318a3d05a621ba450c501001122461ef8578911f1c043558a0a90bb124c46847a7836a06bc581471781f2120a0acc2cb0a9a1c5c2a685a7044e05640e88067079200643d3804113d11f4e2528d2d003602b420947cf8fa61f3c45c4829979e312c06c8b208e2720c441484ab0e2520ae16987e09033166c14447f18fe2224c451844311511fc64478449088a22423e9c8c511ea110c48547cf8892111446147cd99be33341878c4a8f5732644f08b0e816f00d405b40998132026c2ce4787821e04c238ec49f08e11c5e2b681fa8e27205c31a88148dfb17342ce46f98336241a363c04f13851ad61f884828d130a744b14681894617f231acd61145514ee02781fe88fb0b2c027823d03fd0bee1f783a2848f10d4123426b886610f43d54247887e22da09cc2fb048e18d409c826b0b6216842e8870109b214ec40642fb827218d417d88170b5a26843c142fb8b52140c13582c50946179417d847d0d02140c22a84a30b621dac3448343014e105c2c686708d1316c42e887090c421bfc359876b101a1f243fe83e7017e10ac1bb80e28c6b18d409c85a90a06179425182c50d0307dc26546358272140c22b88148c4b0a741434605894613322abcc75191a14e46494139901604e412585570d02151c2d086e9114117a605f8bfe82731e0c302880b0a8e))))) (q (q (q (ReplayFast.packedGroup 6 0x4be40b82d7000a140c0ce85d70e16190c290812f047600ac2a68111029a12fc451848508ba049c18885531b3e0b4c3e181431cc612ec43643119146175c38586430af229cc28d860306260c445e98cd117020514012807d041a257c3138048897f001425f85530fe6298a25fc2d7000a140c0ce823b090a04bc2a68579000a140c25f851b92361b046eb414d85ae00142818521025e08ec2a685a70f82146c451845d029912fe22e84be829b29cc301814c8a37169c2a680050a420b5c11d87c108ba12fc1678d451b3d12fe14e8a8c8623348c3018d0285af04bc157c54d1b0e18620a6cd9f055e37720a1c5ad0b3e1524382412f8cfe001428180910c32148425f851b045e00ac2eb870b0c860c4418a88170286228c16b860308ba0db45c28d27025e01c4260814c81fb03f435a46c38436073235bc5fd1cca04da33fc0050a42227c3f988b68c331c7c1d1409180d202420cec7030a420672135c05f1875067635b819d0fd908ee252823b000a128c24f848b0a421adc3f688f1033b356c0ce82d310e2228c301826a8b7308cc0dd455780ca371228dc0870d8512fe3d586ca8477128c281409180c60912002c02b0a9a169c164800509461a0409b813b097e387c756400585920c34015854d0b4e08ec25289b30bfa146c0e9823f029e372c0ff818900820744727839b040a02440db8093000a0ef470c803f807e186a28dc54d094a12fa00fcdbf1b42075c00f44bf8b4e0b242fe85911366155c25f846e84770b242a685a7047620aa25fc2c9026e04ec4ac867e84d712fc28d423b84760b24015854d04d6186411f81890b7207fa30cc8f10c311bae4a788b28cf3018403488908cef0554087461984760b7449b823b05ba09ac24f802b0262043c0a9846702550b7600a86f484d70b24281823f142e0c84172829884770b24015854d0b4e053c16e89b30bfa119c1ea8261064e09ac0ee81db036e007c11d81cc8aaf04dc09d8959012e387c01a80410a6f0cc400d451b9506355a25fca6309561eb46ab436386c62194224887486c7111437942f9874e137c198846e833b356c0ce8a831a7220c20cecd5b033a205216ec8f1102e153401582c9029e122c6ad87b51029067651e84ab12e9065e008801905f104ae0958bb3158a034c5c9414f847e080a095c04d15ba03645f3404d819a033c57c402b809a00ac0958a170cf104be1db851a8257013401585a70a9a26cc0958d6f0531049614c8a1680570134164854d0b4e00ac25285fd0b22178c092846f00621c3c020812f032e0c9c25282c9063606dc46f81fb0f7e08944ac8e2d026a053c20686190ad6134a097c04d0b4e1534164802b094a17f42f181250e1e01342d3854d059212942fe80410b2211bc018812f032f285c33b8056825f01342d3854d059212942fe80410b2211bc1a683270a420c3418d81b71c0e237c0e9804f03f61efc29b896d12b238b41ae814f06d6082425f861a824b01342d3854d059200ac25285fd06c604bc09286770aad049602685a70a9a0b2425285fd060612dc73c801f0b260c34088831b1bc606dc1ae8e131c0e05b416e8125032e0a640a7825705d218640b286530c9e387432b819d07563a522abc02f142e015a1b1c04d0b4e1534164802b094a17f412d812f06c604d4232819713790d8e2c984a5024a0b7627d8416825f169c2a682c9094a17f42f1870f008100ae02682c90a9a00ac29082dd093e128c097812b06c600c41aa80190f7e15343dd88bf0dd50d8e245854d0a42356c23784df09c21efc1b18325075e11742ab88c28f7f08fc336c1fb0b7337841904363874e122c0e7836311e20c6c0e783a70b3219b42bc808507be01a40338a7104e211742dc88fb123d19b618d82cf12561174336894911c519b62a98d9f11b10d8e6ad83210ada0ebc1b185578f9e09ac52489ea86c7119c2ab866d1ab60d8c3bb8d370f7d0d8e6ad83630f6b36c469c47998f6a1e6425586348cdb2c340d88c9686c7222c3c742dd8a9a0b2418681110b4e17f42c8825b08de21fc020831b036e0c0c7038363026a03ac0cb813f05c2023c33684b702ca19446e682dd01e1237e6da8a3a8cdb25f4336436390fe01046b68dc280570134164830d0a9a169c0178e7906c6128c34084fb0606096c00f852100560494075813f053224dc00a818d03a608fc0db8321040e381c30c82e912d10d8e27d804d059215342d38363025e20ae2fe84670cdb23c41ea43638a42013416485a711be00ac2f68363047e285c19084f514c20a6229bc069045a0f7c3ba43638a9a20aa015ce79005e0b24186854d0b4e17f42f1836304b6007c150802b12ca06340e9823f0e1e06dc0208231040e378c195835d026a381c6e18235011614dc3364965859204d44acc019002a178c0878dc300ce23f64b2804091bf148402682c90a9a169c2c985fd093e20ac50b8e790a9a1484415823f06420b3c14c84671bc609c447e87cf11be238a4a4c7cf08ce237e46f8aaa91fb119c11f870f11fa27ac46ccaab0962236247ec467060a23c42dc88fb8a722f6a415c02f12b11b9e20b858d0b360fb4696816f02b30a343738288809b20ac02684a502b215342d388fd082e23ec2cb846e91fb04b447e48fb805e169c415804d094a056420b859303ea375426748e1894a2382467cd2d11c120ae2d38159009a) (q (ReplayFast.packedGroup 6 0x23656f80e9011a0e4c53340ab8942133c1ff800700e21b4c01284b7061a0d7c3248393015604fc15040ab80e219240038283004a011409786d3061a12dc1fa8aeb15ca2ba40a281650ca6193c31e895f0156192404580c71b72269c6b78ae70e660b6c3a3435f8942209a141c0d9000f12842678007027e05144648649174d001e03886d3008a04bc0038283003a0c3425b82a182ca19443148048850712842668ac708aa115c1ff8e55157e109455a8649156e29dc1c988cf0eb1001e022812f0da6128425b85a9000e192445b83ff0742232414188a315690a0e1d0801d00e20c340b286510c9e18a402381d30c920a84038835f118a195c1e9842505062f521e9c283171d0e8632483711caa2282003c3711caa01c4369830d094212dc2d48007027e0594328862907421d4c55f43a1861a01c436984b70b521284003813f02ca19441e9888114ee2b1c1d083bb15822366196866891030c3403886d3096e16a42508881000d233e2398ac0910304fc0b286510c521d4e00e80488507082c10a82111102225c1908bbd119e2f0a003c3711caa0a84038830d096e2adc5d2801d174e05141dd81650ca2193c3148657008e074c3a982831742001c10a8211063e2e645cd88cf85823392141c1570d2a0314138827f04f60a0c007801713d213cc1ab48c9828a05045ca48c582aa0dc446287b708e1231608581091366003c00b8a22917f11a408448b789421332440c57706451b4e25084cd11ca220420686d3023619241b88e55081a228445b8043156922de06988a3884a2b1a450cabf01a62e42369c1150236010c55b4007841608541088b9d17322e6c00386d2912f0c7436448919a1e03aa440c4a11102222e20684cc9103220453f84550ff9220625083ff0999209e22b84cc8f6f0f043db4771820e18be007862e854f0924153423b904e08ec55d4753970e034c55b462f802e0d5a306c60d0c5d1d2e3b881630ea5088e3a5819b0ee105de0bb8223034921fe41581ab014201940654877835601940644875878e0cdc1b743af875e25ac23741338a9e04ca438c49b090521b611581aa90cb38dc23843fb892e02a41fd48638b2e120a3d7cd2d082112ce25981668e4b17ec209461d85d60c8a276c6170e49136626c86130c3a1ebc2764861858e3ab2419c54f136520ae0bd81a8811b023409f80f0904f03640698b8a8fe7127453a47f185da0a623e7c0d317dd1a4e167848686931a4c1a446238b6e188c30447298e522f823e1c58d10c50ae616282b88f8303b473547bb894a35c23dacb030a022c6a131c24905a2098a3d7c53f030606f40fd47ad8aa21e96522846e8f37147449542e382920b8a29fc5470a7d1e662f08a2e8f0f151c4d540fd893e03f238cc49d12211c4e2f28958828f04fc0a343938726254a11ec2bb0a0508de11e823700d51c1624d84ce816700d46b680b28e070f9c07684768deb06f40fc46f386c233c21aac03506a91a2e34585d28ddb158438c46eb8ac612e233fc2f105de01aa262c15f092a1312330c203040208dc0e8461f809e361228dccff084a33c225fc2730b390e9e44b880e800301cc000436385a61f6211dc0d9019a2b4a097c2c90dd902e61e083de800b1484002402b87d20fb40874005825e0b2c002854d0b4e0a74015825b0d0100ae097802b059608ec1b184bf031202e40c584a5119d0d8e09782cb017200ac252834d0a9a169c27d8201040617f44b685e3074e00ea11dc0b9094a19fa05cc521000a0a7409782cb0a9a169c05c8a4a825304ec09b8097126d02e6002829d025e0b2c015854d093e128c05c823b0312146c0f18129045e119c2b689670fe21f3c4f583630b5a187a094c3a7074a005c49b812884770b2c2a686608253019c3c340b98946119c002829d025e0b2c015854d017207fc4b6812913d61ee2094c467053a1ee407dc433047502e609780fb017200142518467053a078c2b688f112cd03ee381812f0946119c002829d059600ac2a68201040611bc4b685770b321bd407d89eb0dd503ee38282cf057204a407d86f28e0b128c4134703825e0014015854d09f635b405b829d059608044b68d6d0de604c237ac4670f9e2312379c0f70566258c49382d68dd3093c08746cb80ce1ad61d280408cff04bc2a68e088cc30c440cbc4e1032d189e00d80fb10b5146e0ff81d100c201a41138890897f1534100820308de08e427081d086230804101823903a108ee22888c883bf06fc0ef412f862204bc216823b09990e1e374880a862304bc188883f087220ca188c503000a0c44220812e85af27c457989f3157904be097881684c3010c1c3412f825e205200fc1b7003e0982097c12f000a16b42e8870b0c86169c2a682bb0fb61e0c16b87ec857717941628680825f04bc40b414d869a0fac20b412f8a42140c002812f0ff21f9c16986610d0e34d441d8e2712ad04be15d8503025e001411d88a102990aee2818005062204bc00284bf10c2140c0a6c7ed029a210c385864311460b5c2cf82bb150621dc2358880829b1e940a682d31b3e1c4c25587ae897f00142a683279b9e1eda188c7f910621f9c1698ae31b761a1a16bc2d314a904be0978814832f15340cb41d5812215e20cec19d197a2dec0ed8c7a833b06740ea81dd16f106765ba81d718e905363cc879a828706dc02088df064d) (ReplayFast.packedGroup 6 0x9d40294021813a081459f400982d2027459f80a1013e003400b895d12b600245a88d5306e20e3c1c88b5515522d5c5a0813f06de2d62004c13d02d201ac036816d169a00845a2809d167e0034045801700ba2d6c2808965077a2d240438aa916822d5409f8b4b02ce0024368864716a60a7c07a820f88d20ea202ec017013a027c0508169027a01ac4ae895b0a12083c0368b3f001a2d640a5863b00ba23641d18b5282d305b45a68021168a027404f8063034a05a44b28b4916961b4418d82bd048908160a58b58834b01ec5aa8365155105a60b68b4d02d22d2c138850e82d305a400a810303a105a604e8b3f001a0eac0b38647011600545ac8b5302d2274a0b6c09d167e027c0458015059e05b41028647042e0f240d28b58842f027459f8017013e081432382cf011600545ac83a3034b2d4c4e982a30349083e5ac83bb12462d42102c017013e02840b6809d167e0524006820502ce2d644ae895b07620eec5a8851912d603ba102c13d00da01ec03583c516a905b604e82cf013e005409e8b5b02da01b403d806b16aa0f045a98539034b06945a3416d96b605b404e8b3f001a05240108b45039618ec02e8e3d0cb2005c5ac82050a022d4443a836b12ce2d4c1c58b5508e60e7c5a74205859e00845a2809f013a005409e81a5168e3a7c4e741cb877a0ee44ba416d827a05b42e580c882db2d6c04e8b3f02920b3c0108b450142027c007801512ba256c2ce84dd034a2d1c15f816d0546072c5cf81d303222d0c0c28b59095e180c44341cb801a022c3328dfd0c8e39dc07a83bd077211a45a88d5f16a506960e88667039500864b4802082d30a7c0e84053827a0322010c015034900360068205002a0694006802116b6086425a4021801a081400a8052801b081400a813d168a08241078b49168e003400581ca801b2d141078b47040a00540e8821716b60f245a983cb16a20cb45ac820f168e08245a48215169a022c00b800f053e094415982ab167e274c3228a79168605a4006802115510dbe25e842d076201ec09e895d12b6195c35183ad12860cdc1e38d5f06de1074064850b001e0fc44f7441d827a10740628b3c92cf0e3c35043d1827a03121d6c07b16a60eb41e8428f844238aa09ecaa9027a2d6c1478b45036625f203dc07b15510d9603c83648c1705f40e84517871a0f0a25ac967169911fe28b81a6851f2aa41c48b3d00ca04f45ad8b4b051e09d46d343899552034c5a043658aee2d22147cb43036a25f209ec13d16ae037c5a0413d968201940698b3d169604f44c18b44827b019c4d580d3167a2d2c2ee838916a201dc09e8157169a08640a981670c1637d46f98b590c060a3c25a8371072a11fc1b244b596b22cfc09e806708ca118c25b8a77096a11cc1d28b5287130e441c4836708ca118c19c84ff8942105a147c4ff0a020a3c5a849ab877e2d624c1c2751305261e2bb8b549307069400a80c692fb15b45a44945813e25124bacb5310ea2d424b5c38f16a924be199892e88ff0ca45a74227844e0f241d183a5003211fc0e8811f039525a613a8b4a92cf09bc5a5496583662aa2287c13d01911426287850891131b6c035485990b22cac1bd8d0c90b30dcc1bb8b3485430a844c346518ca2222416888589083194416a82d31081258e6258af301ae2f9206ec0d701ba037c5c4479b8e5602a43c24717893e1c5a28ec3cb0f36147400c836e92a7169411f829d12a523264648a9a92a7254c4afc5f312b315dc2674953906229ac2d285a908c1252606989e69257169469048ab885a17cc26588318b4a16a4418842f08722082418c5a5106222aa491c3cb06dd20c621988308147028c083491f817e1f1a48dc01100320d62466c49711990fe61f1843307f1244625188de91f7310c0698bfa91df260c5cb411996ce305c08c8ba888ef0f9c23b48e382322da21d0ca330741131e24a84c684ab006400b82548ab315643c348df8bc217f2467c2c3119e071c4db48cf8036041442d42018aa20d446b140838402020c02a48c58b4e2312464c37b151d20b603d807914ad1e2641681850f1123160f8818e915716a440d466b8a8e19aa345c5b30d15228e22888ee8b7b16f449148a1809e080a370c5a905961b8244bc5a911170a24146815713d20312440caff06fa322234ec0110d39217e2fb85f9026d211600c8011058a26da413c5a90bc612742fe48198936128c08447cf8bee17ec0ff47af894a1eba377c02f1ba911264d884490ab10b6e01a841085431bbc15082da8eb3025c04d84828ea7129420b46ef82360b6a369c11b02262d7a329c58d10311946455885f05b22112327c22703a1098e2de819b04c50f0e1e1836c8c7b19fc24346298c5204640898b6c8c532d8c08d8c1c87430e845a843d387262d121d0cbb1022a2e921c9cb99022a2eaa16dcb6b02262d82150c11918350a0e0c2883684771f440c2877a82cb27dc06f80d317fd033606680df0f9d033658080d5159902ae0d581a704ee05ea046c099016101c60b986ee800f12844458006804b0b2409b4007894213341ff8455000e01c43698045025e009425b830d019a0a0c1af84a10b52133c72a80ab15be0b8456c82d7028a0eec0b286510c9e37343148657008e023456487b705422b4416d8ad70416225c11d42db82aa0acc05242a18422075c56b831b0475))) (q (q (ReplayFast.packedGroup 6 0x5b402e48f7920a23da50cc3a9003207223b8c8790ee21fca506c3e9093a12061c4809709011a3e163868e803f00ec00f42f385e60bd4035481997fa034c58f471b80d6206438d42bf83f60afc0ff4915801e014448a42db85b6104a4fbc7b10bbd130e2d6848d0956130a4f9c4b1145127c624d84cc93df192414848b185d601aa3abc8b10ead22b621988ac89b3151c26c49eb82fa073a4f4c24b0a9e1ab4161867d0cce209c4b689d99ba20a423ddc5a90f7526960df853e91bf34b420948b1892222ba06bc757092a22c2066c0cd11be30d406b8be29007061440148df819a2bb2400c677090d1fc603d87f106491a2e220880685a30b440b189d90d1510e621c88008f2b249c09a436f8b2e166c1b7463985ce01ea2bac4af0b1e258a24cc5b107a10cf60c28a9704661b5c31c8d2885f7162c24442a790e20bec242426595120cf402c40f18592127c4d480f111be15d41ee83d90cfe26920a3c7950911045e2e4848705fe19c2078c5850afe1c5c338408f814a121203fc249054e0b4413281470626023c08b80f100fe12620efca3703be1b5a388c5af07a118b61a889cd082d089e411857f0b1a0b9c25c82c115b61c4424d822708e1076e01381db02d6011c3168b9e928b251406249d38942118a070c44101c1273e1648324868f0f8c1a349c199222ce40d88cb4926306bc49849b995e62c8c2608b1e936316a44d5c4a111bd21e624e8878930f2fe45e3498383622fc24bec2c5147125de20680b692d725ac64049758b8611b24b5c501190d132e25084ca92d306d458448ef92da2a82397c695132d0fe625284188617125c05483f8843716a404c84070d09046608c88ee823714e466541198232046c0898b5c83bf19040ef42138e5e0102106c489061506960d28cd5042632ea0d2c207041a3312087c1a50436043a025c141009519f616182b685c734b420b414982920b8c151867d1b9a03ca1f8c5e30b3a0fbe1f883ef003525963ae8767150e1c5215fc02f03250ac61ee857884ef09dc2ce421b84360afa051c1550562028a482c4b11209258e17382c1056d2576081879e92b706143c844bf90ba12fa4a1c157063e155a48ac1310276127c33b48c1888210ec460490d80ee01bc5b747bd8a8e15243de454b8a961e0a1b7c36f0a3d19ae2d0866a8b7b136c2de490b81aa2ad2481c1a712da08740fc484382da08a442148218e8a02a441042a785a20a9a47dc15f17c123e669a895690cb166420e42158bf617e4431846e842308541088c948c17270423845958b1e161c2ca859b0c150e261c484808f9b1f34481450f8b6a143a370c5b71cb5077e2a481de8c3f126c43245838592187a09cc4e9027100060a480008557160c370427f84fe0aaa00fcdcb003d04ce11f813291b3173c486414f8a9e053a3cfc49d0f3d22d604286f08dcf1284373446b8b3e11aa3dfc54f0f7d1c562d187148edf128c3b74627858a189a330c2c70cc10fde24983f691470bbc60f40d1894a37da026c0d10099050e2f28142829f0b1c0a742478882091a19fc24d067d1a960c7819302e21f3a342c0331b110e7e1db84c1073e1a943424887802e031c13e828506752166018833106ad0c6618c85fc90871634545415182a2180c702416982d221641be837906ea2ca20b4c16910860e0c1bf8b2c908734241c28b2682d305a468546e9943a33ba370c58b0b32164412844e3815e02b427146d1845206aa228c4511b06364a1dcc3b904051ab62a786e08d3f0b4434540e1817e038216cc0bf05b11a3e2a7823f0772053a311c19b03710b6616c82490c45111e0b1844714311a2e124897689a7128c26946698b3e355a332c5a7141917a622085e88cb305fc2b584d089ab16c426a858b153a3932322c54f1aa918ee1ec83dd0cfe15ac25c46318b522452306cdb112e105a60b48d148ab323ec58b4519989e300c0698b248a1f136c2aa85048a1711841ed84628a1310ec21a843f116912f62068d6a8977095419d44b5833602fc133441d85160a34114805c87cf30e45f980d316050f462cf8e48868f092475a402980520d1c3068048878f0b4c2b788430d5a1c2c25d864317c10ef616986088773063c0c9854f13fd0eb6289886c871311c4086436f86760d9a1b2c1dd03ae31a2196c7430152207a0fec1fd090d0aae0ab822906010a7e1c7869e851f0edc334408b858e022a084c09702110a26016868e84a30cec1b542458f9a242a115c22b048a2bc40d88c36848b06d40d78aee845730c457681b3185d0886168815b0d1503862eb80e10c421c2210dca43056d085e00b80130161081672388a2839712b447c41a584961ba20b6c58d0b360a2a0b4c85907022cba0b2c16512c5059e1f485ad10f6105c21683430ab104f62a8846e81eb0f9c318409d88ca104a02bc0570261022e2a78826810f16642c5828880a701f4029407b85920c82006cdd500262712004c009001901b6288894a80bb05ec0d34053841a37d2004c00907a10086043828e80130024006c38916790026004800d16b608ac5a2822112ca2d22006c0210142027c006895d12b6014c5a4805d00da01ec28a8b5080f70ef473b807b130d01b602e8021001a072c0d28e7680bb027459f800900a62d2410f8b4d04362d1c151802100d2022c00b8dcd01ea14e423483a916a5014e4b28b451696) (ReplayFast.packedGroup 6 0x4c415984ae876b281458281af162102262b580890dd9012e6668cf11896339c67c8ca916fe2ffc10483b50095215e54a807a84cf153c133475591761d541e845bf8d2a21822ddc5bf0b76215a457c71d02ee067230fc36d11410e2630f862f071121f66fc84ce909b119c478812a8217042c0aa8486896b25c454384b48ee70ccc529450589ae14123aac5af0b66213215bc87d0eaa058c3b941099ab20adc084475590fa1d5215bc2b702aa3562454cc0518160ddc570461f9d8a187c63647eb95e61fac62248a18b1a162c1a047cd8bc6278a0e5c1cb0f99020e04181fa90fb05740ad88a890b7178c48247eb86ee311a248c491092a234a3f2c5a11bfd1f6673488fe8397072c25489008f9b072c48447ad84b61672122c24509521f323d2c54d08dd050608d899a827f13ec29840eb827e05040758db305c1046608c8a268f3b27ec0d889f88c530e8451383770c5200243ce811517451e765d7837717610d6600b835889bb13745214797879612223c9c4a506a51d764b3851e87a71534270846e823304640d883d28ce719cc3ae4769887e23023b2c4a11aa91d766788a4116411c7638e8a01160206cc63d471d993a25a4637411d9602323c1bd8c8a819f033c0d98986819f2f040678bf68237046c0d9811c823732e408d8cce8dd31ba4583837916091ba61be8385195d1a7e5848cb106f632ca2bec6e90afa28d458f46738ce62c7c1bc8b1a8ce70df451f4623929605fa153c49b054d168e1b9866a8afb28541b98b188af710042ce43458b4615f4309834509d615ec43e46199b922be22f4c5e3093e199229cc7570b6217a429c8d7f09221da22f4ca450ec914e646d88af1afe235a283c88d1afe226a25ac85b0eb90f264668738811f288c2e4849b1c46122404783c907460a9c083c017020d10e630c82a70e3a163407c430b8f5a062c17142a58a9222ea14dccfb0aee3332133c00b114201aa131c5e7118d09262fd85f90f49088621e8438823b2c7459285391615039637283d08147028c2ce40e38b3e383203fc4410f92098c03f892b0442038c2d985d10e16190c383865f01ca056c731878281cb1cac39b82330086188c290874281c708843bf87eb0a92010c39a85b30ba21c2431080bf01c6039408e88ba84430a942e7829b0442173c23185e8844309242a685a70b66174437f867309421e4c47185b30ba21c24310815b04421f640218c9a849316cc2e886ff0ce61c04355830b0a9a169c2d984a10f261f5c12480bf04ce14843ef42a58b9e2592131c5cf00fe0a6c50685a70a9a0aec536852d0a4216cc2e886ff0ce61c1c30b865f0e0219ec25a826304660a943ec87e50086188a131c2630d3e1e72131c4db0336098c28383610f2d12d62d985d10dfe19cc3eb87f7049212d2536c5a704b60d6a506c07f0b9e14b44b2c46512c926de05780ad0f4126be54a81ab10da19e24d0c52d08c924ae296807e862b129418a47df83361fda18ac52d14cd04e60d98cc680ff20443f6813900fe151c070ca71117501fe2d985d10e021b3c3c38343146e151c2d480e1096e128403f811f0c0216cc2e8870b0c86056c18a85b30ba21c2431080bf036a039203fc5b30ba21c0436787870a8e0fd41a1870b0c861c2431086ff0ce619ec47188bb092201fc3ef8879017e056c6a440e18b9e0a6c39f8ddf01c218043c48829892a22ea070c73f017e03845f280a7018e249c34a8879013e199c62687df09521f8209cc7ed0b66174437f86731052268409c85d10e0e173c14d82cb0a9e24ac285825b06b6254c71884d89343173c23089658b9e0a6c2f448298b6617443f686ff0ce6173c14d8965105204e609c869f13421df2414c2cb0a9e20a24b2c7ed0b66174438086cf146e1c2c32186ff0ce6259409c87890d3e058c731877c92cb12942e7829b05961e5405f89af0d590c2e39a830b0fdd24ae4958a6d06b523de0c2877e9053096c31840578192249c720805f00ad17a62f48e4110511cfe0ad873e8ebf1784356448d891a1d7a471c7350d3e1cca19cc36b06721042051c58f0145026e203809a8f7f0b1c3df43f78a8e0fda3cace410f291cfe0b1873e919b124440647718a9e18c205dca0d0746019c05d87f28147166c05188708c3f019c3b843558b3a0ccc203835488ab1a5418f434b88aa1c641f4861f10020d2c1d148c7950e259442dc491118d1236246876090ab23343b2484f878a0832420c4ad11ed1b4e2d985af10a904061618017001e26dc42d81c5020201aa328c8410ca10f4e1e986d311c630620e5c4b1039521364278445109922562a685a71ae11b96372880e8ea31da424b88d0877f225424b875082a30efc0a84a719c6a202a31cc23f0c71182e24d860a947328e40fd460b8b16182a533c79900092006506887a8f5315243d440a38146121a07cc80101f207f21c4c49b0711182e2cb860b091129864918488843b25b410e4a57805e00cc09d456380ca251217ec2fd0ac6000a52ac4a31ae11c36125870c8137026c05b4a438b1616642c885970b4e107404a80c500ca055c5214a4b80c21bc210ec1a7043a07ea524c3170bf9291624888d6948713840d380869477056c3a54a398d2e07fa519c4a91211131625684c4945708740554a2989ce0262511c5c905fe121a50ec6931b01241624d85fc83230064009819082db)) (q (ReplayFast.packedGroup 6 0x35e06b80b282d702cc0b58117007505ae22680b38882081405985cf0a5a05ac121846500730fa424e887b00720b6c14d80b082d700ec01380b3030e15340b542058882175c38586430a8a00ec0c385c90bc202cc01385a70b9e14b417e826308ca152411a829d040a00e417c8cf90a6a33042ca81d112da138444542358fda08d43964263830e02cc2a2803b004e05ae2d385cf135605ac1a8834d116e0ffc2e485e10b4e2174279859c84c300b444642438b3e175c45d82430e0108d650e8a82830f110440b88d90ba21c2431b87070c2e14b4013823504c21644059854d004e00ec2e781870c6205ae14e816a84c3009c46c85d10e1218dc38386170a5a15342378187046b08d4283418781660d0c0c380270a5a169c250811f11b2174438386170c2a098440985551afe0d8c18241878076009c46c80b30a5a0abc0c385d10e0e185c13182c0830f162c2d385cf09420b944318649030d0b9646c85d10e0e185c13185390cd1098e13187a8858321a433442af816614b42a6846f004e23642e887070c2e0c9c6d886690f3e14e214dc1050fe5098e2a48d7f0f65090e248848c830f0a740c342058b920b0c17b88ef09c902ce40580b30076173c10288cb011f023c13142058866081405985510bae1c043558a0b068614b423787fd09aa204a059c5cf016623c446c80270166174c38486370fda205c11ac80f098a1ce2059c441016508566e886248167081446c8243058602cc01387ed0ba21bfc69a87db101a27cc40b40b3840a090c16188d9004e02cc10a80e914e21744380867b12e21fb43ed881705a621cc2998d9e8167081412182c30bf623642e8870b0c861c0433d8027053608d41df8751016621aa11ac343040a090c16185fb11b2174438586430e021aac33d80270fda233446880b3840a065c730822f099e14b445a80b312061bd411a429b91b20a6c1df88550ea2125c2aa88830e9d0a6e1a1888f0ba1090e10281970aa208742e780270a5a0a7423188c2846b21cc39d80e90231081611a89db1b62081211ac5cf0b7a1534013803b0b4e173c6d880870916215413185d710b6023c3808707059a1d44371861704961554287853d1b3e06641cd82cf096a12142c689ee840f01a46ca41cf940a0ed457e419d8b2e26dc3a941878b2e164443240278a5a009a01cc80110f61c6419880ba804f110401d8039030e009a01cc03901af173c00240398a42009c11f80270076061c013854d033a169c0e780870916096c18c8038810f36c445d4039804e00ec0ce8039039e08bc2e7808708ca367406b41cf8a9a169c18d831d104e1c3c02085fd091618342d687768073009c01c85770e09035e6788b2101ae0dec14d419d804e08fc013803b030e067446c89db0c19021e18f85f908de0ebc043419d8b9e009c2bb8242830f15b454c40278a42009a072c82f10f101ce2e58a47039a350c4f5806906dd009e2e7802701ca00ec03989a701c2154416382030f7e00441e98055116a244a0b5c7a514860922039c03b134e01ca06bc7a901ad01ce0138039055e1e7a01ccdb111b20f241e84027804e00ec2e789a70009009e01d8039004d01661728de0807303842d7402780760b042a685cf007200ec2338197039e009c17e81a70e39009e1868059016a13a40ce879b00122eec5e28bc7004e05ac1038073046a19bc32a818681c30b9443040398b9e03842a68661007611bc27082c100720b1c33640398cc200ec23784e10582073c05a8039001e016c31d40398cc200ec4d380b508de137c27080590072006a330c5cf0cc2038616480e08cc3153448c803b10520b1c0fd86650cc120a64cf80b3123200ec31d81cf05830b04332c2e5064118ee2e78463033a1e6c5e38ac5036a2eea2dec52d048d090e23184d081cb0b2418a403b8f9200ec2e780e505960c54121807f01ca16be0cb87be848700ec072807f0c721132072c03b00fe039416482428adf228c0e642438b9e0c52072c2430b6636c4072444d8b9e0992121c03b0b9e0384164807e827b36c43aa40e18a9a169c4888264807700ec40587c901c2148401d8197035201fc2e78db1047e04f2070c03b048603ec07042b18cd22022121c07f007629c421985b30ba21c0435587070c2e148422688130a9a16f42a98a0b068611bc2c584af0db619fc12182b0889b00ec53884330ade205a0b0c445105100ee296803b00fe173c099823f02ee04f614c87a6807700ec09e8db10a4211342d7886907a104f62cf803b1b62175c38088690bbd00ee29684a100fe169c31d82c70aa2199442d85930b220be4316813d0082020c6d48177044a1bc401d81608c7718ec25089588c77148431d85cf05320f4c0d487a68c77230431d4791990a2c840da8ccc8c7701fc2a685a7094226cc4cf863b1b62132c3db8801079219a4404879108a622ba31dc4a10c76133a460c07f0b9e0a6412d854d0b4e23043d3882b0b9a06ac43682ef097120be10b80ba889b2014226882e892312442ef48d38bf6080a466ca0b10d5035e06b88ba8dfb0ffc37e488d81063a9403081d08ccf276433346618cc21eae52581d084cb14b4002405980b21eac13244b58b5a11c425a47778eee22ea130c89b111a0d841304205840a22ea388c56b02d108163888204811315b404448c78b3a060469648c18b2e11bc1ff8e8e8567) (ReplayFast.packedGroup 6 0x1e9a1cac39512dd11fe2348ebe88cf1924612443187ce03643468bbe87e7366c16e83f2884f005c317887907510cfe2188426803f010400f8de304b50cbe075830283ff1ad42fe41c5838a07fa18ec4a30592053c52b868e85cb0edc353428f912a14c2054c73701521ffa06dc0db0e390126195828f0c9a0122162c0110db10a6e14d82c515ee0de457c42c586f60df462f429b98aa2bd41c28c5685071ba434f418d94ae063213cc2830f1d03b62f785ed0bc6179429588bd14ce1d6c0768890838f071c28141fd8e520ef208ec11d11020e141bc8afc83472abc55981af1561068631a88088037062c0c4801a815b23dc3fa40738e960a6c0ae88a680df17040fe8996800310bc2e58000806300dc01883108003110400083430bae1c043678786800301bc165854f000212942d488b9082d01be03781850f0501be27487b10002173c293806f068613c4309870705ca175a037c3f9085a25fa000c42f094a16a427481110b9e02b40d085ef05960b141648127025a063c14e852700e601bc57d8c7116e2308c61980d317da1a34354855718fa000463b406f8b5210bc2e7829d0a4e01cc27488f703461e240b189cb16d62bcc60d8c3d00de076a0d1c8f7085e13a40c785cf053a068c27e895b04f20c7434485570f4d0c76217827d0a26156428c860311d909e62d4834b0a1a15ec26641a3885e16a416786a902ca10b42008933045e068c2ce850d0695068e274818f085e09e43d341a18342101c2d4842f0b9e13a40d1829d04b602bc20684a50a4e07dc1ab832f0ce61ff20d1c0ad015e16a4249855f0aba0c720d0c42f094a13a42e781a30822164c0d080d70d5a063a0d0c4a508220fac2c980af0b520a741b781a10fa5068e29380af085e119c2e784e90802124c14e825b0b520cfc0c984a503ee13140d1847f09ab15f43fe44c58b52173c14e825b11c21a042b987a6892702bc06b818f060a064c271877503421d72233c5a9085e02bc056840109d2173c2af855d063a0a7420085a904b6119c29388e088cf1a042b489a8863b035c0c7831d060a1a3c47e804f1161073628181cc885f048c03f4429963a2c8c2398ae487c710bc256849307c61b8421487210e4e1aac31b8bd10ce90ed60f1818e83fb055c0fe412b8f9605ca06ec8410fb1036e23380db01ba06bc1da841f159d037657e841f1599036e50281b50366281a026c12b01ba131402680db1595131606e890b1571119e233841f17d6260c56944c3818e2fa4007801705e512d66288c5706ee2be2255c9d113890d6600783588603018402f8301132d125e03086c0892305a42ed825083bb2e0c64581dd19a512361bc8b1288cf0ed463c44518da221b431f444d92961222224c76908ca0adc625424f849e35da1b7c58d06dd0eee65183bb195507561e1836d129607521d7c55112da069c1d78061147110f62a884e1031211ba100c597040234b2219c21703850e6e2e485e10b4e13cc1cd43cf895a0f3a1e8c5c5153d0f3e2db8e3b09da35fa1dfc3e90bc616a4429854087370d441ff834d13c10d2e2e5834a805734ec015428b82b236946d1828b00ca03120b6c5c50b4a05b41434391928a139c062405983fe080c0b88058871317e4192436f8b2e166c44542f386ae1052080c2f3020103b6076886686c712c4381434b9c7202540ac4331838e2112193c06500ce159218fc3910a3d0c761828684863316246c6421d843a2a3a182c0191b55048e2e78305047e048c11a430589d20be60c780d685d71ccc24b87dc84c3245c47c86cc846b1f242d9819d811e060c2e98701032b1b3c51b416780660654058408f811e0672073c2610621023e0478547014721a42ea880e811f039c04782eb0a8e205c2f088170b92028c0b0c3c90931039e04780d70a8e19a439c87ed1c7e1c2431085ad07920fa40b3876b014e0d0c38c8985085a1ff40ad80e6811f023c39c880b101e151c0b0408f85d6173c11a82f9011e1d4217cc80b0a8e1c52051c5a907d2182c05142eb81ae01fa172c43d0d150b062f087ba855f17944f44151843205420b3c49d02cd0a6e1868a3a84c70b2c48a4107820e271210ec3771509025e09d80970ced035e06b89a7043a098a13fc2e710c1061e2d8818684c716c40c3819c84b3254452d81b51421089625083e9069620bc1c480e484431bdc42f40d781ae205a091c299139d035e06b819d024638fc38385ad058e153c11f8225044213642aa88130a4e202c22487fc844b04cc11f82c7043a01ec11282eb04ce0f644d442219c7e1c1c163854f047e022c26c85530aaa15e41e7880f101a204c26185270441048e091825901161ce4407880d09561142091c25910d238fc380864b0e72202c407814f008a048a12cc2c70a9e08fc09982350c62090e7288258846b38fc38086ab0e722654405412381520574091421d8b9e0492102ca8911c906760138810830f1abc3c1416b8ae61eea06bc8170f0616b401386af102102ce69f880a810f0b243e6403b859617a2013c5210a5a035c0b580b3004e173c01d85e10d5a23c42f086ad032e0b2c2a6821d137d00ee2a680b3010e00ec0ce846e807700ec05980d7010e05ac28182fd039a173c013829d06a20d3406b816b0166140c01d85c90bc2169c42e84650fa613cc0c083551c4209fc3b1408782d6173c47886e5010d)))) (q (q (q (ReplayFast.packedGroup 6 0x8e08380a4800f001c017852b0a5a27c40118462805f00bc01ec52b04c900be2a6800701fa169c42d82c900760aec24d870507b2045c21c4023800e1c144ae879f0f6e039200fce2300fe2794173856d0971001e00385210a5a1ff41b08812800f001c00f85770501007e00f852d0a4215341e18578803f14b40364007800e14ac29684e9003e13442668ec90ad615dc2518077004e13ec34880f9005e24340118453007a12d46858b831a3201240698c2d1ba23022011c02f115a342c68c8c571a36334c011832b028a0b941a4805281f32cbc22988ac80ef01dc1238b2e80ef010c459402f98a6037c688401f8a5a14ac23180078a4214ac296854d0b4e128426784cd078615ac2bb842d000e0e74318801f01f20a64017810f09fe01dc1f0858d017a192414e887d051e1d9410283a1023620ec3ad876d1a3a1de208dc8d90ba21bfc359842a821f13ec0e7407780ee13fa07cc01d13be2c6a017c01f0a421284267852d0786001c2bb852b0532068c0e7401f8a421284267852d0786001c1ce84cd0aee15ac764852b0b4e25b407c81a504ca007c200840d0512046c01781a304ea009c41d831f1666316440380d3115100be5be8ced188e33cc65f8cc919c20edc0a2893a803f14ac29084a101f209942a684cf0a5a0f0c003839d0c62133400f802f004e13ec548815b09fd00be250814d07860e742d3802f049213cc1a883ff05ae0e34142811a803f14ac29084a101f209942a684cf0a5a0f0c003839d0c6213342d3801f005e092427983ff04ed00be27d8da30d2213fc0328d3107421d9a00fc52b0942148407c8265004e13ec0b7830b0651001e25084cf0aee15ac76485210a5a0f0c295854d000e007c4b682130c6203e41328141053209bc017824909fe368c0b7869107da0194185810f045500be295852d02820a6429081a3005d050629084a1003e03e4266842d0a5a050446c85d10e0e185c40b87fd1afe204a0adc58d0b360fb414541418a561484250801f01f209942a684cf1d9215ac2bb82130c62001c266852d078620ec0b8814105ae09243248691054105060b8854d0b4e100408d84dd08de3694191880702b61faa08dc5cd105503e6267856b10fa12e42e486d0803f001c25084cd099e15dc2b58ec90a56153400f82990f4e03e4200811b136212e452c81408237148429584f50532169c13285cd09de1eb207cc52b053213fc5f482d681db00cc16b401f8a4214b4295801f005f009c41d8361100d007e076800f000e12842678ec90a4214b41e1852b0a9a169c27a818b006600bc316801f0b1a0dbc43e80f905460a7203bc077149903b607684f5000e128426785770ad63b24290852d078614ac2a685a70562096c373801d0c620dbc1a0885d112e172413280b105ba07ac08d42b1800e128429084cf0a5a0f0c295854d0b4e068c27f82e30b1a0fb40c4887d053a375413282a393660434115c22b056218a41b08742845720ec0b88629100d068e25084cf1d9214ac2a685a7053a269c1328eaf05120b7400f876481db001c25084cf0aee14ac2a683d308de1e8417185910b32162c3d380950c620a4403bc3170539001e25084cd099e15dc290852d078614ac27d8351081a009c41d80ed12c20a8c03b822b05320e6c132876702b6001c00480d903450a8e1a884a1099e148429683c30a5613ec013883b01da17bc2bb84cd07fe0d34279856b0b4e09dc1c6858f05460e7c37e86d109710e7e295839b063d0e362ce885d105509de14c817904ed0d2e13680c686530ca440b42b18eae1ea415840f98a5a15342d382bb000a2954098811701f10cde125866686530f246d88668863f155441f42b989be11ba151cccf190e06d459242818a5614b426889d3099d09ee2b5812c827304e458b4255836225aa116c95b1071086614b87a684230a0402e41e78d2a121a0edc15f0d2627220e4c19b003905c61b0875a82b70d840ad889281db28bc07683610739052659281b3199d04b63da8b2481431a3406280a1082904561c58d9c82231224116848681e7248c12a8d2a81870f7c25083528093045402440778a6215dc249401d803a30e2023c09512ed00a6322818e803b2c0c06c80df07ce2efc65480951956007401480c7018a19241a58067184a1a6443a836d194232941c68473073e329a014c01d01be32a406c8bbf07ce025403b8ca3008e309421880c3016a0fd42068ca1133a0ca4058802d16ee045401440c382ae0ae40888067184a32ac04a807712ee328401180c704ae194c38b80c31ba6344c5bb804907523292061c0230222055c64f806700ca3094655814500ee102c0798b77026e012416580c314323292079c11102ae327c032814500ee04b406184d902e21e9c0f38942808f19241f3401d81be32a465580d9177e0f9c04a8077143e28842cd858f0b3203cc5bb801d0292095c13d824b049a327c4bb8ca103b60eec2b184671956051403b8115193e007465580c30392193c0e98cad008e086473e41db812a287c5108649184a04540248ca5066e21d42108685063e31ac32781db1929052606c8bbf1c820f9a079c0d9177e0f9c03b84c51c82054c6128157193e01940168cab028a025412b824b049a02c408884d90187325410882a301860a8c07981490c8e12ca26cc1c903ce07b43d344c587ce027c062449389f6) (ReplayFast.packedGroup 6 0x375447981330af211e443680b10152121a0bac5210a9a075409f8027000e201c41d878f101e0d8421b81dc8267009c4038361039d042e295800708c902ee04e899081631ea424c88b2813b02242e385c90b82153429681d5052e01fc04e8a9102b9027641d88b306c2320458d81b1036a007454a8cc8811302241a783510bc2169c290852b09e604fc04e858d0b36208c113856f118e269c0d5409d8a560224058809d0bf610244d3829908aa1d8a04ec089000e14ac1a7809d016302241a785210a5604fc2a682c1000e17842d3840d044e0b140a081a70b921da414c88c28113153416085a7011212741f488791366120438f80ba811302c42b0823505e235d4176852b01120a644b94089846a0bb429080070a9a089c23a820d0a5604cc2f0822b0b4e0b040858799149202240ba423b87d609720bac73d0492386c23d8174811308d42a680b105e20b0419a8088846b121c115c54d0582001c05885210b561704296894b0e7a11ec403800713421c42106c9630b1e208a058c54d044e11d405882e70ae902c6003854d05f61e94295820d0912163416082dd016208aa106c2fb153214ac2a68007044e273411d82f1046a083211dc0070a9a273429584af046b1634115c9a10829089e17786ea844b063c047422188860d120cac183032a1c0469941f583ea375210fc7691311086e0c787a6843317742be42139b8e0f7a102c56b02fd080e50b81f98bba00220f7c009127d07ae2ee801c83d3115c0044029800e17842d484a10051071e711807e80ef01dc58a41c59a3e02d2010c2e7097200844f240bd853a02d415b80bc811b02d42d4808c8377001c40741ad85d20c8a0d0c2e9116105d6150876682d7047414181af03621c7424681ce82c727fc101415d852e04ee41d80fd8392212a079c5f7010617dc3d58310819f1aec0c940c98342201a05fc80f0e7e057439a40bd90422eb2057c255025902a6137867280b70cc42814057936a06143cd40399c860c92017c98b131a17f2004c5250a5600bc0fc802f0442362c004803900ae2a4c49b804c80af362c1108009007214bc24b81ab005e142407e80f3017900e6064852f04d50026110802f02c6362c2d2852f0a120f5401c89271c82027c06380570b7e124400a800f002e089402d80a903520dac0044039844200bc29785091b1600e45488a93031e0c140e28937034a033c0b4891f15b900e6110802f0a12362c07e821f17de2c0405f80430f8d00be2928039005e04ec31583f9015e1ebc6c581bb13ae08840e38039005e04ec31583f9015e0b243d78d8b0376275c2c987bb07d61634252879503d607a40f780db064229840d6413b805e362c16484a50f2a04ec29184f7022a08643dd413b9b1604ec017816b0a5206ea0b5cd8b02761a74109413b8a4a00e40178d8b059212943ca8115043205ac06d40f384761e2421d8204807300bc252803901e613ec20840f3807200bc2c984f90f7500e6017818f007218ac2c986ac8073058c182818f005e362c16484a50f2a169401b819306ae05d42ed838b0432086c0fa813a805f14ac6c5802f0a5e1a0c261804c805f00bc07980391b1608ac20a8be9044d08ae6c58e41007203cc113c2211b16203c47a843b182602fc398815d18c500be07982210072362c0178227101e23d421d89c0844f2a5472585230a521a72017c163005e089c2ed85251b1626f42d2882b01360132017cd8b17d23904392802e844f1c74110843b101d079e3c4815d0c0103ce0b18d8b0b4a17044cb817f1046079c18d83ad01b617843cb851101e502f605e8bee844322dc30281630442385426684d10bf615dc1904225816a0cb44028043087e2b12110c0b50099087e11d8d7b10061e0210cc3d505c2107c1ce42138a4a06a2102c0bf0f3a2b720fcc52f06a5015e06385bf001e015a05ec0bf017a08ec4fd41eb9b6a1b0c03d40758d4a080a004c009031e07ac5dd8bb9176a01d45db41eb8c0208ec0cd8392838b08fc0c7414d89f205320e1c36b1b3a070a0ddc6d110ad06b6101822103f1069653786dd0ee9068e0fb816883232a4c49b418d8786253a0b8cd151a4e1404659416392ea204c0b189751b1607243688a950645058e6c587c881fb362c292823f01fa1c720adc6ed00d612bc10f857882ab2fd42808c06829b153c0c74147859617dc37d41458466010c0b181bb0cba398a0a0c035042e02c43d184f3013104460338110813f027c1a541338b6216ea08dc5811a1e17ac2f785ed0e2606340f886b702aa178c36541178596099a088c069109d043e37c8850820f13ec378814e81fb2a440d6813281f310241a940f1858608e40e240e58b4e283a052cbcd0bba2f7203bc5dd161d008e011856b0e09008e24d84890b1a11c40bf870500ee008c4f8839718da118a03bc49b07820f140a340238046126c3ac8705014a12241e28077054d0296382849b0b1a11c410b89c480ef121c08880a480471c1424d80770b1a17042e487c308e221c438b83c1024e0c641d180e5000e008a072c58d0e2e1dba011c023097229a410f82290a9e064410c40778e0a12241e28111090e126c3ac8077014b055438d40778e0a12241e282a680a7208411a89b48047001c0788227044a126c0788705044e008a024c2c30e1900be34a832080470f641ed82a7004605544cb846313e1)) (q (ReplayFast.packedGroup 6 0x370401e86db001500f62a782cb0a76222201dc59f00521b946998701021627da014c027144600843388007011e060c69987010d9e28dc408402180421724013c01b00fd00862e08814803f0554608401b8042015401080070042007c00d80270a42269c39e813c804f0224010401f934e008401384f50042009c00f84f90581007e00d8021004e00a416e801f0b4e178409583f3131d00a6411801f8042001c00f85ab088217443808021013a1b942e485c700761d52010c02105e2218417c402185f200f44d3802900360084025848702220bbc035804f004a17dc02885828043269c01084410b56048c00d85d10dfe1acc40787d1155a2092028c2ef0222370423e867e807b00f403186ed0ee900961648097004900f611b80290b9e00f2010c029135200a44d382f900c2006c01086c700a2121c088863c80a300a417c8061003600844e18051094617842bf81f501ad018625182f112b201ea014c0290ab6012c00d880d134e048c36984410ba2203c38086b90e821f043f140298ab6006c4068441134e048c369808f0052048c2e780530ba21c04355897b1039012e13f82f8807b0b243f8401b934e048c00d8810807716c42cf81570a92136c3bd877d068e1e1200dc5a7004e006c27c80868037006c01185cf08c200ec00d803d016a173c4d38299179d00ee00d803d0046073c01d403d804603ea01dc6e5054a1e6a00dc49d01ca0222002c00700aa006c03f8d33101e1bfc3598005088217242968521009600ec409803d00b31d7c025c7ed03b61ce201ec7fd1016237419f401b8a562052002c083000a13ec27a8189031614b429085510b4e012c01e824b07e2040c00d8273119e19f445081e3078601b42bc401b800a012c01e824b09ea062c2d3818902060fc4002818b03120fbc29584fb0a5a1484003895d08461174478810500361ff40c688a0807b14ac002805500fe148441d84fb031200f416183af052e03f2025c521000a13ec0c4803d05860ebc2958055000e0164120804b052e01fc00e80e10151012e02c805f00c20b0c2f2803d00aa001427a818b0b4e092c05d804b03da042415e86bf1ba234c400b84bf05ad012e05d805900c6148429680050bca169c0c4836d074a001c12084fb007a0b0c1d7852b08ca012c47884a70346241c555404b800a13d42f2818b0b4e062429084fb05860ebc295852d000e074c100823b0d6212fc3b4804a81771484002818909f600f416183af00aa14ac10a89d480b3148400284fb031200f416183af0a5a14ac02a805900ce0e940ae82f502020cdc30f801a81532bcc0d98c4080b31544002803d0d2e03c402c82c30a5a148402a806b020602a40f185770d7e0f3400b836a8153001400385e50b4e06240818055007a14b427d82c30a5602a414f81f7094e080411d801b0176105404a829d043d02ee003852d0a561192054c5510af20166290800509f600f416185e50a5614b400385a7064e159c253805908ca02840b24083807a14ac041805503761d143fc87e7107e057c0fe408380aa00f40dd87db1a661c2c32186ff1a6a1fb404188fb102d020e1de8746800b14b42958521000e009c064808305960c54002803b032e23c422e85e10b920bf42268df9034e1c742b68003100e169c0b4867309e635b41348772810703240418e210a56009c41f8007101e14842958027107614b41e788b2810714ac0138767000e01542958027113a020c0af880e8107001c2958027059e020c189880f0d0e34d430488ea810714ac013852d100e039c27980c905ee17242f0852d0a42154405e80bb06d6169c04180a9081a0d546fc82690ce502a62fd80e7017a032405483510736237a054c52101ce13cc06485c90a5a154405e80bb06d609341cd8df901e602a40c040f392da07940b5408386a217842a885a70f3203cc041840302f9039e06482f70a5a154405e80070a5610f43d2859708ca104420a85fb01cd02f6003852b004e015405e40c98a56015414b80c881c320ec087819b108e057c3a640c98aa2001c290852d135e009c295852102750166295829d00ab001c2a885a7058e08fc0ad81cf024a14ac290852d007a01642bc805501c206840ff84a7020e119421981a50aa61194388890701910386290815b0aa208fc02c891280ab154411f80590af20494070815b007a0b1c0318a390c9e004402a816280b3049429680e102b600f411f82c7000e15440a7843d092e016403181d1147101662968125047e0b1c003855107be21840428058829f056c01e84fb116a053a0e7c52d142e00ec430808b000e073c1498271016a21320e7c52b053105d6104861a82b7269c092c52b0249055e3c685490b9e1264003880f0dca12543a180b104c904fe3af80b082671f7c3e2410b8b92288c09989a700c6042a099c2fd0b922222085c52101621534003852d0a56113422e88f102160f7c0ad848705fe055c14b851b17fd042e058852d000e14ac22e805f02160b7449b80c5053a1d8a085c061016214b4003852b0a42065c47440bb869a0ae2058c52d017614ac04e80890a9a001c29081d5021604cc1df8df90af204fc058415d80fe057209fc4650e2102c61d380b082671534044810b0a56001c013846f0b2e238414e844882170224307854d0a42075429580bb013a001c1a8813f004e20ec0858175133e) (ReplayFast.packedGroup 6 0x20ea047c00104f1022e00087bc80ff0004410405980022352024c001102900fe1f4880c807b17941258062804b05dc0d486d1108900060008025000a36c2012c5cf004a000401e8499022e1b9201ec0a3004b001c000c0011021008e43c880c800300f401f818700b20124011854f015200040128899113e226c2aa854280b3008c01f818700b21fb4012c0250d59016601f81870092008c3f6808b0fb6203469987010d72205c39c83c906c5012601f81870ebe00f62d8819c804700f4186803f030e1104011807f102e203c2e48058804700fc0c3803d102e151c011875f02c100f601e8e3f0e021b3c01f84410092151c51b8183011e0004049886f0a861f82049c3c7101d012671f87010d9e00fc0c38547146e060c04782cb0a9e039c000880d08d6204a01ec03f030e17941618771061a01fc71f86ff1a6a1c0437185ff007e13a40c38103012628f4024879f007a00040e54093807e061c186807f049638fc37f8d350e021b8c35c86cf059e275433e80e9037a28dc024853f0306180c047800101fe203453e8476807f06540498547007d024e0c3808f059604f203ec593020901ee238880c80ab1fcc406403f870e1262013c3710b820d8421b844d004d009601285eb059208fc12181fa804b096c18680250126010401f85ed059207c408d8136807f178c0e981b70416379c1d283ab007d00962f685e30bd617940e9830d004a0c6c6f1832f03da06dc7098e070836395c30d83b7046100e602a8038809f116c004403980720c740fc80968073128c164831d012e013c0e9830d053208fc03d803903420eac07a830301d606dc1ae807d02e9025e25189cf04b607cc04b413d8a9e039209dc5d90bba01942bb852500ba1e9a095cce919c611cc613406d8cb2116c22b81290cb205fc102845b0ffa1774036857c825314ac1a9412582d20e643fe41238bee234a08fc0810f45045e09f8264822725f4406401b803628a2088c01b0975043e00d81408213006c10841078036159a082c01b06dd040600d84aa81fb006c12740fb80360e4202ec01b00b903d600d864481e7006c12840f180361452073c01b10b5039600d87cc81c7006c4a240e180360d6a06ec01b110d035e00d841c81a7006c49740c9803628aa038c01b00e102ae00d80aa8183006c43f40bd803620ca05dc01b047902a600d82ba8133006c04c409d8036297a04bc01b1aa9025600d817a8113006c19d408780361b22041c01b03ed020600d833280f3006c0b9406b803617f2031c01b0b39018634680c507da105a029c44f0ff9014600d811e809706142dc40498a8e012201ec73d09320894161873d038e023c0c18d330e021b3c125803d01ea28dc473403d8a8e2092017c37f0ff9006e2d385a900c600bc3fe808300360d4c10e838306fa2a0200dc03d0106018c00d804b03b201aa01ec083005e1ff401e85a70b52296c1a98052805f006c2d285a90a16006c01783db106100be00d856b1546021c547802f14f600f452d806300f22a9429381510a0228b44b68051010100be2bf808700360f6c017856b091220c45518a8f00c210944dd40618be61614138892709060182043c38f0035020e00d85a50b52142a031c01b0b4a16a4025850b12a1012e2d285a911e20f6c123401b807a012c00d88ab0b4a018c52d8a6b13760a6413a806b836628b2031c5f30b4a16a42678460809700f40258371003622ac2d285a9127225344aa892112a201ac1d884610c9224f425b89251c2a0f5c0a589410d46082c32b404b915600f42f885790b4a16a4036804b0ffa16942d484631191006e01e85f10af2169c00d830501060b7c031895514ba06cc5184063884a018a041c3cb0381018e01e8a51128e06cc512401b915600f42f885790aa6169c2fa85a50b52018c289896d0a3a07ec0418279003608b4531842514a206d44a34083942610945044081807a0962035c03d105a020449c406380c601ac49681b313f901ae0da893080c700f449c8a030362286a028c03d0b4e17d42f8816f00a1014e01e89390706293a028c2bf031d012e2318950807b00f4025802f00a224b44ee805300c5014601e85a50b4e01ac02585a5005e035c14e404b8be617d42d488c5025100be0178082807b014404385a9016a169c2bf85870b4a00f449e8257053a0c3418d82910c9224744948941124a044c1878935009624b44a98600810f16a405a85a5010e208448e4087833208bc69987070cbe06e201ec5a5053200f2028c5a9016a16944af846111e227d406c8998805f24f44f385f30bea16a42f8805101b2054c01780950389020e4f385f30bea17c449e805101b21a34017405393ba169414c85f30bea16a406c80531302054c06081c480d7254c13c406380a60364346898080c3169c2d28245085e0372029c5a70b52036406989790322268a028c051135900f62f985a70bea16942d485f1016a00f2028c9491279012e2d383b4807b014c017403b8bce255c13086bd0e4606bc33185048053177463f402783d632c200dc029003634cc38086e501c5006e00d8027000a042a00dcd330e0200ec01486e50b3e012c01d80290042006c40784450079006e00d80290042206c3f7844103b5012e3a485de807b006c407874103b61fd201dc027144600ec17e8021007a045c0318888807b00ec71182fd0042))) (q (q (ReplayFast.packedGroup 6 0x177404f85770c3a25cc03082d68143012400485dd0a4a15dc19186d10141027e024800908b21494020821706d60b142ee84d5013e06a4050c049001217742958577142e086a04fc0490012177422c85250082085c1b584d5058a14ac2bb8a17031e06b40d387a6805b00b40954041809212941648009013e010434d409f809200242ee8573071102661b584d48103026405b405392361352026c0431635011658b8c7d036a331a01bc129009100b621480eb02110046024852f009214ac024802d002211b42c684150b8a39040b24011805a12942198011009a0d9c033803680230124252802d086600442508167080a0b14292836b008a049413585770d1a1c7402980cc809b00b420a84a101a600de050804c805b103c0168037013e013203ac525009100de024840f080617b401685db01020bcc00880090d3a18bc2928045009a03142ab8036808b12842f685f70156032412f8678805b0124317846d0b8a031c0b24011805a01d425280110092101429281c2805b100c01684a5081e0114026407588221054315802d01e2023c14485fb0bee15dc03a40f1809200cc20a862b01e2170c092821706d503c601984110bda049408780f101e5043e20a8411005a18ac2f68599011900ce2978048805b0124297804905b6004c0198415005a14941b540338092149401982da8147345c69280e7166d00ce6ce84a50146103c026402d806a00cc01681250aee048a051c049002204dc04780a3001e0b6c06380c50bda009c13585c5024a043c08c40a38146357420940a3808a049413580a0808b01242f683570c5e031c2e2804504da11b2047c52b00910046024852b009214940084037806e028c38e4011826e023c00885970b261634046804d01c6034c34e84188233028c09f880e81a7100c1358124811f01242c681ef08da023c02882af080a09c4026408f8092163409b846d007e00040f78d2d07da166c2cb8593011e04f4026827501c6017c13581250de2034c08c80a30ec204fe2548bdf18c6036459c413d809200242038033005a0494481849704d60c1c3468a4c826f0d7c0244135884201ea097cb2119ce03ac678410b831e033c32482a10c02042a090c039023b04ac07284288237186457b80ff15e9045e01c810d885203a4084ccf3185211cc6764103896228ca059c0b3163203a467040b38206039458d400d801a2f2203fccdb01d63372029c0530f11015e0548b1a809f318462d84731841011604084328073042467b4029808a00c4042401b964a33ac0758cf4801b2af40758bca800f0034086803900360034086800700fe002402b818f136a01fc1a980b3005101062ee825a8073013c03f400d8946029c1648135007204bc2678dd5001a003c08b80871b86010208bc4a3099e029c09780390dde00341648143010504360f480488217320457d80e9190501ee01f807a821333f42398c2a80f7009c03d4107807e009c20941058782083a081c3730ff903fe1bc87fc81d70ddc3fe40e986f61ff2073c37d0ff903961c087fc817f0e0c3fe404380861ff2058c44b0ff902b61ba87fc81530e143fe40a3887e1ff2049c3610ff9023e234810c8117120c4064085890a203202cc4231019011607f880c8063127c4064027893a2032010c5e31019006e1018048800b004401840038da208a40844001800236c40014001809214bc000875f0a560d4c2ad806d000a188c22f8124800b00043af80490bc22294165852f0b8214ac036856b0aee084c042863f02461f3c04b8a93126e0acc131400380da203c002800100061d7c4054003809214ac40887830006012429787fd030a0512002c0490a5e1ff4075806d0a560fd437282211021000e02480010006001431c89a700350016001854f00020b2c072880d0ebe14bc3fe806d0fde00141f283f7101d001629587f4800701b42ad80010a5614bc00282fd0042269c0138003015a063c0e681210fea245c36686d70c2219043eb877f037e26940ef8c7103c208bc137804506ca188c28080a2800700144d3852b0fea001401089a70a5604840018553004e02b448b86cd0c221f5c4d2877e804f156c3fb402184a60002002c00100da140c00d4001804e00043fe80a9017e00142ad806d012614c414b80b10042113422e88f10de5009e02c80010ffa02a42ad806d0a56114440787d1106a066c0134059815202fc002855b0fda204c3e4833d0f050006002855b00da14b4297808b01260164000808f09ae1f9205fc0e70153269c05485e10dbe041c0028e23059902a6002810b091602a429780e9000102a62e48489000a1724054855b021614c422687fd00da15ac22f8409043102a62e4855b089a0014085806d0dbe15ac3fe818f0536079c08e4005804202fc00d8823017e006c024852f1bf21ff42ad862300a2001405480f9127d02fe024855b0a5e113403689a70ffa0014407844f017e03d41b087f7106a1d0c2d08547092a168c26340f5988e177462b40eb80da203a074c08f181901be0888368803701b402480e70602156c2e0852f0c461ff429585e101d2353403782d7003625dc109821881d30a54073c55b0092170429786230e5e12242b580090bba1ff4295857d019f12f416b407980f2033a054c2190249028e6398b7303ae31e2036c06d0091025e2a783b88003000441b40938002) (ReplayFast.packedGroup 6 0xc0058577002e00bc087807504b6023c09b80f101c208e4196801904fa069c07980528033002c2bb80390ada00bc087807504b60064059836d0556005200cc003003a002c017810f00ea023c09b8115110a02ba00bc0a705ad003e001800b005e043c03a825b01e20db400780f2802b000c0788013007a019c09f8014801701d4005401581c60a1a009c07d0005003e125800300d204fc094400b8066003c135800b002600bc27484bd05ae18bc0624013805e003c28b845f001613a4009864900aa00b41e08015018a1a342134015805e003c28b80130c92117c02a802d00be02e2009c00304b603c400980d7049600bc007845f001613a400a80270046022c03c808300e6271a00ac03511d9004e00a8003001e00bc28b845f07d60fb401f807d034e004c42140158006003c017851704b6117c0788015003209340ac8095033e0ff41ff803f0106004c0948017020a00b200bc003055a00aa009c649018a00b4033820e801f000c017845f01e2096c009800f002a0064126836b02b213541ff805c8027096c001800b09d203c4032806906da03ec01784e9019e1352007c25b0072000c07881a7001e0a34094824b027e005c1b680b2801f000c0d3800f00fa00bc22f825b001613a407880fd0c920314033805506da135429b8116801f00bc22f8039001e004c1b584d5002e19240628055021a019c23f4017805e002c27480ce8017023c019802f08be20d40028093006a01ec487804c800700cc001800b00ea023c0638877152615dc3d3400b800601d40058003005e096c01c892717d201d404780b3008e0424060801d0052005c42c82a101f2133c1118043137100a601c80b30f2604c40458859022d00961ac84d4802f045c02c400b86d60db400b80670195001e0188122800701d40018057101e001c06480cd008a072416c80250149001e003802f01be016c014800b103d00a601780df1091002e02b880f001600a202dc057000e016c407802f01be1b9422386c50d5619d405389ec80b7015c40784ad005300a4022c133010e04ac00e4029800600a4000883d03920b4401287e8805300043ea400b83360b54022801c800f015c001808f000e00bc005818f060a153c1ca802900b601be26a80ef0af1016e0008057092e09ac36e856b01a6026c02d80ed0c4d00a6017808f072a15dc04c400b811e00bc06780570006023c00387a70aee00e401781090ae6007412d84d500160244091836b006200bc4878111011200240d88429056a051a005c90f00de00a405d800b01ee0472003c1ab035201a424b80190d3a001a001c075005e01fc02b80df011e0b5c1628217081a1a0c0d4836b09aa025c004801d000606c413d407f8066015c03f40458da22a54548804480ff117c0174057805e02ac02b80b505ad01c603f8b1680af00bc055810f1352010c16b88ed15aa374c21286a1163500be019808100ae00bc03a83c3011e0f641ee807101861332017c075007200cc017409b803a04e4046812080e301c40974081816e03ac040408d803a0524096850113bd015e02b808f00ea02dc017858d01e200e42b883c300e226bc01b869d00220b6c0c987a680af01d402b8081806615dc017803880af02dc07887b915221e42017c02f0102045402b8cf0805f023401780a91631023667380e51641020607f80e9164101c60388b1b017e3382038c0ad01ce2c62024c11b015203a402440638146013e0278b3101fe2ce2027c0a901d2346201ac4a9101d007e03a80330142027c00f80d50249007e05080390066042c1d9808f003e166408f401f806600e408580f5013e02841d98081010a0004008809b00e2018401a8063011a09340bc826d01a2036c2b9856d00d6049c03d801f009d03d601c80bd0142132c26980b4810335ac279808080e313ec03840d5810a374c1b5401f81ea040c0b880d5003d03d669280d5181d012607a80488237046c024407382760122001c00300e504ce001813280ef01dc024413f8006081a09ec00303a904de1e8804882571144024412982da0122091c8a50091048600186508123000c04841198006155a087c45b0091042e2ed80488213176402440f18b8a0122075c5c30091037e22c804881b3000c3f640d380060c22066c0030fed032600187c4817b177402440b788da0122055c4570091029600187d6814301242978049014a02845ec80e71585028605080751b39028602480a517ae02fc561409f8092177401ccc4900662c7c06f80d9103233ec5e6804709aa1084324868d0072019c02a8dd306cd025e024842d0bba03d430c80eb1889021e00187fa810b00446ce833880c3000c14a400998fe0d0c57d800901ca145c6414041805a0212004cc8118fe03ac57d400786d21352002c0431645000e024852f009200242ee80490006001405a800908be001c0218abc800b0124001800908be0b242518005139e096c04389a8800b07e40244003809200242ee80610082000c4cf8049000600240308409058e096c34d81f30649000e00180490012018420482c70a56153c11f8097017a0012001c07500920184004809f04b60ffc295818f0aee0c8c00187a6813f01242928061022a002422c840d008214ac08540618092027c011852500121774020845900c21354210836d06d6019c00b88bf0241018602480a10012)) (q (ReplayFast.packedGroup 4 0x23c41c8555008601dc2b68b3a80030024002808f103a000441c855507c5001e0048005011e10d440e40058002205c004803300ea03640218007000a1e1440f800b152d00160038033000a010c03a80d91a7e02c4006878d09ae16d42aa800f0a9613aa007c0d90d9a1b5469a86330c0e29941fd82cf05a61cac089877c801b264c005c65b0095001e03a8813001200cc003880b1a7e19aa003c5550b6a036400382d30075001e004848b00a21f74175848f0042001a004c03300060044266880f00060044004843b07aa002c01f810705b615c402a806b024e37a2005c4b7008600d459c40098012041c0538135003e0124260804e801301d40428008800702f4001400991ca00d4031400580c2000e0008003005e002c0878137011e01d412d800f002e007400684d5016a2e346e981910ae215ac26483d9013a0384004801b024e08b40208005041e180c04580710552004a007c00b005e043c03a825b06da0dac155800f01ba005200bc003001600bc087807504b603c400b8649003a006413e80f309aa132408080408033006400e8003001600bc087807504b6023c09b87a7029a0c140c7836b00de03842b5808d065900760058003005e043c09b80368033005c0058003005e043c03a808f026e15dc2b98019023204f401280c48033) (ReplayFast.packedGroup 1 0x1000a023c03a88348003000c019800901b2002c1198001101e001c002808f0f16010c1ea80e1136a02d4562400b8002203c0368007000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27152 : (runProg 6 (evenMask 217) (s27152,get4 s27152 0) p27152).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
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
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h64 h68 h76 h80 h84 h90 h102 h107 h111 h116 h117 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4269 u26 26) u38 38) u90 90) u102 102)
  have u67 := (R (R (R (R Z4270 u26 26) u38 38) u90 90) u102 102)
  have u5 := (R (R (R (R Z4271 u26 26) u38 38) u90 90) u102 102)
  have u69 := (R (R (R (R Z4272 u26 26) u38 38) u90 90) u102 102)
  have u12 := (R (R (R (R (R Z4788 u26 26) u38 38) u76 76) u90 90) u102 102)
  have u20 := (R (R (R (R (R Z5077 u26 26) u38 38) u84 84) u90 90) u102 102)
  have u43 := (R (R (R (R (R Z5364 u26 26) u38 38) u90 90) u102 102) u107 107)
  have u53 := (R (R (R (R (R Z5369 u26 26) u38 38) u90 90) u102 102) u117 117)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s27152 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5356 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1127,Z6356,Z1127,Z1127⟩,⟨Z2166,(R (R Z7254 u28 28) u111 111),Z2166,Z2166⟩,Z3230⟩,⟨⟨(R u7 Z344 7),Z5567,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1385,Z6602,Z1385,Z1385⟩,⟨(R Z2342 u111 111),(R Z7524 u28 28),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3610⟩,⟨⟨Z637,Z5831,Z637,Z637⟩,⟨Z1600,(R Z6802 u68 68),Z1600,Z1600⟩,⟨Z2632,(R Z7765 u28 28),Z2632,Z2632⟩,Z3859⟩,⟨⟨Z859,Z6114,Z859,Z859⟩,⟨Z1831,Z7005,Z1831,Z1831⟩,(R u121 Z2950 121),(R (R Z5196 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5380 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1165 71),(R Z6412 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u43 Z2200 43),(R Z7302 u80 80),(R u43 Z2200 43),(R u43 Z2200 43)⟩,Z3337⟩,⟨⟨(R u65 Z428 65),Z5610,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1458,Z6688,Z1458,Z1458⟩,⟨(R u126 Z2386 126),(R Z7589 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3670⟩,⟨⟨(R Z676 u30 30),(R Z5962 u68 68),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z6844 u28 28) u68 68),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7837 u111 111),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3882⟩,⟨⟨Z958,(R Z6176 u80 80),Z958,Z958⟩,⟨(R (R Z1919 u69 69) u102 102),Z7059,(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,(R u62 (R u57 Z2970 57) 62),Z5239⟩⟩,⟨⟨⟨(R u20 Z160 20),Z5426,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u120 Z1224 120),Z6472,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u43 (R u12 Z2252 12) 43),(R (R Z7434 u28 28) u80 80),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,Z3441⟩,⟨⟨Z531,Z5691,Z531,Z531⟩,⟨(R u126 Z1530 126),(R Z6742 u68 68),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2463,(R Z7648 u28 28),Z2463,Z2463⟩,Z3754⟩,⟨⟨(R u7 Z710 7),(R Z5994 u68 68),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1706,(R Z6886 u80 80),Z1706,Z1706⟩,(R (R u53 Z2744 53) u61 61),(R (R Z4946 u26 26) u90 90)⟩,⟨⟨(R u53 Z1038 53),Z6232,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u71 Z2007 71),Z7103,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3045 121),Z5306⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5522,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1360,Z6532,Z1360,Z1360⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z7480 u80 80) u111 111),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3515⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z5736 u38 38) u102 102),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1578,(R Z6763 u68 68),Z1578,Z1578⟩,⟨(R u121 Z2542 121),(R Z7741 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3801⟩,⟨⟨(R u12 Z775 12),Z6040,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u43 Z1773 43),(R Z6922 u28 28),(R u43 Z1773 43),(R u43 Z1773 43)⟩,(R u120 Z2859 120),(R (R Z5005 u38 38) u102 102)⟩,⟨⟨(R Z1101 u30 30),(R Z6300 u80 80),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2083,Z7169,Z2083,Z2083⟩,(R u126 (R u121 Z3151 121) 126),(R (R Z5333 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5362 u26 26) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1135 7),Z6374,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2173,Z7274,Z2173,Z2173⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R (R Z386 u68 68) u80 80),Z5580,(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨Z1389,Z6628,Z1389,Z1389⟩,⟨(R Z2347 u111 111),Z7547,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3615⟩,⟨⟨(R Z647 u69 69),Z5846,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1604,(R Z6814 u68 68),Z1604,Z1604⟩,⟨(R u116 Z2640 116),Z7798,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3863⟩,⟨⟨Z897,Z6128,Z897,Z897⟩,⟨Z1846,(R Z7038 u80 80),Z1846,Z1846⟩,(R u121 Z2954 121),(R (R Z5201 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5395 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1172 71),Z6428,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u43 Z2212 43),(R Z7355 u28 28),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3373⟩,⟨⟨(R u12 Z453 12),Z5636,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6713 u68 68),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u43 Z2402 43),(R Z7593 u28 28),(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3696⟩,⟨⟨Z685,(R (R Z5970 u68 68) u80 80),Z685,Z685⟩,⟨(R u1 Z1663 1),(R Z6858 u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u116 Z2700 116),Z3886⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6188,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z7068 u80 80),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z5247 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),(R (R Z5454 u38 38) u102 102),(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨(R u57 Z1248 57),Z6492,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2256,(R (R Z7448 u28 28) u80 80),Z2256,Z2256⟩,Z3447⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R (R Z5710 u38 38) u102 102),(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨(R u126 Z1542 126),(R Z6748 u68 68),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2491,(R Z7690 u28 28),Z2491,Z2491⟩,Z3762⟩,⟨⟨(R u7 Z719 7),(R Z6004 u68 68),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1735 u38 38),Z6890,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u62 (R u53 Z2781 53) 62),(R (R Z4955 u38 38) u102 102)⟩,⟨⟨(R Z1070 u69 69),Z6248,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2019 71),(R Z7129 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3057 121),(R (R (R (R Z5316 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5531,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1368,(R Z6552 u28 28),Z1368,Z1368⟩,⟨Z2295,Z7489,Z2295,Z2295⟩,Z3525⟩,⟨⟨Z599,(R (R Z5745 u38 38) u102 102),Z599,Z599⟩,⟨Z1584,(R Z6773 u68 68),Z1584,Z1584⟩,⟨Z2560,(R (R Z7745 u28 28) u111 111),Z2560,Z2560⟩,Z3808⟩,⟨⟨(R u1 Z814 1),Z6060,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1814 u67 67),(R Z6933 u80 80),(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u120 Z2907 120),(R (R Z5011 u38 38) u102 102)⟩,⟨⟨Z1106,(R (R Z6312 u28 28) u80 80),Z1106,Z1106⟩,⟨(R u121 Z2115 121),Z7202,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R Z5339 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z5367 u26 26) u38 38) u90 90) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1143 7),Z6386,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2183,Z7286,Z2183,Z2183⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R u1 Z404 1),Z5591,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1393,(R Z6644 u111 111),Z1393,Z1393⟩,⟨(R u62 Z2358 62),(R Z7561 u111 111),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3633⟩,⟨⟨Z652,Z5890,Z652,Z652⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6832 u68 68),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2645 116),Z7819,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3873⟩,⟨⟨(R Z913 u84 84),Z6140,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u116 Z1852 116),Z7046,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u121 Z2958 121),(R (R Z5207 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5401 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1183 20),(R Z6438 u111 111),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u43 Z2244 43),(R Z7400 u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3382⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5656 u38 38) u102 102),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1485,(R Z6718 u68 68),Z1485,Z1485⟩,⟨(R u43 Z2413 43),Z7614,(R u43 Z2413 43),(R u43 Z2413 43)⟩,Z3713⟩,⟨⟨(R Z699 u80 80),(R Z5978 u68 68),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u65 Z1692 65),(R (R Z6866 u68 68) u111 111),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u116 (R Z2716 u84 84) 116),(R (R Z4937 u26 26) u90 90)⟩,⟨⟨(R u20 Z973 20),Z6200,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1986 7),(R Z7075 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 (R u43 Z3021 43) 57),(R (R Z5262 u38 38) u102 102)⟩⟩,⟨⟨⟨Z290,Z5492,Z290,Z290⟩,⟨(R u121 Z1279 121),Z6506,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u12 Z2261 12),(R Z7464 u80 80),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3470⟩,⟨⟨(R u12 Z550 12),(R (R Z5716 u38 38) u102 102),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1554,(R Z6752 u68 68),Z1554,Z1554⟩,⟨(R (R (R Z2505 u80 80) u111 111) u128 128),Z7701,(R (R (R Z2505 u80 80) u111 111) u128 128),(R (R (R Z2505 u80 80) u111 111) u128 128)⟩,Z3778⟩,⟨⟨(R u7 Z725 7),(R Z6014 u68 68),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1758,Z6894,Z1758,Z1758⟩,(R u126 Z2816 126),(R (R Z4980 u38 38) u102 102)⟩,⟨⟨(R (R Z1075 u69 69) u117 117),Z6264,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R Z2052 u38 38),(R (R Z7134 u28 28) u111 111),(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R (R Z3092 u52 52) u64 64),(R (R Z5321 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5540 u38 38) u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1373,(R Z6568 u28 28),Z1373,Z1373⟩,⟨Z2308,(R Z7502 u28 28),Z2308,Z2308⟩,Z3550⟩,⟨⟨(R Z621 u5 5),Z5772,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1589,(R (R Z6782 u68 68) u80 80),Z1589,Z1589⟩,⟨(R Z2586 u52 52),(R Z7750 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3830⟩,⟨⟨(R u65 Z843 65),Z6080,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,(R Z6949 u28 28),Z1818,Z1818⟩,(R u120 (R u116 Z2916 116) 120),Z5037⟩,⟨⟨Z1114,(R Z6328 u80 80),Z1114,Z1114⟩,⟨(R u121 Z2128 121),Z7216,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3204 126),(R (R Z5344 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5374 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1149 7),Z6404,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2188,(R Z7294 u80 80),Z2188,Z2188⟩,Z3322⟩,⟨⟨(R u65 Z421 65),(R (R Z5601 u38 38) u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6672,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2370 u38 38),(R Z7578 u28 28),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3651⟩,⟨⟨Z657,Z5930,Z657,Z657⟩,⟨Z1634,(R (R Z6840 u28 28) u68 68),Z1634,Z1634⟩,⟨Z2651,(R Z7827 u111 111),Z2651,Z2651⟩,Z3877⟩,⟨⟨Z917,Z6154,Z917,Z917⟩,⟨(R Z1866 u68 68),Z7055,(R Z1866 u68 68),(R Z1866 u68 68)⟩,(R u121 Z2962 121),Z5227⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z5407 u26 26) u90 90),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u120 Z1212 120),(R Z6456 u28 28),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u43 Z2248 43),(R (R Z7413 u28 28) u80 80),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3388⟩,⟨⟨(R Z491 u90 90),Z5671,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1496,(R (R Z6733 u68 68) u80 80),Z1496,Z1496⟩,⟨Z2456,(R Z7633 u28 28),Z2456,Z2456⟩,Z3735⟩,⟨⟨Z703,(R Z5986 u68 68),Z703,Z703⟩,⟨(R u65 Z1700 65),(R (R Z6878 u68 68) u111 111),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2735 53),(R (R (R (R Z4941 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R (R (R u20 Z995 20) u28 28) u52 52),Z6216,(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R u7 Z1993 7),Z7090,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3031 57),Z5287⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),Z5502,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1352,Z6516,Z1352,Z1352⟩,⟨Z2282,(R Z7473 u80 80),Z2282,Z2282⟩,Z3505⟩,⟨⟨(R u12 Z557 12),(R (R Z5730 u38 38) u102 102),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1566,(R Z6757 u68 68),Z1566,Z1566⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7729,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3784⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R Z6028 u68 68),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨Z1762,(R Z6898 u111 111),Z1762,Z1762⟩,(R Z2850 u56 56),Z4994⟩,⟨⟨Z1080,(R Z6284 u111 111),Z1080,Z1080⟩,⟨(R u120 Z2064 120),Z7153,(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R u116 Z3105 116),(R (R Z5328 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5560,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1378,Z6584,Z1378,Z1378⟩,⟨(R Z2319 u61 61),Z7515,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3589⟩,⟨⟨Z629,Z5818,Z629,Z629⟩,⟨Z1594,(R (R Z6789 u68 68) u80 80),Z1594,Z1594⟩,⟨(R u116 Z2599 116),(R Z7755 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3839⟩,⟨⟨(R u65 Z851 65),Z6102,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1823,Z6978,Z1823,Z1823⟩,(R (R u120 Z2928 120) u128 128),Z5056⟩,⟨⟨Z1123,(R (R Z6340 u80 80) u111 111),Z1123,Z1123⟩,⟨Z2159,Z7244,Z2159,Z2159⟩,(R u126 Z3208 126),(R (R Z5350 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5357 u26 26) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1128,Z6358,Z1128,Z1128⟩,⟨Z2167,(R Z7256 u28 28),Z2167,Z2167⟩,Z3231⟩,⟨⟨(R u71 Z363 71),Z5570,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1386,Z6612,Z1386,Z1386⟩,⟨(R Z2344 u111 111),(R Z7526 u28 28),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3611⟩,⟨⟨Z641,Z5837,Z641,Z641⟩,⟨Z1601,(R (R Z6808 u28 28) u68 68),Z1601,Z1601⟩,⟨(R Z2634 u52 52),Z7783,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3860⟩,⟨⟨Z864,Z6116,Z864,Z864⟩,⟨Z1833,Z7018,Z1833,Z1833⟩,(R u121 Z2951 121),(R (R (R (R Z5197 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5390 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1167 71),Z6416,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 Z2206 43),(R Z7310 u28 28),(R u43 Z2206 43),(R u43 Z2206 43)⟩,Z3339⟩,⟨⟨(R u65 Z430 65),Z5615,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1461,(R Z6690 u111 111),Z1461,Z1461⟩,⟨(R u126 Z2390 126),(R Z7590 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3689⟩,⟨⟨(R Z678 u30 30),(R Z5964 u68 68),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R (R Z6845 u28 28) u68 68) u111 111),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u116 Z2694 116),Z7839,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3883⟩,⟨⟨Z961,Z6178,Z961,Z961⟩,⟨(R (R (R Z1920 u69 69) u102 102) u117 117),Z7060,(R (R (R Z1920 u69 69) u102 102) u117 117),(R (R (R Z1920 u69 69) u102 102) u117 117)⟩,(R u62 (R u57 Z2971 57) 62),Z5241⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z5430,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u120 Z1228 120),Z6476,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2253,(R (R Z7444 u28 28) u80 80),Z2253,Z2253⟩,Z3443⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z5692,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u126 Z1535 126),(R Z6743 u68 68),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2475 u64 64),Z7656,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3756⟩,⟨⟨(R u7 Z713 7),(R Z5996 u68 68),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1712,Z6887,Z1712,Z1712⟩,(R (R u53 Z2745 53) u61 61),(R (R Z4947 u26 26) u90 90)⟩,⟨⟨(R Z1044 u5 5),(R Z6236 u80 80),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u71 Z2010 71),Z7107,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z3046 121),Z5312⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5524,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1363 u28 28),(R Z6536 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2292 u76 76) u107 107),(R (R Z7483 u80 80) u111 111),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3519⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R Z5737 u38 38) u102 102),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1579,(R (R Z6764 u68 68) u80 80),Z1579,Z1579⟩,⟨(R u121 Z2547 121),(R Z7742 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3803⟩,⟨⟨(R u12 Z777 12),(R Z6044 u80 80),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u43 Z1779 43),Z6924,(R u43 Z1779 43),(R u43 Z1779 43)⟩,(R u120 Z2860 120),(R (R Z5006 u38 38) u102 102)⟩,⟨⟨Z1103,(R Z6304 u80 80),Z1103,Z1103⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z7188 u80 80),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z5334 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R Z5363 u26 26) u38 38) u90 90) u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1137 7),Z6376,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2175,Z7277,Z2175,Z2175⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨Z387,Z5586,Z387,Z387⟩,⟨Z1390,Z6632,Z1390,Z1390⟩,⟨Z2348,Z7548,Z2348,Z2348⟩,Z3616⟩,⟨⟨(R Z649 u69 69),Z5852,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1605,(R (R Z6819 u28 28) u68 68),Z1605,Z1605⟩,⟨(R u116 Z2642 116),Z7799,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3864⟩,⟨⟨Z909,(R Z6130 u28 28),Z909,Z909⟩,⟨(R u116 Z1847 116),Z7042,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u121 Z2955 121),(R (R Z5202 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5396 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1174 71),Z6432,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u43 Z2213 43),(R Z7357 u28 28),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3376⟩,⟨⟨(R Z465 u26 26),Z5646,(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1475,(R Z6715 u68 68),Z1475,Z1475⟩,⟨Z2404,(R (R Z7594 u28 28) u111 111),Z2404,Z2404⟩,Z3708⟩,⟨⟨Z687,(R (R Z5972 u68 68) u80 80),Z687,Z687⟩,⟨(R u1 Z1666 1),(R Z6859 u68 68),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u120 (R u116 Z2703 116) 120),(R (R Z4921 u26 26) u90 90)⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z6192,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1977,(R Z7069 u80 80),Z1977,Z1977⟩,Z3018,Z5248⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),(R (R Z5462 u38 38) u102 102),(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,⟨(R u121 Z1274 121),(R Z6496 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u12 Z2257 12),(R (R Z7449 u28 28) u80 80),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3452⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R (R Z5711 u38 38) u102 102),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R u126 Z1546 126),(R (R Z6749 u68 68) u80 80),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2501 u111 111) u128 128),(R Z7691 u28 28),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3763⟩,⟨⟨(R u7 Z720 7),(R Z6008 u68 68),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1740,(R Z6891 u28 28),Z1740,Z1740⟩,(R u62 Z2790 62),Z4959⟩,⟨⟨(R (R Z1072 u69 69) u117 117),Z6252,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u71 Z2022 71),(R Z7130 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z3059 121),(R (R Z5317 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5532 u38 38) u102 102),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1369,(R Z6554 u28 28),Z1369,Z1369⟩,⟨Z2297,(R Z7491 u28 28),Z2297,Z2297⟩,Z3534⟩,⟨⟨Z605,(R (R Z5752 u38 38) u102 102),Z605,Z605⟩,⟨Z1585,(R (R Z6776 u68 68) u111 111),Z1585,Z1585⟩,⟨(R Z2581 u52 52),(R Z7747 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3823⟩,⟨⟨(R u1 Z817 1),Z6068,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R Z6936 u28 28) u80 80),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R u120 (R u116 Z2910 116) 120),Z5030⟩,⟨⟨Z1107,(R Z6316 u80 80),Z1107,Z1107⟩,⟨(R u121 Z2117 121),Z7204,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3197 126),(R (R Z5340 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z5368 u26 26) u38 38) u90 90) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1145 7),(R Z6390 u111 111),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2185,(R Z7287 u111 111),Z2185,Z2185⟩,Z3318⟩,⟨⟨(R u1 Z405 1),Z5596,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1427,Z6652,Z1427,Z1427⟩,⟨(R u62 Z2360 62),Z7563,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3635⟩,⟨⟨Z653,Z5898,Z653,Z653⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6834 u68 68),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2646 116),(R Z7820 u111 111),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3874⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6144,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1855,Z7049,Z1855,Z1855⟩,(R u121 Z2959 121),Z5221⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5402 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1193 20),(R Z6440 u111 111),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u43 Z2245 43),(R (R Z7401 u28 28) u80 80),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3384⟩,⟨⟨(R Z488 u76 76),(R (R Z5661 u38 38) u102 102),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1487,(R Z6720 u68 68),Z1487,Z1487⟩,⟨(R u43 Z2418 43),Z7623,(R u43 Z2418 43),(R u43 Z2418 43)⟩,Z3716⟩,⟨⟨(R Z700 u80 80),(R Z5980 u68 68),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u65 Z1694 65),(R Z6868 u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2723 53),(R (R Z4938 u26 26) u90 90)⟩,⟨⟨(R u20 Z976 20),Z6204,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1987 7),(R Z7078 u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3022 57),(R (R Z5263 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5493,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u121 Z1280 121),Z6508,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u12 Z2262 12),(R Z7468 u80 80),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3471⟩,⟨⟨(R u12 Z551 12),(R (R Z5725 u38 38) u102 102),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1557,(R Z6753 u68 68),Z1557,Z1557⟩,⟨(R (R Z2506 u80 80) u128 128),Z7714,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3780⟩,⟨⟨(R u71 Z742 71),(R Z6016 u68 68),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1759 u102 102),Z6895,(R Z1759 u102 102),(R Z1759 u102 102)⟩,Z2825,Z4986⟩,⟨⟨Z1076,Z6268,Z1076,Z1076⟩,⟨(R (R Z2053 u38 38) u56 56),Z7141,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z5322 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z5541 u38 38) u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1374,Z6572,Z1374,Z1374⟩,⟨Z2310,Z7505,Z2310,Z2310⟩,Z3572⟩,⟨⟨(R Z623 u5 5),Z5773,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨Z1590,(R (R (R Z6783 u28 28) u68 68) u80 80),Z1590,Z1590⟩,⟨(R u116 Z2589 116),(R (R Z7751 u28 28) u111 111),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3833⟩,⟨⟨(R u65 Z845 65),Z6084,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1819,Z6952,Z1819,Z1819⟩,(R u120 (R u116 Z2917 116) 120),Z5040⟩,⟨⟨Z1118,(R Z6332 u80 80),Z1118,Z1118⟩,⟨(R Z2131 u107 107),(R Z7217 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u126 Z3205 126),(R (R Z5345 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5375 u26 26) u90 90),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u71 Z1158 71),Z6406,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u43 Z2194 43),(R (R Z7297 u28 28) u80 80),(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3326⟩,⟨⟨(R u65 Z422 65),(R (R Z5603 u38 38) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6674,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2377 126),Z7581,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3656⟩,⟨⟨Z663,(R Z5956 u68 68),Z663,Z663⟩,⟨Z1637,(R (R Z6841 u28 28) u68 68),Z1637,Z1637⟩,⟨Z2656,Z7829,Z2656,Z2656⟩,Z3878⟩,⟨⟨(R u20 Z926 20),(R Z6160 u111 111),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1871,Z7056,Z1871,Z1871⟩,(R u121 Z2963 121),Z5228⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),(R (R Z5410 u26 26) u90 90),(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨(R u120 Z1217 120),Z6460,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z7419 u80 80),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,Z3390⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z5681,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1497,(R Z6737 u68 68),Z1497,Z1497⟩,⟨Z2458,Z7636,Z2458,Z2458⟩,Z3737⟩,⟨⟨(R Z704 u80 80),(R Z5988 u68 68),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u65 Z1701 65),(R Z6880 u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u53 Z2738 53),(R (R Z4942 u26 26) u90 90)⟩,⟨⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z6218,(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u7 Z1995 7),Z7091,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 (R u43 Z3032 43) 57),Z5297⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z5513,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1353,Z6518,Z1353,Z1353⟩,⟨Z2285,(R Z7474 u80 80),Z2285,Z2285⟩,Z3509⟩,⟨⟨(R u12 Z559 12),(R (R Z5731 u38 38) u102 102),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1568,(R Z6758 u68 68),Z1568,Z1568⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7733 u28 28),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3786⟩,⟨⟨(R u12 Z770 12),Z6030,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1764 u102 102),Z6900,(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R u120 Z2856 120),Z5000⟩,⟨⟨Z1082,Z6292,Z1082,Z1082⟩,⟨(R u120 Z2073 120),Z7159,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u116 Z3106 116),(R (R (R (R Z5329 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z5561,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1379,Z6586,Z1379,Z1379⟩,⟨(R Z2320 u61 61),Z7518,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3591⟩,⟨⟨Z631,Z5821,Z631,Z631⟩,⟨Z1595,(R (R Z6796 u28 28) u68 68),Z1595,Z1595⟩,⟨(R u116 Z2602 116),(R Z7759 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3840⟩,⟨⟨(R u65 Z853 65),Z6104,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1825,Z6988,Z1825,Z1825⟩,(R u57 Z2945 57),(R (R Z5193 u26 26) u90 90)⟩,⟨⟨Z1124,(R Z6348 u80 80),Z1124,Z1124⟩,⟨Z2162,(R Z7248 u28 28),Z2162,Z2162⟩,(R u126 Z3209 126),(R (R Z5351 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5358 u26 26) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1129,Z6360,Z1129,Z1129⟩,⟨Z2169,Z7271,Z2169,Z2169⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u71 Z364 71),Z5571,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1387,Z6614,Z1387,Z1387⟩,⟨(R Z2345 u111 111),(R Z7527 u28 28),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3613⟩,⟨⟨Z644,Z5842,Z644,Z644⟩,⟨Z1602,(R Z6811 u68 68),Z1602,Z1602⟩,⟨(R Z2635 u52 52),(R Z7791 u111 111),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3861⟩,⟨⟨(R u20 Z877 20),Z6120,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1836,Z7033,Z1836,Z1836⟩,(R u121 Z2952 121),(R (R Z5198 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5391 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1169 71),Z6422,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u43 Z2207 43),(R Z7322 u28 28),(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3341⟩,⟨⟨(R u65 Z431 65),Z5631,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6698,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2393 126),(R Z7591 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3690⟩,⟨⟨Z683,(R Z5966 u68 68),Z683,Z683⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z6847 u28 28) u68 68),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7843 u111 111),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3884⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z6180,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R (R (R Z1921 u69 69) u102 102) u117 117),Z7061,(R (R (R Z1921 u69 69) u102 102) u117 117),(R (R (R Z1921 u69 69) u102 102) u117 117)⟩,(R u126 (R u121 Z2992 121) 126),Z5242⟩⟩,⟨⟨⟨Z247,Z5438,Z247,Z247⟩,⟨(R Z1229 u84 84),Z6480,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2254,(R (R Z7445 u28 28) u80 80),Z2254,Z2254⟩,Z3445⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z5707,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R u126 Z1536 126),(R Z6744 u68 68),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2477 u64 64),Z7672,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3759⟩,⟨⟨(R u7 Z714 7),(R Z6000 u68 68),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1726,Z6888,Z1726,Z1726⟩,Z2772,(R (R Z4950 u26 26) u90 90)⟩,⟨⟨Z1051,Z6240,Z1051,Z1051⟩,⟨(R u71 Z2013 71),Z7114,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z3048 121),(R (R Z5314 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5525,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1364 u28 28),(R Z6544 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z7485 u80 80),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3522⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R (R Z5738 u38 38) u102 102),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1580,(R (R Z6769 u28 28) u68 68),Z1580,Z1580⟩,⟨(R u121 Z2548 121),(R Z7743 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3805⟩,⟨⟨Z782,Z6052,Z782,Z782⟩,⟨(R Z1788 u3 3),Z6925,(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R Z2877 u117 117),(R (R Z5007 u38 38) u102 102)⟩,⟨⟨Z1104,(R Z6308 u80 80),Z1104,Z1104⟩,⟨(R u57 Z2089 57),(R (R Z7192 u28 28) u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z5335 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R (R Z5365 u26 26) u38 38) u90 90) u102 102),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u7 Z1139 7),Z6380,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2177,Z7279,Z2177,Z2177⟩,(R Z3259 u128 128)⟩,⟨⟨(R u1 Z392 1),(R (R Z5587 u38 38) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1391,Z6636,Z1391,Z1391⟩,⟨(R u62 Z2351 62),Z7553,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3619⟩,⟨⟨(R Z650 u69 69),Z5868,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1606,(R Z6825 u68 68),Z1606,Z1606⟩,⟨(R u116 Z2643 116),Z7808,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3866⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6132 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1849,(R Z7043 u28 28),Z1849,Z1849⟩,(R u121 Z2956 121),(R (R Z5203 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5397 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1175 71),Z6434,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2242,Z7379,Z2242,Z2242⟩,Z3378⟩,⟨⟨Z473,(R (R Z5653 u38 38) u102 102),Z473,Z473⟩,⟨Z1476,(R (R Z6716 u68 68) u80 80),Z1476,Z1476⟩,⟨(R u43 Z2407 43),(R Z7596 u28 28),(R u43 Z2407 43),(R u43 Z2407 43)⟩,Z3710⟩,⟨⟨Z695,(R Z5974 u68 68),Z695,Z695⟩,⟨(R u1 Z1672 1),(R Z6864 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u120 (R u116 Z2704 116) 120),(R (R Z4926 u38 38) u102 102)⟩,⟨⟨(R Z969 u67 67),(R Z6194 u28 28),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u7 Z1981 7),(R (R Z7072 u28 28) u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3019 57),(R (R Z5260 u38 38) u102 102)⟩⟩,⟨⟨⟨Z284,Z5468,Z284,Z284⟩,⟨(R u121 Z1276 121),Z6500,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2259,(R (R (R Z7450 u28 28) u80 80) u111 111),Z2259,Z2259⟩,Z3456⟩,⟨⟨(R u12 Z547 12),(R (R Z5712 u38 38) u102 102),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1547 u90 90),(R Z6750 u68 68),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R (R Z2503 u80 80) u111 111) u128 128),(R Z7693 u28 28),(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R (R Z2503 u80 80) u111 111) u128 128)⟩,Z3775⟩,⟨⟨(R u7 Z722 7),(R Z6010 u68 68),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,Z6892,Z1746,Z1746⟩,(R u126 (R u120 Z2809 120) 126),Z4964⟩,⟨⟨(R (R Z1073 u69 69) u117 117),(R Z6256 u28 28),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R Z2024 u111 111),(R Z7132 u28 28),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R Z3069 u107 107),(R (R Z5319 u26 26) u90 90)⟩⟩,⟨⟨⟨Z334,(R (R Z5535 u38 38) u102 102),Z334,Z334⟩,⟨Z1370,(R Z6556 u28 28),Z1370,Z1370⟩,⟨Z2299,Z7494,Z2299,Z2299⟩,Z3546⟩,⟨⟨Z609,Z5767,Z609,Z609⟩,⟨Z1586,(R (R Z6779 u68 68) u80 80),Z1586,Z1586⟩,⟨(R Z2582 u52 52),(R Z7748 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3824⟩,⟨⟨(R u1 Z823 1),Z6072,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1816 u67 67) u107 107),(R Z6938 u80 80),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,(R u120 (R u116 Z2911 116) 120),Z5034⟩,⟨⟨Z1108,(R Z6320 u80 80),Z1108,Z1108⟩,⟨(R u121 Z2119 121),(R Z7205 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3198 126),(R (R (R (R Z5341 u26 26) u38 38) u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z5371 u26 26) u38 38) u90 90) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1146 7),(R Z6392 u111 111),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2186,Z7289,Z2186,Z2186⟩,Z3319⟩,⟨⟨(R u65 Z415 65),(R (R Z5598 u38 38) u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6656,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2364 62),(R Z7568 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3641⟩,⟨⟨Z654,Z5910,Z654,Z654⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6835 u68 68),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2647 116),Z7823,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3875⟩,⟨⟨(R Z915 u90 90),Z6148,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u116 Z1858 116),(R Z7050 u111 111),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u121 Z2960 121),Z5222⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5403 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1206 u56 56),Z6448,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z7407 u80 80),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,Z3385⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5665,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1490,(R Z6731 u68 68),Z1490,Z1490⟩,⟨Z2425,(R Z7627 u111 111),Z2425,Z2425⟩,Z3722⟩,⟨⟨(R Z701 u80 80),(R Z5982 u68 68),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u65 Z1695 65),(R Z6874 u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u53 Z2729 53),(R (R Z4939 u26 26) u90 90)⟩,⟨⟨(R u20 Z982 20),Z6208,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1990 7),Z7087,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3029 57),(R (R Z5266 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),Z5494,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R Z1282 u90 90),Z6512,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2279,(R Z7469 u80 80),Z2279,Z2279⟩,Z3491⟩,⟨⟨(R u12 Z553 12),(R (R Z5726 u38 38) u102 102),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1560,(R (R Z6754 u28 28) u68 68),Z1560,Z1560⟩,⟨Z2507,Z7717,Z2507,Z2507⟩,Z3782⟩,⟨⟨(R u71 Z745 71),(R (R Z6018 u68 68) u111 111),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1760 u102 102),Z6896,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u53 Z2836 53),Z4989⟩,⟨⟨Z1077,Z6272,Z1077,Z1077⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z7142 u111 111),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,(R (R Z3094 u28 28) u64 64),(R (R Z5326 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5544,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1375,Z6576,Z1375,Z1375⟩,⟨(R Z2316 u61 61),Z7508,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3575⟩,⟨⟨(R Z625 u5 5),Z5788,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1591,(R (R Z6786 u68 68) u80 80),Z1591,Z1591⟩,⟨(R u116 Z2590 116),(R Z7753 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3835⟩,⟨⟨(R u65 Z847 65),(R Z6092 u111 111),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1820,Z6955,Z1820,Z1820⟩,(R u120 Z2920 120),Z5042⟩,⟨⟨Z1119,(R Z6334 u80 80),Z1119,Z1119⟩,⟨Z2136,Z7222,Z2136,Z2136⟩,(R u126 Z3206 126),(R (R Z5346 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5376 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1161 71),Z6408,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u43 Z2196 43),(R Z7299 u80 80),(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3328⟩,⟨⟨(R u65 Z424 65),(R (R Z5606 u38 38) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6676,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2380 126),Z7584,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3661⟩,⟨⟨Z665,(R Z5958 u68 68),Z665,Z665⟩,⟨Z1643,(R (R Z6842 u28 28) u68 68),Z1643,Z1643⟩,⟨Z2658,(R Z7831 u111 111),Z2658,Z2658⟩,Z3880⟩,⟨⟨(R Z943 u3 3),Z6168,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u53 Z1888 53),Z7057,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u121 Z2964 121),Z5230⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z5411 u26 26) u90 90),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1222,Z6464,Z1222,Z1222⟩,⟨(R u43 Z2250 43),(R (R Z7424 u28 28) u80 80),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3415⟩,⟨⟨Z493,Z5685,Z493,Z493⟩,⟨Z1498,(R (R Z6738 u28 28) u68 68),Z1498,Z1498⟩,⟨Z2459,Z7639,Z2459,Z2459⟩,Z3739⟩,⟨⟨Z705,(R (R Z5990 u28 28) u68 68),Z705,Z705⟩,⟨(R u65 Z1703 65),Z6884,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R u53 Z2740 53) u61 61),(R (R Z4944 u26 26) u90 90)⟩,⟨⟨Z1023,Z6220,Z1023,Z1023⟩,⟨(R u7 Z1996 7),Z7096,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3033 57),Z5301⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5514,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1358,(R Z6522 u111 111),Z1358,Z1358⟩,⟨(R Z2289 u107 107),(R Z7475 u80 80),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3510⟩,⟨⟨(R u12 Z561 12),(R (R Z5732 u38 38) u102 102),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1574,(R Z6760 u68 68),Z1574,Z1574⟩,⟨(R u121 Z2535 121),(R Z7734 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3787⟩,⟨⟨(R u12 Z771 12),Z6032,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1765,Z6918,Z1765,Z1765⟩,(R u120 Z2857 120),(R (R Z5002 u38 38) u102 102)⟩,⟨⟨Z1088,(R Z6294 u80 80),Z1088,Z1088⟩,⟨(R u120 Z2076 120),Z7163,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u116 Z3117 116),(R (R Z5330 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5564,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1381,(R Z6592 u111 111),Z1381,Z1381⟩,⟨Z2326,(R Z7522 u28 28),Z2326,Z2326⟩,Z3608⟩,⟨⟨Z632,Z5822,Z632,Z632⟩,⟨Z1597,(R Z6799 u68 68),Z1597,Z1597⟩,⟨Z2611,(R (R Z7760 u28 28) u111 111),Z2611,Z2611⟩,Z3854⟩,⟨⟨(R u65 Z854 65),Z6108,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1827,(R Z6994 u28 28),Z1827,Z1827⟩,(R (R u57 Z2948 57) u61 61),(R (R Z5194 u26 26) u90 90)⟩,⟨⟨Z1125,Z6350,Z1125,Z1125⟩,⟨Z2163,(R Z7252 u28 28),Z2163,Z2163⟩,(R (R u126 Z3210 126) u128 128),(R (R (R (R Z5352 u26 26) u38 38) u90 90) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5361 u26 26) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1132 7),Z6368,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2171,Z7273,Z2171,Z2171⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z370 71),Z5576,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1388,(R Z6620 u111 111),Z1388,Z1388⟩,⟨Z2346,(R Z7530 u28 28),Z2346,Z2346⟩,Z3614⟩,⟨⟨(R Z646 u69 69),Z5845,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1603,(R Z6813 u68 68),Z1603,Z1603⟩,⟨(R Z2637 u52 52),Z7793,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3862⟩,⟨⟨(R Z889 u26 26),Z6124,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z1842 u52 52),Z7037,(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R u121 Z2953 121),(R (R Z5200 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5392 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1171 71),Z6424,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 Z2210 43),(R Z7354 u28 28),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3372⟩,⟨⟨Z440,Z5633,Z440,Z440⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6708 u111 111),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2396 u102 102),(R Z7592 u28 28),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3691⟩,⟨⟨Z684,(R Z5968 u68 68),Z684,Z684⟩,⟨Z1659,(R Z6856 u68 68),Z1659,Z1659⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7845,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3885⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6184,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),(R Z7065 u111 111),(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,(R u126 (R u121 Z2996 121) 126),Z5246⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5441,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1235,(R Z6484 u111 111),Z1235,Z1235⟩,⟨(R u12 Z2255 12),(R (R Z7446 u28 28) u80 80),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3446⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R (R Z5709 u38 38) u102 102),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R u126 Z1541 126),(R (R Z6745 u68 68) u111 111),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2480 u64 64),(R Z7688 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3760⟩,⟨⟨(R u7 Z716 7),(R Z6002 u68 68),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1734 u38 38),Z6889,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u62 (R u53 Z2777 53) 62),(R (R Z4951 u26 26) u90 90)⟩,⟨⟨Z1054,Z6244,Z1054,Z1054⟩,⟨(R u71 Z2016 71),Z7124,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3055 121),(R (R Z5315 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5530,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1365 u28 28),(R Z6548 u28 28),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2294 u76 76),(R (R Z7487 u80 80) u111 111),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3524⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z5742 u38 38) u102 102),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1583,(R Z6770 u68 68),Z1583,Z1583⟩,⟨(R Z2556 u117 117),(R Z7744 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3806⟩,⟨⟨Z811,Z6056,Z811,Z811⟩,⟨(R (R Z1813 u67 67) u107 107),(R Z6932 u80 80),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,(R u120 (R u116 Z2905 116) 120),(R (R Z5010 u38 38) u102 102)⟩,⟨⟨Z1105,(R (R Z6310 u28 28) u80 80),Z1105,Z1105⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z7198 u80 80),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,(R u62 Z3191 62),(R (R Z5338 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z5366 u26 26) u38 38) u90 90) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1141 7),Z6384,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2180,(R Z7284 u111 111),Z2180,Z2180⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R u1 Z398 1),Z5588,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1392,Z6638,Z1392,Z1392⟩,⟨(R u62 Z2354 62),Z7557,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3620⟩,⟨⟨(R Z651 u69 69),(R Z5874 u68 68),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1614,(R (R Z6829 u28 28) u68 68),Z1614,Z1614⟩,⟨(R u116 Z2644 116),Z7818,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3868⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6136,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u116 Z1850 116),Z7044,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u121 Z2957 121),(R (R Z5206 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5398 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1182,Z6436,Z1182,Z1182⟩,⟨(R u43 Z2243 43),(R Z7398 u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3380⟩,⟨⟨Z484,(R (R Z5655 u38 38) u102 102),Z484,Z484⟩,⟨Z1484,(R Z6717 u68 68),Z1484,Z1484⟩,⟨(R u43 Z2412 43),Z7613,(R u43 Z2412 43),(R u43 Z2412 43)⟩,Z3712⟩,⟨⟨Z696,(R Z5976 u68 68),Z696,Z696⟩,⟨(R u65 Z1689 65),(R Z6865 u68 68),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u120 (R u116 Z2709 116) 120),Z4929⟩,⟨⟨(R u20 Z971 20),(R Z6196 u28 28),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1984 7),(R Z7074 u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3020 57),(R (R Z5261 u38 38) u102 102)⟩⟩,⟨⟨⟨Z287,Z5489,Z287,Z287⟩,⟨(R u121 Z1277 121),Z6502,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u12 Z2260 12),(R (R Z7452 u28 28) u80 80),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3469⟩,⟨⟨(R u12 Z548 12),(R (R Z5715 u38 38) u102 102),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1553,(R Z6751 u68 68),Z1553,Z1553⟩,⟨(R (R (R Z2504 u80 80) u111 111) u128 128),(R Z7696 u28 28),(R (R (R Z2504 u80 80) u111 111) u128 128),(R (R (R Z2504 u80 80) u111 111) u128 128)⟩,Z3776⟩,⟨⟨(R u7 Z723 7),(R Z6012 u68 68),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1752,Z6893,Z1752,Z1752⟩,(R u126 (R u120 Z2813 120) 126),(R (R Z4968 u38 38) u102 102)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z6260,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2030,(R Z7133 u28 28),Z2030,Z2030⟩,Z3071,(R (R Z5320 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5537 u38 38) u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1372,(R (R Z6560 u28 28) u111 111),Z1372,Z1372⟩,⟨Z2306,Z7497,Z2306,Z2306⟩,Z3547⟩,⟨⟨(R Z620 u5 5),Z5769,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1588,(R (R Z6780 u68 68) u80 80),Z1588,Z1588⟩,⟨(R Z2583 u52 52),(R Z7749 u28 28),(R Z2583 u52 52),(R Z2583 u52 52)⟩,Z3825⟩,⟨⟨(R u65 Z840 65),Z6076,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z6939 u80 80),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,(R u120 Z2914 120),Z5035⟩,⟨⟨Z1112,(R Z6324 u80 80),Z1112,Z1112⟩,⟨(R u121 Z2126 121),Z7211,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3199 126),(R (R Z5342 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z5372 u26 26) u38 38) u90 90) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1148 7),Z6400,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2187,(R Z7293 u80 80),Z2187,Z2187⟩,Z3321⟩,⟨⟨(R u65 Z418 65),(R (R Z5600 u38 38) u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6664 u111 111),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 Z2367 62),Z7574,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3645⟩,⟨⟨Z656,Z5922,Z656,Z656⟩,⟨Z1633,(R (R Z6839 u28 28) u68 68),Z1633,Z1633⟩,⟨(R u116 Z2649 116),(R Z7824 u111 111),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3876⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6152,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u116 Z1861 116),Z7054,(R u116 Z1861 116),(R u116 Z1861 116)⟩,(R u121 Z2961 121),Z5223⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5406 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1210,Z6452,Z1210,Z1210⟩,⟨(R u43 Z2247 43),(R Z7412 u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3386⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5670,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1495,(R Z6732 u68 68),Z1495,Z1495⟩,⟨Z2454,Z7629,Z2454,Z2454⟩,Z3733⟩,⟨⟨(R Z702 u80 80),(R Z5984 u68 68),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u65 Z1698 65),(R (R Z6875 u68 68) u111 111),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2732 53),(R (R Z4940 u26 26) u90 90)⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z6212,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u7 Z1992 7),Z7088,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 (R u43 Z3030 43) 57),(R (R Z5267 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z5501,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1341,Z6514,Z1341,Z1341⟩,⟨Z2280,(R Z7470 u80 80),Z2280,Z2280⟩,Z3501⟩,⟨⟨(R u12 Z555 12),(R (R Z5727 u38 38) u102 102),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1562,(R Z6755 u68 68),Z1562,Z1562⟩,⟨(R u57 Z2509 57),(R Z7727 u111 111),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3783⟩,⟨⟨(R u71 Z748 71),(R (R Z6020 u68 68) u111 111),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1761 u102 102),Z6897,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u53 Z2839 53),(R (R Z4991 u38 38) u102 102)⟩,⟨⟨Z1079,Z6276,Z1079,Z1079⟩,⟨(R Z2055 u56 56),Z7147,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z5327 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5559,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1376,Z6580,Z1376,Z1376⟩,⟨(R Z2318 u61 61),(R Z7512 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3579⟩,⟨⟨Z628,Z5817,Z628,Z628⟩,⟨Z1592,(R (R Z6788 u68 68) u80 80),Z1592,Z1592⟩,⟨(R u116 Z2598 116),(R Z7754 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3837⟩,⟨⟨(R u65 Z849 65),Z6100,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,(R Z6961 u28 28),Z1822,Z1822⟩,(R u120 (R u116 Z2923 116) 120),Z5046⟩,⟨⟨Z1121,(R Z6336 u80 80),Z1121,Z1121⟩,⟨Z2157,Z7223,Z2157,Z2157⟩,(R u126 Z3207 126),(R (R Z5347 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5377 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1163 71),(R Z6410 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u43 Z2198 43),(R Z7300 u80 80),(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3333⟩,⟨⟨(R u65 Z427 65),(R (R Z5607 u38 38) u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,(R Z6680 u111 111),Z1447,Z1447⟩,⟨(R u126 Z2384 126),(R Z7588 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3663⟩,⟨⟨(R Z675 u30 30),(R Z5960 u68 68),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z6843 u28 28) u68 68),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2665,(R Z7834 u111 111),Z2665,Z2665⟩,Z3881⟩,⟨⟨Z954,Z6172,Z954,Z954⟩,⟨(R (R Z1893 u5 5) u38 38),(R Z7058 u28 28),(R (R Z1893 u5 5) u38 38),(R (R Z1893 u5 5) u38 38)⟩,(R u62 (R u57 Z2966 57) 62),Z5234⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R (R Z5417 u26 26) u90 90),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u120 Z1223 120),Z6468,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z7430 u80 80),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,Z3437⟩,⟨⟨(R u43 (R u12 Z503 12) 43),Z5686,(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨Z1499,(R Z6741 u68 68),Z1499,Z1499⟩,⟨Z2461,(R Z7645 u28 28),Z2461,Z2461⟩,Z3742⟩,⟨⟨(R u7 Z707 7),(R (R Z5992 u28 28) u68 68),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),Z6885,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R u53 Z2741 53) u61 61),(R (R Z4945 u26 26) u90 90)⟩,⟨⟨(R u53 Z1032 53),(R Z6224 u111 111),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u7 Z1997 7),(R Z7097 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 (R u43 Z3034 43) 57),Z5305⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5516,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1359,(R Z6524 u111 111),Z1359,Z1359⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z7479 u80 80),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3512⟩,⟨⟨(R u12 Z564 12),(R (R Z5733 u38 38) u102 102),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1577,(R (R Z6761 u68 68) u111 111),Z1577,Z1577⟩,⟨(R u121 Z2541 121),(R Z7737 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3789⟩,⟨⟨Z774,Z6036,Z774,Z774⟩,⟨(R u43 Z1770 43),Z6919,(R u43 Z1770 43),(R u43 Z1770 43)⟩,(R u120 Z2858 120),(R (R Z5004 u38 38) u102 102)⟩,⟨⟨(R Z1098 u30 30),(R Z6296 u80 80),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2078 u102 102),(R Z7167 u111 111),(R Z2078 u102 102),(R Z2078 u102 102)⟩,(R Z3120 u128 128),(R (R Z5332 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z5565,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1384,Z6600,Z1384,Z1384⟩,⟨Z2330,(R Z7523 u28 28),Z2330,Z2330⟩,Z3609⟩,⟨⟨Z635,Z5827,Z635,Z635⟩,⟨Z1598,(R Z6801 u68 68),Z1598,Z1598⟩,⟨Z2613,(R (R Z7763 u28 28) u111 111),Z2613,Z2613⟩,Z3858⟩,⟨⟨(R u65 Z856 65),(R Z6112 u80 80),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1829,(R Z6997 u28 28),Z1829,Z1829⟩,(R u121 Z2949 121),(R (R Z5195 u26 26) u90 90)⟩,⟨⟨Z1126,Z6352,Z1126,Z1126⟩,⟨Z2164,(R Z7253 u28 28),Z2164,Z2164⟩,Z3211,(R (R Z5353 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27152 ok27152)
