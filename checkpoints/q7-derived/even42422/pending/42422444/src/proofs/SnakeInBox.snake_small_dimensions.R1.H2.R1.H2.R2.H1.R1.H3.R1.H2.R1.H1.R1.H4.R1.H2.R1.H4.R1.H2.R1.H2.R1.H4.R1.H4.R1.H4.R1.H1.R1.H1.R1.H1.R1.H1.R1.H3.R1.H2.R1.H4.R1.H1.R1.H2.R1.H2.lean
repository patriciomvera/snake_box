import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s14247 : Store4 := (node (node (node (node (node (lf 90117) (lf 12953460911) (lf 61029942616135) (lf 139646433034292)) (node (lf 647185) (lf 69823216705591) (lf 17114775774) (lf 6124949611188743929864)) (node (lf 12416458889) (lf 4899528773) (lf 3342663) (lf 6124985642184786214924)) (node (lf 12953329821) (lf 8120885321) (lf 1008892084880998428) (lf 855785096081817648))) (node (node (lf 1597575) (lf 1387172460461703188) (lf 2040041) (lf 9371981917422762115126)) (node (lf 2214731789) (lf 7084410014100092207262) (lf 3244303) (lf 7305586267904576503816)) (node (lf 981886983818403986) (lf 1794243) (lf 3482023) (lf 6125039685380314759180)) (node (lf 1315075282931302404) (lf 1810525) (lf 105565330604086) (lf 8191246185913173721150))) (node (node (lf 13221601413) (lf 105015642742935) (lf 958549) (lf 1116998268757803072)) (node (lf 14027202705) (lf 106115557171361) (lf 3178785) (lf 6494001586253917896712)) (node (lf 8117414157133615939732) (lf 1712209) (lf 3408255) (lf 7305631310497920057364)) (node (lf 1433763) (lf 1826911) (lf 15435874376) (lf 1433763))) (node (node (lf 1188989884648439812) (lf 12685107355) (lf 1693419988264583272) (lf 1144037459110920264)) (node (lf 46732801187861) (lf 14295802051) (lf 3375413) (lf 7305766411889671651336)) (node (lf 14966595743) (lf 102762974726246480931749908) (lf 1117012563415990362) (lf 7231844337501482516506)) (node (lf 3288719399) (lf 6510223393) (lf 94562832252972) (lf 3288719399)))) (node (node (node (lf 155659) (lf 864788446912544912) (lf 135805324288199) (lf 837769591081353270)) (node (lf 1187975) (lf 106115691405487) (lf 3252619) (lf 5534689829625983565832)) (node (lf 101165137297544) (lf 44535120453641) (lf 3293521) (lf 7231790286609372577804)) (node (lf 12953329809) (lf 8120967241) (lf 1116978477548617756) (lf 8560181059691454447664))) (node (node (lf 873787397950718084) (lf 105015777091763) (lf 13503584176538181550126) (lf 9150449853951027707962)) (node (lf 3288473609) (lf 9371810785588483047582) (lf 3178773) (lf 675614718278418440)) (node (lf 18143888236557) (lf 1695823) (lf 3424633) (lf 720652913575460876)) (node (lf 10846928735012479320070) (lf 6241869853) (lf 105565599039546) (lf 8560226107782356140102))) (node (node (lf 1105927) (lf 9076653869361651925142) (lf 8121147479) (lf 1116998268757917760)) (node (lf 1812111379) (lf 869299194305118368) (lf 3195173) (lf 8560036922513145774088)) (node (lf 2214846491) (lf 15101206673) (lf 1105992) (lf 7674737328758622568468)) (node (lf 1417261) (lf 69825364451415) (lf 123159530176596) (lf 1417261))) (node (node (lf 221195) (lf 855787295844221082) (lf 16712007864) (lf 1117009263874195540)) (node (lf 14295408773) (lf 56630687899719) (lf 3359035) (lf 8560172030501967134728)) (node (lf 12819095703) (lf 120960574963908) (lf 126454307012636) (lf 7305793443383040573466)) (node (lf 7449468967) (lf 123709958095056) (lf 837764094462738476) (lf 7449468967)))) (node (node (node (lf 548883) (lf 3959873587) (lf 135255501365414) (lf 864791189785149494)) (node (lf 1302663) (lf 106115691372703) (lf 3178761) (lf 7231790284410349322248)) (node (lf 50031738724379) (lf 5436416069) (lf 3391835) (lf 8559955859918876213260)) (node (lf 8265006124671624773776) (lf 12765696388745191374874) (lf 11543314476) (lf 999903583229689918))) (node (node (lf 4630585349) (lf 105015777091735) (lf 1704112) (lf 1144016568389795898)) (node (lf 5436219409) (lf 175926223028256) (lf 3211543) (lf 7231844327605877866504)) (node (lf 103914654638235) (lf 7449731143) (lf 3219847) (lf 7305586274501646270484)) (node (lf 127005875298467) (lf 761885) (lf 139650460008506) (lf 127005875298467))) (node (node (lf 581639) (lf 16711688377) (lf 7986798679) (lf 116554004594760)) (node (lf 12013707411) (lf 4765294659) (lf 3260711) (lf 792708308590264328)) (node (lf 2080595991) (lf 14698586323) (lf 16644104312) (lf 7305703369191469744150)) (node (lf 11879686309) (lf 140202699612319) (lf 123159932829786) (lf 11879686309))) (node (node (lf 95118293082253) (lf 12953559213) (lf 893021) (lf 1117015860944044118)) (node (lf 10256777044239291965446) (lf 98531217821735768159698950) (lf 3408193) (lf 8560181037701221892104)) (node (lf 1318945) (lf 6376054807) (lf 85766739230748) (lf 855785095276511268)) (node (lf 12819243183) (lf 123709823778976) (lf 1144008871808401452) (lf 12819243183)))) (node (node (node (lf 1335429) (lf 12550824099) (lf 66527500755017) (lf 1116992771199664182)) (node (lf 1695903) (lf 105015911309471) (lf 3293449) (lf 8559955857719852957704)) (node (lf 120409073868947) (lf 5436416009) (lf 3244399) (lf 7231817308207136849932)) (node (lf 1351843) (lf 122610245066907) (lf 136350985551916) (lf 936857586492899398))) (node (node (lf 9463472261) (lf 135802102669463) (lf 2023635) (lf 9372062984415078187066)) (node (lf 11879456905) (lf 106115691421857) (lf 3326231) (lf 720650714552205320)) (node (lf 103914654638221) (lf 14966989007) (lf 3473789) (lf 7674539170375017906196)) (node (lf 1035927981531652230) (lf 15101305045) (lf 14227767368) (lf 1035927981531652230))) (node (node (lf 1630343) (lf 11585104751532957909018) (lf 17114783927) (lf 123151745466440)) (node (lf 14161207443) (lf 1630403) (lf 3178801) (lf 936849886690279432)) (node (lf 6375596055) (lf 14698569875) (lf 123154362794056) (lf 7305793441184017317910)) (node (lf 12684992653) (lf 1843297) (lf 139653010145376) (lf 12684992653))) (node (node (lf 94568470126724) (lf 1564735) (lf 2089087) (lf 9372063008604333998182)) (node (lf 10805764233) (lf 126457193447558) (lf 3162439) (lf 5534689831825006821388)) (node (lf 10625756967207516225552) (lf 5839167561) (lf 9150449837458353291292) (lf 936849888703545382)) (node (lf 1450033) (lf 15570862244) (lf 5771952180) (lf 1450033))))) (node (node (node (node (lf 155653) (lf 12953460909) (lf 61029942616103) (lf 116554004594740)) (node (lf 253963) (lf 96111964126363120197550110) (lf 17114775742) (lf 7305541231908302716936)) (node (lf 828750302433935496) (lf 40136939708425) (lf 3457357) (lf 6493920523659648335884)) (node (lf 15100813469) (lf 6510256201) (lf 1116978477548503068) (lf 7305793455477668479024))) (node (node (lf 1335443) (lf 1387172460461588500) (lf 892973) (lf 9372062982216054931510)) (node (lf 3288473613) (lf 9371810785588751548590) (lf 3260687) (lf 7674521149379438624776)) (node (lf 981886983952621714) (lf 14631420098) (lf 3252619) (lf 7231844329804901122060)) (node (lf 11611185315) (lf 6510321755) (lf 12214403126) (lf 8560181067388035842110))) (node (node (lf 11074183301) (lf 135802505322663) (lf 958517) (lf 1144019866924679232)) (node (lf 7674638256168252833928) (lf 106115557105825) (lf 3211553) (lf 828753600028393480)) (node (lf 8117414157133615939724) (lf 6510223433) (lf 3539327) (lf 7674566191972782178324)) (node (lf 1532079) (lf 69825498701915) (lf 16643981384) (lf 1532079))) (node (node (lf 1188989885118226438) (lf 12819325107) (lf 16712122600) (lf 1144040757645852744)) (node (lf 10182981046450943836164) (lf 14295801989) (lf 3391797) (lf 7305793433487435923464)) (node (lf 10671579287) (lf 121510330785989) (lf 10469572636) (lf 7305631313796454940698)) (node (lf 4228259887) (lf 123710025212113) (lf 94563771777068) (lf 4228259887)))) (node (node (node (lf 286731) (lf 1466419) (lf 128108608413863) (lf 837769592020877366)) (node (lf 1302673) (lf 106115691405471) (lf 3285391) (lf 5682263782215928414216)) (node (lf 101165808402568) (lf 7047028807) (lf 3342673) (lf 7305577262904345001996)) (node (lf 15100813457) (lf 1794139) (lf 9150566931048665137180) (lf 882809992917844030))) (node (node (lf 1089541) (lf 101717107957927) (lf 15638077617) (lf 102260353335354)) (node (lf 5435957257) (lf 1581121) (lf 3195157) (lf 5903651732698609958920)) (node (lf 15944730714125) (lf 5436465223) (lf 3449251) (lf 855785093665898508)) (node (lf 10847144907794593103878) (lf 794717) (lf 12482838586) (lf 1044943972583931974))) (node (node (lf 73735) (lf 9076653869361651826838) (lf 8121147447) (lf 1144019866924793920)) (node (lf 1812127763) (lf 869299194305052832) (lf 3309861) (lf 747672312316477448)) (node (lf 2214846487) (lf 123159329751184) (lf 1106006) (lf 8191246162823429537812)) (node (lf 26941055082509) (lf 140202833862875) (lf 139652204838996) (lf 26941055082509))) (node (node (lf 1155085) (lf 12953559227) (lf 1040507) (lf 1144030862041071700)) (node (lf 954848892909928580) (lf 98530627489893313900199942) (lf 3391803) (lf 882780301137838088)) (node (lf 14966579351) (lf 120960574963860) (lf 136349911810076) (lf 855785095008075808)) (node (lf 7449600047) (lf 123709958095008) (lf 8264979109117012951084) (lf 7449600047)))) (node (node (node (lf 548899) (lf 12550856883) (lf 127558852591782) (lf 9150449851752004452406)) (node (lf 1433735) (lf 140200686117047) (lf 3211529) (lf 7305577260705321746440)) (node (lf 85231410240267290920763402) (lf 44535120437257) (lf 3318163) (lf 666609718046916620)) (node (lf 1335331) (lf 14967087323) (lf 116559775957036) (lf 104465953570878))) (node (node (lf 1409392645) (lf 135802505339063) (lf 15570960560) (lf 1008908577555529786)) (node (lf 9731940489) (lf 175926222913568) (lf 3227927) (lf 7305631303900850290696)) (node (lf 121506840682651) (lf 7449862223) (lf 3375485) (lf 6125012668180596998164)) (node (lf 819750800901554310) (lf 15101305051) (lf 12885491776) (lf 819750800901554310))) (node (node (lf 1122439) (lf 136352328261814) (lf 17114800375) (lf 1008922871206674504)) (node (lf 14161191059) (lf 13356277955) (lf 3309863) (lf 855785093397463048)) (node (lf 4228112411) (lf 14295916739) (lf 17046683659) (lf 891813891356016662)) (node (lf 12685025453) (lf 1008928926708908190) (lf 136354072559706) (lf 12685025453))) (node (node (lf 774704907479523460) (lf 12953559197) (lf 1711434936395595868) (lf 1144037459110920278)) (node (lf 84023517546408279781031942) (lf 127007486173379) (lf 3440961) (lf 891787500392595464)) (node (lf 53330676293661) (lf 5839052823) (lf 954848888547082268) (lf 7674737337554715590692)) (node (lf 1433767) (lf 15637979301) (lf 100060390408244) (lf 1433767)))) (node (node (node (lf 1597573) (lf 12550824083) (lf 1621361843598311496) (lf 1144014369366540342)) (node (lf 1695919) (lf 140200551866551) (lf 3326217) (lf 666607519023661064)) (node (lf 837756402579759250) (lf 57729796874249) (lf 3285391) (lf 7305604284502109274124)) (node (lf 1368227) (lf 14967070875) (lf 589876) (lf 999907981276201030))) (node (node (lf 11074084997) (lf 105015642841255) (lf 2023603) (lf 954868679756546112)) (node (lf 14026940553) (lf 106115691389105) (lf 3162395) (lf 6125057697579801018376)) (node (lf 121506840682637) (lf 1695943) (lf 3539325) (lf 693635713857699860)) (node (lf 1433773) (lf 15101304989) (lf 704584) (lf 1433773))) (node (node (lf 1188959098322862084) (lf 1414197357364863002) (lf 16577781943) (lf 136347495612488)) (node (lf 14161240211) (lf 14161600707) (lf 3211569) (lf 999900281473581064)) (node (lf 10805829787) (lf 981901281160872082) (lf 116557292945492) (lf 7674737329858134196246)) (node (lf 103915728511141) (lf 6510338129) (lf 136354877866086) (lf 103915728511141))) (node (node (lf 139275) (lf 35738356244535) (lf 69826438225983) (lf 5460866824533992112136)) (node (lf 12416458903) (lf 126457663250566) (lf 3227975) (lf 5682263784414951669772)) (node (lf 12953329823) (lf 8120885333) (lf 954848888547246108) (lf 7305793449980110340134)) (node (lf 11215908654132681342992) (lf 1605796) (lf 119852807815220) (lf 11215908654132681342992))))) (node (node (node (node (lf 286725) (lf 11879686289) (lf 57731273252903) (lf 123151745466420)) (node (lf 647215) (lf 96114251527134608588390430) (lf 17114579134) (lf 8559919828922833928200)) (node (lf 87970997764232) (lf 5436416071) (lf 3178833) (lf 828743704692031500)) (node (lf 106113677893777) (lf 8120967253) (lf 1144000075715379228) (lf 7674737344151785357360))) (node (node (lf 1597587) (lf 1499191) (lf 1648378493358686254) (lf 864793387868880954)) (node (lf 5435957261) (lf 9371810785588751548574) (lf 3293455) (lf 8191029983444245594120)) (node (lf 1286173) (lf 5436383245) (lf 3375481) (lf 7305631306099873546252)) (node (lf 11611185285) (lf 6241869909) (lf 126456051843126) (lf 7674737355146901635140))) (node (node (lf 13221666949) (lf 135802505322647) (lf 8523817079) (lf 954868679890862144)) (node (lf 1204243) (lf 106115288670369) (lf 3244321) (lf 7231871349203642138632)) (node (lf 8117414157133615890572) (lf 12396644407632502259728) (lf 10470088732) (lf 720657311621971988)) (node (lf 1532067) (lf 69825498701911) (lf 17046683720) (lf 1532067))) (node (node (lf 79174032212100) (lf 12819325083) (lf 16712122552) (lf 1144050653250650184)) (node (lf 14295408787) (lf 116561454579844) (lf 3473717) (lf 7674728314962298044424)) (node (lf 12819095707) (lf 117112149942421) (lf 116558702215196) (lf 7674566195271317061658)) (node (lf 7449485359) (lf 123710025113761) (lf 819749695013699628) (lf 7449485359)))) (node (node (node (lf 548875) (lf 3691421747) (lf 135805189808295) (lf 9150422830154240180278)) (node (lf 1433745) (lf 140200686117051) (lf 3318163) (lf 5903624711100845686792)) (node (lf 101165808386184) (lf 4899528713) (lf 3391829) (lf 7674512144379207122956)) (node (lf 15101075617) (lf 12765696389844770185298) (lf 9372062967922403770396) (lf 891817192172601406))) (node (node (lf 1409359877) (lf 101717107957911) (lf 1900752) (lf 981886979388538938)) (node (lf 3288604689) (lf 35738356162593) (lf 3227925) (lf 7305604282303086018568)) (node (lf 18143888187405) (lf 7449747535) (lf 3539321) (lf 7674737324360576057356)) (node (lf 10847144912193109417990) (lf 6510321693) (lf 123157785346106) (lf 10847144912193109417990))) (node (node (lf 188423) (lf 12953526455) (lf 8523800663) (lf 9150593972437638709312)) (node (lf 10134659219) (lf 869299194036617376) (lf 3162407) (lf 7231916385199915925512)) (node (lf 4228128799) (lf 6107603027) (lf 15033491552) (lf 7305649325995941199894)) (node (lf 1351106279510409228) (lf 123710025195679) (lf 15033172054) (lf 1351106279510409228))) (node (node (lf 3020136461) (lf 12685107373) (lf 1007707) (lf 9150593983432754987092)) (node (lf 10256632915856606773254) (lf 98531217785703672605851654) (lf 3309887) (lf 7674737322161552801800)) (node (lf 14966841503) (lf 990909030104334484) (lf 774704902646890524) (lf 882793495277371424)) (node (lf 1450159) (lf 1013431976714698912) (lf 954857684640268332) (lf 1450159)))) (node (node (node (lf 1106053) (lf 12282388643) (lf 1108013067185733798) (lf 100061330079798)) (node (lf 1695879) (lf 140200686117039) (lf 3227913) (lf 7674512142180183867400)) (node (lf 85232590957989897410068490) (lf 4899512329) (lf 3228009) (lf 7305586270103599759372)) (node (lf 2617548835) (lf 14832853147) (lf 123156845821996) (lf 891820490707484740))) (node (node (lf 2483134469) (lf 101717107859607) (lf 974899) (lf 1116994970223034426)) (node (lf 10805715085) (lf 106115691421881) (lf 3277079) (lf 7674566185375712411656)) (node (lf 103914386186389) (lf 1712335) (lf 3391869) (lf 7231817312605183361044)) (node (lf 1035923583015338118) (lf 14832853205) (lf 136352327729216) (lf 1035923583015338118))) (node (node (lf 1237127) (lf 1531963) (lf 16712130743) (lf 1117009263874179144)) (node (lf 10403111059) (lf 1614019) (lf 3326247) (lf 882806691161735176)) (node (lf 6375596059) (lf 14295916691) (lf 1116994971229945914) (lf 7305766419586253045782)) (node (lf 12684992677) (lf 1144037465621381278) (lf 126458870415456) (lf 12684992677))) (node (node (lf 85771571798148) (lf 12684992669) (lf 1810621) (lf 1144040757645852758)) (node (lf 12282224791) (lf 113263053914246) (lf 3522881) (lf 8191291192222633558024)) (node (lf 10625612834976808796176) (lf 52232641372183) (lf 819740898920677404) (lf 8560181053094384680996)) (node (lf 1564847) (lf 1900740) (lf 102259413696564) (lf 1564847)))) (node (node (node (lf 1204359) (lf 837769598262853778) (lf 1908967) (lf 1008906378532274230)) (node (lf 927837191354318982) (lf 140200551833775) (lf 3195149) (lf 6124994647185017716744)) (node (lf 981871590655615122) (lf 7047028745) (lf 3309935) (lf 7674539165976971395084)) (node (lf 1466531) (lf 14698569883) (lf 15033172020) (lf 114361558220880))) (node (node (lf 13221568645) (lf 105015642841239) (lf 16510501042) (lf 105558888218688)) (node (lf 11879587985) (lf 106115691323553) (lf 3244315) (lf 7305649318299359805448)) (node (lf 6936696433977169445004) (lf 1827023) (lf 3359103) (lf 6125039689778361270292)) (node (lf 1417379) (lf 14832803997) (lf 14630469704) (lf 1417379))) (node (node (lf 9740205138888510980100) (lf 12819341499) (lf 1144050661371723958) (lf 139646433149000)) (node (lf 7748434236364146507923) (lf 1728707) (lf 3244337) (lf 1044936277747367944)) (node (lf 10805829783) (lf 1744981) (lf 123154362794070) (lf 8560181045397803286550)) (node (lf 846773498580074636) (lf 6510338081) (lf 139653412798566) (lf 846773498580074636))) (node (node (lf 253969) (lf 69823350956091) (lf 14093884496544902398014) (lf 5682227753418909384712)) (node (lf 12416376969) (lf 1035941177349128326) (lf 3260743) (lf 5903624713299868942348)) (node (lf 15100813471) (lf 6510272585) (lf 85767678918684) (lf 7674737338654227218470)) (node (lf 1369121227842879504) (lf 15570862244) (lf 123151745351732) (lf 1369121227842879504))))) (node (node (node (node (lf 548869) (lf 12953460881) (lf 61029808136231) (lf 136347495612468)) (node (lf 81605370723245044590002182) (lf 106115691405495) (lf 3187075) (lf 630578722004631560)) (node (lf 101165808402580) (lf 57729796874311) (lf 3244369) (lf 7010429357724455305228)) (node (lf 123705863938193) (lf 8120868937) (lf 1008892084881113116) (lf 8191246178216592326704))) (node (node (lf 1597603) (lf 34638307581975) (lf 13503584176538181550126) (lf 864793388808405050)) (node (lf 2214731785) (lf 9371810785588751483038) (lf 3326223) (lf 8559964864919107715080)) (node (lf 18143888236565) (lf 12249124504285802430476) (lf 3408249) (lf 7674566187574735667212)) (node (lf 94569074278532) (lf 761947) (lf 139650191573046) (lf 8191246189211708604484))) (node (node (lf 13221798021) (lf 7010591510958326464662) (lf 8121147495) (lf 1008911876090413120)) (node (lf 1543675923) (lf 869299194305118384) (lf 3277089) (lf 7305658325498614562824)) (node (lf 1302559) (lf 15101206735) (lf 1116978478555529244) (lf 7305793440084505690132)) (node (lf 102266259734690) (lf 53332690001951) (lf 14227783764) (lf 102266259734690))) (node (node (lf 106507) (lf 12550824091) (lf 136905708339384) (lf 1008922871206690900)) (node (lf 14295474325) (lf 56630151028807) (lf 3522869) (lf 8191237149027105013768)) (node (lf 14966579355) (lf 121510330671253) (lf 123155772080156) (lf 855785094605422618)) (node (lf 4228243495) (lf 123709890896033) (lf 837764093523214380) (lf 4228243495)))) (node (node (node (lf 286739) (lf 3959857203) (lf 135255501365446) (lf 864791188845625398)) (node (lf 1695889) (lf 106115691372719) (lf 3383707) (lf 6124985639985762959368)) (node (lf 1269787) (lf 57729259986953) (lf 3359067) (lf 8191020978444014092300)) (node (lf 123708011454609) (lf 104576584825608357357961242) (lf 11543150636) (lf 936853188446388286))) (node (node (lf 2483101701) (lf 105015777091751) (lf 1900720) (lf 1008908577555415098)) (node (lf 5436088337) (lf 175926223028272) (lf 3162391) (lf 6125039683181291503624)) (node (lf 88521223397525) (lf 6375989319) (lf 3187075) (lf 8191291194421656813580)) (node (lf 88859811120685952352403462) (lf 761941) (lf 136351925076026) (lf 88859811120685952352403462))) (node (node (lf 319495) (lf 16711622839) (lf 8523800631) (lf 9372062987713613070400)) (node (lf 10403094675) (lf 869298094524989600) (lf 3227943) (lf 7305703361494888349704)) (node (lf 6375612447) (lf 6107619411) (lf 15436144742) (lf 7305658333195195957270)) (node (lf 1351139264859242508) (lf 140202833862863) (lf 16643981398) (lf 1351139264859242508))) (node (node (lf 80999653353768227677749252) (lf 12685107357) (lf 1007675) (lf 1117012562409111638)) (node (lf 10256777031044682629126) (lf 98531217821735768226848774) (lf 3350935) (lf 8191246156226359771144)) (node (lf 8191210140627843104918) (lf 6376054855) (lf 8264916049926136627228) (lf 8560181050895361425440)) (node (lf 11879702695) (lf 123709957996704) (lf 1116987273641525292) (lf 11879702695)))) (node (node (node (lf 1204357) (lf 12282388627) (lf 1908841) (lf 1008906378532159542)) (node (lf 1433759) (lf 140200686117023) (lf 3260681) (lf 8191020976244990836744)) (node (lf 120409073885339) (lf 57729259970569) (lf 3162479) (lf 6125012663782550487052)) (node (lf 11208532131) (lf 14967070931) (lf 126455380754476) (lf 936856486981271620))) (node (node (lf 4630618117) (lf 135802102669479) (lf 679987) (lf 1144016568389910586)) (node (lf 14026940557) (lf 106115691421873) (lf 3293463) (lf 8560009900915381501960)) (node (lf 103914386186381) (lf 14027448519) (lf 3416479) (lf 7305604288900155785236)) (node (lf 1035927981061849222) (lf 14832853149) (lf 139650862661696) (lf 1035927981061849222))) (node (node (lf 1368199) (lf 1414197357364863026) (lf 17114783975) (lf 1144030862041055304)) (node (lf 12013723795) (lf 14161584323) (lf 3457325) (lf 891813890416492552)) (node (lf 4228112407) (lf 14698569923) (lf 9060401224) (lf 8191210135125922136086)) (node (lf 11611185293) (lf 1144036915530023070) (lf 136354475212896) (lf 11611185293))) (node (node (lf 94567664820356) (lf 864795044787617948) (lf 1802428) (lf 9372063002007264231514)) (node (lf 819742003734659206) (lf 1035941177349128326) (lf 3547567) (lf 1044909887723470856)) (node (lf 10625756950164884652048) (lf 6510272597) (lf 9150422815860589019164) (lf 855785095410728998)) (node (lf 12819226791) (lf 1900708) (lf 105557948629044) (lf 12819226791)))) (node (node (node (lf 1335431) (lf 1387172460461703204) (lf 16712016103) (lf 1144014369366655030)) (node (lf 1187857) (lf 140200551833759) (lf 3162383) (lf 7231799291609604079624)) (node (lf 981886983952629915) (lf 1794255) (lf 3342703) (lf 693631315811188748)) (node (lf 1351717) (lf 999920078253867162) (lf 102266795671606) (lf 7305793463174249873470))) (node (node (lf 11074117765) (lf 100617327796375) (lf 991349) (lf 1008911876090298432)) (node (lf 14027071633) (lf 106115557171377) (lf 3277083) (lf 738665113061720072)) (node (lf 8117288054694580748428) (lf 14966972615) (lf 3383707) (lf 7231844334202947633172)) (node (lf 1532077) (lf 1008927827197329564) (lf 15033172040) (lf 1532077))) (node (node (lf 9740205138888510980100) (lf 105016045559963) (lf 2039929) (lf 1117015860944044104)) (node (lf 1220629) (lf 1613893) (lf 3309873) (lf 101164197462024)) (node (lf 12819112095) (lf 5704818709) (lf 126452897726550) (lf 6125039693076896153626)) (node (lf 1433647) (lf 53332689952801) (lf 139654620758136) (lf 1433647))) (node (node (lf 385041) (lf 69823350956087) (lf 140204310257855) (lf 5903588682303826657288)) (node (lf 12416458901) (lf 44535120453701) (lf 3293511) (lf 6051198665889813790732)) (node (lf 123708011454623) (lf 8120967255) (lf 981870486714122268) (lf 8560181054193896308774)) (node (lf 1369129474381430800) (lf 1892455) (lf 136347495497780) (lf 1369129474381430800))))))
set_option maxRecDepth 524288 in
private def p14247 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xdaa430c35106d9096e13e825a85af0fdc1fa804705ae0b921d2c1f5054d0d361d2834c90bf039c1b5485d840610c21c8c339069202721a6c34d072113b602784ff100e1fa4250800b03550e6600b81a68507010403a4187867e056c42b8399030e0f4a0f1c1e3055a1294276828290b700c4181882185da208402e4783861a0c543c1485982c6035408d48578732036a122c401084901be037824502ed215605c8853807a1ee2428c157044e03b2097c0cf02b604bc08d484f808201da426c33907a9212e1de84769093116424042db85b610f23f5c7eb0355211e113880909a206a209dc13b00e90b0e1618476908b0dc40774843832a204c3f581a8908301540b4809c857f0afc23b482980aa20a241fc09b069520f605e87b5069520ee0b682a085170a2c04e44c383e205b441240cd819a03da24ec04705c9091624e84c2847b091411e843c90730cfc17e483785a620d619f87c49067083c12b4831844a0a82413c2d30f89206607784af0951205e1ba80f2901f007c0d3480d807e01d2402c2d105d900e601c80748feb0ce41a547ef8556094a3f3c0b700ed1f8e16b843c8f77016c3f687bc8c9304e409d8476849702fc1a54247848e10ec1254617900a0bb229dc3330fdd14de02787e6890f013c24342a588d60a9229ac0450f75017e028805e8a63052c3f1452f83c62032291c1e71031148630b86488a3f0164413451d8296203a28dc32b102d113e02181a6888311ac227405b8096016a030c04b00c10176025805c80c7012c031438d88da0e32089c069022506a602781a8822b01a408a42ed80a20bb2037c06700dd0bae02882ea85e3014417842ef80a20bba0d7c04f035d06ae02781aa835b013c0d640f3809a03ca077c04d01dd03c602680f081db0134076422188860882111c44304450d862208360843f110c10f4461887e118212bc46f04ad0e462368390871f11b41c7425b88de096a12cc46f04b1145e29b85348a2b148c28a44ad8a4612b224fc52f093d13de297851689eb13dc27a44e789ee139a281c5210a0513be277851e8a1713bc28545138a261472265c5130995131e28d84c6899314c426444738a7611ca29ac53508e514e629c84728f7b032c02687f481930524064453f888614fa23ec46b08f9193602c864c8367015c0d941b780ae06da0dac057036906e602b81b881ef015407b42f980b20be217dc05905f5139616c87bc80cb00ec03244d781762002064c0690192049c08944cd89ca148426b413f8152133209ec13f08ea04f2417c03901661ee2404c153009e089c40442fd80b20bf2416c80309db144c276482b88ea0b1a25dc52f097520a60ae809c8947022c04783d6810f128c043482781820cdc04e48258182208e19c809c904313e42484487890e021a40fc1ed01391fee04387fb01dd207602b81ef013920660a980691031206e11384d29033032c11384fa902f012c18482ec894f129c0434815861e12260258488893f127c04347e78fce06aa2cfc27d0b3d204e025802f00b50b2e10182ca9023125426e480f814e0784269480d855a07fa3f7c47b084d134e02588030a26134c0d4800f000a1fba401c04b093212dc4014487890e06b2280c4ef0a01075e01f81d7101706640d34809819603b23f0c0570fc11fde21f87f68a5309f415744eb8a6e13aa17ac059066e0b4c17a44f38a5213ca3fcc46108e6149c29b85348fc307bc3f047f7888a1182295c5410a2314dc28845298a5614a2252c4a5010d143629b850c8fcb110c107822088fb11341e2847c8a7f083c10f453d8a7e14f43ee44cf8a46133a262c4c5092b148c24a44cd809e133227dc04d010e1fec07944e98a7e13a2266c02d00b51276298849c891b1f940fe42a5854a11f2243c7f9099d017e26684d3090e123424884ff00bd128625080868913021c24f84a1090e122424884fb00bf1fdc02f48078a4613ea402c4d30a2613fa401c05b000603b2400c03b0f711ffe19a809c8ffb1fec043448b8916021a259c52309651fee25987f98a461282245c48b0945137e24684de8fef001c17644af8a5e12ba3f1c04d005e029c25fc05b010e1f8c24844b58a3612fa245c48b096a03b23f5c7eb09991fd60a880ec8fe714bc26644f98a5e13e23f8c08b0411134625a851b09a11fbe076805b0fdb12bc3f5c52f092112ae29884aa8fd3123426947e789a6021c24684a483f707ec3f2c08709b21f8e297849e8fc3065c0d947df803614ce01381a6891f00f43d742a58a7a123c299847285470a9404b82a288cb094423247dd888a1f5a3edc52709c714dc27147d9849e1192227c44f08f91f5e235847c8a1f14fc28747d5817a0822100c207040202723e9c27308ed1f460fa81c68f9f005c01282e48f9b06640ea81c68f970a3413447b785b21eda3e4c08b011e0f4a3e3c27108ed1f1602c82f48f8713f43e0c51b09691026204843c8f7f025401447bd80b20cec17a47bb804a03aa032c053017201923dcc05300c91ede19d83228f6b0f9c23b47b387c611da3d8c2d50f590bde19b805905a60bda3d7c053017601923d6c3350645193619b82f48c8f09d423b463f88e6135c29085388c3b14fc29e40db81b604721a9c35306aa00a230bc61706fe0e0431f46178c7a0e2432346158c2e18541c4861c8c2f0dfc1c086168c931924326837d0c81) (q (ReplayFast.packedGroup 6 0x9bc08e401f8146008400a801f07760ee4172801d002a03ac02c805300ce1a4c18a874680cf0c341808690803f22fc051801f0782019c0fd813501fe0c2c035805900aa155c18a83190f4a1d6c1b383710ab50c2e1e0813500a6155c186830506de0c042ad83670dc904d607f83ee8147007c051806703f60c2c26d83c100a60c141b783e90aba03fc09a44db80b2014c1e080550dda1a841ed837107d21572185c05900aa0c3418c82e70eb5028e051830d003e0c2c45f83c100b2015426d87a90e61136e173801e891b11843ed8220889f02a40f0849f0ff61244001805a8617028c02c801f00aa0c343a982e786e2152a051c01f00b2014c17386d706de0c2c36e805700a61b0c02c86d701461b7a173c8bf003e0b9c1e087a885cf007c02c805500a61a4c344837506161a6402980570d1e0164349869b0147107405142b588ee0b041f541fb80b207ec18683190e9107ee02c80530d2a1a4a09ac3dd0d69028e203855e80cf016403380a1861a0c643cc406b8782016402a80530d661bd435083710ab9007e00f830d0d1a153400f805901420c5418c87a500d61e62050c54d0d1a007c05083e500aa014c085801f063a153434680a107ca0f8c02c80a30ede04d423b82b503f61e8a15ac05500b21d740a580a700ae1d8c3bf41fb856a1a2c3738252826b015402c875d014e015c3bf82250a3a1e24112805900ae1dfc0498089049a082423b81db0f561dd40f48842814710842a888bd0a95028602c879b062a23543d3401f8a9a1a3402c8053003e019c05086ed062201ac37140a180ce014c182830100d61b92037c53d0fed01ae46980ff07e1019e02c8053006b1b5c18286d8803f1a342a686db00aa014c1f2810b0a9a1a3436d83e30f2e016402980350616235c341805300b21ecc1f286b3006e024402c8053003e113c1368275026a151409486ac806f105c1fb403587c600d402c805700a6235c34186810d0a10744638686806b0f9402c805700aa014c0248067006a1b1c364869d0d5e0c0421583730296028436286c10d960fcc0f2833108421aec3fe81cb044a1fbc0fd403587ca0164029803700d61acc37880a107e610ac35e86cf032a00d40e581e1034207f426484da80d7019c1f2805500a6012403586a70d6e0dcc0a580a10dee07a4198840700dd01ae1f283f30856107435483730abe019c029804905ce101c35c86d10d7e052c05081e10396123201bc3e500b2014c051842b00d600dc37184070dd500de02c8053060200dc36740a380b2014c37883010dd101ae1f2805900a610ac03586cd06021b3a035c06b00ce016402a80530092078405180370dc61a7c35886eb06e6052c198806f8ff6234400882f0806f014c03580a300b2015400f8301006e1a84359814b10ae01bc0e481cb089e1af242bc09100b2014c00e8015024a04a407586ad10ae21b246cc1f9085d235e044801511151b9e22984628db7016402986db0dde0c0437388d58f52234e010801506ce0b923d4c0ff07d51df610982688ab3016402b85590ef91dce18c87728e970c6418e87a88d1b1a3402c874b0e92016402983190d251d2e02980590d1a1d2c02a86970a99222e44584768d1b0c34346469787ca041234ac3050d291a36029869700aa1a243cb88d30d1a0c141b9869507ca1572469c05300aa05c408248d189fa201c3e084a1001203ba3cbc3d90a991d8e0f3881a8e4b0c0c3cb471b8e361d8c09587248e3704b4093871a919f089c0f387fc919b015c02c80530d8e07a437946ab84fa1f72345c09301220ad4154467f8a4e138c10f467d8cfa1a3433d81290d1519f633e867f02561aaa33ec12d024e19f2465c7950dad208600980051041231613788c4859f09c410182ce854b0e8c152479586120c4c3ca485b85a2216a2acc05900ae014c18283190d8d155e2ab855906f215722abc3770706155a464c81103f91aa602c805500a61a8435488c7880e153a2a6c54b0a9a0df42a440f3835e1344079454389ea150a462c3b7022e0502461c1d1041123061db8476917f0254044834a917b0e042a448bb83c214da02fc05f035522e6109826d04d122de0ca88b583d206aa459c40b111922c616a8322915f116424147b787361eda456c0d901ed13560d584d509de109244dc89b084904d609a80ce9157015c04e486984d611da097c35107ca0e7c09788628a73057c440450387ee0fd40238868864f108c03685390a060c9a454c3a307860e32453c27f0561229602080788fd71fac02e48a384e6212a450c3d30909227e1068220913b0ecc23b489b8a26129244bc52709c614fa3b3c8970ecd2266273889883030604164471d825a049c38e48998a5a118244bc72b02521daa44ac1f3033606d2449c7ed01d922460f7888c911f067421e488d832e06d2445c7e704ea01d2444c0bd058a0822051c0a3015a19fa37ac3dd07c21bd2443c16504ca046a442c1ed03a2220e0cc81c68a7b14f4292452b8a560e3a089c0bf016a1c32065c1510196044a440c1f5013921fe06380cb0df51fee02687fa90fb011c014487b88b610f243cc09b011e06d443bc0190f7121d60b180d501ed21ce19d82fa8ffb052c3fe80f090e3059413281f5054121be13287d090db0ee41b440cf819e046a435c04110d30b54172486788420fda432c20d09ce087a431c3b506a2) (ReplayFast.packedGroup 6 0xb9a2eec4190bb9188e04d86228ccf18fc32fc47704de221403b83270032196e0f681c68c8b19142f4465588620d2c04681c68a97022c2a5463f8c7e0edc2f44653808e0fd2328c41d085d192604b87f08c8b221431c463f8c420edc31c81ed0412023c405863b80360c8a31cc3fb0c530b540f683230c47023c104462184e60a2c139884b044117a617385e88733008c1cc461385aa00a2306c2d50c170b9c191460985aa0fea301c019004e0c9a2fcc077064e0c8c00c809b038d17ae0778009093d17a603b83228bcf080c0ee426384c6157216ec2dd064516de01f83fa8b63060c1f54137826e075c1fd45a98c7209ec31145a784fa0ac20b7c4070bb503d607a816e8687170c1a185d68b43116c10a843c81a7034c2fc459f84fa18222b3c5a70b6209ec2db45498a92167c2d041378ace21ac427808f1162213c04580b5011e0ef42d483f106a20ef41ea839f026e11da10bc5e70bd60df42f44215842a085a2d4c0410fcd042e0b5810a842f085c014454984fe0a042d44015802a1522227c04f089d17e631482810c25159e13a884b10d5158613e827f0c15034e13f827d0c19034606880d30879093e22a824e8abf225c3fb455d88ba10f22adc4470ce90a2e1dd847685130a2414545598c760e04322455788ba223a2aac48f07dd0aa60f882a8871f10dc1c7452b889a0d3c1e4852b0fad11961de84650872217a0c0c2510301154619e83d28a9b0b6c17e454b81320d2a299c09b114112ae02384678a660b92127c24f08cd0e361e0838c854f006401382e4844312ac11082a70a9512ae2a884ab0a991546333866d0702194a2a6c65f06f219c22a5c66906fa19522a3c4450896111c310454586fe17e210dc33d07a908661348219043600a229ec37f07121972297c26f08ed147604c811c89bf10741fa44db913e037c43144c98762159a1b6c3b506a2011c021836c897b07e417344b18a2613fa21ac4e7086a087a159c2b3086112b61bf860289570dec1c38658895300fc03c4493882e11e60fc84328893083410f444185ba10f203bc027003601da1b0c86508e50d7e1358213050e09a21aec20905cd073e31f81ce80ef0b5403b432785ca0fea18ec73b0e8a04a4389430b883a0fda173c335086107f60fe8360858b1fdc106867e856707e4159424984920b060b180d50239097e235825e854f0dfc1c48650819b0334085429382b6027212fc5170a4e1fda122c04d0ff908861c1838506ee196a0fec437044107ee1d8832682ef029c0bb41db866209120ecc1e7108d04e605e8138825f0ee409741cb815a14ba049c167012506e613f8440835309ac3e5409183ea02420c8c40700bd05560cb81b2827f0a4c457413b83de06e209cc2c503210336066810c80bf208402f4135808603aa098c3b906d503fe2288449089a19e2071c45b081d02ce0ca81e7035100e6059803881970d441cf40c7854e212415040558776191a019c1ef0369007e20388b4802b00cc00a801f061a015402983050d46153406386a506de152a063c05500a6037c34b40a38922016a04ac1951175024e1cd811c812309743e64077834e0fea039c22510e1019e21382bb00cd01ae3e182f080930d6c21e4033802a0dcc2a5402d82b200861ba80ee802b01ac019801f012a022402c8055009200543a883190f0a0d2c1f282e70f0d005603b806b003e00cc0168093018e028c0488559027e124c25580890042005403a82e5024a01ca051c0df00b2032c051874a819700b402c80cb0ab204fc24984c907e61dcc07183190e59038e0ca81cb0341032e06f80a38042005417288630f61024e054802d00b2015418c831d0eb6016c3ae849909be024438a805500b2015c3a781e107e607f40e5874c8123022400a813b111501de0358033003e016403b804900b21e0c02c80950112015c02a83150eb21dec063813f092212bc1a5805900aa1d6402b877b10a21e7c3da83e502621e9c3b481551089012602c80df012a02443a5883d07ee076c02440918856025402c8021002a01dc1728863064501de18c83150f4901ce1ae80e280d7015400f805301be0412024c015101d00ce00f80490065019e23c82a88067014c02c8021002a00cc1ae835f05ca1b8a019c05300b2037c03380330d06022400a807500a6016402a80330d06037c32481048067014c02c80550d42031c01986ad02a2206404940338066014c02c80550d42031c02b86c70122007408e8123024a038c25484af10a20994370406790c6156a024c01f00a6016402a86a10dae037c01080150a9a01ac376837107020de418886ef0dc6028c1f880ff00921b8403986ad00ce218c172407380a6016402a86a1018e015c3638851096212ac03b8089002a024c34181d900e5024e019812b01c501de029805900aa1a8406381250272038c0198682809304d4160805300b2015435080c70126024402481310d5a01a403b82a1054e08941e588cd0de6032c19681390916029434140cb849e15842a381110aa901de029805900aa1a840638089002a095413680770d0600cc09580cb01c612b425e413181220074098413580a6016402a86a1012200740ab81510dc21ab4098c13104be046a07fc4770147008400a83b905c901ae00f854d01be01ac0298055020901ae029805900aa1a841f283710ddd019e048801d0246))) (q (ReplayFast.packedGroup 6 0x1ae1428101020e08ac11b806b05b61b7c1fc86db086501ae08081070df21c2c1428237112a0ffc389806b081d0a1604b81b3011621da035c3310116214c384822502021bf4377870d00d61c1c14280ad0de310ac38146ef86620b4405782ff050a0bb438384fd02ca05b43e0887f0c761c3a298c5310e051bae19886c28dcf0dd4177453188561c32142c14703d60cc412283750e1e059c37d887f00d2122a122c5e9048a003600682f107fe22520aac1550e2219ec05380971166223438583ff0e260cc442d83f30e110556389867b014e1c1c0a380970dce1bac37d81670e1e11ec2988703050a072c11284dd02aa125440986fe8a6319ec05386eb0df6059c37385310aa7089434145318e0e1c3c23d8333014e051c40185130a760ffc24288910aa614c437f4285814e0ab441682848dd71b9c0a3867b00d21ba4385840106622052374c2d901321f12373c0970cf601fc0f581e50e0e1c0c0cd816902ca1be437d82990dfe00bc3dd822503650a663f082991109028e24f800501451b8602c88808d8f05a407b43f981720fe43dc463f8d72142c25c43f9807a00ec1fc41af817a20a2078c057047e10f43f180d906a60d6a035c1f70176040437e814b091e1ee431f870900321c3c16881b506ea0ffc03580f081e7100c389400f82ae0134113800b094213ec267800f035d002e004800b01e517ae0da8027011e0bf2077c8730e15004e1ba86c68023004400980ef09a206aa27fc4fd09fe1f043f480ef001e06aa283c64d0e1914162838505096617aa36fc40b10f20bf236bc05301720272092c255024a046a07cc0f90dae1b7607d870481f303e436f86dd0e191b7e19586c28daf043411a87010cf608940408329021a08e411682310e0e1b74386832b06321c2c031854d09220ffc36b46dd8956043411c822d0da21c2c36dc2db0c991b5e3f986a28da30cc438946cf8e0a08d438046cd8fc621f2365c705046a1be2364c1e50e25014602883448d8f03dc37c451b80321ee404780270f890f1e055805c848308d4382405186120cc428d82ef00a20f1c120870e8d8b08bc38246c389ca1c2a28cc7bd0df5142643886fa835b06b424387f30002028a080c1010e09106e20d84d70e19106e0f48407066202c4277867b0e0a040437e86b90836142228ac4070662201c26782ed0026007a277c0b109ab07a4258c3090321053e056814f08060784258800b09a912c60f0804f1135129e000800b0fd50c1e40d86f884830cac1838519100e0bb400982d104821c22183c1e506561092120c1e506561a3c1cd86fb02a6054438386f904821c0420384d48483090435e870480a300340f280b10656014425384ef084a0ffc20388950e01076e0f28401060e0cac0ed84b08837144c21241db83ca100419581db0a3210920edc1e501621004183832b0a2a106c0ed84f70a0a0dfc1a246c18e0a1afe07e830d0cf51af607d86fd029221d437d44ab81fa1c121b5c40705a20cc4178414584ba09d43e8407184ea01c40a240cf86d6185c06740d381a612aa0bac0a702e91aee0a5837301e11ae619583e1060a0d1235bc01b05f91ad6199849e8d671fcc35940eb808a03aa359c4911025192e0be83ee8c6f05f41f5459f84fe167a30fc6370c3e09ec32546a183da10ba1c9c3930d1d06e635081b88d6310ec20746af82561c8234bc71b0d2d1ab6013802504390466014811904310eb61d6851683ff20440ff46a98896226422444b189620bba353c0ab06251a961a4818b07e119b60b3866c84af0ed423b411d87660eec08e42118502084412b412d825a049c38b46a383ce06b20c8c33103211a862a188a68d3f0fa405f83ea8d3b1a7409581270e451a7638c812d0ec11a5e34b870a8d2b1a54380469b8c9a006c3dc46998e6a04a439f46978e8204a439b46958e6604a439e469383da2092348c88f038d1a3e19e88b08d1b223c3e8468b877211da344c2b708ed1a1e1dc810d07d604141b5824d02d622b2342c3b907e11a0e0cd868183e606ca33fc4ed05da14de00680130a6d12c625884248cf30ccc214467587660f2c1cf46678152232402e465f808e10440d881a68cab0cf4191417b82f60a4614882cc8c9f10fc1d8825e859709c41654645808e184a31fc0bb00a605b4411417787ba053c0bb42b9857211da31dc159102d01d605b83350c7601d2065c3b5019518f62a185a68b630cc40ca85b08c43080c2174617877a217a22ac4550fb114ee0f5853a8c13013c467448b809a122a0f1c14d03c517a602688d08b63101c30b801e86270c4c018805c8b5303843f2455b840210c2297c04505c90a5e14b82950139037621c843b01b90d5617083f483070d441aa8122826f060c1de81368347068c1fb41378c8e04da255c5a90c9d060e09b827508ee0eec11040ff81fe156a09ec1ed086104de09b86750a5d04de310863f026e060c2f4865f07f616c4218880b07ca010c09e41838c4218fc09b84ab030617a22acc55906f60e1c31e41838c12060c09ec3eb073604f22f4c63f0cbe17a2310c52f0cea1952297c52f0c42191231cc6390bd1083e10786668ceb039c43146718c4610c2297c63f0a5d18261fd80450c1119b60b682688c131824193466784fa096232ac0770cda199c338826f0cea066432a467584de0c9c00c86548ce318fc23b466d8cce) (q (ReplayFast.packedGroup 6 0x7400684fa803b0a6438181ef0039003e0058701044a008c340400b80661c0c027870b0e26101c0f680070df205641ba801f0df6058c010806700f6002c00782250e0e1c1415d82650541019e019870303da007403340338e260a6400386f902b2013c385837502c6101c0194067800e1be40b18159009e1c2c1ba80c50ff500ce276853705e1007e38980330e02001c37c801f00ce1c0c14c80dd044e07d4383406783da007e00e804f0e160cc40198701000e1be40a88069009a058c25287e900ce1c0c04a801f014619ea033c0070df200cc38080dd0e0a089c383804f0e160cc40a8816300d20134252851301fa101c010806681bb013c06e870a81fb013c3858331000e1be40a8806902c60314112848b003b007406cc02101f900ce01180d902920a64019870282a707dc36281b281b30364388814900d60a6429841498aa6013c385871301bb0cc400386f900d20544062816309150366087804f000e105c06e840e809f0cec02740d7894e121a06ac225036d013e01287c4800f1c4c003804f016707b4381404f800e026c06c80d7004a013c38080b30e1605a417e40b3809e1c0414c84ab0cf60cc438280d50df605240348163004608d40db83ff0d7e122204ac299080e025420d86fe809f009405982990292013c06a86fb00d2058c2508007013600943e2870b0d8214520a4c0070136023406a86fb02c601f40a481530dfa1c1c08081f70e2619ec38081650e1605b6186819082cb0084370400781b2035c012801d0042001c04e816d0e16059437e80bf035e1c0c17e849308121c420b2c16d0e161c4c0128165065a141a0b2c0d50df605240b6870b02ca0ffc439416582ca1c0402780d50df601a40b1801d0042001c04e809f094a144c212871282db1c4c00e8021000e027404f81650e02035437d8163080e0cc40bc86fd029205b20bcc09f0202044c18281910cf505b6360867e822b08c43824007800e01ac0434007800e1c1c08a870504621af208ac32902ca1c0402780d50df601a40b184a50a261c4c19d870b080e1092003c01d0042001c07ec09f00d603be04e8087866a1c32003c713010e035437d806902c6054c0b28701009e03bc2528513004a001c38780fd080e0be438540fd88f6058c33c400781de009441c870b0e0a05943808407009e035437d806902c6054c2508495100e03f435f80070cf503be19880ee810f1c4c0b28701009e0354012816d08ae021c059c32d066202cc386408787fe1c4c37d815300d2058c25280870a2612d4263842908f61c3c19e8153018a0074010809d07ae0f541c583d90316045437e827d02f105b606c80d708790596120816482d3103421e41638e26058c0ef8023036607ac38386c502c5059601181b282c71c040b0c1e90e25057e36e86fc82bb009c17c415587fe05540cd870082ab01ac0c9802103d207b40cc833b0dfe1b5c33d86b30355051e0ab804d00d605540ae8491092a12bc0768009028d057603583130e121f8c02e830906361c2c388840b05f105560ab804d00d6000400180ed0966051e389832d03d61282057c0a700b902b605d833901161c2c01084d70dfe02b438188550e12207416883010e0216c438940ad891e022c385870905a20c0438286c902021bf405680fd0df2052c1b986d1015317a4175408b85b220d2042c02103be079436b870280430084374870a80d702ac0578284800f017400382ec8043021438680210df2057437e816b0e1e0f7c1f7830506de1962010c0850e1a0cac035870106e6008437e810102b6057c33d86fb0e0e02ac2914021810a1c34057863f00d61c0435d802105b5021605480850cf6022c247810790020ff2059c64d0e1502a6042867b02021bf4035870108561c0c0f080ad00d61c040aa870f020e051c03480090df6058c0b286f90e0e02a411380b282ab05540b586f882ab059c37d816d0e0e01ac3808227101202ce268870700d61c04042867b09ae02cc37f4147810a19ec0358701009e051c04387c109561be40aa870f02da059c38388090df50556042867b02021bf40358701015221fc0b2870706e21822054c147108902160358701009e051c042871101521c1c0af816502da1bf437d870f014e01a40aa870b020e10ac17a87030e12078401884be82ab02a438381650df601a40b6870f02d21be4042871100d61c040a3832f06ea113c37840a9810a1c4437880a90df2057437e80a702c61bec034816b0e1e01ac38081e7009e051c0e587130d6a1362054c06b0e02021438881470ec602a4378408580d61c0404280a70dfa05740ad815f0df21bec383822702aa076425b87c1000a1fa424b816107fe1a8a042c08500d61c040a384e50e161014187867f03ce1c1c01087ed00c502163898081010a01ac380814706661c3c0b5816d060e1c1a16dc2270e0d0a6605680a9050b1bf4080867a8043051c0b4816502da1be443f80210e1d058602d806101560c5c187870d0e120bdc385415582ba056c28c86f880d701ac341410786661c4a035c24100d61be408386fd02be1c1c0b0870f02b61bec04b819b036a06cc1ff82250e261ef425b85130a75041e389867b014e051c3758553020e0004001802f09161bfc0f2815505321c0a083c553014e051c083805b0012224a083c04b028e029c2a987bb097e1bec0f581650e0d) (ReplayFast.packedGroup 6 0x1c4a000c00f0df2000c019800300be124427c800f0df2054437d801d000a1c040008057000e002411d824300261c2c005819b110e21bc0a281dc80170034089808d0112001c0cb80510e12002c0274013801a003c37c81590e1e054437d8873030e05a2004c00d0006003c37c81510df600740038887030a21c2001c01d000a1c04000800f0df2003404f804d0cf6012c25f8003005e122c37f822500a5000600786f9001a027c046804d0cf6001c01080690106000400486fb00b6066c1328887092221bc09184af072a03b403882b910610016006809f00b21c0c00982ab03fe003404f804d0cf6016c02f80010009004e02c8703003a003c37c800d009a19ec02e800502961bf4089806100261c2a030c00f0df2056438781510f6e1bea02fc00d001e1be40a586fd02260564387809f009a19ec18980630e120c1441b870a800b0164381800f0df2003404f808f009a19ec025849f094212fc2278491099e001403181ab05d20ffc17d870a80bb003c37c800d013e013433d806901061bec03984d280b3007400786f9001a027c026867b017a1bf40a584d30e0a089415d805700d2142202bc00f0df2003405e86fd02960304386809f011e013433d804b093e12fc248803100c61c2418488270e150076006809f009a19ec00786f90e0e055c00e87630e01014e0cb800d003f02340d9401d8d061c1c00e8701003e01a437d800d011e2254382845b045610f41ce82dc803f089400786f902ae003404f804d0cf6012c24f84a1098212cc00f800f0df2055c006809f009a19ec025800700421c3408980c10dfa1c0c3de82ad03c61bec092817480a3065c366401f809a007c33d401d801e1be43838157001a027c02687630cf5003e003802101ee1b3c00e870b001e014438181e1009a19ec00e870b000e008407b80f9001a027c360805e80a3001c01080f700a204543834051803a1c2c003802101ee03e411280510e02003c006809f009a19ec0f380bd0dfa0534060870d0612035a028c0070042090407b401d800e008407b80f9044a003404f808f009a19ec00e870d0226030437e810d0e0608d41188239045a1c04383854d03c205341ff81ac803b001c01080f701f20894006809f011e013433d831900a21c0c05e86fd021a00741188239045a1c04383854d03ce05341ff80d680a301341a0800d03f21b74061403382961bf2006c00d0d85003e2038712801b1c4c026867b001e003438081e1053205b2009c4ef0e2500360f98057004203bc006800f068211e2006c00f001a1c2c44a83ff0e2600cc026867b002600c4017870907e61bfa019c32b009a19ec18482990922126c27c850b00a1003e381800f00b2008419d881e805b07b4461400f8e16003c388842b0e261c340168701083a2252016c1e9009a19ec03584b080270c241e34011832a00bc1e381a109961262007c00f07fe004438080130e161004389401383de0134016867a802303cc007c00f0a9e003c02c8057082e104a007c7130042003c0088700801f003c389841700422074019870b0d62021c026867b061e001c03580130dfe1f840cb845b0d9a1c2402780310a02126c1e34033865207bc00380210a3e0cfc179870d0e1e00cc01581550f7d00ce026867b03de008428f870d063601ac1e3849b0a160f6c1a2400f809a19ec0298701006607bc44886ff001e004c016870a8027013433d830f005e0ca4003802100ba124419e84f90e1e0bbc37386cb0025014e38980210023207c0f4804d0cf60ca4007801106761c2a008c30f00bd003e026867b0022003a026c713009a1c4402984010e16100c38083ff00c202342f54061809a1c4402983ff08021c2c20187010f7221e435b405380a61c34026848f0176041a029c0530e16013438881db07f21c0a029c053066e013421640538042014c38080610e0602e440e406180a61c0428d807b010a040437e806102a61c1a030c33308f6072c21384f709b1014e04281010dfa022c38780670e0e014c38180610395014e02980210172207a033c333009a1c4408086fd0042053c38181f10dad0186029800709ba133c0d588b703261bfc16c803b0051013638980670e061b24030870d00d6040437e84ab0df2052c026832d09ca1c2c35c83730a0901f6205887905f5019e38988550e1212ac37c806706e60dc4385807b81161c3a033c0610e1a0c4408086fd07c20cb403584ab0df2052c32c83ef01161c2c16880a9067a0212030c6f100c202ec34d40618d920a6438984ab0df2040437e80ad0e1e0ccc0a5870b0f5e0dd400c803d0bd21c241b582d10e020bc41ff80d50489013e19582ff100900b619d802d004222aa019c021103a00b609d80c10e1a007e382801d844a08d4117823704561be40a387068023029c0af400f85321c0c035870d0042003c28f870b0df20dcc37c82990e0601ac3868021001e147c385830f010201f403f801d0e1e209402b8701080a004427f82ec803b1be414c870300d61c34010800f0a3e1c2c1878081003a03643738057080a1c0200ec30f09fa14043e0849b005a000c030400d881605740da4007804a013c385801f0df6001c194832f001a1c3a007c2990165001e003870f003e1bec012833d001b0e6c191400b87fe06d2003c04f0e16031400386f9001e18ec25c850100161c040ac837502c6)))) (q (q (ReplayFast.packedGroup 6 0xfec01681bf00560a8c0e4830b0f6221cc008878f0f1a20bc42a8853060a077425181af0099044e0b9845f022600b40df802d07f606ec063c2d5018d05ce01683fb05c206fc0b98863037a021a0c3c605070217f20b9c2e10376031a016c30b07f6117c16f8037036e18e4089854708be00b4230852709c614340b9805b030e06420aec42b03da05720b9c471036606d41c3817303f9072e22f80bb0322016c1c485d8836f18e443183b507f60b8423b8277038a021a0dac4230b1d06ce211859280231b4c3bb878f0ee200d400841b18f6218a4218416b805a016a025c1c7013622c2015c02b0702012a02cc17d0c6e05ac02c41af88ea1a7a0d6c56b00da16620d5c1c30139068e0d1831f011a0d2c09e41a39106180c0e34097812e071a024c04907f5047e04c811e80031a7434c800080eb01d421840498fc601220d0c68f0909066e0b58859019500a61908028818f195419184850132031a085c46b08da19da066c10b0199065e061809c8057187c01582810ac2189a0cac66d0c95064e10d839e809b16ac2e185630b7e16f402685c4814302842df41918b86158c32785c481430f142e2406380c6064439286d8806b028401a41918f2a0bfc36a4089841e02243f24115841a04520c1c82f10aa0772023c3b3008d033e0c180ce831f10f43f183650a5d03f607e818787020e1c33541858b3a0e14256417b87620ebc2b9412d8d2a04b4357875e808f05fc023402d875e00b20bcc15b07d505de13f85c4820f01b40708000802b041c00a4161853a22ba062c3bb0fa500b61d88564804f03140b0401f8766011a00ac015082e009c1aa802d003e068c098c123010e04c200fc417003e10b20a4c2c307d9011e1e683ec805b0b8c023401f88be04dc1a0802d003e11ac0a482df008d052621f81770ac607ec2c84047882e0fd2016c41708b6137c32f830a804f105c2168417085e00541a48027029200b401b4027882e009c0234177887e10642cb81fb0ad1011e20b804682eb0d241a3884082e703840b44027804e006c0d383f682db108c2f14169884615b20b3c4230bc1011e1fa849d07ed005600a80470b760dfc2df40478712011a0a4c4170c41011e20c85d4803f17742e2401588be04dc26f830b008e116c20b801506aa10440d88148802b011c22d8417054e0b9416b82d3082a007c43d8535002a08ac0844107882e041a0b2c18d0d09058e1a8843c8293048c0a441618b8e0dfc2e4415f82fa02720aec7d507e10566109828704920d7a007c287001d055e1d883a70afd03f607e865682ab0f0c152411581c21232054c1150af5012e054860f0152012c31240a9815209ec2cf861a82030404241400d8906121421d800d04d1054e1e5848482a30ec41d58580822b04542c140d7831e027200ac01501ad053e00a829281ab005406a4087802a021a038c01500e1053600a87fe80070054001414b802a19120a4c0150b41046600a8118828f00543494141802a0a5a09dc0150ab504d600a82888257005410a4129802a14e2093c0150721049600a8200813b005404e4029802a00a2091c01506a504561bd857c8227088407cc3cb01f2121421c845910e219d2080c1010d19041e217842d002a116445784c30901040621c80e9090103c623580f10b8901e603c88a50b6d03f61bd865c81e303c4079c4530842118a078c0fd044203cc07880ff87660f2c242825d08ed03f607e886301e503f600a80f101e60c840e2808681f30f2c24040f388da16f2078c46f0b5503be1da886081b303643ab40ed887a099c34840eb888e112c2d240e381c604ac094874281c70004093872680fb0ecc1dc835a803f00ec3dc808f003e01f441383f481af08fc06b80f0803f00ec3dc808d111a065c00f80e300761ee4046841d111903a61cb833d05b903963b683250e5103762c6858b0792162206cc37106e61e8206bc43d01ab0d641ab8028818b0dec1c285cc817b04d407583fa81770eac26440b98316030a05ac349086102ce063848481630ba434b401f803e1ee2057c3b1075e15ea056c36f06e21d52054c59f0c61029e13e809e809b0f0c02640a383c202c446486a6813f0ac427987f6809b04441d4804c812b1f3c075408b82e6169a044c1270b4d021e07280e9005100ce0188032810b0634343407f812e01fa041c24d02f501ee22f807a810302dc141407f852a14ca03dc44501fd01ce13885e680e309ac10c406b816a0a0a006c39b001901a613782750cb5019e033830d060a0c04372406780ce0c5418886ec80cf1e9418c86e280c7232c3cc406187720fa202fc17303710176226827d0a52150c3eb405b887e097a005c271001501661f8848f0209015e13788c080a7108c1d64051887e1fe2027c27d08f901363ee854109d614441c78258809709ec140864280670c540bb84c5015d00be13882568057158430840218842194c433401d84ea0502009c04300760422007c26b059100360b385508017080c1634009884601b41d881ce800f0734266821e800b09bc42540038082184a000c001044a002434187008003000400180130e0e0024380800f0df2013433d8005001a027c00380210336002c37d87bb005600bc37f81d1034d004e00081eb0e25002e132888710de048c1db80708013058400040058002003405e80038d921c0a000c0010dd6) (q (ReplayFast.packedGroup 6 0x21c20e887300e20114171808d05ce003c210841d041211dc1df818d00f50236047809b04d60d72038c08f013601c41ae4087884204dc20e807507f622c416a809b0132021c06d845d01d901d603a8087004a06fc0904087864606fc08f40758fbe0e6428e8322805700ac216405d8aee16242c6805d0af100ae19a83f5005622c403a83b30692140c35080cb02f2053203ac33506960304217402b8056001442686a1024d00ae19a83f511620f342a540138b6a16bc13e85de800b121419e800507ea10b421788b107a2051a002c08703320fcc034848308a6121419e845908760014218801304a600ac03a824b001a0b2c441402b87c60f2c3e387df0ca9004e218848308a61164242801307ca0332009c54b07a60c840158220800b06640e8888507321f7c0d380050caa024c1e881a901ee094c0094087890a0cf41fd800f11620f2c04340898ef21e640b7879c810f120c22985c30b9e0df42eb407b8bb6170c2b580b10b9d01a603283fb091e2154218406589ae019421840498da61e2c3c7878101461dda002c199010e00143e88145026e11dc14683b70fbe1eb43388322800b02240028087033201241db813708ee1214034843100f61fd2024c087026e012424240898776021c09b8477012209cc3ef848501f21952002c199010a00141fa87cf0295021e2108085000a0fd40108466810b2214217407b884202344418085022e099403d8485026d0216046888304de02dc05f8143076e1f7c3d64083815a0362040c5490acd01ee3e487f480eb023441f406f8cfa01ac184869680d7038c3b280e30e3a1ce202cc3b90262048c1708368809301dc32a40098012160a023c4590906120414f829b0d1a0cf41cb83d2804f009c22d8158806f0ddc1c185ba805f07d40ba402991b20aba008c26b024a04d4163400f86160044014800f07f611640b0848309020a6c1c980e90c8e1a42014c075001f0044007845900520fec17182e1025610f409181c5037a0402015c08701dd003e03d800f006e117c02381bf009200bc290802b08c2149c292852d09c613ac30e84f500b20dfc1c0862f0112160202cc0590b4e022435583dd0b0d016631983890c550126014804707f60b8417181bd0261011e014807b001e00dc22f804704ee1a2c01785210056118429385250a5a138c275861d09ea012421181ca8093085c35585a701120f742b7404780520fec17082e3006e012402381ca80930fec17082e300d6011e0e28130805300440248047001e06fc1fd84590c06058424180c709021f3c04a802901d200f421e823d04520422024c45f0442003c1fd8047012a1f3c008803701fa15643fb852d09ea012423a805900de1ec434783e880df0c7c0dd86a5013901261fd889d03061ec40248171056501260868105045a08e402440538222096a023c45f0442003c02383fb054e014a023c04707f6003c0d8825d1139011e1fd82a7001e011c029c2770cb62274306404787ee0fec023800f036201361d9815c808f0b9c02683fb012a011c23a83f107d601640e18126809b05f40c581aa808f004410983fb0f9e227423b82690f62065408e402786be2254013402f8a7a013433040278582091a007c3f7083a117c0178011004e003c023813f00f600dc101805280d7021402bc37f071216ea026c3810ce5011e1fd860d07f6009c170801105c604ac1a8887b008e0ed422f802f08ee013415b82bf112a0c7c123819b024901361fd802705c20044171812b06a2058c22c8047076a003c04180cf0325009e0078026808f09ac14381c50231003e1fd83f70022003c1268046801f0044062804d049a003a023c3b9008e1ec409e80570d1e052202bc2e700ae05fc06b4047877221a4035842b0292011c19e813a80d70b9c02b812f0861015e14882cd051e02741a48164801f0fec30187cf001e196c3e8818d059901361fd807300d6010416782cb064e08a411987e2801f21a41af800f02fe0472008c06f0c2a117c008804d037e015c0dd83fb005e031c09b40578022013413a88c0809b01341fd806f002200dc22f8057036200ac22584610a4e138c26d407588be04da037c01108be0a2c139827507f604dc07c81b080af0fec01781b100ae068a026c01108be00be451827307f604dc46087b110ba01d42fc401180de00bc3018011006e117c1fd8081009a05ac2e5404d809a0882040c02f00de00441fd8081036501be04f802f00de00441fd8095010222941c38575020e179204fc06f070e17ca037c09f00de00441fd808102ce0de40b6409f805e01bc0c2802f00de05ec3018011006e0fec026838700b61802040c20300e60204218404d809a080c32d80ff00eb0a340d0406f805e117c1c380a9006e112c08a402f802201bc039802f040601d2037c06f002200dc18580eb00a702ec21f84610a4e027c1c480f100a5027e042851708de11b42e885ad04d6095a042c4230b29014e2df859100a6158a006c28d04d60032037c06f0022059421583f680df004422f83fb05c20b8c0b28131091e02141b2830b0aae01361738431016a1ec40a08152805b09e4419402b830e0e242a2401182260fec01681bf006e004422f825300560254110855901fa027c0378171078215540864011822600b40df845f0022218c185845d02c603440de821c80231a0c22f82530226) (ReplayFast.packedGroup 6 0x41408683cd013a03dc0e1824d04ed006e00080030036182a00cc0130002006c00182e706460014048889c800f000c173800708620d241f281290909001e000800b0042000c1738137000e0d241f283e70f6a18dc0c6809d038609da009c003086200041fd8041008a00840018651001e0064005801705ce0bec3d883b3113a009400987d301f204da009c56b0026098404b811a804b0fec3d8889d06920004010800300160b9c1f28129090a04dc01281c302bd00960c682768017002c0018001034a0fec02081bb03ba11d41738007069218dc04e4013809e1a5a005c003000206941fd8041037600f4173800b079a1ec4003400b813a049c05c400180d20002003c0030861000600182e70002002c00980070d3e04a2005c3e70861001e000800305ce11dc009869f07d2001c0a7800b06420e7c06580d503320c9a003c0030ca2004c1f48895000206ec00381bb03860c8409782e50049004e000800307ca10c2000c00300020fc41a483eb05ce004c19083cd013a06ec0e0802500b20b92012c80b07f5004e23b800b8f620c8c1fd81d500ed0006001865105ce0eec1d983b9086202d444a832307c60094000802f017a0412000c60d07f61f7c03a800b0001000e001820300ee004c210841d112a00d400c80170cb600441358869113a01f4003828d04c500d61018077083a10ac44a8035064e0ee43448149000e0cf41e68124800707b40018013085600d41fd82d505ca1a2c0e987d50d0900d60e8880a80270fdc015850301221a2a001c0030ca60fda001c4e5000606fc311804d00a5000e00c81ed0026196c02a81d300062274024805280270fec0e8865a8007008400b801903f2052c001803d008a0b8c1fb800f0856196c0e9889d00a61a3c0908099074a0024025805b00de00d407d80130105016e06e805c8097162433786070cd218d4088804a80a70c8c458807703a20fea028c62305cd013e2ed85cf05d2170a025c5a909c2143c1a6404981320f3c059402782ee168a008c24d04d611dc1af828710560b24103815b0266004418f8026807311cc21a8050806716ec31e804e806310e420f8462801300240158421001e170a004c0050056108409b8417006600242ff8601088a06fc2b883b101e2059c0284009805610842e18443006600ac1f9819f01e200142108137083a105c004852709c601240258223112a037c00380ef015e00c428b80e10071012e0158005084204dc20e826d112a227403a88b900010126002802b082e107400485270066108409b8151009206fc018404980560014210813702a2138c221803307e6067c078841d0a2e088c06f80e1037e225400380ef0073108c2f640338b5600cc0cf80050056108420e84170a7e139c29680090b8500ce002802b084204dc20b85ff0c0215c41d8805b02ce0744038802b083a001430084210bfe105c09b8571076217d402d8167112a1fdc29684f50bee029c04581710bfa00cc03283b303ae00140158001033e001c210813700ea22e420b841d0012149c271804b09d600e42fd85f70bea014c2b84039800a00ac20b841d00020024293851109c6108409b8157000e01d445c819f0092087c29f8039086e0e34316404b8c0214fc318404989c6144410f853f086e18bc31688a90c6100e6002802b084204dc000800700ea07440058349018500ce0ea847680170b9c0dd80f50139002623087f7088e198a003c00100ee1eb432a8323000e023c04d8431049a0822003c09b000a00ac210813700f2091c16080071106071c007860300c2024a003c08d0ef90006002802b084204dc20e8873082e021c025819f07e6002400587df09521eb4191809b011e0ca4400880b1106010c04682690416000400380630bca178416285f0800f21cc0318157006212f4211806d00b6001c300400184aa04dc129843110d222241d0806700620004096806b0d2e19f435380ab10b6124420384bb064a1c7c18e80c901c900c60b4805b0b09002e0158421001601cc129400b839200ac02583f3000a1074439800b006620040df81d1010200c2019c02b0842001420e808f064606fc356845d08810026015804b07e6001420e887308420024047832300ee07241028033001600e426b81bf01a600c63c587770f1a1b4c3c0803103c20c0c33340398842002c0e48137009200e40df80d30f161e3c192872a8093018c30c86650c8209fc024403384a6062416540098056012c1f9819f000a021c2108137083a21cc400880d00661f7c3d683230136202c4418043011a09a41058009086207e4444807b00de15aa004c10b001101ee2f785ff0b0601b4003400980c617bc2ff8443001100ce025802b10020fcc0028087083a21cc210807304a600cc03185c2806700ac4008005084204dc40683f3066a0d2c0df81bb0f9a034c3da87b30f161b4c3c8876b0ece00ca039c20300e309c416582e708621ed4125404b800a00ac2108137083a21cc00783fb11621ec404788530506012c0df807304a6034c04487930eee1e34369872b014a1352025c3fb000a00ac21081371162023c429800f010e1074038804b033a180c03d845d031d01ee458808f050602643d8868f10e615741b188ad021201ec12982b5027210c2049c5d7035a0d0c2ef85d307861cba038c3fb000a00ac21081371162023c141809b05aa))) (q (ReplayFast.packedGroup 4 0xed4065800f1075004e008807707f60144405836d0645004607980010441003e23b825d0009001e210800680130df4001c003001203cc2e240098b76003c00180110c2e039c01885c108a2166c00085bf10c616f41d184650b660ef400485ab088609f40aa80330a56108c0b8810f003a1642008c001002a16fa004c00f04de0a2c00485c50b7e16ec008801308fa150428884e30b36168c050800f002e16cc0dc889f02e2037c46285bd069e22a200bc5bf001e000c2328015806e16e2009c009001e09bc0018279004e06042d9401188aa000a007c003001e11542d1400f8b76158c00085bf0012171400785b30142017a007c003001709442108468801303cc001c5c30006067c00740038b36170c0788009001600442118591037e16ac29f855f09c21714274800280170eac00085be8013170c00a85a30892138c2788417001609e4004400b801600a42d9400b8b86166c007819f001616ac29f84e109d2004c00a85a3000608442e240138b36157c35485c5027e168a008c43f0071002e2e1859b001e067c21f80f1002206fc2d188690b220e842118360800f02141fb4003805a0012000c00305ce0004009803f0076006c003800b027a007c0cb400b800e006c44e8019000600040098021026e00ec021800b002e0b9c1a483b307d6) (q (ReplayFast.packedGroup 2 0xe042e64005801610841278421001a001c3248005055200aa006c421085d001e0df8006800b0004008800f001a00141fd880b11060db403f40058002003c0068069027e004445180050fa2008c0ce86c7110e004c30680cb08fe058a009c2bd05761a241b38102801f00440008013008e06c4002887103ea) (ReplayFast.packedGroup 0 0x1400080070012000c2eb40078b9e000e02b80010006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14247 : (runProg 6 (evenMask 217) (s14247,get4 s14247 0) p14247).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h44 h64 h76 h84 h90 h100 h102 h107 h114 h117 h119 h120 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u108 := (R u44 Z2242 44)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u101 := (R (R (R (R u117 (R Z2766 u113 113) 117) u118 118) u119 119) u125 125)
  have u85 := (R (R (R (R u117 (R Z2767 u113 113) 117) u118 118) u119 119) u125 125)
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have u21 := (R u85 Z1023 85)
  have u37 := (R u101 Z1871 101)
  have good : Claims4 f s14247 := ⟨⟨⟨⟨⟨(R u1 Z4 1),(R u120 Z1217 120),Z2619,(R (R Z5362 u90 90) u100 100)⟩,⟨(R u7 Z306 7),Z1566,(R (R (R Z3258 u119 119) u125 125) u128 128),Z6718⟩,⟨(R u76 Z589 76),(R u44 Z1820 44),Z3651,Z6888⟩,⟨(R u76 Z796 76),(R u44 Z2250 44),(R Z4995 u100 100),(R Z7688 u28 28)⟩⟩,⟨⟨(R u65 Z27 65),(R (R Z1311 u28 28) u30 30),(R u120 (R u114 Z2703 114) 120),Z5502⟩,⟨(R u7 Z336 7),Z1600,Z3385,Z6757⟩,⟨(R Z650 u69 69),(R u117 (R u101 Z1914 101) 117),Z3830,Z6933⟩,⟨(R (R Z887 u20 20) u50 50),Z2348,(R (R Z5089 u20 20) u84 84),Z7779⟩⟩,⟨⟨(R u65 Z68 65),Z1384,(R u62 (R u57 Z2971 57) 62),(R Z5596 u100 100)⟩,⟨(R u71 Z370 71),Z1644,Z3469,Z6807⟩,⟨Z701,Z2030,Z3882,Z7075⟩,⟨(R u117 (R u85 Z1062 85) 117),Z2401,(R (R (R Z5133 u20 20) u84 84) u100 100),(R u117 (R u85 Z1062 85) 117)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R u85 Z1481 85),(R (R Z3093 u28 28) u64 64),(R Z5692 u100 100)⟩,⟨Z459,(R u114 Z1746 114),Z3563,Z6849⟩,⟨(R u71 Z740 71),Z2161,Z4642,Z7299⟩,⟨(R u7 Z1135 7),(R u44 Z2472 44),(R (R Z5196 u90 90) u100 100),(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u1 Z12 1),(R Z1229 u84 84),Z2647,(R Z5419 u100 100)⟩,⟨(R u71 Z319 71),Z1581,Z3322,Z6731⟩,⟨(R (R u76 Z596 76) u108 108),Z1825,Z3694,Z6893⟩,⟨(R u76 Z801 76),(R u44 Z2259 44),(R Z5027 u107 107),Z7716⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),Z1368,(R Z2851 u53 53),Z5519⟩,⟨(R u7 Z340 7),Z1604,Z3412,(R Z6763 u119 119)⟩,⟨Z654,Z1977,Z3860,(R Z6945 u119 119)⟩,⟨(R Z938 u20 20),(R u62 Z2358 62),(R (R Z5102 u20 20) u84 84),Z7825⟩⟩,⟨⟨Z88,Z1390,(R u57 Z3021 57),(R Z5623 u107 107)⟩,⟨(R u1 Z392 1),(R Z1655 u128 128),Z3489,Z6816⟩,⟨(R u7 Z707 7),(R u120 Z2076 120),(R (R (R Z4142 u20 20) u84 84) u100 100),Z7153⟩,⟨Z1076,Z2413,(R (R Z5150 u20 20) u84 84),Z1076⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z1496 u125 125),(R (R (R Z3123 u108 108) u122 122) u128 128),(R Z5759 u107 107)⟩,⟨(R u76 Z481 76),Z1773,Z3589,Z6861⟩,⟨(R u71 Z748 71),(R (R Z2183 u108 108) u122 122),(R (R Z4916 u20 20) u84 84),Z7370⟩,⟨(R u7 Z1148 7),(R (R Z2501 u108 108) u128 128),(R Z5226 u107 107),(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u57 Z1248 57),(R (R Z2661 u113 113) u119 119),(R Z5434 u107 107)⟩,⟨(R u71 Z327 71),Z1585,Z3351,Z6740⟩,⟨Z609,(R u44 Z1829 44),Z3735,Z6899⟩,⟨Z808,(R Z2320 u37 37),(R (R (R Z5061 u20 20) u84 84) u100 100),(R Z7738 u28 28)⟩⟩,⟨⟨(R u1 Z39 1),Z1373,(R (R u120 (R (R Z2928 u118 118) u119 119) 120) u128 128),(R Z5531 u100 100)⟩,⟨(R u7 Z344 7),(R (R (R Z1629 u28 28) u30 30) u64 64),Z3424,Z6785⟩,⟨Z681,(R u7 Z1996 7),Z3868,Z7046⟩,⟨Z958,(R u62 (R u38 Z2368 38) 62),(R (R Z5114 u20 20) u84 84),Z958⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u76 Z1439 76),(R u57 Z3032 57),(R (R Z5663 u100 100) u107 107)⟩,⟨(R u65 Z421 65),(R u1 Z1663 1),Z3503,(R Z6838 u119 119)⟩,⟨(R u7 Z716 7),(R u121 Z2115 121),(R (R Z4182 u20 20) u84 84),Z7241⟩,⟨(R u85 Z1103 85),Z2443,(R (R Z5165 u20 20) u84 84),(R u85 Z1103 85)⟩⟩,⟨⟨Z287,(R u126 Z1541 126),(R u62 Z3191 62),(R Z5800 u107 107)⟩,⟨(R Z518 u12 12),Z1791,Z3615,Z6867⟩,⟨Z758,(R u44 Z2196 44),(R (R Z4940 u90 90) u100 100),(R Z7522 u28 28)⟩,⟨(R u71 Z1163 71),(R (R Z2506 u108 108) u128 128),(R Z5257 u100 100),(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u121 Z1279 121),Z2674,(R Z5452 u100 100)⟩,⟨(R u71 Z331 71),Z1591,Z3357,Z6746⟩,⟨Z644,(R u44 Z1836 44),Z3821,Z6924⟩,⟨(R u85 (R u65 Z843 65) 85),Z2334,(R (R Z5071 u20 20) u84 84),(R Z7749 u28 28)⟩⟩,⟨⟨(R u65 Z62 65),Z1377,(R u121 Z2956 121),Z5586⟩,⟨(R u71 Z366 71),Z1635,Z3430,(R Z6792 u119 119)⟩,⟨Z692,(R u71 Z2012 71),Z3877,Z7063⟩,⟨(R Z968 u84 84),(R u126 Z2386 126),(R (R (R Z5128 u20 20) u84 84) u100 100),(R Z968 u84 84)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1470 u30 30),(R u121 Z3057 121),(R (R Z5673 u100 100) u107 107)⟩,⟨(R u65 Z428 65),(R u101 (R u65 Z1698 65) 101),Z3545,(R Z6843 u28 28)⟩,⟨(R u7 Z723 7),(R u121 Z2128 121),(R Z4486 u100 100),Z7265⟩,⟨(R u85 Z1110 85),Z2454,(R (R Z5177 u20 20) u84 84),(R u85 Z1110 85)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z1553,Z3211,Z5868⟩,⟨(R u76 Z577 76),(R (R Z1815 u100 100) u107 107),Z3642,Z6884⟩,⟨(R Z783 u12 12),(R u44 Z2244 44),Z4989,(R Z7592 u28 28)⟩,⟨Z1182,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R (R Z5354 u90 90) u100 100) u107 107),Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z1223 120),Z2620,(R (R Z5373 u90 90) u107 107)⟩,⟨(R u7 Z308 7),Z1574,(R (R (R Z3259 u119 119) u125 125) u128 128),Z6724⟩,⟨(R u76 Z593 76),Z1822,Z3675,Z6890⟩,⟨(R u76 Z797 76),(R u44 Z2253 44),(R Z5000 u100 100),Z7705⟩⟩,⟨⟨(R u65 Z31 65),(R (R Z1314 u28 28) u30 30),(R u62 (R u38 Z2792 38) 62),Z5508⟩,⟨(R u7 Z337 7),Z1601,Z3386,Z6759⟩,⟨(R Z651 u69 69),(R (R u101 (R Z1919 u69 69) 101) u102 102),Z3854,Z6938⟩,⟨(R u114 Z897 114),(R u62 Z2351 62),(R (R (R Z5090 u20 20) u84 84) u100 100),Z7780⟩⟩,⟨⟨(R u65 Z69 65),Z1385,(R u62 (R u57 Z2972 57) 62),(R Z5597 u100 100)⟩,⟨Z386,Z1646,Z3470,(R Z6808 u28 28)⟩,⟨Z702,(R u38 Z2041 38),Z3886,Z7077⟩,⟨(R u117 (R u85 Z1064 85) 117),Z2404,(R (R (R Z5136 u20 20) u84 84) u100 100),(R u117 (R u85 Z1064 85) 117)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),(R u85 Z1484 85),(R (R (R Z3118 u108 108) u122 122) u128 128),(R Z5701 u100 100)⟩,⟨(R Z462 u12 12),(R u114 Z1758 114),Z3564,Z6856⟩,⟨(R u71 Z742 71),Z2167,(R (R (R Z4909 u20 20) u84 84) u100 100),Z7300⟩,⟨(R u7 Z1137 7),Z2482,(R (R Z5199 u90 90) u107 107),(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u1 Z13 1),Z1235,Z2649,(R Z5422 u107 107)⟩,⟨(R u71 Z320 71),Z1582,Z3324,Z6732⟩,⟨(R (R u76 Z597 76) u108 108),(R u44 Z1826 44),Z3696,Z6894⟩,⟨(R u76 Z802 76),Z2295,Z5034,(R Z7733 u28 28)⟩⟩,⟨⟨Z35,Z1369,(R u120 Z2923 120),(R (R Z5523 u100 100) u107 107)⟩,⟨(R u7 Z341 7),Z1606,Z3413,Z6764⟩,⟨Z657,(R u7 Z1984 7),Z3861,(R Z6992 u28 28)⟩,⟨(R Z940 u20 20),(R u62 (R u38 Z2362 38) 62),(R (R (R Z5103 u20 20) u84 84) u100 100),(R Z7832 u119 119)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1392,(R u57 Z3022 57),(R Z5624 u107 107)⟩,⟨(R u1 Z398 1),(R Z1656 u128 128),Z3495,(R Z6817 u119 119)⟩,⟨(R u7 Z710 7),(R (R Z2078 u100 100) u102 102),(R (R (R Z4154 u20 20) u84 84) u107 107),Z7155⟩,⟨Z1088,Z2430,(R (R Z5156 u20 20) u84 84),Z1088⟩⟩,⟨⟨Z247,(R u126 Z1530 126),(R u62 (R u57 Z3125 57) 62),(R Z5760 u107 107)⟩,⟨(R Z491 u90 90),Z1787,Z3591,(R Z6862 u119 119)⟩,⟨(R u71 Z749 71),(R (R Z2185 u108 108) u122 122),(R (R Z4919 u20 20) u84 84),(R Z7444 u28 28)⟩,⟨(R u7 Z1149 7),(R (R Z2503 u108 108) u128 128),Z5228,(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R u121 Z1274 121),(R (R Z2662 u113 113) u119 119),Z5441⟩,⟨(R u71 Z328 71),Z1586,Z3352,Z6741⟩,⟨Z620,Z1831,Z3756,(R Z6900 u119 119)⟩,⟨Z811,(R u101 Z2323 101),(R (R Z5063 u20 20) u84 84),(R (R Z7740 u28 28) u119 119)⟩⟩,⟨⟨(R u1 Z40 1),Z1374,(R (R u120 (R Z2929 u119 119) 120) u128 128),(R Z5552 u107 107)⟩,⟨(R u71 Z361 71),(R (R (R Z1632 u28 28) u30 30) u64 64),Z3425,Z6786⟩,⟨Z682,(R u7 Z1997 7),Z3873,Z7055⟩,⟨(R Z964 u84 84),(R u126 Z2377 126),(R (R (R Z5115 u20 20) u84 84) u100 100),(R Z964 u84 84)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1442 u84 84) u90 90),(R u121 Z3045 121),(R Z5665 u100 100)⟩,⟨(R u65 Z422 65),(R u65 Z1689 65),Z3505,(R Z6839 u28 28)⟩,⟨(R u7 Z719 7),(R u121 Z2117 121),(R (R Z4187 u20 20) u84 84),(R Z7250 u28 28)⟩,⟨(R u85 Z1104 85),(R Z2449 u107 107),(R (R Z5170 u20 20) u84 84),(R u85 Z1104 85)⟩⟩,⟨⟨(R Z294 u69 69),(R u126 Z1542 126),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z5801 u107 107)⟩,⟨Z519,Z1803,Z3616,(R Z6868 u119 119)⟩,⟨Z774,(R u44 Z2198 44),(R Z4942 u90 90),Z7547⟩,⟨(R u85 (R u71 Z1167 71) 85),(R u114 Z2602 114),(R (R Z5315 u90 90) u100 100),(R u85 (R u71 Z1167 71) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z1280 121),(R (R Z2691 u20 20) u56 56),(R Z5453 u100 100)⟩,⟨(R u71 Z332 71),Z1592,Z3359,(R Z6747 u119 119)⟩,⟨(R Z646 u69 69),Z1837,Z3823,Z6925⟩,⟨(R u85 (R u65 Z849 65) 85),(R u101 Z2336 101),(R (R (R (R Z5076 u20 20) u84 84) u90 90) u100 100),(R Z7751 u28 28)⟩⟩,⟨⟨(R u65 Z64 65),Z1378,(R u121 Z2957 121),(R Z5588 u100 100)⟩,⟨(R u71 Z367 71),Z1637,Z3441,Z6793⟩,⟨Z693,(R u101 (R u71 Z2016 71) 101),Z3879,(R Z7067 u119 119)⟩,⟨(R u117 (R u85 Z1053 85) 117),(R u126 Z2390 126),(R (R (R (R Z5129 u20 20) u84 84) u100 100) u107 107),(R u117 (R u85 Z1053 85) 117)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z1471 u21 21) u30 30),(R u121 Z3059 121),(R (R Z5678 u100 100) u107 107)⟩,⟨(R u65 Z431 65),(R u65 Z1700 65),Z3546,(R Z6845 u28 28)⟩,⟨(R u71 Z733 71),(R Z2131 u107 107),(R Z4554 u107 107),Z7273⟩,⟨Z1113,(R u44 Z2459 44),(R (R Z5185 u20 20) u84 84),Z1113⟩⟩,⟨⟨(R u7 Z302 7),Z1554,Z3231,Z6713⟩,⟨(R u76 Z578 76),(R (R Z1816 u100 100) u107 107),Z3645,Z6885⟩,⟨(R u76 Z790 76),(R u44 Z2245 44),(R Z4992 u100 100),Z7605⟩,⟨(R Z1203 u20 20),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R Z5355 u90 90) u100 100),(R Z1203 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z1224 120),Z2623,(R (R Z5383 u90 90) u107 107)⟩,⟨(R u7 Z316 7),Z1578,(R (R (R Z3261 u119 119) u125 125) u128 128),Z6729⟩,⟨(R (R u76 Z594 76) u108 108),(R u44 Z1823 44),Z3689,(R Z6891 u28 28)⟩,⟨Z798,(R u44 Z2254 44),(R Z5001 u100 100),Z7713⟩⟩,⟨⟨(R u65 Z32 65),Z1341,(R (R Z2848 u53 53) u56 56),(R Z5509 u100 100)⟩,⟨(R u7 Z338 7),Z1602,Z3388,Z6761⟩,⟨Z652,(R u38 Z1937 38),Z3858,Z6939⟩,⟨(R u114 Z909 114),(R u62 Z2354 62),(R (R Z5097 u20 20) u84 84),Z7798⟩⟩,⟨⟨(R u65 Z70 65),Z1386,(R u57 Z3019 57),(R Z5608 u107 107)⟩,⟨Z387,Z1649,Z3471,Z6810⟩,⟨Z704,(R Z2055 u56 56),(R (R Z4050 u20 20) u84 84),(R Z7081 u119 119)⟩,⟨(R u117 (R u85 Z1067 85) 117),Z2407,(R (R (R Z5137 u20 20) u84 84) u100 100),(R u117 (R u85 Z1067 85) 117)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R u85 Z1487 85),(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z5707 u100 100)⟩,⟨(R u76 Z470 76),(R (R Z1760 u100 100) u102 102),Z3568,Z6858⟩,⟨(R u71 Z745 71),Z2171,(R (R Z4911 u20 20) u84 84),Z7302⟩,⟨(R u7 Z1139 7),Z2489,(R Z5210 u100 100),(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u1 Z14 1),(R u57 Z1239 57),Z2659,Z5429⟩,⟨(R u71 Z321 71),Z1583,Z3326,Z6733⟩,⟨(R (R u76 Z598 76) u108 108),(R u44 Z1827 44),Z3708,Z6896⟩,⟨(R u76 Z803 76),(R Z2316 u37 37),Z5056,(R Z7734 u28 28)⟩⟩,⟨⟨(R u1 Z37 1),Z1370,(R (R u120 (R (R Z2925 u118 118) u119 119) 120) u128 128),(R Z5524 u100 100)⟩,⟨(R u7 Z342 7),Z1614,Z3415,Z6772⟩,⟨Z663,(R u7 Z1987 7),Z3864,Z7017⟩,⟨(R Z942 u20 20),(R u62 Z2364 62),(R (R Z5108 u20 20) u84 84),(R Z942 u20 20)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u76 Z1426 76),(R u57 Z3030 57),Z5636⟩,⟨(R u65 Z415 65),(R Z1657 u128 128),Z3498,Z6831⟩,⟨(R u7 Z713 7),(R u57 Z2089 57),(R (R Z4162 u20 20) u84 84),Z7208⟩,⟨(R (R Z1097 u21 21) u30 30),Z2431,(R (R (R Z5158 u20 20) u84 84) u107 107),(R (R Z1097 u21 21) u30 30)⟩⟩,⟨⟨(R u38 Z267 38),(R u126 Z1535 126),(R u62 (R u57 Z3130 57) 62),Z5772⟩,⟨(R Z514 u12 12),Z1788,Z3611,Z6864⟩,⟨(R u71 Z751 71),(R Z2187 u122 122),(R Z4925 u100 100),(R Z7467 u119 119)⟩,⟨(R u85 (R u71 Z1158 71) 85),(R Z2504 u128 128),(R Z5248 u100 100),(R u85 (R u71 Z1158 71) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u121 Z1276 121),(R Z2663 u113 113),(R (R Z5445 u100 100) u107 107)⟩,⟨(R u71 Z329 71),Z1588,Z3353,Z6743⟩,⟨Z625,(R u44 Z1833 44),Z3795,Z6910⟩,⟨(R u1 Z814 1),(R u101 Z2330 101),(R (R Z5066 u20 20) u84 84),(R Z7741 u28 28)⟩⟩,⟨⟨(R u1 Z41 1),Z1375,(R u57 Z2941 57),(R Z5557 u107 107)⟩,⟨(R u71 Z362 71),Z1633,Z3427,Z6788⟩,⟨Z684,(R u101 (R u71 Z2007 71) 101),Z3874,Z7060⟩,⟨(R Z966 u84 84),(R u126 Z2380 126),(R (R Z5125 u20 20) u84 84),(R Z966 u84 84)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1447,(R u121 Z3048 121),(R Z5670 u100 100)⟩,⟨(R u65 Z424 65),(R u101 (R u65 Z1692 65) 101),Z3506,(R Z6840 u28 28)⟩,⟨(R u7 Z720 7),(R u121 Z2119 121),Z4414,Z7258⟩,⟨(R u85 Z1107 85),(R Z2452 u107 107),(R (R Z5173 u20 20) u84 84),(R u85 Z1107 85)⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),(R u126 Z1546 126),(R u126 Z3209 126),(R Z5810 u107 107)⟩,⟨(R u76 Z525 76),(R (R Z1813 u100 100) u107 107),Z3619,Z6875⟩,⟨(R Z779 u12 12),Z2207,(R Z4954 u100 100),Z7550⟩,⟨(R u85 (R u71 Z1169 71) 85),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R Z5328 u90 90) u100 100),(R u85 (R u71 Z1169 71) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1282 u90 90),(R u120 (R u114 Z2693 114) 120),(R Z5474 u107 107)⟩,⟨(R u71 (R Z333 u69 69) 71),Z1597,Z3373,Z6751⟩,⟨(R Z647 u69 69),(R u44 Z1838 44),Z3824,Z6927⟩,⟨(R u85 (R u65 Z854 65) 85),(R u101 Z2339 101),(R (R (R Z5081 u20 20) u84 84) u90 90),(R (R Z7762 u28 28) u119 119)⟩⟩,⟨⟨(R u65 Z65 65),Z1379,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R Z5589 u100 100) u107 107)⟩,⟨(R u71 Z368 71),Z1640,Z3445,Z6799⟩,⟨Z699,(R u101 (R u71 Z2018 71) 101),Z3880,Z7069⟩,⟨(R u117 (R u85 Z1056 85) 117),(R u126 Z2393 126),(R (R (R Z5130 u20 20) u84 84) u100 100),(R u117 (R u85 Z1056 85) 117)⟩⟩,⟨⟨(R Z163 u12 12),(R u85 Z1475 85),(R Z3069 u107 107),(R (R Z5679 u100 100) u107 107)⟩,⟨Z436,(R u101 (R u65 Z1703 65) 101),Z3547,(R Z6846 u28 28)⟩,⟨(R u71 Z736 71),Z2136,(R Z4594 u107 107),Z7276⟩,⟨(R Z1128 u118 118),(R u44 Z2461 44),(R (R Z5186 u20 20) u84 84),(R Z1128 u118 118)⟩⟩,⟨⟨(R u7 Z304 7),Z1557,(R Z3234 u64 64),Z6715⟩,⟨(R u76 Z580 76),(R Z1817 u107 107),Z3647,Z6886⟩,⟨(R u76 Z791 76),(R u44 Z2247 44),(R (R Z4993 u100 100) u107 107),Z7613⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R Z5356 u90 90) u100 100),(R (R Z1205 u20 20) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u120 Z1228 120),Z2632,(R (R Z5388 u90 90) u107 107)⟩,⟨(R u7 Z317 7),Z1580,Z3318,(R Z6730 u119 119)⟩,⟨(R (R u76 Z595 76) u108 108),Z1824,Z3691,Z6892⟩,⟨Z799,(R u44 Z2256 44),(R Z5022 u107 107),Z7715⟩⟩,⟨⟨(R u65 Z33 65),Z1358,(R Z2850 u56 56),(R Z5512 u107 107)⟩,⟨(R u7 Z339 7),Z1603,Z3390,Z6762⟩,⟨Z653,(R u38 Z1950 38),Z3859,Z6941⟩,⟨(R (R Z911 u84 84) u90 90),(R u62 (R u38 Z2356 38) 62),(R (R Z5101 u20 20) u84 84),Z7800⟩⟩,⟨⟨(R u65 Z71 65),Z1388,(R u57 Z3020 57),(R Z5618 u107 107)⟩,⟨(R u1 Z389 1),(R Z1654 u128 128),Z3472,Z6811⟩,⟨Z705,(R u120 Z2064 120),Z4114,Z7145⟩,⟨(R u85 (R Z1070 u69 69) 85),Z2408,(R (R (R Z5148 u20 20) u84 84) u107 107),(R u85 (R Z1070 u69 69) 85)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u85 Z1490 85),(R (R Z3121 u108 108) u122 122),(R Z5754 u107 107)⟩,⟨(R u76 Z479 76),Z1771,Z3570,Z6860⟩,⟨(R u71 Z746 71),Z2180,(R (R Z4914 u20 20) u84 84),(R Z7353 u28 28)⟩,⟨(R u7 Z1146 7),Z2495,(R Z5223 u100 100),(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u57 Z1242 57),(R (R Z2660 u113 113) u119 119),(R Z5431 u100 100)⟩,⟨(R u71 Z322 71),Z1584,Z3341,Z6735⟩,⟨Z599,Z1828,Z3733,Z6898⟩,⟨Z804,Z2318,(R (R (R Z5057 u20 20) u84 84) u90 90),(R Z7736 u28 28)⟩⟩,⟨⟨(R u1 Z38 1),Z1372,(R (R u120 (R (R Z2926 u118 118) u119 119) 120) u128 128),(R Z5525 u100 100)⟩,⟨(R u7 Z343 7),(R (R (R Z1628 u28 28) u30 30) u64 64),Z3422,Z6780⟩,⟨Z679,(R u7 Z1995 7),Z3866,Z7028⟩,⟨Z943,(R u62 (R u38 Z2365 38) 62),(R (R Z5113 u20 20) u84 84),Z943⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u76 Z1430 76),(R u57 Z3031 57),Z5652⟩,⟨(R u65 Z418 65),(R Z1658 u128 128),Z3501,Z6832⟩,⟨(R u7 Z714 7),(R u57 Z2095 57),(R (R Z4170 u20 20) u84 84),Z7220⟩,⟨(R (R Z1101 u21 21) u30 30),Z2435,(R (R (R Z5163 u20 20) u84 84) u107 107),(R (R Z1101 u21 21) u30 30)⟩⟩,⟨⟨Z268,(R u126 Z1536 126),(R u62 (R u57 Z3131 57) 62),(R Z5794 u107 107)⟩,⟨(R Z515 u12 12),Z1790,Z3613,Z6866⟩,⟨Z754,(R u44 Z2194 44),Z4930,Z7472⟩,⟨(R u71 Z1161 71),(R (R Z2505 u108 108) u128 128),(R Z5256 u100 100),(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u121 Z1277 121),Z2666,(R Z5447 u100 100)⟩,⟨(R u71 Z330 71),Z1589,Z3355,Z6745⟩,⟨Z635,Z1834,Z3818,Z6919⟩,⟨(R u65 Z840 65),(R u101 Z2332 101),(R (R Z5068 u20 20) u84 84),(R Z7743 u28 28)⟩⟩,⟨⟨(R u1 Z42 1),Z1376,(R u57 Z2947 57),(R Z5558 u107 107)⟩,⟨(R u71 Z364 71),Z1634,Z3428,Z6791⟩,⟨Z686,(R u71 Z2010 71),Z3875,Z7061⟩,⟨(R Z967 u84 84),(R u126 Z2384 126),(R (R Z5126 u20 20) u84 84),(R Z967 u84 84)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1469 u21 21) u30 30),(R u121 Z3055 121),(R Z5671 u100 100)⟩,⟨(R u65 Z427 65),(R u65 Z1694 65),Z3531,(R Z6841 u28 28)⟩,⟨(R u7 Z722 7),(R u121 Z2126 121),(R (R Z4478 u100 100) u107 107),Z7262⟩,⟨(R u85 Z1108 85),(R Z2453 u107 107),(R (R Z5176 u20 20) u84 84),(R u85 Z1108 85)⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R Z1547 u90 90),(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128),Z5837⟩,⟨(R Z545 u107 107),(R Z1814 u100 100),Z3620,(R Z6883 u119 119)⟩,⟨(R Z780 u12 12),(R u44 Z2243 44),Z4977,(R Z7588 u28 28)⟩,⟨(R u71 Z1172 71),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R Z5340 u90 90) u100 100),(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1310 u28 28) u30 30),(R u114 Z2694 114),(R Z5480 u107 107)⟩,⟨Z334,Z1598,Z3382,Z6756⟩,⟨(R Z649 u69 69),(R u117 (R u101 Z1911 101) 117),Z3825,(R Z6931 u119 119)⟩,⟨Z864,(R Z2344 u125 125),(R (R Z5088 u20 20) u84 84),Z7769⟩⟩,⟨⟨(R u65 Z67 65),Z1381,(R u62 (R u57 Z2966 57) 62),(R Z5591 u100 100)⟩,⟨(R u71 Z369 71),Z1643,Z3446,(R Z6805 u119 119)⟩,⟨Z700,(R u71 Z2021 71),Z3881,Z7074⟩,⟨(R u117 (R u85 Z1058 85) 117),(R Z2396 u102 102),(R (R (R Z5131 u20 20) u84 84) u100 100),(R u117 (R u85 Z1058 85) 117)⟩⟩,⟨⟨(R Z164 u20 20),Z1476,Z3071,(R Z5691 u100 100)⟩,⟨Z440,Z1712,Z3550,(R (R Z6847 u28 28) u119 119)⟩,⟨(R u71 Z739 71),(R u44 Z2151 44),(R Z4602 u107 107),Z7294⟩,⟨Z1129,Z2463,(R (R Z5192 u20 20) u84 84),Z1129⟩⟩,⟨⟨(R u7 Z305 7),Z1560,Z3256,Z6716⟩,⟨(R u76 Z584 76),Z1819,Z3649,Z6887⟩,⟨Z794,(R u44 Z2248 44),(R Z4994 u100 100),Z7616⟩,⟨(R (R Z1207 u20 20) u56 56),Z2613,(R (R Z5361 u90 90) u100 100),(R (R Z1207 u20 20) u56 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14247 ok14247)
