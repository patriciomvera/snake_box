import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s16921 : Store4 := (node (node (node (node (node (lf 155653) (lf 34638576050203) (lf 136355080093896) (lf 8412724220483030745172)) (node (lf 3288473609) (lf 5436416009) (lf 17249018081) (lf 1130531059885998102)) (node (lf 981886983952621714) (lf 51133264076869) (lf 3490125) (lf 1130511271360757822)) (node (lf 3959791659) (lf 1826911) (lf 105564659515436) (lf 3959791659))) (node (node (lf 1409359877) (lf 4362592287) (lf 131407076245678) (lf 137997836353544)) (node (lf 5570224147) (lf 14631420107) (lf 3178761) (lf 138000118136864)) (node (lf 4228128799) (lf 778263) (lf 3391851) (lf 1130534362850115672)) (node (lf 97318390292621) (lf 123710025179345) (lf 126458467762266) (lf 97318390292621))) (node (node (lf 13221798021) (lf 9445602264933595545776) (lf 2040053) (lf 1130493675819008012)) (node (lf 188435) (lf 6375989323) (lf 3211553) (lf 1130525563267301412)) (node (lf 10625612834976808796176) (lf 15101272265) (lf 3219847) (lf 10625612834976808796176)) (node (lf 4228243495) (lf 55531981545509) (lf 136350985551916) (lf 4228243495))) (node (node (lf 94568470151309) (lf 117111478853827) (lf 3113052) (lf 1130514567077117972)) (node (lf 1269787) (lf 123709085524113) (lf 3473717) (lf 1130522265135022122)) (node (lf 1351717) (lf 6510321755) (lf 125354795368476) (lf 1351717)) (node (lf 1369129474381430800) (lf 131407277777063) (lf 116561118134336) (lf 1369129474381430800)))) (node (node (node (lf 548883) (lf 9224227824150620029082) (lf 6644391979) (lf 136353669906516)) (node (lf 5436219409) (lf 114912455598217) (lf 3162371) (lf 1130494776270176282)) (node (lf 15944730714125) (lf 12544200349672429731908) (lf 3359067) (lf 1130525565012131902)) (node (lf 102815948431523) (lf 6510338079) (lf 1409068) (lf 102815948431523))) (node (node (lf 2483200005) (lf 4228341807) (lf 2007219) (lf 1130500272620437512)) (node (lf 10403111059) (lf 6241787979) (lf 3260685) (lf 138001863180320)) (node (lf 4228112407) (lf 8120901717) (lf 3482023) (lf 855785093665898508)) (node (lf 8707709976289488486564) (lf 1153045214564909264) (lf 1867876) (lf 8707709976289488486564))) (node (node (lf 1188989885118226436) (lf 1597507) (lf 2039929) (lf 1130507969470382092)) (node (lf 12416376981) (lf 7449862223) (lf 3162407) (lf 138001058676774)) (node (lf 2617548835) (lf 51133398212635) (lf 3441021) (lf 2617548835)) (node (lf 11879702695) (lf 1603336999258325028) (lf 116560715481146) (lf 11879702695))) (node (node (lf 1216014783430770704) (lf 117111478853765) (lf 2056381) (lf 1130488178931875862)) (node (lf 50031738740763) (lf 123159329702032) (lf 3408183) (lf 1130507971886301232)) (node (lf 10773348923200854310916) (lf 6510321749) (lf 8412553052910864777244) (lf 10773348923200854310916)) (node (lf 105564995960976) (lf 1108013067185963174) (lf 8412724209487914467392) (lf 105564995960976)))) (node (node (node (lf 1335429) (lf 12685107373) (lf 15906668716) (lf 136354072559706)) (node (lf 11879456905) (lf 1044953874296242312) (lf 3227907) (lf 1130507970409906202)) (node (lf 990878240020267148) (lf 9002984002601856041108) (lf 3318163) (lf 1130534361507938372)) (node (lf 102266259726498) (lf 123160269373598) (lf 116561118134336) (lf 102266259726498))) (node (node (lf 10000343173) (lf 864796144299262110) (lf 2023603) (lf 1130517864806744072)) (node (lf 5704491029) (lf 1495245658788495372) (lf 3260687) (lf 138003608223776)) (node (lf 12819095707) (lf 53332287332425) (lf 3539315) (lf 8191327260602071187536)) (node (lf 1433647) (lf 843875) (lf 8043618180232095678508) (lf 1433647))) (node (node (lf 1155085) (lf 680003) (lf 136904835801273) (lf 1130534357749841932)) (node (lf 12416360585) (lf 14966972619) (lf 3195179) (lf 1130517866820010022)) (node (lf 11208532131) (lf 12765570287955625000986) (lf 3359103) (lf 11208532131)) (node (lf 12819226795) (lf 9003056068993060733092) (lf 123157785346106) (lf 12819226795))) (node (node (lf 1433759) (lf 1026930679425286276) (lf 1941725) (lf 1130500273559961622)) (node (lf 10404369013426501156891) (lf 745555) (lf 3408193) (lf 1130525564072607792)) (node (lf 125355399856260) (lf 6241820701) (lf 8412670146501176623132) (lf 125355399856260)) (node (lf 2523156) (lf 66527500755045) (lf 8412670170690432434248) (lf 2523156)))) (node (node (node (lf 1597603) (lf 12684992669) (lf 909359) (lf 136354877866086)) (node (lf 1543675923) (lf 6107553867) (lf 3318163) (lf 1130525562596212762)) (node (lf 990895282651824268) (lf 778329) (lf 3391845) (lf 1130534361910591562)) (node (lf 24741897609229) (lf 1843297) (lf 119860995244116) (lf 24741897609229))) (node (node (lf 11074117765) (lf 35738356162593) (lf 1859795) (lf 1130484879725854732)) (node (lf 14295474325) (lf 663631) (lf 3162395) (lf 1130500274499485732)) (node (lf 14966841503) (lf 15101272277) (lf 3424633) (lf 14966841503)) (node (lf 7449485359) (lf 15369789603) (lf 119858310889516) (lf 7449485359))) (node (node (lf 95118293049477) (lf 1613893) (lf 9187586568371679461560) (lf 1130494775867523092)) (node (lf 118757323341960) (lf 1712209) (lf 3260721) (lf 138001058709546)) (node (lf 11476983971) (lf 9224371956933029675162) (lf 3473791) (lf 11476983971)) (node (lf 16040583343) (lf 7449944167) (lf 8265042170506912530496) (lf 16040583343))) (node (node (lf 1187857) (lf 1646665) (lf 7449862207) (lf 1130514567211335702)) (node (lf 837756402579759250) (lf 14295916739) (lf 3227975) (lf 138002266783818)) (node (lf 126455515504802) (lf 14832853149) (lf 119857237147676) (lf 126455515504802)) (node (lf 20804255766) (lf 128108608659657) (lf 136352864600136) (lf 20804255766))))) (node (node (node (node (lf 286725) (lf 172627486793770) (lf 7449894987) (lf 123159530176596)) (node (lf 5435957257) (lf 5973286921) (lf 17249018049) (lf 1130534358420930582)) (node (lf 1286173) (lf 51133264076821) (lf 3178833) (lf 1130514569895690302)) (node (lf 3959808043) (lf 6510338139) (lf 116559775957036) (lf 3959808043))) (node (node (lf 2483101701) (lf 532543) (lf 811091) (lf 1130493675550572552)) (node (lf 5570256915) (lf 14631395522) (lf 3227913) (lf 138000520839200)) (node (lf 2080595991) (lf 1777753) (lf 3457387) (lf 1130534363252768862)) (node (lf 95119232770189) (lf 1013431976714764496) (lf 1785946) (lf 95119232770189))) (node (node (lf 1122313) (lf 1153027620231151800) (lf 2007269) (lf 1130494775330652172)) (node (lf 253975) (lf 7449731147) (lf 3244321) (lf 1130534359360454692)) (node (lf 10625756950164884652048) (lf 16711950553) (lf 3375485) (lf 10625756950164884652048)) (node (lf 7449468967) (lf 57731139018789) (lf 8043645209526441345082) (lf 7449468967))) (node (node (lf 253969) (lf 125907571876035) (lf 2105595) (lf 1130517865612050452)) (node (lf 32437539397651) (lf 123159329751240) (lf 3506485) (lf 1130525563669954602)) (node (lf 3020202019) (lf 6241869909) (lf 1277980) (lf 3020202019)) (node (lf 106114751766673) (lf 1108016365787996386) (lf 8265123235300205346880) (lf 106114751766673)))) (node (node (node (lf 548899) (lf 9224227824150619963546) (lf 199018987405386) (lf 123159932829786)) (node (lf 9731940489) (lf 128107668906181) (lf 3187075) (lf 1130496975293464602)) (node (lf 18143888187405) (lf 12544200349672429731860) (lf 3391835) (lf 1130531062570352702)) (node (lf 95669055742114) (lf 778331) (lf 116560715481146) (lf 95669055742114))) (node (node (lf 4630683653) (lf 4228341791) (lf 2056439) (lf 138001058430984)) (node (lf 14161207443) (lf 5436432397) (lf 3162383) (lf 138002265882656)) (node (lf 6375596055) (lf 6510288969) (lf 3359091) (lf 882809992917844030)) (node (lf 8707709976289488486540) (lf 1153045214430691536) (lf 1884262) (lf 8707709976289488486540))) (node (node (lf 145140366835721) (lf 565315) (lf 206716307046488) (lf 1130514566540247052)) (node (lf 14563860629) (lf 14027448523) (lf 3211559) (lf 1130507971215212582)) (node (lf 2885984291) (lf 52232909840411) (lf 3473789) (lf 2885984291)) (node (lf 12819243183) (lf 1603338648727093284) (lf 8265123232001670463546) (lf 12819243183))) (node (node (lf 1302673) (lf 125907571875973) (lf 2105581) (lf 137998775877654)) (node (lf 50031738707987) (lf 1728595) (lf 3424567) (lf 1130514568956166192)) (node (lf 125905692565667) (lf 794717) (lf 8043645193033766928412) (lf 125905692565667)) (node (lf 12550824099) (lf 1108016365787996326) (lf 123158187999296) (lf 12550824099)))) (node (node (node (lf 1597573) (lf 12685107357) (lf 1957999) (lf 125359358771296)) (node (lf 14026940553) (lf 1663051) (lf 3252619) (lf 1130511268944838682)) (node (lf 990895282651873428) (lf 9003002017000365523092) (lf 3408225) (lf 1130517869235929162)) (node (lf 1417261) (lf 1008928926708908190) (lf 125357211287616) (lf 1417261))) (node (node (lf 11074084997) (lf 105565935485086) (lf 2056419) (lf 1130525561388253192)) (node (lf 10182981046450943836164) (lf 1495245659191148556) (lf 3293455) (lf 138004682096672)) (node (lf 14966579355) (lf 66526963769429) (lf 3252619) (lf 14966579355)) (node (lf 3288719403) (lf 811075) (lf 8265096202707324796972) (lf 3288719403))) (node (node (lf 3020136461) (lf 6644392003) (lf 9445854497302812360920) (lf 1130485979774369812)) (node (lf 14564139157) (lf 16040714443) (lf 3522861) (lf 1130525563401519142)) (node (lf 11476967587) (lf 12765570287955624935450) (lf 3383707) (lf 11476967587)) (node (lf 16040452267) (lf 9003074083391570215076) (lf 125356808634426) (lf 16040452267))) (node (node (lf 1695903) (lf 1026937276495052932) (lf 1941693) (lf 138001058545686)) (node (lf 10404369013426501148690) (lf 680003) (lf 3522881) (lf 1130531061630828592)) (node (lf 1368103) (lf 761885) (lf 116558702215196) (lf 1368103)) (node (lf 20669825044) (lf 66527500755017) (lf 116561655005256) (lf 20669825044)))) (node (node (node (lf 106663500726404) (lf 1564735) (lf 16040902862) (lf 1130480481410842632)) (node (lf 1812111379) (lf 6107521091) (lf 3350935) (lf 1130531060154433562)) (node (lf 1302559) (lf 6376071191) (lf 3424613) (lf 1130525566220091472)) (node (lf 26941055082509) (lf 53332690018337) (lf 123159530176596) (lf 26941055082509))) (node (node (lf 13221601413) (lf 175926223028272) (lf 1859763) (lf 1130485979237498892)) (node (lf 14295408773) (lf 6376005711) (lf 3195163) (lf 1130507971080994852)) (node (lf 999903581552459926) (lf 136903762026697) (lf 3449251) (lf 999903581552459926)) (node (lf 3154468903) (lf 15504007363) (lf 8486511174787770613804) (lf 3154468903))) (node (node (lf 774704907479523460) (lf 5704851525) (lf 9445854496202495295672) (lf 1130496974890811412)) (node (lf 118759605059732) (lf 6510223433) (lf 3375413) (lf 1130507971483648042)) (node (lf 12013854883) (lf 9224371956933029609626) (lf 3539327) (lf 12013854883)) (node (lf 1450033) (lf 7047274535) (lf 8412616123096857378880) (lf 1450033))) (node (node (lf 1140957193) (lf 4899512329) (lf 25636487262) (lf 1130517865746268182)) (node (lf 981871590655615122) (lf 14295916691) (lf 3293511) (lf 138002669437008)) (node (lf 15436464295) (lf 15101305045) (lf 8412724189696705167388) (lf 15436464295)) (node (lf 16711688377) (lf 136904835915977) (lf 8265123246295321624660) (lf 16711688377))))) (node (node (node (node (lf 548869) (lf 172627486793754) (lf 7449894955) (lf 125358553464916)) (node (lf 3288604689) (lf 7047028745) (lf 17248821441) (lf 137999044313114)) (node (lf 18143888236565) (lf 48933972254741) (lf 3391829) (lf 1130517868430622782)) (node (lf 10994520702001000833058) (lf 6510338139) (lf 119858310889516) (lf 10994520702001000833058))) (node (node (lf 4630585349) (lf 4228341807) (lf 24831082578) (lf 1130494775062216712)) (node (lf 10134659219) (lf 119860593516738) (lf 3178765) (lf 16845832224)) (node (lf 4228112411) (lf 6510288981) (lf 3539307) (lf 1130534363923857512)) (node (lf 97318390243469) (lf 1153045214564942040) (lf 125359358771296) (lf 97318390243469))) (node (node (lf 145136608681988) (lf 1153027620231151792) (lf 2007253) (lf 1130496974353940492)) (node (lf 10604437650) (lf 778319) (lf 3277089) (lf 1130496976098770982)) (node (lf 10625756967207516225552) (lf 16711885001) (lf 3391869) (lf 10625756967207516225552)) (node (lf 7449600047) (lf 1603338648727339076) (lf 105565599039546) (lf 7449600047))) (node (node (lf 385055) (lf 125908377182403) (lf 2056429) (lf 1130525562193559572)) (node (lf 50029725442067) (lf 114912791167120) (lf 3522869) (lf 1130531061228175402)) (node (lf 6778298403) (lf 761947) (lf 8043555121041219354652) (lf 6778298403)) (node (lf 864788446912544912) (lf 9076870068535266394278) (lf 8412697187890150195264) (lf 864788446912544912)))) (node (node (node (lf 1161964990027153412) (lf 9224218816401005428890) (lf 199018181902378) (lf 125358956118106)) (node (lf 11879456909) (lf 128106595131529) (lf 3195139) (lf 1130500273828397082)) (node (lf 86322065875085) (lf 9003002018649834406084) (lf 3473755) (lf 1130534361105285182)) (node (lf 102266259734699) (lf 6376087631) (lf 119859250413626) (lf 102266259734699))) (node (node (lf 4630814725) (lf 105565935583406) (lf 2023651) (lf 1130507969201946632)) (node (lf 14161240211) (lf 5033730061) (lf 3211535) (lf 138002668584992)) (node (lf 6375858207) (lf 8120967257) (lf 3391859) (lf 909831590682116158)) (node (lf 8707709974640019669132) (lf 6913040483) (lf 2031736) (lf 8707709974640019669132))) (node (node (lf 13490004101) (lf 5570601027) (lf 25233924200) (lf 1130517865075179532)) (node (lf 12416376969) (lf 14966989007) (lf 3227943) (lf 1130511269750145062)) (node (lf 6644080675) (lf 50033349713947) (lf 3506557) (lf 6644080675)) (node (lf 16040468655) (lf 9003074085041039229124) (lf 8486484160886587736122) (lf 16040468655))) (node (node (lf 1433745) (lf 125908377182341) (lf 2105565) (lf 1130494776001740822)) (node (lf 10404224882845128286226) (lf 696403) (lf 3359035) (lf 1130517867491098672)) (node (lf 94569074278532) (lf 6510321693) (lf 8265006121918684200988) (lf 94569074278532)) (node (lf 12550824083) (lf 1108016365720846502) (lf 125357211287616) (lf 12550824083)))) (node (node (node (lf 1335443) (lf 12953559213) (lf 909415) (lf 136354475212896)) (node (lf 14027202705) (lf 6107521091) (lf 3260675) (lf 1130514567479771162)) (node (lf 990895282651873420) (lf 9003002018649834291348) (lf 3490145) (lf 1130522267282505802)) (node (lf 26941055131685) (lf 123160269275294) (lf 1572928) (lf 26941055131685))) (node (node (lf 13221568645) (lf 105015844126878) (lf 2056403) (lf 1130531058946473992)) (node (lf 14295408787) (lf 1695823) (lf 3326223) (lf 1130494776941264932)) (node (lf 12819095703) (lf 66526963769417) (lf 3375481) (lf 12819095703)) (node (lf 3288719399) (lf 15504023779) (lf 116559775957036) (lf 3288719399))) (node (node (lf 9887652997286160605188) (lf 13624713411) (lf 9445854497302812360888) (lf 1130488178797658132)) (node (lf 14564139145) (lf 16040845519) (lf 3178801) (lf 1130534359494672422)) (node (lf 12013838499) (lf 122610245066907) (lf 3408255) (lf 12013838499)) (node (lf 12819226791) (lf 9003074085041038983332) (lf 126456320278586) (lf 12819226791))) (node (node (lf 1695919) (lf 647241) (lf 1810621) (lf 1130507970141470742)) (node (lf 102815008792731) (lf 679955) (lf 3547567) (lf 1130534360165761072)) (node (lf 1324114368627269666) (lf 15101305051) (lf 8412697168098940895260) (lf 1324114368627269666)) (node (lf 4228177943) (lf 66527500738633) (lf 119860189937736) (lf 4228177943)))) (node (node (node (lf 1089541) (lf 4362592315) (lf 16040902830) (lf 1130485978969063432)) (node (lf 5570207763) (lf 119860593516738) (lf 3449251) (lf 1130534358689366042)) (node (lf 2214846491) (lf 729111) (lf 3457381) (lf 1130531063778312272)) (node (lf 1351104630041640972) (lf 53332689952801) (lf 125358553464916) (lf 1351104630041640972))) (node (node (lf 11074183301) (lf 175926223028256) (lf 1728691) (lf 1130488178260787212)) (node (lf 954848892909928580) (lf 7449747535) (lf 3277083) (lf 1130514568150859812)) (node (lf 53330676293661) (lf 14564368585) (lf 3539321) (lf 53330676293661)) (node (lf 4228243499) (lf 15504007331) (lf 123156845821996) (lf 4228243499))) (node (node (lf 85771571798148) (lf 6778593349) (lf 2056411) (lf 1130500273425743892)) (node (lf 118759605059720) (lf 12396644407632502259728) (lf 3391797) (lf 1130514568553513002)) (node (lf 15235080355) (lf 9224362949183415074970) (lf 94568469331996) (lf 15235080355)) (node (lf 11215908654132681342992) (lf 61029808365607) (lf 8265096213702441074752) (lf 11215908654132681342992))) (node (node (lf 2214731789) (lf 5973352521) (lf 25636487230) (lf 1130522263792844822)) (node (lf 981886983952629915) (lf 1744981) (lf 3342663) (lf 138003608961118)) (node (lf 126455515504802) (lf 15101304989) (lf 123155772080156) (lf 126455515504802)) (node (lf 16644571321) (lf 136904835899593) (lf 8412697198885266473044) (lf 16644571321))))) (node (node (node (node (lf 286739) (lf 9224227824150620029098) (lf 7449698347) (lf 126458065109076)) (node (lf 5436088337) (lf 128107132035269) (lf 141303889002688) (lf 1130493676758532122)) (node (lf 18143888236557) (lf 51132995510293) (lf 3490133) (lf 1130522266477199422)) (node (lf 102816082665643) (lf 794719) (lf 123156845821996) (lf 102816082665643))) (node (node (lf 2483134469) (lf 516155) (lf 2056437) (lf 1130496974085505032)) (node (lf 10403094675) (lf 5436432453) (lf 3244301) (lf 138001460477984)) (node (lf 6375596059) (lf 5973385289) (lf 3285391) (lf 855785093397463048)) (node (lf 130304007577741) (lf 1153045214564942032) (lf 1835104) (lf 130304007577741))) (node (node (lf 1188989885118226436) (lf 1153027620096901296) (lf 16712130791) (lf 1130500272888872972)) (node (lf 10134659209) (lf 909391) (lf 3260709) (lf 1130500274633703462)) (node (lf 1335331) (lf 1794139) (lf 3416479) (lf 1335331)) (node (lf 11879702699) (lf 1603338648727339044) (lf 8265096210403906191418) (lf 11879702699))) (node (node (lf 647199) (lf 125908377215173) (lf 2056413) (lf 1130534358286712852)) (node (lf 50031738724379) (lf 123159329751184) (lf 3359031) (lf 1130534359763107882)) (node (lf 6778363941) (lf 6241869853) (lf 8043618171436002656284) (lf 6778363941)) (node (lf 97318457409680) (lf 1071984270166999206) (lf 119859653066816) (lf 97318457409680)))) (node (node (node (lf 1204357) (lf 12953559227) (lf 15906676909) (lf 126458467762266)) (node (lf 14026940557) (lf 128107132035209) (lf 3219847) (lf 138001058578458)) (node (lf 846763051944411276) (lf 9003002018649834406036) (lf 3490139) (lf 1130525565414785092)) (node (lf 102266125508770) (lf 123160269373646) (lf 1523770) (lf 102266125508770))) (node (node (lf 9463472261) (lf 105565935583390) (lf 2023635) (lf 1130514566271811592)) (node (lf 1220629) (lf 1495245659191197764) (lf 3244303) (lf 138003205521440)) (node (lf 10671579287) (lf 8120901705) (lf 3424627) (lf 999903583229689918)) (node (lf 8707709976289488437388) (lf 827491) (lf 7084387488397454164012) (lf 8707709976289488437388))) (node (node (lf 109960827576452) (lf 614467) (lf 25233924184) (lf 1130525561656688652)) (node (lf 14563860617) (lf 16040730831) (lf 3309863) (lf 1130514568285077542)) (node (lf 2886000675) (lf 12765570287955625001034) (lf 3539325) (lf 2886000675)) (node (lf 11745452199) (lf 9003074085041039229092) (lf 119859250413626) (lf 11745452199))) (node (node (lf 1695889) (lf 954873085387358340) (lf 2105533) (lf 1130496975025029142)) (node (lf 10404368998033204142098) (lf 6107603027) (lf 3391803) (lf 1130522265537675312)) (node (lf 1026915284114751620) (lf 761941) (lf 105563585773596) (lf 1026915284114751620)) (node (lf 2523172) (lf 1908841) (lf 126456722931776) (lf 2523172)))) (node (node (node (lf 1597587) (lf 12953559197) (lf 909391) (lf 136354743648356)) (node (lf 1204243) (lf 745547) (lf 3285391) (lf 1130517866014703642)) (node (lf 8117414155484147122316) (lf 5973368855) (lf 3514795) (lf 1130525565817438282)) (node (lf 26941055131661) (lf 122610177917086) (lf 1638472) (lf 26941055131661))) (node (node (lf 10000375941) (lf 1581121) (lf 2056371) (lf 1130534357481406472)) (node (lf 117108525670547) (lf 5436465227) (lf 3277077) (lf 1130496975964553252)) (node (lf 14966579351) (lf 123709622493385) (lf 3408249) (lf 14966579351)) (node (lf 4228259887) (lf 15369789635) (lf 8265123224305089069100) (lf 4228259887))) (node (node (lf 95118293082253) (lf 14161584323) (lf 9445854497302812229816) (lf 137998641659924)) (node (lf 101165137297544) (lf 1071978771065200842) (lf 3244337) (lf 1130500274902138922)) (node (lf 15235063971) (lf 9224371956933029675210) (lf 3441023) (lf 15235063971)) (node (lf 16040452263) (lf 1892455) (lf 7822320312737077985344) (lf 16040452263))) (node (node (lf 113261375897744) (lf 1468229558850879554) (lf 9445858999802391134396) (lf 1130511268676403222)) (node (lf 120409073885339) (lf 14698586323) (lf 3162439) (lf 138001461477438)) (node (lf 11678310562) (lf 14832853205) (lf 8486484144393913319452) (lf 11678310562)) (node (lf 20804255782) (lf 136904835916005) (lf 126457259802696) (lf 20804255782)))) (node (node (node (lf 872488965) (lf 4362592315) (lf 16040706222) (lf 1130488177992351752)) (node (lf 1812127763) (lf 13826089154) (lf 3383707) (lf 137999849668640)) (node (lf 2214846487) (lf 778323) (lf 3506533) (lf 1130534362313244752)) (node (lf 97318390292645) (lf 12986944728738600517712) (lf 1736788) (lf 97318390292645))) (node (node (lf 13221666949) (lf 106115691389105) (lf 9224480056518695862450) (lf 137998104789004)) (node (lf 1237015) (lf 647243) (lf 3178785) (lf 1130517866685792292)) (node (lf 53330676293649) (lf 16711885013) (lf 3187075) (lf 53330676293649)) (node (lf 7449468971) (lf 1876069) (lf 125355869110316) (lf 7449468971))) (node (node (lf 94567664820356) (lf 6778691653) (lf 2056379) (lf 1130507970007253012)) (node (lf 118759605043336) (lf 123709085573321) (lf 3424565) (lf 1130517867088445482)) (node (lf 8338730055520019054755) (lf 1810525) (lf 123155772080156) (lf 8338730055520019054755)) (node (lf 1369121227842879504) (lf 7449927719) (lf 8412670166292385923136) (lf 1369121227842879504))) (node (node (lf 2214731785) (lf 7047094345) (lf 25636356158) (lf 1130525562327777302)) (node (lf 981886983818403986) (lf 51132995625029) (lf 3457357) (lf 138004682702958)) (node (lf 1400875) (lf 14832803997) (lf 125354795368476) (lf 1400875)) (node (lf 1531963) (lf 128108541542600) (lf 119860995244116) (lf 1531963))))))
set_option maxRecDepth 524288 in
private def p16921 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1f0e355811f0cf11ade08d86a1023a047c34587810cdd135620386aa8337066c3e18644891706e403484ab0916135435b44b983a2117c0c6819309711ade22f87c88337066c0cb86b68f9b14cc25140c9891e06e40cc845f058e1f3c3e681350f021a240ae869f046e04740648659020a1e723e6c1990f9e19b43e6811f0d3d1f3e042869e8f9b0664336848f058e06e403484ab091612fc34f845f08ba057411b814507320e3c19086d28f97101c36747c982ba08dc0f047c788ba0c841cb86d289db154c27647c5810a020431047c3832a19023e0c02100891df61ef86ce83bf1df40ef47bf87be1a223a2c42508c21d14295443f887e11fa3dec08f0f7700e402d44fb89f613f6017805a89f711a423380c70225045e2348467005e00c408b44f7803e126402481750942002c24584f704ed12d61658798893713f4034849b0969126626484cf0916126425084fb0f691ece3d981b908be11743458627058e183c2ea80e9092701a425584af0916124c25084f90f6b1ed402447b980d209dc257853309f11eae0d1818c857b06e422f845d0f560af430785d50302077c26a848b0956132403487a301d21a223d5c45d0da21e8c16384cf093213ec13b824f0f421c4a3d1c14f02e91e6622e82a08f1311741cb46b9802a064224bc1d1032106662478497033115960c0858e806700cc3a741998f461e240ea846908ce117c22e823502ee01cc08d8139026200640a88115054a1eac3cc86a30d1a191c35c86d70de21bac083834b033215923ccc7b9080e06e4355864b0d2a1c5c042810705921e623dcc46908ce045422e86450d6e1a2c35086dd0dc6066c083834b0ac91eae09a87890f5619ba24bc1d50ee2125a3dbc46908c6117c123815c8bdf10542f747b5800a09da3d9c089010218c23d8c02300fe01143d7c0690ef71dec2504497892e07540bb44bd8a4e12f23d6c1d50f2d1eae00c845d00e604d41528791880e19e224bc01108d211940ea849703521dcc02f449788be1eaa247c46908ca117c24b848f0f0a07543c881a90f5705640c8478788be08fc0ae47858f0e1e123d4c1d104691e163c286f50f23117c3c8815c8f4f072c3cb4785891e1b5424b819308d211940ed81a90f0a12e404286b28f0b07443b982b5058a01dc09c8722897306d422f8784891f123c24b819308be068c0d286e70dea06cc25c811b02721c8c35982c5010a1e163bf8783846e057237fc1d5046912e624784b9020600e43b9805c89731acc3cb8075091e125c0d286f5010a1e140d186e70366117c22e815d046e050425f848b095601a41628782891f194424b87a30d6601f40e584b90dce1bfc3d38139026a04c439186830d3a041c1628785091e01a40dd81770da91e9e24b87a30396117c3d346ff892e1e8c0e5845f0dfe1e9e3c882308dff194424b86b3002a1e5434e810709721b9c2348465035a054436a81bb003201f43c2845d00e604e409a82a50e461a0c38c82c5013e0d2c37f44b98ca2125c3d186b300fa1e140e5819308be11740cf81910d86005400c80270f2a1a740838055094a122c25c87a7046201cc09c8135054a1c8c3418719013e0d2c07747a7892e1e443d1c46908ca117c0d581af03a21e8a3d2c1af0f47054c0c847a185a20e5a3cfc53f09ed1bfe0778069097615042564497892e1bfa247c09f091d1e760a080690ef612fa3cdc45f08ba03f224bc45f092e1e6c37a823f046201ac0f2479b8f121b9c2c481950d86065c3288039092e1acc3cd81030ee6016a3cdc0850f0a06cc3cb8139026a04c439186830d3a0b143ccc09f00d2123e25584ad0916123c25f84bb02860e0c077479788be08d23cac1310459125e2c487890dce117c03681b103961bd40ca81970d86194401c805b0206057411b86b3010a1e140a084c5092e13640f047938e460c843414791847e1bfa3c4c45f0f111e3e043871e8f1b0d2c15087188f17133c034849909651e0622f845d0f011e260e8818c8f0f1acc3c2c11b08be117408e811f0d3a1e043414783872e1c8a3c0c0a902011dfe0ee877d80d213543bdc53f09551de604481dd09aa122c25582b900d11dde0818105020e199c3288775806e016a3b9c45f00d601b411a477182a205da3b7c4650866109c019803507a5127e01a874a887f154424f822f8a861182116c45f08ba04020aec22f00e208b20adc15b02ba10fa3b4c76909d913762a384dc82ab055400d44e78aa6139a3b6c13d04791dae2a8855309b5137e0f8815788c2055c26f452f8a5e1092284c5530a111da62a98534893b127427581f88ecf117c104820b03d6062a3b2c53b09bd1d8e10b847685d3073c0c542e385c601bc174476188860f34238830c8ebf088c0fb475d864e0bb4184475b84121d5c0a9875983a2062a22dc48108b5083622f821104191d5e22f820c8eab085423b4753826e031228dc4610a36055e29d854882ab05540ab843e8ea3120c22d4459888e11623a7c28f009d1d36146804e872318bc1a58632853b095414e438f872201cc1c7474b81260a24027429d85960a723a4c365052e1d1e1a784610a121d162a985428e8714dc28cc5470a311d0616f82e100ed1cfe29a873d8aa6154207dc0ad01f51cee0eb81768e730cb439bc3290c050bee17c82fb00351cd610e82028e670d841c182f1069d1766196832f0bb1) (q (ReplayFast.packedGroup 6 0x46c038845f05921b54359870d0e460b1403484ab0a7e128426b86e70322054c02286c289af030434e811b058a01a4256854109a212ec039806b08ba08040a7818503261ddc3c680f08593089406482c90da60b1c26b86e3023601cc22e8069095e14cc27c84070e2e0a94124825507be20ac38744d7823601cc038845d08be064400c8147054a1c5c16184cf87be1302164c225099e007409a82c908f21b2a164c2c9023601a42578533099a01c422f83df09aa06440a3817489ab11e436d44cf803a04d4039845d054211e4259c4070e050896038807f010201ec04186b30d4618fc35681a1096a1354350401d8192007408d80710cda19fc11282c5096619bc403868303860f7c260808100f6209c33844c18f1605d2259c01d00e601c43fa801d0cda06ec064867f058a1e4408d807308ba0a94124825507be19dc13d827709f214cc257806900fe19aa254c43308560fb2064c01d026e19b411281390cea07040398071019205d41eb842107be1a0a112c07108be051c0a781910cdd032609b801d0cd601fc33681390cea070408d84cf0a2212cc034807300e2105c3fa401d803a032411284a382721a9a112c01d06421ac20eec5470a5a1092064c1f5003a1a7a01cc45d08be089c2e1401d9066007401c80c90f0e1b22064c01d106600e403980710d8e1edc20f80c8807304e41128039098a149c26c81dd03c30c8437841dd80fe06d40f04039823601fc0a08103028a077409c80c100d6128c08383870c9e1b0401c805c89470e1c34c41dd88be089403f80c1023601c402284a30a66130c26b8145028212a434681b503ba064c0ca818d0d1512a60818139020a041c1c386f10c9e19940da81dd0326042a112c1390f0e068e19086fc808b008c022401d817e030409d883300fe01c400e86890d9612a432182250206041432c810b0346130436586c5037a064c08d86c7100e1b54163877e900f01cc3e6c071083d068e0c981a103461b1c35a81b70046077402287cd09ad0896254864301821a24419807f023601c422f814104ea131411282010a4e1b1426c818d0342064c0ee86c689530304344883300fe046c038845f020e050413a84c50402149c36284a9031a064c00f80548983046c03980710342069436286b5037a08040a58275020a19640858193030a107c26886d50a820b1c40b4275813e1304076401d818201fc08d807108d2119c23181f5003a040c08a88370282091426184c5034214cc29386db094612c40dd8069100e09d4023480780d601c401188070d7500760fa801c9067117c11b815d106607d441b801c8f5f1ebc025401d9072030405f813b08ba00741c7839910790076035801d003e0174324483d81821a4403f811b008e128c29984c3107a050a3f5c07108be051c0a787ea90730a0438280c1017e20e409d483d80d60414083865f0fee192241cc45d107a0e3a41bc0c108be05740fa80bf027601fc08d845d020620e40a184c30a66128c41b838f05021c1441ec3a110770c7438348398182117c0ae80bf02761174405483780fe012a260c45d0976150426088359016050a419c23708be057411186ca8fef00dc02e47b187ae1082340c6e7033e1b0a244c4210de906ce190869882fb06f40d986e8818305f43fb81330262046c039845d0d021b4c38486b1101a01fc37181bd105a1b04011814b0f620114250853f09120afc38b82a5049203040064831880e1c5a417c1c50dcd20b603887708d030c840bec7f7026604c43c0811b0cda19ac33a867f101a01fc162866f037a01a425584af0a7e14cc25084f902fa19e420386810d0505f6039807108ba0a9400c824904aa05f433b83d7105709ec13b47b587ae05e2340c07300e2108441283d70d020a143da4829873a0b72412c07300e20f8421047f7904a1e04098867500e21fda413c1a10c7520960fa81310266208e190870890430b04034481f8dd207d433847df88be072c3ef481d903a1a720cfc153033d207610086e690370a9437541a188be06840c64819839a107a40bc4ad00d1205636b82010dd1067e22f819f031d204e219842b07d120461b082f107060d420f2c41f0de903f6234846708ba117c0e481e500d6023407e822d014e0462406c45f101913be2a384ee901f119c22e8463071e0e5c16f83aa8f77033430f41a5811a06943dd480d82b2073c0c8480b87320e3a3fbc7810fed202633f84790d05201e0d281e6900b07240bb4803889a200623085370a8e15123ffc0690ef71dec02347fd801e00bc08c80fe8ff711a423180d104851fe60e687d68fef01cc099867f08f21fd620f86828fe707ec12147f183921dc20b6c45d08be040407e846908ce005400780a702da069408c450b8a8e142a29cc53b0a711fbe34887810ce914162a385048fdb0a9438147eb83221b6a3f4c7a30fcf0f5c20d47e5870e11fa3f1c7990e051f8638182c30e191f7622f87dc8fbf04c411a47dd831e063400a807104591f6e0a3818e8f0304bc3c0410d88ba117c00f80210c92197c053810d01fd1f6611382048faf0b3c20f47d58aa6154423f47d38d16101c34a43918722187a3e8c2d5083d1dd616780768caf093c006465583b2107a31cc0a70f29042e0358774821304240858639020a18f2085c10b020e1952084c6570d0a042431f47cf846a07643e4c073083d) (ReplayFast.packedGroup 6 0x2c1c5872307ba20d620386e287bb0e2c369800b0e460b0c09281c500d20d241a6883507ba1bc2201c4030e890f760e2845f03be064c0c7814709820f743a24835895a150424684ab0a7e12941c5845f038e06840c681910c9e064c0a38295803e039602a829501ca0032419c82d0d5920be16582a0905320a434f482d8596025403b470d891e1c32332c6650e2120ae406878d88f21b9a060c01d00f2020403d8083018201dc16586ed034219320d8c4790e31002e22e800b0f1a0b4c15282550e1e009413d827501060ae420f81b103b21c2409287fe8f1b002c38b878d105606c40e681d703b2074c37886d30e121b8c040814f024a0a6416782ba90571f5c3c6482781020afc32c478d80161c5c38d8083056e1e3403a81b103ae07640e986d30e121b8c0a781250575205e15b824f0fef0a0413b478d80161c5c38d878d0e121ed600e87968f1b002c140824f056e020c092838d0dc606f4364c069095e14cc27c82770d830f5c20e438d88be20340c886d302a607042d786c08017002c03a834b024e117415081d303ae07340d880750dba1bac36780810719106e04082c507b619621c6c14f08360f5c1c684c08caf0a8438142bb8fce1302005c41f00160d2c00e845f05a608d4381400b8fae002a075c19709b10186234846508be06340c8807702a6205a005c0eb0cae06f440d841f06961c4c0418127057601a4257853309f212b42a084d1097612ac29f84a100de0a04005818500c203b4325c001008d002e0a3800b029e09dc3da86ce80c3040c0c9806100a6192a32bc1270fed03ae07480eb0d921e340ec86570e111e3600e845f0cae08d438446c988ba1b243c6834b003a117c381882583b208d232bc45f04021b8c40681d3101606443698717028e054c0e086c10046195c3eb871a8caf020c15b8069095a1504246865690370b4c20f4817811e06ba405c45f03a6064400c845d05a60a923c6c201069603a422e878d0fef0b141a5845d0d9219ce22f86dd0e2620340e980830ce51e36167877b05421b723c1c1b1083d1dee167870183a6107a364c2d3054119ce0c882810d9e054c0e086bd0b5f01a4011877a8acb1c24251c3210ce909d625a871a81831b8c36f834b096a1b7200ec0c100fe020c35684b50d56007440686a1100e092620386b2800b001402341a38f0e1b6209dc6b30e1a1ddc100819301e6001c0c241358cfe0d2c33c410b8a661242071c6f30b5d0306060801d101a046c403856501c61a74345878d037e01a2071c45d01c6117c2e780e3026a1b2408d81a3021604e425182750ce9042e09a8565100e046c085813b00d1042e08581a381ca068a071c0e3026a1b242b28807003a203408d824900d204ec09c85af8db606fc386413b803a2034060813b0b5e123a124c6c902361174255853f097e042c41a84a2821712ac29f84bf026a042c060811b08be04ec3c386a50f06050209ac6c9100e007440681350db61c34259801d101a159408d86c9100e1c3436d81bf00d201cc038845d034b0a9412482550e01038e07181a3834a04e40d145af837e1fda0d1c1a5026a042c3c381a30ce5069608186c90aca201c085801d101a046c36d870d0d4e06fc08380690c9212b40d285410d7612342d74809901603cc04f8808901708043fbc66f0f6f0c84371478d8aca201c00e80c100e601c422e87b7054a092412a8692820b1a84082865a8f170a0402346c9803a20342b2811b100e1bcc03484ab0a7e12fc36487b710161b9c350878d0fee1e2c23c86e28fef0074406806b020604143fb865a9017201c36487b7003a20342b2811b0de601a4256854109a2080440b81850326202a40bc01d00e2051c0bb480b82161fd6035807103cd092e03484af0a6613e413d824b04ee1fb61eb817a8f6f007440680c10f231f4c34e478b81820074406868b02361e2a3c6c01d101a1a84060868b0236191408384790dc61e2e09b866f04ea08740a046f3837a20ba364c07308ba0a9400c86c8849312bc29984f90492006413d87b504ed1b2600e807102ed1aa63498665804a09ec0234565900e122616382b90a5a12d438f43d989461ac214dc80b05b907963c386fc8217159408586e9026a04e40f0c1e10ce1042e2b2807300e2042c16381e4850b0804004829b01e5042e00e880d0aca1b5c0de811b00d212bc29984f900e6117408586f3050a0f6413b8249049e206a1ecc07300e20f5c1ec8488821703042b2868d003a203436b8201023611a423288250dea1a8c23c86f1026e19c413a8103020a041c32e8647105a06a4085456580e601c420f85648cb30a1424945658aca1acc00e85650332203426b811b0d42101c1638069095e14cc27c82c700e6117420a86ab054a092412a827704f61aa22d7c01d101a1b6c039845d0046052c0068249080e1fb22b2c46308d200740398071083e0664122880d08be16bc2b285c50302089c36d4565901a117c11c85650db516be00e880d00e601c420f819909ae118c23482450182046c2d7845f0efe171420b881d0e1916be03982390e1a16bc16187e28b5f046c0ef452d858e0afc38c45118e1204dc33a44d9847208042d744d782fa06dc36d401d80e601c420f801c85931a2c0a784c0819308042e5401d803a04d40648225844a070c0e286ca844b1b540e0870c8193089400e81350192))) (q (q (ReplayFast.packedGroup 6 0x1e9a002c13b0016001440c8832907b0dcc3a248338e1a1b2c13ac45d086610ac13a4005800a04ec38286cb00161174219842b059e0fb43d9870c8277007422e813b056a0e5c41982c5058e1c8a419c2b5103104ee09d80050f56002c22e843308560b3416a86410da209d61f687b2827709d440c8833024a09d440c822500d20894002800b08ba10cc21583ed02761ece1ef860e827712b42a084d109760494005871f0ce60254100813b01e109d60028275044a10cc21583ed0f6620ce369882988f21b523d9c00b08ba117c3d9880987be089c2e647b3824a01a425685410976002c391871f0ce60b2c0d8820101e203cc204872186e6028c3a24275824a0014005801d059e1c6c36881c100d212b42a084bb064203bc33d400584ea001400e845d072e0b54082c2d10e1a041438142758572001400e845d04ea0e5a249c1c700ed09d600282d505a2089424986cf04ea1b52249c28105aa049403484ad0a8212ec255853f0942002c37d812500d219cc1ef84928df70804325c64b01e5000e03484ab0a7e12840248003098119261548744820b101c36d82ab03421922002c2b90502041440c8225000a1c2409386fa800b041440c822505720494002806884eb101c13a438d8d8a06843214005903212bc29984f9095614fc28184a101920a0415c80050fee0f7c41486d281930b642318467074e002c22e845f0e461acc339839d0191041614082b9020a1c243658127071a089437dc069095614fc281838705b90e3603a82b905a61c0c1c686c1102d0e3627c8533095e01a415581bb03cb19240d086da820b0a0415c8125020a089403484ad0a8212ec0f2800b003a03ba0f2c12500d212b42a084bb00ea002c22f88090f260e340c88321028e133c336410585a6049415c810500d206f40e081e504eb1b140d082ab0c8504161698075057212b425785410a6612ec27c80230d821fda077c0c5024a01d422f8015012e02940c880f301de08040824023824a002c004824f01e608040f2400b803a002c13a802300f201fc04080830d4e1a8c0e586ad0db30b3403b45d58caa1c32011c00b08ba00740118396894b117c08e82350d4d0af60e5883285431174152429b882a16aa011c27500160b5438682cd086610ac01187050536066436883ed07be16aa14dc01d00ea117c13a800b059a008c3828231047e1bea011c27500160b5438682d100460a6c150819909650a8600582d5059a0a6c13a870d00460a0416880e1086610ac1f68407003a1bac3be82bc853709d400582d105361c0c3c386f8853709d400582d50e1a101c01140e9895614fc281828108ba0a6a011c00b05aa09d401180e9101a066436d40e980160b541668023050209d438682b501c210cc21583ed008606e407484150387117c2ea41b9894a068e0dc81c30d8d010e02186d70d8a0f7c3d9402384ea008c40681a30db5008e13a800b05aa1c3416882b5086610ac1f682a10db20aac01181a10d8a070c39086b70935008e011811d0c7d1b6622f883c854309d403a801d08be03a415082ab0046068436d8231047e1b62011c27500160b5438682d1056a19140118642854309d400582d50e1a0b4415a86dd0d9e008e0e1802284eb09d403f807b01021a8c422845d10820a84424484b839201da420c00b05a22102424c81904921aaa423c713080e1c7a422c6a1034218fa421c64d03421b7a420c275010601ec040800b059a190438986ed0c9a068441fc4070dbd09d622e800b003a1e84005801d08ba09d415a83968a43072420f42758016007422e8275072d0e8614182810e2a0e84389427584ea06f409280690a42101c257853309f2002c1c082cd0e260a0420a827704a21d2241ec77d0ba914860058521052e1c6441cc2d5106f075c20f452184ea06f40928069095e14cc266800b07020a5c36787a30762102c29085470aaa11ea361c2d51031190616682d50e3d09d6005827508ba00743d04275801609d429686c3038a04940058069095614fc28186410d7b203422e86bd0f5700743c446bd859a1b7c140829a8c831b0c00587ab038a0494252c069003a11740728045052b01d41cb4045895614fc250845f0322054c02286b481cb007422e845f07be0e5c03a8191028e1302011c45f038e067c0d0818d0322064c0a38069095a150424684ab0a7e129414a8023099e1b3c0728642852b12b42a0848d095614fc25286bd052a19023d5c1c5024a01a4257853309f21b743628721803a11741ef88170dbe0b341cb46c3801609d429686e7101a086c112812500d212ac29f84a10d03007422e868105060a04390871f059a0e841c94681803a117422f8049003e008c1cb86510d8601d43d54673895614fc25080450d010f760db81c10d8d09d622e801d0181079636e877b0ce5030616a83968017002c1c583dd018209d4387870903ca047435841e58e4607940df82c7029e133a387c275024a1c3a13ac08304e91c3e39181bf0e1e0b1c20a84928fdb1fb43fb40c180160e2c39183dd058e1b8c40686d303860f7c06088370e12049441c40c187161b8c1ee80810182071c378483989261c3e22e827b05021c3c14e871a87bb0e2c1ee807f0d6106860e381a087bb002c1c587230e2e0f7438488371069079636981e5033120de00e845f0f510f76005838b0e460f74406883487bb) (ReplayFast.packedGroup 6 0x1a4256854109a212ec0eb804b000e1c14167842107ae0f8432c870a800f075c000800b040203cc07880070136040c0c28193032e06543eb86630c9a1afc41b803d00de016a025c1d7101a1b7c167842107ae0f8432c86e4808b1f2c36a40098002060c064822500d212bc29984cd095a150426884bb095614fc2508023001606e4004804504021b2c38683df0f450116215843307da002c22e845f01e603c42e680070136040c20a81850cce19940c98197007e1944047805a8013032411281830046117c00486cb0db61c341ef804a801303240c1822500d2002436a86c5008a1eac23c86d2808b01d402240098016001400080c9037210ac21983ed0306089400e8009034a0184036842b08660fb40058043001600040dc8069095614fc25080230f561994391841b0e4a092e14382e4834b117422f88090dcd00260058001019206e40c182250046117c03a82cd034a00240c641a58dce13540d241b9885610cc1f6845d0da21ecc38f40c98192060e092811d0d4d03260648183000a05f4011800b00d212b42a084bb09a206e4365820101e603c40038103030a064c0cb81950c861ef435a41b9895e14cc26682cf0fd1060e000800b08ba117c251870481930324167877b0f061b6c092818304f2107c03682e48193008c000845f0da21b7c38281c103a60634092800983260022011c0050016008c06480e983321b1c13a86f481970fb42d040c98046086c00080050dda104c16785d48047001401180010dda06e416687aa8047001400086ed059e20dc00286e9024a0f7403484ad0a8212ec00286e9024a0004376800b0ef61b5c40a802301e60a0c04d809f0195000615c80008097077c26081930fb50026111877e8003001400584330856002400081990f0a0fb402140018002007422e80c90012012c406800108ba03a438686db080e195a074c009009620340718069095614fc28180010502007407481a38402068a074c45d0dce0b7423c839907261b8a025c009001610cc215822507da012c074806880970a0402541b98dd21bd423c86f08013000432a8001106e007422e80c905020014004817d0f5d012e255853f0942012a011c00502fa01a42568541097612ac29f84a102fe002c40a864a80130014004802307ba06d4365402380020a0403481831016074c3d8802283071b143f380028013001437486d71016074c2524001800a000440680090332060c09281270e1a1b6c16884b283070014000880d00120664071828100d212ac257853f0a66140c27c81830346080438682dd080a10541b587f704a21d120d1c00b08ba117c2e741838db61b9c23c84150dc6205c16886dc801301d400e845f05aa163403a801d08be08d41698075000a092c1698001101a01d400286db0dae06dc0c14001801610cc215800907da0004074c1250e1a010e22e84150c1d000603a801d08be08d400280090346010c0bf8069050206e400080e90da506e60bf80050346000441486ca800301a42568541097612ac29f84a100160384001804907be0004386881d01e5068e11281a30f09010e002807508be038416c82810012010c0c8801900d212ac29f84a10b5e0b5c0dc86808b5f11741514043885610cc1f680430dcd002603a801d08be0b54004858d846a049a004c075003a117c11a8008819719c437780cb0cb9128e100858c80130b4c03a8281000a117c25180090322054c25286cb0dd21aec0da85ae894b00141ee818289470b4c03a8005049705f40c1c7a700d1002603a80050dae1b6c36281b70d82000a002c0050392002415a841f0911028e3cc8712801300140e4801d030600140e4801d08be08d400480050392203400e80a3083e092c251800503920024051841f003a11e403b80950e3d028e0048005101a028c14e80e300d2129438282cd0e111296004829d000a203435e81a5059a0b4432084070e250a7616a82cf0e35028e004800503922034005801d094a038c051824b8db61c14386882d0965028e03484ad0a8212ec00480050392002c22e86730402092c07980f108f21c44051871f053a06c4204883c8ce711e433944a585a60b3c38987050dbe06f41008069095a10242a084bb01e61c840784009800a072400e80090307049425240c9872e049a004c009000a00740e4879680130024002880d0192060c25186db0e1a101c3f144a3800a203400e845d072e069639186e30e1e20c2064c009000a0724406845d0946038c03480c90db61c3420381a50e0503261c084790191128e00481838a420012004c0050392007422f82350011041622e845f070e172a004c005003a00240928123106619d2004c005101a060c07184a3001204143844009800a20340c180e300d212bc29984f9095a150425d84a30392002c35e820101e600243f646bd901a1b8c255853f0a061af2251c183000a007437d883309451bee03484ad0a8212ec255853f09420a0400586fb10560012419c80504530054062418385aa060c093c125024e1c220c1c2d305aa00144068183106601a435381bd0d41060e16c8005101a002c2338463074e20cc0348183073a1c240de86e28307117422f85cb030608a436d4833800a07243d3c6c1004712bc29984f9095a150425d88170fee008c38146a5873a182a118c01d0396117c118823f0d490016002813b803a)) (q (ReplayFast.packedGroup 6 0x117c02580810202005c15140818002007422e866905720c841cb8698809700043c0868d0d3a02041638069095614fc25082b905420954354404985a620da001c45d0016000400e8003008b1e8403c40038146002c1ee802508ba007422f80030f02040400b82a5008a0b2c168867b06421c6a001c3dd004a000434e868d0d121efc163808105720a8412a869304f6000a012c001003a0b4c40582a1002e095411686930d1a1a24345802504f6020402484a10a7e13243f44021872e1c5a005c00b0146012c40681c50f02018404b849b038a117422f801d0202029c379852d01d20434330802100d212ac29f84a1008e0a041d084cf0725043622e801d072e1bcc03484ab0a7e12fc250845d08be007408080a70f36040c166810d080e1acc11c814081d307143c081a301ca1edc203879281cb122434140978dd61b5c20386f48097002c0518001044a012c04b807901d2011426740978146002c112804b08ba117c00e8101002a1e04072839700160894051804b0f02117422f801d02020054072817d0016028c112804b0f020184296809703c21f740ccc19303bd060e1908716812f012c3c0806108ba117c00e8101002a0394296809709ee06e40a7877d0981039622f80750a05012e215843307da14b4000869d038a1a241ef804b0456070a025c0010d1a020407281c08017002c41b800b00961e0407480a300c2107c0e98097083503a6000801d08ba0e5c03c4097849e0afc1ee801d0f0201a425584ad0a7e1504250848d01d2025c0bec7c70cd9025e22e845f003a040405380970f02053c006802103ea194a074c45d08be007408080a70f82196a025c00b00021a5441b80a300021a3400e845d072e0004344841f03a61a2c0a782bf036e020403c82ba8017028c22f807508ba00740748101002a064409580a700020b5403c82cf009605e41eb83e1001504ae0be84d70dad002e005871d0e26209c376410d8332196c36f80210f15012e22f845d003a028c0748101014e000416a8079059e066415a83dd00d212ac29f84a1021a012c3e08660821b06643e0866280970ad405183dd00020b5403c82cf033201d402540e980020b5403c82cf03320ad403a868d0d2a1a5c0db804a8147000400e845d08be03a40c186910fde1c34080810d002e028c0df84070e060a9415a82cb05a206643828709050204ac3ff40a38306028c0e386da83731e0425241838306007422e839701d2060c000801d08ba06e41528017045a09420dcc0e90306007413a87810372071c27b8231080e068e0d1871684631e043c941b988d2119c22e845f037107160008790830707140c1807501d220341188001003a1a5c34e882d0fa5060e0e28183099f01d4000801d08ba117c166864105a21a5c3898101080e00540c886de8307071403a8001003a133c416869703061c6a267c00100f203a41128075003a117422f84cf0f02040400a8503832212ca27bc78d0dc5133e15a80750002117c34e86890fa606840c8863d028e01ec26744b3863e1294203841a894b1a0c251c1f50da90c7e36281f50cdd002e1408083056a002c33080210ffd071607481c5008a08c622e845f003a08c2022c45f00ea117400e8101002a06443c0831f05a2011424dc1290d0619e4244c4070cdd01163798489058a01141ef81f50d05122604182b50016106e367840583ea19e218fc45f08ba0074080801705b20a8c16b42dd8da607d433f42c58dce0f7c36241c580021a740e2880d0fa60b440e04283863e1d120e2c0010d3a07141408083056a1a241ef82830fa60ae61688274850700040d084f70c7909d600082518d3a070623c8698834b070436240e9839a000400e846908ce117422f80e90d221e6c08080a7034a00043f782d5104506e63cd8101014e06960d2807681d307343fc819901d2107a0ccc07f01061ab2074c00105aa01e416982b501d206f43fc81cd03720662118c101002a20120dcc00100961a5438b878103470c8433c40e98ff2000400e846908ce117422f80e9101a1a2c3cd8101014e068c42581a5811a04620d1c0010d161e0433782d50f6d04b63cf84a08147000400e845d08be1a4405186da81d320640d281cd00020b4c16a812d01d201e40e081a2834b01ec041884283470ad40e680010096066634b829d03071e04190867a825b000400e845d08be1a2405186c481d3000400e845d08be1a5436e80a38d72040203cc129025a19fc3c0869880971b04005c49b102d000600e800b000201e404080830096028c37680e903b21dd2051c04b000201fc118404b83060004040807b0106012c05181990e1a12d4259419988be117400584a303070004040807f0d46000403d807f1089028e37687050e3e210c23c871b080e1c4c16880a28097012c167881900020186040807f0d45012e000808300f60204005845d08be1bb438284a310850006030804b00020ad432a40f38472170a025c001056a007422e804b058a032e1cb87088073088c01c40c9847200e2030c4890001002616386f4800b0ad43804001800a002c0008009091e066422e843308561054065405b80ea08d2004c001000f07643da40018012001c000845d00b61c143868407105e1c0a02dc1a30013002440686db00970014005802388d2118c11182450071001e000818300460014004880d09ae) (ReplayFast.packedGroup 6 0x191c37881070696159a041c45d0dae191435086e3020e08e41a5856a80f3000422e845f0c4e18a43108391040203ca003c0070d8a080400186c708d21174231845f048a1a7c11c85c30696030436940078006001c1ee846908ba118c12280790182022c092807f0402053c05f84ad0a8212ec2688185032613f4041810301e203b404f8134817f028c37686ad0e36021441040a3856e01a404480870d45020e04584fa80ff118c23383a708ba1b5c35086e30dbe01f611c834b073a178a03cc46308d2000c122846708ba0454060846908ca06ac233845d08c6117c1d380790402028c1a585670b96170c2d88053027a18fa03cc64505561b7a003c0010c4e080422e80c1004d000e22f800300e2001c34a88070f2206840c8863d0022000430f82ad05561a4c3a5869680970d2c23c804a80cb035402ac3ab071d009e2318467074e000422e845f072218cc3188621073a172a003c003023601cc40c852d044a001c38186cb0e1a1fac12780550cea027c20386db03ca067c35d8027001a12342a084ad00d20c8403e83d880ab1b2c03988190e1a0f7c215843307da11a4233845d017e1444353834b080e1b6c0f281a1020e04542bb400780060154367840500e62064003871880ab000c0398819044a14b408d807108be0194252807f02fe067c0d0818d0322064c0a380830cda1a7c1c686b5049e027c083802700fa003403c8054810707d4335863b07be01f4260407f8106101c3624065800601cc40c846908c604dc06580cd0486009401c40218d9e1c642028007826e0082001c0030d121a4407481f50cd1000e001817f000e07940cf86bb004e031c3f08703044a117c0e38191028e093c0748675013e048c006848d0a8212b4034807d0d4d001e00181c701d2001c077841b034205fc032838d05561b42032c1f500c9001e063800700fd008623c8716800f117c00181c7032206840638007012201dc16b80e90022002c0278741044e0082003c0010c5e001c06580ef812a1b62074c45f0006071c11481908197000431b84790c65031e00181c708be0644361822903461b0c0d087f900ca0c84051c71b0556193a03cc10b094d019633d82ab0c75001e00086310556186a001c003000e1e44092805b8e06018c36d4007800e1a443618078800f1b0c093400380ca001c02d80030836019400380030106101c36a408383ea0392040c0010c4a07d430e406580060c7c36d4061869a0d2420140078006001c33486c30365001e00180070d86159436187f90402119c23183a7004204d400581828043041416e400b869604d40fa86d2800f19bc36187b68007000c003879100160082025c72308ce118c03240218096008402dc0630e05008622e805b0e3211e4010405b88ba0e5c203842b08660fb4048846708c61c8c1a5806100b601961d380810e3d002e00180070096002c06686f88017001c001804b00ca0b340058063108e080420382b500de1b54359814f010e01a42568541097613440c281930eee03b404d80c70ccd020622e845f040211e42e5839d0d650196037843308560fb416b805b00ca1c0c03fc1b10e2d01960328067880e1c8a032c42b08660fb41a5806100c7101c386406188ba117c10084790b9a1b541ed872480b70a3c1ff876f009d012e000862f008b101c31b40078ff2002c02286970d0a021c0038818808b20643fc800300160b54003804500b6012c35880870539016e38980870d55012e100846308ce0e9c1a58104808b1c1404386a6803b000431080870c61000e00e868b000611741cb80450dcd000e35086dd0dce0b0c005800300d2021c36f82cd008b135437140038dce0b0c0008627095e14cc27c80030dc60b3412782c50dbe09dc13e80cf0dc1000e25685410976000c36d401d8ff21b7c0e680010c4e024400586a1010e001c03b400b801606f40dd86ca8017069436d400785aa0ad4034800700160072012c34b0df9007603781cd03d1002e3fc846308ce0b541d3800108d2090c3dd800100160334319400b8002002c066862c8017000410080cd07220412003c4ad0a8212ec36d86dd0d161b8c001c34b01dd000622f801d00061bfc001801d08ba117c00380010202005c02d82a48003000c000801d08be002c3d4868a8017000434480070016019c03180650006009424787bf0f46126425a82810d2d009600181d91035001e001801d08ba117c0128101002a125c01287810006001c022848e8093149c25b404580161adc20387c2800f001c00140258006007422f87a90006007422f80448017000c0258025001600743d640258006007403f8083057a0182005c04b003a117422f800b0202005c15280750091002e025800b00060004344868d036a009424782c707be12e4164404b8006012c04087df00c1020603f80010d09012e025800301020b1c247408180960ad432a80028097002c001804903a2076404b848b091d012622f801d046a000a022c8250389002e09d80038002007422e845f00061a44080801700160a8c381400b8002000c348845d08be0074080801500161b2c40686db080e1cec386400b8002000c3f7800b023e1a9a005c0a300061ba4000869108ba117c00e8101014e197c03087c1094214fc25581b500d20ad416080ca8007028c000801d08ba002c001880d02560124022845d003a)))) (q (q (q (ReplayFast.packedGroup 6 0x34437b402781c21fbc36d840708121c343fc87050dee000431680d50e0e0c5c3244023852e00e2002c003000a0244234846708ba117c01181a1038e064400a80ff02321fec0f440238006008c0134033806211a4233845d08be1ff2013c7810965008e0e68003000a11a4233845d08be008c0d08191002a03fc08c87fb01a200e414b86f88047000c0118781083600140138091005e013c3fc81cd0f021074409828d006607d436882a70d9900ce33d82a70ced009e0028091039a11a4232805a8047000c0b68073103100163c080808007000c40680050f22008c34886850d1a08e42318469048a075c3b8868d101a1a2c23484650d0e06a40ca85808047001434a8003101a1e4412782bf03ae1a4434581bd0ff2001c34b869b04fe1a1409080870d91001e0e483e10839001600287030006203436d806303ae1f5c40686db0e0a20dc16a870908120aa4141400588c611a400282450006203422f80070dd61aac36e82390045001e001800508c611a41228007004e012c03082010066019c00382010066024c4068469084e10cc232874b009e0a3c1e680790352017a03cc15102e1019e234880d08ca06ac049842708661d2c027828f079a019c203846908ca06ac22f86f50d66066c26c406782a205ba030c80d02561b9c40686d70d4208e423c86e3010a0b0c092845d00d212ac29f84bf01820e3a02ac2b705861c7a025c003000a118c2348245000e20340138061040200cc025805508ba0196035806f072d0156406846308d20914025846708ba013c02a845d06820e3a030c45d0dae1b9c350823900c1012e03f804b04021bc4358823900cd009e00181d70fae009a019c45d08be00c4017811702120a5c2b340278006075c002846308d209140038125101a04ac41b806f05aa020c03f802f017e12b425785410a6612ec27c8285083a0f5c0058279009d002e15f8276800f203403c88390015001601380030002001c3178033000a001c000862f00ca000a003c027000a000c0038065006702440e4880d08d211940f387f1006606b2044c78f0d65019604881c908d2119c22e846303d201941214007800218dc000880d000d009e002800303921f4200ec0010c4e00743188635037a0adc127827f0f71001600080050c5a1c242b280cf06321c1a002c003101a001438b86dd040206c438b86ab08ce1174231845f0ff20e9c389839d0716172a002c003000a032c04881c9101a11a423287f1004e00cc02dc1ad03cd00ce04881c9086610ac017804f051e0f8c0bd4027804e20d4391402780961e32002c003039220343fc8005012207a423487f101220724406846708ca079c0d6802f0ff6044c02e40058002189c10080268007001400186910d1a11a423182450d0a08e40448690800b001400187030d4e047404b87e100661ba435380850d9606d4386845f018e016c0cc818c80b701c403a878880671c0c000862d0e120d2c051805b00661c34219842b07ca010a019c09308d2119422f828f0066013c008802f035e063a063c4070db5028e38486a708ce11742318705074e1a9204bc6cb012e0b543e68788812f1a9c08e87090582025c3bd86e9010a06d403484af0a66133436d82cf0dd206d43f4409788261c1423e85510aa6150c15484608113117c010c2270b8900261a683490e890016002800900420024038846308d2000c122800508be022409b8097031a028c0c9803907ba04940638239010a0a643bf40c7903e1b1a051c69f03ea19aa04bc0e50946101c0fa86c48113118c2348003048a025c074406788ba117c2e1834b00cd0026001800507ba049422e80090dd61aac11c8085011206c438b8397056a031a044c6eb0d5608e42318469048a117c36e802384021712004c003000a0f74092845d0046002404b80a30d660e5c163845f00ea0b340c686ad032602240ef40a387ba021411c812508ba028c1618397018f117c03a818d03261dfa051c239024a1174051839681830e640a240a388be01d4320818d03261de204bc003000a025c2318469048a031c358409788c611a4122845d0472025c030c0610bcd025e391834b019100262318469048a0f74092800108ba18a436380090dea031c3788097005e022c1cb80010c520b3437680a3049e0f7c257853309f2013c13c8276812f117414a807d88d2119422f87a50319008e23184690006091400284330856025c1f680230402117c20386b304721712011c6e70d4208e42f7400b800218dc003c4070c4d0016003845f03a606340c9800307ba049400586eb0d5608e404280050efd002e001800703a61f24232846903a6117c0c6819102a606bc0a3819307ba0494000800500160b5403b808b004618a2005c46308d209141ee812508ce11740058023011601dc16783a701821b4434f807d0da5030609283dd017e12bc29984cd0d8205d2011c0010c421f1411c877e80170004233845d08c6117c31486a30de2022c1a58077059e0e9c376839d0bc6087c2e54007900e000c00386dd04021bac234845d08c6091435582390182117422f85c307161c5a003c007059e11741cb846308d2000c122807900460d2c00580cd0df903a637880c7869600e2041c46908ce119422f81ab022a020c10080c701d20d2c35880eb0c9d03a622e845f0b8616c411c81970c7d031e22e845f0d46) (ReplayFast.packedGroup 6 0x86c0e541e383c606ba152c1070ab211f212ec5370899014e1b98052839b0b340e6419786c2065a100c37b0401074e1bb82a4808b07ec022418b844611fa047c08f03a502b609980ac80eb00bc12e4013854e017c0088013031601d414f42a981ee0226044843d0ead0a9e036806f0316006414f419d82ce0672152c0f705290a760a380de8533097c097426386f6025a056c0ad04c50a5617b8088851b056417442858aba059c2b042838e7e113a0dac149036905d62658174819b053c066428183021cd20e5c1cb089907860f081f0800b0014000427f876a030209fc13f098109f61f5842d07cd09ce109827284f7103c23b412b825607ba13bc22308fe08ec13ac11b0ab509ce1bc827181ee044a0dac1b50981057e21c843d02bd09ae196857a84c70d54080415b82b605da055c0ab01890976045804e84af09b401e806684a3041c286424988be083c23b4241890a1d5211ec2f904e108e61d783c4836f09741fa83c482a711cc238811502a6044a020c0c100fe01040db405380a603a408282b2846f0d841c2834e846b098c135801a802f003c00b4231844608f2116c339036108ae17587448097120c025404589060cfc022422987621d12112c36f0309082e14b873281cf039c408420981d614dc196844e840f07c408b853d089d080619b805a83eb03f4270415782ae07ba0f4c53709ba07ba0f3c3af078d079624e855683c3045c0f041b383660c220f0c53d0899077e01d805e83a704a410c805c839b0e5403582e683971f5429a41418e861132097c3af079100ae0158140815304bc05480c4834f069c046805e81df03bc12340cb8686032a077c0ef075507261a181c786fa0e920e2c0a701f1070e02d81c1887201fa0dfc1d1046506f617b805a837307ec02241b784aa09ba0d9c10b01e106c61bb82f7012d06ae1338062834b10e4060807f0082095c137419b86f2066a0d1c50503430e1c289839e833f096402d419b81ee02220ccc2670ec1065e1c28352832b14dc227419387720edc00d419185ee02020c7c0b9012d0636194818481a7034c08941859002113a0c1c3af081905f601d805c82f70df408c4179875211b41d14091812200d601a874c82e3079c03a82e482df0dfc23b416d80ea0b9a0a9c03700bd03be0e5813901dd051e05280c4828b024c3a74141860a02ca09dc0b3026b0124006412b81aa136a094c08f00bd049e079811b0479049622884008247117c3ad41218a7614ba08ec53b09d503ae2a380ea819f14cc067411b89ea13ca08bc4f509c9044627a84d2821f145c28a410d8a2e143a085c5170a0d042628b8500820f14a429141058a5213fa07ec5290a3903562a980d4819b150406640f38a9e1182078c54d08c103ae2a2846081d3152c23040e58a921182071c531084903562958424801b125400640cf89220032066c48d0019032e220845a8193110422c40c788821d42060c443079d02fe22f8208814711042294097888a0c3a044c45d06b1021e22e835a810711741ae408188ba0d5a03fc443079901e622183d480d3110c1e8406788860f4a031c44506290186222831080b711141864055888a0c4a025c44108a9011622084568087117c105403988be081a002c29300090006000862e8067000431440258002188a011c0010c4100760008634800f044423a810e800b000c3ef80030396117c11a8073083e12a424780430006072c22f823502721e1c012868e8007000c37c80050006118c234824100461bda001c001000e18b406a87070006038418e87ee800f000c3c08001000e18bc33c80d101aa1c5400e81330089007638a87810cf20004317803308d2119c3cd81190116013c18d880f0e2d001e002801d101a04ac2318469048a000c01c80d101aa001c025807102660afc02a86af06361ac202ac12900b6021411c845d08be015407f81030f39016e377831b0de1015600a81768097000c002846308d20914406812b0072001c01984670f360464045804f00aa012c357831b101e1ac202ac2b500ee075c296404b80061e6c081800508c611a4122880d025600e400381290096021411c879c8097000c019846908ce1e6c08c808b009e0014377831b101e1bc2003c005101a04ac00182bf000d00e63c080010c521f1430e8621025208e402581330c660b0403484ab0a7e12fc0a283830071012e000845d0f36040c0a084c50a4e12c403482b505820e5c319401d80060384000801d0fde18b406a883a803b000c3c0841b000a118c23482450045001e3c0866b0ce20484042823900d212ac29f84bf028a050433e839b020619fc099879a800b001400180070e06203436d8805080e0054386822d00e620da003c00503922034001846908c61194003824301fa1fc40d6808d03d1001e00281c9000610cc215880502f6004400a822d00d6001c027801d0ff20a3c1f1401d800600144028015045a04cc3c0800700d6035408d807308be117407f801d0cf21c54022c31b0e2d007608181c9101a148407181e9046e012c02a801d0f39001e002880d000600043178627000e0112025c2490d4100760448087107d005e00b8272800f000431081210392203422e845f0ff2001c00e83d7084205e403980150201009e000862a800b000c0028703000218b4234846708ba117c01381a1038e064400a80ff0232)) (q (ReplayFast.packedGroup 6 0x861118020816f0dfc17d801b016e025a08ec11d0aad04ae1bf811882470ca41124121865e175a038c071072d044605480d8820f0ebc0db40fd82ce07a207ac3f50b2d021e1b285fe80e3084c07a8070802312041a181b880130024090836b04120042025c1230309004600881110013021c21e804b06fe04fc00483af01fa04e4095819d0b6d002600480fd0c29012e083804b01fa1cda083c04b01fa04e4083413f8646063a091c323017e025a07ec183010e10f4091813f01fa0cb41d7819d85e2065209fc183075e04fc196819d0b0504fe196812a827304e404340bf815e137a043c3af033e04fc05f8086833f067c02580bf0e6d067e0cf804b017e041e2cd818506c6041a0cfc12305d6012c1d78194820f17ec2db8167020d02fe0c1832d017e060c1b081848257059c16b40bf830602fc09f80fd8b0a0ebc1bf80fc817f060c05f812a833b0bb40ca412b865a06141b48598817f060c10980f7017e0cb410d82830fc903f60b3812b05d6059c0f784e1022e03f429e83c9033e113a0c1c18306c20ebc162418380960024308813f85ee048a097c23303b2075413e404b8012004430b80090c2a00242e0812f06d2059c0254139887a048a097c0090c11048600886128223002430b410785aa0c04181812e81db112c3a181e6810f03b42de4009801200443098009010e041c2de410d8716062a083c3af01db182c0b382f10255021e1bc84410022021c241813e810f03dc1098123087a02fc3ab81d106b203dc1098123087a1d5c146817f017e086c1bc8439085e002403980710272045404380510526060c2928111033a0a942dd4009802203b400481a1008a0e1c109810d0906068a004c0ed03420dac02280e5075e084c0908009020d04861d781210bfd01161bf8044834710fc10d87f2834303b4008844109060de409fc41104910116022842f027d03b600880ed06d617b40cdc387044610fa076c34b01d900261b0822f0a12002440840ed81da179c1c385b902ce054e0c5876b03dd04fe05c833f012d04e638083ec81db03dc1098123087a1d5c09c807101d904e61bc80f7059e021a091c37901ee084c163819a821f0da4302410d86d20d842fe40c784a2102a044c297055d012e28d82988083075c0ad40138662068c3ae4011821e084c04480410026031c07b804b00de0042025c4310095031e08780890666169c117873d0a12082c1c3847b05ce104c156860e80df0d140fd80c6809707ec02540138112169c08783fd07ee01bc09c838106d603ac2aa810d064a004c16d82e70bed0436173860680df043c19983fd0426043403783490be901be198806e821b0d242ff406f85b603ac0d04041821e084c0a9810d06f203dc09c806f008104362d3810f021a0f5c199834b01d6155427884e90b72179c09f815680230d34189812300220064137806882c708d403f413f856e062c3af823102c6106420b8389027d054e109815306f203dc09c807101da10f4190808282a702241fb810d8b4e043c19980eb0aaa04342d182ef070a1d22086c2ab056e1782076c757037e02fa020c34d021a0102037c21300e2054c03783948113043c076821301ee0d341a9835703661822009c0eb0a2603dc1bc8213073e0e0408a80890026021a0d9c369064a0bb4072822903661d9430c825904b607bc2fc816107f201a21acc2330ecd0d5e1a9861486ab0b4414f4353821e0d4c39c831886a7043c1aa836f05531ce40c241ed84b61d720d2c36f0c0504e607b83790552021a020c041034a020a086c353027207ac0f6823481db03b4308810f066603c4086820b0c2903b61ab810f06660d64076810f0bfd0d66087818d0bf50d5e1ab810f066606321abc34b06a9003604d800c86ab043c301433386de0d52076c3330309003607684bd00190d561b583650bf50d4e1a6812301810d3621d83b90625035e03a80d686430b441ca41d38232022c06c410f86fe084c08782f703a603dc163c08305a201c41ca423784aa0a7a087c2c7046e0d2c133810f065617d2087c36b01e2043c1338321070e0e7a190c2db0be90b1e1a68321046e18441b580f3045e045c39e838705ce183c1da83f7058e01a21a6c2370697084c1a4c297020d0c8611b831f86d60822188c37f01720cf403142dd81720462160c2eb063d08de305829706ca08bc28482c0827301fc16e807880e301c409c8766832f107c0eb83e8820f0d84117850901d2041c1c28197046e0384211840d087e05fc188431f85760152160c2f1058103261a280c885530de416782a883d307a4226431d867e06c218cc36b03090c5e0b38586862b059c0ab43138eae1d6405f43118436010a0f9c743089504be0f9812e861f0cf404b41b5810a06d2169c36b05a50c361b583730ad90c1e1b9855e85a70dcc2bd42a5882a0a941694141828208e2174c1670b010b9e20a847a832b07740ca41f5865a18020f9c1f503e50b7621d812285af07a422742d5889e14dc28c84dd025e0c1c0f942a986f2084c15442d38762105420542cf8026084c07b811485930ccc058820683b7076c0d442c782c207ba162c2f10e890b061c5834e857f0e2c21f419f8646067a15ec093009d0aee05781f082430bb409042b9843607da15bc22308f90ad61d881dd04b90ace085851e855b0fdc1da844707c50aae20a8606854f) (ReplayFast.packedGroup 6 0x3cc26f8117015e07bc142806d024e076a036c03d06f609ec025825900a7014c2df405d801601b414a83150b11002e01e805d007e0fbc20781c10016121410a818d06be0b2422e80fe80db1814141857e80bb00fc026803d05be002c00bc449049e0dec1f7804b002e0e04045404b8ac60ebc1b9805c802f15fc1b9843f0096086c113843d002e087c2e9406186e615fa02ec22b0095013603c8041852a061201fc15b065a169a010c32d0c25007e19486048017002c01e844900d2093c2078060802f10e4217870104a1002e00b844903fa00f41f7833d00da0dec137804102ba008416f82e1067a0f5c026805d0e52002c1448201085e00fa005c27902a21c9c396801f025a002a020c2df05c20102036c017089211140fe83ef039a02d4036815d004203cc397811b0b2a09843b685a680db01b43eb845f012e02f413e812f02b20a6200bc03d02da11240fe83ef0682005c1da840f017601fc24f80df014a037201fc19707c5005e0b6803d068201dc00b803f093e05aa03bc295030a112401e816d05be0b840fe804102ba00840ab80e50e561d941e18605060a07c2020c3ef008201dc40380bc80ef08441f7812f030e01da0b5c44903fa037a0adc0b50309025e21e843102b605aa00dc33d012e0cf40dc801a808310a402040bd851609f40ac80bc82730dbc09c410f865207d2041c10f010505460e7829082730dcc2b8403d832600f42cb4127845e1cf40c582230736049a01ec32f007a0fbc16283b5054a09d201ec32f007902de1b3860c807b0b1c03482c5055a0ed41bd83ef067204e40c881bf04fe00f421780b702a20fa2164c37306ca15e2156c2ad0ac504e619c80b902720a82163c5a7066a0c62162c3f50b51071e1b28574827311cc0e3813902f50b0600485eb0b7a17440c0c18105190a561b78294831b06342cf405b82c2016a15ec37d090a1d8a034c06900f30ca42cf4069844a167a02dc06900f210e402d416d8b3e169c164856280db01b40b641938b2e0fcc2d5403d801e09b40c983ef037e110c03f8439086610b401e42b784ce0c420d2c36b03490186133833d00c10ace19685c680c30fbc0df807f08720ee4030419387de01e4060826d03250abe1ba847681b7085c16e40a7846a0b44040408386de1802018c0db01ba00c415e408185ee0ddc04080a70105013619e804d04d20a42137c3bd08720eec00d809680ab09bc04b403d807a0152156c3730309016e238805a84bf0ca42f84205844e1cf4276847f07020814070823484a305641f240ef81de01ea0aac2eb04a102b6160819480770dfc0aa819101720ce415083ab074a00ec05681c284af09b412b805482df097c159816e855702bc0f042a582c20b5a151c381054d091e2428217048d070e089808f000d03ee17b80fa808310ec2188437087a0fa4020828a81470ff4133833b014611ac23681c285430dfc0314199885a10bc19d8198853b0cb419485b281eb16b407a85a88533084401c429586e615ca13dc33706f6018a130c3870af9018600d806084930df414c421f841e00e20e3c471036711ac1d5416b886210ec1f24143867a050a0b1c1fd01b502ee0b58162816b0dac18340818102020a00dc0b50176006a0a1c3770285015e10b8056802b117c00a408b890a022a099c483026501ee24281c6803f01ec00f401588d200520aac37d036500f601e815483570cf40d5414785ee087a09ec13d046102ae0558147012d03be242837d042e03bc14a41b984c2016a0c8c339031d053e1be83aa828706f40e781908267111c0dc40ff888609ea045c37b011503261fd80c8819b053c06640f9823e050a071c3ad01c5020607c80ff0266020208ac485049100de08a80370225097e12f83c4853308640894295890a085c1214293881e019a101c18104050836194816f85da097c1b783088263084c22f844502dd02f6108813080930124263403f807e02f2098c20d026200e2141c0b105050a3622787690e69070613381c1040108c6118818a818f0a5c063834e851710c421d83e28087083c021423b86e603aa0d6c1f3047102360d6808d00b9061e0c3803883b70c5c2d2417f843a1cd411d817f03b50a0e1b884de84eb103c060405f88e211cc08a402f805e017a137c03f00b5080e1138202846309d4118426386e203aa127c5ad0b520fc42d54237875602541d282cd05c9011e06e81370539002e127800a803f007c023406b80d601cc17240d9890a0dec19c83a501b2025c09b80aa839f0b2c11b41bb890a0dec19c83aa819b06ec0664177893e0eaa0bac481075505660ac81cf02ed04961458124819b03340ba425585e6033a128c0af04c507960f2847e846b0ddc14a40d386f203dc10980d2831f0dfc0c74233816207c210fc37f01720c3a0f6c21d03ed072624081c882d7103c0b541bd86ee06f20f1c36501c9075e1b781ec83ab0ce4131408b86720e9202bc05703c5004e1b4801280bf022c02f41bf876e099403f41b7842e05ea0b5c3b902d603020d9c0b906720e9400380ad012d068e1c083a482430ca4090404f809e03620d0c0b90459067e13282f900a906761b583650b95040610f8204802b045408c8015014e18e401f800304aa006a00cc2a3076e095403340158032005422e81010f2a01cc150800283070ce4031413f86aa020a09cc03b0251))) (q (q (ReplayFast.packedGroup 6 0x3bc06c802f01a206da004c37f01b50006000803c800b200c001c36b0b4d0006002844306fa00041918003081e001c120805700f601fc21982cd0526092c13a4003800a00040058003089a200c01d81e10a6e0c0c277805c800700140008323000e01ec03f82cd00e200140058007002a0024003821706fa11340d0804a800300141be800b0886112c29a84e7009a103c01b80070032090402b81150866000c14982750436016c3868035003a07dc0138001004a008c0fc823f024a0b0c08f803307ae06d201bc037009b001401d800b089614e4026804f01c90136005844b000a001c10b801500120df4025c53709de13740f880af022603843ec8075100500761be8485057a01ec03f8177059a0b94143801c806f00141bc845d081e110c1208006801300241be821701ee017c01b81a70252091c069807e802b085c22182bd009610cc00c8067000600543b981de800b0014026402d8ac6002c226823b0a6d00160058005004302d44014005801600141338337037a0082002c37b000e12142218059042a103c07f804b086a10cc00c8257052603040018069005a1dcc0ac81d102fa001403e4059800e019402c81ba80cb0ce400381bb01160b34172806b037a0192035c00b000e12140dd808b059a0b9404980d900d60e04132839700da083c153824480bb160c101858a8097121402e4017802e012c102813880eb0dbc2e44069811a06a202ec45d055d016e0ec87ce80b302540b8404f86de021a025c3730ad1012605c80588057044c0178110800f001c015804c80830a54401402b801600ac003844d0a6e13740f880af064606c4010c2c91005001e027800b089a14dc26e81f1015e00ac0108449008200ec003880306060cbc2f940418646002c226853709de010400488030652012414e828105650126226853709ba07c405781e9005214d427384ef031e06c4175819d056a0774080873503da0ecc04d80cc8083002c1918739089a14dc27781e902c2103c29e811b043205fc26e81f1015e14d4273818f054206c41368089033a200a015c04900560102024c0490056002c226853709ba07c4057804b030a0dbc02d836504e617fa025c449089a14dc26e81f1015e001c0254049805606940c2402d80ea02440d7402b8042002c226853709ba07c4057802b007608b416481848057056c010804f00560c7c160402b8016113429b84dd03e202bc1df82fd020600ac0c28449081e00b40ce8487026100b61bf819f014a03dc18f85d0805707a4226853709ba07c4014853509ce13bc0c0821d02020a340fc809f029605a402480b28043002c010802d089a14dc26e8449005607c408780af00d2001c226805d0a6d01a6197825e80970864124817b0152023a016c0210016012c2268537047603b40d6802d089a14dc1d784dd03e205940ca806905e60bd409d40218102008404e80a10016113429b84dd03e202bc116801710050286005802b0101027622480b9000e0282010c00b013a0c8c00580b906fe018c12c814100410206005844d0a6e137404080a7100602ac0538081009e0684005844d0a6a1cf4086860c815707c4057822d002d029e04083390016113429b84dd075e029a040c00b010202aa056c221018607e2055c18506d6184a040c44d0a6e137404081ac814f07c40aa8194813b113429b802b047609aa027c04f0016029c04e804f0016113429c853701560bdc11d81e30ad502ae26e82bb03a9029e226853709ba15bc11985e0813b013c005830d1005023e0fe80d6809f027404781230b2200ee027846f042600ea047c08f001602740538449000e0bf4090844b0a6e141417e820d0155029e057800b03c1023e005809d05561124003808f01430cbc2cb408f85561124003808f089614dc28c80a0811f016409081f3011d01661be8219023201640c88339047a0a82047c0a70bbd001e1be834102c602a4089800708de0e941d58137011e003c062404f86fa02e419c81ab02260a84054826d03a6013a04ec09d063e048c2ee40ab8bbe075c2ed40a7820e175a04ec00b014e176404e825c814f0c642f540a585ee04fc11a409d862209640a385190a1608e415b85e904161792015c44d0a6e13740f881e9047600a42268537075e05040b281dd013a093409a802a81130bec21e8089031205cc15c82988143164c17481e680d3113c29a80690309025e1b588028103200c1af808081130bec0c4815e81030b5c12c83c1015900fe19c803e80ff12140a7407987fa066200ac467002901de050825480e70d94063406d81020a7c03981c5014d01a61d7814105fe035202ec60504c615fa02dc5e10b6a06042e44053866e00fc188404b844a1812005c00b007b0c7c2d3400b807a0d04224800b06fa01a418880b904d200fc0b180a90156070c09b8178807f02e4242814f093e036200bc0b7038d002e005803f007a01341bd83ef002e012c2d4401786f60cdc0d981c08017002c01e801700b6014c164405b852a005e00580170319014e13382f7028608040e64017807a099c1f780f3030a045c191805b03dd002e01e806d00ba002c05a82df002d002e00580f3022e03c4084805d05b200f40c284df03de0c8c05781b100a609641e1827b0041014e0298315011216e2029c0530afd01b602e806d06be012c030406d855a0174005859505b2) (ReplayFast.packedGroup 5 0x2c00b85ac8017158c00580070b4e0db4004833f026606c42d585a305e208a2005c563000e169c0048595067e06c42d183830279001600480170b5a001418e85a2800b001c2d38009002e16b41c1834700160cfc002859705c60b6c1c7873080170c8c0078597000b005c2d68009000a16a40d885a3000e000c0ab80e900160414008856304320a84095825900a20a5c1584011800e000c2c785a7045e1424073400f800e0cac2d34009800e069400482a90b590026003859f0b4e0024007806f003a0fbc1fe85ab0b520c941d6816e801f165400381a50336169a004c59f0b2e001c00485a6800f003c2ca80110b46001c2b1836704460afa004c25b001100461ba80070ac6003c2ca80130b3e08cc05884db00221cf42d6818b09020d0c0d1401386ea003c2ca822d067202bc0f8801109b616b439e84810346062a008c20703e2136c39e84e70316088c18d81f8800f003c2ca822302060e6400385ad03920e040a9818b04ee00640f282310aaa052404284dd01f207c42618099005201dc06783b303b9003e007801b0b3e0df401f8014801f121400f81fb00220d0c09980cb085e16ac010859f05da003c1ba85a307160a6c009400f81960d0c0ba83a5008e0a3c0a28031001e1d4a010c37b0376022c02a8145008d007e01685ac8037048c2d682ed0036158c0588371046607ec1a1813309c6045c06585ab0216038c18585a9064e007a00dc123003616b200fc3fd0b2d00363a280f3045e137c3a38253022e14240f78351029a00a4006401d83f6032200dc1fb068603ba00cc1f7023a11fa00bc001000d005605c818280270ec4039400b82ce1622004c2db00250006005800102c207a2002c079014500060058005002a0024000801700a6012200bc44d0a6e009c2cf401580421214004821500820dec04581bb06720e040e5821b0486006c15580d88013000400a85890012005c0018314802f112407a831506de0dcc2cf80530ac5002600e8019003e002418c801680130dfc10b8323017200ac004401f803a020c08781848033007416980f3022e082400c401d889203d400e80530246167200ec44901ea00741bd833700c2137c05781bb01b2127c031401d8272007c0c24015802a000400e80fd012e161a00cc1db03dd005e0ed82d6802b00040128015089a006401185370a6a096428c8803002e0f2c1b98284804b113429b802501fa160c013c36f01d500962ce836f1005008e1bd83390556018a00cc33901160a8c00c40158672005200ec0970b49006e24f80d100c5006600a808b03760b341bd8485041e091411b80950fea124c021803901f607ac00d40158172)) (q (ReplayFast.packedGroup 1 0x2fc00280090016000402285ac80030004002c0070b4e0024002800b0b2a003c2d18361020607fc1788383001a03ac27480ac801f084c1bf82708017) (ReplayFast.packedGroup 0 0x70006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16921 : (runProg 6 (evenMask 217) (s16921,get4 s16921 0) p16921).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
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
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h20 h28 h30 h35 h43 h56 h64 h76 h80 h84 h90 h91 h99 h102 h107 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4177 u20 20) u56 56) u84 84) u120 120)
  have u67 := (R (R (R (R Z4178 u20 20) u56 56) u84 84) u120 120)
  have u5 := (R (R (R (R Z4179 u20 20) u56 56) u84 84) u120 120)
  have u69 := (R (R (R (R Z4180 u20 20) u56 56) u84 84) u120 120)
  have u26 := (R (R (R (R (R Z5085 u20 20) u56 56) u84 84) u90 90) u120 120)
  have u27 := (R (R (R (R (R Z5099 u20 20) u56 56) u84 84) u91 91) u120 120)
  have u38 := (R (R (R (R (R Z5145 u20 20) u56 56) u84 84) u102 102) u120 120)
  have u53 := (R (R (R (R (R Z5187 u20 20) u56 56) u84 84) u117 117) u120 120)
  have u63 := (R (R (R (R (R Z5191 u20 20) u56 56) u84 84) u120 120) u127 127)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u54 := (R u62 (R u53 (R u38 Z2780 38) 53) 62)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s16921 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1461,(R (R Z2717 u84 84) u120 120),Z5768⟩,⟨(R u7 Z340 7),(R u35 Z1825 35),(R u126 Z3302 126),Z6228⟩,⟨(R Z651 u69 69),Z2147,Z3677,Z6572⟩,⟨(R u53 Z1032 53),Z2401,(R (R Z5060 u20 20) u84 84),(R u53 Z1032 53)⟩⟩,⟨⟨(R u1 Z37 1),(R u27 Z1559 27),(R (R Z2877 u117 117) u127 127),(R Z5972 u80 80)⟩,⟨(R u1 Z402 1),(R (R (R Z1921 u69 69) u102 102) u117 117),Z3351,(R Z6304 u80 80)⟩,⟨(R u7 Z713 7),(R u43 (R u35 Z2207 35) 43),Z3803,Z6700⟩,⟨Z1105,Z2485,(R (R Z5167 u20 20) u84 84),Z1105⟩⟩,⟨⟨(R u65 Z71 65),Z1654,(R u126 (R u121 Z2992 121) 126),Z6048⟩,⟨(R u43 (R u27 Z509 27) 43),(R u7 Z1992 7),Z3470,Z6392⟩,⟨(R Z779 u12 12),(R u76 Z2286 76),Z3868,(R Z779 u12 12)⟩,⟨(R u7 Z1146 7),Z2570,(R (R Z5310 u56 56) u120 120),(R u7 Z1146 7)⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),Z1740,(R (R u62 (R (R (R (R Z3194 u30 30) u54 54) u58 58) u61 61) 62) u64 64),Z6148⟩,⟨Z599,Z2074,Z3568,Z6480⟩,⟨Z864,(R u62 Z2351 62),(R (R Z4915 u20 20) u84 84),Z864⟩,⟨(R (R Z1207 u20 20) u56 56),Z2646,(R (R Z5614 u56 56) u120 120),(R (R Z1207 u20 20) u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1496,(R u53 Z2738 53),(R (R Z5786 u56 56) u120 120)⟩,⟨(R u7 Z344 7),Z1857,Z3317,Z6244⟩,⟨Z657,(R Z2157 u58 58),Z3733,Z6592⟩,⟨Z1054,(R u63 Z2411 63),(R (R (R (R Z5070 u20 20) u56 56) u84 84) u120 120),Z1054⟩⟩,⟨⟨(R u1 Z43 1),(R u63 Z1568 63),(R u121 Z2953 121),Z5988⟩,⟨(R u65 Z424 65),(R u38 Z1926 38),Z3376,(R Z6320 u80 80)⟩,⟨(R u7 Z722 7),(R u43 Z2245 43),Z3830,(R Z6992 u28 28)⟩,⟨Z1124,(R Z2505 u80 80),(R (R (R (R Z5180 u20 20) u56 56) u84 84) u120 120),Z1124⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),Z1659,Z3071,Z6068⟩,⟨(R u76 Z575 76),(R u7 Z1997 7),Z3498,(R Z6412 u28 28)⟩,⟨(R u1 Z814 1),Z2304,Z3876,(R u1 Z814 1)⟩,⟨(R u71 Z1161 71),(R (R Z2585 u54 54) u58 58),(R (R Z5548 u56 56) u120 120),(R u71 Z1161 71)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1753,(R u126 Z3199 126),Z6172⟩,⟨Z615,(R (R Z2082 u102 102) u120 120),Z3574,Z6500⟩,⟨(R Z887 u20 20),(R u62 Z2360 62),Z4973,(R Z887 u20 20)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z2663 u99 99),Z5632,(R (R Z1233 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u126 Z1535 126),(R (R (R Z2821 u102 102) u117 117) u120 120),(R (R Z5835 u56 56) u120 120)⟩,⟨(R u71 Z366 71),(R Z1868 u99 99),Z3321,Z6260⟩,⟨(R Z700 u80 80),Z2186,Z3756,Z6628⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R Z2450 u107 107) u127 127),(R (R Z5117 u20 20) u84 84),(R (R Z1075 u69 69) u117 117)⟩⟩,⟨⟨(R u65 Z63 65),(R Z1603 u127 127),(R u121 Z2957 121),Z6012⟩,⟨(R u26 Z459 26),(R (R u38 Z1949 38) u54 54),Z3386,(R Z6340 u80 80)⟩,⟨(R u71 Z745 71),Z2253,Z3841,Z7843⟩,⟨Z1129,(R u57 (R u53 Z2518 53) 57),Z5227,Z1129⟩⟩,⟨⟨Z247,(R u35 (R u1 Z1674 1) 35),Z3117,Z6100⟩,⟨(R u76 Z586 76),(R u71 Z2018 71),Z3519,Z6432⟩,⟨(R u65 Z840 65),(R Z2318 u61 61),Z3880,(R u65 Z840 65)⟩,⟨(R u71 Z1169 71),Z2610,(R (R Z5569 u56 56) u120 120),(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z330 71),(R Z1761 u102 102),(R u126 Z3207 126),Z6192⟩,⟨(R Z623 u5 5),(R u57 (R u43 Z2095 43) 57),Z3615,Z6524⟩,⟨(R (R Z914 u84 84) u90 90),(R u62 Z2367 62),Z5015,(R (R Z914 u84 84) u90 90)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z2668,Z5666,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u126 Z1546 126),(R u63 (R u53 Z2840 53) 63),(R (R Z5866 u56 56) u120 120)⟩,⟨(R u1 Z389 1),(R u53 Z1885 53),Z3326,Z6284⟩,⟨(R Z704 u80 80),(R u43 (R u35 Z2194 35) 43),Z3776,Z6672⟩,⟨Z1082,Z2454,(R (R Z5149 u20 20) u84 84),Z1082⟩⟩,⟨⟨(R u65 Z67 65),Z1614,(R u121 Z2961 121),Z6032⟩,⟨(R u76 Z479 76),(R u35 (R u7 Z1984 7) 35),Z3441,Z6360⟩,⟨(R u71 Z751 71),(R u76 Z2281 76),Z3860,(R u71 Z751 71)⟩,⟨(R u7 Z1139 7),(R u121 Z2542 121),(R (R Z5289 u56 56) u120 120),(R u7 Z1139 7)⟩⟩,⟨⟨Z290,Z1712,Z3121,Z6120⟩,⟨(R (R u76 Z594 76) u80 80),Z2030,Z3548,(R Z6456 u28 28)⟩,⟨(R u65 Z849 65),Z2344,Z3884,(R u65 Z849 65)⟩,⟨(R u71 Z1175 71),(R u35 Z2619 35),Z5591,(R u71 Z1175 71)⟩⟩,⟨⟨Z334,Z1818,(R u63 Z3231 63),Z6212⟩,⟨(R Z646 u69 69),(R u121 Z2117 121),Z3645,(R Z6548 u28 28)⟩,⟨(R (R Z966 u67 67) u84 84),(R u126 Z2384 126),(R (R Z5033 u56 56) u120 120),(R (R Z966 u67 67) u84 84)⟩,⟨(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),Z2695,(R (R Z5705 u56 56) u120 120),(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z1469 u25 25) u30 30) u61 61),(R u53 Z2731 53),(R (R Z5771 u56 56) u120 120)⟩,⟨(R u7 Z341 7),(R u35 Z1827 35),(R u126 Z3303 126),Z6232⟩,⟨Z652,Z2149,Z3689,Z6580⟩,⟨(R u53 Z1038 53),(R u43 Z2402 43),(R (R Z5063 u20 20) u84 84),(R u53 Z1038 53)⟩⟩,⟨⟨(R u1 Z38 1),(R u63 (R u27 Z1560 27) 63),(R u57 Z2945 57),Z5976⟩,⟨(R u1 Z405 1),(R (R (R Z1922 u69 69) u102 102) u117 117),Z3353,(R Z6308 u80 80)⟩,⟨(R u7 Z716 7),Z2242,Z3806,Z6708⟩,⟨Z1108,(R Z2502 u80 80),(R (R (R (R Z5169 u20 20) u56 56) u84 84) u120 120),Z1108⟩⟩,⟨⟨Z141,(R Z1655 u80 80),(R u126 (R u121 Z2996 121) 126),Z6052⟩,⟨(R u43 (R u27 Z512 27) 43),(R u7 Z1993 7),Z3471,Z6400⟩,⟨(R Z780 u12 12),(R u76 Z2287 76),Z3873,(R Z780 u12 12)⟩,⟨(R u7 Z1148 7),Z2576,Z5513,(R u7 Z1148 7)⟩⟩,⟨⟨(R u7 Z304 7),Z1741,(R u126 Z3195 126),Z6152⟩,⟨Z605,(R (R Z2077 u102 102) u120 120),Z3569,Z6484⟩,⟨(R u26 Z869 26),(R u62 Z2354 62),(R (R (R (R Z4918 u20 20) u56 56) u84 84) u120 120),(R u26 Z869 26)⟩,⟨Z1222,(R Z2660 u99 99),Z5625,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),Z1497,(R (R (R u53 Z2740 53) u54 54) u61 61),(R (R Z5820 u56 56) u120 120)⟩,⟨(R u71 Z361 71),Z1858,Z3318,Z6248⟩,⟨Z663,(R Z2159 u58 58),Z3735,Z6596⟩,⟨(R (R Z1072 u69 69) u117 117),(R u63 (R u43 Z2413 43) 63),(R (R Z5105 u20 20) u84 84),(R (R Z1072 u69 69) u117 117)⟩⟩,⟨⟨(R u1 Z44 1),(R u63 Z1569 63),(R u121 Z2954 121),(R Z5992 u28 28)⟩,⟨(R u65 Z428 65),(R u38 Z1928 38),Z3382,(R Z6328 u80 80)⟩,⟨(R u7 Z723 7),(R u43 Z2247 43),Z3833,(R Z7733 u28 28)⟩,⟨Z1126,(R Z2506 u80 80),(R (R (R (R Z5184 u20 20) u56 56) u84 84) u120 120),Z1126⟩⟩,⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),(R u35 (R u1 Z1663 1) 35),(R (R (R Z3092 u58 58) u59 59) u64 64),Z6080⟩,⟨(R u76 Z576 76),(R u71 Z2007 71),Z3500,Z6416⟩,⟨(R u1 Z817 1),Z2310,Z3877,(R u1 Z817 1)⟩,⟨(R u71 Z1163 71),(R (R Z2586 u54 54) u58 58),Z5559,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z320 71),Z1754,(R u126 Z3201 126),(R Z6176 u80 80)⟩,⟨Z618,Z2083,Z3575,Z6512⟩,⟨Z897,(R u62 (R u38 Z2362 38) 62),Z4983,Z897⟩,⟨(R u121 Z1279 121),(R Z2664 u99 99),(R (R Z5635 u56 56) u120 120),(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u126 Z1536 126),Z2825,(R (R Z5840 u56 56) u120 120)⟩,⟨(R u71 Z367 71),Z1871,Z3322,Z6264⟩,⟨(R Z701 u80 80),Z2187,Z3759,Z6656⟩,⟨Z1076,(R Z2451 u127 127),(R (R Z5121 u20 20) u84 84),Z1076⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1604 u91 91) u127 127),(R u121 Z2958 121),Z6020⟩,⟨(R Z462 u12 12),(R (R u38 Z1950 38) u54 54),Z3388,(R Z6348 u80 80)⟩,⟨(R u71 Z746 71),Z2254,Z3854,(R u71 Z746 71)⟩,⟨(R u7 Z1132 7),(R u57 (R u53 Z2524 53) 57),Z5270,(R u7 Z1132 7)⟩⟩,⟨⟨(R u38 Z267 38),(R u1 Z1678 1),Z3118,Z6104⟩,⟨(R u76 Z588 76),(R u71 Z2019 71),Z3534,Z6440⟩,⟨(R u65 Z843 65),(R Z2319 u61 61),Z3881,(R u65 Z843 65)⟩,⟨(R u71 Z1171 71),Z2611,(R (R Z5574 u56 56) u120 120),(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z331 71),(R Z1763 u102 102),(R u126 Z3208 126),(R Z6196 u28 28)⟩,⟨(R Z625 u5 5),(R u57 (R u43 Z2097 43) 57),Z3619,Z6528⟩,⟨Z917,(R u62 (R u38 Z2368 38) 62),(R (R Z5018 u56 56) u120 120),Z917⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2674,(R (R Z5669 u56 56) u120 120),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z1553,(R (R (R Z2872 u117 117) u120 120) u127 127),Z5956⟩,⟨(R u1 Z392 1),(R u53 Z1888 53),Z3328,Z6288⟩,⟨Z705,(R u43 Z2196 43),Z3778,Z6680⟩,⟨Z1088,Z2461,(R (R Z5150 u20 20) u84 84),Z1088⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z2962 121),Z6036⟩,⟨(R u76 Z481 76),(R u7 Z1986 7),Z3443,Z6368⟩,⟨(R Z754 u80 80),Z2282,Z3861,(R Z754 u80 80)⟩,⟨(R u7 Z1141 7),(R u121 Z2547 121),Z5293,(R u7 Z1141 7)⟩⟩,⟨⟨(R Z294 u69 69),(R u38 Z1723 38),Z3123,Z6124⟩,⟨(R (R u76 Z595 76) u80 80),(R u38 Z2041 38),Z3563,Z6460⟩,⟨(R u65 Z851 65),Z2345,Z3886,(R u65 Z851 65)⟩,⟨Z1182,(R u35 Z2623 35),Z5592,Z1182⟩⟩,⟨⟨(R u7 Z335 7),(R u35 Z1822 35),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z6216⟩,⟨(R Z647 u69 69),(R u121 Z2119 121),Z3649,(R Z6552 u28 28)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R u126 Z2386 126),Z5036,(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R u76 Z1439 76),Z2700,Z5761,(R u76 Z1439 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z1470 u25 25) u30 30) u61 61),(R u53 Z2732 53),(R (R Z5776 u56 56) u120 120)⟩,⟨(R u7 Z342 7),(R u35 Z1828 35),(R u126 Z3306 126),(R Z6236 u80 80)⟩,⟨Z653,Z2151,Z3708,Z6584⟩,⟨(R Z1044 u5 5),(R u63 Z2404 63),(R (R Z5065 u20 20) u84 84),(R Z1044 u5 5)⟩⟩,⟨⟨(R u1 Z39 1),(R u27 Z1564 27),(R (R (R (R u57 (R Z2948 u25 25) 57) u58 58) u59 59) u61 61),Z5980⟩,⟨(R u65 Z415 65),(R (R Z1923 u69 69) u117 117),Z3372,(R (R Z6312 u28 28) u80 80)⟩,⟨(R u7 Z719 7),(R u43 Z2243 43),Z3809,Z6712⟩,⟨Z1114,(R Z2503 u80 80),(R (R Z5172 u20 20) u84 84),Z1114⟩⟩,⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R Z1656 u80 80),(R u126 (R u121 Z2997 121) 126),Z6056⟩,⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R u35 (R u7 Z1995 7) 35),Z3472,Z6404⟩,⟨(R Z783 u12 12),(R u76 Z2288 76),Z3874,(R Z783 u12 12)⟩,⟨(R u7 Z1149 7),(R (R Z2581 u54 54) u58 58),(R (R Z5518 u56 56) u120 120),(R u7 Z1149 7)⟩⟩,⟨⟨(R u7 Z314 7),Z1746,(R u126 Z3197 126),Z6160⟩,⟨Z606,(R (R Z2079 u102 102) u120 120),Z3570,Z6488⟩,⟨(R u26 Z873 26),(R u62 (R u38 Z2356 38) 62),Z4929,(R u26 Z873 26)⟩,⟨(R Z1229 u84 84),Z2661,Z5626,(R Z1229 u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z1498,(R (R (R u53 Z2744 53) u54 54) u61 61),(R (R Z5825 u56 56) u120 120)⟩,⟨(R u71 Z363 71),Z1860,Z3319,Z6252⟩,⟨Z683,Z2183,Z3738,Z6600⟩,⟨(R (R Z1073 u69 69) u117 117),(R u63 Z2415 63),(R (R Z5107 u20 20) u84 84),(R (R Z1073 u69 69) u117 117)⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1601 u91 91) u127 127),(R u121 Z2955 121),Z5996⟩,⟨(R u65 Z431 65),(R u38 Z1931 38),Z3384,(R Z6332 u80 80)⟩,⟨(R u7 Z725 7),(R u43 Z2248 43),Z3835,(R Z7735 u28 28)⟩,⟨Z1127,(R u57 Z2509 57),(R (R (R (R Z5190 u20 20) u56 56) u84 84) u120 120),Z1127⟩⟩,⟨⟨(R u76 Z182 76),(R u1 Z1668 1),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),Z6084⟩,⟨(R u76 Z580 76),(R u71 Z2012 71),Z3501,Z6420⟩,⟨(R u1 Z821 1),Z2313,Z3878,(R u1 Z821 1)⟩,⟨(R u71 Z1165 71),Z2607,Z5561,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z321 71),Z1758,(R u126 Z3202 126),Z6184⟩,⟨(R Z620 u5 5),(R u57 (R u43 Z2086 43) 57),Z3589,Z6516⟩,⟨(R (R Z911 u84 84) u90 90),(R u62 Z2364 62),Z4984,(R (R Z911 u84 84) u90 90)⟩,⟨(R u121 Z1280 121),(R Z2665 u99 99),(R (R Z5640 u56 56) u120 120),(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u126 Z1541 126),(R u63 (R u53 Z2836 53) 63),(R (R Z5850 u56 56) u120 120)⟩,⟨(R u71 Z370 71),(R u38 Z1876 38),Z3323,Z6272⟩,⟨(R Z702 u80 80),Z2188,Z3762,Z6660⟩,⟨Z1077,(R (R Z2452 u107 107) u127 127),(R (R (R (R Z5124 u20 20) u56 56) u84 84) u120 120),Z1077⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1605 u91 91) u127 127),(R u121 Z2959 121),Z6024⟩,⟨(R u76 Z470 76),Z1977,Z3390,Z6352⟩,⟨(R u71 Z748 71),Z2259,Z3858,(R u71 Z748 71)⟩,⟨(R u7 Z1135 7),(R u121 Z2535 121),(R (R Z5274 u56 56) u120 120),(R u7 Z1135 7)⟩⟩,⟨⟨(R Z268 u5 5),(R u65 Z1692 65),Z3119,Z6108⟩,⟨(R u76 Z592 76),(R u71 Z2023 71),Z3545,Z6448⟩,⟨(R u65 Z845 65),Z2334,Z3882,(R u65 Z845 65)⟩,⟨(R u71 Z1172 71),Z2612,(R (R Z5578 u56 56) u120 120),(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z332 71),(R u43 (R u35 Z1770 35) 43),(R u126 Z3209 126),Z6200⟩,⟨Z628,(R u57 (R u43 Z2099 43) 57),Z3620,Z6532⟩,⟨(R (R Z940 u3 3) u20 20),(R u126 Z2377 126),Z5030,(R (R Z940 u3 3) u20 20)⟩,⟨(R u27 Z1358 27),Z2680,(R (R Z5684 u56 56) u120 120),(R u27 Z1358 27)⟩⟩⟩,⟨⟨⟨Z35,(R u27 Z1554 27),(R (R (R Z2873 u117 117) u120 120) u127 127),Z5964⟩,⟨(R u1 Z396 1),(R (R Z1919 u69 69) u102 102),Z3333,Z6292⟩,⟨(R u7 Z707 7),(R u43 (R u35 Z2198 35) 43),Z3780,Z6684⟩,⟨(R (R Z1101 u30 30) u54 54),Z2463,(R (R Z5151 u20 20) u84 84),(R (R Z1101 u30 30) u54 54)⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z2963 121),Z6040⟩,⟨(R Z491 u90 90),(R u7 Z1987 7),Z3446,Z6380⟩,⟨Z774,(R u76 Z2283 76),Z3864,Z774⟩,⟨(R u7 Z1143 7),(R u121 Z2548 121),(R (R Z5295 u56 56) u120 120),(R u7 Z1143 7)⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),(R u38 Z1724 38),(R u126 (R u121 Z3156 121) 126),Z6128⟩,⟨(R (R u76 Z597 76) u80 80),(R Z2055 u56 56),Z3564,Z6472⟩,⟨(R u65 Z853 65),Z2346,(R (R Z4904 u20 20) u84 84),(R u65 Z853 65)⟩,⟨(R Z1203 u20 20),Z2626,Z5610,(R Z1203 u20 20)⟩⟩,⟨⟨(R u7 Z336 7),(R u35 Z1823 35),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z6220⟩,⟨(R Z649 u69 69),Z2136,Z3651,(R Z6560 u28 28)⟩,⟨(R (R Z969 u67 67) u91 91),(R u126 Z2390 126),(R (R Z5039 u56 56) u120 120),(R (R Z969 u67 67) u91 91)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z2706,Z5762,(R (R (R Z1442 u84 84) u90 90) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1495,(R u53 Z2735 53),(R (R Z5780 u56 56) u120 120)⟩,⟨(R u7 Z343 7),Z1856,(R (R Z3315 u120 120) u127 127),Z6240⟩,⟨Z654,Z2154,Z3713,Z6588⟩,⟨Z1051,(R u63 (R u43 Z2407 43) 63),(R (R Z5066 u20 20) u84 84),Z1051⟩⟩,⟨⟨(R u1 Z41 1),(R u63 (R u27 Z1566 27) 63),(R u121 Z2950 121),Z5984⟩,⟨(R u65 Z418 65),(R u38 Z1925 38),Z3375,(R Z6316 u80 80)⟩,⟨(R u7 Z720 7),(R u43 Z2244 43),Z3823,(R Z6839 u28 28)⟩,⟨Z1118,(R Z2504 u80 80),(R (R (R (R Z5175 u20 20) u56 56) u84 84) u120 120),Z1118⟩⟩,⟨⟨(R (R Z163 u3 3) u12 12),(R Z1658 u80 80),(R u121 Z3046 121),Z6060⟩,⟨(R u76 Z574 76),(R u35 (R u7 Z1996 7) 35),Z3493,Z6408⟩,⟨Z811,Z2295,Z3875,Z811⟩,⟨(R u71 Z1158 71),(R (R Z2582 u54 54) u58 58),Z5544,(R u71 Z1158 71)⟩⟩,⟨⟨(R u7 Z315 7),Z1752,(R u126 Z3198 126),Z6168⟩,⟨Z609,(R (R Z2080 u102 102) u120 120),Z3572,Z6492⟩,⟨(R u26 Z882 26),(R u62 Z2358 62),Z4971,(R u26 Z882 26)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z2662 u99 99),(R (R Z5629 u56 56) u120 120),(R (R Z1231 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u126 Z1530 126),(R u126 Z2816 126),(R (R Z5829 u56 56) u120 120)⟩,⟨(R u71 Z364 71),Z1863,Z3320,(R Z6256 u28 28)⟩,⟨(R Z699 u80 80),Z2185,Z3739,Z6620⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R Z2448 u107 107) u127 127),(R (R (R (R Z5112 u20 20) u56 56) u84 84) u120 120),(R (R Z1074 u69 69) u117 117)⟩⟩,⟨⟨(R u65 Z62 65),(R (R Z1602 u91 91) u127 127),(R u121 Z2956 121),Z6008⟩,⟨Z440,(R (R u38 Z1945 38) u54 54),Z3385,(R Z6336 u80 80)⟩,⟨(R u71 Z742 71),(R u43 Z2250 43),Z3837,(R Z7738 u28 28)⟩,⟨Z1128,(R u57 (R u53 Z2512 53) 57),Z5222,Z1128⟩⟩,⟨⟨(R (R Z190 u67 67) u84 84),(R u35 (R u1 Z1672 1) 35),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z6092⟩,⟨(R u76 Z581 76),(R u71 Z2013 71),Z3505,Z6428⟩,⟨(R u1 Z823 1),(R Z2316 u61 61),Z3879,(R u1 Z823 1)⟩,⟨(R u71 Z1167 71),Z2608,(R (R Z5563 u56 56) u120 120),(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z322 71),(R Z1760 u102 102),(R u126 Z3203 126),Z6188⟩,⟨(R Z621 u5 5),(R u57 Z2089 57),Z3591,Z6520⟩,⟨(R Z913 u84 84),(R u62 (R u38 Z2365 38) 62),(R (R Z4988 u56 56) u120 120),(R Z913 u84 84)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z2666,(R (R Z5644 u56 56) u120 120),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u126 Z1542 126),(R u63 (R u53 Z2839 53) 63),(R (R Z5860 u56 56) u120 120)⟩,⟨Z387,(R u53 (R u38 Z1879 38) 53),Z3324,Z6276⟩,⟨Z703,(R u43 Z2193 43),Z3763,Z6664⟩,⟨Z1079,(R (R Z2453 u107 107) u127 127),(R (R (R (R Z5135 u20 20) u56 56) u84 84) u120 120),Z1079⟩⟩,⟨⟨(R u65 Z66 65),Z1606,(R u121 Z2960 121),Z6028⟩,⟨Z473,(R u7 Z1981 7),Z3417,Z6356⟩,⟨(R u71 Z749 71),Z2279,Z3859,(R u71 Z749 71)⟩,⟨(R u7 Z1137 7),(R u121 Z2541 121),Z5285,(R u7 Z1137 7)⟩⟩,⟨⟨Z287,(R u65 Z1694 65),Z3120,(R Z6112 u80 80)⟩,⟨(R (R u76 Z593 76) u80 80),(R Z2024 u99 99),Z3547,Z6452⟩,⟨(R u65 Z847 65),Z2342,Z3883,(R u65 Z847 65)⟩,⟨(R u71 Z1174 71),Z2613,Z5588,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u35 (R Z1788 u3 3) 35),(R u126 Z3210 126),Z6204⟩,⟨Z635,(R u121 Z2115 121),Z3642,(R Z6536 u28 28)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R u126 Z2380 126),Z5031,(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),Z2694,(R (R Z5699 u56 56) u120 120),(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u63 Z1557 63),(R (R (R Z2875 u117 117) u120 120) u127 127),Z5968⟩,⟨(R u1 Z398 1),(R (R (R Z1920 u69 69) u102 102) u117 117),Z3341,(R Z6300 u80 80)⟩,⟨(R u7 Z710 7),(R u43 (R u35 Z2200 35) 43),Z3782,Z6688⟩,⟨Z1103,(R Z2475 u64 64),(R (R (R (R Z5154 u20 20) u56 56) u84 84) u120 120),Z1103⟩⟩,⟨⟨(R u65 Z70 65),Z1637,(R u121 Z2964 121),(R Z6044 u80 80)⟩,⟨Z493,(R u35 (R u7 Z1990 7) 35),Z3469,Z6384⟩,⟨Z778,(R u76 Z2284 76),Z3866,Z778⟩,⟨(R u7 Z1145 7),Z2560,(R (R Z5300 u56 56) u120 120),(R u7 Z1145 7)⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R u38 Z1729 38),(R u126 (R u121 Z3157 121) 126),Z6136⟩,⟨(R (R u76 Z598 76) u80 80),Z2061,Z3566,Z6476⟩,⟨Z859,Z2348,(R (R Z4914 u20 20) u84 84),Z859⟩,⟨(R (R Z1205 u20 20) u56 56),(R u35 Z2632 35),Z5611,(R (R Z1205 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z339 7),(R u35 Z1824 35),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z6224⟩,⟨(R Z650 u69 69),Z2141,Z3675,(R Z6568 u28 28)⟩,⟨Z1023,(R u126 Z2393 126),(R (R Z5044 u56 56) u120 120),Z1023⟩,⟨Z1447,(R (R Z2715 u84 84) u120 120),(R (R Z5765 u56 56) u120 120),Z1447⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16921 ok16921)
