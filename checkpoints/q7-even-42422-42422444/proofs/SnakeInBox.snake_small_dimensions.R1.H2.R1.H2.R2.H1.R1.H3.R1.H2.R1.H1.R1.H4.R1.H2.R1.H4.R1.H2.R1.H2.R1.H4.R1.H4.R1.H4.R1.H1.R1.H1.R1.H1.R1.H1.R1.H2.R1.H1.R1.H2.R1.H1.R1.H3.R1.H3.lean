import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s29234 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391835) (lf 57349) (lf 57349)) (node (lf 55528894275619) (lf 1008892084881113116) (lf 55528894275619) (lf 55528894275619)) (node (lf 1663051) (lf 136354475212896) (lf 1663051) (lf 1663051)) (node (lf 991337) (lf 8560027921910960783380) (lf 991337) (lf 991337))) (node (node (lf 95118293082253) (lf 85763786211339) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709974640019669132) (lf 1008900881645305900) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223439) (lf 1130531060154433562) (lf 6510223439) (lf 6510223439)) (node (lf 679987) (lf 7969786155846221561878) (lf 679987) (lf 679987))) (node (node (lf 46732801155093) (lf 15301640203) (lf 46732801155093) (lf 46732801155093)) (node (lf 11585104751532957909034) (lf 8043699252721969889338) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 103972048106303450790821912) (lf 114361558327376) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2007277) (lf 972878685588357156) (lf 2007277) (lf 2007277))) (node (node (lf 8117414155484147122316) (lf 688152) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 55530505183301) (lf 119860458373196) (lf 55530505183301) (lf 55530505183301)) (node (lf 9445746397715736690848) (lf 828747003226963980) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3195179) (lf 999906881764573252) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335435) (lf 3514795) (lf 1335435) (lf 1335435)) (node (lf 11678310562) (lf 94563637559340) (lf 11678310562) (lf 11678310562)) (node (lf 1679437) (lf 1130491476795719692) (lf 1679437) (lf 1679437)) (node (lf 109412288176133265261609002) (lf 936849887495585812) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 647199) (lf 981870486713761803) (lf 647199) (lf 647199)) (node (lf 16040468655) (lf 12885426228) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322190992) (lf 1130507971080994852) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 9224480056518695862450) (lf 8191327228716233981974) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10604437650) (lf 10469212184) (lf 10604437650) (lf 10604437650)) (node (lf 1564735) (lf 7527172407557188288576) (lf 1564735) (lf 1564735)) (node (lf 120410684874907) (lf 936856482887630916) (lf 120410684874907) (lf 120410684874907)) (node (lf 3252619) (lf 891813892429758502) (lf 3252619) (lf 3252619))) (node (node (lf 14966595743) (lf 15435874328) (lf 14966595743) (lf 14966595743)) (node (lf 1026932878649893058) (lf 125351037157460) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 107598678076773038304280644) (lf 828755799320117260) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473723) (lf 1071978769453793374) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10000375941) (lf 3285391) (lf 10000375941) (lf 10000375941)) (node (lf 58827831894059) (lf 7379562415175108132908) (lf 58827831894059) (lf 58827831894059)) (node (lf 130305886871693) (lf 1130500273425743892) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906480301) (lf 8191246162823429537812) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288473613) (lf 5771788299) (lf 3288473613) (lf 3288473613)) (node (lf 106114751783085) (lf 125351037141044) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544308434414017740820) (lf 1130514568285077542) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 13872496543863466164312) (lf 6493992592248802672672) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 85232590957989897477251082) (lf 125351036878872) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691389105) (lf 8486421118188385828936) (lf 106115691389105) (lf 106115691389105)) (node (lf 12913153249393756454942) (lf 1103509466014089296) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326223) (lf 8560262118987189125158) (lf 3326223) (lf 3326223))) (node (node (lf 87046201075363972919820304) (lf 1008892084880834588) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 126457663258823) (lf 868436) (lf 126457663258823) (lf 126457663258823)) (node (lf 61029942616103) (lf 7969930265536739541004) (lf 61029942616103) (lf 61029942616103)) (node (lf 3260743) (lf 7969930297422576746566) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1138699) (lf 3424633) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 9150503889449974857772) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 1130514567211335702) (lf 7449731147) (lf 7449731147)) (node (lf 7047094321) (lf 828752501456273430) (lf 7047094321) (lf 7047094321))) (node (node (lf 1543675923) (lf 981896878281670732) (lf 1543675923) (lf 1543675923)) (node (lf 1387172460461703188) (lf 1026943867054456884) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332287348809) (lf 101166881923120) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056315) (lf 1044936279357980704) (lf 2056315) (lf 2056315))) (node (node (lf 15944730714125) (lf 1035937872303685656) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 1035937872572366920) (lf 1597507) (lf 1597507)) (node (lf 1585320401457250336) (lf 7453151215494289850380) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3195163) (lf 8560145030894435418160) (lf 3195163) (lf 3195163))) (node (node (lf 2617548835) (lf 105563585773596) (lf 2617548835) (lf 2617548835)) (node (lf 128106595147973) (lf 868438) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 6125039689778361270292) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375445)))) (node (node (node (node (lf 155655) (lf 3539291) (lf 155655) (lf 155655)) (node (lf 29140078338053) (lf 8486484144393913319452) (lf 29140078338053) (lf 29140078338053)) (node (lf 58829979607107) (lf 1117018059967381604) (lf 58829979607107) (lf 58829979607107)) (node (lf 136904835915977) (lf 7305658332095684329492) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 112711552835717) (lf 112155286503435) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719399) (lf 125355869110316) (lf 3288719399) (lf 3288719399)) (node (lf 6510223433) (lf 1130496975696117792) (lf 6510223433) (lf 6510223433)) (node (lf 2007267) (lf 972878684648833046) (lf 2007267) (lf 2007267))) (node (node (lf 83418980840614172431630340) (lf 16643981323) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015911211163) (lf 12482936890) (lf 105015911211163) (lf 105015911211163)) (node (lf 136354476007624) (lf 138003206307928) (lf 136354476007624) (lf 136354476007624)) (node (lf 1941693) (lf 7674701308757696561188) (lf 1941693) (lf 1941693))) (node (node (lf 2214846487) (lf 136347495612440) (lf 2214846487) (lf 2214846487)) (node (lf 97926090784102505085681668) (lf 123158993305676) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181475939) (lf 7969687071156861091852) (lf 7181475939) (lf 7181475939)) (node (lf 3457325) (lf 972886383511928902) (lf 3457325) (lf 3457325)))) (node (node (node (lf 873787397950750852) (lf 3457381) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 126455515504802) (lf 1026915279751774252) (lf 126455515504802) (lf 126455515504802)) (node (lf 59928551710733) (lf 1130500272888872972) (lf 59928551710733) (lf 59928551710733)) (node (lf 893035) (lf 7231979442191768993812) (lf 893035) (lf 893035))) (node (node (lf 1302673) (lf 94561490010123) (lf 1302673) (lf 1302673)) (node (lf 12819226791) (lf 1035937872303685684) (lf 12819226791) (lf 12819226791)) (node (lf 5839167571) (lf 1103500666968145956) (lf 5839167571) (lf 5839167571)) (node (lf 958517) (lf 828750302701420570) (lf 958517) (lf 958517))) (node (node (lf 18143619768341) (lf 918828887084204056) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691405487) (lf 12885590080) (lf 106115691405487) (lf 106115691405487)) (node (lf 9224362949183415074970) (lf 1130517868967493702) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3482023) (lf 999900283486847014) (lf 3482023) (lf 3482023))) (node (node (lf 12819095703) (lf 7527046286976412385308) (lf 12819095703) (lf 12819095703)) (node (lf 1026932878649892996) (lf 704596) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 107598678076773038304034852) (lf 8191120057635816423436) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3350935) (lf 8560172060188781084734) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3441009) (lf 13221666949) (lf 13221666949)) (node (lf 102816082665643) (lf 864785693569187884) (lf 102816082665643) (lf 102816082665643)) (node (lf 8117504253868195217548) (lf 1130507970007253012) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449927727) (lf 7969930269934786052116) (lf 7449927727) (lf 7449927727))) (node (node (lf 5436219409) (lf 425995) (lf 5436219409) (lf 5436219409)) (node (lf 97318457409680) (lf 688180) (lf 97318457409680) (lf 97318457409680)) (node (lf 48934106488855) (lf 1130534359494672422) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956300009) (lf 828753601639006240) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 102814874558611) (lf 426008) (lf 102814874558611) (lf 102814874558611)) (node (lf 141300197744801) (lf 1026930672914825288) (lf 141300197744801) (lf 141300197744801)) (node (lf 1008928926708908190) (lf 1130534363923857512) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277077) (lf 7969786166841337839658) (lf 3277077) (lf 3277077))) (node (node (lf 123708011454623) (lf 1116978477548339228) (lf 123708011454623) (lf 123708011454623)) (node (lf 48933166964805) (lf 1035947767908483158) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029808136231) (lf 828744804740546580) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195211) (lf 8781650087062056714310) (lf 3195211) (lf 3195211)))) (node (node (node (lf 614411) (lf 3187075) (lf 614411) (lf 614411)) (node (lf 11068532857727317475340) (lf 1026915279752036396) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027448523) (lf 1130534358420930582) (lf 14027448523) (lf 14027448523)) (node (lf 1657384043480219696) (lf 828753600967917590) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 10403094675) (lf 119852807913483) (lf 10403094675) (lf 10403094675)) (node (lf 4228177943) (lf 125351439925300) (lf 4228177943) (lf 4228177943)) (node (lf 48934106505241) (lf 1130514568956166192) (lf 48934106505241) (lf 48934106505241)) (node (lf 2056411) (lf 828753601907441700) (lf 2056411) (lf 2056411))) (node (node (lf 1279039888305635340) (lf 1008918473160097816) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 5570617411) (lf 136352864600136) (lf 5570617411) (lf 5570617411)) (node (lf 123710025179345) (lf 8559955859918876213260) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375389) (lf 8560262124484747264048) (lf 3375389) (lf 3375389))) (node (node (lf 11208532131) (lf 8412634117704157593628) (lf 11208532131) (lf 11208532131)) (node (lf 128107668906183) (lf 125358956118106) (lf 128107668906183) (lf 128107668906183)) (node (lf 66527500755045) (lf 7969714097152671875092) (lf 66527500755045) (lf 66527500755045)) (lf 3490133)))) (node (node (node (node (lf 548883) (lf 3277151) (lf 548883) (lf 548883)) (node (lf 94569074278532) (lf 8486511165991677591580) (lf 94569074278532) (lf 94569074278532)) (node (lf 120410416455883) (lf 136354877866086) (lf 120410416455883) (lf 120410416455883)) (node (lf 136355080093896) (lf 6494019607249497178132) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 7527046280383705464964) (lf 119852807421963) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243499) (lf 136350985551916) (lf 4228243499) (lf 4228243499)) (node (lf 123709085573321) (lf 1130514567882424352) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023635) (lf 7969849206241004863510) (lf 2023635) (lf 2023635))) (node (node (lf 10000416900) (lf 918820090991050776) (lf 10000416900) (lf 10000416900)) (node (lf 9224227824150619963546) (lf 981886980462428218) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1794139) (lf 1130511271360757822) (lf 1794139) (lf 1794139)) (node (lf 17249018049) (lf 7969930278730879074340) (lf 17249018049) (lf 17249018049))) (node (node (lf 4228112411) (lf 1026943867054456856) (lf 4228112411) (lf 4228112411)) (node (lf 97926681115943860034904068) (lf 125358016593996) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15504023779) (lf 828750301761896460) (lf 15504023779) (lf 15504023779)) (node (lf 3424565) (lf 972891881070067792) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630618117) (lf 3408231) (lf 4630618117) (lf 4630618117)) (node (lf 7046832165) (lf 7084387488397454164012) (lf 7046832165) (lf 7046832165)) (node (lf 12249124497688531386380) (lf 1130525561656688652) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 893029) (lf 8560145015501272629268) (lf 893029) (lf 893029))) (node (node (lf 1433739) (lf 94563771711499) (lf 1433739) (lf 1433739)) (node (lf 1450033) (lf 112155958018100) (lf 1450033) (lf 1450033)) (node (lf 6107586579) (lf 1130496976098770982) (lf 6107586579) (lf 6107586579)) (node (lf 8121147479) (lf 828753601236353050) (lf 8121147479) (lf 8121147479))) (node (node (lf 10330573015638421454868) (lf 1026915279751708696) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 105565935583390) (lf 119859653066816) (lf 105565935583390) (lf 105565935583390)) (node (lf 15101305037) (lf 1130534361642156102) (lf 15101305037) (lf 15101305037)) (node (lf 3244301) (lf 7674701309857208188966) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 8412490002516081475612) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 1026943867054456916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074085041039229124) (lf 855785093665898508) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178821) (lf 8560262132181328658494) (lf 3178821) (lf 3178821)))) (node (node (node (lf 581639) (lf 3359091) (lf 581639) (lf 581639)) (node (lf 783720904639398026) (lf 109962706092076) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8707854109071898083468) (lf 1130491477466808342) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040902830) (lf 8781623037976501747732) (lf 16040902830) (lf 16040902830))) (node (node (lf 14026940557) (lf 1008908577555300359) (lf 14026940557) (lf 14026940557)) (node (lf 434227) (lf 126450683002932) (lf 434227) (lf 434227)) (node (lf 52232641372183) (lf 1130511270018580522) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303956185273) (lf 7305703374689027883040) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6862900449933387776138) (lf 105558753935384) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 141300197695649) (lf 109958277021768) (lf 141300197695649) (lf 141300197695649)) (node (lf 122610177917086) (lf 6051198665889813790732) (lf 122610177917086) (lf 122610177917086)) (node (lf 3227927) (lf 855785096081817648) (lf 3227927) (lf 3227927))) (node (node (lf 123708011454609) (lf 8412553052910864777244) (lf 123708011454609) (lf 123708011454609)) (node (lf 57730333745223) (lf 123152416637014) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407277777063) (lf 8191029990041315360788) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375437) (lf 8781695132953935151192) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1663115) (lf 3416479) (lf 1663115) (lf 1663115)) (node (lf 95119232770189) (lf 1008900880974135340) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 1130496975293464602) (lf 13893198023) (lf 13893198023)) (node (lf 974947) (lf 7674593214670058078230) (lf 974947) (lf 974947))) (node (node (lf 12013723795) (lf 119852807929867) (lf 12013723795) (lf 12013723795)) (node (lf 1573049) (lf 136347495776308) (lf 1573049) (lf 1573049)) (node (lf 53332287332377) (lf 1130522265537675312) (lf 53332287332377) (lf 53332287332377)) (node (lf 2105595) (lf 828755800930730020) (lf 2105595) (lf 2105595))) (node (node (lf 121506840682651) (lf 13690830872) (lf 121506840682651) (lf 121506840682651)) (node (lf 13624729795) (lf 1026932871938080844) (lf 13624729795) (lf 13624729795)) (node (lf 141302345490593) (lf 6124994649384040972300) (lf 141302345490593) (lf 141302345490593)) (node (lf 3178785) (lf 936853188446388286) (lf 3178785) (lf 3178785))) (node (node (lf 11476983971) (lf 981870486714220572) (lf 11476983971) (lf 11476983971)) (node (lf 14027399365) (lf 14630600794) (lf 14027399365) (lf 14027399365)) (node (lf 860263) (lf 6493992585651732906004) (lf 860263) (lf 860263)) (lf 3424599)))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 1204357) (lf 1204357)) (node (lf 125355869642884) (lf 126454307012636) (lf 125355869642884) (lf 125355869642884)) (node (lf 927853687049044106) (lf 666609718919331852) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 61030076801099) (lf 855785094202769428) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 139271) (lf 85765396856843) (lf 139271) (lf 139271)) (node (lf 7449600047) (lf 1035930175722176564) (lf 7449600047) (lf 7449600047)) (node (lf 123709085524113) (lf 1130494776941264932) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056371) (lf 7674755344256643710998) (lf 2056371) (lf 2056371))) (node (node (lf 5838675991) (lf 1026906483658555416) (lf 5838675991) (lf 5838675991)) (node (lf 12685107357) (lf 1035930175990972474) (lf 12685107357) (lf 12685107357)) (node (lf 12765696389844703002650) (lf 1130525565012131902) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3187075) (lf 828755801064947750) (lf 3187075) (lf 3187075))) (node (node (lf 6375858207) (lf 15033171992) (lf 6375858207) (lf 6375858207)) (node (lf 125907840344261) (lf 1117004865827848268) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504007331) (lf 828752500785184780) (lf 15504007331) (lf 15504007331)) (node (lf 3359031) (lf 999917876880851032) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1155205) (lf 3391851) (lf 1155205) (lf 1155205)) (node (lf 1400875) (lf 8043618180232095678508) (lf 1400875) (lf 1400875)) (node (lf 121510062301387) (lf 1130491477332590612) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315693613) (lf 7969876226739257507860) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695919) (lf 11543085067) (lf 1695919) (lf 1695919)) (node (lf 401453) (lf 13690830900) (lf 401453) (lf 401453)) (node (lf 46734814781461) (lf 101166210834470) (lf 46734814781461) (lf 46734814781461)) (node (lf 974935) (lf 7674755346455666966554) (lf 974935) (lf 974935))) (node (node (lf 50031738724379) (lf 109955995041816) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581121) (lf 126456722931776) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 1130531063375659082) (lf 1826911) (lf 1826911)) (node (lf 3211535) (lf 8191246172719034187814) (lf 3211535) (lf 3211535))) (node (node (lf 53330676293661) (lf 918820090991247388) (lf 53330676293661) (lf 53330676293661)) (node (lf 127007486189767) (lf 15301640276) (lf 127007486189767) (lf 127007486189767)) (node (lf 9003074085041038983332) (lf 1044936278015803404) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3342661) (lf 8560181070686570725444) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13422952580) (lf 3506547) (lf 13422952580) (lf 13422952580)) (node (lf 1417261) (lf 8265060173910305767468) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 1130500273559961622) (lf 6376005711) (lf 6376005711)) (node (lf 131407076245678) (lf 6125039690877872898070) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 11879587985) (lf 12885426187) (lf 11879587985) (lf 11879587985)) (node (lf 417811) (lf 1035947767908483124) (lf 417811) (lf 417811)) (node (lf 53332287348821) (lf 1130522265135022122) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445854497302812360888) (lf 855785095008075808) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8043618172539877081226) (lf 918844280247222296) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9445602264933595545760) (lf 123158724870216) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 53332689952801) (lf 828743704692031500) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408153) (lf 972878686393663536) (lf 3408153) (lf 3408153))) (node (node (lf 8265006124671624773776) (lf 8043645193033766928412) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 57730333810761) (lf 125351439925334) (lf 57730333810761) (lf 57730333810761)) (node (lf 9076870068535266394310) (lf 7010456383720266088468) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211601))) (node (node (node (lf 81000833945388945089052676) (lf 3539325) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6936768500368374268044) (lf 981879283881033772) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040714439) (lf 1130512368456482842) (lf 16040714439) (lf 16040714439)) (node (lf 1007699) (lf 828759098526138390) (lf 1007699) (lf 1007699))) (node (node (lf 7748434236364146507923) (lf 1117012562409111563) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 864793390150582330) (lf 1531963) (lf 1531963)) (node (lf 66526963769417) (lf 134703329247300) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105589) (lf 7010555471708161441828) (lf 2105589) (lf 2105589))) (node (node (lf 6936696433977169445004) (lf 125351037141016) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15235375299) (lf 1026932871938097228) (lf 15235375299) (lf 15235375299)) (node (lf 9445746397716005191888) (lf 7231799293808627335180) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3326241) (lf 891820490707484740) (lf 3326241) (lf 3326241))) (node (node (lf 15235113123) (lf 85769021194268) (lf 15235113123) (lf 15235113123)) (node (lf 14564335817) (lf 9150612004428334268512) (lf 14564335817) (lf 14564335817)) (node (lf 860261) (lf 7305649324896429572116) (lf 860261) (lf 860261)) (lf 3227993))))) (node (node (node (node (node (lf 155653) (lf 3440987) (lf 155653) (lf 155653)) (node (lf 3557138469) (lf 1026906483659030556) (lf 3557138469) (lf 3557138469)) (node (lf 50033081294923) (lf 1035953265735155812) (lf 50033081294923) (lf 50033081294923)) (node (lf 860233) (lf 828753600833699860) (lf 860233) (lf 860233))) (node (node (lf 112710479126669) (lf 94560952975371) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488437388) (lf 123156845821996) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750395977) (lf 1130534358689366042) (lf 53331750395977) (lf 53331750395977)) (node (lf 111830139851395718072385586) (lf 855785094336987158) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 46732801187861) (lf 15435874315) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104751532957909018) (lf 112162668904506) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 103972048137830297584074776) (lf 138002669437008) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2007261) (lf 1044936279626416164) (lf 2007261) (lf 2007261))) (node (node (lf 8117414157133615890572) (lf 123151745466392) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 55531042054213) (lf 8412724216084984234060) (lf 55531042054213) (lf 55531042054213)) (node (lf 9445746396616225063072) (lf 7010456379322219577356) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3309867) (lf 1044942878038360132) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335443) (lf 3375461) (lf 1335443) (lf 1335443)) (node (lf 126455515504802) (lf 94563771777068) (lf 126455515504802) (lf 126455515504802)) (node (lf 44535388921925) (lf 1130493675819008012) (lf 44535388921925) (lf 44535388921925)) (node (lf 109412288176133265261412394) (lf 999900282278887444) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 647215) (lf 1008892084880637963) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 918844280247222324) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322158224) (lf 1130511269615927332) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 991349) (lf 8560262110191096102934) (lf 991349) (lf 991349))) (node (node (lf 1237138) (lf 94561490010136) (lf 1237138) (lf 1237138)) (node (lf 4362592315) (lf 109964048269376) (lf 4362592315) (lf 4362592315)) (node (lf 9224371956933029675210) (lf 1103509465208782916) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260675) (lf 909828290939273254) (lf 3260675) (lf 3260675))) (node (node (lf 10671579287) (lf 868376) (lf 10671579287) (lf 10671579287)) (node (lf 918844288368394372) (lf 126450683002964) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598678076773038304280612) (lf 7010528436916257636364) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506491) (lf 1071984267011932264) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074117765) (lf 3309935) (lf 11074117765) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 864785692227010604) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724033677) (lf 134702523645972) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307430383788) (lf 8560181044298291658772) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 5435957261) (lf 119852807651339) (lf 5435957261) (lf 5435957261)) (node (lf 106114751766673) (lf 126450682986548) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544308436063486509076) (lf 1130517866820010022) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1693419988264583272) (lf 828752502127362080) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 85232590957989897410068490) (lf 126450682724376) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691389089) (lf 112163608428616) (lf 106115691389089) (lf 106115691389089)) (node (lf 12913153249393488019486) (lf 1130534362313244752) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3178773) (lf 8560289140584953397286) (lf 3178773) (lf 3178773))) (node (node (lf 87046201075363972919787536) (lf 1026906483658752028) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 126457663250626) (lf 16643981396) (lf 126457663250626) (lf 126457663250626)) (node (lf 57731273252903) (lf 6051207677487115059220) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342663) (lf 8560226107782356140102) (lf 3342663) (lf 3342663)))) (node (node (node (lf 106507) (lf 3449251) (lf 106507) (lf 106507)) (node (lf 11068262641749675245580) (lf 112161729380396) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6375989319) (lf 1130517865746268182) (lf 6375989319) (lf 6375989319)) (node (lf 1657385143260479568) (lf 7010501420816051503126) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1812111379) (lf 112157300195339) (lf 1812111379) (lf 1812111379)) (node (lf 11363716796102272647188) (lf 123152416636980) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526963769431) (lf 1130507971886301232) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007723) (lf 8560145022098342395936) (lf 1007723) (lf 1007723))) (node (node (lf 18143888187405) (lf 109958276907032) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 9150620998433449492552) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401054597152) (lf 7674512144379207122956) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244315) (lf 7969930285327948841008) (lf 3244315) (lf 3244315))) (node (node (lf 2885984291) (lf 900805693018800156) (lf 2885984291) (lf 2885984291)) (node (lf 13490512069) (lf 16643981398) (lf 13490512069) (lf 13490512069)) (node (lf 9076870067985174806694) (lf 828750302298767380) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391829)))) (node (node (node (node (lf 155659) (lf 3162463) (lf 155659) (lf 155659)) (node (lf 55528894341157) (lf 981870487788011548) (lf 55528894341157) (lf 55528894341157)) (node (lf 99739700883462732043010058) (lf 15301689444) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136904835899593) (lf 7674593213570546450452) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 112711552966797) (lf 5637341191) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228259887) (lf 126455380754476) (lf 4228259887) (lf 4228259887)) (node (lf 101553310987325458780586000) (lf 1130500274231050272) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007219) (lf 999900282413105174) (lf 2007219) (lf 2007219))) (node (node (lf 85771907383428) (lf 774704900767711256) (lf 85771907383428) (lf 85771907383428)) (node (lf 102816351084699) (lf 1008908577555529786) (lf 102816351084699) (lf 102816351084699)) (node (lf 15034163400) (lf 138003608961118) (lf 15034163400) (lf 15034163400)) (node (lf 1810621) (lf 7969849213937586257956) (lf 1810621) (lf 1810621))) (node (node (lf 4228128799) (lf 704536) (lf 4228128799) (lf 4228128799)) (node (lf 97926681079912863791333380) (lf 8486529206778466173004) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181492323) (lf 8191048000041778364428) (lf 7181492323) (lf 7181492323)) (node (lf 3522861) (lf 1044943977549987910) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1089541) (lf 3506533) (lf 1089541) (lf 1089541)) (node (lf 3288653861) (lf 94565113954348) (lf 3288653861) (lf 3288653861)) (node (lf 44535388872717) (lf 134702523580428) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742821) (lf 7305766418486741418004) (lf 7315742821) (lf 7315742821))) (node (node (lf 1433745) (lf 837764092583575559) (lf 1433745) (lf 1433745)) (node (lf 16040452263) (lf 109958276907060) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 1130525563267301412) (lf 6107603027) (lf 6107603027)) (node (lf 2040053) (lf 7010483408616565243930) (lf 2040053) (lf 2040053))) (node (node (lf 48929945346069) (lf 94563637493784) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691405471) (lf 12885606464) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101305051) (lf 1130525565549002822) (lf 15101305051) (lf 15101305051)) (node (lf 3514795) (lf 1044936279760633894) (lf 3514795) (lf 3514795))) (node (node (lf 14966579351) (lf 774704903452196892) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 1008926169741606996) (lf 1630279) (lf 1630279)) (node (lf 128108474425541) (lf 828759097855049740) (lf 128108474425541) (lf 128108474425541)) (node (lf 3408193) (lf 7674737351848366751806) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221798021) (lf 3457393) (lf 13221798021) (lf 13221798021)) (node (lf 102815948431523) (lf 105564659515436) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707800064226900869260) (lf 1044916485665652756) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 61030076833839) (lf 8560226080294565445652) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1187981) (lf 918836587893719098) (lf 1187981) (lf 1187981)) (node (lf 105564995960976) (lf 119852807929908) (lf 105564995960976) (lf 105564995960976)) (node (lf 52232641470535) (lf 1130500274902138922) (lf 52232641470535) (lf 52232641470535)) (node (lf 136905775456441) (lf 7969741125347505913888) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 120407060603027) (lf 1008908577555300376) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115557171361) (lf 1035937872303784008) (lf 106115557171361) (lf 106115557171361)) (node (lf 123160269373598) (lf 5534689831825006821388) (lf 123160269373598) (lf 123160269373598)) (node (lf 3326229) (lf 7231979454286396899370) (lf 3326229) (lf 3326229))) (node (node (lf 106113677893777) (lf 10469408796) (lf 106113677893777) (lf 106113677893777)) (node (lf 57729259987013) (lf 14630469718) (lf 57729259987013) (lf 57729259987013)) (node (lf 108203214782563847118798886) (lf 7010438369321756573716) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244363) (lf 8560262142076933308496) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1155211) (lf 3219847) (lf 1155211) (lf 1155211)) (node (lf 11068532859376786243596) (lf 94565114216492) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14027448519) (lf 1130491477735243802) (lf 14027448519) (lf 14027448519)) (node (lf 958563) (lf 7010510428015306260502) (lf 958563) (lf 958563))) (node (node (lf 12013707411) (lf 9329000532) (lf 12013707411) (lf 12013707411)) (node (lf 7986470935) (lf 1117018059967332404) (lf 7986470935) (lf 7986470935)) (node (lf 66526426882073) (lf 936845487771353136) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056379) (lf 7010510435711887654948) (lf 2056379) (lf 2056379))) (node (node (lf 1279038238836817932) (lf 1026932871938015256) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13356277955) (lf 112155958083660) (lf 13356277955) (lf 13356277955)) (node (lf 123710025179297) (lf 8781316788803793485836) (lf 123710025179297) (lf 123710025179297)) (node (lf 3440925) (lf 8781623053369664536624) (lf 3440925) (lf 3440925))) (node (node (lf 11476967587) (lf 918820093004709916) (lf 11476967587) (lf 11476967587)) (node (lf 14564270279) (lf 1035947768177016922) (lf 14564270279) (lf 14564270279)) (node (lf 7047274597) (lf 8560009907512451268628) (lf 7047274597) (lf 7047274597)) (lf 3539285)))) (node (node (node (node (lf 548899) (lf 3318163) (lf 548899) (lf 548899)) (node (lf 125355869642914) (lf 9150593952646429409308) (lf 125355869642914) (lf 125355869642914)) (node (lf 120410282221763) (lf 16643981418) (lf 120410282221763) (lf 120410282221763)) (node (lf 136355080077512) (lf 7674611227969055965204) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 7527046286980976582794) (lf 123151744958475) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449468971) (lf 900822184887795764) (lf 7449468971) (lf 7449468971)) (node (lf 123709085556937) (lf 1130517866417356832) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023603) (lf 8560145016600784257046) (lf 2023603) (lf 2023603))) (node (node (lf 10470203524) (lf 85767544340504) (lf 10470203524) (lf 10470203524)) (node (lf 9224218816401005428890) (lf 119859250413626) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 52232909840411) (lf 1130512370872401982) (lf 52232909840411) (lf 52232909840411)) (node (lf 17248821441) (lf 8560226089090658467876) (lf 17248821441) (lf 17248821441))) (node (node (lf 6375596059) (lf 1035951066443415576) (lf 6375596059) (lf 6375596059)) (node (lf 112713432342723) (lf 1035940071595622476) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369789635) (lf 7010483400919983849484) (lf 15369789635) (lf 15369789635)) (node (lf 3473717) (lf 999913478834339920) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2483200005) (lf 3424615) (lf 2483200005) (lf 2483200005)) (node (lf 1333122667527847972) (lf 7379535393577343860780) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 12249124496039062568972) (lf 1130534357749841932) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 893005) (lf 7305793440084505690132) (lf 893005) (lf 893005))) (node (node (lf 1695883) (lf 981879282806915079) (lf 1695883) (lf 1695883)) (node (lf 35737416622125) (lf 1026932871938015284) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698569923) (lf 1130500274633703462) (lf 14698569923) (lf 14698569923)) (node (lf 991351) (lf 7674611231267590848538) (lf 991351) (lf 991351))) (node (node (lf 1261056275853262868) (lf 1035922479140667416) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 864796144299262110) (lf 8412724209487914467392) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101304989) (lf 1130517869235929162) (lf 15101304989) (lf 15101304989)) (node (lf 3260685) (lf 8191210143922015158310) (lf 3260685) (lf 3260685))) (node (node (lf 53328528793625) (lf 774704904928591900) (lf 53328528793625) (lf 53328528793625)) (node (lf 98531217821732469624815622) (lf 1117015860944044116) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041039229092) (lf 882806691430170636) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195205) (lf 8560289153779092930622) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13490069637) (lf 3391859) (lf 13490069637) (lf 13490069637)) (node (lf 837765199746654346) (lf 918828887621337132) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1695823) (lf 1130493676490096662) (lf 1695823) (lf 1695823)) (node (lf 131407076245678) (lf 8560289130689348747284) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1319057) (lf 102263910383674) (lf 1319057) (lf 1319057)) (node (lf 3959857203) (lf 7114244148) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151174) (lf 1130512369530224682) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303956054201) (lf 7674638256163890004000) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 8043492070650799079562) (lf 1026926274868150296) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 141300197630113) (lf 1117002666804428872) (lf 141300197630113) (lf 141300197630113)) (node (lf 1843297) (lf 6124985642184786214924) (lf 1843297) (lf 1843297)) (node (lf 3277079) (lf 882806693846089776) (lf 3277079) (lf 3277079))) (node (node (lf 864779649745649808) (lf 837755299711893532) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 48933703852101) (lf 1117015860944044118) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805324288199) (lf 8559964871516177481748) (lf 135805324288199) (lf 135805324288199)) (node (lf 3457357) (lf 8781695136252470034526) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1155085) (lf 3441021) (lf 1155085) (lf 1155085)) (node (lf 130303739125901) (lf 1026915279752052780) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972619) (lf 1130500273828397082) (lf 14966972619) (lf 14966972619)) (node (lf 974931) (lf 7969741119849947774998) (lf 974931) (lf 974931))) (node (node (lf 14161207443) (lf 123151745466379) (lf 14161207443) (lf 14161207443)) (node (lf 16644571321) (lf 868404) (lf 16644571321) (lf 16644571321)) (node (lf 66526426865737) (lf 1130525564072607792) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056429) (lf 7010528450110397169700) (lf 2056429) (lf 2056429))) (node (node (lf 121506572230797) (lf 5772050456) (lf 121506572230797) (lf 121506572230797)) (node (lf 14161600707) (lf 1035940071327039564) (lf 14161600707) (lf 14161600707)) (node (lf 123709890896033) (lf 6272568601973985820684) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211553) (lf 972881985465417790) (lf 3211553) (lf 3211553))) (node (node (lf 12013854883) (lf 1008892084881096732) (lf 12013854883) (lf 12013854883)) (node (lf 128107668906181) (lf 136354072559706) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274569) (lf 828752501322055700) (lf 7047274569) (lf 7047274569)) (lf 3490135)))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 10469851164) (lf 1368103) (lf 1368103)) (node (lf 981897982156300426) (lf 1130484879725854732) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 61030076604459) (lf 882806691967041556) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385041) (lf 918820090991050763) (lf 385041) (lf 385041)) (node (lf 11879702699) (lf 12482723892) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322191048) (lf 1130496975964553252) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1859795) (lf 7969903249436533407766) (lf 1859795) (lf 1859795))) (node (node (lf 5838725143) (lf 1035913683047514136) (lf 5838725143) (lf 5838725143)) (node (lf 12953559213) (lf 126456320278586) (lf 12953559213) (lf 12953559213)) (node (lf 12765696388194831515674) (lf 1130531062570352702) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195139) (lf 828759099599880230) (lf 3195139) (lf 3195139))) (node (node (lf 10805829787) (lf 1035953265466703896) (lf 10805829787) (lf 10805829787)) (node (lf 112713432342661) (lf 13691076684) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 7010501415318493364236) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 1044953873154637912) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1220741) (lf 3441003) (lf 1220741) (lf 1220741)) (node (lf 25841543503907) (lf 8412553061706957799468) (lf 25841543503907) (lf 25841543503907)) (node (lf 114912724082829) (lf 1130493676355878932) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315497005) (lf 8560172037099036901396) (lf 7315497005) (lf 7315497005))) (node (node (lf 927837191354318986) (lf 102258474123275) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 35737416605713) (lf 5772050484) (lf 35737416605713) (lf 35737416605713)) (node (lf 48933972254741) (lf 138001058676774) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130791) (lf 8560226083593100328986) (lf 16712130791) (lf 16712130791))) (node (node (lf 50031738740763) (lf 5637570584) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356162593) (lf 12885770304) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690034775) (lf 1130534361910591562) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244303) (lf 7969930279830390702118) (lf 3244303) (lf 3244303))) (node (node (lf 53330676293657) (lf 85767544537116) (lf 53330676293657) (lf 53330676293657)) (node (lf 113263121064130) (lf 126450951569492) (lf 113263121064130) (lf 113263121064130)) (node (lf 1892455) (lf 7231979437793722482700) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 7969930296323065118788) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1638532) (lf 3252619) (lf 1638532) (lf 1638532)) (node (lf 26941055131685) (lf 8412634126500250615852) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449747535) (lf 138001058545686) (lf 7449747535) (lf 7449747535)) (node (lf 7449944145) (lf 828750302432985110) (lf 7449944145) (lf 7449944145))) (node (node (lf 14027071633) (lf 109956800512007) (lf 14027071633) (lf 14027071633)) (node (lf 12550824099) (lf 119853881704500) (lf 12550824099) (lf 12550824099)) (node (lf 48934106603593) (lf 1130525563669954602) (lf 48934106603593) (lf 48934106603593)) (node (lf 9445854497302812229816) (lf 891813892027105312) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1286173) (lf 109956800512024) (lf 1286173) (lf 1286173)) (node (lf 9445602264933595480224) (lf 8486529204579442917448) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 53332287299617) (lf 7010429357724455305228) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490073) (lf 1044936280431722544) (lf 3490073) (lf 3490073))) (node (node (lf 1008911880453079184) (lf 8412580074508629049372) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12101532535098593321030) (lf 15301640278) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 9076870068535266394278) (lf 7305604288900155785236) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244369))) (node (node (node (lf 81000834017446539126980612) (lf 3383707) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486564) (lf 9150566939844758159404) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040845519) (lf 1130514567479771162) (lf 16040845519) (lf 16040845519)) (node (lf 1007667) (lf 7231916392896497319958) (lf 1007667) (lf 1007667))) (node (node (lf 1220629) (lf 14630469643) (lf 1220629) (lf 1220629)) (node (lf 34638576115739) (lf 105565599039546) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332287234073) (lf 134703463465030) (lf 53332287234073) (lf 53332287234073)) (node (lf 2105581) (lf 7969786163542802956324) (lf 2105581) (lf 2105581))) (node (node (lf 8117288054694580748428) (lf 126450682986520) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1613893) (lf 1035940071327055948) (lf 1613893) (lf 1613893)) (node (lf 8302034753247350751392) (lf 7453160222693544607756) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3408169) (lf 909834889216999492) (lf 3408169) (lf 3408169))) (node (node (lf 8338730055520019054755) (lf 1116978477548601372) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638077641) (lf 125359358771296) (lf 15638077641) (lf 15638077641)) (node (lf 8121032805) (lf 7674584206371291693076) (lf 8121032805) (lf 8121032805)) (lf 3277145))))) (node (node (node (node (node (lf 286725) (lf 3473755) (lf 286725) (lf 286725)) (node (lf 6778363941) (lf 1035913683047989276) (lf 6778363941) (lf 6778363941)) (node (lf 58829979623499) (lf 9150621013826612281444) (lf 58829979623499) (lf 58829979623499)) (node (lf 136904835916005) (lf 7010510426915794632724) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 95118293049477) (lf 102258473893899) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433647) (lf 1026915280154820652) (lf 1433647) (lf 1433647)) (node (lf 5436448841) (lf 1130493677161185312) (lf 5436448841) (lf 5436448841)) (node (lf 2023669) (lf 909828289865531414) (lf 2023669) (lf 2023669))) (node (node (lf 83417800140907063963435012) (lf 868363) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11585104749883086422042) (lf 981886979388637242) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 103972048137830297449857048) (lf 134704671424600) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2007229) (lf 7231979450987862016036) (lf 2007229) (lf 2007229))) (node (node (lf 1302559) (lf 125351037157400) (lf 1302559) (lf 1302559)) (node (lf 55531042086981) (lf 8486511192379956658252) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859683) (lf 7305604284502109274124) (lf 1859683) (lf 1859683)) (node (lf 3326251) (lf 1071964475802632260) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597587) (lf 3391845) (lf 1597587) (lf 1597587)) (node (lf 15436406946) (lf 981879282806980652) (lf 15436406946) (lf 15436406946)) (node (lf 44535388921869) (lf 1130494775330652172) (lf 44535388921869) (lf 44535388921869)) (node (lf 109412288167125515646877738) (lf 1044936278552674324) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 81605370723245044590002182) (lf 85769020735499) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 109956800512052) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229187940496) (lf 1130514568150859812) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 958565) (lf 8781695096670051434518) (lf 958565) (lf 958565))) (node (node (lf 1294487) (lf 864785690750451736) (lf 1294487) (lf 1294487)) (node (lf 4228341807) (lf 8265060184905422045248) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956933029675162) (lf 1130534361507938372) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3285391) (lf 936849888703545382) (lf 3285391) (lf 3285391))) (node (node (lf 12819095707) (lf 16643981336) (lf 12819095707) (lf 12819095707)) (node (lf 1026930679425286276) (lf 7114244180) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 107598678058756990325784612) (lf 7453250294686092181516) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3522875) (lf 7305793463174249873470) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221601413) (lf 3375473) (lf 13221601413) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 8043645201829859950636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323533) (lf 101165002874900) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 7674755343157132083220) (lf 1957999) (lf 1957999))) (node (node (lf 3288604689) (lf 136347495333899) (lf 3288604689) (lf 3288604689)) (node (lf 864788446912544912) (lf 7114227764) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232775721031) (lf 1130525563401519142) (lf 52232775721031) (lf 52232775721031)) (node (lf 1693419988264583256) (lf 8560027928508030550048) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 87421711769747) (lf 7113965592) (lf 87421711769747) (lf 87421711769747)) (node (lf 141300197744825) (lf 109956934828104) (lf 141300197744825) (lf 141300197744825)) (node (lf 12913148743045081579550) (lf 1103509466550960216) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3195157) (lf 8781650069469870669862) (lf 3195157) (lf 3195157))) (node (node (lf 106113677910173) (lf 1035913683047710748) (lf 106113677910173) (lf 106113677910173)) (node (lf 1646665) (lf 1008926169741606998) (lf 1646665) (lf 1646665)) (node (lf 61029808365639) (lf 6124994653782087483412) (lf 61029808365639) (lf 61029808365639)) (node (lf 3457353) (lf 8560262136579375169606) (lf 3457353) (lf 3457353)))) (node (node (node (lf 221195) (lf 3506553) (lf 221195) (lf 221195)) (node (lf 11068532859376786292772) (lf 94563772039212) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449731143) (lf 1130525562327777302) (lf 7449731143) (lf 7449731143)) (node (lf 1657385143260479536) (lf 7969732112650693017622) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1812127763) (lf 13690830859) (lf 1812127763) (lf 1812127763)) (node (lf 1387172460461588500) (lf 1117015860944044084) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 53332287348761) (lf 1130511270421233712) (lf 53332287348761) (lf 53332287348761)) (node (lf 1007707) (lf 7969903254934091546656) (lf 1007707) (lf 1007707))) (node (node (lf 10477894764999764770828) (lf 1117002666804314136) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 5033730115) (lf 126457259802696) (lf 5033730115) (lf 5033730115)) (node (lf 123710025212121) (lf 7969660049559096819724) (lf 123710025212121) (lf 123710025212121)) (node (lf 3277083) (lf 8781587024572645507120) (lf 3277083) (lf 3277083))) (node (node (lf 3422855203) (lf 109961632350236) (lf 3422855203) (lf 3422855203)) (node (lf 119311039013063) (lf 1008926170412744794) (lf 119311039013063) (lf 119311039013063)) (node (lf 1908841) (lf 7010483405318030360596) (lf 1908841) (lf 1908841)) (lf 3424597)))) (node (node (node (node (lf 548875) (lf 3211615) (lf 548875) (lf 548875)) (node (lf 125905692565667) (lf 119857237147676) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291179273090748661770) (lf 136354743648356) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108541542600) (lf 7969741118750436147220) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 6346382602072256233604) (lf 5637341195) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449485359) (lf 1116987273641803820) (lf 7449485359) (lf 7449485359)) (node (lf 114912858317001) (lf 1130507970812559392) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056439) (lf 1044936278686892054) (lf 2056439) (lf 2056439))) (node (node (lf 85771907383428) (lf 864776894657298456) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227824150620029098) (lf 12482953274) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16644833497) (lf 134705745166440) (lf 16644833497) (lf 16644833497)) (node (lf 9445858999802391134396) (lf 8560145024297365651492) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 6375612447) (lf 119853881704472) (lf 6375612447) (lf 6375612447)) (node (lf 97926681115941660810297348) (lf 1026932872340865100) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7181459523) (lf 6125039685380314759180) (lf 7181459523) (lf 7181459523)) (node (lf 3375413) (lf 1071965575314260038) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409392645) (lf 3539301) (lf 1409392645) (lf 1409392645)) (node (lf 7046750245) (lf 1116987273641361452) (lf 7046750245) (lf 7046750245)) (node (lf 59928551661581) (lf 1130507969470382092) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742797) (lf 7674701299961603538964) (lf 7315742797) (lf 7315742797))) (node (node (lf 1695889) (lf 864785690750451723) (lf 1695889) (lf 1695889)) (node (lf 16040583343) (lf 13422362676) (lf 16040583343) (lf 16040583343)) (node (lf 6107619411) (lf 1103509463061299236) (lf 6107619411) (lf 6107619411)) (node (lf 2007269) (lf 7305631313796454940698) (lf 2007269) (lf 2007269))) (node (node (lf 48930482233367) (lf 94563771711512) (lf 48930482233367) (lf 48930482233367)) (node (lf 864796144299262110) (lf 8265123235300205346880) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14832853197) (lf 1103509465343000646) (lf 14832853197) (lf 14832853197)) (node (lf 3178765) (lf 1071957877524906022) (lf 3178765) (lf 3178765))) (node (node (lf 14966841503) (lf 774704903586414620) (lf 14966841503) (lf 14966841503)) (node (lf 56630687899719) (lf 119853881704532) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307766132933) (lf 7010555458514021908492) (lf 130307766132933) (lf 130307766132933)) (node (lf 3506497) (lf 8560181067388035842110) (lf 3506497) (lf 3506497)))) (node (node (node (lf 188423) (lf 3482023) (lf 188423) (lf 188423)) (node (lf 102816082649251) (lf 7527172396562072010796) (lf 102816082649251) (lf 102816082649251)) (node (lf 8707854109071898132620) (lf 1130534358286712852) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13503516619794991923246) (lf 8191327227616722354196) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10805715085) (lf 102260219002891) (lf 10805715085) (lf 10805715085)) (node (lf 105564995944592) (lf 123151745466420) (lf 105564995944592) (lf 105564995944592)) (node (lf 47834326425623) (lf 138001058709546) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775325369) (lf 8560036935707285307424) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 120409073885339) (lf 102261695397912) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115557105825) (lf 109958277005384) (lf 106115557105825) (lf 106115557105825)) (node (lf 1008928926708908190) (lf 5682263784414951669772) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162391) (lf 7305766430581369323562) (lf 3162391) (lf 3162391))) (node (node (lf 123705863938193) (lf 7527109337371195686940) (lf 123705863938193) (lf 123705863938193)) (node (lf 48933703852103) (lf 1026943867054456918) (lf 48933703852103) (lf 48933703852103)) (node (lf 135805726957799) (lf 7305586274501646270484) (lf 135805726957799) (lf 135805726957799)) (node (lf 3260747) (lf 8781623070961850581072) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1269899) (lf 3375485) (lf 1269899) (lf 1269899)) (node (lf 97318390292645) (lf 11543412780) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966989007) (lf 1130493676758532122) (lf 14966989007) (lf 14966989007)) (node (lf 958547) (lf 7231871356900223533078) (lf 958547) (lf 958547))) (node (node (lf 14161191059) (lf 136347495596043) (lf 14161191059) (lf 14161191059)) (node (lf 1396180759832051734) (lf 15301640244) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 53332287332425) (lf 1130517867491098672) (lf 53332287332425) (lf 53332287332425)) (node (lf 1007725) (lf 7969741127546529169444) (lf 1007725) (lf 1007725))) (node (node (lf 1279039888305586188) (lf 1035940071326973976) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 13624713411) (lf 981896874993287244) (lf 13624713411) (lf 13624713411)) (node (lf 141302345490641) (lf 5682272791614206427148) (lf 141302345490641) (lf 141302345490641)) (node (lf 3490077) (lf 882809992917844030) (lf 3490077) (lf 3490077))) (node (node (lf 12013838499) (lf 112160655638556) (lf 12013838499) (lf 12013838499)) (node (lf 15638012103) (lf 126458467762266) (lf 15638012103) (lf 15638012103)) (node (lf 8121032807) (lf 6125057704176870785044) (lf 8121032807) (lf 8121032807)) (lf 3359063)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342687) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 123155772080156) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410416439491) (lf 137999850315814) (lf 120410416439491) (lf 120410416439491)) (node (lf 61030211084363) (lf 8781415872393642328084) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 7527046286980775231620) (lf 136347495104523) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228243495) (lf 102260353220660) (lf 4228243495) (lf 4228243495)) (node (lf 114912724066449) (lf 1130525562998865952) (lf 114912724066449) (lf 114912724066449)) (node (lf 2056419) (lf 7453367393773962166294) (lf 2056419) (lf 2056419))) (node (node (lf 1237015) (lf 85767678558232) (lf 1237015) (lf 1237015)) (node (lf 12953559227) (lf 123157785346106) (lf 12953559227) (lf 12953559227)) (node (lf 50033349713947) (lf 1130514569895690302) (lf 50033349713947) (lf 50033349713947)) (node (lf 141303889002688) (lf 8191327236412815376420) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 4228112407) (lf 123152416636952) (lf 4228112407) (lf 4228112407)) (node (lf 125907571876035) (lf 9150621000632472748108) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789603) (lf 7305631306099873546252) (lf 15369789603) (lf 15369789603)) (node (lf 3506485) (lf 1044949475108126800) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630683653) (lf 3457383) (lf 4630683653) (lf 4630683653)) (node (lf 162734700544036) (lf 7527109346167288709164) (lf 162734700544036) (lf 162734700544036)) (node (lf 12249124497688531337228) (lf 1130485979774369812) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 892973) (lf 7453367392674450538516) (lf 892973) (lf 892973))) (node (node (lf 1433759) (lf 981879286095626284) (lf 1433759) (lf 1433759)) (node (lf 401455) (lf 112157300195380) (lf 401455) (lf 401455)) (node (lf 14698569875) (lf 101166210785318) (lf 14698569875) (lf 14698569875)) (node (lf 7986798679) (lf 7674638252865355120666) (lf 7986798679) (lf 7986798679))) (node (node (lf 1261056276323049492) (lf 94565113888792) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 105565935485086) (lf 8486511185782886891584) (lf 105565935485086) (lf 105565935485086)) (node (lf 14832738461) (lf 1130522267282505802) (lf 14832738461) (lf 14832738461)) (node (lf 3326221) (lf 7969876236634862157862) (lf 3326221) (lf 3326221))) (node (node (lf 35736342732825) (lf 864776894657495068) (lf 35736342732825) (lf 35736342732825)) (node (lf 98531217821735768226848774) (lf 15033172052) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9003056068993060733092) (lf 909828289194442764) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227973) (lf 7674737355146901635140) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1179780) (lf 3424627) (lf 1179780) (lf 1179780)) (node (lf 837764100167843978) (lf 918828887755554860) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5436465227) (lf 1130494776001740822) (lf 5436465227) (lf 5436465227)) (node (lf 16040706222) (lf 6125012669280108625942) (lf 16040706222) (lf 16040706222))) (node (node (lf 1450129) (lf 12482723851) (lf 1450129) (lf 1450129)) (node (lf 3557187619) (lf 136347495612468) (lf 3557187619) (lf 3557187619)) (node (lf 103367511432038939215151126) (lf 1130514568553513002) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136904835801273) (lf 7969786161343779700768) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8043618172539944263818) (lf 1035933474257109016) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 7121298999747529801888) (lf 13422477384) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 53332690018385) (lf 6272559594774731063308) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293463) (lf 891813893100847152) (lf 3293463) (lf 3293463))) (node (node (lf 1008894837821505680) (lf 864776895999770652) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 57729796874309) (lf 15033172054) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608413863) (lf 6125012668180596998164) (lf 128108608413863) (lf 128108608413863)) (lf 3490125))) (node (node (node (lf 42334217805837) (lf 3473789) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 1035922479141011500) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 1130507970409906202) (lf 16040714443) (lf 16040714443)) (node (lf 974899) (lf 8560036930209727168534) (lf 974899) (lf 974899))) (node (node (lf 12013756563) (lf 125351037157387) (lf 12013756563) (lf 12013756563)) (node (lf 2031801) (lf 16643981364) (lf 2031801) (lf 2031801)) (node (lf 48933972287513) (lf 1130534360165761072) (lf 48933972287513) (lf 48933972287513)) (node (lf 2056413) (lf 7969759141945038684196) (lf 2056413) (lf 2056413))) (node (node (lf 88521223348365) (lf 119852807913496) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235342531) (lf 112157300260940) (lf 15235342531) (lf 15235342531)) (node (lf 123709622460577) (lf 6493929530858903093260) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244321) (lf 1044939579503476798) (lf 3244321) (lf 3244321))) (node (node (lf 15235080355) (lf 1026906483659014172) (lf 15235080355) (lf 15235080355)) (node (lf 14564270277) (lf 8486529217773582450784) (lf 14564270277) (lf 14564270277)) (node (lf 8121032805) (lf 7010501419716539875348) (lf 8121032805) (lf 8121032805)) (lf 3178841)))) (node (node (node (node (lf 1597573) (lf 3473761) (lf 1597573) (lf 1597573)) (node (lf 319523) (lf 837764092583641132) (lf 319523) (lf 319523)) (node (lf 981896882577490058) (lf 1130485979237498892) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 58830516477995) (lf 891813891221798932) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 647185) (lf 85767544340491) (lf 647185) (lf 647185)) (node (lf 11879702695) (lf 918839882200645684) (lf 11879702695) (lf 11879702695)) (node (lf 8265082710607389065360) (lf 1130500274499485732) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1859763) (lf 7969930271034297679894) (lf 1859763) (lf 1859763))) (node (node (lf 84023517438318590189256710) (lf 85769020735512) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953559197) (lf 12483117114) (lf 12953559197) (lf 12953559197)) (node (lf 122610245066907) (lf 1103512763341062206) (lf 122610245066907) (lf 122610245066907)) (node (lf 3219847) (lf 855785095410728998) (lf 3219847) (lf 3219847))) (node (node (lf 10805829783) (lf 125351439925272) (lf 10805829783) (lf 10805829783)) (node (lf 125907571875973) (lf 136353133035596) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731139264581) (lf 7969732107153134878732) (lf 57731139264581) (lf 57731139264581)) (node (lf 3359035) (lf 1071975470918910040) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1351813) (lf 3457387) (lf 1351813) (lf 1351813)) (node (lf 58826892337187) (lf 837764095804915756) (lf 58826892337187) (lf 58826892337187)) (node (lf 112713566560397) (lf 1130494775867523092) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676941) (lf 7674737328758622568468) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187857) (lf 105557411659787) (lf 1187857) (lf 1187857)) (node (lf 4362477613) (lf 119852807913524) (lf 4362477613) (lf 4362477613)) (node (lf 12544308436063486623812) (lf 1130507971215212582) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16645021926) (lf 8781587012478017601562) (lf 16645021926) (lf 16645021926))) (node (node (lf 85231410240267290920763402) (lf 5771788312) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 175926223028272) (lf 136352327729216) (lf 175926223028272) (lf 175926223028272)) (node (lf 12913153249393756520526) (lf 972891876976427088) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3260687) (lf 8560226090190170095654) (lf 3260687) (lf 3260687))) (node (node (lf 87045020344130017658339344) (lf 85767678754844) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1035941177416278210) (lf 15435874388) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 61029942616163) (lf 8560145011103226118156) (lf 61029942616163) (lf 61029942616163)) (node (lf 3211591) (lf 8560226106682844512324) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1638544) (lf 3375481) (lf 1638544) (lf 1638544)) (node (lf 26941055131661) (lf 8486421102795223040044) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 1130507970141470742) (lf 5302214727) (lf 5302214727)) (node (lf 7449944113) (lf 6272631657866327261206) (lf 7449944113) (lf 7449944113))) (node (node (lf 14027202705) (lf 13422362635) (lf 14027202705) (lf 14027202705)) (node (lf 12550824083) (lf 1117012562409111604) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882133) (lf 1130534359763107882) (lf 66526426882133) (lf 66526426882133)) (node (lf 9187586568371679461560) (lf 936849888300892192) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 18143888236565) (lf 109956934729752) (lf 18143888236565) (lf 18143888236565)) (node (lf 9445602264933327044768) (lf 9150611991234194735176) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1585320401457315920) (lf 7231790286609372577804) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522841) (lf 1071957878195994672) (lf 3522841) (lf 3522841))) (node (node (lf 1008911880453062800) (lf 8486367050803601473564) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 114912455614661) (lf 15435874390) (lf 114912455614661) (lf 114912455614661)) (node (lf 8781695141208057757862) (lf 7969687075554907602964) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3260753))) (node (node (node (lf 81000834017453136398098442) (lf 85771235328007) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8707655931444491223180) (lf 119858310889516) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125297862) (lf 1130517866014703642) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 811091) (lf 7305703369191469744150) (lf 811091) (lf 811091))) (node (node (lf 29139004497941) (lf 15033171979) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638576050203) (lf 109963645616186) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769369) (lf 138002266783818) (lf 66526963769369) (lf 66526963769369)) (node (lf 2105565) (lf 855785095276511268) (lf 2105565) (lf 2105565))) (node (node (lf 8117414157133615939732) (lf 7114227736) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 55531042021443) (lf 112157300277324) (lf 55531042021443) (lf 55531042021443)) (node (lf 9445746397716005191840) (lf 7674521151578461880332) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3457321) (lf 936856486981271620) (lf 3457321) (lf 3457321))) (node (node (lf 1351717) (lf 10469670940) (lf 1351717) (lf 1351717)) (node (lf 15638143177) (lf 126458870415456) (lf 15638143177) (lf 15638143177)) (node (lf 7047258185) (lf 7969732111551181389844) (lf 7047258185) (lf 7047258185)) (lf 3342681))))) (node (node (node (node (node (lf 548869) (lf 3490139) (lf 548869) (lf 548869)) (node (lf 6778429477) (lf 1116978477548617756) (lf 6778429477) (lf 6778429477)) (node (lf 58829979639883) (lf 126459138850916) (lf 58829979639883) (lf 58829979639883)) (node (lf 128108608659657) (lf 7231871355800711905300) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 112710479093893) (lf 105557411430411) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719403) (lf 9150611975841031946284) (lf 3288719403) (lf 3288719403)) (node (lf 6510223437) (lf 1130494776672829472) (lf 6510223437) (lf 6510223437)) (node (lf 2056437) (lf 936849887629803542) (lf 2056437) (lf 2056437))) (node (node (lf 83418980732527781374738436) (lf 1138794) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015911276699) (lf 102261695610938) (lf 105015911276699) (lf 105015911276699)) (node (lf 136904298930377) (lf 118759604838488) (lf 136904298930377) (lf 136904298930377)) (node (lf 1941725) (lf 7305766427282834440228) (lf 1941725) (lf 1941725))) (node (node (lf 2214846491) (lf 126450683002904) (lf 2214846491) (lf 2214846491)) (node (lf 55531042021381) (lf 1008918473831350348) (lf 55531042021381) (lf 55531042021381)) (node (lf 6913040483) (lf 7453178237092054122508) (lf 6913040483) (lf 6913040483)) (node (lf 3440941) (lf 936857586492899398) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597603) (lf 3424613) (lf 1597603) (lf 1597603)) (node (lf 15436464295) (lf 1008900880973856812) (lf 15436464295) (lf 15436464295)) (node (lf 42336231399437) (lf 1130496974353940492) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 1071957876316946452) (lf 1941613) (lf 1941613))) (node (node (lf 1187979) (lf 10469212171) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 981894675969933364) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 1130517866685792292) (lf 1728595) (lf 1728595)) (node (lf 958549) (lf 6125039693076896153626) (lf 958549) (lf 958549))) (node (node (lf 10604437650) (lf 900814488306286616) (lf 10604437650) (lf 10604437650)) (node (lf 11732417495893935505438) (lf 112163071557696) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 9224371956933029609626) (lf 1130514570432561222) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3350935) (lf 972878685722574886) (lf 3350935) (lf 3350935))) (node (node (lf 14966579355) (lf 774704901304713244) (lf 14966579355) (lf 14966579355)) (node (lf 1026932878448541828) (lf 136347495612500) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 107598678076771388835266596) (lf 7969759128750899150860) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309887) (lf 7674728344649111994430) (lf 3309887) (lf 3309887)))) (node (node (node (lf 11074183301) (lf 3408241) (lf 11074183301) (lf 11074183301)) (node (lf 90068884532267569981440010) (lf 8412580083304722071596) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707854109071898132676) (lf 138001058529300) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449960551) (lf 7969903248337021779988) (lf 7449960551) (lf 7449960551))) (node (node (lf 5436088337) (lf 425991) (lf 5436088337) (lf 5436088337)) (node (lf 105564995961004) (lf 136347495596084) (lf 105564995961004) (lf 105564995961004)) (node (lf 52232775720983) (lf 1130531060959739942) (lf 52232775720983) (lf 52232775720983)) (node (lf 1693419988130267224) (lf 6494001599448057430048) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 102815008792731) (lf 136347495333912) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691323553) (lf 1008916274136907848) (lf 106115691323553) (lf 106115691323553)) (node (lf 123160269373646) (lf 1130534363252768862) (lf 123160269373646) (lf 123160269373646)) (node (lf 3227925) (lf 828759099868315690) (lf 3227925) (lf 3227925))) (node (node (lf 123705863954589) (lf 85769020932124) (lf 123705863954589) (lf 123705863954589)) (node (lf 44535120453701) (lf 1026940568519524438) (lf 44535120453701) (lf 44535120453701)) (node (lf 65428391780423) (lf 6493929535256949604372) (lf 65428391780423) (lf 65428391780423)) (node (lf 3162443) (lf 8560289158177139441734) (lf 3162443) (lf 3162443)))) (node (node (node (lf 352267) (lf 3539321) (lf 352267) (lf 352267)) (node (lf 11068532859376786292748) (lf 981879282807242796) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7449862223) (lf 1130531059885998102) (lf 7449862223) (lf 7449862223)) (node (lf 1657385143260282928) (lf 8560027923010472411158) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 10134659219) (lf 5772050443) (lf 10134659219) (lf 10134659219)) (node (lf 4228276247) (lf 15033172020) (lf 4228276247) (lf 4228276247)) (node (lf 66526426882121) (lf 1130512369932877872) (lf 66526426882121) (lf 66526426882121)) (node (lf 1007675) (lf 8191327234213792120864) (lf 1007675) (lf 1007675))) (node (node (lf 10477894764999764770828) (lf 112155823800344) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 5033746499) (lf 13422641224) (lf 5033746499) (lf 5033746499)) (node (lf 123710025212113) (lf 8191020978444014092300) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326235) (lf 8191327243009885143088) (lf 3326235) (lf 3326235))) (node (node (lf 2886000675) (lf 918820091528314908) (lf 2886000675) (lf 2886000675)) (node (lf 14027399367) (lf 123159932829786) (lf 14027399367) (lf 14027399367)) (node (lf 7047274597) (lf 7305631310497920057364) (lf 7047274597) (lf 7047274597)) (lf 3473749)))) (node (node (node (node (lf 286739) (lf 3244383) (lf 286739) (lf 286739)) (node (lf 125905692565637) (lf 8412724189696705167388) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291233317385788735498) (lf 15435907174) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1117020816129425608) (lf 8560036929110215540756) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7526974222789667537028) (lf 5771558923) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3154468903) (lf 11543593004) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573325) (lf 1130512368859136032) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023651) (lf 1071957876451164182) (lf 2023651) (lf 2023651))) (node (node (lf 10470203538) (lf 900805692213133336) (lf 10470203538) (lf 10470203538)) (node (lf 9224227824150620029082) (lf 8265123232001670463546) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16644776136) (lf 138004682702958) (lf 16644776136) (lf 16644776136)) (node (lf 17249018081) (lf 7969885242734605287460) (lf 17249018081) (lf 17249018081))) (node (node (lf 2080595991) (lf 14630469656) (lf 2080595991) (lf 2080595991)) (node (lf 97926681115943859833552900) (lf 9150611993433217990732) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7181459491) (lf 6493974566855176880140) (lf 7181459491) (lf 7181459491)) (node (lf 3391797) (lf 936859785516154954) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483134469) (lf 3359079) (lf 2483134469) (lf 2483134469)) (node (lf 7046832167) (lf 11543150636) (lf 7046832167) (lf 7046832167)) (node (lf 12249124497688531386436) (lf 1130514566540247052) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315742765) (lf 7969849205141493235732) (lf 7315742765) (lf 7315742765))) (node (node (lf 1302667) (lf 94563637493771) (lf 1302667) (lf 1302667)) (node (lf 8781505959783715651750) (lf 112155823800372) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107586627) (lf 1130534359360454692) (lf 6107586627) (lf 6107586627)) (node (lf 8121147495) (lf 7969714100451206758426) (lf 8121147495) (lf 8121147495))) (node (node (lf 48930482233365) (lf 1008900880973791256) (lf 48930482233365) (lf 48930482233365)) (node (lf 105565935583406) (lf 981890278997311552) (lf 105565935583406) (lf 105565935583406)) (node (lf 14832853149) (lf 1130531063107223622) (lf 14832853149) (lf 14832853149)) (node (lf 3195149) (lf 7231979452087373643814) (lf 3195149) (lf 3195149))) (node (node (lf 8191210140627843104918) (lf 8043555121041219354652) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 98530627489893313900199942) (lf 14630469716) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108474179749) (lf 7969786150348663422988) (lf 128108474179749) (lf 128108474179749)) (node (lf 3547567) (lf 8560226103384309628990) (lf 3547567) (lf 3547567)))) (node (node (node (lf 319495) (lf 3506545) (lf 319495) (lf 319495)) (node (lf 6862972516324592599178) (lf 900814490588217388) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854107422429315212) (lf 1130488178931875862) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040902862) (lf 8560262109091584475156) (lf 16040902862) (lf 16040902862))) (node (node (lf 11879456909) (lf 981886982677020730) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 125351037157428) (lf 1466419) (lf 1466419)) (node (lf 65427317907527) (lf 1130507971483648042) (lf 65427317907527) (lf 65427317907527)) (node (lf 141303956185305) (lf 7231916398394055458848) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 120409073868947) (lf 12482723864) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115288670369) (lf 1008916274136924232) (lf 106115288670369) (lf 106115288670369)) (node (lf 123160269275294) (lf 5903624713299868942348) (lf 123160269275294) (lf 123160269275294)) (node (lf 3211543) (lf 7674701312056231444522) (lf 3211543) (lf 3211543))) (node (node (lf 123708011454621) (lf 8043618171436002656284) (lf 123708011454621) (lf 123708011454621)) (node (lf 57729796874311) (lf 1035951066443415638) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407277777095) (lf 7969669061156398088212) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342667) (lf 8560289163674697580624) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1400971) (lf 3391869) (lf 1400971) (lf 1400971)) (node (lf 97318390292621) (lf 981879282807259180) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730831) (lf 1130494776270176282) (lf 16040730831) (lf 16040730831)) (node (lf 1007735) (lf 7305658333195195957270) (lf 1007735) (lf 1007735))) (node (node (lf 10403111059) (lf 688139) (lf 10403111059) (lf 10403111059)) (node (lf 1396180759026647062) (lf 15435874356) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 66526963769429) (lf 972874284790382640) (lf 66526963769429) (lf 66526963769429)) (node (lf 208915397509228) (lf 6494019616045590200356) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 88521223397517) (lf 112157300195352) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161584323) (lf 1008918473160163404) (lf 14161584323) (lf 14161584323)) (node (lf 123710025113761) (lf 6051207673089068548108) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522845) (lf 891817192172601406) (lf 3522845) (lf 3522845))) (node (node (lf 15235063971) (lf 85767679016988) (lf 15235063971) (lf 15235063971)) (node (lf 119311039013061) (lf 1117012562409242714) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047274569) (lf 6272631656766815633428) (lf 7047274569) (lf 7047274569)) (lf 3408215)))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 1138821) (lf 1138821)) (node (lf 125355399856260) (lf 1035913683316555804) (lf 125355399856260) (lf 125355399856260)) (node (lf 8043708269824413548682) (lf 138001460928574) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 59930564976683) (lf 7969786154746709934100) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 139275) (lf 774704900767711243) (lf 139275) (lf 139275)) (node (lf 7449468967) (lf 1008908577555300404) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556881) (lf 1130534359092019232) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056403) (lf 7674728322658879438870) (lf 2056403) (lf 2056403))) (node (node (lf 47830836387863) (lf 1008892084880637976) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685107373) (lf 125356808634426) (lf 12685107373) (lf 12685107373)) (node (lf 12765696389844703002698) (lf 1130517868430622782) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3162371) (lf 8560262117887677497380) (lf 3162371) (lf 3162371))) (node (node (lf 6375596055) (lf 1117015860944044056) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311491) (lf 126457528238156) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007363) (lf 7969714092754625363980) (lf 15504007363) (lf 15504007363)) (node (lf 3522869) (lf 1071971072872398928) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630814725) (lf 3359083) (lf 4630814725) (lf 4630814725)) (node (lf 162734700625956) (lf 837764094328520748) (lf 162734700625956) (lf 162734700625956)) (node (lf 114912724082885) (lf 1130488178797658132) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315693645) (lf 7674728321559367811092) (lf 7315693645) (lf 7315693645))) (node (node (lf 1695903) (lf 94565113888779) (lf 1695903) (lf 1695903)) (node (lf 4362477615) (lf 1117004865827602484) (lf 4362477615) (lf 4362477615)) (node (lf 119860928987282) (lf 134702523793446) (lf 119860928987282) (lf 119860928987282)) (node (lf 974951) (lf 936849887898239002) (lf 974951) (lf 974951))) (node (node (lf 1269787) (lf 11543085080) (lf 1269787) (lf 1269787)) (node (lf 105015844126878) (lf 123158187999296) (lf 105015844126878) (lf 105015844126878)) (node (lf 1008927827197264028) (lf 1130525565817438282) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3162383) (lf 7969885243834116915238) (lf 3162383) (lf 3162383))) (node (node (lf 53328528777241) (lf 900805692213329948) (lf 53328528777241) (lf 53328528777241)) (node (lf 98531217821735768159698950) (lf 1117018059967332436) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9003074083391570215076) (lf 936849886958714892) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260741) (lf 7969885260326791331908) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13422952580) (lf 3473779) (lf 13422952580) (lf 13422952580)) (node (lf 837765199679471754) (lf 8043699245025388494892) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5436465223) (lf 1130496975025029142) (lf 5436465223) (lf 5436465223)) (node (lf 131407076245678) (lf 828747003898052630) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1712273) (lf 918839882200645639) (lf 1712273) (lf 1712273)) (node (lf 483379) (lf 704564) (lf 483379) (lf 483379)) (node (lf 1777753) (lf 1130517867088445482) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812360920) (lf 8560081971703559094304) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 8043618171440365453450) (lf 12885426200) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9445602264933595545776) (lf 9150593976835685220424) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 53332690018337) (lf 6493920523659648335884) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326231) (lf 936849889374634032) (lf 3326231) (lf 3326231))) (node (node (lf 1008911880453079196) (lf 864776896133988380) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 57730333745221) (lf 1035953265466703958) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407143297191) (lf 828747003763834900) (lf 131407143297191) (lf 131407143297191)) (lf 3178833))) (node (node (node (lf 80999653353768227677749252) (lf 3506557) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577741) (lf 11543429164) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972615) (lf 1130511268944838682) (lf 14966972615) (lf 14966972615)) (node (lf 1007715) (lf 6494019608349008805910) (lf 1007715) (lf 1007715))) (node (node (lf 14161240211) (lf 704523) (lf 14161240211) (lf 14161240211)) (node (lf 16644571321) (lf 8043645209526441345082) (lf 16644571321) (lf 16644571321)) (node (lf 66526426865689) (lf 138001461477438) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056381) (lf 828759099465662500) (lf 2056381) (lf 2056381))) (node (node (lf 121506840682645) (lf 123151745450008) (lf 121506840682645) (lf 121506840682645)) (node (lf 14161633475) (lf 13690896460) (lf 14161633475) (lf 14161633475)) (node (lf 141302345375905) (lf 828744804203675660) (lf 141302345375905) (lf 141302345375905)) (node (lf 3277089) (lf 1071961177267748926) (lf 3277089) (lf 3277089))) (node (node (lf 12013887651) (lf 1035913683047972892) (lf 12013887651) (lf 12013887651)) (node (lf 15638012101) (lf 1026943867457142880) (lf 15638012101) (lf 15638012101)) (node (lf 7047258185) (lf 7231862348601457147924) (lf 7047258185) (lf 7047258185)) (lf 3211609)))) (node (node (node (node (lf 1204363) (lf 3490145) (lf 1204363) (lf 1204363)) (node (lf 843815) (lf 918828887084269612) (lf 843815) (lf 843815)) (node (lf 981897982089117834) (lf 1130488178260787212) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 109412288176133265261609034) (lf 909828289731313684) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 385031) (lf 85767678558219) (lf 385031) (lf 385031)) (node (lf 12819243183) (lf 981890277923356724) (lf 12819243183) (lf 12819243183)) (node (lf 941365585509941392) (lf 134702523777060) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1728691) (lf 8560226081394077073430) (lf 1728691) (lf 1728691))) (node (node (lf 10604437650) (lf 1116978477548142616) (lf 10604437650) (lf 10604437650)) (node (lf 12684992669) (lf 136351925076026) (lf 12684992669) (lf 12684992669)) (node (lf 122610245001371) (lf 1130534361105285182) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227907) (lf 882806693175001126) (lf 3227907) (lf 3227907))) (node (node (lf 12819112095) (lf 15301640216) (lf 12819112095) (lf 12819112095)) (node (lf 125907840311429) (lf 123151745466452) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731139018789) (lf 828753600296828940) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440955) (lf 1044957171689521246) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1613957) (lf 3211631) (lf 1613957) (lf 1613957)) (node (lf 58827831877675) (lf 102266124582956) (lf 58827831877675) (lf 58827831877675)) (node (lf 121509793849485) (lf 1130496974890811412) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906676909) (lf 7969885233938512265236) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214731789) (lf 5637570571) (lf 2214731789) (lf 2214731789)) (node (lf 532529) (lf 123151745450036) (lf 532529) (lf 532529)) (node (lf 12544308436063486623764) (lf 1130512369261789222) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2039929) (lf 6125057710773940551712) (lf 2039929) (lf 2039929))) (node (node (lf 85232590831888008332066826) (lf 119852807651352) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926222913568) (lf 918844280784126024) (lf 175926222913568) (lf 175926222913568)) (node (lf 105784551419033653416149022) (lf 1130525566220091472) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293455) (lf 8191327237512327004198) (lf 3293455) (lf 3293455))) (node (node (lf 87046200935750735069642768) (lf 981870486713958428) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 126457260597442) (lf 136347495776340) (lf 126457260597442) (lf 126457260597442)) (node (lf 61029942616135) (lf 8191264172823892541452) (lf 61029942616135) (lf 61029942616135)) (node (lf 3227975) (lf 8560262135479863541828) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13422952580) (lf 3408249) (lf 13422952580) (lf 13422952580)) (node (lf 24741897609229) (lf 918828889097732140) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 1130512368188047382) (lf 6375989323) (lf 6375989323)) (node (lf 7449747505) (lf 6493992586751244533782) (lf 7449747505) (lf 7449747505))) (node (node (lf 1204243) (lf 112155958018059) (lf 1204243) (lf 1204243)) (node (lf 1387172460461703204) (lf 14630469684) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 48934106603545) (lf 134702523875376) (lf 48934106603545) (lf 48934106603545)) (node (lf 9445854496202495295672) (lf 972878685319921696) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 18143888236557) (lf 1008916274136809496) (lf 18143888236557) (lf 18143888236557)) (node (lf 9445602263833815416992) (lf 125357748158536) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1585320401457315872) (lf 7305577262904345001996) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162395) (lf 7231979457584931782704) (lf 3162395) (lf 3162395))) (node (node (lf 1335331) (lf 864776897476165660) (lf 1335331) (lf 1335331)) (node (lf 119310502125765) (lf 136347495776342) (lf 119310502125765) (lf 119310502125765)) (node (lf 9076843046387410583718) (lf 6051252713483388846100) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3342673))) (node (node (node (lf 81000834017453136196747268) (lf 85763786211335) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8707709976289488486540) (lf 8412724198492798189612) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 1130525562596212762) (lf 1712209) (lf 1712209)) (node (lf 811059) (lf 7674638250666331865110) (lf 811059) (lf 811059))) (node (node (lf 46731190542357) (lf 15033524320) (lf 46731190542357) (lf 46731190542357)) (node (lf 32439015923739) (lf 918836584202731578) (lf 32439015923739) (lf 32439015923739)) (node (lf 103971162662587912732344344) (lf 134704134553680) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2105533) (lf 936849888569327652) (lf 2105533) (lf 2105533))) (node (node (lf 8117414157133615939724) (lf 136347495596056) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 46734412161093) (lf 13690912844) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445746397716005126304) (lf 6125012663782550487052) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3522857) (lf 972885284000301124) (lf 3522857) (lf 3522857))) (node (node (lf 29140078338083) (lf 981870486714236956) (lf 29140078338083) (lf 29140078338083)) (node (lf 8560262142083443769540) (lf 15033253984) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8121032777) (lf 8191093040436098662420) (lf 8121032777) (lf 8121032777)) (lf 3359067))))))
set_option maxRecDepth 524288 in
private def p29234 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cb2866c06b00720232865c05721931bdc37a90c7807200ec0c0508d88d24232862c46108ca349a393c7c3014a1c9c3a050c38e760292860c65f19ad42fe05283b10e7642f642d87bea177013c0288cbea11b01ac374908ca1730d9c26883b6a16f1ba42a850b58dd211842328ce9172a339a3e6c06d0f9942ce01e9018a16300ec02a50af80e242b623480baa1573494110475190b61d42854c75110b61cea853c65f18f94296032806718e1421e0358175210d1d36434874ca1370aa411050918152349600d80548ecb21043b24c4d8dd607c412b4a6f840e2f3238ec6eb06820cba10cc21920fe422a38cc16f0e41086610c80af212108666198219213e425464b80bf053e018c37b86f30e3233741408a6f212206b40d481a51a8e31a4641815f0e3a04a4626471d809a4214692871d014a0a3c1108cc8a123086484f829f0dd64242626cc4d008e4132537c219213e0a7c3758a6f212342441994a6f9866086484f9095192e008c5378c8302be1c6466e86f70de60a040f48cc9051e013c01380bf1a4a018c37480b7035a06a420f8d4718d234ec84280e50a26426a851c86b0ec11c666198219213e425464b80bf1a4a0a7c03182590dd61ba41368257195e008c013802f14de320c0af80770e5a1c643af90a3066602dc0d681a9083e351c6348d3b01ca144c09f50a38432424484fc6f70de61bac13f828300de0a9484f50a18506427e0f58256a13b11cc2a847bb90d21eea84dc13f014a42663b0909790d61ce284ac19f0dd60a7c1a383328433086468750898ee206fa38ec0e5009a1c72392c0c5037a029439287708e431bac374824180da055210cc6eb0482086467a8341066602a41624219a112337410c825b195e09748478c328e3b1cdc39c873b0e321c7439087710ec21d440df813f0a760472847c0432103032c02a4a6f834a41aa45ac0e7023d22ce3b9874590d61d1210cc2190dd6090419b4219a11e0862120d08105520a7c6648cf50456084c65742198dd222d445982192112337405481ad035206940cf8d4718d2320c07282411a762e5469884d114dd424e43d8850a11f1ba40d681a9034a351c6348c830a2634ec5ca908f1a6142461a08d0ea11f134453b50898dd601bc844508d8876106a818c0712061422e01c8054907321c441c47cd8dd61ba43e65089854a094a10ccd25192e422468742138426006c10c50898dd60d0c1974d25830a1bac37481870312320c63489af80da1f3607781588e4b21a439b42419906325c844908500ca1bdc37a86eb0dd2144c53c8a39048226bc09f817f02fa1d843b2804101221c7439284210e721f3420580a506ca031c69284431a8542260ad815d02be3134619908780820232842c6e908c6117c841cd31172a34ea840d07f20ee015283fc6eb20fb02a40558336a0f70aa483cc1e90441212e33287298e52212a83bc6f30d2a1a1c01e803f0b6d41d600e8027042141ce01f900090db21b4377506b8dd61ba4198c06d02b10cbe19880b5065d416e835879c83eb07cc0fa86a090cb0c7429a905a8e57046410f8e728d8b12fc3f486c50e562192838c08308a141be42f878f90e21e3a836c0b90a9d1586377856120da21ba0f7c1ef00511e6643d8798a0db21c440c506b90f61e3281ac2e10f231bbc81a8790a0d31a8c362485590aa1a0a3ffc76b0fcb218c3f247698ffe21ec3b4475b8e561d6a833c87b0ffd21763ff887b10b941960e78582a0c71f843f6c87b0fd94186375830f06220b6c128505f8ed641764318790a0b7072c041817ea0b31ae4272811909a93fde34a86891fed415e152824e89630a8c12844a5895612c41c480150f6221a438b449b893602b425250558d4e136c25484bca0a707b40f59048a0a30c3c824806f03d60a94128504f88ee409a826c0d500a9412e1fe805a9fff0dc47ff4b9580e211c41b8841e97172e2c2f385f517292e2e5c785ed17151b7e38786de86271bac18b8312a0931bac189504786361c32822c0ad016e0752821c0d300ad410600380030002115c1e684c9075e047481fc7c10ea721043a9503d8356049a81dc0b3005140e631886a50b5240de3778827206b218c43941ef83da07bc350503388e20eea818c473083d40be36b86bb078540b606d902b87f2015a814c0d3033a074a720c47b017537467268dd109923902813c1a10a91409638886dea0471aec36e502181a606740ea501f81a6015280ec0d307ea015a405c8691015406e073810c83bb14c422841d783ba02a40eb501987f6016280bc5070dbd405635586dea02715bc808c46d0945403e3758b1ca01b035402c500b87ee0162804c0d9069e0b2a803c2a10cad3ffe0388471082d15de2bb85730e1915b62b685670e19152e038836d1ffd151e2a580b70a8d3fee2358ffaa00b06842b7846d0a99400e23583e70779400606b83f100ad3ffe21b8469082d3ff623583e707753fee1f384a29ff314d418f870c9fef0c747fac5350e19145e37284050c5a145c7f9c6ef0ffe3fc643d886c9fdf0a9c1294fed8d461b0c2d18feb90be209643888249fd309947f3c6ef0f12213443a4fe58c8214c43864fe38dca101428d4fe18922126405d4fdf855608827eec6a30d661b127edc635057a19a2114c1f1054608a27ecc6e50a7612b428b4fd78c6610ba7eac2bd0c6a0992360c6a30d81) (ReplayFast.packedGroup 6 0x2c6268fc29b2265086610c8d1ea2fb14ec586517b8cbe332a50dca1b0c8e28628bcc0ad05952c6e69d86950d1a1bac2f18d2716352c5669986f50de21bac2bf8c910ab22c528bbc25d146145d6375806f054e095c01386e908ea107a8b9c46f22e30a9c32a47418e8202928b7cc650a263182841cd470a26420a8b6c85b0e3d420e3749082a2d71ba46898d19172a144c68a50eda1da144c66d5169815202d416450fd828a43f4641440f8c36103a8b3c6e90a262832204d15b1a32067c64a401385220bf400880130286102412342eb84b628fa173c2eb05ce3fc2862d0c51a62117469d51659a3206ac62e51638e6e0292518c33b05fa28c28b0d1490516333a267c4cf052e0a6465e44cf99920a5468f44cb899e132c7f8515f8dd233542898beca2bb31a437486950d1a1bac1238b190f02178c4358b950e72318423080a4a2b706840d68c8c90a721c44298682a2b30f9425151578dd21bac1918b12a2ab1ba45985153869e32ea8a8c36b0745453e05b914d816a1952885c0b5015e1bac0ef81e72215452e66e9129195d23ce37a86f100ce018c0348c89184e3354876908d09a215fc66b855911e54526148828719c5451e2eb8658a10b119c8425145816a0b2a8a1c45f0149316667182e918b145063a88762a27f441c57c5097802a029484b871a8e7f1cfc121878390261e0a073c0e7207944f689e8c82a25307ac894513d85fa337289dc0e7226d1ed642d87b4a27307ac13f5137833a04823e1c7a90f8544d61a082caa26701ac375826f04a544c61508654a19f433c052512f83d60842896c7390149426617e80a5213204f2895cccb05fa338a201c06f080544a6375806f04da095228cc4ad0a761462892c53b17f5313605a8c4ca23f019c121511da23e0292888d06b01d2060a86cc6f70de61bac1418281190b0a6c12b44038dd6100a626c0a9059530de06c82ca938f1f7c3d48734923b0dac1dd4047808e0442483c29d059520fe03580cf04ea4362201c1f10546095a192c303128a2b1407f89c686070c0c07e810113f10c0e4be81031239051637b840303621bd488e814502fa286c8928c36828b0c0c201911d028a403a0aac5530a8d05163e6806d0de21bdc8839109064206c41ad86e9064a24144838155016a02dc0d38c65028a31541138c4d222a08842dd8c5718a6009c0ef8af30406107c1228c610f02117c32a886b107e31a20a2c7cd120e055405480b500da1bc437b910722120c840d8835b0dea1ba4375821f181e05140ab8183222200e464251118de21bdc8839109064206c41ad8c3584ea0b220a2c0a90f9a30d40368019028a321450d8163183a09d404641558f9a241c03686f10dee441c884832103620d6c37a86e90dd60554835818300460064067912718aa087c6079111190b314c5798207045a302c633860700b1241e37886f7220e442419081b106b60ba4483906b00463214893c29d0441444e36190f58dde217c438886e920f0ba403681b10dee1bd437486eb016a241c0c18a1b02ae008c1108c3d02c63092483c1a7016e02a405a82e90f9a01b437486eb120e286c0ab80230442449461e490785d2241c642cc3d0252268a483c6f10dee441c884832103620d6c113911515e6241c547820321ea268a483c6a9222a0ba416b82b10116241c60582070bf20b7c119877d8f2621343be490797361a1c34a86f30b66181c2ea8b67093e12145f08d3f09a234a2201d11d0606403c883910906421bdc37a86e90de21bac1928bf1120e2414889835b18d61f3462882e9190e0a741138c4d222a08842dd8c89190a008c01381df15e6080c0ab8159151e09140c180b701161e0420f8655173621ac6488c97080620fe41f864ca2270c0c483910722121ba437591270336444c835512793462f848938119033a313a893c9a3024a2f8408c8c4ea24b2bcc0818bc0a247006401c818302ad4486074911b20d5447e420873ca23b0c0c883910906421bdc378803b00aa0354069835aa23702a4858511981ce048a88bc2a121fd1b1635184ab09ee1b1288ac29d20f10c0e181900ea22301b437486eb02b2055437b86f50046006407491110421444e0aa801903960152888c2750305200643888008f3b006402a430385ae2bcc35486e106061e7443d878d15e6268c1708101178121864318860a21f1cfc0525095a12a427a3f1c8710fc5443635482d305c1442e12b8ccea20f0ce4883900ea2131bac57c910786462cea882c2d305bd440e68a84611a3d440603686eb04aa094c01180b520d51c660cd87188f9b068c3e65087819a421a87fc46f0ca943f6638861b18f543ee23d8654a1f311bc05d50f7834a0cda61cc0cb2199306e61c90f71836057460f50f782c6057c61b4c39987231ac0b08c20a1eb30ec0948c52a1e701540568654823f06a408f50eb8686034c0e95093a1d6424c613504b807a412a878c0b701720cda877c6e9172a34cc06b83e700b943b63748cd5172a334a875c26104ba326a874c65f1925439e1158c84a1cb06a409250e38cbe330a870c01b2101437e06480a4a1bb21ec3ce506f8d520b7c83786c2a1b7154466d509384b6308a693ccc10b92349a397c86b0e5d3fc634186ef1fe22142411c5a30d06424c41150d98086023286bc86b0f01435623b90b6a1a7061c0af90d1814a01e4867c73710d2)) (q (ReplayFast.packedGroup 6 0x2bc3758c6913da06848e08bf3047244a4129825704b2077c62f8cbf18aa321c8d38c9906ce03940af802f017e0054627807698bf0ba46299077045a319a5f9c68d0d2a178c375907717e632fc6588cc705fa186c8c149ed824e02dc89880a9016a02bc375919322d604ea470c68d024e02dc89886950bc623846608d3b1a4e318469986f50de206740d58c910afe34dc2ac8bfc91c3049c05b91310d1a1a542f18c6911c206844f680731a3e47045f99197234d2fce174913305fa315a4f6c68d0d2a178c37b86f50de611340bf91c118be330c6128c87084a057c4f648e18d1a31a409380b722621a542f190bb00ca02d405786eb232606bc09d91291a3e094c12b88e104b2077c0728bf31956144c62f915322a931a609380b7226202d405786eb0356464c09d82fb98d2095a09dd15f19b5049e09d8c6f18ea049c467413ba2da1bac09d806f0536095c17d821901aa02ec69c83ab22ba46d432d8d1a9a7304ec11c82fb234644a4650802f197a013c8b691030432345403284cf0dd601bc14d825703be344c1b385c9024e3174072818f002a1c6c43587390f7a029485c80c3017e468468c42fba2da1bac09d806f0536095c68f82fb21aa34c4093915d233634e469d865b1a65466e47091bf05d2330c32d8cc6a2bb035400d914b87da0162698c0dd08d602ea634c0d51a490bee8b684cf027601bc14d812705f6463c8e18d1f00de44a414d86eb04a6096412b80650d1a1a542f190c52176077c11c8bf318be469c6618c99084a030c0178cbb21a646946434c5f8de61bd422682e918c6307462f84250b922e5a5f9c06518d2350c8cd914b1a6203948ae42fb824e470c375813b00de0a6c12b916d01aa1a3434a85e3017611f483b812700361a1c37486e10de2476402c848d07f246c436b82fb17e22fb45e58b8117e62ebc357858b0c5a1a8c2548ff0a31f03748c0c46d0175049e375813b00de0a6c0938256a2db04ec89880ad0dd601bc14d916b9a4a095a655cd3f1a5632ac618915d86ce00bc21280c300f6433e00a8c4fa2da1cc2470c6f30dea1134374916f18c63074465c4251701049e01181268333433c03d413b8d2a1a3437588cb033243f40c891af1a2a32f4667821921aa186c2f18d1317d6172409d8b188333238463a918f033123868c791ae91971ba409288cb21fa2384627915d1a2a086406a861b19ee46948c0855114170eac374916b23aa0f9c02c803b0072432460d8a0aa30311dc8c051a581aa0d3c8e881d2a2bb470c17e86e90dd645748d28b11238a186c8df51a58dd215448ec515d88ee455e8ec8b12989f238446590fd0d1a1a5437585e3189e345465e8d13043203542e4861b23a62faa627c1252386238446590fd024a455c8529193216e11b417e8c4f0d1a1a542f186eb2266332430d910719760d3c57c51338dd60ba462f8c69238a44ca627c2fd189e445e8cb8cc8989f42ec0f382e918be31446318c69238a1724063915c91c304948eb48d380720162465c125119631d463788cf85d2313a465c12523ae46941d5847921aa445c15086f50dd21bcc06a80bb00d611344658d1522d6345c4708c2c91971ba437582fd119e234c465916f080a476a8d2d1170542429485d9131231e114c8ee8d15197a344c68c8c5d1a2e0d9c268851319ee087c1db91a52012436a8eed18f05fa46c48b791d923b70ba466051d98a2645bc1748cc4a3af46ec66751d59a32323437a86e90de215fc68b855917c9474e58c8139142e47468648054a3270bf437591931a8e46ce2898b12a30346041d5846b2366345469b82fd162946ce37886f50afe46cc68c91971a8d46ce374851323662c4c64682190ab2186c5f25181a302345417e8b1aa303474468c8d4705fa186c8c051d18a262c4c5f5861b043141de1fd860d20ee01628e7c121237b006480f50db9a2e031c64645458dd21cf4420881121b6335466e846118e21ba4289915f0a8215144c7855309ca408466c83eb2195457e34a868d19a6178c8de915e80bf00fc02f51cd807242028abd15705220a3c65e5157a2ae333a685ccfd0a26342a8e5c2a105951d264208748a393114c22e91471a25471e19d81bca38b4714634516199d2332c30d8cf4a29345248b08ccaa38b186c62b51c398c233028e0cc69237f0ba466451bd99ba172465851bb99620ba462b5157852a32c2632c023224d31861748c60833306540cc8c650f9a31fa5f5ccbd04321ba434a868d0bc6344c2e48beaa2ab455c8aa51b98676455285ad0b519e946de210849ea2f745ec66e51b3a3662c4c8dacd1708d6344a589c6e90dd60bf458951b399ae11ac66948e1884a2382207c367081d46c637486eb162546be0c881931a3146b606e91a8a357057c8b347c990d61f228d4c06f053602ea20dc0710835469e6588d1f184946963de87bf10d6216c3e4873b08160294212828f234730b468f8ccea1530294854811ca3431ba468b90051919467e374841f80e2107a8cec29d017545fe6998d430c3645fa8cdccdd1a3e30ca8bfc3ab0d2a1a34375917f1985451e1559146a33302b405c82c8a32f0bf48cac6eb2327186c58e5191855619528c7c47b226145ee8bd8cd6a31b02e42a8518b88da15428c4c28b052a32ca8c3c6e9230b11ec2a851838b7e2c628c0ccc51a8e1a5434686eb1a5645fe2f191338b92) (ReplayFast.packedGroup 6 0x22ae08a81270de21bdc1ad8b1b0dea1bcc375827f02fe2e2c4558b150dd2462c08a81270de21bdc1ad8b1b0dea05fc5c58b150dd215440f3804f05fa46240c8806508ee2fcc4358739099e30768bf8d2897e70bf40328781232e090c12e8c3297173224613833b163b057c4f04b1b8dd645848958b1c824f1bcc37b8115024e01bc15386eb04a6095c0f590e1050528fe1158ca493bf1bd437486f1191633cc0658513017611bc2bf89ed19d9049e8a78126828304548dd8407160a0502470c3e700b122ae64391771849049e08a812719aa0bf42ba840919aa33a437b86f30dd609fc617825d147d15d666a82fd19d21bdc378835b19220cec3758afa824f0454374812713be40142ba8b050812101a39fc6e9200a04948ec440785fa04548c4819100ca1bdc37486f30dd609fc470825d018228e44558a3d0a26101c66280a503ce1cfa582c2fd0dd2401437b86f30dd633cc28988cb04f6327451c825f185200e48439001205a31046728cf109762c122bac6e9200a46240c88ccb1962336c027845f0a261024374900519b6036c0328c270182029439e884110222c6c0ea85530aea14fc66c84c7098a315c6698121004a3ff258dd0c9203d277e093846f0dd2154458a49d9832201943748ccb184e32240af80c1067607044ef89d90eee101c88e4b198e7a029258ac6f10dee04541ad91cd14352c066798a358a26455250dc6f70dea1bcc375827f02fe286c17e8a351602144c64a917718612c0637486eb15ee28e419d825d184128d637486eb191630a4679815f0a26273a50dc6e91996309c6448cdb02be0cec28989d8824f04540938cb105fa286c2048cb31962330c37b86f50de61bac13f844d184a109412e8a349437049c65882fd022a32cc37b86e90de21bac1ad8c8706762bdc28991851989049e08a8127230e282250bc45521bd28260a084098072407a0a0c6f70dea1ba437986eb04fe11340a082fd11c210246768d3f04ba144c51c48e18dee1bcc13f86e90dd630a461885131472424c465c03d203d102637486eb084a28d4580825d0a2633ca0a0c6e9184e336c66b85131195049e08a91890dee1ba4378835b024e4614065804f0322019417d82fd03ce233c39c886b0ec21e041218259219a10240ad8141027a03948b748cf899e33b46498d3f018a450a267c455014a03240638c8a8813032c37b86f5219a22d40be42fb8de21bd42bf86e91996322466d8cd7067606be28985591659049e37886f7022a0d6c37a86e90de611340bf91850dee1bcc13f86f50dd21bc4375857f024e0bf44708513139e2c045878af7147201d40dc8c20824f1bc437a857f1996309c6448cdb19ae109419d8559164904563758127015e02d40c2811518ea31ec6378069009e0a548a790fd190644a468f825304ae11846368c1f04b2006c01781af033202fc635819d119d06be213842518ee400463e4115824e02d405786eb022a0bec65e81af199e44a412b8ca122ba08b468d41af85f62c648818219099e049c65e910b1a2a04540c280a90c3610240d7915b14120f9c469804f00ca30b405f80a50e7221ac3c08059048a00f412f8ca09413049c17d8115197a345458c82190c36102434681af22b6068488184cf2216013c0328185016e02a405786f50d2a1bcc86d80a50e7221ac3c0824504b2282401c80912296111c2ed8a0b86d60f8c1de4a099a2e345437b86f50de630b4226817f084a057c4f541af835e33dc1a782f0881302a40ce81ab14150bee2048cc118c2102408a8127016a02bc375819d0356282417e82fb19a9282669b8b1508fe43ba204cb19022a049c05a80af0d2a1a34375840904ae009c5f986eb024e02d4057840904ae009c011801b0dea2c6c0d08d1f22521a3458c8115016e1a1c34a86f10de611348ae85db0b660ef41f586d714121bdc37a817f1436043460d4a099a8630cc6a48425171510260938b1b0342282458c8115015210241f388d3142d2fae30d913e942f1bdc37a86eb02fe46ec17e91c10c36274c88d8c1a8813068450b840896371a345048b19022a049c05a80af0d2a1bac58d8d1f04ae009c5f58bf3a2ba176c8014beba2ba466a58dd1572375282658c81150756049c05480b5015e1bac0ce81ab14120f9c8658beb003600e412b8b1a97d702a402c4b1b96360bf458986eb0a26420c64a8c310c36057c4e94b1b984e32248d58cda9413049c0d5819d163204541d580b5015e1bac17d919314112c668a78126942f02a484544098dee1bd437986eb089a05fc8dd82fd142e0ba46618c870812309250bc6eb18a2318c2048c1c94131bc437a857f0dd2335c64490ed19b627b62ac8be691c31bac6188c951a7e10260af8425139904560328127030a02dc85d9131218a133c4708d15197a0864689910b06ce172408a8c5d01ca27b430d8ccf234644a4650802f002a1c6c43587390f7a029485c80bf081127b63468cbd016e44c410c8d130b921a542f186f70dea1bac5f58b190a2604e468c8a170342446c0be4115997a02dc89882191a26172434686950bc61bdc37a86e9022a06748b28c8d0a262fac30d8ccf2346347c0af817f1411238609388e11982318405b91311a76349c34686950bc61bdc37a86e9033a2c6c5f682fd0272335450c8d1f02fd23864708127016e44c434686950bc642ec03280a9016a))) (q (q (ReplayFast.packedGroup 6 0x305c37886f50dd21b843758d17232211ec2bf8d190a2615648ea8b0f0a7e185c30e82ff0995004e37886f702720d6c08a84030dd6004c6748c9119aa0cec2674013822a04e437886f706b6004c17d805705fa079c0aa806b05fa079c06b84030dee1a1c37486950de6400402c83fb0b6208542ba827b0122124c2a3457583d2085a10ac2fd0aea403c8b0861b0676325a0aac6f708061bcc13f82fd01ae1a1c34a900100b20fec2d88155232a1bdc379827f0dd633d464b9093146105560f4821480af035c37886f706b6100c8a48ccb19ba322419d805707ce234c64486f70dea05fc58e8c2680af100c6658c890676186466d80c508c2064485286e919a60144052873710d21dc40aa806b00ae151a0aacccb1912014419d861919b61bdc37a86e902fe05544ec46198dd2144c59842fb822a04e437886f706b6100c009917b05fa079c17d80550dd2151605480ad0aa10bee17d91b305fa33cc64a833b0ae9004e08a82ab21fe004a0f3c6f50dd21bcc375803b0072432401f8c1b089e273c4e984051399004e08a813b055604e437886f706b606442019149214a464405980ad016e11ec50d82fb03ce277c01c88cf0e721cec435885b0ec21e043df80130ca2100c09d81e70b7617442a283c500b115162a283b11a521984697454588ba11546944407807e015209cc1390229079e37886f50afe1bac0288cd31a5634a464782fd0ab2234209dc479228d04e637b911501aa0a7420186f30592049e8458280822b04e4093811518de31cc465822b18d904e60938c6f022a31cc09c813b03ce320c8538c7285cf01bc7f74139822a049c63a86f10dee0d6c6378c7318d60cec09c81e781ae08ac1178c6d2166320209ccc7f18d631ec0a286f50dd21bc43798c7d0afe15645968405164a47342264127822a049c09c8cbd19c6232c1158ca08273049c08a8d1500ca32340c381392206101c6718c8d018a32f40278289014a1ce4435878104320abc06b83fb03ce0164667801705cd079e14481e70c36091412d825d1942423c61644078432338c175c65d1a350b9e06b86f70de61bac1fd90b300b2006c01c828304a90abe10c8ce30cbe345a09cccbd027604e2129c2a70cb1050601e8058827711ec8a690b682731bc437b835b1a32144c09c917319c60afc66780d719c61bdc37486f30dd62bdc597823f148a09ec11790b31a3504e66468d190a261bc437a86e91a2e15fc4f64127822a049c09c8141027506be37582fd17d505060a081ae848714547f841af835e1ba48028b1b21c61ba480288cb171506be0d78cf4827704e408a813b0282232c121413b82720504093813b04a60abc66d82fd0c36441c2ba42af827628d2129ca351a8d04ee09c81150276330467488cb147d090e6528ce90dee1bcc3758cd504f60bf4175413b822a04e409d840900de1bdc37986eb048e02ac46582831a4a09520d7c8cb11c1050603786eb01a6232c02a801b0072436412a413b822a04e40a0813b1962282439f8b128283045437b81390de602a40ce81c50282232c13d90cc827704540938139035e090c2308253019a01ac0938115055e1ba437580bb02760bf430d8a090e7e2c4209dc13b08d62822129c04f022a04e40d78127231206440328141080e309c09d80c101a6282423585450149090e37b86e90de61bac66e913d1a8e232c289827b195e096c51c41af99962c145044139824e04548c486f70de20d6c12181af198233a4648804f0676031409c8d37035631820d7c243016a02bc37886f7022a0d6c09386eb035e06ac4558253048e09c41738c8721ce322a173d1550a2a1b844f0833b2212238430c8615142e30541738c54942f08ac1748c5291c3238466449e198b232ca455c6f10dee0d6c58d88ab190e0ba462848ab867644248e291bf0c360ba465841af8de21bdc08a835b162a06bc58045758dd21bac57b8af90a26186c6a342438de21bdc08a835b024e46243748243198233a469d8c91009e0cec0628575027234dc5f98c910dee1bd4617817f163904e6648819100ca1bdc37a86e90dd642140528b3115f61cdc09c886913c21dc4864817f0382032c2ac85571a6640ac69a44cf85fa2bea121c115024e090c26781af11561ba450b8551199211b48714a178dd2285c5f9c55100de1bac05c846d04a609c45c5c65f0456329a50bc6e9142e154202bc553019600e40e0815b011e124c02b4a1780de1bac05c825304e223861158cae835f1bc437b811506b6049c50b88e1035e28d466248e18de21bdc1ad8a35192906be06580390de21bdc1ad8b8b0de21bdc1ad8a3506762fcc47081ae97e71a5434685e31a56172459c4b8b9a8e144c8dc4a178de21bdc1ad86f502fe091c0558a170dee1bd40bf8c9522ce42c460d4a17867628d458e8c30835f1bc437b835b0dea15fc0d790e9192d06be19d81af146a197c69f41af8dd2350c0d78d46899f1bc437b835b2312064403286e9196642d467a8a3519e622ac01c80cb0aa2013c236847719da339c26783670b921cec42d87bf00b20f141d848ab8dd24634123c06f0dee1bcc37590a104a5090e08a81272312064403282af16362c54455806b019602ec236847721762e2c17e8c1d142e1ce443587810486079c88b4243819600e403586f50de6090c12382590c360244223900b0cc235225c5d0c119b9) (ReplayFast.packedGroup 6 0xdcc350435380ce0a4484c434d86a60d34386427d84ee09f2597c039107e09d4048853502fa0c741664b2d81ba0b2a58ec4590f8d2c6e2b781da962b03548584b138f3a047a588c74d21110b1615082c4961f037424f4b05853e30da580c56f03b12bee851877303792be619580ba95ef0a7c0d6918e948b06b45044a3f8ab6122a51cc363075d185e0d48616946b048401283ba946306fc03c8a1b8e5e1dca50bc477078528261568e4093db11dc1e049e18e8e1cc24efc36b13b311dc1dd49d380460442180c2d30601273e215807893670fd402d49a981ae4062479c46b07750cf616f878f0f560cf2470c55b037d234e08e8753002923463e39088919f12ec08348ab835a152243dc7230f1921e601e805490ef170c43ac363076109f6222809084f309f4384827890e718c43c44871873218f47fb85b08fe71fcc341486f81a2110c048486b86d60e92434c1930f8d218e156833490b71e643c6485981a642c242bc81f0ab921561f6814090a31f543d3484d8daa18420ccc063033112be05f90d2894b12bc25248438a7223ca207c069081d2106355902e907b1bac82848378d56405a311c6e30c45189637186248c431b8c310461f8dc6187a2d2c6a50b49169e35285a6827b019409e407b80c601ea03fc06300fd09160338244827f019409f414380ca050a1d9c05107650ec602883b080ef018c03b440d80d210321d7c051075d0ede02883b6876b01441da411d809a0472205c069081501e6031807880fb018c03e4835890e3f5a171c6a905c50b8635482e085cb1aa417244c38d4e130a260c6a7098112fe35384be85bf1aa416f46c38d461b0a180c6e70601146e372851a860b1b9c18246c78d461b1a25ec6a7097916a635285a88b431a942d045a38d4a168a419c86310a9209e43188328fe3218c3f8482190c6209a3c4c8710f111c7e42d871e8ff3216c3fc474790b61d1a3e3c86922c51c5e43487168f5f21a43e347a58f5e1e923cbc7af0f2d1e2e3d7878a8eff1ebc3bf476f8f5e1dba3aec7af0eb9207e410881e900f208440347f390421fca3f4c8210fd11f5641087d48edb20843b6482f909a20f2414c84d10691f4e42687d28f8b21343e24815909a20a2391c87b0e45204e43d8836902321ec41747a98f5220523fec7a90ff91f7e3d487de8f731ea43dc47fb9026210a3e7c84110211efe42087fa8eef21043bb471b90d61c6a3d9c86b0f651bbe43c86ee8f4f21dc377478990de1bba3c0c8750ddd1d8643986ee8d072164341475f90ae1a0a391c8510d05005639180148e3f1c7c00a471b8e36005238bc7170029133e0c384ce8e7f1aa488245198dca146239ec19f21d512c603784b08e7701bc82b46df8d561b7a39cc6ab20451cde35590248e43035c7fd46e181b6404a20bc071082d02560358094812301ac04845b38d5a16ca20cc07108311076038841c84af01bc12b424f80de093a128c06f04a109560378254861f1bac18746d78d561b5a292c6e90a49149e37485268a531ba429445238dd2148a047c06b011d0236035808c812701ac04945b18d5a16c22dcc6ad0b7116d635685b48b6f1ab42db46d98d561b6236ec6ab0db91b6e35586da86231bac188430d8dd60c320a9c06d02a50546036815082af01b40ab413b80de04ea343c3712065196601e900c8c3b035c8594619807e407230bc2ad21f115d631e870c899f0194071815d0279132e3c9817b909a1e220bcc17b0e1605e21aec64104f50d560ce91ce85ff1c4c18d8fe485f7190422342eb8082042a0bac1750082044a157c1a10ad6075210cc56b042b06842a74159a08a153a0a2c8130f4d04e61ae86ff06a904563d487ce814b00f4826405790d21d7a009c11519fa004c08a8cf68027004c08a80a5033604dc0a2805708061ba4375806d02b2008c11082ab0271015e00987cd022a015a052c0a500250456009806d0dd21bac08a819b237a0562093c0230441045637886f7024e0d6c17840a5a242045437b86f500aa420405480a483cf008c848906a82ab02a402a413b8dd63212093c6e90dd6004c03681270336056400c813a80af015c62d413b81b2015209ccccd0c36343a093c013209a045601d806d0dee1bd437486eb224502960c1872080af0ba465d4013822a100c00990fd02720aac83c8c73055631b432882310ba23202009c0a5022a004c02b8ce301a6100c6678d150dee1bd437988cb00aa328413d803b0072432401f825b189230b409d8d10814b05540098115024e079c10a80a51a1d0856155915521f6342a0f3c0d30dea1a1c34686f100ba015486481d703a60bdc28381a10dae0fec2bc41278026034c08a81270dee1bc41ab805d00aa006c0f386870d2a1a3437882f5044a182436b83eb0bb1079e08a801301a6015400d8fde835f07a47ef415580260454201812701a6335466586f70dea1bcc465805504f600ec01c90c9007e30fc613909319a204ee2278161084e26a2093c013022a015e20186f70de6036488a812700ad02960d78cfc80af036414e82c88027045420190a50dee1bcc09c80131a2a338c66780570432186c05280d70276016401d803d0072432413d9093183626ca09dc21919c60fec17540a58026345408a8403214a04e41578057855643fc8e48c8d030e338c0628403229204ec6898051014a1cf44208811199e)) (q (ReplayFast.packedGroup 6 0x147c0a95149842216da3c1d11f0f063f5a03bc163017e01da6c4c16302ba36228a3c197228b134408e5143886e0e8a8a0c163017e01e289fc02d02c2041a89ec7470ec528c60b18a3093c300b405f89e0a267098403d51318b2216c2895c53f0f521d5a894c79705c9448e3ab87a90a8544863e090bd0ea6430c005811ca23b162431585a28bc316442d944af80ca12ba2eec5e10d1e1772756c1891d4d27860b189e09b2b447475681611b2944760b1815d1b09446e320808b08a10cce18c8332a22f0d9c205510f90be442e3c782de93c301e44f08106a213316403c51078c62157a882c63f0e19440e08084c29fa712a425e433d85a20cf27e4c7ab1f8f0afc19f487b90f60b7a7a2cd2710af40bc16f484f90ae213a7a1c1db063a075279ccfc71e863ce42df8f449f8f3f4c7e385c11f913f4e2e185c91fa5195632a85e099d30c7c67450ff8f1e0b8240bc81720b143f618a835aa1ef14bc38650ef9fde4432876c63f0b7143ae2c885de902f1fb440b5063895243a48319058a1d3040466c4c538e0a314a873c3fd00b9438e00d8220a1c30c5c18750df8a5e060a86dc36307920eba86cc039216926ce01f89b2a1ab1154211840b07121ed43e550d388f20ef2866c0b7015a076a865c0ad0156195a862c43d21830db420b451d8a3a0cc285dc1f504413fd618c8ff4a173144c0a150b786860d2c186437986f21a8285ac0cb00b142ce23a8379083142a641788049bf337e48548919020227d2854c0fd020625e26fcc941138603fc56047699bf237f42648dc282d31da40b450a78dd60c5438650478e26411a852c03b00b542862c485a0a13314cc2bf5093833e3442847c631040e0b8c3c98795102a1fa42d1867d097d422e384870702fe05f402080908c0f164430348518faa20aa41ac8511069187e323858b0c3d422618f8641011609fa1cac395073a00a23c8c6a90f21421e78c8f230c363cb2842c6bb21071c4436c4e9781fe4002303c6070b61368635b858b1fe135f61308da09af33a5c6be84231af13a5e21284271d2d157e689855ea103124c2c146838d0641de3f484bca0af04440c050518a6a11326ebcde31bae057c6ac503385c21e5c43390688ce703ec339502f902a1e4a815c2d101fa0b82812c2d105c1406618e806b00da40626d6c25f04b636b23c8c7910e7d408e6cd825d1df140762c485a2a03314cc0e7817e8ce71a8c27787a70ec21fa43395017814e005c02a50138bf2168a807c10105c23fbc805c4f1200b12ac25f50018952137c25f44d58d72046426f80ff09aa418c25f4ffb897e3fde1708fef8f2e1faa755c06b003e005c036811102f137963c087290cc5314e62982809097212c3c04d938dce1e226c1cd831fde37940b08d929b07360c7554dd989461132058c0b1014e0b2264ccc990ec1330666084bc9b0737640b18d829fdf05740af8d5a9b2f05846cb4e41853a39027f2c045012107de0fb81f90d413f5e0338287221d39060f482229a93153c6a3c0a90941350e2e483b49a7f010469c4d3b8aaa150a69cc0cf04de024269bc1a50612054269ac0d9033e02ea699c0d91a5f068405d4d2b88f20f02694cdb9005a3892693c63119b9347e2c485a69a3710942118d5c9a3343d47ee4d178a26102a2ebc5d70445345630d840c9a27207c3d348cf806a233a688c06f054a02ea687c0e101ca3532685c0f5066133f602690a899ef063c09e9141023933d605680ab0ca902562db863d0c7e0252679c28703c6096c1224cf188ca16fc1d84ced834603bc0904cd188e2334264bc1a50612325a39dc3090e7509de13b82cd819e0242163c2cd01560b1a674c5350116060a673c6010bf22baa671cce306bd339623d900698e70c846394ce395ee160a66ec5870b45336625484d9097d208e2c3882282271c44386410f822600640874cd7854a0cd2669c0d1094133461b883bc999f1684410883a87531aa43c043a1874200741d44ccd8f021ca43344ccb81a20242664c045087a331e1b683a2998b1b5c34785b299870b443cb82de99831fa43d34cbf8c5631aa65ec14d0301188e317886d1026188a659c7130af132c63c0882f0c490dbe34d85b30b62012c1b783a28f3f1e7c82e910c995f073c1ac4ca78a5e329a655c8190ab9329e0a68524994316540144c9d80ca01a463484ab100632663f284be992f0a941994c958f661f62649c85f20d119ce43084bf0ce641a2648c4870c6610c2647c5950b2600a2646c47f036215fa645c2bd04cd3226081816a990f137463b4c85905e1e02337c6ef0cde41a2640c7d3100931fe169830498fb07ac1284c6b80d2019c635465388f6194a63bd0f520d131d60328063037205a2639c1b106b131ae2c4862498d312ac28d4c67854a0c2487b4c6380d211843e34c6180d6033405d4c5f8032084262ec52d0a51286e1b583df07751d7e2e588290ebd01de0de8a1b00ed316e022808e83bb106c20f836d03b92c0606d8b0098b31cbc3de4c5582c601da629c6ad042d31462998182989f00e40474c49854211bc3294c4181de44da2c0c641089d15ee2c086fd0af530fe03b8a1b037d30ce39b86df03b130c606a8c2d807e402a614c0c3006210ac03d4c2580820442610c3f900b9307e2888548983b11b42a74c1786820cd260ac29f06692fce8e6817897d745140e94b8b86ea) (ReplayFast.packedGroup 6 0x2aea8c8c815232141de8509077105541c629a907082e705cc1405239a3aa2e5a7fac6eb1fe948de2558cc099270b444298c92a46b14ec5ed5233803a0152918ca77023224da917c20b206d48b607f8948a4571a1434485d8a157035485552298456354a90cd2191055485e00d912688671b8c2194ca18b7216cc1cf8ca0a12740bc1725057863214b490b8411029a0de4292869b0d3e20f418785b7087a0e7c0bf90572125489e34e883ca44b07f42d951e9a3d24092887c4dd09e62d3a660c6a71981243e080890e9fbb443c7ee50578106415a911cff7232548863f5875d0269468608c87eb0eba04c28b5c20b22830b4416f47d5897631c2219c3850c5a1a9c3d3876122d61f54410843304be45021bcc52f063246821bbc37706f144a689486eea35713742778bcc94b718ac52d4a1f8c5e18b450f51a7a34e46ac8ca8319029a415a661ccc30ddd487e10582e4971b2e3431c863714bd2e36542863b1719296e317862d14b5469e0118025234d487627189eea43720ac41687970fd20b8c34084c0a4331fa42615217896a053c2925215840e3372909c469083148463ca87970fd21bbc33c84c0a41f1aa463b520d807e0ffa905c4dd140140de37185890c5640dc2d1510f85a2443a904c1031939481e23484a2a40b1aec2f15203837206d44c85201883e11a422851ff836e344a8dad1b513b5217642e851aa3fb009420f51fb8636044a8fcc29b04ad47de011802504ae02e420f51ed816a02dc8f64801900232aa8fac025003a04428f9c4a9106547c624486030cc547be24a80baa34b040417050a98d561c3c3864cb189c62e82362c1010d8919b63f4882a8cd732c4335866d0c4a42a428d4cb190da32c483391a483f307e40f585b2a3db095c013841e97a313745e846078732181a8f5c1a301de054a7fdc4d71ff547a67f784bea3cf07f41bd85b6a3cb036c25151e38c0a16448ef51318c0a44c28f0cbf117822f844d1853b20c5477e35d85d8a3bb417417249218206040449051b189e246c2486c103020224328edc01d042d4766342870ca3af0b0c14141138d56044a8eac2d11b41416e05a81da98ff31fc82d873ea3a7191c5de5055870641528e8c48916cd473e24985070af147260258450a38b0e6c22851c3873e083c2db51c18d461a9c56351bf833602ea8dec67f0609245e0808103122d32c63718cb0a3770afc66651b985360b2a8dac1b712a546ce352916a96a713b427784d916a546c627684d912b946be2718972a34707ac10b516b8dc618ac8b5517b9bd239242ac8e4ca2eb12fc34082e0a2d7162465850f5a1ea1b1a8a5c6e315e5435627784f1128d3d162f38f44987f02fc61f435383220d4a597c0cf165d1c9e2318726946302fc5184c538e02314a811c36521a936b66d690229a9311b46a44d3b88b234ea809c63120254506315917a941301ac504513f81c644fa899c02f226542ae14e90aaa173064c85c4d4388ca350a4e7c0c3139d34d614f8d3489ab12a426a4cf781ca33da62ac02d18a9103e22e840ea23714bc8d1500983e60892693c45522d515360d3854c9a3f069c8a64c83805a450263dc535223531e6150900898e318ac68f461f8c52187a637c5e71a4d175e15585d696030684580427d81a209f2589c0d51625240e06a914a906f1c3c41b440380ca1ba40348c7b172a31e40338c71080631bc8ba8c830d2a1a3448141578dd21bac0ab8025048202dc20f81a5002503de0d380f6a32b465404891ab803600748d3c251017210628d2c67d0a35468e0a68526a34305348cdc5250d3e41228cbc06500ce31fa8cac0ab015a09440138418990b11ec15380ba920717242f1890298d7417c170426784ce2322471c4870ab922de35486e70f01099e13389048c471a4c1864431841609a2133c627116e099c2188c6b117218fc48044318c4e1b8c3548c8484cf1b8c354806900ce188c034806300ce3f9c133865f0f021f4c21848b7916e18f447248b79202189c8cb88b70c82465447151978c4e019c031820b04d21e1c82e878b0d520b7c33d86ee916f189c45b919598d6162441d88212025464e0809000a027081c80951918bd6081431c8cdca31f0a74113518d8bd6081431c9189846a3374412877aa30f008c00c8216a30b07a411243b386c60eca8c1c0d1012545fe23a8252915711ec455517b870a347a757c6290c6618c45c64d978c6a29aa6c4cd891b2e3aba2ffc5f70bde17fc602517796ca191c5b3517381aa0b2a5b1d04904da20f25aec6030c022d725adc5e70bee17d45b1451d96ba17b45ad40f781ee1472504c0cb141142d601c83fb216945be1fc90d8989f032c627501b8076406a8b6c599005145ae1b284230815459e19b8335062a4122869c5cf21a512c60f884b0a2cb034c87349b1806e0f542cf838a8a9b11cc28f854c8ca319444d382071361194610182051385193e32780b90ca1458e14e8222992b0f4c21580310186115c1b18c9521b61ef485e87b30fb60e24278848a992b0f4c21580310186137c2728389192a122a8b0c4df09ca13ac5d9472780ca014426281930e4e436a08bc36308ae10ac0188c2903321cc408b90bd075d457e06a90e6a2bb017402d80ad22b700741dd45a18c6e16828abc2d11fe1455629a8182a2a705bc047514f895612f2518c02d1461344e6898562a29b)))) (q (q (q (ReplayFast.packedGroup 6 0x13bc2af458d815a153a279c08305b62b8c3718abf2382297c2c642db810604f416d8c010d8a1aa452f8bc3173a121c51584d917c50b6e09e83790a72020c16d8319029a1aa452f852f09e613bc43086e30abe19ce0d8867302f9218627786b305a2497481944f38d522ddc5e086e3090e0b44530856085b70c6409e814d0106297c5da86a906a22ffc37187890ec2217c82e88ff05a21acc90788610d860b7c27982db05ba17940fe8b59072a16d2530d25f206928ae3c48819029a14bc18c8d130aba06c429c817f2336465429346c58dc6304a337c47308310de60a6852f06f2149a09ec083027a470450f866f15ba2af454f8bd1159519be09e866f158e020c55b8ae5238212ac5788ad50a2d19be041813d238219bc54f86c5145613bc50f8a9f1a3128ae50f8aaf080a1e9c403923a8d8b287c54f8b57158919be55f8a1f153e16365e88acc8a130404805413d810604f453085090d522fbc2418a7a8a131aa45f78a610f4e201c6098c01173a1014922413d810604f452f858d0a1213bc6cb8a5f0d5229e4168866f0f2e49ba2c7c6fb0b71142652f86a90a12120c533458d96a62eac3548bd1178904f6041858d18ee04f2104c5910b6904f656c881b0dca1aa45158bd10d6629c435486e517a21e9c40384ab1fc601943b0905d10da1e640ad82f90d8a33dc1688ff105be40d4177858f0412013c09e4bd18d62321a515c6a910361b945154ad990362f449284a2b8ec2417492c8a5890c30c64921801b0d521d8443086c3206a179407d8a2b15b116365f286e50d5229b4241c76120ba496209ec6e50a2e20cc7f181930b1a038c09e442f89560dfc241842f229e10143f1929519553766276842f86fe120c25e842f0fa61f9a6cbc6e3241d31de27786e51b2e189c3598c769b2f1b94277920e98ef12ac35482d120d2217c3c787e310a60b7c8a7858523cd04f609e876500292f965f2863b0c5a29aa5f2cb750c5e294a515c7071765287e50f928b14552ece0be8181019a02425d6c4ab1fc52e1e00d802707452d4e37286e317c92b661a8883d0b652a0637192628ceb19bc3cb82df0cf619d463b481b903618b43178a5890372e1c31d8a808d7b19ec16f46238b2a164c941461186320d4431e85b10b660e5c82992828b5718a46cb45098dca1b8c5d644e78a6a18f400e8087073e480225bc2b904c9111e897821105b60c321a8c69d0b2a490a0fcc1112519020e18c8083029a0d4423e85350c7a153c059841108ee11ec2238c5d072e0e641cf86910d361a7c25a8029209212c40fc85e30c2111f6057926a888f11b4208844686a318f482b911a868b01ac03880a701663762126cf6704563cfa041c81b01060e7c18c824d068a490c0a48110868b0b74088424d873e274a041d14910360e7c1cb92690a6a18f418c927f01060d4412683490c460d12126c24d10350d460fc9282868b0c6429a927f096d020e18c853524fe45242a3881b073e0e641cb92690b5616bc2738351068a05f40c18ad9028e020c6648443096e1a4c35e85cd0ba611f40fd928289cf206c18c853524fe45241cc839f072e49a4273824d06922b6425b8693061e052428444b7a506008c25b925295b312c427cd281061909361cc83190a6a43640c141fb83f6093405d44e789ce2d4c27c897f22c22e9a273c4e7221e2b62284c81b073214240918aa289cf2e7c5d984e7168d452638a92689ecb01b4010924296af13bc68c4ad996ae136c5e94aa39d123c9c1748f72903718f456c860710361af429a863d24022a8c035808724a64a0a56cc63d103614d431e90d924012a8e18c869b0d3e12dc2db81491079206e013801d0b264522400c48709122a8a3f8c53b10021574202881b0fe22b4c4a29295154f12b482c4a9f8dca1b8c56d4a25944a2b6c54f8aa715b20af424486471ec92b5629d8ad4a52b2b6c29d8ad2a52711cc2a7529195be14ec56b528f8632490c0be81810036072c048528d863249f4187819f02f943d635190f4a51718ec55a5289861e0c440379280a50f0b4481a495d80da01bc18844f989fa138c27c895ca50b029c05781db1d554a0e18c928100520524921528185b60b74014527f80da01ac0c050358d5240d293ec17d030203340ed4bef8dca1b8c5f7527b8a76145a433c405100119be433866ea403480422752798536094293bc107116606fa928c6a924a22f9293ac36d0831494e35686eb05b616543504b998c52494a400c53b10023f62530cb990c5a18bc5304b99951a18ec5cc52738c0a1b7252fc62914bd49c60e5835aa44f16c491385b8a4df080c16f526d8bbe176c23c83baa4d702d40d690608c0f18f430352698d5a18f47fa526783fa4502190c239064147768ee8786a4cb1e4c40a9012a4c71b945f8526180e6060292fc0fb036205f292ec1011345496e105905d228148469089024a4b3080c8a0520f8d66483a91bc6e5246d495e15e8666a4ab040c81243798a5e0de48d3863d20ad494e31a8a8ea4a31b9468c524f90061fc482c4a5f8c6618d452f524d8fe2200a925c6b1241d3fb67f6885f0cfe442a924c67510ad330e1058cc2a48f2a3c31c8c0aa48b3f645f15243a0920c3c1528250a4831a8c68c432186420c427dac3d907ae0f447da4c6b85a203f4635816aa47f080c541523d8d52330a917c6a9177248bc536523b9fb2) (ReplayFast.packedGroup 6 0x14ec927851890c71a9481b47f18fe2391a430c385229e20d633685a8902f0e1483b47f19d3604a477247ab82023fda223c17d184a05fa1cfcad712924a4482c4379855642ea16dc2d1201d020e04182db15910d462238b4509ca256a041c2db01062b9a09ec7ab169e137c4af4083827a053416d808306f249a4388839f0c0a1b3c305835086f304f418c814d0a5e0de423e8a7b06f2020c29786eb0632044c388814d08fa153c05980b9015a11cc830908b0a520d0c34886d90db6182c285462381e6048a276c8170ab90b869268fd8827b0b6c2768ae305c204f427682db15b60b6c55a8ac5090e251456984f10fe113b627682db15bd13b627682db15cd13b617084ed027b0e64273863d027a0c6430592270b6201b431144ed85b62b2416d86a709562ae49488516885f11cc20d42e185c204f219fc7450f790b8616d842f067e181416d82e124d21b3c5738ac906a30b1c3278af3145e2ab45508aef09da0af43238f6a85c30cfc30285e505b62b9c24d8a5f058e193c51282e1153a2abc55a86a706a10cfe16d8ae705b62b2419f863d0a6a0d14431837b05b62b7c41a84ed173248da41ac2db15590cfe19f82db15710cfe16d833e8f57136c27a8982888f138427d8972867f2b9c56f82e19592108450f833f05c22aaa217c71124d22b9c55c8a1f15be2ab4564833f89da10ba170c4050956376455642db86320b6c170871124d20cfc0a6852f06f2111c921928f0b5b006c4e944478a5e053418c869f05ba14a42398419003a04445d9433f867e47845408447067e1aa4316886d0dde419c3cb87ab080a3f6492c8a76888f0b6c17085ad088e0cfa339c489167d111e388926917361c44934883515021aa4388926914be1d843f286ef0f2e21b43f686bb0dae111c26b8673095612fc0808970906b2a0452f86a90dde1e5c5bb84470d5212ac91c45ad81060b843889269067e1aa418c86eb0bca182c302849b106a14bc08985ad131a297c51586e30f12211c243886123a6198a515ca5f090e28ac6908b6706fe2f02515c861199a0ae4535498d8d52297c5cd86e316ee21842448b4290c31e244238a2b0cc613b48bb48358e2249a430586050bca297c3548a810f12211c41a8861090e19a4331864711ff0ae454548618d522a043b087e50f12211c5e084870cc645dc276837f246e130c080898c906b2e6c5a184890cc6191c5cb481b829a14bc18c881a8ce72dac4b385bd895a14ec82c4447a4b2295a1a8c6e30f12211c1a88447149a298452e4447857a3f6c33284890c8e2d021a8c48723750b8618c88ff05c214bc0a6837906a211f41cf8a490d3e0b742948473083200741b6867317650b8654088ff067e1aa42de8a67088e297c377879705c21eae92c8a7c85c316443548a8114be1e9c40386ef0f2e1e243d5831905c2101441a837b24ce16d2170cb2714c60af4170813710c1299e2de8a8111fe0cfc3548a9f14be1e2443688471026299c55f86a914be1e9c40386ef0f2e1e243d5831909562b2c5cb8a8b16722eb415e813706a20b82565c6a923a90e561ca85b0957f2e045f68a7d1662121c3239256953f16f447f839f0c5201b4431839702922a0431e8ca103fa48f2431c4e70c7a2a7a430c51916fe2eb45d445bd950223fc19f86a90b7a111c52f86ef0f2e4964547444781061aec2c883190c7a14d42738607073e16cc2d88345028e0e5c941844703d2218c2ed45bd95021aa44308a5f0f12211c5e08b3b151e2e6c6078bf1057a121c35b84ab0cd2199c2de915690c318f4273839f173201b44308399153f188c2d8486195021e244238b67181e17bc4304a7b94921a7c53cd2930a51299e5bb8baf177a101430f4a49a092335c18748ff8106182c19f85e50c0a23fc31486e30d521e244238a4914a229845454a498dc61aa43c4884714922c8c59c8a618c8e47c2524c2bd1fb61994244917691ff020c163860b0bca0cfc3548a4914be126c47f91d116762a3c15e8cea83f3006c01181f89493020c163860b067e1aa493486cf0da22f045338a610c6a292452784ed057e3d62533cb3b151e2d9c15e84ed19dd298630585e511ff1e244238861951e47447ed8b3a908b040491144838d52120a40dc69f096a490c00d81f88ce7011c2da433f8d52020c19f871124d2206c5ff86e30dde1e5c168923f05bd13ce4088844867f0c6427983510d52020c339881b166e2e245ff8a830dc61e2437787ab108e1e5c15e886105c30b448a0833f05c207f40d880fb0b661c1c0be48618bca182c7ed848516b10aee15d82b3163119ce27986a901062ffc37186290f12211c59b8a83073e0af42f286050cca18463238bfc873f14d431e8319244e0e641cf83450c2113ce0418137029a2d4c279871124d2206c5ff8673026e1aa43d3880710c119ce35487a7100e19ca279c14d16a604dc35484f310361e9c4038bff0ce621865c48bad17cd19ce5d58b6f1fc612b45cf44f3829a2d4c3548083176a2ffc31487890dde1e9c423878b100e053427385350c7a04dc0368b3715062f9c15e862318d2100427986470c362ff47ea8605244913ce31a863d0cce199423f85e5089a16cc03981fd04d5020e041813d14be0b6c8e084f3156e2b1c5728af1090e1b8c86a8a2a89e713cc18c813d029a020c16d91c10a5e0de429c914b14be2b24339914b1592)) (q (ReplayFast.packedGroup 6 0x34ca598c28305020b0412b4b238102475a58fc03f00b52bee0358071089d2be6348869301f10246065809095e30c740e78c5095d3165410685b295cb02ac82d4ae383360cc256ec0e9008d2a165428b3c95b7067c0bc4ad9805205249444265847e099256ac06d00de4122569c6ff03052b367a38d7d1de12a460388a90959706b41874ac5958a3d246d7825f1df52b16562825b04c2369a562cd9d04ba3bd2293cc1d0a4d1f560a587d4957f1c34888817e95573d446d882611df9273e01889ce954f06941984a9f8046317a548c36d00512a3e070811c854b0a9412b42458c360912546d19f00252a161918b1e950314bc25a814b150219bc2944a818a5e20ec2928419029640ea53ec20318fd08ce101823294ef080c39f40f381e61a82437c04510dd298e236849c9493022c8284a1f8646253a1a8d1b106a1260e4c788c78a76262a43dc0490221219629990a890af0bc436c483d8a6a160241dc52f0a4520ce36a8f7c8fdf02040bf47d5896a14923c1c32915f11b1e26d84f512791b1690680548ceb3d647c8865f1f39190e05580a90669165e1028a2089c71aec38785070963182436b44978e1e141c84042d98bce191c25841f9892e123c05d40838b2e0b6404184e303f22fe48d58bb08b2f0b6404184e317ee1b8c53f862f03f22fe4570924b1799138e16c81f90106165c604864309c62f62321c08303f20b642cb8c09150a2ba41018fdc8b2f020c16c86750b2e1b8c55a92408b2f46ac6584447a492168a1cfc59722d90b6616c8bff05b20e7c33a862b0dc61a945da8a830ec241744108642873f0b64573438790ae31c216cc67501061b1455582d9150213bc1c342d981062aac33a86c509de1a8c16c839f151d0b6655f84a701062aac33a84ef0dc6162436382d90d46111c51742d9840a0b62363c5fb0ce91b1633a808317822b242fd922e873f0e7c579467583f2020c60681f9152207e433a86a50d8a1bbc3cb916b15e919d631c862b1519190e35286390416487c3ea86748c23271c24544b18c721a943c4886d206e211c409866504b6292216cc2d90d8d11f61438782888f1acc649439f841619d21c3c6a51a310b667f5901c847313dc26e898283f308e40fc8083176208e40fc808314fe2fdc31786e30d4e1d8482e925915c108e60fc8bff0472162437181f905b10df693282de85b31a945f38a8317aa2b9c10582d1095a1ae443d42398a5e05342c4862b0dc61a940fc86ab01060c6423e8711214e2afc32184a70d361a7c4328f65061e41241958329047212c405d8411223611ec23b92050c2229245ea8ae7088e20ea167c82118dd07ee16891a483f307e4041815b05f20b3c0fd8a8106722f6c5f48c0b15122bb4256853b0c5e1aa43c4886d0fde419c82c851910662ee20fdc2cf03f21c443558083063205342978abf214e129c34d869f156a190c7b2830f107a41249218865065612c40fd8411223611ec23b920518162bb460386e315950b3e16c81f901060b3c17c8a810d4a0ce40ad8ab510da1d8483387e506fa2fc45f08bc10a3214ec874883286fb1a943c487ef0ec216241be839f070d20ce3b087e50f12206426c8cd90abe15742678187018e2bea1cfc7e5073e12ac284898b088f0b4435c8832873f2ea4553898086fb1a943b087e506f90e1e5e58baf05a21ae48f9437d86fa14ec4c5850917510df65e58baf21d2263a167c2d903f2020c55f86910d3e12d418c814d20920c3c19586ab0e2214bc853864310ca3444208911b0a720b3c5f08bc120c6268a167c6a50dc61aac38890a70c4e0c6416784470db606c426b855e85b31a948a58ad715e618ac16c8adf095a1e243f7839e85b32b5c35c8af30b1218ac46488c722961a9418c8511029a2afc253869f2092490c564823903be136466091b310da3fc41c2837d070e204c16c8a490e3e11843e5840a8a2f17e4168810109e2423a219c207145d0b3e18c830f24860d0c011844683f311f404181f9059e2fa45c88c0b17b62bb4256853b0d52145a167c08303f2274c23e8a81059e1a942198a63151e287c53b44338d4a1bbc3cb8a7d086645ac57944338d4a21b483384051fb210cc5d44a7da2d62ae2167c08308fa07e44e982cf14f9201e2438d1283f3020c55a81f8859f1a945408cc315bd07e6167808308fa2a040fc813717b62fa428c88070f4e29863548aec859f1a940fc813708fa2a041678a7714c229f2167c6a515021d84436905d20ce45ac56f851915ad07e60418ab501062a7c23e81f90a6a0b3c5764a9f81062aac56242cfa50a2a7c07d82cf150240d2562c53503f24a1454f80fb059e11f4540903512922b5c2728ac4953f0c640be8a9f24f92b163529291154225240dd9106953f02d40cf906083f314d40fc4a498b121882134c20b23ba09a240dc207153d11f640d814d06322afc34f9049158a11f45244ac58a5e05348d38526957f14bc0a68319194e14a423e9292956b18a49234aab8c56491a40dc81b029a0c6462e8ca7082211f42a74a9fa28240bc80e4a9d90ae4072545c21f231929ee069818294cf1e3c3ac4a619fe6146252ec58b0d6e191c2e5c21f0b9507e618c81f92485296e2398548891b12348f74a5782024a1a526c1bb126128ae069805c944b081c1688f44943f12b493d49d394b62e324a2c4ad1289263608c8132928b) (ReplayFast.packedGroup 6 0x2eb4262915f1ac9307e22a8367217a0ec42dd80c700a201a40f88c1f1ace06342ac87c70fae469c32f80ab015a375e32b8d6a983f375c0f8805100d21154063912d0f921f1c3eb8c1f018e11546b28a3f1a3647061fb8b1e983f0ff48258d512386357c8e08553136601746ae80a9015a307c69351c393da175491451c188aa1f5c4d98d5d1a360f1c24541f1850a0a1c144828d1aaa354c0f88d6aa3570f1c6ae803f078a016a8d3c457091630b468d51a58762170c6b4519b9aa208c46ab5195877602b402c516da2da354c8c6c8cb230308ac6a8516d960a35ac15585d10446006c80f4b058c8a45b46a58b052302355a582cb05053a45da582cd531ab20ba41a78b051ab54606069805d07f6455a8b6c0d322da358c1fd805ca2db35ac069819d22d6355c80f801722da02e48bbcc37069e35628b6d19d2352354c5898d54a2d7197c6b551578cbe358a8a7c6611aad452e90b8058a2930f8c02f4dd78312061c6eb8d4aa2671874890c65d1ad1446e117822b1ad2354432f861d1ac5444621b8d5ca21f147c5ca50678cc2358a72fc31922a9375e6768d4c96272c4c6b48d81845a02946a84b13a1020fb46af8c311aba03540338297009e1724232836306aa353c5898d5b00ba0f141fd83b120ce358a1f0c3e121a5020618f80810305287e6c08dd692af287c4ab4d6f9ade097c12d8d749adf35bc12e8e5ea2171b9c81a49a792422602485c90b221626ac08089a6a21703f407f8a20921724ac485810312453be668d8e369c8b3be472284271ac53be621584231ac13bbe77c8eef05163bca77cc28705223be2678c36319e10e9e02583a6a2131aac17b8c2aa20f11e41e150ff99fa112c874c011075d435648d89f702022712490c921245a272a856c0f502a12d262cf8b48a14f2c341918b2aa1430c74087508f81aa017a845c3d51f81420606a805c9bb7121c2b14d899b12376a6f8c25f04ba37c27fcc31515a937563208ff895f71a4c34e85d8868b18f41a2839915f536360b08d8c9b2b36546ea50778a5614a2834d0bd0761419e3e18ef4815f02cc057854ea0c70c541884ca18c7a3282425c63d0b61206e315881a8bf70a048d48282888f17ec22345ed8d4617b4425503784de30e2813c0a506bd19fe885867f0b492bae28f902695c346742ed45978b2e2b02516caeb040a28b2513cae1040a289a428c207040629fa2d4c207206d10d631b843510a216a282dc67f05bd416635686ab0c25415e3dd87f4a07733fc64a8cfaa073473457850378c621af62d4882d0f2e1af481c5033839e15f280ec72f1905402e3dd87b0a00f110c62d4ff781862eb421291089fe706545474fed8c6218cc5bc486b807e21aa179c6ab05e633e24e4c9fb0202272249ec93d122a040c4b94b91806a2e424c1c98313310c1611f83048b971adc2e542338efa08ca7f5c8110f1920ce4198fba888f081c2234fe38dca1d827eec63f0b653f6e06981d4967711ec59d4acb834e2b2a7ecc55903813d9e383870902fd13e6013802100360c6427c4f6581c2062493b4f498a5614cc0a94f3f8e0e1c2c13f40918072024251dca3b040e2872754ca8d06da004a49dc6a70d5224ea6c0cf3f1d5236027a3c63d0b713cfe0b18d809aff058c0ae8d7e9e5f13245a04ef58316031c3a042a7854e095a778c46b078137a66f48f031eb608ac7954de99bd208c41168f1a9bd33bdc1178ee89bab37546af4d919b22354a6f3c8f31bbb007402c4ddb9aca37740af8de89bab379c0af8dda9b2337540af8de09b0336440ae8d809dd700940904ea982c23aa2602c60118093b96101820515d530162fc85f118093a6e072811c9ca70c740bf4e4783ee093a6ecc473218107c60f885d1044536be72984d11c85369e05480b7093d36860d381509b3b06ac0924d97825235626bed0730b0534ce2158c83136234863dc87349843035c6104d19807a085c1088cf78c7e16c2508ccf70b863c1c2cf8fa493bb284448d81bb13b933de775859f1e5d33be069819d03b533ae06b83fb0946436424d8469089d335e387858291c3031c4704cd38b2218142d94ccd83e20a8c1104cc3a0f200f4658c0ab00a932ae11380b50249241e06a8906994f00ec0884c9381a6076a643c125024602a463bc01900b131c62388371078531be1509179200d28fe1e68a3e98bf0db4337446788ce116c2ae4c5d8556089a338c10121fd111e62e8671088d31767f686c298ab48842614c2588e6105a406c53f027e428c4064c0d80962a42604c43b19a530062e485c11f152fe618c830f0d160c440378ff50c8241825fbc24901052fc60cd806d01b642b201bc365006e00520fac1f504492fbe21189b097cf0f0c013822497cb065c2638a8e97c7118c86d4bd188ae132486d4bc58e9e1d140844bb3835a46025d8c0d30b052eb622e8367075d0f761ee89de9757038c0c3813e973b03bc68f4b9b811e007420c4b9186c60f245c6c4bb07112e068868fef19b1134e25484d296df14c48e74b4182522d0241ec08b1079125e298849696d719048e14b598c564282504c1ad14112d5e060913296a702fc62a47d58a5e1f52574c63f15d1045e0268116969f1b8c6d0444b809a4482224c44b0e0e11225a2c03307a20d8c2cf84bb07192d060c48a8e83df00f40f74b3d85860b0405d47aba3260b4c3d54b3b8542))) (q (q (ReplayFast.packedGroup 6 0xa5c6a98c651aae456c1478d4b032e2c146af84d1004608942ea8220852f0a3c6a582e91ab60a5c6ab90b9009e305c6ac50b9851e352c14f91e6829f03e46a680250046019c0348d55029e358214bc28f1a96065c5828d5f09a2013405180df0032456c3268d4f223635ac14b887799fa1d0409687c31aca21dc02d42978046019c6aa82a701f235341478d4b0612479a0a7c47504ae053c20f40f981f2356c00f82971aae44d4027915b22d642e46b58137004a00648b891668e4f412c6b440f981f2354c1478726852f42e46b5801f009e0a8414b91d522d742e46b5828f1a96063c0328b051abe0134051845308ea11ec23787411ac2359c6b187c306ce13448d583aea2cf0cdc9409166a26b42e46b580f921f3354c1478d4b055a479a85cc0f91aa61f3c85c828f23de352a85cc0f91aa61f3c1478d4b01f2354c6ac82e91a76356a07cc0f90287008c11240f98046426c6ad80f91ad217445828d5f1ad611941478d4b031e019402680a301be0094011804f18ca355c8ad8221199a44b405c8d5521460bf40a18511083e358485c85511acd03e61478b05026e179407c82ab024d03e657c8afb0bb21a6c07c4b05851e352c0118b051ab60ba46a9913504420f9c8b58d62960b44d487c801f009e0ee41f691dd1ad202ec156829f160944d601280192329448605683baa2230a3c6a5801f009e444287cc02521f20f0a888caf701ba356c8ce916ca1f30a3c6a580a301be0094229847708e211ac6b38d611ac6065c0348d43222233f41df90f91a9544461478d4b08ee359c01284c7077e0fac6b250f98c9a0fac9028d4e852f007c02780bd1a8602ec2378d62851f013c092428984ae438412840a3850a008c1108285003e013c6a982891aae47546a982951ab60a140278337052e35ac23a8d6108f2357c1b3847b1ace43e46b1828f1aaa0a246ab82951ab6028c06f82f90612353428990b90ec61d9c85e81151a4e357461891ab234943e614b8d6b009e11bc8d645438ab206346af84570cb635a41fe85431ac941a66ae8d5f06c6115c0288071078a350c027847321f235ac3268d4f01aa47548ce91a9053e354c6aa8d5b0b92062c83491d0a1f3013c2399091854247522e7c5cf18e1360623c804f0542405c8ea484d8b76170c6b483fd109934ee06a91349a1f0a8487c47cfa236355a122c29304891c9e1748d4a8897112c1d745ed81ae0172027cd811ac61f3c6a9804f08b2359c0d581ad1bad06161f58686809f36046b181852242353c0278d5b035206940d68d4b1a1e359c39385ed1aca131c08e87570f5234ea2f6c5ed2222357a393c5ed1abe1f3c6a980a9025a35941f591d6809f36046b18d43231a44846a785ed1abe1f3c6a9804f030a02dc054829516321ddc8bb8d4b0356359c2ac920f03864244393520f815202d419c833b0596355a393c1ab0e4e359a902c12d1ac946363e78d5300ca35340d181a51bad44863e78d53033a067c6ebd1e71a95350e06391448bdb17b48c64c19878e28e22f6cd811ac6115c2f68d4b0346353403281850f9e354c027819d1a9e031c0d48d5b052a430c85e81ab1ace02dc05a83c510ee359426283b51a8616ec6eb45ed8f9e354c2f684d11ace06b48f34877878a0ff41fa8d6910ee35722f6cd811ac630646a780c708ae1f3c6a9804f030a02a48bb8d5b034a353403285ed2242430c85e83b523e30f1402e51218f9e354c05b8297051e35ac8b88d548bdb17b46b287cf1aa602a42e190e71ad130663e78c191aa517b63e78d530bda353c60cc19f23cd17b62648d811ac60f3422b87cf1aa6013c0c28c19018e156c09691210eae1d443e187df0ffa0ebc1da8d430916140c006863321860a242f64d818f9e354c8f88d69240a3602890c12d0f9e354c89091e6a40b47c46b487cf23e708bc6a942ff87f602dc05480b505922cb425182ff1b4d47c61fd918d815201728bbc7cf22db0ba46a941f783ee095a8adc0c5228b19346a75121830a06a40d281ad1a96343c8a28d66a22302dc054909187d6456c02c47cf816a42441104727815202d402a801b0e4e08846a947279aca19346a7812d1a96068c6a680a900aa00f46a882950e4e08b46b44543898a2f8c2a187cf0f811c9e6168d5d00ba0fb41fd8d5f1ac6031c39343e587ca1a1a5f7c26d05912c165f78d6a8c9b2c143268d691196354411890ab1aad400e1f38ddd20053f5e32d8d6297df19746ab4b059aa619346b48b051ad62fbc6c0cd811aad31e61168d5097df19348904b059aa62c148c68d56960b0a848bb464d960a35ac8b6864c8ff70d945f7464d9ab231e46ab45d58b7645ac6b182a31aaa0a746ab82ab1ad6013414280b901563f5c8e887fb217a193432e861b1ad235842ea8d5f076a0edc1e283632222127a8b5c29d1aae0aac8b551ef853a0a7c6a991e785d2356a8a7d14f1ac503ce07880f2a3c3196c6b451dd81ae358c06a8d5707da469a8ebc059007a354411590811aad475606a80baa3a3019c14890c2a35b0a241478d57235a35528e7c3711ff9469e3308d68983f46ac063805108aa01a48d38d5703e2307c861818b031a061c6ad8d671a9a01b432f8d6b19ea29128e1c31918a1469e8d38d671862346c6ae80d5018e11548af80551aca006451f87db217a2f4481e8d4aa34f30c468d80c708aa156424587db217a) (ReplayFast.packedGroup 6 0xcce0bf8e53066522ae29785331155343e09788ce995f03f408089d498bb174462e46af87323d1a2f4c5e90d5e41ba225c4610895325e6bc8e9498f301cc6b78e5d04c239da632c07304ba2b325c5cb8b0775250e0118027170e32841d247f589c642921f0d0d507c203fc081894287c325ec07e8ac281270334049426d84da0f8204ec4ff0fea1fe43dd8775075e028404e81be983f118c2ab84c5075e415c27f4c1788d2105a459c12f11c222cc4674bef88be345a5e9c0b71a8d01060bf804102f9299e07481528bff03f40988a672049103e2ff840e83e31a1434681f08b4b081c2d282e4974f00f402d4b5b991e16d258ec4870cc516861c285a095a70c7c0be45a5a05e1692223c631088d2af607f8c98938303fc08089c0937f26fc4f880fd157926fe07f8101137d13f68b08ad309ee13f45cf4b1388d210ec20d4b0580e211cc6974adb8df61c241ab4ad3a2c22f4c8b084f1174d265e3188bfa9313066c7ed42398472265c4bf84d9131108e6569823912ed2b4e27791ae94931c4c18e8cae90ef0c7418a815090eb190424f426384c60b7e26582de909b18fc2db47cf863e0524824827102f11d9e254838509791cee0d6854e8e4f1904041464d8c822922196c0c50659191672b815f1aed175618e835a8a93116406184250a2604fc3b38765022a1ccc205800700f1150e37e8ad28a3b069456d4453818e2c72225c3651a29103e5ad851c87630c2469b873b066214bc04043758ad62baa151c3c50d0d08762b4901083e31904823404f854202ea00fcccd222a0a02006c1f10b76112c006821d1aad0036225801f1ad600346b49017009e0dd46b1846f05450dd600691a683e300346b4840f06ea357c0068d6903e2354c2e1821d045e355a10ec3751abe007c6b5800d1ad2405c3268d4f009e028c150821d1ac602ec6b08d4308ae0f3c23d83671ace0ec42ac90bd0fb6122c2038d1a889700346b4840f81aa035c8a74375801a35a400f8d6b1b02355c1ba80d720cd0f8601e912e86eb007c6b58d811aae11e40068d69202e013c151c0bb055647ca00fc00d1ad2007c2dd85bf1abe3f5c147c0d72005007e0068d69003e354c63c828f1ac6007c6a980d72266355c1518d55162635646a582e91ab60a7c69d42a385362fba00fc01f03e300346b4918f230a466a00fc1f11abe11940068d69051e358c8398d5d07960d8c1d890bd00a219143268d4f003e013c2ee82a30242352c88a8ccd20f606246ab8d551ab6456c8e842a38c8a00340f885dd199a0a8a196c28d21850a8e0068d69051e358c8398d5103e2357c2328d5d07960d8c1d887bd21ae035c80b804f1aaa466c0f1919d053a11a46b082c904b209120f8c1f108d6358c147c00d23c107c60068d69202e007c0f88d57045e08c46a98d51007a07a4014836b06ea34620f8d017009e03548d491d5233a355414f8d531626375a006c32d1ad600346af814f87da049e869801d00b500361968d6b0546355c0f882971ac6350c3268d4f051e352c0c4804d08ae053c6b283fd001a365c58f904b1aba35441f090c3217a049c0a1884d1aa50f860338d550456354c2e88228801b0cb46b582971ac619346a78c1f1ac211d41478d4b003e013c00684d11ace0f840328d4d1a3e147c2a491c306610f863268d4f051e352c14b8d631a860a8c6ab81f1029e35941fe84570312013486190bd024e412c8c08d52801b19346a7828f1a960a5c6b18d430546355c0f8814f1aca0ff422b8189001a0f8487f400d8546355c0f8828f1a960a5c6b184570c9a353c0c48d43029e35941fe800d08960f861e38b1f1ab9053e22b8189025a0f34264814f001a43fa196c2a31aae0a5c8ab414f825a0f340a742a3a02e0cb41518d6a865b0a5c6b1864d1a9e013c6c0821d1abe307c6b042a3a10230c46ae82971ac619346a783ed1abe150c60f8d6720d2358214bc3fb0bd9087623a9090829f0624264844a8287115c1e38874824f115c02e89b300b602ac6ae801b078e0d8c11185bb076103e61b583e081470374687401f804a2c146af80f91a9a007c229846308ba0a8c6b3401fa28a08741968d6b029e0a5c6b3801f0286049c6a98b051abe0a3c6a5804d0146037c00c818910ed0cb600c832d209a355a196c1272236354a10ec1271aa60a3c6a5821d1ad60ba46ad829f0f9d087609390f882870a5c6b381431a86456c00f8d631aae02e48884143851e352c0a181892289050e0938d53081e356c0a1829f055a355c88d8d6a8287050c1478d4b024e354c6ac840f1ab62c146af84c91aca03e46a6804d0146013c89690d7043a17546ab8341192e0cb46aa82f9223e096416345d5845608bc3938d50881f0a3c6a5812722d9050e14b8d6701f2353401280691ac211cc0a142a39ac2050e28f841e824f0a5c6b38b051abe0a3c6a5804d0146013c09380b905460aa414e82ab1aaa356c6ab8d6b00ce06548ad8741022a103c60b8d4f028613242a4856b1ac9050e0a1828f1a96049c14e8d5722b60aa46ad81950ba9305e0938143052e359c1518d55055635ac03380a3053a355c8ad828f1a9601341548d5b032a1d0408a840f0f8e1dc405c804f067617540ca85490aa604640e1440f81f235345828d5f0a22147c2078d6095d711cc575401f803e013c05e8d43017611b46b1429780460a5c6a9909b1ab6)) (q (ReplayFast.packedGroup 6 0xde03480368f231b9c3c849db93b624640dd8a0ea1e73e0c7c583c71f2913be87984ef2439448611c8f9aa04f0e0c1c089669ed708bc7ac4ea79196409a74acf6b1d29365e0e7853315e203a47294d918df61bfc13d42cd84ea0b326c6c12521ca06741ac4b278d3e1a4c85d8d9686f31a2c1bc4b039b2235fc6c68ea686472c9c1918b02a23f48d45f4511d821e003288dc1cf010528f637386e31479445e0e9857aa22b0c7c5cf5113872e212a888cb3d03a20c6c1ad4d678c66359a875c59121d60dac93643958c7e0e52882c0ab0172128287fcc710d8943e664785b0a1e7482c4f950ef93ba06d40dc8992a1bf2e9c58f85b8a1ab14ec5fe4ead8a561c3231dc31d21bd1636054858c873710741cd8089240113ae2a781a70a51137613d8ead04fd0d461a884dd09d62602027c47b009d13a631d84e89fc718cc7f14f6582523d927bdc31f1493022c29a817e8a37073c80c8a49182505a60b4851a8bff06dc27285fe9b6b121c74341d3815a02dc0e94db3a1aa36d421284231b6536d67bd842b1b6943566db8f8f084e3df2849d093030142e618f90b88bc71a6c34f85e2921f24e44874cdd811a1122358c4a915791a8e35886a2907317ac66e4831907220c249cc10301fe24e2403c633100d36be6d78dd2a18319048fd50bf8bf2206a410c631169a33aa3c5c78b2239168e410867d0b4542e6320808b05011e2e3c5882c96a30c6c1af4b4d8dc62bcc3718b4d0cf62d444228962997b0c6465e410b85ba042a2e5c5cb1639424e571818284830c24120509181b246e2079c0f30241422e2548c988b933e2479385c91f3941ee07f81b7043e3782833c0e520cd41be22b83aea0d3144420b50678a2204fa832c4d11ce541861688844a0b720943c7905b20253f1618f808b0c820a0a751c6bb0db5391e75184d11f891fbe0e587ee95f71a841858e4686f31a7434986990d3e177c1bc8afaa0af086c17746658732212a279ca5d09e619922c7c60b0b1e182c36b90498d1e16d242dc85b05dd40ce2ca81e90b6540be8aa85350e121142513c851144d3dae32d86611ed5404603691bea00f4a44573500596ba3432801cdb902c63b8274cd19500363a623c5c78b04c92d762fc8b5c9d33088405c83ba9b3305e4041833084b7096c6cc4e8b86d60f8c8904e858796422a72dcfbf1f8a0f1c7e54e57885600c41e383630286402c1c54e159c2a050a6c3c06300d2361a6bdc4650769271e18b830c80f71154212848b138e01ea6bcc3631af108e627e82389af3014423290be9aef12ec60f438d897600d41c644b38dd21a8425a84b3005134667ce865f1eb1325e01e82170b223462322cd79192e35ec2158e988a93396c72b8e851aee3a2c32281870a91176602a80ab0d2a43cc2ec4e799eaa132473c4ff58cba3d5a7f7c03d042d397659680b91cb93f5e2c181a10af13ab602182169cab39540c3818f1cb139567568e549f9b1aa408191289f4711d420c4f479832385662c8c28990b01bc642486980ca21a2183c1a5060e42b2709c315061910ce10284329be30f846f84c019f4630047954df1801a37c47098e110cbe385274dcdf100193a567e6865d1ec50cbe1978f709cef0b1c7ab4e5d81ba128a3bec77d046d16861c292190b41375e0d3847320d600948cf4d978d261a742ed4d81811619049004d738c6233aa6b7c4752181178e5c585e299d717e44134ac7852e11424e4cfef200926fe27d8134934f41cc67549759e023d641158f26924324844d389fd01fa2b221cacae9072924fe4df8975020624fa4a3d0ef2009247e48f89c901fe03f4563491f92fe247c08189469ad70c8c54d4d6985a6081c54e4d678c522dd26b2cc2108a10a5670c8ed902523a0a148c63112d5047e14a82911e3103c6078811e92bb25748304d63863a49c2132c62f04c92c6e0d08b1a9503008c5404b23863a2c8a6b0c45d222d13de06e84f698271c4c60941f18a6207c260cc4571831357e06a914a858b03741624c0988d230226aec47522e12f960958be497c713145f14bab82ba2eaa5b7c70f16dd26be0d189ae9ab7034480346838d4e1a0a335c6e50cd5045e1e3811695b30c6456c4b3186362cc254ec62b1539205e31588169503006454042d98dc60b62430c63710c110c631c843084d318e41344d59a2562a3a6abc213042e07ac79f4d55819a316a6a9c0cd22a535460c78e9a99e30f2c67847678552089a336c5870ece179c33685a09a9f020c2f0c6411fe906be35d91e321d606bc2f04d4d8c1242126a5d01108da02a42a741598342056258ec633163906ce0d9819899c747d420f4a498e2614cc18e8ce31491351e2999064957b1a9c55e4d4396d60162609c5332065304631a8760973f1ab488244b78c6a12da5a3cc110c8e304a209c52d0c7a104c1cb844e89ef11bc25144e980ea3f9c1354351975213dc4c5413d86a204f45a3897709d22e7a63ccc791ade35ca0edc0d903b534ee08c82ee8bff04642ff4d37999a089c154830c94bb17c452e4d2f840e424c80942fd9e320bf478e4c998d4e3262424c6b30d471a8c8894827840e1e022e5c849104e172a690c0310712348403c47818d521e0437788150f2e416c2d14d1b820229a23b3c4d90ecd22ae7748efd05d23982199c2ad035a22ac19981ad055a11ec68bc551029a0cda68ac189037d) (ReplayFast.packedGroup 6 0x27764ee90ef036e2cd2748c05d00b6429405480190242372e6e58129025a38ba6e5cdcb025e3a42749cfb1025e04b471891191d253b3e37f86fb058e31348d482809cff18147ee4e7d94d2080c560444d80d601c42264be997d22f6a167c631059d2b2e56585509cf7080c3c84d8f94ba3fac81244638e9a1eec268846321d2451a0aac123024a00640aa492585720afc4924d759b1e39f473f8d75192a39ea126c24d1e29363e0968ed31b1e3b3c64a8ed094870afc521517980ba016c05590e2a22f02e48bc4ef193da0f047789116986f017414b80d319ad076e0ed80b5186d4696666918f04f10e9600c83a49f7b0a7c4e34ddda39a3ef402e4bb180ba035c5d84c9387820efc0568ddc94ff33b40bc4a4d8dfe1bf42a181810336324a49cc4851271291e5238a4d14fd3e5e3308f96a33b3c842318f28a337181436c5195965a422228dc4d70a3608e2848c28121220a0a8c6c63f195d460e5748029041e32822cac63f0b2a08342db5181a1b211228bbc6e90a5a430282fc5390faa401a55fc5350c7a2afa2bac5350ae92a46548844c82db417c0b6444f889e126a708c00d1d360984708516d8ab22852491c205040e248a8b5c6fb0e120d7a4a6c6e70dc625327eccc1d0891208e3528822994b035c22844f9849613e2651c7210891218e4318af2810f14d404391c89877022c18f853519d230ec0bf4c9b8a6a021c8e24495892a41c2636d1fd066130ee074887a984747d443d92009567035c838462b8d1a47622fac02723b5111e2fa862b088e2bca439c6a510e513061c284c093d718c43198ab2939b015486491cd007a006c09d803b0dea00fc61d890b0dd6095464d8ca30dd200743799201083a329461184271fb231b40b089eb047e27326f8c10f1be1176634685d8a223029c888439b803a0e6a57dd10115f543be19c90ee927f056c49f5167921618e46fc5161830603a4553515b857213a277cc0ab1df20d6a8abc6131a1909ae15c826a99eb0c747d348e3863e238a2f1c0ad19ea178a8a9c65f1eb501ee061807a9d2b3a542c1514f8dc62f828a5c6e70dc62c1a892c6290c6625ba5cbc485172d448635685b30d2a1c32182c137060943de10f8bbc9f7b03541414fab8e160a0a7b4d27906820c326acc1971ab1323629c8c8c9b0318a47b44521965a14843264d7da39a0a5c2244d6593663592509ca13214935963858709239a35925c1d1cd014a09fa049c0932306160a4ffc03f203e35f2182c2d7060927c66668e728fe717e45db42cd8d721fca021c0430599187e3198b82880b101430f483193fe27bc25689f08c3f187c4188a5c93ff12ac25489fe85df1f843cc82ee8fe71fcc2de4a1390b23eac02a4a07942627ec26c8a0689430ffc23484a08ebf162c323875e8fff14d46c047618ffe3a5a167c2cf0ec13eee00d808c9f730dfc4b54959a24e25626f7ce9b1bdd21b62869120902320444364fb789be1ac27dac0b904453b8e7188e9302523b8a7d5c4990b053d2e31a86311261113e903844e9b773d2c782825f1b753e9e37490f69f4b3ed47d38fa507aa3eaa7dacfad224a3eba250c0d7094112ce00e802700e212cc20d4e85a3a62f025f6cbed17f9396e72d8fb522963ef41e68fb89cb7396c7428fbb079e3eda8a5c3d307923f0a8a2c5510af53a0e0968e82a26b167c72b5125878e3ea27d3c3cf07963e9a148c63305213ab63748eac92ab43bc4aa4be9a24a2fa2899c647180d29e653c8524982f305c7ff83fe962f1b9c58b511fa2662fb42f3911e97db2fb429d8bdca2672ff42f38bfa9d5307dc13c4b8b8dea1ba437980131d522e2a897ce871ee20ba47924ef981520cda722c5830afa0374236849e9c6b087c48d4bc581c22f14547495f9c8a3be471a43a5804a0e924acc959090e257a893c489090a25a2751c7111d45427684e85c10b863e3284ecf210b7e3cb284dcf951f0610ac6dc4f359e6e3cd41e38f3aa0ab00741df4fe1843e2c0a7e8d12721360d6a7b4c63512692e2e228841a8ba7174c5c541d5815602d40ea4e9588da15f2608ce951fa23da432f8fca963b13447c6484f8c0a4212334c84f0cd12af61c1883520a9168e31886a7040a30442d18abc936f03fc2d0c5e70b0e1682471c6e90a5e2e7a0a5c14b0051217e7e2908918f619340f5806f00960db46068ad90faa47da392c2491fc119f633e84c088cf121c3198b1d1bb6238c3348467051a06343924849a1b230c4141478f8c521e22360c51f034e4272315c6e30c562122359c351136e268c4db8af30c021acc360885f0f1e26dc0fd8bc0a257081c8a049b78c0218a44db51299326121c4b650f58b5e31ea521c2b91485351e7e29091217132be14091f9050529ee02e90d9214a29ea486c90d195e2542599c2250036016a52ccc7b152219324dbc6e321e924e62448a58921f24e448789b693b7276c90191b516651fbe18d87ee928700844a14a3f818e28fa507c0c7141d32868898ca084831c4c6a341a5834a090265ec52f19792c6e06d8b1a9503009454051138b26444a6c3c0651b0d43267ec90c882771bdc379828302760a027ecc01902ae1bdc37a86eb0dd200e401d9092876306941d848578e1e215a406c1931019045e0618116835f18140d747cf85ba1f3a632c2b118c9250e00d894288a706342294a3f88ae28fa507c18d1fb1))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7747d385710faa0de42fd40b38046433406d853501160c7c35680b30e2a353c6ea88e3233e139c01280ed8222424a059c023219a036c0a591130165036e32680db14c102ce29a834501da008c86680b3083d052e011860b23ca43d46a340ed80460de46a340b38046433410a87d48047022c29a831f01660d24011820f041a16bc41e8c7b08d216540e581c5167a02ec8448249029606040768025022103b618f8535011602cc011820f041a0d242d7883d18f611a42ca81c5167a42240e580bb0492052c0c081cf00521ffc0768a78829731b4209814a8b2b008c18f8ce915ba29221a6c6eb23da41aa011c53501163f140118ce9063e2924074808b0a6a18fc61d8c230b2a05348c64023863e18fc356834d0d2e1a3434a86990276079c350802310f606021a4c0b3011614d418f863f15d2444c8c18a7700322cc42dc912115b20d2461d40b380e2029c059901914c129de889831f2306232c67480e914912986326883d0732128a523c6351cf5169e3539210891b1234326416d81fa40ac0db816c84d718d413542e385c6486c3ca85a70cfb1fa433e426ba4b2080c3c9817b04d528b67d08b1d1d1d1b4e72286d31df2127a350c6ad0b6e1bcc3504a119bf2111c48f46138c264012214c971090e266215dc51f184908ee399842908be01a405f8b53163206f40ff823b05763fa2352c6a514c1281e7088dee8667282419949c18a22151a4d8c513101915fe051847b0afd216e1098cad0feb1fd47728a868feb081c51647878d7649ca0fcc2490496139c0fc8a588da7073c299870f0482304c722846d1b4e462c43b8783029a034472946558d76466a2ecc2d1043e216c92c43bb8b22181435d926d20f202e415583bb23c517562f882338572087c11992588b331aa46c944ef857213ba25bc207096e496c3c344ef8406132e13284cb14ed0e7e0698c2c86f3083c1068028852b13bc50342899e6e131c737422380a201a422e90c28423088c10882f4844747340d88db1051230844d98f711eda00c42158223052a38646418731217a1ed464383c507fa0fac7ba8f6f06c6372a111cc211ee2429401d83fd00aa3dd406a837884230844111828985123dcc09791191c31088e108839f01ae3dc48e6822301aa2aac6d88efd13663db4614842b0e621ed42cc90a507fa0fac7ba8f6f06c626c22ccc2110362055414a439f842247346d882231dfa017402a803f00763db470c812f1ee6308487383eb1ee23dd47b783631a65088e10880a5007a015406b82231ee20de63308f5085133a0c7b94223807a015406b8ba7042247341118e9307da47047b98db11ee23db464a8f6e8447412c7ba42118422088c01e8cc3174e015405580ad0512182435d83e30ca90a265d386090d760a2436b871105e10a265d3860919861aec1f585df0b32325a111c211044605541448e6306f2138c02e805b0156006c1108b5a86f30bc44e081550512398c11189b30422179410486d306f242ac5ad4379836217541ad831b1da50a264e081550422088c2f289b30412308436990170d7616ec8e681b10fea429401d90b1162a0fac05583790bb2177c2cc839f01d20a2413c8ed11422291c850835a8bb3179401d85d90d761aac85d80ed194d291e523859f04623d7a508cdad1b763d3c7a691351b45270611185e504221aec36b86ff239a1bec0d8870f0e22334c2e185430dfa29fa2e1c5f913b5088e10882230c121b547484223842216ec8e68dbd1e1a088c7b082611d26170c7d683eb22b9170e8e68dbd184226cc7d78e151f51088e8e68dbd042206c458a80d51dc638c402e8055025e058c27180191f62308481e8faf1f6633b42ac8179138227ca108c5c30daa06c410890a500ba016c5d380ab0152006c00c822302423b8c5ad8e628423170c4d986d5042247340d883eb1b362cd46c187070b7202945084d9b863a0bc26c1c5c31b06084c36a8211239a06c46cd8b1501aa05e402a8ced0036398c771916316b5366e0d88a110421360e10891cd03620c7c6c180a5007a355c59a4d838422170c36a8c2113663e940ad91cd1b063c247838d9b1e0a3c344e78363006210ac39890bd0f6a372e0a185e70715360e2e186d30daa08448e681b102aa0bc48d285d5162a3b8c5adc22d1c0a04a47354b35830629fe0bf80e9194d170e10891cd0362170c58a8a1185e221de38885d48b8706c453f8dca8423084438781b10b861b54610850700ba02a402d8019024202b485282f1222221da2e1c155021e372a108c10f166a0bc4087821116b6006c112803d007e1c440d891cd0daa30840aa8ee31cc6360c18d835b21020fac8768a111c0a38b40068e291c56170c89a4a1187c228446fc4d83821e0bc41088b5b007a055473181b10daa3b8c610801b044a00fc38891cd1da616d42dc869d0e120d6c8b491991ed205446c1854f045a3ccc8b68f3090ef00f401f801d0036473405580a9015a0354029835b077a1c2418a887721be093c6c186511da12d6e38881b1239a015405380a901aa04841ad8dcb0e120c6c43b86d51366360c5ad90f904252d6e5ad86511cc737d40948e6284231c440d891cd0046006402a805b0156035406b835b0e120c6c18a8211049e2cd436a89b302aa0fac2dc8ed11da719440db8a269da33c247798f071b36398c7828eef1b5a045a59ac1551b95) (ReplayFast.packedGroup 6 0x2f40548cb719763c7409c833b13ae06f407981191cd1029e0028f1f0006034c76481ed066a035c79280bd02b6029c75880d501963c6c6cf8f67006210ac4e790710e661ddc32f8f2d06663c7409c833b0516235c0e08b21095e156c22b8f2707d63c82053c15b000a3c7c00180d31d9207b434e869301ae3c9405e80a9196e32ec06a80cb1e36367c018842b139e039439987770cbe3cb41998f1d06760a2c0e0848101e60de40cc400787ea4292002c00513663c9a002c0cb1b3e035478d800301a63b240f6833501ae3c9405e80a90ab6029c0ad815f000e3ac479180e5215a115403d82f906160004002847d1e31029e0a780cb1b3e000c0698ec903da035c79288e10ef21f7c07c80a706d60db47908f23084a28fa07cc0d71e4a053c0698ec9000607b447087730e5e156c0658d9f01aa3c6c05e8c3f00f203e4212836d1e4507b60c581891e3a03c473440a78196367c00186930d3e029c65b8cbb005e00b47748e0301d607ba0a7c0d31d92000c34e8693015232dc65d812d01e639a2003c163000d03e600180ab014e0964130825d1dd23c640f6804b2502093a072c0030d3a1a4c34f80ab196e096412e8afb1e31033e22a8f22800f09c4701400381ae3c940018f2101aa3c6c32f86611e5a053c79540038196367c03180d31d92035478d80031e4e033c06b8f25017a03e478f800708421094791836d1bb20aec2888eb102be061c153813f01be039481e8e68854f115c028855b0eca015c58c8771056e0702003c0d71e4a115c0698ec90196367c0018f27019e0cd40548a3f0fb61f6485e87c90e5e320c70182a7000e0ebc26488b51cd10a9e0658d9f01a63b246418e03017a02a403c82a702b6057c288810d94ce3ac207cc0d31d92032c6cf80d71e4a02f42158031147e1f6c3ec90bd0f6a1cbc5e88b9100f239a4701815b2035000e06780f91e42032c6cf89b31e3e035c792842b0005039e01d810c8007034c76480d71e4a115c19a80bd015216342a285530a22122c3ec90a30f921cbc1538d611906000c7918e030a3e09c40738eb11caa04fa153c0bd0152320c03c8d6106ed07ae3308f1a81f3069406780d71e4a32ec65b80ad03d60fa42e989ec819f03e406741eb8cc23caa07ccf2901ae3c942ac841e819f3ca40678f210196367c20f806300a2035c7928459066a02f405680f908a61f5c2458421084a10ac2478f2281f30d2406b8f2508b20cd406a8f1b05160a1c78e8f1909661f6c3ec90bd0f921cbc07c8f2306ce10945d68bef0816134475885111cd20c244d740f981ae3c9405e80ab0aea2d5c77481eb18fa0a9c12c830901f201f22bac421085615d2259c33501ae3c9405e80ad196e122c3308421084a3cac2598f228aeb3c7c1b68fa28ae3197c79644e79f463cb2259d0b31f4645fc2e684b2891f49d478f40cf9e52123c0678f2309ce069207cc15f1d61033e06b8f2508b2033c3ec87c90e5e03e40d2c0d51e3503e606b8f2505160a1c78e8f190196367c07c8e8b1e3d03e669389cf0a22144c0ad81a51d61033e19a80d71e4a02f424584250846367c78f80cf1e360a3407c448f891e14860658d9e89cf035c792865f0cc23cb42e78f2a891f035c7928f2908b20cd405e80ad00c60554734804d032e1f1c3a087d70f52122c210842b084a3c7c7918fff0a2214fc263844d94363c9a20fc0d31d91104e6768eb081f3198479680f91e550cd606b8f25015a0f1419a8f2707a60f3478f891d1e410de60268e6886ef380c1388f22866b035c79280ad066a0de479583d506ed0de619a83c5024e0d261a48f2c86ef286c78f435d82c62c445a0434981ae3c9406a83458cbe3c6a19ac3c501ae3c9479083c7163e3c7a13fc0d71e4a02b4210842524ea3c8a138c15b02be3ac4074914c84973ac4123cced1cd108368198fde83f325dc0dc891283ef1ab42ba41dd857208142fc878a838f1c4430588708297176c2ef847922e1044635d850e81db1aec36b40db921e256c4f180fd154902ce31f90de812b27744aa40298d2a2dac31f80290b620e6486c86f700b2423c055824704fd00a637a863f012a02cc2d78271005102ce37b86990d2a1a3434b863f0d420e6442440958d2a2dac37b80230c7e02cc140809518620d72059d1cd0b5e1bd431f80298c3a1142011c6ad063e022c01180b319d2292407480290bc237544718abf154e079c05a80b71716095c8ca4029816633a418f8a4901d200a402390b88053036c37880b319d20c7c52480e900da022c356802906f20e5c209883d06ee0c2c8f68d0a805302cc674831f149203a403680231f8a04442738c8f109a0e5c014824b01d904467e2829b063e02cc52480db0de2008c356814d0a4207da06dc0b319d20c7c52480e900da1a3c06d8fc5194230c442640ed989a0cc206dc0db016633a418f8a4901d201b40458379072e104c41e80ed23da0cc2076c0b319d20c7c52480e900da0de488986c90116104c06d8023028e07e438a40db8d1e2dac34980b319d20c7c52480e900da008c04590b9211208341bc8c4d14b2104c5968fbd066102ce0458535063e18fc35680b301b6009c012801d082629642bb86eb01d9036e059808b063e18fc35680db091e15dc84a8a8c81b7022c31f9051016614d422680db08e602e40e38023222e0cd442f40db839a071c18f863f0d5a)) (q (ReplayFast.packedGroup 6 0x39a40f6910f1e5107b60618459098e0ada050c0a10009057e3708f2881433c8479380031c0600bc1e281ed08fe09fc1fd8f1f1e5612ec0508e6902be3ca45f187bd0e8a44fc209415f96361cdc0af40a19e420d8c0018e03097601440d8802d00c600bc0008cb51972038426482eb1e52068417d90db0766028484e8a8f178a234c642874f0eae0b5478c87b30ffa078c1c685e90a010bee25d802d0f7a1f043d987bf071213fc216856085d72f9481f8be283db3c8479380031c0600bc792801102b60584758825d1cd20bac5758f290aaa07b2175c0031c0600bc2a981ed1e52009628f8d1f004a40c20f6c457032e07b212ec19b173a40a481080ef1e9232ca125c0031c063c9c01780bf031a058c2ab8011037e09fc3ba8f1f217a2f8c12e40cb90161eec22c85551e4600bc23884751e423cb4262865b1af6171c83785030c921b0c29e836910d22172008c0031c06032c008405f81c6104a008c01100024524792805f00220db41258421007e0e8c1fb8f2b0cb6139a125cf251e42115c008824b1e4e017c15180c30006380c016802f000201e43988735217a1d1c3ef8107091628fc2aa84d91d923ca41da8b0516aa0fdc7958661213a0a8478d42a3879a0a8c790405f8496004479280c30006380c016802f00023c8c21280790e621d1c08382eb078a017a175c0110006380c0168f251e4e3c8c21280c300f21cd43ef84550002122c26c8ff722923c82125c9b300233c94039802f1e3e00441e283c71e421a1c2248171224d00467928f1f139e1cc43a3802f0006380c0168cb905d63c9c00884b90496041417d8f2107d60bf60b8850a85f7273c39887b5217a1cb4215806300a20d8c60c814307161c5c35a82010bce18c416a88228497000c70180cb81c2038c1254011939e1cc43a380c3005a032c008810685d7273c3988747018612ec467801101950aee21b82b2856f018c0018e03005e0004070819719fa2a3c142874f20221cbc6418ec8847747ac72f89ae802b06240018e0301c201340b180bf005a01a40178001196a32e45a0835d0e9e1d443a985530e5e1d143ba8c83020a10842138f1f007e0fc41d18a6306c23ca411d8014856711a400083f9093d0ab60018e0302ba038c0178f27119e09fc78f42a7800242bc23480031c061d8c26782a71e3646a414f82fc854f000c70180e3030e1d8c09f8511000242bc1538f2d055a2e5479042ad830e0194028846506590a9e01782a1055a3c6c1238f1c84ff0db401f83f1228509c60018e691c06038c01790731e3e233c3a1874d1e5e09768e78f20848f03148e341ed81c21344891914683d72f8c19f88ce838313441234171800245240b881a580020fac02e4199a1b2367a0b8cf1f1e4a3c9c1e980031c0612ec017895b07da3cac36f815f8c0225fa0a8c1eb1e55053e0009148819f108421e80cf091504760c48d15099203cc3b8410d87c6277a085d0731e3d03e68398f2481eb0a1405d40f38f761d341d78011023903ae22482fb187100c62ad85551d92413c794402f80623c9461080311e4a00bc76480eb0ade3ca479390731e3e00141fd83e71e563c845f187bd0f6621644658e03168a3ba2075c02f1d9203ac42c8e0281d73c9c0188f2520e63c7c0178ec9000204ac25d8e69033a408407585350a5e05c475880f31e46441485740f3a39a367c2138b6d0a26151c79440eb81f600bc7648f27025639a48108001033a3d0c072d1cd19da0602018d1cd0061033632d8f2c806300c478f8001080d00c600091f11b3e033400b8019007a00ec7748e0301d63cac2cf80051bd210ac018802f1d92039407980f51e421ed41f5839109763c9a07ac42b018600bc76487310fb6273c245815b02c2154c4c48eb081e710ac018802f1d920eac1b18e57071642743d88b3b0f763ca460c84d101e344dc73440eb800201741fe83ed1e4e325479040e588b611647968b3b1e5100be000802f1cd204a48588e02819b000402a40cb88563482017cced0002000c701812f005e3c9a03ec001005f1e744d98f1f1d62380c0ae903d1e5200141e283f907d63c948ce80c70ab2039c003d1cd1b3d0016000805c800742c4000c521000a3ca40698ec901ae3c942ac8459066a02f403180cb09161f643eb87dd0e5e1ddc0018a0f00f2000401784531dd2029478d82b300f9000e0038e0301a63b2400180a902b6057c08640cb81ae3c94215827f1e3d001e06b8f25000a3ca40698ec90ab2116419a80bd005a058c0738f1f04fe184403c40038a22001c0658eb10006367c0af841e8007000c28880cb1d62001c0ad80cd1d92057470180eb05d5032e2908003000e056c07a80a902a2034c76481631c0600ec0854007883e032c6cf80d71e4a0014794845900060cd405e8559031a039478e80f11cd2039c78f80f30a7e203c3d487510ef22d040df8e03025a001c79340f3800a3ca405684d1098e113479040e7885618444e740e5800a3ca406b8f2501ca283c19d81a481cb0014794818d01ae3c942ac84590ee2202c2a040a780a23c82002c0a701a63b2400180cb1b3e00140af81631d62380c07a80e6800b001478f80d71e4a032c6cf80a70006034c76481ed139e1cb402b80e501e20c1c2a28e6920ce3ac2072c0d71e4a032c6cf80051e3e273c399877701aa3c6c053800301a63b240f6869d0d26) (ReplayFast.packedGroup 6 0x29143fd8f1d0f620d4c38b8f1903be09bc12840578002198432d8f1b1e5a0a8461a400787d6001a005c4eb0a8d001e00082fd08ee15a48ac40058016367c0038ec90006380c0b1801118420012005c00b1e420614002400b800e3b2402b843b1e4a10840018e0300163c7c0178cb519720274758806501c6061c0ae80a1014e022404c807100020a1405d81ad1e3a047c1458f1b04de3eec12840a78006380c0038ec9013a3ac40ae818701c60194044809900ae10ec792843f0842002c78f8071005e000465a8cb918f605f418c80a1050a02ec0d68f1d0532047c1738f2c81430f1c22b836300a2031c01a87c72186425c3a187b1217a04141c5814304020b3a04ec0990112069c28f85508113015c21d8f2500163c7c1e38457000e3b2406384210006380c0178f29011206342ac81bf091605743ed8eb1217a070460c409980ae10ec792800b1e3e0f1c22b80071d92031c21080031c0600bc23984111e5202240c68559037e122c0ad815d0fae3ac423191eb1cd1015e0038ec9005e015c79280c7013a11cc04c409d813a001c0028003189e0244050856515a6147c21740a18122313c04e800700061534569852f083502760038ec900ae3c94063802f01333ca40c68559011206fc0ad8c4e811300140448771013200bc0058f1f0eea42f479480071d9200140018c190382118c03ec07d1cd102660058f1f078a0f1c3438f2080af0acc0024007800e00140018e0300ae3ac40b0808d9842004202bc06300163c7c00280031c0600bc6208e6901c20dd4794819700ae2fc4142808d1e4246748a384d10eae33f43e180c114723c6c1e5915f1e5502361f2800480af00146208e6906ea3ca40018e0301c2002c78f802f1e4a015c044c1851e41015e1e38457004b451c26887570f8628e2005c0050006380c0058d9f004a00440b186191d91009615d80048017002c0028cc907e60fbc7928f2b08ea0332005c43d24e900160508d9f007200940028f1f087a0f8c6634005811a056c012837108e2002c75880051e52064c0018e0301c602846cf8f27005e233c3a18057027e144420b843b1e4a22cc044408d804a02846cf8039000a3ca40058eb11e4e000c701802f0002023c21d843d1e4a3c7c1e985550976023427f8505098e1afc0b88e69052a40840ae8ec8811b000c70180e3005e1fdc3a288cf02ba0222012c0a11b3e00e40028f291e4e000c70180011e421314012808f084210ec21e8f251e3e30648058b90804b00147948f271e4213148ce80031c06002c75880e30142367c017815b03d63c7c21e827f1e4a0a8c2aa8b55101a0fdc2888f2b1ade42742ee8986800b00940508d9f087a3c7c21d8f2508423c9c0018e03000a3c845c887b50fb628fc044c4091d91001601280a11b3e0014044808b0006380c793843d1e3e12ec01a843b1e4a0f4c220842100163ac4071802f06e202347748099119e278c3a583ed0f723cac2cf839081333c940018e0302ba3b240d0809907da240c86985711e3502660018e0302ba3b247748f271e3e12ec0008f2b0b7230cc2cf8601176d023601280a11b3e0014045843b1e4a000441f885502a100160018e031e4e02846cf8025087a3c7c25d803508763c941e9842100163ac4071802f000200e4046815b119e1d2c3dc83910b36084c00180a11b3e009421e8f1f0002380c0058eb101c6108421d8f25007202340ad802f1e4e233c01a83d309761d2c3dc8b911e420e44774859f1e560fb40024025804a0074337402598be3c7c23980031c06002c75880e30142367c793802f0002023c0ad88cf0e86015c0128ec908362a04288813f031e03c2012c0031c063c9c0058eb101c600bc4678747030e22cc79281ed035609c2005c00b1e5202640ad8024813308ec7928f270142367c0058f2908e6147c8628f1f0006380c01780991cd2038446787430f762f448878f208133002c79480ef2079025e3da87db147d002e11d8f250142367c79384010006380c0178555012e02640b78ec9031a027406381bf0eea1dc43a887f917ca39a40d1800b1e3e10f4151841908e2029c065400b818e1554017818d037e1dd43fc87470ee201c420080031c0600041e98d0f0012002c06580f508a5026604b80a11b3e08ec79280391e4e155429c80031c06313c21e843f1e3e12ec4f9857b196615e4387825d13aa27ec73482bf0c020bac78d8f2b12063c8204bc0a11b3e08ec7928f270aaa11640018e03005e056c6278421087a3c7c01a84bb07a6025c24587db0f6a1fe41c884470a09025e11d8f251e4e02846cf815b0802313c21e8f1f07a6000c7018035084230e42aa8459026e00bc04c8097018e03247648f1b04ba09bc41f8e691e323ba426381e31ab212940b4423b8142367c0008469087608ec0ad8b9a847700040508d9f087611a45cd80a11b3e08ec794843b08d23c9c0b78ec9083202762ab80031c0600bc1b0836d06e23c7c79084bb0792131404e423b8a3e2c4a050cf270006380c0008073005a028476480bf02c6092c0088f29054e3ac428f81a70a9642bc78f84bb047639a47b285530a9908ee28f8b9d047626bc18c8c5122090a9e0508ec904963ca40018e0302c600447938271035607b43a382ac83db1dd415340a181420dc47fe80a1029e3c7c2388f270006380c79280110856056c0b08eb104ba))) (q (q (ReplayFast.packedGroup 6 0x1d448518223027e0a142898f290342318423d8f2d051a0a4c78d826f1e3100260c780031c063c840038ec9005e2a3c26486191e4d001e00380090111001e00380091e4a156406380051e46117c0018e03078a003c79080111e3e00d41b2842309161f6c1f587b5171a3c9a008c00f07c63c82007c3c5001200446cf80071e4a1564063818d000a3c8c017800106ce003c78f83f51e4e131483787c1217a1ddc3ed809111c1003e0028f2306ce001c0048f250ab2031c22f842309161f6c01290bd20dd002600783f90011005622288751995002601780031c0600147918007031a41cc78f80090aa600546cf916f001d00562138a308013003c00480051e46000c701800708be063403480010936128c210846b1e420144027912d0e5e320c8b78d9e801f3c9c8398f1f000a3c8c0018e03000e0054758800f000a3c8c8398f1f000e000c70184bb06ca00bc1e283e7183e3c82007cced001d0056071815d0a26343c89e8baa8013001c0008009002a00946f38f20804b001c00184c50382134403e8f26802b0f9c1fc8f21098a3c9a004c0051e4641cc78f8365000e000c701802f00120f141f383f91e4235dc7934009801239a40018e0300be002473480151e361964774809f013641cc78f8007031a001479180031c0600bc00080251e32047c14981e31e3a3cb401b861709ee1ddc036806b0aa635fc0df4025801239a400a8f1b050a41cc78f8007000a3c8c0018e03005e01bc0128f2d05323c740d48d311e42010c0f58f2722de367c8af84271e56320c62c8cf08087000c701815b02c640dc6cf4025800a3c8c003845f0006380c05184f70346154c758815d13610056000828b050e0a3478e8f191e5a01bc30b4009800a3c8c8398f1f000e00546cf90d90006380c07080051e46117c01783c507ce009479040079e52001c0028f230012117479084551e4a0f9c4ef8f1f001e06ac77588f2801f000c7018f2709760014791802f1cd2038486c80991b3d00260038f290012003c02b8f24801f042c0078f2d000e3c9c00483c507920f5c79081271e5500260078f2d012e3c740038f271e52001479180031c06000465b8cbb011e0024021828b023e3c6c642826d034e3ba475880e302ba027417f90731e563c7c2cf83651a1e0e343dc874a813b000c7018f29001e3cb400080971e3a023c0048043023e32140d38eb102ba038c0d58e690316001c793802f1e4a156c459811d1e3e04347904009800e3c9c79480051e46000c701804d001201447348f2101423c940868f1f0976108c04e40a180a23c8479380031c060f741f38f1f0976236a047cf29000e3c9c0d880031c0600bc06380bf018a3c946cf8f1b00d600e405190b504fa069c7958b2f20e63ba42dc8f1f0b3e12ec4bc40439e52003c796847b012e3c740c580071e4e001479180690006380c0178001218644b43e387b50e5e1dc40508d9f00d600e4021815b02ba023c7588421034e02ec1508f1b0676070c2a9855b00b23c9439083f11e422e4478f4043831600147918069225a1cbc3e387710142367c86187b5005e234412388e10aa63c6c79284f7216a0fc479580431e3d02860c580031c0600bc0b1801116a6091c0de82591e360ce4162400f801e3c7c0508d9f20e60042050c00f1e3e001c7948001196e32ec05083c500ae3c94236886f1ab6110c05340a1801e3c7c04b8f1d0532001c7938f29000232dc65d810d1e4201440508f2508da21bc6ad844307e2029e18f88750ada1272050c18b000a3c8c034802f0002031c2ad8ef511a21f7c048c15b019e316a007c0071e4e001479180031c0600bc25d800f009a00240288e691e4202646cf8091013a108c79283e711b502760028f2306ca000c7018035005e0e243d887b70f5e1d2420581070a22056c0ae91eb1d61026621389e0801f00147918069012e3c740c582990006380c00780911b3e02fc213901d225902461e290d8801f001c79380971e3a000c70184bb06f6003c06380bf018a3c946cf8f1b007242d413e8f2b00861ec43dd8cf11e420f9c32c8ee90b722d22021c0051e460d940018e03097600d41c683890b3e10840218ee8801f0014791806903160a641b280031c0612ec01a802f218644b463187470f6a435c3b883890842109c6cf8039189e02440ad8259048e233c78d800f1a72091478c40978006380c0038f2701323c7c25d8f29000a3c8c0178001012e3cb45048a451b3e01b421389e101c63ac204bc0031c06026478f80351e5206b4000809708da344478c81b1000a3c8c149809d15ee01b40358eb102f2287c6cf887d084e12ba04ec0051e463c6430d8f1f00023c6c04e83fb0c3a3ba46798785022a46dc225409d9e3619747954099a0e6025e0088d9f000e3c9c7928f29000a3c8c0018e0301323c840508f1f0846025c04e40a19e4a000479480111b3e01ac5228f2d0cb63cac1fb8088813b108c5c84099800201ac5228f2d035a11dc05d829f0689015e79383c507a60f3478f89df1e41001e794800700ae0226008819880af3ca40038001043900460018e0302c60042027c0bf0331001e1fa83f9000e0ff478f8f251e423cac02b8eb1034e405c00086610cb63c6c0278f2c80af405c0028f231e4a031c0018e03006a0d9c22e805100d20004071815d0022367c330865b00ae3c6c7968ee90542) (ReplayFast.packedGroup 6 0x20c0c6423f8b760154105c01b044a082a11ec5f1046b393c6e9812d1bd508762dd91cd026e087411a8af104150016002825284770c741a18341030605e46338f3e846b16ec8e681372162035c120820a843b1794305821c8447382c0068e091e8e381a10ecad717b6083610f8587040e404c416877f0469082e4c58ba917aa17c410f84f11e8108068e68879050507fe18e81f98dea29ea0f6c283007a355a0f5c70714f506fe0df8ea300f207961128227003632c20f1cdf71bfa0f4c6fd41df877e0f040138fb483b30b4407341c397ba2ef45b284a909b647a20dfc1bf1d462f745de9061134107061c28835098106fe7518aee837b28640818bbc835f1d9c8c78356835b040c0808914835345dc2a341a58232373a0d1c20314e5068629d8a0c822b251406485150229067e15f8952833b295449484df14a506660d88e0d025239cc6768bf2832f35d476a8e810252385a0cac99b1fc224620c9c193032a3b1c1188ecc832b08b41158ed683273b0475f822f1d8906460fc8950831f13942764173863e1c1c0b9418da0fa01520c5c6bb0961061e371878e805b18a42f8802c830b19040764171840e0b942d2867d0f29057e0258cd2813f258c04f815f124d027e4a481710d5218a404f8b4d016625844088a5c82e3252485f8b5e82df20b43cb912a82d3081c4a4415f8c5e2d34241894882bb164407a409f92ca18045a68629013d056e41282070cfd054e31c879082a314cc88a40c78c16031c24b414f8d1e19920a2c6fb2122150a0a1c9c9204902467fc809082831ba41a6413f98ba083209bd1852349047e8e08d7c823b164473f41158dca0b32086c03b1425042e1fb8848821317c42e541078c6a322a082c605041103e68408d6300b9012e30283bb2226012c83a40b38c0a02ca07ac6bb0c0a43ac2da40f38c62187a078c6a90c6a1e9a01ac20b0b1218bc169823f0e7e31fc1c387930f1a00d40bd882f21ba10c413286210c4a0c040608161084e0a64230819121a103be88b8b0e81db436402e8b1f1949039e15c82030efa49ba066ca9705a20332072cd2f0cee35ca071c207057e08dc82d877a81a30e0431b85fd040e1af2067c101176903365858bb5108a252a061c0c301cd032e48689b481930b842de40c791961aba062c60501d902fe1aa90e506b5029e4e18a0313a21eac4fa40a381b60f841d6893c81434004881837f16a9027e3518b54813b164c2db409b865643f204cd09d1801025e2198a8904062bb2004c923001102463c18e12811f1c8c2ce84bc811b44640724089807e410a020c91f223900560bf804101a2005203fc1ad1a2d01f618a824906520c4203cc21f0001017e29890a880af2e9c6ee404f90522972025c63f008b44c466981af00964542021d131006f0f7c0d740338c6a120a018c19f1fb500be1038ceb0cf63d12016c647057e13ca008c1190bb1003e6768d9d0c461492004c93104062502003c78110c5001623c846f07fd000e05582a115c10006004814f000e3c9c0008f250012001479180031c0600bc78f803506ca0f4c21184bb0712408c3db85110f7e003c1f68f2b0c0214142a98030801f000c7018f1f000a3c8c0008f250846001c79384bb07a6460459f4007834a0022000cc2120e600241f3846b000e3b240008e69033a28d2000cf271e3e00241f3800102823ba40cc80031c06038402680051e460d9401a80071d9201a4008871b0e9e003a008c0051e460d9421380031c0612ec01a802d071e03840038ec9005e080408480110e8500b60018e03000e3b243d880118e9a003e5f2815e8013001c76483551e42001c76480011cd2002426884c91e523c9c157815b239a02346cf40098012000c7018e6901c200147918f2106ce117402880071d9201a40088bad001e1d3c3e4872f1ac2103428880331e52144c758803702b605bc6cf802d00f2030403f871b1e3609640ef823d24f23c6201bc0071d92066c1e281530032410a019cf21000a3c8c1b3845d1cd2002400883b7006616ec32740339e420014791836708ba39a40048011076e003c3a787c9081a162c6b08755028a2eb41e280031c0603840288069000232d465c8f2d210e192c2e3861502823ba4019871b03ca00dc1218eb0806f01440028f2300d2000c70180e106ce00cc38d81df000e3b240d087c91ac214441e28001004a3c740ca803700860764580856b1e4a0f3479340438006380c01987450e5e001c764802f02b605bc0828d9f03fe01fa01bc339064e0be463b8ae2804b0c24152400f800a3c8c7908e69001200445d683c506ce11740018e0301c20144034802f0002451c6a88ff31e523ac478e81411dd200cc007840d0f961c7c0f18c671e31003e000806d148a001400740118006380c07080051e460d9c22e802f00021ef43e087c90ea610348a38d511fe63ca47588f1d00da2914007cc67210d002673480051e463c8421080091e4a003c78f84271b3e000c70180e1000a3c8c22e80071d9200bc01c8c4f1aa640b40ad8eb11e4e063c1e484c9119e03cc3a1400f9cd203e4004c4210006380c07080051e463c841b38051000e3b24034802f000210942118d9f1e3e01146aa8fe51aa6056c758818f0012032478d861904de09d47938f191dd2132482081e311a500260c780031c06038479080071d92001479180090e9e)) (q (ReplayFast.packedGroup 6 0x242ff8850841737f477d82b9121500160f586410052042c002411f92423742085c31b0e2247344658ba7014a07b4305820b0dad001601491770c820c6c00581eb002a06fc38891cd02aa015c1408283199a0d3c06a84070b1e001408f83ed124200542a3810b1ba2081c5f4411f880e1b5c35d811f087243fa08fc54702aa4734224828f023e260c88f80350469047e79c83e11ba100166ae811f0dae1aec0024199999a463c13d4153895a24fc418410b802a37fc6fe8983011f137c2728bb4806b37e440d8324805345dc320831b0e22430431580290dae00d432091cd02162b1a01ac5f5239a4704900400b83d606fc38886ab063a14d46a780f9001633a48bb808b069e424c8c38fc4801703e429a8015063a023435587111a9e07ac354800b03fe08344a6894f05a61cfc3c6879521ba1fa48cb80350952054c4978931126a136435c808f1539054e4a78153033100d64bc892b12fa222c01a420d81f21c4400a81eb0a6a1aac6a7831d011a002c0ff821302022ed427281191cc907fe10182071a360022005c213034637f43b48dc3027a131c6ff847703f20dcc1b8800a83f311dc50b8609108107ae850810f03cb14d40f1c10f239a216459a41a38406081c4288a3b170229a20ccc4ef1339064e4c985d5125d06360cc8eca830b3a040fe822b13e209e207cc31d0e2207dc0e381f8817f0754113407580ea05b200ac0f9031a081c12180bf0e221aec36b860916aa18142f28015030a084c58f85ed03c607644854185817e1c4435d86d70c12064c0c280bf0e221aec36b85e501f206343048b55103603445be4193817e1c4435d86d70c120c6c10e418d81f202fc38886bb0dae18245aa86050bca00544c28a0301fa40ac168879501ce1d6c53981eb06362f3410e87110d761b5c3048c3681f3005408780f9017e1c4435d86d70c122d543028acf15761b1c1c18b1f1c7103e600a89bd047e252205fc0f9002a079405f818d03fa0834757821f047a2b3c5018bd901fa363a07cc0bf002a07945028ad1130e2dec5eb80fd05a203e45d1418d802a043c0df8015034647340f280bf041a05540c68343032607fc4de8ab1159e087c2f58223047f03fc55d4223937a003403a8a23026e383c8e083fb07da088a0ffc1bf002a47340f280bf02aa08340c6834303260d2c1a78a2514062de407e821f205600343c98075105229cc09b8283187a1c1c0ff4193940a2b445bd8bd701fa081c0068dc31bea01d41748a75026e37b20c6c015017e08340aa818d140a2b445eb80fd040e09120c6c015239a079405f820d02aa064c4de8ab1159e097410f8137157603fc4db818d1bc108f62f59188832700548e680bf041a05540c980fd144a280a0c9c24500fe04dc10f8de11c1a06360968dc4817f068c388860b0dae1a3c11e8fdd0b661c240c6812522d202fa0c6c1a3047a163c1ce901f03461c4430586d70d1e08f43278fdd031a00542c7839d021e015483980ab01aa089c0c98c11025e04b412282350462371a11ec0150346043c30581e503fa08fc54f8123031a232c8a7823d137a2aec5118ab10d4e456a11ec6a9047a28145bd915b14e908f611e85d5135908f607e823c831b25240c68986847f232c0d187110c161b5c00a810f041718fc18d868f02aa2e0c052806f06b60e546338af883cb068c38881e5029f182c0a786d683cb0794109831b0c8200f48d18b8283cb473400a81bf03ca09740878265069e08fc1058bd707c23a6c25b4265802a043c0f2825d00fe055400a820b130e0f84122425d95a2288c5458ace83cb06fc0aa81a3239a079400a831b0c8245dc1068283069e2c5424b825d04ca2b4455d907b15cd099607e8245040e29bc5d082db178d09764de8a0113de145c501423f94ea08fc511420d930e26142f58949130e08344c242539292081c4b5424b845240243b38e12848f065c11582459bbe37f40968dc28347262c5aa81a3048a087c58f805d192605542f680ab01a6089c79a812f02563962122c1a316aa2c7c02e90a50bda02ac113821f1c1638341e98e068487005408742418c7e0c6c02b41ff8e222e7c52e8bd88347005438881a283d706dc4df41a395a2261c502902b0f2a1fa43ad80fd16aa2e8c27a8143026a02845e485ed036206dc5bd852d0b062f3a07cc2070c6e0e141714053839e125a00ac01500a603e43048bdc81f3014c38886d70d762f7200ac31d002a14d453d407f840e068a00ac31d0e2207fc07c8533039e304c1208e952152391400a849f10ee02ac03f40f984860c740f581bf0e221aac67a90d901f2429402d83430a3a00646cc4243863a08ce53d821d8e0e015a029c5bb00a62d5410e824304661832121c31d0e221aac36b868d1baa090c24d8533039e406474a86d284872c7c6498e5a84670874029831d0c7e015a10ec0530e22090c34886d7043a14cc61b421d84861a5c18e871100a616ec34886d70c1a07dc5aa8ad7031a126c1198a711272087c27d821c846717cc119424380a606fc56b818d063a090c2ea8b550be616ec3558a65043e13d408081f91c9e383436581f48487014c852421d9e761d9c07c405395ae0874029860b0417175411f4053a39a16ec02981cf0416407a11fca2514e506362ea892c80a7087402990b1162a035c43b8241010641f2029c21d15e208fc06a805310ee) (ReplayFast.packedGroup 6 0x470414b814f0c1603cc168816f018213644bc8a2512f5030635c82910bca34f474e8dc110663f0408d8063099a13442ae86691032207415a80c110a61ca433185c51af105be8948a25090e25aa0b4c011000a2c7c02d8ba70bda457409e809f0036089479a89590bda4204788822b1ec503ce5738bb501e612a40b48bf5170a264c1038101038105a607986b502d226448c982d10232087c177416982de48520a9c5f117d9053e1f6915c826f068450a411f944e00240db865081db093473284d11e1d03460fc89d8812714cc0c940918742043c4a4809f0522024404984db1c72409c7dc409392ce03444bc4091929237e41038abd01a2259a01acaa920c22d2a008c0110bda00443888bb11456017429585450af500a61f0821f023239cc7378e6d1ae23254738400f8d4a043c00787690dda37e416783e080231c4400887070122088c00a8155239a14cc087852b0e16138c00280290a72159c2a2840700aa007450b8c25241a03e42f281ed056200d40078769046e1bb46fc88730ef500d608780351292094c1038df912bd00d601a8207012604643224093937213545574035821e37e44af89e909aa2dc2014c71100221c1c0488223002a06fc0aa91cd0a66043c38584e3000a024c1f682970af60d3c14189d3001e03b401a802881271c4400887070122088c00a81550a66043c2718005012602d40e482270af60f9c08f8eaf001e04364908daf045a3834262828881db2524053c207133d024e38886d70d2600443838091044600540aa91cd0a66043c38584e3000a024c24884990ae60f9c02a801b002e00641128f491d5e003c07685fb014e0022076c783061d024e38880110e0e02441118015037e05548e68533021e14ac38584e3000a15ec1a1834f03a2407c14184070d8a006c00c801d182e0f0c8838f4901722574128809301da281c562812b18f103b6087890b12be06740d2409393a62524004894f0e7e1e4c40a80931be224ca049c839133d0246008852b119621e405480ad09324512008c13701da024c38880110afa14e42c184991d2a00540a784e3000a4734086887900aa0a5c578801b002e006436b82250d221a4c07c831b1d5e19bc007809120ee2b2c05381690329029e0a980a7040e272a048c4991b42069c392809082a7193c6c48b031b2a137c11684c91d0a3a9207cc9d3001e00240d180f8826f1c440088583093227fc085c8790b1d03b638880110b06126491940938e2200441f3858280231c4400889ff1196163a008c1bf002a138c388814f01da024c0858011129207440e7834b119604dc36b86c50c5615bc313800f040e37e44cd85f11b5d04de38889ff239a252400a814f09c6001414b82911966003c10382531bf219bc4af40ed8126138c38880ec82171c4408640118e22138c008809301db07e41e184911965024e00e901e8023473427181bf002204dc38881cf069e00540a780051196024c4f5800f01d70464490805e812704dc00280151d5e003c1038df90232017e6e3822b1b89003e00787688023073c0df834f0e2200540a784e3000a024c1098029006a1da448583e10d72004201ac1ff034604640d284c51b9900a6109800b0ed2459c007c3e11bf2087c11e400b823200d400681a51b8e137c1308a20800b00543888005129200a400785310016053c02f903913fe031c5d884e316de124c29c80eb18e203b407cc65109aa165a076c9210ed1017e388800f0a620432007c1eb239a00540078d9d000a252457384e50e22017c0ac80ed0152069c02a805d1b12006c0c582250e562712076c00f00be151c60e858d0a9e14b4203847301d5017e8e6800f063a14d40c081830336153406984071fb100d648582051bf1003e01a852d002a003c002894915ce139402f810f1242069202fc1bf239a0054002894915ce139401487110d560c746a780f903ca084c8aa834f203e006c12a8ac5145d00d600a800512922b9c27280350a6a0c740468119200e3a8201ac10f002a00144a48ae709ca055401a900700a7393475081291dcd00d600a81bf12922b9c272834f03aa232c80f900721c60932014c05f00a606fc0148535021e00540028949006a2b9c2728641063647340858283069e24848bd405f806a06a2029c0290a6a00d48bb80050a8e11fc00a810f12922b9c27290071c9a054c0c74035a2ee190418d87110a6207c4029805e800b1c440028531006a45dc0f890c100a71b5c14b81bf0e2232cc2c18fd70aa20d0c2398012806b1c4400a80050a62053c00580ed00a6077c2718b6f092e124c29c81d1034600d46388a17003a0e4c66e4035821e1b143b485e50069077e2f680050e2214c451585828347081c328800909aa39f2029c0050a62014c0c9c31d14f503b600280c78a62031c31e80ec829f0d546ce857c8017084c0638ba6800b1c4400281df0016053c109400b8e22077c0c58005001608d40d181bf231e0d0400a820d22d204940c98f0b1dda0ba473241a38e22077c11a818b000a002c0f58015041a068c0c9c08f0326450426c879312f224ac8c8897a846b18f4111c60b1989068e00a820b0406242c70b82310456393c706860b0496068a0efc005001607ac00a8711027a2e9c840821d044637f41f080db075a087c78781df1dd9088e101890b1c2e08ac5998e0c843b0314105820d8ca2)))) (q (q (q (ReplayFast.packedGroup 6 0x14bc47e80c90116034424388e481a30c7c355806500d2019c75c8eb304e609bc6ae8fa71d6a3af432e8eb70da23aea064cc0917a6149a062c06500d2018c47d88f71922320428c408f81160194034806711fa239404788fb120a18cc335408f91ca053402fc90500d2018c64887d110264374319806500ce18948de88d4804b017c012831f018901ee8f691f706610096034806300ce1bac3748403004a309c03d8c2e804b100c0f386e90dd6022c38c808f004a095c00980b90835023e20187cd00d2019c62b8cd51086375c66d405f8e1e01a4031806700be100c8808c2719aa1c648468dd72131017e02988c9018a0c64047831900bd023e04788bd115222ec37386a70143018c03381070c6a3f9a047c0a10202023c46a40a180c6019c4438883110a02468cb87a102f6041a02fc06500ce22bc53e88cc80a7014c48480050a0e024c02f407ba3ee050202fc053121201ec46480eb00be001428384d70e26024418d80d101420322048c06500c6225c4418091116103ae0ab840281431aac1338ead014222049048890814301940318101193a028445087eb0ede3222068c5312181032603280631136222446f80918ec2322203dc06500c622fc048888c80bf0194031805f117e223403d809198d6227203dc0050a0e024a02fc0050a0e135c03d805f0126226202fc00509ae141c03d805f0126220202fc00509ae01ec0318067020209a402f8090818b099c4324091800a135c0808c9d0a0e1aac38980a1200223c447a889f11be18f467a407b80f61dac82e87e50122040c8ba409192923a5c460407b80ca018c644922d02d5014e02988fd00f6225447e805300f623e446288ed020213c464e407b80f60244446809100d2032447340c18a160012048c091129201a406488c0812301a40328c6910121e9440287d310061f9400284d7193a1c4435580630a12040c8cb88851102353c648888880f701ec478408f8f3e465a03dc89111864184474405f8fd61e5c0fd40539212014c44980530e221aac02f826719ea220202fc949111a0194031810319121dac3f28cd9111d014e38886ab00a6099c67a805f114e019403181b701fe059c3b587e519b205b4460405f80ca018c5738c6b1145014e5da87110d56018c45f826702da33d444e40298d5247fa00ac949221a253a008c08b089e31ea007d1390505002e6218c470e190016388800f031645e4007871103162e9c01480110e22003c0c591cd00b6017451580190152001418e863b04663662002c711001e062c840801502aa473401486bb0dae1794008813d018a00140488053043a002c1054053802a0014388800f03161aec36b85e5018a024402e805b0032006c515908102aa47340148011027a1aac18d813b00ae09e41ad8707076236242c685e300a6149409b40298e22003c0c590a4801f06fc00a80110182023c0aa91cd00be0d3c8558b15001e18ec0c6854700a6087c5f6400f837e017c06a8055003a005400880c1011e046c085840706822c5485580a5069e05548e680050e2200a4029807b07ce0a5c086800e80f71c440df8015000a00448e681550182023c02f8341014a42ac58a80d5080e046c0858055003a00a4015834f078a034463883c30fe2466412c8921001a39248bd807a81a31c440df8015000a00448e681550182023c02f8341014a42ac58a80d5080e046c0858055003a00a41a7819b241900a629c80d11a92339407c80291ca209640068dcf1c9238e471f8e2f0532045a02fc015002203040478155239a0014388816921620154203887900360074112805f01a2352407581590052091c70640eb837e005400280110182023c08d81690216015402f8d490e220074068920d0bca03cc36585470dd214e4352801b10f242c48e686ab063a18ec67a8cbd0a5e06c410a8627030202e407b8ea9049e2b1451e855e80bf05a402a801b044a007400a80110182023c08d8879080e42c40aa80050e22093402f80eb02de005400881550182023c08d816900aa006c112887902164734076809702320612075c3e7052e1b5c25086911076054c723405f82aa017c1f380eb01d9017e0aa91cd00be05be883816e80bf093407680291c7e134402f4169837e005400880c1011e046c8e68711015602b406b80d30b1a432c1138169032a065c0c98015002203040478155239a00142fa83a707860ffc0cdc0290bca45ec0794197815202ac6b1823b01060cda0cacca7230e064e3058c1082d302ac1138011002a163405680c1011e046c0aa8711049a05a48fa90a1021e329c1e181e30faa417c0768707040e088c5f44169802a0044060808f2196035c0b491c1182105a60558227002a0044060808f0b1a432c06980d7023605a40b7c3ed182105a62c7801500220304047824d02aa473400283ff01da065c2f2822b01e63b2c2ac8f3a823705548e68b1f00b6429402e8ba7210217b4515915d003616340cb8053044a03b4115906505110306002801108520302085c407021503060608169002a05540088711023605bc0c98fcb1d3e131c2648fcf1f8603442c69232832741cc06b810a82df17c44d0411b8236053e2f885f91335046e06089490022001400a80f30236266c4bd896d040e0e1426c8f171f7e17d41d3411b944a267a060c169078a24ec4a4801502aa473400880050bca) (ReplayFast.packedGroup 6 0x5d400f40478d56269406a87030d5a1c1437c870101ea000c16580eb069e343464f8ce70fe6461c02340eb81aa03d400180bb0d56269438186f901ee135c74a84fc80071a2434280b90582000c07540f781aa02ec43c87030d5a1be43558cad1952301428683b90afe48aa07ac0d501b503ce2ef8c0481db180468640db8d5a1a2434286ab22d2466416480db00063012025c7030d5a1c1437c86ab0e02043c0254047808e040400540eb8d161c14355829f05360a841868a85168e347206dc6ad0d56216a068c6471815013e8998c02809728440054035809e00d402580d102be2d7c4108aac809f2ab45b38629169a013c1d44067843e01e436a8e0e80972ab4025806710422d7c38486fb0de61c1c5cf8a410c4e2d3424140678e0e1c24379882116be1bec5cf8a5104061c1c38486f310422d7c37d8b9f14a20af431e8b4316ce1aa45a684cb09d2450457e89e520ba019c7f1809f829a0192025c04b0c7e03b45af404b81b603ac0768b5f149e1754168925916c21e343cc809f01a22d5402581190d72415c0ae40ed904203ae57980db81b603ac2fc8d69155903ae06d82f90e121c1c37d86f316be2e7c07540db81da036c2f8803596aa00d404f40db81da179406887090e0e1bec37986270bf22d7c5cf863d0b22036c07981cf009603d47e88b87041103ce5a6808301e5036e31380d1000a135c5a68b5501b6422c9438aa481e72a4c2418a3281db03b438486fb0de61c1c5cf8aad03b22942076cb5f10362ab2075cb67155a2bf42778a5081c3200457340d18d662da2064c31d03ed03165cb8b6481870b1c77b4051959a014412d8daa817b0c748b08e52816f2bbc0de81c28143181435d8856813714ec0c74091a06a1a0464c40118022119a047c2b9057e292a024c6330d52121c024408ba30a0662033c2d1057a0cf41908066810f0aa414e813880f7182c1cc884b0d1e1b72034c6fd2029019e16f8fd480cb2b7c5e5898f20c22eba031c6770cf6081c1be4051959a319412f8ef6809b457402e80d31dc203547ad80d71f2a02f486c8db91f16014422b805b174e429458f802b1e0638947c1909b21e60984801809f01860ad40d9404180620c6c0208ea7014a330c38980010a1a08e47b5886c801f003c7f74041a39a00c418d80630586013420380550036007401d80650e0e19040c186b3123e01047128df31c3601a4673820724262e3c2138e1e80cb0c6c8e680630586015401d804d00620a040328c2100f6021c0338ee1025e3e6a043ce251be608b4666800080f700c403b4065a39a018c16180550076006c203804d006201a403280778d662692034ce251be6386c0068e21180a08b42cf85bb0002395c70e85d70cb6389a032d1cd00c60b0c02a8407009a0194018806919362842034c0310d6601a4781909b156e081c5c740698062019e3598ce702021fca031c31b00c501968e6831b21022e9c031d16b0505013616180a5080e43b2018c31b0e22420c842868f009a00c41af918f058600040aa80a500aa3f7401d822d029e3b0c73081291be500c68e6804d210a1c4418d80d31b1a06bc465805d106e00c41a38001045a22aa018c0d300aa232c18d8357040209e4018870718ce431a030c0611f2e3d72030c65b1fe90136008800500c218647c180d306361c446c68e8d009a421412c81af119621648e6805d184200047818e251a5236e41f58f9503c203847c58c2906c6433a030c31b0e223634746825906720d7c77082c30312473402a8db9005600ec712812900ed017e3738d7280a70c7405a832b028e026c0be817f17f234fc83140498f2216646f288470462199a012c6a70ddd0046359802500a622f400888ad00c609aa012c011004a22a40128061002201940318883036a03f40b2876d0f5a3f1a012c02504062322012c8c90d520af4031806704c619ec0504011804a0044032806900c623ec45388ef18d220243b78048804b2324030805311b2017c01288fc80bf31d43b5905d24aa23ba012c05f11aa0c5c484801101d60092030c011114d017e00886e700be226435491970f4a1bbc00886291149017e032806311de023c3d1876d0093322446440258a56099c85440119212014c012801101060044031806711b222e446a809111910046034801100c6022c02f804900c236fa008c01100c6022c03380491b52017c03040118022017c03d804900be022c03280631b16018647b88fd0a7623ea024c05f0a8d004602f808b018a01840248a5b0021012618f80610a6a02dc0a38ce303010046045805f018a0c7c030853500ca018c0088d8b1ef606045ca8d85227635b426888f6802303140088309182a4222008c4f90292022c02f80c500c2008c29a8727009202ac5fb90b9181a085c1cd80108093052404580c5063e1aac6a78727019231ec52c808700920512064c0610e4e10dc55990ae80c3008c030806900c6019c41e8da51b0e0dec1248147091a241446e89010c5232fc2c485f7199d0316062805f81160c7c297805f029a05fc8668061029a361c0688061197a05346c3826723ea19bc06440d18a5e0c7c0a6817f0e4e104410a80c98a5e0c7c0a6817f197a1f5429280470d3e0a0c69a90e080bf017c011806900ce24048d9890480bf23f402f88e4811f465c464408b8116023c062c8fd018a2392047c08f0116)) (q (ReplayFast.packedGroup 6 0x1426b8711090e219c576815f0c7e04340d989ca81ff2b24579807715ae001426b8385095218b43718cc0817b162c059c6470211023658f8077000a024c36a808d021e142c0ce80b31c7645746108e33032a38da059c077000a024c046810f0a16067404ec0770daa4574610809d1c86062c71e409d830e065c725409380ee023408780050a16067458f8e1b22ba308470e81971c41023603b80050126142a006c00d063a14d453d8077001a2bcc01a81c7011a28a42c4809d144212a4388811b01f2287455a86a50dc61ae416b8ff0811b01dc00681c715da01dc08d809d12921c4400680f9038e00d45798535063a0b640ee8a990c12084c10285f9011a0464733409d80ee0034388811b01f2071c01a8af3159e2a540ee8a22806b01dc38880bd01ed003603b8005001a00d44a4810f0166027430586af230a2bcc0ae8abb137a2f7407f816d8be2019a0aec0771292046c573815d13762b0c0db85f10232087c76683551ce905764e580770dc6252400284d70c521ac204ec0771292046c04e8ae6816701dc01a894902362b9c0068607013b2b3c560810d138500d603b8035001a02cc576863d19a602741dd40b3806a003457680b300ed00d65648ad702722bbc03b80050a1614c44a4800d006a3a5c06389c2806b01dc0bd86b5033a001426b87110fce1f843f587c50fda1d7401a84d3191a04d2006c07702da2524087800509ae18c4564800d139603fc62286b115ad04360db810c801b01dc08d8ae71292272c03b85f9000a1b54087811b09ae06dc07f8c4b1bd647340aa83eb07f205640ae8c55001a390c7258daf1e8d05b60a6816d008e2b220b6c077000a142c0ce84d715e62d6441587e909862b220abd0690335033e03b80050e22457c5a84021819e2b9a009c077036a055c34690830dea1bcc08780050342141c34a83f907ea47342d88451037a306c009871d20fe427c32889cc802701dc0af86f70e22004c1ad802102d906f639e9045171506d637a86f7239a432480f8b3483431bdc37580770e220682098c0770d720464168800509ae1c4408086710eb21e6c0988c7305d9068e0af8627036504fe03b86bb0db21bec39c859122620f7c2ef813f23bd01a603b83c306e631c41f68069027905264638998828f012c8dd407180da01c20a2c9c11f2502d605a906c80ef051c37181450346052403b4081839a02020d9c31d02ca03aa0b3c63f0d36059c1ca836e835313740f48d90834f43545ee41a582d619bc03241a38c52051a0a4ca57029105866db8eb702c23882038c07102d5027683a809c813712b404d419b83363e3a0cec19d1241068651590811df201720cec0fb207104a674381291db9066e7c985131d6d044628781110db100d61ed8034832f0f1c01a4195879e00d20c9c3cd0069063e1ec8034831b0f4401a418b87aa00d20c3c3cb00690616244803482ff0f2401a417b875a00d20bac4e1006905be288853682db144420e40658a4a01920b5c52900c905a620a806482cf12d403241658a5e01920afc6e900c9014e0e2805282bb17e42d141078d32041a0a9c37b246d05362fb803482931acc5e141478d662bcc1688bdf177e21144d241458d662bd204ec63d072e0272068c7d500c9013e068804e801f436432c800e8283061c5e040038006019209ec52300c904ee8cc90f115b504e63018034817b1bcc05e8b23063a1bac8e68d25195d02f605286f50dd21bc4375831d11960d6c8e680bc826f47346cb8ca715e1046e2838004822f136c01a410d81fe3a5c26f91a081db190429880ec82171c1c7d5403f8dc600fa001c00319e9041e0018b2681f3000c6a740f78006375207ac00303e903ce00181ee81db000c82340eb80061c32071c6b91a75036e1038e7c81b314b403240b196f604644b6409184223b62037c5ef006901ae2fc80e28097121401a4047870600d201fc629012100de26b809080430074826401f8c7e001489880370165000e00f8002802f2ed448b8ae680071ab400b8cff000600d401083d5079e33e44358cfa8043000c35686ab22ad000e00b8cff0d56000c68683ed07fa0fdc67d8d0519f200844d28c95239a30aa010c3511a09000e0018cdf002e198467f40178d5a1a2434286ab002e0fec1f38d0d01e6005c1fd8d0d0006337c6618231193d005e35686ab0c25002e1e980348007005c0018d5f00061a24342800b004249b400e900c801700fc00186ad0d5634ac3078d2d21b21964624800a807f000c01a86ad0d5600fc307840f01aa423c86c865900b2348c00e83bf1a5a002c1e48c211a8900fe01080030d121a142ed922b01aa016400e8e988043000c82c401780061ab43558b5c801700d438186ad0e0235041e38d2307420e944a1803f1521000e001801700de00840358c530161000e0058003008e0d3c025404781b22faa001c00b00061aac618915f07da0fec8e6804701b60d3c28d8d0481b71aac17b82f3221240ec68240478d5601da005c7030e0a002c8e68b348017043c38187050df21aac380804705ea002a023c6ad0d562842001c003003e03b2001c003189a011c1a781c50095011e0018c4d01aa036c020801f8d560bd2001c6ab01aa1ab402387f5000602ec165801f05ea010200fc6ab134a1c0c35686890d0a1c1437c8701069e34346028ce70fe60ee408085df0016) (ReplayFast.packedGroup 6 0x5409b810f0236005c00f83a1033a001436a8139013a38ea00fc003130201dc08d824100ee067408d8139000a000c00684d705a24094073879514ca1d6c4c6401780ee031c03b8005002a1b5400980ed0236067400182130272010406d800c802301dc00280150daa004c022400980ee001400a86d500261b342dd85f101ea019a001c00d00061b9437380090202004407d894f063a059404f8025030201cc13589368023003400180090dc60c0a004c0770cf619e40068ffb0009000e03b8015000a1b540068037033a040c0808009003e0c6c008863f0062022c0018017122238d448d84870be23cf424d83ef0b620c942c280b28007007c008863f001200dc006810101f6000c029805f06f64494021405f80ee18fc018896d0d6e003416884ab000a135c341858b12dd014e03b801f002218fc001800d006e040407d800509ae18cc0a9804380ee18fc00280150daa2ba418d800d0b7216c40fe820f0d3a164c3c8894f15aa323c56c83430f9d004602180770012003401b8101033a040c00284d70672005c488887f1bf20e142fc815b1032211c00840438012003401b81010522010c4cf402580ee001400a86d500261c440d987070636005404f802502fa060434f8273216d010e03b801f0012003401b8101033a001426b82070bf21e444a7804312d2218401284a7102e2652021c077001a00dc08082070f22253c2fc801f0636002407d800509ae25c41c28861090e027c0b292610869007e00680370202067401a800d126e291c041894e801301dc00a800d006e040400286d500261c44021801f0012032401ac00d0066242a004c077033a003438880090f22253c07c805e803f01dc01b8015001a040408180050daa004c01a90c101b212ac02f8077001a00d416886a9003e0c9471a891b0be21adc3af4043801a040431a8629008600d4181404380ee001400a86d500261c4448580c91e9500de01b804300ee189c00280150daa004c00684d70286297c06c80459aca044a021c0770c6618a43138005002a1b54009800d09ae47ec0a180d912de01dc00a80050daa004c31391fb09ae003431486330286059408780d920c23fb45748031044a05b45c9403780ee001401b800c808301dc08d8005002a1b548528e00806301dc022807700860012012c07702ca01c43888035013e014c03e87ef02d606940b480ba802b018c012801507c206740188078802b005403b8025021e038c70e800500c6030408d807f09a2388c2c681591bc60ff41fa88790082033c08f8df2802b01dc0028015012601fc25484d7097e1fac3ae81328063018c01280bf0061038e03b800500c6009408783eb0181005603b807f012612a40318025001a001426b8711097e1fac3cb8015062a06bc00092551c69024e0498980819b089c03c409380ee01fc012810f00c6003400280c102362ed42ff89fc80ff01fc5d4408d801a25cc07e89ee80ff009400681ad00ee018c0498bdd004a043c03f860b0be2389203fc077012600140468025021e0034109807f1be5030658f8c2100ba016c70d8e21015a00740cb83bd1c39021e023817080c701dc4278025001a018c1038df9001a018c1038077109e003400284d7177200fc605406380ee018c6a68025021e2e9c6f9406380ee213c012800d1bf2018c03b884f004a003402fcd731bf100c60438226804b01dc01281cf000a142c066807700be00c401283551a9a1c440e780f90dd603040d8831d001a001426b8ba917ba2dfc4c58101090e376c2d08e21103e34047438bdb02ee03c45cf9230819b01dc02f8d4d0e2200940e7803101f206c400284d7019a260421489711342158c3368819133e1f8c3058fd321060dec3478cf72235033603b805f006200941aa8711039e03e4060831d001a04c408c8db516ed017e01281cf063a00345da8bd502622662018c00d0062017c01880ff01c62c22018c077006200940e780cd02122fea066c07701fe00c40668109909e193a07fc077004a073c0d8800d0d52001426b894f13321b9c4038971006a2e64241893681c7003408080e4819b01dc0068711162e2ee416d81a314ad00c603b8031004a00140e590e6806301dc009831d001a00c40668ba901c6189c089853514bd038e168898b161a040488540cd80ee033410d8031001a1aa407f914b130216ac3c4879b05a2038a07fc0770062003435484a901fe042416987ab1b022d3c4d14109863a042400640ff80ee421418e800d01fe0426098894e81ff00343d589a0819b01dc0188013018200940028711019a06cc08480ff02760862084c07702ca009484183550d2242140608539027a31c404c8bdd134228b408c8e870cb63a32066c0c1004a073c4e080ff029204248be80cc821300341698109021a403c5d4410d80ee003400284d70042251c5da4109801a14ec3d58bb481ff3e7c7c9865b1f41030603b800507f201dc01281cf0181033e03b9049210502c632b9069013236cc0588548804b01dc067831d1d561c441ac835f053e45a401240cf80ee033c018408d87fa00c2012d19923a9000e03b8711000500360068ab901fe01dc56486a715e618b43718ad7011a252408d8ae7000a135c2438867145e3edc84580251a26272c07d87a503620c74041816502fa0c1454d40ff80ee2b2407f8af315ae02344a4811b15ce))) (q (q (ReplayFast.packedGroup 6 0x8a400481991c8206a205ec0b31f3602ec041846b0ce902ee1f683c0816702cc3278f9d0b7e17047c48be7000102ce0418f590cba193c7ce40a39f3a002c7c240a1816a194a04fc64717c100d66b58034813b3b7c0c98eda8137045c0ba8bb4812b1bf437f81e28007000c191407b8006025203bc07b00ed024e0018a42811f000c047408d800603ba044c0031d9d021600181da8107000c88b407f8006313203ec78700ed01d60018a4c80e7000c72e40718caa01da037c003214d01b600189da80d7000c8b940678006472a032c00318dd018e0018cee80bf000c32140578dbe01da029c73900ed01262838076808f405403b40458e1e01da021c6bb00ed01060018b24807f000c16540378006075a01ac003154100ce30480768063000c163402d8c1601da015c6d900ed00a636e8076804b1b6c03b402380062ce200fc6cf00ed006600185c2802f0c7c07b818301d6021413b4015985a02b448e401380060bc2008c0031655001e03b80130022001c77f80150c1625241038016802b3e5400180071dfe08c41168f57120e0002003c0770022001c304873907d6330c03b80110c1204fc2fa91870d7600540368d030bbe1a6c0794007803207f403b80111f2a182c00b8d010c62001a00cc003002a33b48c28001045e3d5c626801e802b01dc0088013129200940118317002a182c00b82071dfe414c7f740178026267a00ac019002a005c7ca8025062e0c4c1148001045e08b47ab8b631dfd005e7ca90170026004434e8017072a053a00ac07700221aec27186090db2005437e80290d3e019405a90fb020d00a603b86bb0022182436c86fd09c600540098017004a438418980290d3633340a5402980ca05ac239873a8033000c01282dd0032004c00b90e10c860152012c0030026255c197400f801e084a008c0111f2200940158f86804b324c03b802500221aec36d86fd0dfe29ea012c077000600440098949004a3b7401486bb0f0e1b6c38789db040e2e9c77f40298006009476e80111f22004c4a48029021e064471091b1122d00ae0bf8b1f1ef900a6001801100263bc47c3810f01463882012c00300ee00447c881d703a61c3c36d86bb07823e1c0bf80891ef9004628580130021008e0098016802b004c0a481448027005476e80131f2204b40978e8722323882009c0230026473400a89b3004a04a4710803b194e47d4087805501d23d9c05684950b1a055c06840258006004c8e680151dba44646768e2102f2058401081bb0195008e00a8022802701dc00a80130a0e008e852805b00ba388400c80a9024204a200ac0770006034c42c83551456232c02a8e211d0e3bfc00d812b1f22141c1fe8ae51f2a0884116800080273e440098e2122323a1c09688591db9004e097812b1dba0d547434011800601dc3878949002e005471080130db61b7c35d80231eae0044305819f040e3bfc8e688cb007a355c66b4023800631348c78125003f305489740178006249473b4015821e14cc18f81e2802701dc283801121023d5a008c55305724364515805b00ba36dc76e8019005602a40b18c3f02420624743400d8006023c06140098006084c04b808f058e3bea002c0030012003459b8ae70d5200445c480130009004600980231506120c31a86331506008c5c4400d976a2b9c5fd8047029a16a2004cae7142a0024081800d132e2fec02385a6801b040c00685a7002a0dec0fe8010802b3f34009c6e317fd004603b86a9020a2ffc5fe86e30c8e18a401f806f0b4e002c6f2400d8c522ffa004c00315922ca40048bb50372000c5948fc90d520502004cac900ee000c5948009177202845de802d17810026001806b1651001609c8633028d000e03b8005002a1b540098009003e1c4418e81f700062ddc03b8005002a1b540098009003e1c4418e81f7002e0034041863f006244540b2802500062ed4243809b00522e92006c077000a005436a80130012007c388831d03ee00940018017176a00348a5801115fe2c1c0198487146e445431f81650062026c014c40517b9004603b800d0006001400a86d50026002400f8711063a07dc6b3879103fa22dc414914b006600445ba8a5314ba04745b9401180ee000c8a58017176a00340198005002a1b540098009003e1c4418e81f71ace1e440fe80491d0a0474536400980ee005c002850b00ee0024001800d004a00a407e89e7002e007c31e801101b20b445da8015000a1b543548665006a0232014c077001a0b440048015004a007c0018017176a001436a86a90052279c31e80110e16036437280331356015c33289ef006b161408a402980ee00940018017176a001400684d7036e40ac3ca875b02690026319800d001200a43718035250d00a60128003002e2ed40068a6b00ea27e2004c421003e18fc018802900ee005c18d8005002a1b540098711003e2e7c0b7863f0062043c001800d060623ac5dd8167001100a603b8003002e2ed42438633004a003400284d70dc600a405e89f6803f007c0068037040e17e4020800d12420392020c0770c62000c00b871101f2452c003403780062ee200fc00316ee007c0018ba8803f000c5dc8003002e2ed4243801f004b000c4c0401f823201dc2fc800d040e005400286d5003e461c0918c211d3d007e03b8017002a001436a8f131cce2f4c092401780ee) (ReplayFast.packedGroup 5 0x2482002c001000600141f0804900f243641148cc31abe014413c890a800b0004001810f00920302001c533000201240228c2114564364840805d13662e9c02d8a7b214a42640bc902f0156017c040801b06321b041278db300a2000c048892880030024002800d0022002c02b918f0002087c5fe8bdd09b243da005c005005a17940068011231e000410f800e8013002400585e500ad002e0028f9b005a0044005800f980e303c40d8aee801700340028011231e019404180bb0b9100160028d09001a00240228057004a010c8c780830062019430683c102a2172405b4005801a0054002804500ae0094347800b000e037404680311a861832005c015001a002c0c980d5211e016482a8f78800b0014007800c802b00bc006400f80e60614003400d801a010c0298033004a0114007400d801a008c0138029057e3d6401a8f5519a243641478015089203140034035832605fc00390731ea500a601385e5001a2bbc011802d180e0afc3188ce1104d009e006805717fa00245ee84d91779003606680b9004e011c01486fb0d1e00342d885b3141646143278098801b009c02386ff0df600340458078804f01e406682a9055602e41128027006a3d7401c860d077a027c7aa40399ea23d6411281f3004e08a4016800d138e0f0c6558e7900dd00d606682a90172089401381f300360aac114808f138e0f0c65589a9000e197c7c68f771d1e3e74264806e801b084c04b800c802300cc029400f8012003c24d8007031e064c0268011073e005404e8f550ab6012c15f804080230024007849b000e063c026819300163de47a981270cbe028a007d0d900122c7c01a800f032600446a58006806b1a1c6514011a1b2064c0bf818d000e3e0c7c08f5301ae187426284a3012611a40858580801f00247aa809b057e0042004c0090086014c01286fb0dfa003c01a8d19134e001a01ac00900a600cc017c043004a020c06a865921b20222007c00f01aa019a007c00900a617440008043004a1bfc37d803300fa3d64007822b1e0100260048f990b1a02d4050803f0cea163405a80af183a2ecc0d58227154500260178035010600245ee81a70a72341c03580691f1213445fe8aef1d1235cc0318c071dbe01dc2ac9105000d00d604180730782001c7c48195032e3e6c6188f7e805f0024327803504523d6447f8cc304f2364401c802f008d00d67ac800112ea08bc01e8f9b005f26a433a40098c9e02f47c485c91f3a02cc7cd809f0012189c37d8709004a013c34987671a6e3dcc0178034801300241148f9d017e00943498767230a3dcc4e3804f1e02081c01a409f805a05ec04f40bf8dfe)) (q (ReplayFast.packedGroup 3 0x37a2005c0011842001c001805b00aa0ff41f580ab015202b4113854f0cae02645ee8a2d00c2454a004c0011842001c8e689b3000a000c852803b10b20ff41f58055194e16b48fa80ab015a163406f80e901a208947b38ab3016100160018009000a00b401b810f027e24847128de30be201ea004c0090016000c0008037021e24846f1807b00da17ac1fe8e248017000c000800b003e043c49080371c4a00646f1400b808600ac01980098006001628580008007000402280490006043c00280710012002c4a48ba7014e37ca005c0010006043c00280091b92012402281110bca01c408c8bdb15ae021c5d440098006) (ReplayFast.packedGroup 2 0x981550002000c2858003000a001c02180330056473404a8074800f001400191cd001201d400380a5209a021406a808300fe00c48648179235205cc00b4007801200046108007239a26cc00280030016007400683fd22ca439c060902f015a03844ac8419020236cc3398020801b002c00d8225007a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29234 : (runProg 6 (evenMask 217) (s29234,get4 s29234 0) p29234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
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
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h27 h28 h30 h46 h56 h63 h64 h68 h76 h84 h90 h91 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have good : Claims4 f s29234 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3735,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z873,(R Z5022 u107 107),Z873,Z873⟩,⟨Z1871,(R (R Z5852 u63 63) u127 127),Z1871,Z1871⟩,⟨(R u56 (R u20 Z2684 20) 56),Z7093,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨Z287,(R Z3975 u76 76),Z287,Z287⟩,⟨Z1127,(R Z5294 u117 117),Z1127,Z1127⟩,⟨(R u56 Z2038 56),Z6288,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u57 Z2947 57),Z7244,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z456,(R (R Z4691 u63 63) u127 127),Z456,Z456⟩,⟨(R Z1469 u30 30),Z5534,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2266,(R Z6551 u28 28),Z2266,Z2266⟩,⟨(R u126 Z3204 126),(R Z7527 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z703,(R (R (R (R Z4867 u63 63) u76 76) u106 106) u127 127),Z703,Z703⟩,⟨Z1724,(R (R Z5731 u63 63) u127 127),Z1724,Z1724⟩,⟨Z2505,(R Z6922 u28 28),Z2505,Z2505⟩,⟨Z3519,(R Z7745 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R (R Z5198 u90 90) u106 106),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨Z1924,Z6044,Z1924,Z1924⟩,⟨Z2741,(R Z7132 u28 28),Z2741,Z2741⟩⟩,⟨⟨(R u7 Z315 7),Z4091,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5351 u63 63) u90 90) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2080 u120 120),Z6368,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2964 121),Z7287,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z4750 u63 63) u76 76) u127 127),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1553,Z5587,Z1553,Z1553⟩,⟨Z2339,Z6611,Z2339,Z2339⟩,⟨Z3322,(R Z7590 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1759 u106 106),(R (R Z5755 u106 106) u107 107),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2581,(R Z6972 u28 28),Z2581,Z2581⟩,⟨Z3594,(R Z7767 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1038,Z5235,Z1038,Z1038⟩,⟨Z1960,Z6128,Z1960,Z1960⟩,⟨(R u126 Z2818 126),Z7155,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4279 u90 90) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1210,(R (R Z5376 u90 90) u106 106),Z1210,Z1210⟩,⟨(R Z2161 u46 46),Z6428,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3092 u64 64),Z7400,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z623,(R (R Z4793 u76 76) u90 90),Z623,Z623⟩,⟨Z1637,Z5658,Z1637,Z1637⟩,⟨(R Z2425 u63 63),Z6682,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3390,Z7628,Z3390,Z3390⟩⟩,⟨⟨Z782,(R Z4945 u90 90),Z782,Z782⟩,⟨(R (R Z1816 u67 67) u107 107),(R (R (R (R Z5785 u63 63) u106 106) u117 117) u127 127),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨Z2620,Z7027,Z2620,Z2620⟩,⟨Z3647,Z7823,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z194,Z3860,Z194,Z194⟩,⟨Z1088,Z5266,Z1088,Z1088⟩,⟨(R u7 Z1993 7),Z6212,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u56 Z2897 56),(R Z7205 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u1 Z389 1),Z4524,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5397 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2247,(R Z6495 u28 28),Z2247,Z2247⟩,⟨Z3124,(R Z7451 u28 28),Z3124,Z3124⟩⟩,⟨⟨Z657,(R Z4844 u76 76),Z657,Z657⟩,⟨Z1659,(R Z5698 u117 117),Z1659,Z1659⟩,⟨(R (R Z2478 u46 46) u64 64),Z6895,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3443,Z7703,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4990 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1847,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z1847,Z1847⟩,⟨Z2664,Z7069,Z2664,Z2664⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3741,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z881,Z5031,Z881,Z881⟩,⟨Z1888,(R Z5858 u117 117),Z1888,Z1888⟩,⟨Z2700,Z7100,Z2700,Z2700⟩⟩,⟨⟨Z292,(R Z4007 u76 76),Z292,Z292⟩,⟨(R u7 Z1135 7),(R (R Z5302 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 Z2047 56),Z6304,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2951 121),(R Z7253 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z464,(R (R Z4731 u63 63) u127 127),Z464,Z464⟩,⟨Z1487,(R (R (R Z5550 u63 63) u106 106) u127 127),Z1487,Z1487⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z6556 u28 28),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R u126 Z3208 126),Z7534,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4874 u76 76) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1734,(R (R Z5737 u63 63) u127 127),Z1734,Z1734⟩,⟨(R u57 Z2512 57),Z6928,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3531,(R Z7750 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3780,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z969 u67 67) u91 91),(R Z5202 u90 90),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z1934,Z6060,Z1934,Z1934⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7137,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4191 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),(R Z5358 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2086 57),Z6386,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7297 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z547,(R Z4773 u76 76),Z547,Z547⟩,⟨Z1581,(R (R (R Z5616 u63 63) u106 106) u127 127),Z1581,Z1581⟩,⟨Z2346,Z6636,Z2346,Z2346⟩,⟨Z3335,(R Z7594 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z748 71),Z4926,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1764 u106 106),(R (R (R (R Z5760 u63 63) u106 106) u107 107) u127 127),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2586,Z6979,Z2586,Z2586⟩,⟨Z3613,Z7774,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3828,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1051,(R Z5243 u117 117),Z1051,Z1051⟩,⟨Z1972,Z6136,Z1972,Z1972⟩,⟨(R u56 Z2832 56),Z7163,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4311 u63 63) u90 90) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R (R Z5381 u63 63) u90 90) u106 106) u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2198,Z6448,Z2198,Z2198⟩,⟨Z3102,(R Z7413 u28 28),Z3102,Z3102⟩⟩,⟨⟨Z631,(R (R (R (R Z4798 u63 63) u76 76) u90 90) u127 127),Z631,Z631⟩,⟨Z1642,(R Z5666 u106 106),Z1642,Z1642⟩,⟨(R Z2449 u107 107),Z6712,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3417,Z7639,Z3417,Z3417⟩⟩,⟨⟨Z794,(R Z4950 u90 90),Z794,Z794⟩,⟨Z1820,(R Z5791 u107 107),Z1820,Z1820⟩,⟨Z2632,(R Z7043 u28 28),Z2632,Z2632⟩,⟨Z3663,Z7831,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3866,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1101 u30 30),(R Z5271 u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2007 71),Z6232,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z7217 u28 28),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4559 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u27 Z1358 27),(R (R Z5404 u90 90) u117 117),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2251,Z6512,Z2251,Z2251⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7491 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4852 u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1674 1),(R (R Z5707 u63 63) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2485,Z6899,Z2485,Z2485⟩,⟨Z3451,Z7728,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z840 65),Z5006,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1852,(R (R Z5827 u63 63) u127 127),Z1852,Z1852⟩,⟨Z2668,Z7078,Z2668,Z2668⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3754,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5037,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1899,(R (R Z5868 u63 63) u127 127),Z1899,Z1899⟩,⟨(R (R Z2717 u84 84) u120 120),Z7107,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z296,(R Z4019 u76 76),Z296,Z296⟩,⟨(R u7 Z1143 7),(R (R Z5312 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2061,Z6328,Z2061,Z2061⟩,⟨(R u121 Z2956 121),Z7261,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4740 u76 76),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1497,(R Z5562 u117 117),Z1497,Z1497⟩,⟨Z2295,Z6572,Z2295,Z2295⟩,⟨(R u126 Z3303 126),Z7557,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4883 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1738,(R (R Z5742 u63 63) u127 127),Z1738,Z1738⟩,⟨(R u121 Z2535 121),(R Z6936 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3566,(R Z7759 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3786,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z983 20),Z5222,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z1948 u46 46),Z6092,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7143,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4219 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1182,(R (R Z5364 u90 90) u107 107),Z1182,Z1182⟩,⟨(R u57 Z2102 57),Z6404,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3021 57),(R Z7322 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4778 u76 76),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R Z5631 u63 63) u127 127),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u126 Z2388 126),Z6652,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3375,Z7600,Z3375,Z3375⟩⟩,⟨⟨Z758,Z4931,Z758,Z758⟩,⟨Z1788,(R Z5768 u106 106),Z1788,Z1788⟩,⟨Z2607,(R Z6992 u28 28),Z2607,Z2607⟩,⟨Z3632,Z7792,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3833,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1072 u117 117),(R (R Z5257 u63 63) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1976,Z6176,Z1976,Z1976⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7169,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z364 71),Z4393,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z5385 u90 90) u107 107),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2207,Z6464,Z2207,Z2207⟩,⟨Z3115,Z7437,Z3115,Z3115⟩⟩,⟨⟨Z646,(R (R Z4828 u76 76) u106 106),Z646,Z646⟩,⟨Z1651,(R (R Z5676 u107 107) u117 117),Z1651,Z1651⟩,⟨(R (R Z2453 u107 107) u127 127),Z6887,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3425,(R Z7688 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z804,Z4973,Z804,Z804⟩,⟨Z1826,(R (R Z5798 u107 107) u117 117),Z1826,Z1826⟩,⟨Z2646,Z7050,Z2646,Z2646⟩,⟨Z3671,Z7851,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3875,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,(R Z5278 u107 107),Z1108,Z1108⟩,⟨(R u71 Z2016 71),Z6248,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2939 57),Z7222,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4591 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z5413 u90 90) u117 117),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2255,Z6520,Z2255,Z2255⟩,⟨(R u126 Z3195 126),(R Z7502 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z682,(R (R (R Z4858 u63 63) u76 76) u127 127),Z682,Z682⟩,⟨(R u65 Z1698 65),(R Z5711 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2490,Z6904,Z2490,Z2490⟩,⟨Z3469,(R Z7736 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z849 65),(R Z5013 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1857 68),(R (R (R Z5834 u63 63) u117 117) u127 127),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u56 (R u20 Z2673 20) 56),Z7084,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5050 u63 63) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1920 u117 117),Z6031,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2731,(R Z7128 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u7 Z303 7),(R Z4059 u90 90),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1149 7),(R Z5335 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2074,Z6352,Z2074,Z2074⟩,⟨(R u121 Z2960 121),Z7278,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u27 Z503 27),(R Z4745 u76 76),(R u27 Z503 27),(R u27 Z503 27)⟩,⟨(R u126 Z1536 126),(R Z5577 u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2318 u46 46),Z6592,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3318,(R Z7568 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4888 u63 63) u76 76) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1750,(R Z5748 u117 117),Z1750,Z1750⟩,⟨(R u121 Z2548 121),(R Z6949 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3572,(R Z7763 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3803,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,Z5227,Z1023,Z1023⟩,⟨Z1952,Z6112,Z1952,Z1952⟩,⟨(R u62 Z2790 62),Z7148,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4251 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2145,(R Z6411 u28 28),Z2145,Z2145⟩,⟨(R u57 (R u27 Z3034 27) 57),Z7383,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨Z609,(R (R Z4787 u76 76) u90 90),Z609,Z609⟩,⟨Z1606,(R (R Z5646 u63 63) u127 127),Z1606,Z1606⟩,⟨Z2401,Z6668,Z2401,Z2401⟩,⟨Z3384,Z7615,Z3384,Z3384⟩⟩,⟨⟨Z774,(R Z4941 u90 90),Z774,Z774⟩,⟨Z1797,(R (R (R Z5778 u63 63) u106 106) u127 127),Z1797,Z1797⟩,⟨Z2612,(R Z6999 u28 28),Z2612,Z2612⟩,⟨Z3641,Z7801,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z3840,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1076,Z5261,Z1076,Z1076⟩,⟨(R u7 Z1986 7),Z6192,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7189,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4467 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z5392 u90 90),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z2243,Z6480,Z2243,Z2243⟩,⟨Z3119,(R Z7444 u28 28),Z3119,Z3119⟩⟩,⟨⟨Z651,(R Z4838 u76 76),Z651,Z651⟩,⟨Z1655,(R (R Z5692 u63 63) u127 127),Z1655,Z1655⟩,⟨Z2463,(R Z6891 u28 28),Z2463,Z2463⟩,⟨Z3433,(R Z7693 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z808,Z4983,Z808,Z808⟩,⟨Z1835,(R (R Z5803 u107 107) u117 117),Z1835,Z1835⟩,⟨Z2660,Z7059,Z2660,Z2660⟩,Z3690⟩⟩,⟨⟨⟨Z269,Z3879,Z269,Z269⟩,⟨Z1123,(R Z5288 u117 117),Z1123,Z1123⟩,⟨(R u71 Z2022 71),Z6268,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2943 57),(R Z7238 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z436,Z4643,Z436,Z436⟩,⟨Z1447,(R Z5517 u117 117),Z1447,Z1447⟩,⟨Z2259,(R Z6538 u28 28),Z2259,Z2259⟩,⟨(R u126 Z3200 126),Z7513,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z699,(R (R Z4862 u76 76) u106 106),Z699,Z699⟩,⟨(R u65 Z1704 65),(R Z5719 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2501,Z6909,Z2501,Z2501⟩,⟨Z3475,(R Z7741 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5017 u106 106) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u68 Z1862 68),Z5841,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u56 (R u20 Z2679 20) 56),Z7088,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3737,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z875 20),(R Z5023 u107 107),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1873,(R Z5853 u117 117),Z1873,Z1873⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z7097 u28 28),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨Z288,(R Z3983 u76 76),Z288,Z288⟩,⟨Z1128,(R (R Z5297 u63 63) u127 127),Z1128,Z1128⟩,⟨Z2041,Z6292,Z2041,Z2041⟩,⟨(R u57 Z2948 57),(R Z7248 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z459,(R (R Z4707 u63 63) u127 127),Z459,Z459⟩,⟨(R Z1470 u30 30),(R (R Z5541 u63 63) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2267,(R Z6552 u28 28),Z2267,Z2267⟩,⟨(R u126 Z3205 126),(R Z7529 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z704,(R (R Z4869 u76 76) u107 107),Z704,Z704⟩,⟨Z1726,Z5732,Z1726,Z1726⟩,⟨Z2506,Z6923,Z2506,Z2506⟩,⟨Z3524,(R Z7746 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3775,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z5199 u90 90) u107 107),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1925,Z6048,Z1925,Z1925⟩,⟨Z2743,(R Z7134 u28 28),Z2743,Z2743⟩⟩,⟨⟨(R u7 Z316 7),Z4095,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),(R Z5352 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2081 u120 120),Z6372,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7288,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R Z4768 u76 76) u90 90),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107)⟩,⟨(R u27 Z1554 27),(R (R Z5597 u63 63) u127 127),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2342,Z6622,Z2342,Z2342⟩,⟨Z3323,(R Z7591 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1760 u106 106),(R (R Z5756 u106 106) u107 107),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2582,Z6973,Z2582,Z2582⟩,⟨Z3595,(R Z7768 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3824,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1044,(R Z5238 u107 107),Z1044,Z1044⟩,⟨Z1963,(R Z6130 u28 28),Z1963,Z1963⟩,⟨(R (R Z2821 u117 117) u120 120),Z7156,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4283 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1222,(R (R Z5377 u90 90) u106 106),Z1222,Z1222⟩,⟨(R Z2162 u46 46),Z6432,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7401 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z625,(R (R Z4794 u76 76) u90 90),Z625,Z625⟩,⟨Z1638,(R (R Z5662 u63 63) u127 127),Z1638,Z1638⟩,⟨(R Z2426 u63 63),Z6688,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3412,Z7630,Z3412,Z3412⟩⟩,⟨⟨Z783,(R Z4946 u90 90),Z783,Z783⟩,⟨(R (R Z1817 u67 67) u107 107),(R (R (R Z5788 u63 63) u106 106) u127 127),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2623,Z7039,Z2623,Z2623⟩,⟨Z3651,Z7825,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3861,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1097 u30 30),(R (R Z5267 u63 63) u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1995 7),Z6216,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u56 Z2899 56) u64 64),Z7206,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4539 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1312 u28 28),(R (R Z5399 u90 90) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2248,Z6500,Z2248,Z2248⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7459,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z663,(R (R Z4845 u76 76) u117 117),Z663,Z663⟩,⟨(R u1 Z1663 1),Z5700,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6896,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3445,Z7723,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z817 1),(R Z4992 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1848 68),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2665,(R Z7072 u28 28),Z2665,Z2665⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3750,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z882,(R Z5032 u117 117),Z882,Z882⟩,⟨Z1893,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1893,Z1893⟩,⟨Z2706,Z7102,Z2706,Z2706⟩⟩,⟨⟨Z293,(R (R Z4009 u76 76) u106 106),Z293,Z293⟩,⟨(R u7 Z1137 7),(R (R Z5306 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2052,Z6308,Z2052,Z2052⟩,⟨(R u121 Z2953 121),(R Z7254 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4734 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1490,(R Z5552 u107 107),Z1490,Z1490⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z6560 u28 28),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3209 126),Z7535,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R (R Z4875 u63 63) u76 76) u107 107) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1735,Z5738,Z1735,Z1735⟩,⟨(R u57 Z2518 57),Z6929,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3534,(R Z7752 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z35,Z3782,Z35,Z35⟩,⟨(R u20 Z971 20),(R (R Z5204 u90 90) u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1937,(R Z6062 u28 28),Z1937,Z1937⟩,⟨(R u62 Z2777 62),Z7138,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4197,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),(R (R Z5359 u90 90) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),Z6392,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7298,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z550,(R (R Z4774 u76 76) u106 106),Z550,Z550⟩,⟨Z1582,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1582,Z1582⟩,⟨(R u126 Z2377 126),Z6644,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3337,(R Z7595 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z749 71),(R Z4927 u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1765,(R Z5761 u106 106),Z1765,Z1765⟩,⟨Z2589,(R Z6982 u28 28),Z2589,Z2589⟩,⟨Z3615,Z7777,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1054,(R (R Z5246 u63 63) u127 127),Z1054,Z1054⟩,⟨Z1973,Z6163,Z1973,Z1973⟩,⟨Z2838,Z7165,Z2838,Z2838⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z4380,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5382 u90 90) u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2200,Z6452,Z2200,Z2200⟩,⟨Z3106,Z7419,Z3106,Z3106⟩⟩,⟨⟨Z632,(R Z4819 u76 76),Z632,Z632⟩,⟨Z1644,(R Z5667 u106 106),Z1644,Z1644⟩,⟨(R (R Z2450 u107 107) u127 127),Z6884,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3420,Z7652,Z3420,Z3420⟩⟩,⟨⟨Z798,(R (R (R Z4951 u63 63) u90 90) u127 127),Z798,Z798⟩,⟨Z1821,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1821,Z1821⟩,⟨Z2635,Z7044,Z2635,Z2635⟩,⟨Z3665,Z7844,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3868,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1102 u30 30),(R (R Z5273 u106 106) u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2010 71),Z6236,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2935 57),Z7218,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4576 u106 106) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u27 Z1360 27),(R Z5406 u90 90),(R u27 Z1360 27),(R u27 Z1360 27)⟩,⟨Z2252,Z6515,Z2252,Z2252⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7492,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4853 u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),(R (R Z5708 u106 106) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2487,Z6900,Z2487,Z2487⟩,⟨Z3454,Z7729,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z843 65),(R Z5008 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1853 68),(R Z5828 u117 117),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u20 Z2670 20),Z7080,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3756,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5040,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1902,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1902,Z1902⟩,⟨(R (R Z2718 u84 84) u120 120),Z7113,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z297,(R Z4023 u76 76),Z297,Z297⟩,⟨(R u7 Z1145 7),(R Z5328 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2067,Z6332,Z2067,Z2067⟩,⟨(R u121 Z2957 121),Z7263,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R Z4741 u76 76) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1498,(R (R Z5565 u63 63) u127 127),Z1498,Z1498⟩,⟨Z2310,Z6576,Z2310,Z2310⟩,⟨(R u126 Z3306 126),Z7559,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4884 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1739,(R Z5743 u117 117),Z1739,Z1739⟩,⟨(R u121 Z2541 121),Z6937,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3568,(R Z7760 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3787,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u20 Z992 20) u28 28),Z5223,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R Z1949 u46 46),Z6100,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7145,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4221,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1184,(R Z5367 u90 90),Z1184,Z1184⟩,⟨(R u121 Z2126 121),Z6408,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 (R u27 Z3022 27) 57),Z7338,(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨(R (R Z570 u4 4) u28 28),(R Z4779 u76 76),(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨(R Z1603 u127 127),Z5632,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u126 Z2390 126),Z6656,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3376,Z7602,Z3376,Z3376⟩⟩,⟨⟨Z765,(R Z4933 u117 117),Z765,Z765⟩,⟨Z1789,(R Z5772 u106 106),Z1789,Z1789⟩,⟨Z2608,(R Z6993 u28 28),Z2608,Z2608⟩,⟨Z3633,Z7794,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3835,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨(R Z1073 u117 117),(R Z5258 u106 106),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1977,Z6180,Z1977,Z1977⟩,⟨(R (R Z2874 u117 117) u120 120),Z7170,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R Z4408 u117 117),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2210,Z6468,Z2210,Z2210⟩,⟨Z3116,Z7439,Z3116,Z3116⟩⟩,⟨⟨Z647,(R Z4832 u76 76),Z647,Z647⟩,⟨Z1652,(R Z5678 u107 107),Z1652,Z1652⟩,⟨Z2454,Z6888,Z2454,Z2454⟩,⟨Z3427,(R Z7689 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z805 u76 76),(R Z4975 u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1829,(R Z5800 u107 107),Z1829,Z1829⟩,⟨Z2647,Z7051,Z2647,Z2647⟩,⟨Z3675,Z7852,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z247,Z3876,Z247,Z247⟩,⟨Z1112,(R Z5279 u107 107),Z1112,Z1112⟩,⟨(R u71 Z2018 71),Z6252,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2940 57),Z7223,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4595 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2256,Z6524,Z2256,Z2256⟩,⟨(R u126 Z3197 126),Z7503,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z687,(R (R (R Z4859 u76 76) u106 106) u107 107),Z687,Z687⟩,⟨(R u65 Z1700 65),(R Z5712 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2495,Z6905,Z2495,Z2495⟩,⟨Z3470,(R Z7737 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z851 65),(R Z5014 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1858,(R (R Z5837 u63 63) u127 127),Z1858,Z1858⟩,⟨(R u20 Z2676 20),(R Z7085 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,(R (R (R Z5053 u63 63) u117 117) u127 127),Z917,Z917⟩,⟨(R Z1921 u117 117),Z6032,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2735,(R Z7129 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z305 7),Z4079,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2077 u120 120),Z6356,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2961 121),Z7279,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u27 Z512 27),(R Z4746 u76 76),(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R u126 Z1541 126),(R (R Z5580 u63 63) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2320 u46 46),Z6596,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3319,(R Z7578 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z733 71),(R Z4889 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1751,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1751,Z1751⟩,⟨Z2560,Z6950,Z2560,Z2560⟩,⟨Z3574,(R Z7764 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3805,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1024,Z5229,Z1024,Z1024⟩,⟨Z1954,Z6116,Z1954,Z1954⟩,⟨(R u62 Z2792 62),Z7150,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4259 u90 90),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1196,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1196,Z1196⟩,⟨Z2151,(R Z6412 u28 28),Z2151,Z2151⟩,⟨(R u121 Z3046 121),Z7390,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z615,(R (R (R Z4789 u76 76) u90 90) u106 106),Z615,Z615⟩,⟨Z1614,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1614,Z1614⟩,⟨Z2402,Z6672,Z2402,Z2402⟩,⟨Z3385,Z7623,Z3385,Z3385⟩⟩,⟨⟨Z777,(R (R Z4942 u90 90) u106 106),Z777,Z777⟩,⟨(R (R Z1813 u67 67) u107 107),(R (R Z5779 u106 106) u117 117),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2613,Z7001,Z2613,Z2613⟩,⟨Z3642,Z7808,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),Z3854,(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨Z1077,Z5262,Z1077,Z1077⟩,⟨(R u7 Z1987 7),(R Z6196 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u56 Z2884 56),(R Z7192 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4473 u106 106),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1279 121),(R (R Z5393 u90 90) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2244,Z6484,Z2244,Z2244⟩,⟨Z3120,(R Z7446 u28 28),Z3120,Z3120⟩⟩,⟨⟨Z652,(R (R Z4839 u76 76) u106 106),Z652,Z652⟩,⟨Z1656,Z5693,Z1656,Z1656⟩,⟨Z2472,Z6892,Z2472,Z2472⟩,⟨Z3437,(R Z7695 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R Z809 u76 76),Z4985,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1843 u4 4),(R (R (R Z5806 u63 63) u107 107) u127 127),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2661,Z7061,Z2661,Z2661⟩,Z3691⟩⟩,⟨⟨⟨Z270,Z3881,Z270,Z270⟩,⟨Z1124,Z5290,Z1124,Z1124⟩,⟨(R u71 Z2023 71),Z6272,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2944 57),Z7240,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z440,(R (R Z4647 u63 63) u127 127),Z440,Z440⟩,⟨Z1459,(R (R Z5520 u63 63) u127 127),Z1459,Z1459⟩,⟨Z2260,(R Z6542 u28 28),Z2260,Z2260⟩,⟨(R u126 Z3201 126),Z7518,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z700,(R (R Z4863 u76 76) u106 106),Z700,Z700⟩,⟨Z1712,(R Z5720 u107 107),Z1712,Z1712⟩,⟨Z2502,Z6911,Z2502,Z2502⟩,⟨Z3509,(R Z7742 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z859,(R Z5019 u106 106),Z859,Z859⟩,⟨(R u68 Z1863 68),(R (R Z5842 u63 63) u127 127),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u20 Z2681 20),Z7090,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3738,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z877 20),(R Z5024 u107 107),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1879,Z5855,Z1879,Z1879⟩,⟨Z2694,Z7098,Z2694,Z2694⟩⟩,⟨⟨Z290,(R Z3995 u76 76),Z290,Z290⟩,⟨Z1129,(R Z5299 u117 117),Z1129,Z1129⟩,⟨(R u56 Z2042 56),Z6296,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2949 121),(R Z7251 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z461,(R (R (R Z4719 u63 63) u117 117) u127 127),Z461,Z461⟩,⟨(R Z1472 u30 30),(R Z5543 u106 106),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2268,(R Z6554 u28 28),Z2268,Z2268⟩,⟨(R u126 Z3206 126),Z7531,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z705,(R (R Z4870 u76 76) u107 107),Z705,Z705⟩,⟨Z1729,Z5733,Z1729,Z1729⟩,⟨Z2507,Z6925,Z2507,Z2507⟩,⟨Z3525,(R Z7747 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3776,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z5200 u90 90),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1928,Z6052,Z1928,Z1928⟩,⟨Z2744,(R Z7135 u28 28),Z2744,Z2744⟩⟩,⟨⟨(R u7 Z317 7),(R Z4107 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),(R (R Z5353 u90 90) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2082 u120 120),Z6380,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7292,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R Z4771 u76 76),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107)⟩,⟨(R u27 Z1564 27),Z5601,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2344,Z6628,Z2344,Z2344⟩,⟨Z3324,(R Z7592 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4903 u63 63) u76 76) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1762 u106 106),(R (R (R Z5757 u106 106) u107 107) u117 117),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2584,Z6976,Z2584,Z2584⟩,⟨Z3596,Z7769,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1046,Z5239,Z1046,Z1046⟩,⟨Z1966,(R Z6131 u28 28),Z1966,Z1966⟩,⟨Z2825,Z7158,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z342 7),(R Z4307 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1229 u84 84),(R (R (R Z5378 u90 90) u106 106) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2194,Z6440,Z2194,Z2194⟩,⟨(R (R Z3094 u28 28) u64 64),Z7409,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z626,(R (R (R Z4795 u76 76) u90 90) u117 117),Z626,Z626⟩,⟨Z1639,(R (R Z5663 u106 106) u107 107),Z1639,Z1639⟩,⟨(R Z2427 u63 63),Z6694,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3413,Z7631,Z3413,Z3413⟩⟩,⟨⟨Z787,(R Z4947 u90 90),Z787,Z787⟩,⟨Z1818,(R Z5789 u107 107),Z1818,Z1818⟩,⟨Z2625,Z7040,Z2625,Z2625⟩,⟨Z3656,Z7828,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3863,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1098 u30 30),(R (R Z5268 u106 106) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1996 7),Z6224,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u56 Z2900 56) u64 64),Z7211,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4551 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5401 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2249,Z6504,Z2249,Z2249⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7475,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z673 u30 30),(R Z4847 u76 76),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u1 Z1666 1),(R (R Z5701 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2481,Z6897,Z2481,Z2481⟩,⟨Z3446,Z7726,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z5001 u63 63) u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1849,(R Z5819 u117 117),Z1849,Z1849⟩,⟨Z2666,Z7073,Z2666,Z2666⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3752,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z897,(R (R Z5035 u63 63) u127 127),Z897,Z897⟩,⟨Z1894,(R (R Z5862 u63 63) u127 127),Z1894,Z1894⟩,⟨(R (R Z2715 u84 84) u120 120),Z7103,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z294,(R (R Z4011 u76 76) u106 106),Z294,Z294⟩,⟨(R u7 Z1139 7),(R Z5308 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2057,Z6316,Z2057,Z2057⟩,⟨(R u121 Z2954 121),(R Z7255 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4738 u76 76),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1495,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1495,Z1495⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z6562 u28 28),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3210 126),Z7537,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4879 u76 76) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1736,(R Z5739 u117 117),Z1736,Z1736⟩,⟨(R u57 Z2524 57),Z6933,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3563,(R Z7753 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3783,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z974 20),(R Z5206 u90 90),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1943,Z6068,Z1943,Z1943⟩,⟨(R u62 Z2780 62),Z7140,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4203,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5362 u63 63) u90 90) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2095 57),Z6394,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7300,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z553,(R (R Z4775 u76 76) u107 107),Z553,Z553⟩,⟨(R Z1600 u91 91),Z5625,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u126 Z2382 126),Z6646,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3372,(R Z7596 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z751 71),(R Z4928 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1773,(R (R Z5764 u106 106) u117 117),Z1773,Z1773⟩,⟨Z2598,Z6983,Z2598,Z2598⟩,⟨Z3618,Z7780,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3830,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1060,Z5247,Z1060,Z1060⟩,⟨Z1974,Z6168,Z1974,Z1974⟩,⟨(R Z2851 u63 63),Z7167,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4383 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5383 u90 90) u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2204,(R Z6456 u28 28),Z2204,Z2204⟩,⟨Z3107,Z7421,Z3107,Z3107⟩⟩,⟨⟨Z635,(R (R Z4822 u76 76) u117 117),Z635,Z635⟩,⟨Z1646,(R (R Z5668 u106 106) u117 117),Z1646,Z1646⟩,⟨(R Z2451 u127 127),Z6885,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3422,Z7653,Z3422,Z3422⟩⟩,⟨⟨Z799,Z4968,Z799,Z799⟩,⟨Z1823,(R Z5796 u107 107),Z1823,Z1823⟩,⟨Z2644,Z7046,Z2644,Z2644⟩,⟨Z3666,Z7845,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3873,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,(R (R (R Z5276 u63 63) u106 106) u127 127),Z1103,Z1103⟩,⟨(R u71 Z2012 71),Z6240,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2936 57),Z7219,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4583 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u27 Z1364 27) u28 28),(R (R (R Z5407 u63 63) u90 90) u127 127),(R (R u27 Z1364 27) u28 28),(R (R u27 Z1364 27) u28 28)⟩,⟨Z2253,Z6516,Z2253,Z2253⟩,⟨(R u62 Z3181 62),Z7497,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4854 u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),(R Z5709 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2488,Z6901,Z2488,Z2488⟩,⟨Z3456,(R Z7733 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5011 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1854 68),(R (R Z5831 u63 63) u127 127),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u56 Z2671 56),Z7082,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3757,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z913 u84 84),(R (R Z5041 u63 63) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1908,Z5902,Z1908,Z1908⟩,⟨Z2722,Z7117,Z2722,Z2722⟩⟩,⟨⟨Z298,(R Z4043 u76 76),Z298,Z298⟩,⟨(R u7 Z1146 7),(R (R Z5331 u90 90) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2069,Z6340,Z2069,Z2069⟩,⟨(R u121 Z2958 121),Z7266,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z493,(R (R Z4742 u76 76) u107 107),Z493,Z493⟩,⟨(R u126 Z1530 126),(R (R Z5571 u63 63) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2313,Z6580,Z2313,Z2313⟩,⟨(R (R Z3315 u120 120) u127 127),Z7561,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4885 u76 76) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1741,Z5745,Z1741,Z1741⟩,⟨(R u121 Z2542 121),Z6939,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3569,(R Z7761 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3789,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u20 (R Z994 u4 4) 20) u28 28),Z5224,(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R u20 (R Z994 u4 4) 20) u28 28)⟩,⟨(R Z1950 u46 46),Z6104,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7146,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4224,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R (R Z5369 u90 90) u117 117),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u121 Z2128 121),(R Z6409 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3032 57),Z7348,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R (R Z4780 u76 76) u117 117),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨(R (R Z1604 u91 91) u127 127),Z5633,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u126 Z2394 126),Z6660,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3380,Z7608,Z3380,Z3380⟩⟩,⟨⟨Z770,(R Z4939 u90 90),Z770,Z770⟩,⟨Z1790,(R (R (R Z5773 u63 63) u106 106) u127 127),Z1790,Z1790⟩,⟨Z2610,(R Z6995 u28 28),Z2610,Z2610⟩,⟨Z3635,Z7798,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),Z3837,(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨(R Z1074 u117 117),(R Z5259 u107 107),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1981 7),Z6184,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7175,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R Z4419 u63 63) u127 127),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u57 Z1244 57),(R (R Z5388 u90 90) u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2212,Z6472,Z2212,Z2212⟩,⟨Z3117,Z7440,Z3117,Z3117⟩⟩,⟨⟨Z649,(R Z4833 u76 76),Z649,Z649⟩,⟨Z1653,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1653,Z1653⟩,⟨Z2459,Z6889,Z2459,Z2459⟩,⟨Z3428,(R Z7690 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R Z806 u76 76),(R Z4981 u106 106),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1830,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1830,Z1830⟩,⟨Z2649,Z7055,Z2649,Z2649⟩,Z3677⟩⟩,⟨⟨⟨Z267,Z3877,Z267,Z267⟩,⟨Z1114,(R Z5280 u107 107),Z1114,Z1114⟩,⟨(R u71 Z2019 71),Z6260,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2941 57),Z7225,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4599 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R Z5417 u63 63) u90 90) u127 127),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2257,Z6532,Z2257,Z2257⟩,⟨(R u126 Z3198 126),Z7508,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z689,(R (R Z4860 u76 76) u106 106),Z689,Z689⟩,⟨(R u65 Z1701 65),(R (R Z5713 u106 106) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2498,Z6906,Z2498,Z2498⟩,⟨Z3471,(R Z7739 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z853 65),(R Z5015 u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u68 Z1859 68),Z5838,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u56 Z2677 56),Z7086,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3761,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 (R u20 Z919 20) 27),(R Z5194 u90 90),(R u27 (R u20 Z919 20) 27),(R u27 (R u20 Z919 20) 27)⟩,⟨(R Z1922 u117 117),Z6036,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2738,(R Z7130 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u7 Z306 7),(R Z4083 u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),(R Z5341 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2078,Z6360,Z2078,Z2078⟩,⟨(R u121 Z2962 121),Z7283,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z515,(R (R Z4747 u76 76) u117 117),Z515,Z515⟩,⟨(R u126 Z1542 126),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2334,Z6598,Z2334,Z2334⟩,⟨Z3320,(R Z7588 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4890 u76 76) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1754,(R (R Z5752 u63 63) u127 127),Z1754,Z1754⟩,⟨Z2563,Z6955,Z2563,Z2563⟩,⟨Z3589,(R Z7765 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3806,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1030,(R Z5231 u117 117),Z1030,Z1030⟩,⟨Z1957,Z6120,Z1957,Z1957⟩,⟨(R u126 Z2815 126),Z7153,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z334,(R Z4263 u90 90),Z334,Z334⟩,⟨(R u56 Z1197 56),(R (R Z5374 u90 90) u106 106),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2157 u46 46),Z6416,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z7391,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨Z620,(R (R (R Z4790 u76 76) u90 90) u107 107),Z620,Z620⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5652 u63 63) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2422 u63 63),Z6675,(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨Z3386,Z7625,Z3386,Z3386⟩⟩,⟨⟨Z779,(R (R Z4943 u90 90) u107 107),Z779,Z779⟩,⟨(R Z1814 u67 67),(R (R (R Z5782 u63 63) u106 106) u127 127),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2614,Z7007,Z2614,Z2614⟩,⟨Z3644,Z7810,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),Z3858,(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨Z1079,Z5263,Z1079,Z1079⟩,⟨(R u7 Z1990 7),Z6200,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u56 Z2885 56),Z7203,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4511 u63 63) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1280 121),(R Z5395 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2245,Z6492,Z2245,Z2245⟩,⟨Z3121,(R Z7448 u28 28),Z3121,Z3121⟩⟩,⟨⟨Z653,(R (R Z4840 u76 76) u107 107),Z653,Z653⟩,⟨Z1657,Z5696,Z1657,Z1657⟩,⟨(R (R Z2475 u46 46) u64 64),Z6893,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3439,(R Z7696 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R Z810 u76 76),Z4986,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1845,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1845,Z1845⟩,⟨Z2662,Z7064,Z2662,Z2662⟩,Z3692⟩⟩,⟨⟨⟨Z271,Z3898,Z271,Z271⟩,⟨Z1125,(R (R Z5291 u63 63) u127 127),Z1125,Z1125⟩,⟨Z2024,Z6276,Z2024,Z2024⟩,⟨(R u57 Z2945 57),Z7241,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z452,(R (R Z4671 u63 63) u127 127),Z452,Z452⟩,⟨Z1461,(R (R Z5531 u63 63) u127 127),Z1461,Z1461⟩,⟨Z2261,(R Z6548 u28 28),Z2261,Z2261⟩,⟨(R u126 Z3202 126),(R Z7522 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z701,(R (R (R Z4864 u76 76) u106 106) u117 117),Z701,Z701⟩,⟨Z1720,(R (R Z5721 u107 107) u117 117),Z1720,Z1720⟩,⟨Z2503,Z6912,Z2503,Z2503⟩,⟨Z3512,(R Z7743 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z864,(R (R (R Z5020 u63 63) u106 106) u127 127),Z864,Z864⟩,⟨(R u68 Z1864 68),(R (R Z5846 u63 63) u127 127),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u20 Z2682 20),Z7091,(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3739,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z879 20),(R Z5027 u107 107),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1885,(R (R Z5856 u63 63) u127 127),Z1885,Z1885⟩,⟨Z2695,Z7099,Z2695,Z2695⟩⟩,⟨⟨Z291,(R Z3999 u76 76),Z291,Z291⟩,⟨(R u7 Z1132 7),Z5301,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 Z2044 56),Z6300,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2950 121),(R Z7252 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z462,(R (R (R Z4720 u63 63) u117 117) u127 127),Z462,Z462⟩,⟨Z1485,(R (R Z5547 u106 106) u117 117),Z1485,Z1485⟩,⟨Z2285,(R Z6555 u28 28),Z2285,Z2285⟩,⟨(R u126 Z3207 126),Z7532,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4871 u76 76) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1732,(R Z5734 u117 117),Z1732,Z1732⟩,⟨(R u57 Z2509 57),Z6926,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3530,(R Z7749 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3778,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R Z5201 u90 90),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨Z1931,Z6056,Z1931,Z1931⟩,⟨Z2772,(R Z7136 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4119 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R Z5355 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,Z6384,Z2083,Z2083⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7294,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R Z4772 u76 76),(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨(R Z1577 u63 63),(R (R Z5607 u63 63) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2345,Z6632,Z2345,Z2345⟩,⟨Z3328,(R Z7593 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z746 71),(R Z4921 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1763 u106 106),(R (R Z5759 u106 106) u107 107),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2585,Z6978,Z2585,Z2585⟩,⟨Z3611,Z7771,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3827,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1049,Z5241,Z1049,Z1049⟩,⟨Z1971,(R Z6132 u28 28),Z1971,Z1971⟩,⟨(R u56 Z2826 56),Z7159,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4309 u63 63) u90 90) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5380 u90 90) u106 106),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2196,Z6444,Z2196,Z2196⟩,⟨(R (R Z3097 u28 28) u64 64),Z7412,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z628,(R (R Z4797 u76 76) u90 90),Z628,Z628⟩,⟨Z1640,(R Z5665 u106 106),Z1640,Z1640⟩,⟨(R (R Z2448 u107 107) u127 127),Z6708,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3415,(R Z7633 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z788,(R (R Z4948 u90 90) u117 117),Z788,Z788⟩,⟨Z1819,(R Z5790 u107 107),Z1819,Z1819⟩,⟨Z2630,Z7042,Z2630,Z2630⟩,⟨Z3661,Z7830,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3864,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1100 u30 30),(R Z5269 u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1997 7),Z6228,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u56 Z2902 56) u64 64),Z7213,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4555 u106 106) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u27 Z1353 27),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z2250,Z6508,Z2250,Z2250⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7483,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z4849 u76 76) u106 106),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u1 Z1672 1),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2482,Z6898,Z2482,Z2482⟩,⟨Z3449,Z7727,Z3449,Z3449⟩⟩,⟨⟨(R u1 Z823 1),(R Z5002 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u68 Z1851 68),(R (R Z5822 u63 63) u127 127),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u56 Z2667 56),Z7075,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3753,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z909,Z5036,Z909,Z909⟩,⟨Z1897,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1897,Z1897⟩,⟨(R Z2716 u84 84),Z7105,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z295,(R (R Z4015 u76 76) u107 107),Z295,Z295⟩,⟨(R u7 Z1141 7),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2058,Z6324,Z2058,Z2058⟩,⟨(R u121 Z2955 121),(R Z7256 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4739 u76 76),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1496,Z5559,Z1496,Z1496⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z6568 u28 28),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3302 126),Z7548,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4882 u63 63) u76 76) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1737,Z5741,Z1737,Z1737⟩,⟨(R u57 Z2525 57),Z6935,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3564,(R Z7754 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3784,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z977 20),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1945 u46 46),Z6080,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u62 Z2781 62),Z7141,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4215 u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1177,(R (R Z5363 u90 90) u106 106),Z1177,Z1177⟩,⟨(R u57 Z2100 57),Z6400,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3020 57),Z7303,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z559,(R Z4777 u76 76),Z559,Z559⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5628 u117 117),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u126 Z2384 126),Z6648,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3373,Z7597,Z3373,Z3373⟩⟩,⟨⟨Z754,Z4929,Z754,Z754⟩,⟨Z1787,(R (R (R Z5767 u63 63) u106 106) u127 127),Z1787,Z1787⟩,⟨Z2602,Z6988,Z2602,Z2602⟩,⟨Z3620,Z7789,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3831,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1070,(R Z5254 u117 117),Z1070,Z1070⟩,⟨Z1975,Z6172,Z1975,Z1975⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7168,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4392,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,(R (R Z5384 u90 90) u107 107),Z1235,Z1235⟩,⟨Z2206,Z6460,Z2206,Z2206⟩,⟨Z3114,Z7436,Z3114,Z3114⟩⟩,⟨⟨Z644,(R (R (R Z4825 u63 63) u76 76) u127 127),Z644,Z644⟩,⟨Z1649,(R Z5673 u107 107),Z1649,Z1649⟩,⟨(R (R Z2452 u107 107) u127 127),Z6886,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3424,Z7655,Z3424,Z3424⟩⟩,⟨⟨Z800,Z4971,Z800,Z800⟩,⟨Z1824,(R Z5797 u107 107),Z1824,Z1824⟩,⟨Z2645,Z7049,Z2645,Z2645⟩,⟨Z3670,Z7846,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3874,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,(R Z5277 u107 107),Z1105,Z1105⟩,⟨(R u71 Z2013 71),Z6244,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2938 57),Z7220,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4587 u63 63) u106 106) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u27 Z1365 27) u28 28),(R (R (R Z5411 u63 63) u90 90) u127 127),(R (R u27 Z1365 27) u28 28),(R (R u27 Z1365 27) u28 28)⟩,⟨Z2254,Z6519,Z2254,Z2254⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7501,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z680,(R (R Z4855 u76 76) u117 117),Z680,Z680⟩,⟨(R u65 Z1694 65),(R Z5710 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2489,Z6903,Z2489,Z2489⟩,⟨Z3458,(R Z7734 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5012 u106 106) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1855,(R Z5833 u117 117),Z1855,Z1855⟩,⟨(R u56 Z2672 56),Z7083,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5047 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1919,Z5918,Z1919,Z1919⟩,⟨Z2729,Z7124,Z2729,Z2729⟩⟩,⟨⟨(R u7 Z302 7),Z4055,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1148 7),(R Z5333 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2071,Z6348,Z2071,Z2071⟩,⟨(R u121 Z2959 121),Z7267,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z500,(R Z4744 u76 76),Z500,Z500⟩,⟨(R u126 Z1535 126),(R (R Z5576 u63 63) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2316 u46 46),Z6584,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3317,Z7562,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z723 7),(R Z4887 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1744,(R (R Z5746 u63 63) u127 127),Z1744,Z1744⟩,⟨(R u121 Z2547 121),Z6942,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3570,(R Z7762 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3801,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R Z5225 u106 106),(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨Z1951,Z6108,Z1951,Z1951⟩,⟨(R u62 Z2789 62),Z7147,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4239 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u56 Z1191 56),(R Z5371 u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6410 u28 28),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u57 (R u27 Z3033 27) 57),(R Z7357 u28 28),(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨Z599,(R (R (R Z4783 u63 63) u76 76) u127 127),Z599,Z599⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5637 u63 63) u127 127),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R Z2396 u106 106),Z6664,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3382,Z7614,Z3382,Z3382⟩⟩,⟨⟨Z771,(R Z4940 u90 90),Z771,Z771⟩,⟨Z1791,(R Z5777 u106 106),Z1791,Z1791⟩,⟨Z2611,(R Z6996 u28 28),Z2611,Z2611⟩,⟨Z3637,Z7799,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),Z3839,(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨(R Z1075 u117 117),Z5260,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1984 7),Z6188,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7178 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z4425,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2242,Z6476,Z2242,Z2242⟩,⟨Z3118,Z7442,Z3118,Z3118⟩⟩,⟨⟨Z650,(R (R (R Z4837 u63 63) u76 76) u127 127),Z650,Z650⟩,⟨Z1654,Z5691,Z1654,Z1654⟩,⟨Z2461,Z6890,Z2461,Z2461⟩,⟨Z3430,(R Z7692 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R Z807 u76 76),(R Z4982 u107 107),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1832,(R Z5802 u107 107),Z1832,Z1832⟩,⟨Z2658,(R Z7058 u28 28),Z2658,Z2658⟩,Z3689⟩⟩,⟨⟨⟨Z268,Z3878,Z268,Z268⟩,⟨Z1118,(R (R (R Z5284 u63 63) u107 107) u127 127),Z1118,Z1118⟩,⟨(R u71 Z2021 71),Z6264,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2942 57),Z7227,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5513,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2258,(R Z6536 u28 28),Z2258,Z2258⟩,⟨(R u126 Z3199 126),(R Z7512 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z691,(R (R Z4861 u76 76) u106 106),Z691,Z691⟩,⟨(R u65 Z1703 65),(R (R (R Z5716 u63 63) u106 106) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2500,(R Z6907 u28 28),Z2500,Z2500⟩,⟨Z3472,(R Z7740 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z854 65),(R Z5016 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1860 68),(R Z5839 u117 117),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u56 Z2678 56),Z7087,(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3762,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u27 (R u20 Z926 20) 27),(R Z5197 u90 90),(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨(R Z1923 u117 117),Z6040,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2740,(R Z7131 u28 28),Z2740,Z2740⟩⟩,⟨⟨(R u7 Z312 7),(R Z4087 u107 107),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1163 71),(R Z5344 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2079 u120 120),(R Z6362 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2963 121),Z7285,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),(R Z4749 u76 76),(R (R (R Z540 u67 67) u76 76) u91 91),(R (R (R Z540 u67 67) u76 76) u91 91)⟩,⟨(R u126 Z1546 126),(R (R Z5586 u63 63) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2336,Z6600,Z2336,Z2336⟩,⟨Z3321,(R Z7589 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4893 u63 63) u76 76) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1757,(R (R Z5754 u106 106) u107 107),Z1757,Z1757⟩,⟨Z2576,(R Z6961 u28 28),Z2576,Z2576⟩,⟨Z3593,(R Z7766 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3820,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1032,(R (R Z5234 u63 63) u127 127),Z1032,Z1032⟩,⟨Z1959,Z6124,Z1959,Z1959⟩,⟨(R u126 Z2816 126),Z7154,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4275 u90 90) u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z5375 u90 90) u106 106),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R Z2159 u46 46),Z6424,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3071,Z7398,Z3071,Z3071⟩⟩,⟨⟨Z621,(R (R Z4791 u76 76) u90 90),Z621,Z621⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5653 u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2423,Z6680,Z2423,Z2423⟩,⟨Z3388,Z7627,Z3388,Z3388⟩⟩,⟨⟨Z780,(R Z4944 u90 90),Z780,Z780⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R Z5784 u106 106) u117 117),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2619,Z7024,Z2619,Z2619⟩,⟨Z3645,Z7813,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),Z3859,(R (R (R u68 Z193 68) u76 76) u84 84),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨Z1082,(R Z5264 u117 117),Z1082,Z1082⟩,⟨(R u7 Z1992 7),Z6208,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u56 Z2888 56),Z7204,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z387,(R Z4519 u107 107),Z387,Z387⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5396 u63 63) u90 90) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2246,(R Z6494 u28 28),Z2246,Z2246⟩,⟨Z3123,(R Z7449 u28 28),Z3123,Z3123⟩⟩,⟨⟨Z654,(R Z4842 u76 76),Z654,Z654⟩,⟨Z1658,(R (R Z5697 u63 63) u127 127),Z1658,Z1658⟩,⟨(R (R Z2477 u46 46) u64 64),Z6894,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3441,Z7697,Z3441,Z3441⟩⟩,⟨⟨Z811,(R Z4987 u117 117),Z811,Z811⟩,⟨Z1846,(R (R Z5812 u107 107) u117 117),Z1846,Z1846⟩,⟨Z2663,Z7068,Z2663,Z2663⟩,Z3696⟩⟩,⟨⟨⟨Z272,(R Z3973 u76 76),Z272,Z272⟩,⟨Z1126,Z5292,Z1126,Z1126⟩,⟨Z2030,Z6284,Z2030,Z2030⟩,⟨(R u57 Z2946 57),Z7243,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z453,(R (R Z4672 u63 63) u127 127),Z453,Z453⟩,⟨Z1464,(R Z5532 u106 106),Z1464,Z1464⟩,⟨Z2264,(R Z6550 u28 28),Z2264,Z2264⟩,⟨(R u126 Z3203 126),(R Z7526 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z702,(R (R Z4866 u76 76) u106 106),Z702,Z702⟩,⟨Z1723,(R (R (R Z5724 u63 63) u107 107) u127 127),Z1723,Z1723⟩,⟨Z2504,Z6919,Z2504,Z2504⟩,⟨Z3515,(R Z7744 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z869,(R Z5021 u107 107),Z869,Z869⟩,⟨Z1865,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1865,Z1865⟩,⟨(R u56 Z2683 56),Z7092,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3733⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29234 ok29234)
