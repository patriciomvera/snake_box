import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s28207 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 918828887084204043) (lf 90117) (lf 90117)) (node (lf 24741897609229) (lf 13422805064) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323595) (lf 1035947768177016922) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577781943) (lf 7674728321559367811092) (lf 16577781943) (lf 16577781943))) (node (node (lf 81000833945388945089052676) (lf 125352782102539) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015777091763) (lf 981879282807259180) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777753) (lf 1130512368053829652) (lf 1777753) (lf 1777753)) (node (lf 3211535) (lf 855785095410728998) (lf 3211535) (lf 3211535))) (node (node (lf 48929945346069) (lf 136347898544152) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691389089) (lf 900819989488533558) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709555343520) (lf 1130517867491098672) (lf 123709555343520) (lf 123709555343520)) (lf 3473723)) (node (node (lf 35736342732825) (lf 11543150636) (lf 35736342732825) (lf 35736342732825)) (node (lf 15436669122) (lf 9150593972437638709312) (lf 15436669122) (lf 15436669122)) (node (lf 893005) (lf 7969903241739952013320) (lf 893005) (lf 893005)) (lf 3539307))) (node (node (node (lf 1335443) (lf 864793387331960843) (lf 1335443) (lf 1335443)) (node (lf 130304007577741) (lf 123159932829786) (lf 130304007577741) (lf 130304007577741)) (node (lf 663631) (lf 126452293779558) (lf 663631) (lf 663631)) (node (lf 1007675) (lf 7969759134248457289750) (lf 1007675) (lf 1007675))) (node (node (lf 647199) (lf 704536) (lf 647199) (lf 647199)) (node (lf 16644513974) (lf 900822184887795764) (lf 16644513974) (lf 16644513974)) (node (lf 16711885001) (lf 1130522263792844822) (lf 16711885001) (lf 16711885001)) (node (lf 3162395) (lf 909831590682116158) (lf 3162395) (lf 3162395))) (node (node (lf 85232590957989897477251082) (lf 9150359765465805717532) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5570650179) (lf 8412724203990356328502) (lf 5570650179) (lf 5570650179)) (node (lf 107598678076771388835266596) (lf 1130522267282505802) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3178821)) (node (node (lf 1335331) (lf 13422362676) (lf 1335331) (lf 1335331)) (node (lf 48933166948361) (lf 1008916274808094792) (lf 48933166948361) (lf 48933166948361)) (node (lf 1958118) (lf 8781316788803793485836) (lf 1958118) (lf 1958118)) (lf 3187075))) (node (node (node (lf 11074084997) (lf 105561572507659) (lf 11074084997) (lf 11074084997)) (node (lf 1564839) (lf 136354877866086) (lf 1564839) (lf 1564839)) (node (lf 123709085556937) (lf 1130494775062216712) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523735103) (lf 7231844337501482516506) (lf 8523735103) (lf 8523735103))) (node (node (lf 1812127763) (lf 1026926274868150296) (lf 1812127763) (lf 1812127763)) (node (lf 9224227824150620029098) (lf 125351037157428) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510321755) (lf 1130507970812559392) (lf 6510321755) (lf 6510321755)) (node (lf 3227941) (lf 7674755369545411149892) (lf 3227941) (lf 3227941))) (node (node (lf 18143888187405) (lf 7379562406379015110684) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953940559313576148996) (lf 7527172404258653405242) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 135805726941383) (lf 7305586267904576503816) (lf 135805726941383) (lf 135805726941383)) (lf 3457357)) (node (node (lf 55528894275619) (lf 123157516910646) (lf 55528894275619) (lf 55528894275619)) (node (lf 972891882211819716) (lf 8412724216084984234060) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 974899) (lf 828752500785184780) (lf 974899) (lf 974899)) (lf 94560952975371))) (node (node (node (lf 79791760533807327459983364) (lf 136347495612423) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12282388627) (lf 837764095804915756) (lf 12282388627) (lf 12282388627)) (node (lf 14564352197) (lf 1130494775330652172) (lf 14564352197) (lf 14564352197)) (node (lf 3514795) (lf 7305766425083811184672) (lf 3514795) (lf 3514795))) (node (node (lf 10182836929063844724740) (lf 123151745466392) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11732417495893935570974) (lf 7527109351664846848054) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 8523538463) (lf 1130512369261789222) (lf 8523538463) (lf 8523538463)) (lf 3178801)) (node (node (lf 846764701413228692) (lf 1116978477548617756) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 8412634141899923931268) (lf 102263037968442) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 991305) (lf 882806691161735176) (lf 991305) (lf 991305)) (lf 3277149)) (node (node (lf 10847144912192639614982) (lf 109964048269376) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13691871426) (lf 123152416637014) (lf 13691871426) (lf 13691871426)) (node (lf 1126035161941164210) (lf 7674521155976508391444) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 1026906483658555403)))) (node (node (node (node (lf 155655) (lf 1116987273641295883) (lf 155655) (lf 155655)) (node (lf 59926403915789) (lf 125358016593996) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871693) (lf 1117012562812010586) (lf 130305886871693) (lf 130305886871693)) (node (lf 141303956299961) (lf 7969930269934786052116) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 95118293049477) (lf 136347898544139) (lf 95118293049477) (lf 95118293049477)) (node (lf 101717107859607) (lf 8265123224305089069100) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882121) (lf 1130488178931875862) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178773) (lf 936849888703545382) (lf 3178773) (lf 3178773))) (node (node (lf 18143619751945) (lf 10469687324) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115557105825) (lf 9150503894947532996662) (lf 106115557105825) (lf 106115557105825)) (node (lf 6913040483) (lf 138004682702958) (lf 6913040483) (lf 6913040483)) (lf 3211583)) (node (node (lf 53328528744465) (lf 109962706092076) (lf 53328528744465) (lf 53328528744465)) (node (lf 4899528773) (lf 1116998268758081600) (lf 4899528773) (lf 4899528773)) (node (lf 7315497005) (lf 5903624713299868942348) (lf 7315497005) (lf 7315497005)) (lf 3539313))) (node (node (node (lf 1089541) (lf 981886979388424203) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488486564) (lf 136354072559706) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449731147) (lf 137998105485324) (lf 7449731147) (lf 7449731147)) (node (lf 1007709) (lf 909828289865531414) (lf 1007709) (lf 1007709))) (node (node (lf 3288473613) (lf 16643981336) (lf 3288473613) (lf 3288473613)) (node (lf 34638576115755) (lf 1116998268757737524) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241869907) (lf 1130494776270176282) (lf 6241869907) (lf 6241869907)) (node (lf 3293467) (lf 909834889216999492) (lf 3293467) (lf 3293467))) (node (node (lf 120409073885339) (lf 1026906483658752028) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161584323) (lf 1026920777712959542) (lf 14161584323) (lf 14161584323)) (node (lf 129757741858980) (lf 5534689829625983565832) (lf 129757741858980) (lf 129757741858980)) (lf 3162439)) (node (node (lf 3422871587) (lf 15033172020) (lf 3422871587) (lf 3422871587)) (node (lf 5436416009) (lf 1035937872572366920) (lf 5436416009) (lf 5436416009)) (node (lf 909361) (lf 7674521151578461880332) (lf 909361) (lf 909361)) (lf 3416479))) (node (node (node (lf 13221601413) (lf 112155958018059) (lf 13221601413) (lf 13221601413)) (node (lf 1450033) (lf 16644030584) (lf 1450033) (lf 1450033)) (node (lf 15034097868) (lf 1130507969201946632) (lf 15034097868) (lf 15034097868)) (node (lf 17248821441) (lf 7453250302382673575962) (lf 17248821441) (lf 17248821441))) (node (node (lf 10403094675) (lf 109956934729752) (lf 10403094675) (lf 10403094675)) (node (lf 12953559227) (lf 1026940568519524404) (lf 12953559227) (lf 12953559227)) (node (lf 6510321693) (lf 1130494776941264932) (lf 6510321693) (lf 6510321693)) (lf 3260711)) (node (node (lf 10478164980977407000588) (lf 8486367050803601473564) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13758931139) (lf 8265060181606887161914) (lf 13758931139) (lf 13758931139)) (node (lf 1108016365720846502) (lf 7231817306008113594376) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3211601)) (node (node (lf 10773348923200854310916) (lf 136351656640566) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 972891882211819656) (lf 9150611993433217990732) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 679987) (lf 7453250294686092181516) (lf 679987) (lf 679987)) (lf 112155286503435))) (node (node (node (lf 1122436) (lf 1026940568519524359) (lf 1122436) (lf 1122436)) (node (lf 1387172460461703204) (lf 864785693569187884) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14497235140) (lf 1130512367516958732) (lf 14497235140) (lf 14497235140)) (node (lf 3211529) (lf 7969930276531855818784) (lf 3211529) (lf 3211529))) (node (node (lf 47830836387863) (lf 8456421400) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115691405495) (lf 9150422830154240180278) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843297) (lf 1130500274902138922) (lf 1843297) (lf 1843297)) (lf 3391797)) (node (node (lf 2214846491) (lf 981870489130188828) (lf 2214846491) (lf 2214846491)) (node (lf 56630151028807) (lf 8043699256020504772672) (lf 56630151028807) (lf 56630151028807)) (node (lf 61030076604459) (lf 972878683709308936) (lf 61030076604459) (lf 61030076604459)) (lf 3318163)) (node (node (lf 58826892337187) (lf 125357211287616) (lf 58826892337187) (lf 58826892337187)) (node (lf 1679437) (lf 125352782102614) (lf 1679437) (lf 1679437)) (node (lf 2023543) (lf 828750302298767380) (lf 2023543) (lf 2023543)) (lf 11543085067)))) (node (node (node (node (lf 548875) (lf 5771788299) (lf 548875) (lf 548875)) (node (lf 11068532859376786243596) (lf 13691240524) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 130305886822541) (lf 1035951068054077536) (lf 130305886822541) (lf 130305886822541)) (node (lf 140754200477880) (lf 828750302432985110) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 94568470126724) (lf 1026906483658555416) (lf 94568470126724) (lf 94568470126724)) (node (lf 9076653869361651925142) (lf 9150593961442522431532) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287234073) (lf 1130494776001740822) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162391) (lf 909828291207708714) (lf 3162391) (lf 3162391))) (node (node (lf 10330573015638421454868) (lf 126454307012636) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 9445602264933595545760) (lf 1026920777310191670) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7181459491) (lf 1130517868430622782) (lf 7181459491) (lf 7181459491)) (lf 3350935)) (node (node (lf 87046201075363972919820304) (lf 123156845821996) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 44535120453641) (lf 918844282260521032) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307430383788) (lf 6493920523659648335884) (lf 130307430383788) (lf 130307430383788)) (lf 3539315))) (node (node (node (lf 4630585349) (lf 102263037575179) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488437388) (lf 15033253984) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712209) (lf 138004682154094) (lf 1712209) (lf 1712209)) (node (lf 2056429) (lf 7969849206241004863510) (lf 2056429) (lf 2056429))) (node (node (lf 5435957257) (lf 5771788312) (lf 5435957257) (lf 5435957257)) (node (lf 11585104751532957909034) (lf 1008916274136809524) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6107586587) (lf 1130511268944838682) (lf 6107586587) (lf 6107586587)) (node (lf 3473693) (lf 1071965575314260038) (lf 3473693) (lf 3473693))) (node (node (lf 119859250954395) (lf 8264961085922410414108) (lf 119859250954395) (lf 119859250954395)) (node (lf 15235342531) (lf 1116992771199942710) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 7231790284410349322248) (lf 1892455) (lf 1892455)) (lf 3293511)) (node (node (lf 12013838499) (lf 16643981364) (lf 12013838499) (lf 12013838499)) (node (lf 110514274869385) (lf 109959619362888) (lf 110514274869385) (lf 110514274869385)) (node (lf 663601) (lf 7010456379322219577356) (lf 663601) (lf 663601)) (lf 3539325))) (node (node (node (lf 7231862348606289805445) (lf 112157300195339) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12953460909) (lf 1116987273641361452) (lf 12953460909) (lf 12953460909)) (node (lf 5839151171) (lf 1130517864806744072) (lf 5839151171) (lf 5839151171)) (node (lf 3195139) (lf 936849887898239002) (lf 3195139) (lf 3195139))) (node (node (lf 12013723795) (lf 109959619084312) (lf 12013723795) (lf 12013723795)) (node (lf 12953559197) (lf 1117015860944044084) (lf 12953559197) (lf 12953559197)) (node (lf 8523620443) (lf 1130514568150859812) (lf 8523620443) (lf 8523620443)) (lf 3195179)) (node (node (lf 103914654638235) (lf 8043681221830785957916) (lf 103914654638235) (lf 103914654638235)) (node (lf 125907840344261) (lf 8265123232001670463546) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870067985174806694) (lf 7231844327605877866504) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178841)) (node (node (lf 125355869642914) (lf 12482953274) (lf 125355869642914) (lf 125355869642914)) (node (lf 58829979623499) (lf 1008926169741606998) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023635) (lf 909828289194442764) (lf 2023635) (lf 2023635)) (lf 10469212171))) (node (node (node (lf 1638537) (lf 119855223881735) (lf 1638537) (lf 1638537)) (node (lf 1499191) (lf 900814489246040108) (lf 1499191) (lf 1499191)) (node (lf 14497120404) (lf 1130534357749841932) (lf 14497120404) (lf 14497120404)) (node (lf 3326217) (lf 828759099465662500) (lf 3326217) (lf 3326217))) (node (node (lf 84023517546408279781031942) (lf 1026943867054456856) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1581121) (lf 8043645207327418089526) (lf 1581121) (lf 1581121)) (node (lf 6510223393) (lf 1130512369530224682) (lf 6510223393) (lf 6510223393)) (lf 3522869)) (node (node (lf 2080595991) (lf 1008892086894460956) (lf 2080595991) (lf 2080595991)) (node (lf 98531217785703672605851654) (lf 1008911876090413120) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176133265261412394) (lf 7305793433487435923464) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3391845)) (node (node (lf 10994736881380117200906) (lf 112163608428616) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 44535388872717) (lf 136347898544214) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523800679) (lf 7969714097152671875092) (lf 8523800679) (lf 8523800679)) (lf 12885426187)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918834384642424843) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739125901) (lf 15435874390) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062962225558880396) (lf 1035953267077333092) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056315) (lf 7969732112650693017622) (lf 2056315) (lf 2056315))) (node (node (lf 918828892453707908) (lf 12214255640) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 136902151184567) (lf 1116987273641803820) (lf 136902151184567) (lf 136902151184567)) (node (lf 12691900403601495359512) (lf 1130507970141470742) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3293463) (lf 972878686393663536) (lf 3293463) (lf 3293463))) (node (node (lf 50031738724379) (lf 7379472334386467536924) (lf 50031738724379) (lf 50031738724379)) (node (lf 4765294659) (lf 8265123229802647207990) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 1130514570432561222) (lf 15504007363) (lf 15504007363)) (lf 3473729)) (node (node (lf 15033704604) (lf 136350985551916) (lf 15033704604) (lf 15033704604)) (node (lf 48933703852101) (lf 1117002666804428872) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449960527) (lf 7305577262904345001996) (lf 7449960527) (lf 7449960527)) (lf 3424633))) (node (node (node (lf 2483200005) (lf 1008911876090232843) (lf 2483200005) (lf 2483200005)) (node (lf 1958065) (lf 15301689444) (lf 1958065) (lf 1958065)) (node (lf 5436448841) (lf 1130485978969063432) (lf 5436448841) (lf 5436448841)) (node (lf 1941693) (lf 7674755344256643710998) (lf 1941693) (lf 1941693))) (node (node (lf 1204243) (lf 1026920777309929496) (lf 1204243) (lf 1204243)) (node (lf 105015911276715) (lf 1026932871938015284) (lf 105015911276715) (lf 105015911276715)) (node (lf 137453652033738) (lf 1130522264061280282) (lf 137453652033738) (lf 137453652033738)) (node (lf 3211553) (lf 1071975470918910040) (lf 3211553) (lf 3211553))) (node (node (lf 18143888236565) (lf 7527109337371195686940) (lf 18143888236565) (lf 18143888236565)) (node (lf 1613893) (lf 8043645209526441345082) (lf 1613893) (lf 1613893)) (node (lf 56631493189671) (lf 5903633718300100444168) (lf 56631493189671) (lf 56631493189671)) (lf 3244363)) (node (node (lf 12013887651) (lf 109963377180726) (lf 12013887651) (lf 12013887651)) (node (lf 119311039013061) (lf 1117004865827684428) (lf 119311039013061) (lf 119311039013061)) (node (lf 958547) (lf 8781343810401557757964) (lf 958547) (lf 958547)) (lf 3441023))) (node (node (node (lf 581639) (lf 123151745466379) (lf 581639) (lf 581639)) (node (lf 3959857203) (lf 9150404810258172526636) (lf 3959857203) (lf 3959857203)) (node (lf 1728707) (lf 1130485979237498892) (lf 1728707) (lf 1728707)) (node (lf 3318163) (lf 8781587012478017601562) (lf 3318163) (lf 3318163))) (node (node (lf 1220629) (lf 1026932871938015256) (lf 1220629) (lf 1220629)) (node (lf 35738356244535) (lf 125352782102580) (lf 35738356244535) (lf 35738356244535)) (node (lf 6107619407) (lf 1130500274633703462) (lf 6107619407) (lf 6107619407)) (lf 3391789)) (node (node (lf 88521223348365) (lf 8412634117704157593628) (lf 88521223348365) (lf 88521223348365)) (node (lf 15369609413) (lf 1026922976736215098) (lf 15369609413) (lf 15369609413)) (node (lf 991335) (lf 828753600028393480) (lf 991335) (lf 991335)) (lf 3359067)) (node (node (lf 125355869642884) (lf 126456320278586) (lf 125355869642884) (lf 125355869642884)) (node (lf 99740291233317385855918090) (lf 1117012562409111638) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056371) (lf 8781559983183671934988) (lf 2056371) (lf 2056371)) (lf 918820090991050763))) (node (node (node (lf 614411) (lf 123152416636939) (lf 614411) (lf 614411)) (node (lf 65425170161687) (lf 900814491930394668) (lf 65425170161687) (lf 65425170161687)) (node (lf 5839151127) (lf 1130494775867523092) (lf 5839151127) (lf 5839151127)) (node (lf 3260685) (lf 972878685588357156) (lf 3260685) (lf 3260685))) (node (node (lf 1491095) (lf 125351439925272) (lf 1491095) (lf 1491095)) (node (lf 1441187619047604256) (lf 7527172402059630149686) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123709622460577) (lf 1130534359763107882) (lf 123709622460577) (lf 123709622460577)) (lf 3522871)) (node (node (lf 253975) (lf 1035913684658733084) (lf 253975) (lf 253975)) (node (lf 13423403202) (lf 9150566950839874437184) (lf 13423403202) (lf 13423403202)) (node (lf 7315742821) (lf 7453376393276635529224) (lf 7315742821) (lf 7315742821)) (lf 3391851)) (node (node (lf 102266125508770) (lf 125357748158536) (lf 102266125508770) (lf 102266125508770)) (node (lf 100344827939109294114947084) (lf 9150593986731289870426) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986798647) (lf 7969786154746709934100) (lf 7986798647) (lf 7986798647)) (lf 15435874315))))) (node (node (node (node (node (lf 155653) (lf 94563771711499) (lf 155653) (lf 155653)) (node (lf 26941055082509) (lf 13690912844) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 1035947769519194202) (lf 114912724082829) (lf 114912724082829)) (node (lf 136356019617974) (lf 7969876226739257507860) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 81000834017446539126980612) (lf 126452293746699) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101717107957927) (lf 1008900880974135340) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348809) (lf 1130514567077117972) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244303) (lf 882806693175001126) (lf 3244303) (lf 3244303))) (node (node (lf 18143619768329) (lf 105563585773596) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691323553) (lf 8265060179407863906358) (lf 106115691323553) (lf 106115691323553)) (node (lf 140752589619360) (lf 1130534360165761072) (lf 140752589619360) (lf 140752589619360)) (lf 3506491)) (node (node (lf 53328528777241) (lf 100067101294636) (lf 53328528777241) (lf 53328528777241)) (node (lf 1646665) (lf 1008911878103760960) (lf 1646665) (lf 1646665)) (node (lf 892973) (lf 7969930263337716285448) (lf 892973) (lf 892973)) (lf 3285391))) (node (node (node (lf 1597587) (lf 900822184887795723) (lf 1597587) (lf 1597587)) (node (lf 103915460010125) (lf 125358956118106) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449747535) (lf 1117019159881777254) (lf 7449747535) (lf 7449747535)) (node (lf 2056411) (lf 7305703369191469744150) (lf 2056411) (lf 2056411))) (node (node (lf 9961593097067841011718) (lf 15033171992) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 136352328261814) (lf 1116994970222805044) (lf 136352328261814) (lf 136352328261814)) (node (lf 136904298930377) (lf 1130534358420930582) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195163) (lf 972881985465417790) (lf 3195163) (lf 3195163))) (node (node (lf 85232590957989897410068490) (lf 900805692213329948) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 6644392003) (lf 8486511180285328752694) (lf 6644392003) (lf 6644392003)) (node (lf 130307497681093) (lf 1130534361910591562) (lf 130307497681093) (lf 130307497681093)) (lf 3195205)) (node (node (lf 2617548835) (lf 13690830900) (lf 2617548835) (lf 2617548835)) (node (lf 4899512329) (lf 9150593976835685220424) (lf 4899512329) (lf 4899512329)) (node (lf 909421) (lf 5682272791614206427148) (lf 909421) (lf 909421)) (lf 3219847))) (node (node (node (lf 13221568645) (lf 918844280247222283) (lf 13221568645) (lf 13221568645)) (node (lf 1958055) (lf 15436071014) (lf 1958055) (lf 1958055)) (node (lf 123159329734856) (lf 1130496974085505032) (lf 123159329734856) (lf 123159329734856)) (node (lf 14093884496544902529086) (lf 7305631313796454940698) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3422773267) (lf 1035933474257109016) (lf 3422773267) (lf 3422773267)) (node (lf 9224227824150620029082) (lf 136347495612468) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241869901) (lf 1130514567882424352) (lf 6241869901) (lf 6241869901)) (node (lf 3162407) (lf 7969930296323065118788) (lf 3162407) (lf 3162407))) (node (node (lf 10477894764999764770828) (lf 864776896133988380) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 11953940561512800755716) (lf 8265042167208377647162) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 131407143297191) (lf 7674521149379438624776) (lf 131407143297191) (lf 131407143297191)) (lf 3490125)) (node (node (lf 55528894341157) (lf 125356540198966) (lf 55528894341157) (lf 55528894341157)) (node (lf 7969930299079227113608) (lf 9150593979034708475980) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1007667) (lf 828753600296828940) (lf 1007667) (lf 1007667)) (lf 102258473893899))) (node (node (node (lf 9740205138888510980100) (lf 136347495612427) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12550824099) (lf 9150422824656682041388) (lf 12550824099) (lf 12550824099)) (node (lf 14564352149) (lf 1130496974353940492) (lf 14564352149) (lf 14564352149)) (node (lf 3547567) (lf 7305793446681575456800) (lf 3547567) (lf 3547567))) (node (node (lf 10537312403) (lf 125351037157400) (lf 10537312403) (lf 10537312403)) (node (lf 11732696719620923932702) (lf 8043618185729653817398) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 12913153246644708950046) (lf 1130514568285077542) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 3211569)) (node (node (lf 846764701413228684) (lf 85770363387932) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1630279) (lf 1116994970625966138) (lf 1630279) (lf 1630279)) (node (lf 61030211084331) (lf 891813890416492552) (lf 61030211084331) (lf 61030211084331)) (lf 3162463)) (node (node (lf 127005875298467) (lf 12885606464) (lf 127005875298467) (lf 127005875298467)) (node (lf 14631403723) (lf 1117015860944044118) (lf 14631403723) (lf 14631403723)) (node (lf 991349) (lf 7969669061156398088212) (lf 991349) (lf 991349)) (lf 85769020735499)))) (node (node (node (node (lf 548871) (lf 94566456066059) (lf 548871) (lf 548871)) (node (lf 11068532859376786292772) (lf 126457528238156) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 130306155323589) (lf 1026943867457142880) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905775325369) (lf 6272586621870053474326) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 112710479093893) (lf 10469212184) (lf 112710479093893) (lf 112710479093893)) (node (lf 135802505322647) (lf 8486484153190006341676) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106505241) (lf 720658412006014998) (lf 48934106505241) (lf 48934106505241)) (node (lf 3195157) (lf 972878685722574886) (lf 3195157) (lf 3195157))) (node (node (lf 48930482233365) (lf 119857237147676) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115288670369) (lf 918834387998048310) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181475939) (lf 1130511271360757822) (lf 7181475939) (lf 7181475939)) (lf 3244351)) (node (node (lf 53330676293657) (lf 112161729380396) (lf 53330676293657) (lf 53330676293657)) (node (lf 40136939708425) (lf 1116998269160849472) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676941) (lf 6051198665889813790732) (lf 15906676941) (lf 15906676941)) (lf 3359091))) (node (node (node (lf 872488965) (lf 1026922976333217803) (lf 872488965) (lf 872488965)) (node (lf 8707655931444491223180) (lf 14630764634) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 647239) (lf 138000118751274) (lf 647239) (lf 647239)) (node (lf 893021) (lf 936849887629803542) (lf 893021) (lf 893021))) (node (node (lf 5435957261) (lf 1032216) (lf 5435957261) (lf 5435957261)) (node (lf 34638576115739) (lf 918844280247222324) (lf 34638576115739) (lf 34638576115739)) (node (lf 6241869899) (lf 1130496975293464602) (lf 6241869899) (lf 6241869899)) (node (lf 3326235) (lf 936856486981271620) (lf 3326235) (lf 3326235))) (node (node (lf 120409073868947) (lf 1116978477548339228) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235326147) (lf 1026920779055136822) (lf 15235326147) (lf 15235326147)) (node (lf 125909249589412) (lf 5903624711100845686792) (lf 125909249589412) (lf 125909249589412)) (lf 3211591)) (node (node (lf 6644097059) (lf 15301640244) (lf 6644097059) (lf 6644097059)) (node (lf 5973286921) (lf 9150620998433449492552) (lf 5973286921) (lf 5973286921)) (node (lf 7449747505) (lf 7969669056758351577100) (lf 7449747505) (lf 7449747505)) (lf 3441021))) (node (node (node (lf 11074183301) (lf 981896874993221643) (lf 11074183301) (lf 11074183301)) (node (lf 4362477613) (lf 900814488306352172) (lf 4362477613) (lf 4362477613)) (node (lf 15034097864) (lf 1130511267736879112) (lf 15034097864) (lf 15034097864)) (node (lf 141303889002688) (lf 7674611231267590848538) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 12013707411) (lf 981894675969933336) (lf 12013707411) (lf 12013707411)) (node (lf 12685107373) (lf 1117012562409111604) (lf 12685107373) (lf 12685107373)) (node (lf 6241755165) (lf 1130496975964553252) (lf 6241755165) (lf 6241755165)) (lf 3309863)) (node (node (lf 10478164982626875768844) (lf 9150449837458353291292) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 125907840311491) (lf 9150503897146556252218) (lf 125907840311491) (lf 125907840311491)) (node (lf 1071983720075411622) (lf 7305604282303086018568) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3244369)) (node (node (lf 125905692565667) (lf 12214845494) (lf 125905692565667) (lf 125905692565667)) (node (lf 972891882211803272) (lf 1035940071595622476) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 111830139851395718072385586) (lf 7969759128750899150860) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 119852807421963))) (node (node (node (lf 13422895236) (lf 1026940568519524363) (lf 13422895236) (lf 13422895236)) (node (lf 1387172460461703188) (lf 9150449846254446313516) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14497235092) (lf 1130514566540247052) (lf 14497235092) (lf 14497235092)) (node (lf 3227913) (lf 828753601907441700) (lf 3227913) (lf 3227913))) (node (node (lf 47832447000599) (lf 1008926169741606936) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953575611) (lf 837769594705231926) (lf 12953575611) (lf 12953575611)) (node (lf 6510321745) (lf 138001058709546) (lf 6510321745) (lf 6510321745)) (lf 3424565)) (node (node (lf 2214846487) (lf 8412724189696705167388) (lf 2214846487) (lf 2214846487)) (node (lf 56630687899719) (lf 8265060184905422045248) (lf 56630687899719) (lf 56630687899719)) (node (lf 58830516477995) (lf 7305766411889671651336) (lf 58830516477995) (lf 58830516477995)) (lf 3342687)) (node (node (lf 58827831877675) (lf 126456722931776) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921925) (lf 126452293746774) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523817079) (lf 7231844334202947633172) (lf 8523817079) (lf 8523817079)) (lf 425995)))) (node (node (node (node (lf 286739) (lf 119852807651339) (lf 286739) (lf 286739)) (node (lf 97318390292621) (lf 14630469718) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062963875027697860) (lf 1117015860944126048) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1153058410315055288) (lf 7674566193072293806102) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 112160656171140) (lf 1035913683047514136) (lf 112160656171140) (lf 112160656171140)) (node (lf 9076626847213796245654) (lf 1008900882987483180) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769369) (lf 1130496975025029142) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211543) (lf 882806693846089776) (lf 3211543) (lf 3211543))) (node (node (lf 10330573015638421438472) (lf 136349911810076) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 9445602264933595480224) (lf 1035927976699150390) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15504023779) (lf 1130534361105285182) (lf 15504023779) (lf 15504023779)) (lf 3375425)) (node (node (lf 87046201075363972919787536) (lf 125355869110316) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5973286983) (lf 9150503904843137646664) (lf 5973286983) (lf 5973286983)) (node (lf 1957999) (lf 828743704692031500) (lf 1957999) (lf 1957999)) (lf 3252619))) (node (node (node (lf 1409392645) (lf 918839882200645643) (lf 1409392645) (lf 1409392645)) (node (lf 1450155) (lf 136354475212896) (lf 1450155) (lf 1450155)) (node (lf 5436465225) (lf 1130480481410842632) (lf 5436465225) (lf 5436465225)) (node (lf 2056381) (lf 7674728322658879438870) (lf 2056381) (lf 2056381))) (node (node (lf 3288604689) (lf 123151745187864) (lf 3288604689) (lf 3288604689)) (node (lf 11585104751532957909018) (lf 1117002666804314164) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6107521051) (lf 1130512368456482842) (lf 6107521051) (lf 6107521051)) (node (lf 3490077) (lf 936859785516154954) (lf 3490077) (lf 3490077))) (node (node (lf 981886983818403986) (lf 8412535038512355262492) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 14161633475) (lf 1116992771602710582) (lf 14161633475) (lf 14161633475)) (node (lf 7449927751) (lf 7305577260705321746440) (lf 7449927751) (lf 7449927751)) (lf 3342663)) (node (node (lf 15235063971) (lf 1032244) (lf 15235063971) (lf 15235063971)) (node (lf 119311039013063) (lf 1117002667207360584) (lf 119311039013063) (lf 119311039013063)) (node (lf 1657385143260282928) (lf 7231817308207136849932) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 3359103))) (node (node (node (lf 73735) (lf 1117004865827602443) (lf 73735) (lf 73735)) (node (lf 12886352044) (lf 7379517379178834346028) (lf 12886352044) (lf 12886352044)) (node (lf 6107586627) (lf 1130522262853320712) (lf 6107586627) (lf 6107586627)) (node (lf 3219847) (lf 7674701303260138422298) (lf 3219847) (lf 3219847))) (node (node (lf 14161207443) (lf 112155958018072) (lf 14161207443) (lf 14161207443)) (node (lf 12684992669) (lf 123153758814260) (lf 12684992669) (lf 12684992669)) (node (lf 6510272591) (lf 972867687720615972) (lf 6510272591) (lf 6510272591)) (lf 3244331)) (node (node (lf 86322065875085) (lf 8265042150715703230492) (lf 86322065875085) (lf 86322065875085)) (node (lf 112713432342661) (lf 8486484160886587736122) (lf 112713432342661) (lf 112713432342661)) (node (lf 843877) (lf 7305631303900850290696) (lf 843877) (lf 843877)) (lf 3227993)) (node (node (lf 1026915284114751620) (lf 119859250413626) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979607107) (lf 1026940568519524438) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023603) (lf 7453340366678639755276) (lf 2023603) (lf 2023603)) (lf 774704900767711243))) (node (node (node (lf 106507) (lf 119855223881739) (lf 106507) (lf 106507)) (node (lf 34638307680279) (lf 8043681230626878980140) (lf 34638307680279) (lf 34638307680279)) (node (lf 5973401671) (lf 1130485979774369812) (lf 5973401671) (lf 5973401671)) (node (lf 3178765) (lf 7969786163542802956324) (lf 3178765) (lf 3178765))) (node (node (lf 12215050386) (lf 1035951066443415576) (lf 12215050386) (lf 12215050386)) (node (lf 35738356162593) (lf 8265006136212335362102) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332287299617) (lf 1130514568553513002) (lf 53332287299617) (lf 53332287299617)) (lf 3359031)) (node (node (lf 4228112411) (lf 1026906484061798428) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768226848774) (lf 1116998268757917760) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 109412288167125515646877738) (lf 7453367386077380771848) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3424613)) (node (node (lf 12550774955) (lf 13422477384) (lf 12550774955) (lf 12550774955)) (node (lf 51132458639373) (lf 8412724223781565628506) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523800663) (lf 7969732111551181389844) (lf 8523800663) (lf 8523800663)) (lf 13690830859)))) (node (node (node (node (lf 1204357) (lf 981884780365135883) (lf 1204357) (lf 1204357)) (node (lf 97318390243469) (lf 868438) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062963875027648652) (lf 1117018059967381604) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1040507) (lf 828753600967917590) (lf 1040507) (lf 1040507))) (node (node (lf 139275) (lf 12482723864) (lf 139275) (lf 139275)) (node (lf 12886417590) (lf 94566456573996) (lf 12886417590) (lf 12886417590)) (node (lf 12691900407449987383320) (lf 1130512368188047382) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3326231) (lf 1071957878195994672) (lf 3326231) (lf 3326231))) (node (node (lf 50031738740763) (lf 7527046286976412385308) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033730115) (lf 8412697182392592056374) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 1130517868967493702) (lf 15504007331) (lf 15504007331)) (lf 3506497)) (node (node (lf 123158188531868) (lf 11543756844) (lf 123158188531868) (lf 123158188531868)) (node (lf 5436416069) (lf 8265123239698251857992) (lf 5436416069) (lf 5436416069)) (node (lf 8523735143) (lf 7453151215494289850380) (lf 8523735143) (lf 8523735143)) (lf 3449251))) (node (node (node (lf 4630683653) (lf 105560230330379) (lf 4630683653) (lf 4630683653)) (node (lf 1400999) (lf 136354743648356) (lf 1400999) (lf 1400999)) (node (lf 6510223437) (lf 1130488177992351752) (lf 6510223437) (lf 6510223437)) (node (lf 140754267504828) (lf 7969903249436533407766) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 1543675923) (lf 900822184887795736) (lf 1543675923) (lf 1543675923)) (node (lf 105015911276699) (lf 1117004865827602484) (lf 105015911276699) (lf 105015911276699)) (node (lf 137453652033690) (lf 1130534358689366042) (lf 137453652033690) (lf 137453652033690)) (node (lf 3244321) (lf 7674737351848366751806) (lf 3244321) (lf 3244321))) (node (node (lf 18143888236557) (lf 8043618171436002656284) (lf 18143888236557) (lf 18143888236557)) (node (lf 55530505183301) (lf 8486367067296275890234) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029808136231) (lf 828744803935240200) (lf 61029808136231) (lf 61029808136231)) (lf 3260747)) (node (node (lf 15235113123) (lf 112162400469046) (lf 15235113123) (lf 15235113123)) (node (lf 114912455598217) (lf 112158642454604) (lf 114912455598217) (lf 114912455598217)) (node (lf 1007735) (lf 6272613637970259607564) (lf 1007735) (lf 1007735)) (lf 3473791))) (node (node (node (lf 1122313) (lf 125351037157387) (lf 1122313) (lf 1122313)) (node (lf 3959873587) (lf 7084387488397454164012) (lf 3959873587) (lf 3959873587)) (node (lf 1728659) (lf 1130488178260787212) (lf 1728659) (lf 1728659)) (node (lf 3326211) (lf 828753601639006240) (lf 3326211) (lf 3326211))) (node (node (lf 29138736029715) (lf 1035940071326973976) (lf 29138736029715) (lf 29138736029715)) (node (lf 69823350956091) (lf 136347495776308) (lf 69823350956091) (lf 69823350956091)) (node (lf 8523571287) (lf 138001058676774) (lf 8523571287) (lf 8523571287)) (lf 3440941)) (node (node (lf 103914654638221) (lf 9150503880653881835548) (lf 103914654638221) (lf 103914654638221)) (node (lf 13758931077) (lf 1035930175990972474) (lf 13758931077) (lf 13758931077)) (node (lf 843849) (lf 7674593206973476683784) (lf 843849) (lf 843849)) (lf 3440987)) (node (node (lf 1324087979878400006) (lf 12483117114) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 99740291233317385788735498) (lf 119855223881814) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859795) (lf 5903633724897170210836) (lf 1859795) (lf 1859795)) (lf 85767678558219))) (node (node (node (lf 1155085) (lf 1117015860944044043) (lf 1155085) (lf 1155085)) (node (lf 11437512784544503578662) (lf 8043699245025388494892) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7986667591) (lf 1130496974890811412) (lf 7986667591) (lf 7986667591)) (node (lf 3293453) (lf 1071957877390688292) (lf 3293453) (lf 3293453))) (node (node (lf 12215050386) (lf 1117018059967332376) (lf 12215050386) (lf 12215050386)) (node (lf 175926222913568) (lf 900819986804178998) (lf 175926222913568) (lf 175926222913568)) (node (lf 141302345441441) (lf 1130507971886301232) (lf 141302345441441) (lf 141302345441441)) (lf 3359035)) (node (node (lf 516127) (lf 1116978477548781596) (lf 516127) (lf 516127)) (node (lf 126457260597442) (lf 981890280339488832) (lf 126457260597442) (lf 126457260597442)) (node (lf 7315742797) (lf 7674737322161552801800) (lf 7315742797) (lf 7315742797)) (lf 3441003)) (node (node (lf 1417261) (lf 126457259802696) (lf 1417261) (lf 1417261)) (node (lf 100344827939107644646129676) (lf 1008926171754922074) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7986667575) (lf 936849887495585812) (lf 7986667575) (lf 7986667575)) (lf 16643981323))))) (node (node (node (node (node (lf 286725) (lf 981879282806915083) (lf 286725) (lf 286725)) (node (lf 59926672416805) (lf 119860458373196) (lf 59926672416805) (lf 59926672416805)) (node (lf 130305886871749) (lf 1117012562409242714) (lf 130305886871749) (lf 130305886871749)) (node (lf 2039929) (lf 7674737328758622568468) (lf 2039929) (lf 2039929))) (node (node (lf 81000834017453136398098442) (lf 136347495776267) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 105015777091751) (lf 1116987273641639980) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769431) (lf 1130522263658627092) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260687) (lf 891813892429758502) (lf 3260687) (lf 3260687))) (node (node (lf 48930482233367) (lf 109961632350236) (lf 48930482233367) (lf 48930482233367)) (node (lf 141300197744801) (lf 8412634131997808754742) (lf 141300197744801) (lf 141300197744801)) (node (lf 140752589553824) (lf 138001461477438) (lf 140752589553824) (lf 140752589553824)) (lf 3522875)) (node (node (lf 53330676293661) (lf 102266124582956) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535120453701) (lf 8486529200181396406336) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693645) (lf 5534689831825006821388) (lf 7315693645) (lf 7315693645)) (lf 3457393))) (node (node (node (lf 1597603) (lf 918836583665713163) (lf 1597603) (lf 1597603)) (node (lf 130303739076749) (lf 126458467762266) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214727) (lf 136347898544234) (lf 5302214727) (lf 5302214727)) (node (lf 2056379) (lf 7969786155846221561878) (lf 2056379) (lf 2056379))) (node (node (lf 1140957193) (lf 15301640216) (lf 1140957193) (lf 1140957193)) (node (lf 16644571321) (lf 900825483422728244) (lf 16644571321) (lf 16644571321)) (node (lf 136354476007624) (lf 1130491477735243802) (lf 136354476007624) (lf 136354476007624)) (node (lf 3244315) (lf 1071961177267748926) (lf 3244315) (lf 3244315))) (node (node (lf 102814874558611) (lf 918820090991247388) (lf 102814874558611) (lf 102814874558611)) (node (lf 13356277955) (lf 9150593966940080570422) (lf 13356277955) (lf 13356277955)) (node (lf 130307497435301) (lf 1130534362313244752) (lf 130307497435301) (lf 130307497435301)) (lf 3227973)) (node (node (lf 2885984291) (lf 704564) (lf 2885984291) (lf 2885984291)) (node (lf 5973352521) (lf 1008916276150272072) (lf 5973352521) (lf 5973352521)) (node (lf 7449976881) (lf 6272568601973985820684) (lf 7449976881) (lf 7449976881)) (lf 3375485))) (node (node (node (lf 10000375941) (lf 981894675969933323) (lf 10000375941) (lf 10000375941)) (node (lf 1958079) (lf 16643981418) (lf 1958079) (lf 1958079)) (node (lf 123159329734856) (lf 1130500272620437512) (lf 123159329734856) (lf 123159329734856)) (node (lf 17249018081) (lf 828752501724708890) (lf 17249018081) (lf 17249018081))) (node (node (lf 5570256915) (lf 105561572507672) (lf 5570256915) (lf 5570256915)) (node (lf 9224227824150619963546) (lf 8456421428) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241869853) (lf 1130517866417356832) (lf 6241869853) (lf 6241869853)) (node (lf 3211559) (lf 7969930297422576746566) (lf 3211559) (lf 3211559))) (node (node (lf 10478164982626875818004) (lf 8043645193033766928412) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 112713432342723) (lf 900822188511789114) (lf 112713432342723) (lf 112713432342723)) (node (lf 135805189808295) (lf 7969669054559328321544) (lf 135805189808295) (lf 135805189808295)) (lf 3539277)) (node (node (lf 55528894275589) (lf 126456051843126) (lf 55528894275589) (lf 55528894275589)) (node (lf 936859236700815496) (lf 1008918475173527628) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 811091) (lf 828755799320117260) (lf 811091) (lf 811091)) (lf 105557411430411))) (node (node (node (lf 9740205143286557491204) (lf 8456421387) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12550824083) (lf 837764097147093036) (lf 12550824083) (lf 12550824083)) (node (lf 14161584277) (lf 1130500272888872972) (lf 14161584277) (lf 14161584277)) (node (lf 3383707) (lf 7674728328156437577760) (lf 3383707) (lf 3383707))) (node (node (lf 10537312389) (lf 7114244120) (lf 10537312389) (lf 10537312389)) (node (lf 11732696719620923899934) (lf 8486340043499488362550) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 12913288357932333383710) (lf 1130517866820010022) (lf 12913288357932333383710) (lf 12913288357932333383710)) (lf 3244337)) (node (node (lf 846763051944411276) (lf 8412697168098940895260) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 47833655337027) (lf 7527172407557188288576) (lf 47833655337027) (lf 47833655337027)) (node (lf 59930564976683) (lf 909828288926007304) (lf 59930564976683) (lf 59930564976683)) (lf 3211615)) (node (node (lf 126456052375714) (lf 119859653066816) (lf 126456052375714) (lf 126456052375714)) (node (lf 119860459299010) (lf 123153758814294) (lf 119860459299010) (lf 119860459299010)) (node (lf 958565) (lf 7231817312605183361044) (lf 958565) (lf 958565)) (lf 1116978477548142603)))) (node (node (node (node (lf 155659) (lf 102258474123275) (lf 155659) (lf 155659)) (node (lf 11068532859376786292748) (lf 13691076684) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 114912724033677) (lf 9150612004428334268512) (lf 114912724033677) (lf 114912724033677)) (node (lf 141303956054201) (lf 7453178242589612261398) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 112711552835717) (lf 85767678558232) (lf 112711552835717) (lf 112711552835717)) (node (lf 7010591510958326464662) (lf 9150566939844758159404) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882073) (lf 1130491477466808342) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227925) (lf 1071957877524906022) (lf 3227925) (lf 3227925))) (node (node (lf 48929945329673) (lf 123155772080156) (lf 48929945329673) (lf 48929945329673)) (node (lf 141300197630113) (lf 981884780365398070) (lf 141300197630113) (lf 141300197630113)) (node (lf 7181492323) (lf 1130512370872401982) (lf 7181492323) (lf 7181492323)) (lf 3277119)) (node (node (lf 87045020344130017658339344) (lf 11543429164) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 48933703852103) (lf 8043699260418551283784) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676909) (lf 6124985642184786214924) (lf 15906676909) (lf 15906676909)) (lf 3391859))) (node (node (node (lf 1409359877) (lf 102261695397899) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488486540) (lf 125359358771296) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449731143) (lf 138001460928574) (lf 7449731143) (lf 7449731143)) (node (lf 1711434936395595868) (lf 972878684648833046) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 2214731785) (lf 1116987273641295896) (lf 2214731785) (lf 2214731785)) (node (lf 34638576050203) (lf 109956934729780) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241869851) (lf 1130500273828397082) (lf 6241869851) (lf 6241869851)) (node (lf 3375389) (lf 936857586492899398) (lf 3375389) (lf 3375389))) (node (node (lf 102265051635858) (lf 7379517370382741323804) (lf 102265051635858) (lf 102265051635858)) (node (lf 13624729795) (lf 1035927976967716918) (lf 13624729795) (lf 13624729795)) (node (lf 1062975421309026468) (lf 828743704423596040) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3227975)) (node (node (lf 11208532131) (lf 15435874356) (lf 11208532131) (lf 11208532131)) (node (lf 114912455614661) (lf 1035937873914544200) (lf 114912455614661) (lf 114912455614661)) (node (lf 893009) (lf 6272586616372495335436) (lf 893009) (lf 893009)) (lf 3473789))) (node (node (node (lf 13221666949) (lf 1026932871938015239) (lf 13221666949) (lf 13221666949)) (node (lf 4362477585) (lf 1008900880973856812) (lf 4362477585) (lf 4362477585)) (node (lf 1728595) (lf 1130512367248523272) (lf 1728595) (lf 1728595)) (node (lf 3162371) (lf 7674638252865355120666) (lf 3162371) (lf 3162371))) (node (node (lf 14161191059) (lf 1008916274136809496) (lf 14161191059) (lf 14161191059)) (node (lf 12685107357) (lf 119855223881780) (lf 12685107357) (lf 12685107357)) (node (lf 12839366271999406604316) (lf 1130500274499485732) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 3326247)) (node (node (lf 88521223397525) (lf 864776898818342940) (lf 88521223397525) (lf 88521223397525)) (node (lf 15369543875) (lf 1116994970223034426) (lf 15369543875) (lf 15369543875)) (node (lf 1108012517094375590) (lf 7674539163777948139528) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3342673)) (node (node (lf 125905692565637) (lf 105565599039546) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 1117004865827848268) (lf 1663051) (lf 1663051)) (node (lf 2056439) (lf 828759097855049740) (lf 2056439) (lf 2056439)) (lf 123151744958475))) (node (node (node (lf 13422895236) (lf 119853881704459) (lf 13422895236) (lf 13422895236)) (node (lf 11363716796102272647188) (lf 864785694911365164) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 118761350267028) (lf 936825696159399948) (lf 118761350267028) (lf 118761350267028)) (node (lf 3260681) (lf 828755800930730020) (lf 3260681) (lf 3260681))) (node (node (lf 84022336846697872777953286) (lf 1026940568519524376) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819325111) (lf 7379562420672666271798) (lf 12819325111) (lf 12819325111)) (node (lf 6510288977) (lf 1130507971483648042) (lf 6510288977) (lf 6510288977)) (lf 3473717)) (node (node (lf 4228128799) (lf 8486511165991677591580) (lf 4228128799) (lf 4228128799)) (node (lf 56630687883331) (lf 9150503900445091135552) (lf 56630687883331) (lf 56630687883331)) (node (lf 109412288176133265261609034) (lf 7674701293364533772296) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3490145)) (node (node (lf 10994520700901422022666) (lf 136352327729216) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 44535388921869) (lf 136347495776342) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147479) (lf 7305631310497920057364) (lf 8121147479) (lf 8121147479)) (lf 12214255627)))) (node (node (node (node (lf 548883) (lf 136347495333899) (lf 548883) (lf 548883)) (node (lf 130304007577771) (lf 15033172054) (lf 130304007577771) (lf 130304007577771)) (node (lf 936861435992506508) (lf 123153758896224) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 136905708208312) (lf 7969714098252183502870) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 112161729912964) (lf 85770362912792) (lf 112161729912964) (lf 112161729912964)) (node (lf 9076653869361651826838) (lf 1026915280154820652) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426767385) (lf 1130500273559961622) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227927) (lf 891813893100847152) (lf 3227927) (lf 3227927))) (node (node (lf 1269787) (lf 10470015004) (lf 1269787) (lf 1269787)) (node (lf 9445602263833815416992) (lf 1116992771199778870) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15369789635) (lf 1130517868833275972) (lf 15369789635) (lf 15369789635)) (lf 3408193)) (node (node (lf 123708011454621) (lf 126455380754476) (lf 123708011454621) (lf 123708011454621)) (node (lf 48933166964745) (lf 918844283602698312) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449960551) (lf 7010429357724455305228) (lf 7449960551) (lf 7449960551)) (lf 3375481))) (node (node (node (lf 2483134469) (lf 105558888153099) (lf 2483134469) (lf 2483134469)) (node (lf 1450151) (lf 15033417824) (lf 1450151) (lf 1450151)) (node (lf 6510223439) (lf 1130484879457419272) (lf 6510223439) (lf 6510223439)) (node (lf 2105581) (lf 7969876227838769135638) (lf 2105581) (lf 2105581))) (node (node (lf 5436088337) (lf 125351036878872) (lf 5436088337) (lf 5436088337)) (node (lf 11585104751532957843482) (lf 109959619084340) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584816600607743361050) (lf 1130514567479771162) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3522845) (lf 972888582535184458) (lf 3522845) (lf 3522845))) (node (node (lf 119859250946194) (lf 9150404801462079504412) (lf 119859250946194) (lf 119859250946194)) (node (lf 15235375299) (lf 7379562422871689527354) (lf 15235375299) (lf 15235375299)) (node (lf 7449927719) (lf 7674512142180183867400) (lf 7449927719) (lf 7449927719)) (lf 3162443)) (node (node (lf 12013854883) (lf 102266795671606) (lf 12013854883) (lf 12013854883)) (node (lf 114912455614601) (lf 1008918473160179788) (lf 114912455614601) (lf 114912455614601)) (node (lf 974965) (lf 7305604284502109274124) (lf 974965) (lf 974965)) (lf 3383707))) (node (node (node (lf 188423) (lf 112158642372619) (lf 188423) (lf 188423)) (node (lf 1466419) (lf 8264961094718503436332) (lf 1466419) (lf 1466419)) (node (lf 6107586579) (lf 1130534357481406472) (lf 6107586579) (lf 6107586579)) (node (lf 3252619) (lf 7674728324857902694426) (lf 3252619) (lf 3252619))) (node (node (lf 12013756563) (lf 981896874993221656) (lf 12013756563) (lf 12013756563)) (node (lf 864795044787617948) (lf 125351439925300) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 8523620439) (lf 1130534359360454692) (lf 8523620439) (lf 8523620439)) (lf 3309867)) (node (node (lf 103914386186389) (lf 900805694495195164) (lf 103914386186389) (lf 103914386186389)) (node (lf 15369576645) (lf 981886980462428218) (lf 15369576645) (lf 15369576645)) (node (lf 8121016421) (lf 7674566185375712411656) (lf 8121016421) (lf 8121016421)) (lf 3277145)) (node (node (lf 125355399856260) (lf 123157785346106) (lf 125355399856260) (lf 125355399856260)) (node (lf 99739700883462732043010058) (lf 1035947767908483158) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056419) (lf 7969885229540465754124) (lf 2056419) (lf 2056419)) (lf 837755296490422283))) (node (node (node (lf 221195) (lf 1026943867054456839) (lf 221195) (lf 221195)) (node (lf 34638307581975) (lf 8265042159511796252716) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973401623) (lf 1130488178797658132) (lf 5973401623) (lf 5973401623)) (node (lf 3195149) (lf 882806693040783396) (lf 3195149) (lf 3195149))) (node (node (lf 1237138) (lf 1117015860944044056) (lf 1237138) (lf 1237138)) (node (lf 175926223028272) (lf 8486367065097252634678) (lf 175926223028272) (lf 175926223028272)) (node (lf 12986944727638820388896) (lf 1130517867088445482) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3408183)) (node (node (lf 253979) (lf 9150611967044938924060) (lf 253979) (lf 253979)) (node (lf 98531217821735768159698950) (lf 105561572687936) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941613) (lf 7674728314962298044424) (lf 1941613) (lf 1941613)) (lf 3457381)) (node (node (lf 102815948431523) (lf 119860189937736) (lf 102815948431523) (lf 102815948431523)) (node (lf 100344827939109294114947140) (lf 8486511200076538052698) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523800631) (lf 828753600833699860) (lf 8523800631) (lf 8523800631)) (lf 14630469643)))) (node (node (node (node (lf 1335429) (lf 1008906378532012043) (lf 1335429) (lf 1335429)) (node (lf 130304007577765) (lf 16643981398) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465227) (lf 125352782151780) (lf 5436465227) (lf 5436465227)) (node (lf 1007723) (lf 7969741119849947774998) (lf 1007723) (lf 1007723))) (node (node (lf 253969) (lf 12885426200) (lf 253969) (lf 253969)) (node (lf 136352328261814) (lf 1116987274044571692) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101272265) (lf 1130514567211335702) (lf 15101272265) (lf 15101272265)) (node (lf 3408153) (lf 7969885249331675054128) (lf 3408153) (lf 3408153))) (node (node (lf 85231410240267290920763402) (lf 8412490002516081475612) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033746499) (lf 9150566945342316298294) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 1130534361642156102) (lf 1876069) (lf 1876069)) (lf 3522881)) (node (node (lf 15033958561) (lf 12214255668) (lf 15033958561) (lf 15033958561)) (node (lf 44535120437257) (lf 9150566955237920948296) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438324327) (lf 7674512144379207122956) (lf 69826438324327) (lf 69826438324327)) (lf 3506553))) (node (node (node (lf 9463472261) (lf 1116998268757737483) (lf 9463472261) (lf 9463472261)) (node (lf 1564843) (lf 15301853284) (lf 1564843) (lf 1564843)) (node (lf 6510223433) (lf 1130491476527284232) (lf 6510223433) (lf 6510223433)) (node (lf 8523800687) (lf 7969930271034297679894) (lf 8523800687) (lf 8523800687))) (node (node (lf 1812111379) (lf 1116994970222805016) (lf 1812111379) (lf 1812111379)) (node (lf 105015911211163) (lf 119852807929908) (lf 105015911211163) (lf 105015911211163)) (node (lf 137453651968154) (lf 1130496975696117792) (lf 137453651968154) (lf 137453651968154)) (node (lf 3277089) (lf 7674737355146901635140) (lf 3277089) (lf 3277089))) (node (node (lf 15944730714125) (lf 837755299711893532) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953832472922519257092) (lf 9150449853951027707962) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407143526599) (lf 7010438362724686807048) (lf 131407143526599) (lf 131407143526599)) (lf 3342667)) (node (node (lf 8338730055520019054755) (lf 12214517814) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119310502109321) (lf 8265123241897275113548) (lf 119310502109321) (lf 119310502109321)) (node (lf 974947) (lf 7231844329804901122060) (lf 974947) (lf 974947)) (lf 3539327))) (node (node (node (lf 40133852274697) (lf 126450683002891) (lf 40133852274697) (lf 40133852274697)) (node (lf 12550856883) (lf 7379535393577343860780) (lf 12550856883) (lf 12550856883)) (node (lf 14698569923) (lf 1130491476795719692) (lf 14698569923) (lf 14698569923)) (node (lf 3449251) (lf 936849888300892192) (lf 3449251) (lf 3449251))) (node (node (lf 29139004497941) (lf 1117004865827602456) (lf 29139004497941) (lf 29139004497941)) (node (lf 69823350956087) (lf 136347898544180) (lf 69823350956087) (lf 69823350956087)) (node (lf 8523571279) (lf 1130507971215212582) (lf 8523571279) (lf 8523571279)) (lf 3457325)) (node (node (lf 103914386137229) (lf 1008892084881113116) (lf 103914386137229) (lf 103914386137229)) (node (lf 125907840311429) (lf 1035930177333149754) (lf 125907840311429) (lf 125907840311429)) (node (lf 991333) (lf 7674611221371986198536) (lf 991333) (lf 991333)) (lf 3473755)) (node (node (lf 1324114368157466630) (lf 136351925076026) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 120410282221763) (lf 1026943867054456918) (lf 120410282221763) (lf 120410282221763)) (node (lf 1859763) (lf 828744804740546580) (lf 1859763) (lf 1859763)) (lf 981870486713761803))) (node (node (node (lf 42334217805837) (lf 123153758814219) (lf 42334217805837) (lf 42334217805837)) (node (lf 11437512784544503578646) (lf 918828889097732140) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5839052823) (lf 1130500273425743892) (lf 5839052823) (lf 5839052823)) (node (lf 3326221) (lf 828755801064947750) (lf 3326221) (lf 3326221))) (node (node (lf 18143619768341) (lf 136347495776280) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691421857) (lf 900819988146356278) (lf 106115691421857) (lf 106115691421857)) (node (lf 141302345375905) (lf 1130512369932877872) (lf 141302345375905) (lf 141302345375905)) (lf 3391803)) (node (node (lf 1318945) (lf 85770363551772) (lf 1318945) (lf 1318945)) (node (lf 126457260597442) (lf 8412724209487914467392) (lf 126457260597442) (lf 126457260597442)) (node (lf 7315742765) (lf 7969885227341442498568) (lf 7315742765) (lf 7315742765)) (lf 3457387)) (node (node (lf 26941055131685) (lf 13422641224) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114897932) (lf 1026940568922259546) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16712130791) (lf 972878684514615316) (lf 16712130791) (lf 16712130791)) (lf 1032203))))) (node (node (node (node (node (lf 548869) (lf 1026915279751708683) (lf 548869) (lf 548869)) (node (lf 59926672416781) (lf 123158993305676) (lf 59926672416781) (lf 59926672416781)) (node (lf 112713566560397) (lf 119855224012890) (lf 112713566560397) (lf 112713566560397)) (node (lf 1693419988264583256) (lf 7969885233938512265236) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 81000834017453136196747268) (lf 8456585227) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 105015777091735) (lf 94566456410156) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287348761) (lf 1130534358286712852) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293455) (lf 909828290939273254) (lf 3293455) (lf 3293455))) (node (node (lf 48929945346057) (lf 112160655638556) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115557171361) (lf 8486421108292781178934) (lf 106115557171361) (lf 106115557171361)) (node (lf 1153045214162190496) (lf 138002266783818) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3162431)) (node (node (lf 35736342700049) (lf 105564659515436) (lf 35736342700049) (lf 35736342700049)) (node (lf 48933166964805) (lf 1035933475868033088) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693613) (lf 5682263784414951669772) (lf 7315693613) (lf 7315693613)) (lf 3482023))) (node (node (node (lf 106663500726404) (lf 102260353220619) (lf 106663500726404) (lf 106663500726404)) (node (lf 6936768500368374268044) (lf 14630600794) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 647243) (lf 137997837049864) (lf 647243) (lf 647243)) (node (lf 1007725) (lf 855785094336987158) (lf 1007725) (lf 1007725))) (node (node (lf 2214731789) (lf 15435874328) (lf 2214731789) (lf 2214731789)) (node (lf 1531963) (lf 1008911876090232884) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 1130493676758532122) (lf 1794139) (lf 1794139)) (node (lf 3277083) (lf 891820490707484740) (lf 3277083) (lf 3277083))) (node (node (lf 120407060603027) (lf 1008892084880834588) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624713411) (lf 1008906380545622070) (lf 13624713411) (lf 13624713411)) (node (lf 129757741859012) (lf 5460866824533992112136) (lf 129757741859012) (lf 129757741859012)) (lf 3342661)) (node (node (lf 2886000675) (lf 14630469684) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852041) (lf 1026930673317609544) (lf 48933703852041) (lf 48933703852041)) (node (lf 909393) (lf 828744804203675660) (lf 909393) (lf 909393)) (lf 3391869))) (node (node (node (lf 11074117765) (lf 109958276907019) (lf 11074117765) (lf 11074117765)) (node (lf 1071961176731369638) (lf 1032298) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 14027423944) (lf 138001058430984) (lf 14027423944) (lf 14027423944)) (node (lf 17249018049) (lf 828753601236353050) (lf 17249018049) (lf 17249018049))) (node (node (lf 10134659219) (lf 918844280247222296) (lf 10134659219) (lf 10134659219)) (node (lf 9224218816401005428890) (lf 1008926169741606964) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510321741) (lf 1130534359092019232) (lf 6510321741) (lf 6510321741)) (lf 3227943)) (node (node (lf 10478164982626875817996) (lf 8412580074508629049372) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 13490495683) (lf 8043699252721969889338) (lf 13490495683) (lf 13490495683)) (node (lf 1108016365720846534) (lf 828747002958528520) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3178833)) (node (node (lf 10773132750418740527108) (lf 12214681654) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 972888033719779464) (lf 1026932872340865100) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 811059) (lf 7305676342096147333132) (lf 811059) (lf 811059)) (lf 109955994812427))) (node (node (node (lf 9740205143287027277830) (lf 1008926169741606923) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 837769598262853778) (lf 8043645201829859950636) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14564237461) (lf 1130507969470382092) (lf 14564237461) (lf 14564237461)) (node (lf 3178761) (lf 7674737335355692335136) (lf 3178761) (lf 3178761))) (node (node (lf 85771907383428) (lf 136347495612440) (lf 85771907383428) (lf 85771907383428)) (node (lf 11732696719070832541726) (lf 837769593363054646) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 12913288354633530064926) (lf 1130534359494672422) (lf 12913288354633530064926) (lf 12913288354633530064926)) (lf 3375413)) (node (node (lf 846764701413179532) (lf 981870487788011548) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 47834058006599) (lf 900825487046672448) (lf 47834058006599) (lf 47834058006599)) (node (lf 61030076801067) (lf 936849886690279432) (lf 61030076801067) (lf 61030076801067)) (lf 3277151)) (node (node (lf 1400875) (lf 123158187999296) (lf 1400875) (lf 1400875)) (node (lf 14631395522) (lf 125351439925334) (lf 14631395522) (lf 14631395522)) (node (lf 958517) (lf 7305604288900155785236) (lf 958517) (lf 958517)) (lf 85770362912779)))) (node (node (node (node (lf 286731) (lf 105557411659787) (lf 286731) (lf 286731)) (node (lf 11068532857727317475340) (lf 136353133035596) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130306155323533) (lf 1026943868799320160) (lf 130306155323533) (lf 130306155323533)) (node (lf 140754200477912) (lf 7969687076654419230742) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 112711552966797) (lf 1008892084880637976) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076653869361651925158) (lf 981879285223211052) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769417) (lf 1130493676490096662) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326229) (lf 828759099868315690) (lf 3326229) (lf 3326229))) (node (node (lf 48930482233353) (lf 125354795368476) (lf 48930482233353) (lf 48930482233353)) (node (lf 9445602264933595545776) (lf 1008906378532274230) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7181459523) (lf 1130514569895690302) (lf 7181459523) (lf 7181459523)) (lf 3309887)) (node (node (lf 87046200935750735069642768) (lf 119858310889516) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5436416071) (lf 8265060189303468556360) (lf 5436416071) (lf 5436416071)) (node (lf 15906480301) (lf 6272559594774731063308) (lf 15906480301) (lf 15906480301)) (lf 3424627))) (node (node (node (lf 2483101701) (lf 1116994970222805003) (lf 2483101701) (lf 2483101701)) (node (lf 8707709974640019669132) (lf 126458870415456) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 909391) (lf 138002266234954) (lf 909391) (lf 909391)) (node (lf 2105595) (lf 1071957876451164182) (lf 2105595) (lf 2105595))) (node (node (lf 3288473609) (lf 109955995041816) (lf 3288473609) (lf 3288473609)) (node (lf 32439015923739) (lf 981894675969933364) (lf 32439015923739) (lf 32439015923739)) (node (lf 6107586635) (lf 1130507970409906202) (lf 6107586635) (lf 6107586635)) (node (lf 3440925) (lf 972886383511928902) (lf 3440925) (lf 3440925))) (node (node (lf 119857237680274) (lf 7527091322972686172188) (lf 119857237680274) (lf 119857237680274)) (node (lf 14161600707) (lf 1035927978309894198) (lf 14161600707) (lf 14161600707)) (node (lf 129757741613220) (lf 7010429355525432049672) (lf 129757741613220) (lf 129757741613220)) (lf 3260743)) (node (node (lf 11476967587) (lf 868404) (lf 11476967587) (lf 11476967587)) (node (lf 119310502125765) (lf 1117002666804592712) (lf 119310502125765) (lf 119310502125765)) (node (lf 892977) (lf 6493947545257412608012) (lf 892977) (lf 892977)) (lf 3506557))) (node (node (node (lf 13221798021) (lf 1026932871938015243) (lf 13221798021) (lf 13221798021)) (node (lf 1369129474381414416) (lf 1026915279751774252) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 6107619411) (lf 1130514566271811592) (lf 6107619411) (lf 6107619411)) (node (lf 3187075) (lf 882806692369694746) (lf 3187075) (lf 3187075))) (node (node (lf 10403111059) (lf 1117002666804314136) (lf 10403111059) (lf 10403111059)) (node (lf 12953559213) (lf 1026943867054456884) (lf 12953559213) (lf 12953559213)) (node (lf 6510305367) (lf 1130507971080994852) (lf 6510305367) (lf 6510305367)) (lf 3162411)) (node (node (lf 88521223397517) (lf 7527172387765978988572) (lf 88521223397517) (lf 88521223397517)) (node (lf 13758963909) (lf 102263037804602) (lf 13758963909) (lf 13758963909)) (node (lf 1108016365720617126) (lf 828750301493461000) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3359063)) (node (node (lf 94569074278532) (lf 109963645616186) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829174317131) (lf 1117004866230616140) (lf 58829174317131) (lf 58829174317131)) (node (lf 2023651) (lf 7453277316283856453644) (lf 2023651) (lf 2023651)) (lf 8455913483))) (node (node (node (lf 13422895236) (lf 1117012562409111563) (lf 13422895236) (lf 13422895236)) (node (lf 1387172460461588500) (lf 7527172396562072010796) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14094467220) (lf 1130517865075179532) (lf 14094467220) (lf 14094467220)) (node (lf 3293449) (lf 7969759141945038684196) (lf 3293449) (lf 3293449))) (node (node (lf 84023517438318590189256710) (lf 119855223881752) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105565935583414) (lf 7527136373262611120182) (lf 105565935583414) (lf 105565935583414)) (node (lf 6510288929) (lf 1130511270018580522) (lf 6510288929) (lf 6510288929)) (lf 3506485)) (node (node (lf 270367) (lf 9150593952646429409308) (lf 270367) (lf 270367)) (node (lf 98530627489893313900199942) (lf 981890277923536960) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 109412288176133265261609002) (lf 7969849198544423469064) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3514795)) (node (node (lf 10994736873683535806474) (lf 12885934144) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 42336231399437) (lf 8456585302) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147447) (lf 7674566191972782178324) (lf 8121147447) (lf 8121147447)) (lf 12482723851)))) (node (node (node (node (lf 548899) (lf 8456142859) (lf 548899) (lf 548899)) (node (lf 95119232770189) (lf 15301640278) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062963875027697804) (lf 1117015861346893920) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 140754200232120) (lf 828752501456273430) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 112161730035853) (lf 426008) (lf 112161730035853) (lf 112161730035853)) (node (lf 9076653868811560468630) (lf 9150620983040286703660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691792317210438467608) (lf 138001058545686) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3277079) (lf 909828291610361904) (lf 3277079) (lf 3277079))) (node (node (lf 32437539397651) (lf 6862963500321660567580) (lf 32437539397651) (lf 32437539397651)) (node (lf 1597507) (lf 100064014549046) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 1130534361507938372) (lf 15369789603) (lf 15369789603)) (lf 3440961)) (node (node (lf 12886220956) (lf 11543593004) (lf 12886220956) (lf 12886220956)) (node (lf 4899528713) (lf 1008916274136924232) (lf 4899528713) (lf 4899528713)) (node (lf 8523735147) (lf 7231790286609372577804) (lf 8523735147) (lf 8523735147)) (lf 3408249))) (node (node (node (lf 4630618117) (lf 981890277923356683) (lf 4630618117) (lf 4630618117)) (node (lf 1564849) (lf 126459138850916) (lf 1564849) (lf 1564849)) (node (lf 53331750395977) (lf 675614719150833672) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105533) (lf 7969885235038023893014) (lf 2105533) (lf 2105533))) (node (node (lf 5436219409) (lf 136347495333912) (lf 5436219409) (lf 5436219409)) (node (lf 11585104749883086422042) (lf 1008918473160097844) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 120410684874907) (lf 1130517866014703642) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178785) (lf 972891881070067792) (lf 3178785) (lf 3178785))) (node (node (lf 1286173) (lf 7379535384781250838556) (lf 1286173) (lf 1286173)) (node (lf 8338874188302428700867) (lf 864793388808405050) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6912794663) (lf 7969660047360073564168) (lf 6912794663) (lf 6912794663)) (lf 3195211)) (node (node (lf 15235080355) (lf 105565330604086) (lf 15235080355) (lf 15235080355)) (node (lf 119310502125705) (lf 1026932871938097228) (lf 119310502125705) (lf 119310502125705)) (node (lf 958563) (lf 7453178237092054122508) (lf 958563) (lf 958563)) (lf 3408255))) (node (node (node (lf 319495) (lf 119852807929867) (lf 319495) (lf 319495)) (node (lf 3691421747) (lf 8412535047308448284716) (lf 3691421747) (lf 3691421747)) (node (lf 1794259) (lf 1130484879725854732) (lf 1794259) (lf 1794259)) (node (lf 3285391) (lf 7969885237237047148570) (lf 3285391) (lf 3285391))) (node (node (lf 14161240211) (lf 1008918473160097816) (lf 14161240211) (lf 14161240211)) (node (lf 1564735) (lf 1117018059967332404) (lf 1564735) (lf 1564735)) (node (lf 6510272543) (lf 1130496976098770982) (lf 6510272543) (lf 6510272543)) (lf 3375405)) (node (node (lf 103914386186381) (lf 900805695837372444) (lf 103914386186381) (lf 103914386186381)) (node (lf 13490495621) (lf 981886981804605498) (lf 13490495621) (lf 13490495621)) (node (lf 6913040457) (lf 7969714090555602108424) (lf 6913040457) (lf 6913040457)) (lf 3342681)) (node (node (lf 1026915284114751620) (lf 125356808634426) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291179273090748661770) (lf 119853881704534) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056403) (lf 8781541968785162420236) (lf 2056403) (lf 2056403)) (lf 864776894657298443))) (node (node (node (lf 352267) (lf 1026943867054456843) (lf 352267) (lf 352267)) (node (lf 65425170161703) (lf 900814490588217388) (lf 65425170161703) (lf 65425170161703)) (node (lf 48934106488855) (lf 1130491477332590612) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244301) (lf 909828290805055524) (lf 3244301) (lf 3244301))) (node (node (lf 12215050386) (lf 123153758814232) (lf 12215050386) (lf 12215050386)) (node (lf 175926223028256) (lf 9150449851752004452406) (lf 175926223028256) (lf 175926223028256)) (node (lf 141302345441489) (lf 1130522265135022122) (lf 141302345441489) (lf 141302345441489)) (lf 3424567)) (node (node (lf 4228112407) (lf 1035913683316555804) (lf 4228112407) (lf 4228112407)) (node (lf 127007083520195) (lf 8265123235300205346880) (lf 127007083520195) (lf 127007083520195)) (node (lf 893035) (lf 7969876220142187741192) (lf 893035) (lf 893035)) (lf 3359083)) (node (node (lf 12550758563) (lf 123158724870216) (lf 12550758563) (lf 12550758563)) (node (lf 100344237589254090412032012) (lf 1008926170412744794) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7986798679) (lf 7969759133148945661972) (lf 7986798679) (lf 7986798679)) (lf 15033171979)))) (node (node (node (node (lf 1597573) (lf 1116992771199516683) (lf 1597573) (lf 1597573)) (node (lf 103915728511117) (lf 1032278) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465223) (lf 1117019159479009382) (lf 5436465223) (lf 5436465223)) (node (lf 1007707) (lf 7674611229068567592982) (lf 1007707) (lf 1007707))) (node (node (lf 647185) (lf 13422362648) (lf 647185) (lf 647185)) (node (lf 136352328261814) (lf 1116992771199516724) (lf 136352328261814) (lf 136352328261814)) (node (lf 16711950553) (lf 972859991139221526) (lf 16711950553) (lf 16711950553)) (node (lf 3490073) (lf 891817192172601406) (lf 3490073) (lf 3490073))) (node (node (lf 85232590831888008332066826) (lf 774704904928591900) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 6644359235) (lf 981884782781349942) (lf 6644359235) (lf 6644359235)) (node (lf 6778560549) (lf 1130517869235929162) (lf 6778560549) (lf 6778560549)) (lf 3547567)) (node (node (lf 123158188531868) (lf 12482723892) (lf 123158188531868) (lf 123158188531868)) (node (lf 5973286981) (lf 981894678385999944) (lf 5973286981) (lf 5973286981)) (node (lf 69826438291535) (lf 7969660049559096819724) (lf 69826438291535) (lf 69826438291535)) (lf 3539321))) (node (node (node (lf 10000343173) (lf 105561572507655) (lf 10000343173) (lf 10000343173)) (node (lf 1958059) (lf 15435907174) (lf 1958059) (lf 1958059)) (node (lf 101553310987325458780586000) (lf 1130493675550572552) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800639) (lf 8781623039076013375510) (lf 8523800639) (lf 8523800639))) (node (node (lf 5570207763) (lf 105558888153112) (lf 5570207763) (lf 5570207763)) (node (lf 102816351084699) (lf 123151745466420) (lf 102816351084699) (lf 102816351084699)) (node (lf 1126020317460381850) (lf 1130500274231050272) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3195173) (lf 7969885260326791331908) (lf 3195173) (lf 3195173))) (node (node (lf 51129237069837) (lf 9150422815860589019164) (lf 51129237069837) (lf 51129237069837)) (node (lf 97926681079912863791333380) (lf 864793391492759610) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 127008828350631) (lf 7231799291609604079624) (lf 127008828350631) (lf 127008828350631)) (lf 3375437)) (node (node (lf 1351717) (lf 119858981978166) (lf 1351717) (lf 1351717)) (node (lf 119311039013001) (lf 981896877409255500) (lf 119311039013001) (lf 119311039013001)) (node (lf 974931) (lf 7305631306099873546252) (lf 974931) (lf 974931)) (lf 196619))) (node (node (node (lf 9739988966106397196292) (lf 7114244107) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282388643) (lf 8043618180232095678508) (lf 12282388643) (lf 12282388643)) (node (lf 14698569875) (lf 1130493675819008012) (lf 14698569875) (lf 14698569875)) (node (lf 3482023) (lf 972878685319921696) (lf 3482023) (lf 3482023))) (node (node (lf 10182728842672787832836) (lf 119852807929880) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 69823216705591) (lf 7379535399074901999670) (lf 69823216705591) (lf 69823216705591)) (node (lf 8523538511) (lf 1130511269750145062) (lf 8523538511) (lf 8523538511)) (lf 3522861)) (node (node (lf 720662262378037388) (lf 1026906483659030556) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15369543813) (lf 1116994970223198266) (lf 15369543813) (lf 15369543813)) (node (lf 827465) (lf 7969759126551875895304) (lf 827465) (lf 827465)) (lf 3490139)) (node (node (lf 1324114369164140550) (lf 12483280954) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 119860459299010) (lf 1035951066443415638) (lf 119860459299010) (lf 119860459299010)) (node (lf 1728691) (lf 7010438369321756573716) (lf 1728691) (lf 1728691)) (lf 1008892084880637963))) (node (node (node (lf 80999653353768227677749252) (lf 125351439925259) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11437512780695877238806) (lf 9150503889449974857772) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103367511405016791359471638) (lf 1130507970007253012) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162383) (lf 828759099599880230) (lf 3162383) (lf 3162383))) (node (node (lf 13745439023113) (lf 8456585240) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691389105) (lf 9150485880549023481910) (lf 106115691389105) (lf 106115691389105)) (node (lf 140752589619408) (lf 1130514568956166192) (lf 140752589619408) (lf 140752589619408)) (lf 3440955)) (node (node (lf 35736342749209) (lf 1116978477951549468) (lf 35736342749209) (lf 35736342749209)) (node (lf 15436677319) (lf 8486511185782886891584) (lf 15436677319) (lf 15436677319)) (node (lf 893029) (lf 7674755336560062316552) (lf 893029) (lf 893029)) (lf 3506539)) (node (node (lf 26941055131661) (lf 136352864600136) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 1026940570264436826) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712130743) (lf 7969849205141493235732) (lf 16712130743) (lf 16712130743)) (lf 837764092583575563))))))
set_option maxRecDepth 524288 in
private def p28207 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b3a7e9c62307c631a41f4802b01013f463c986c69f9f03fc0764fcd815e02a46194ccb840607fc6654287850e03e27e5c6bb0cd71e4c3354fc98c46313c7878c4c9f6f015c7db4fc78b52045a7e2cce31e1e33827e1c05501463df40784fc184d206dc1594fbf8f6a1bea7dec4f903393d4605780a91ea23d846194c698c463c3c1f18c690806346a7ddc0b3015e30f262fc1fd18bd3ee601f806a9f6f00b402f4fb599c614ec68c4fb38f4619d2672cce51ec231827d8c623195232d429d8f0f19653b862e5862d1dc21e2a7d7c595180d3eb602380909f571e8c3684f6b9ed61b1a7d4c0571f293e9e05180811f4b19fc3d086729f4700f40484fa18c4a2d742cb8b5a9ecb18cc01e803f02c91966214842d1a31193e36186cb0c9e196433387311ec93e7e32a8f9d8d06028a7cdc0a30cfe1a0c32786550cce1cb47b2cf6500c53e663c9872c9f2f1b2c3b487309f2b069c0ee4f618c463d827c9c159032d3e467b98cbe9f1f188c214842d1f1b33fc7878cfc9f1732cc7878cb49f13017c00180ec9f0f01fc12786751f0b1e8c3714f83807e01a27c0c7930d293df634a8f6b8f261a0a7b2c00706e13d6603a807719553d4605b80af18a13d3e0ac8f4a8d231e843484f2780be27660518f510ccd1a9e3c186a68d9f166c523464d8c4a07ac4ef859d13b110ce4cb899b0b3a265208bc117046e340a08bc117086618cc3188249047a08a20c6c0570c4a028c7a9868305e2195417786c704e2076a08bc241031a04dc6848117198e0c040cb41179efa10cc10d8d031f023154057821719f2339c0d38057031a04dc0988cbb008e024c03b81fb0c4a3d6479382ef05e2093c7a786e11a4a193c20684030c9a1b3c68b8d2303da00c418d811700313d8e7b586c2831b3d8c1388f7d0866086c6818f8118aa02bc029818d198e085c67c8f65032e09040ac8ce7190e3d5c01686c30c9e199c02f8d0901fe0a1c6514f65831a3d927b9c14f02613d8e0c68cc70c4a3d8c177418d831a3e0462a418d9efa10cc10b8cf90482339c0d3821b1a0601dc3128f2705de0bc40c64f279efa10cc10d8d03042e33e40d382711ee63c9a7c0cf7d008e01a27bfc7a10d853df62198f7b846e3dda7bcc7a30d453dde3198631047a08b2394c7a10e51195e20f805902ea028c33f86830c9e19543a3872d087e133c1b746538f461a02005c11f0d461a9c32986570d021cec051800b07a910ce2198d089eeb1adc0c741318c4a188c0984f6f8c6618bc31282ef0f0b08dc18a44338f0a08f467c80770c4a090411b8ce71a06069c0fe81ff19aa31c40238091026e3dbc17782f10602331c7ba818d831a04240818c8719460da606380f2831b02cc7ac8057031a1adc35d864f0caa19fc361866b01460774033805f0a620da421980311a3a34947788d169edf08f467c8785046e340c0fe8cd503fe31c402380910482339c0d38271050e3dbc6514f7380ae076c361864f0cce02bc7ac8f730206000c02f4f6f808e073c0108f3f197605c40608f6f02b2331c7b98f7580d231527b9c057020603b40ed8f718d2e1e0c3644f6f997603040b88057190e01a462a80ff005a02bc7b6c0ed00be1a447b5c7a10ccd3da63d1868a9ecf0fa41ea4f65998e3d8e1808d089ec3100c1f14f5f8cb21b2a7aec03d00d11de63d487789eb70a1c0794f558d96028c32c868683b318943118f5483a3074400e81d89eb31894311816902d632ec7aa8ca29eaf069c0ed4f279e4e328a7aac0cf02693d4e12780a30dc23d463d0867e9e9f188c05b824f0dc2193c33f80a3083a107c7a34f4d826e04e409d8c8718e23d2e02280909e93188c21584271e8f34747878d228f0b188c4cd898f09b6263232fc65f0f093d1600f8025039d1ece0218eec8ccb1ecc33287a58f4a18b27a1c5d71e830d542344f3f8c4a188c09a4f27850e342237cc5d50b9a1522331c6630df106de79386fa836b06d40db85e09e7b12843074f3b82320512374c7a90dd13ce622b8f37869e11a279ac24905e93cce22b846a9e6317fc32382990c253cbe0d980269e5b120423547138cca1c4a795c18b05ed1bce38986eb8f6a1bca32ec6eb05ee197438b4f298f663c9e3da86e69e4b09ac77fc62d1dfe1baa303c5e30c0d1e3e075827c8eb31e3c2e5469f8eb21ed435646618cc21a7a791c7b50eb13c860ca85068e9f1ed43a74f1f8d5e3c763cd86ea9e3717547714f198b160d642094f17893e19143074f158bea0b7413d41b1836206bc7824f13858608f47824f11865a0f7a787c32d07cd3c3606380e69e133c246c1838f1af93c2e32286169e130e941c98d7a9e0f039c01081d4858f189416582c69e0b189416347078f421c1a781c2cf0c753c063c186969dff1e6c3d541b3836206cc2f04efd877e01aa77dc5fd0c293be61de806a8ec71e843b14ef78946185a27ec4fd0c753bd62598c4e9de7192431d4eeb864e3baa778c3ad1ddf0c941bd4eed877601aa775c3ff07bd3ba61da83789dcf18b417a87a70f521c52772c2d30c753b8e168863a9dc31ed43d24edf8c3e15ec1e885708ee31ea43b84edd8c5a1b743c387ac9db7163c31d4ed98c3e130c1e884b49daf1e5476ac7b50f653b4e2f185ed091a181a768c0d7025d3b3e2f185ef0c0d3b3622c845b004d3b2e2c084c707e93b26125858304153b1e21c843d1785) (q (ReplayFast.packedGroup 6 0x18948218c2b19ae14ec6108b5d02320aac2bb831f20be00ac8268080863f014c1c886d306e60c7c23d42738966046c7a4817500ea348c2d28cf304e6343c120823720ce3452139c4b30b4a33cc08d8d23185e12b42588f4902ea01d402986190c4a0ab43208b610ac6159c838823519fe02bc05186850f061c34173827104e64142838c11b0966348c32085a519e60ab40ba8ce3034e41c4138827520a303e4828507180a60b9c38587930d8e076a2d2c11b0966348c7a4817500ea014c11e823b0466343c6718cff0c8202bc05186810d0a1e8c3c186a30e1a169417382e304e209d417882f320a2330c0cb80f3026e02e408e45a582363d2403a817500a612cc1198cff015e08ec6718d23047a343c61784ad09621864155853504ef028c34187930d8e3d540ef81ab04ee16947705067815e41c27cfc27101f13456671818d19fd1b4e029839106e1046e03a862302ea12cc11c8243048a08fc68a811b19da3fc46878cfb07c60ffc1f380af062e3f8466f411b9a2a10c411f8243047212cc0ba811b00ea188c8338f0f07c63d841ff83e7062e40ec83580530b4214c466f8ce10da633f266fc05308563e7c66f506b815e02946324cdf80a61cb4363837107163e5466f503b896605d403a805320be195467780a5005610ac81d5067847e090c11c805319e633fc67180af0da54116057842b0a6e4112369c1a70b4214c40ee8f550d8e13743c986d30e1607b412582e29a2b090c11c84b302ea01d4311906b20ea3c3c1f183e707d20c5c1938fe11a2940ee1c58d1ba0ce028a68ac17500ea40ec6808d1b1a2a02bc2158f9b87163e6a81dc17500ea014c05884210cae40ec670507580a6347c67180b10842069c839cfe11ea941ae11f84b320d541c611b8cfea0df02e407a506ba0d6195208dd071023609147f8411ba0e212cc08c811b00ea014c311842b20e610c4122903f20de343a839c4b320e2188c318907307c60f9c1f48317064e106c03d82450cae40fa839c2451a1d41c61569071047e410a838c2ad0966046408d807500a6188c215906b086208fc679905f20df0f8c052802b07d23e9a836c23f19e941ae25986230c6241a41f183e707d20c5c193841b00f6195c11f905e8caf01d405883910cad41a611f8cf2a0cf1a0c3358062a0cb13e4225506388fa328a830cc711ec2349281fcd1118ce12cc81f505f98c633d42598f6119e541766518d1301820ab4091505b87a60f6a82cc6850f061d9c34087a30e6e33b46788655197a33e41ea864107d2139427484f109de33d467b83b30889415e311862520ab0ab43208b569e9b331c6898f4d055a07ec091801303d9414e3118ced197a33e432084e5030623ba828c4b31939413e1c183789e8f188c7a34ff18c46343478784b31a1d139e7ac86230c4a139c5ab812301823fc2273d01d055a324c320847d09cd41361f483e2a09703fc077447b88f63b827ebcb591fae32ea1edc56907b5412609d89698c4619042598968a08f19ac3a543d3855a005400b812307a607c2822c3971f37014c7cd4ff3862e0c9c23e8ff306dd09e60fe8a6484e709e41398ee0a08712cc32a46598cb234742128d22a08319fc051503f9ec2343a81ecf59195640ee0d38f549f17188c213842b1f1540e61568b50a06f188c213842b1a1e40d67878d0ca067188c6768cf30c8212cc6014f6d8a763db27aacf5503b9409681280a28f1b1ea43c685caa0630b6c4da50278c46189481382d905ba2d5a578c6230c4a2bc45bd82df16712cde26d8b36a05f0ab417046e58cd61b92816c103015a19ba815c62f00ee01cc03c8cbd18c633cc32a8f6108fa141467a84f110b140a6015802d18c23f6463c4fd580a600c41d180609f13188c7ea4f6d87160dc2575c64115d519be029866f0ed21b2c0ed8013000a3db2337c0530cde1a647c44f49885e3d227b5cf6b03bd409e3118625163e0b6c57150258d0a1e0c3865023884e028a810ccfb04ea325280fcf810d49194e00c80a30ca6194236ac7690da9407665d82ad19f106be0d7822ca03708cc66b47338e221cca392c7930e4a0d0a80cc1591e19405e3b486a89f4b3e940515015835e073a809c6810145404667482ad19f53fde7fb82fa9f83012c7e0500f8cd619da806c4cf181d402e03b81eca01308dc114500785b60bd2802c6330c62400e1188233045d40061aa85268dfb1ea437e4fff9f021aea7fec0c701e919f63a687110cf93fee19283788cf71b543b4867a9ff308dc6564ff78f321c5a037c04300dd3fd67b280689fe70e2c6584ff18c82328a7f7c62d0f2e1ea43d34fed86b214b27f5c01b007a059c0994fe98f061a12646cfe9191a043c61c4fe9820e041461e4fc79f8e33627f3c04100d11e663cd87988d0f1a1c0514fe5995e076464c4b598c46289c52384db143529a62f3825904d529863128b5f16b215545ad47138c4a298454d82db14d11bee38986fa9fc73e547f0c5310b413f7e12c82689fbb343c2148d129fb718940fc80211e7d3f6631186250192054c0994fd7995615a465a4ef59dea30ea7eac42b084e3f127e0c1ad039d31de63b8fc118ae04e462d4fc1828204ec63a4c7798ee329409e8c5c98bf179c62f4ccb848a3f1a62fc2591f811b3e6658c5f18c519563118cf31e1e33c20c6c05701461a0c32a86c7034e3e540c685310c9a) (ReplayFast.packedGroup 6 0xd8c2e685d50aa2188c67d8cd91a26340a64cc245048605d41c8807500a63d34051867f0d021a0c3d087a30f26199c351872d0d8e30b41568cdd1eae018c0338271000e0dbc07580f9193118f603a80530186028c34087a30d46079c0429011024602e4060863c9e9b0e4411f8ce580ea335c7f08f7c986308fc6744c2986460e4403a8053014619fc34087a10f46199c3518c29185a0ab4617c5ab063d30b6042807500a6048c00180628647188c31290110646340a614cce90b5633e25abc47d192918f607a8c94818708d4061436d863a0f6a191cb550b2e2d5a061c23701850abe7b580a28187021431180c3055e08e47ee80c520690abe0618c2d19ba021403a80530c461864312817504720c7c05186810f461a8c3688737018a34347878d0f046633b40d3856907b62d5460381ef07b200541908323055e18f42c4811f09963b82062c31f19ba188c2ea85cd06c630a2061c0c304723d22061c0850c46189411c8c2f02e601d4029836d0472028c34287830ece1a043d18737010a188c31280c306c6031482a836319ca05cc11c80850c8213941198cf509d2021403a813f07aa14e61f48448827f17542e683170a920e02062c17300ea014c05186810f461cdc36886a3010a074c7a382ad034e0f4c1ea812103da0fa403e813703f6025c63840c3810a188c2ea85cd0aa23e6c61086810f461b443518173010a01d431186190c4a30c40e982ad034e2d545ab8121024607b45a9863f1e9a02f406280c303f615f429c8ee1190e04fc7a78c709a2b339c32085331805344e29d8c6898571e8c39b46d380a60e44615436d810a01d4029862306da10843698d0d02ea3c3c6878239063e028c33f86810f421e8c33387371eda0c5c8278d148da70db404282390da63e6a617cce70c822d5c156901a8da7188c03a817300a6028c04286250da630bc68982ad16ae19040b98075010a1a043d186a3055a048c05c80f520b9344e34287830ece1a043d1873702e6021403a8d1303a530be1c1831706f11b4e31186810f461a8c0b9808500ea18947d78fc7055a2d5c09081370c8230bc3698d089f8f188c34287830ece1a043d1873702e6021403a81d30c8213945cf84ed0466195467b83d5075e0fac6774faf8cfe1e843338d149f37188c2ea85cd1a3a15443208faf18053df602980a30cfe1e843338063000a3d527b6c3db12f93456029800700c5344e32084e5086e0f54672c2330ca91b4e185819686db021431185d50b9a0d8c11c855106da139e66e8c21063d0db611c8391083e021403a811500a6188c0b980a30d021a0c34287a30f261e0c351872d0ece30ac1b683e7004608cc07a84e686db1a0c3c9872d0d021e8c39b85cd06c617542a8841f010a01d41b686d319ca3ed429d83db2035339634187930e5a107c04285cd06c617542a8836d0da6337e29b8ce686db188c18e836d1a4631a63208c02985f10c43178505010a188c3128cc703a613c481c4c2b86c60dbc1b98317063a159c7da8d2298531544610c53b1806165c600497d846633b24bcc173010a01d400a831d02460ab48344657848a0c7a2d2c0a31efa03ba2b3c62307cd12c62d58cfc867f16ac67d42ab846633d213bc39d087d09ce02985311ea9074e1198cf8823709d43374085823609cc042827703a60aac05280b1048240fa155c085023609cc13b81d3063e3d240ba807500a6188c051867f0f4219cc155824119f616ac23d903e855708d413b41d382ea01d41568235055608d40e98641067d074e7a4805301461a0c3c9872d0cfe1e843a386730c463c3c3128d1d1a0612c40e989de8963188c830847b83fe41342b14277810a09cc08d847b096202bc05280b1207e08dc13b44b1823609cc042847b063e188c1f38327062e3c3c7a4817500ea014c05186830f261cb42b382370962337c29d8fc68acf046c18f80531fe233747b68d0a88f7188c1f38327062e173478785d50aa23d240ba807500a61894156847b014602940588c6920c219045ae853b19c911ee2e685d50aa2189423d86830f261cb47a480531a3a345c19f838b09b60dba258c31f1a1a33840c68cfc88f719042b341d380a60e440e9433f8c4a277a0e9c62309b613441b7843f062e0fa41f24085810a074c11d824119d9074e08d8085063e09cc7a4817500ea188c0e9823d04660f9c7f88cdd19f60c9c29d80af1f36342a18fc1171a25074e82182730c460f8c1f383e9062e0c9c32b903a810b09cc08d8f4902ea01d402986330c4618c41f183e707d2009400f8317064e021411d8235208633bc674865700620e2c057905f014601ec33f822d0f4219cc3908083067e1b3c28e81d2810b09cc31183e7004a189418f823303f20214155c0af016209de8358f611a0102160fd811b0b9a188c1398f0f0baa15441f3832707c612b42588f4902ea01d40298625014619fc3d0866712f2190423d84311ec2159c03a8053014619fc3d086730c460f8c1f4861902320aac0428fd318c230a4632853b04ed11ee31886250836023c2d2847a92f3014c68e8d1700620e2c031431f84e6188c1f3831707c60fa408d904319f2195c18f80a520bd169608c856796c216545ae45638056020a23dc97d0b2a25e218fc64102363d2403a817500a6028c34187930e5a19fc3d086730b9a188c1398f0f0baa154425684b10c32))) (q (q (ReplayFast.packedGroup 6 0x195607f8fb6827f004c5ac86230c4a08e409f8caf063e04d401186550ad2220e1f38d0e8cab25f409fc2350026188c312813f0caa3c3c34bc3e71966008c09a4655827e08e454582330c46189409a80c9017207645ac805302f60f6c39b865519c6327464181a704ea03fc07686970f061b242ca81e08e6f188c3128135019202e40ec8b5900a601e4214856919ae31ec64980ff04ea03b434b87830d0a028c05680a5197a3dcc63143db82f6188c3128135019202e40ec805319f21be403b8f490d2e1e0c34283db014504fe2e682390baa0d8c2a8801300a6188c0bd8737079a0f9c0118317064e3cfc6588cbb1f620e2c216864106e2220c39687930d06028c052813f1ec2316a39bc5cd047217541b1855116b2176432c8a8b03b20a5c11982ab00ee2bc42b48fb5193a190439b4af18c46189409a80b903b205ec651906319ce09d47e183db815a02941ed4a8b846625e60098fd68e6f11f45f542ab8b9a17541b1855106460aaa37cc0531946321c2588ce68c7b05dc6518c9d09cf15a464944b184ea3f3a1edccc71ee631c2191ccf90a76335a155ccf919ae324c3208275165d074e23e904a827f004c05680a5016233146378f73196d021639486668027188c0428013015e02c409f81d320d634047b09067048a2a2c08b41d3846e04fe0e98085002602bc05280b107b60aac311813f18ce0c7c7b083231a1d04fe3128623010a04fc0e9c085002602bc1ed862303a633ec2588d0283a702141ed862303a625f4258c641145511ee31185d50b9a0d8c29d855118d10aae6808d111a4a415c15543db8472004c05786250c4602146188cfb027f0ab44e94013810a004c09f82450025030e1798b388027004c81b80c3055a1894042862313a50f660ff8a5e87a7409c57840c38026030c7a4436d9f1e340a061c013047e10ac21386548027021400980c3027f045c3118a2b0b2e289a061c24500270f4c042807500a6188c0ba80a30d021e8c35186d10e6e12c4061813f00260c7c6868f0f1a1e15a41ed83d9002a005c1f4811f03de04dc0fd81ff012e319a009c17500ea004a09fc0c3096204fc0ba807500a60f4c05186810f461cdc33f87a10ce6021431184e71a220c7c1b68d0f1ec211ec63344e7818612c40ba807500a60f4c05186810f461b44351808500270ab40918121002602f409b81ed03f607fc0fe9057190e31c466a804b0121030e25883d3018608ec2d48cf88963090c061c4e7027e05d403a80530c7a028c33f87a10cce030c6888d0d0df23bc468580311801030e31e8085018612c467340c389ce05d403a80530c7a0f4c0428623018625e42988c210b3628aa610c3d300ea014c051867f0f42199c7a38d1d185a3006031824787060dfa061c63d0186091a4bcc0a30cfe1e843708625055e3d5413881a1204e07e40fd824e89cf173431e85d506c61544042862309ce021431e85cd0baa0d8c2a886231a2a05d403a904507a518f60ba80750c7a25e46108cdc92f301d402980a30d021e8c36886a307a6021415681230242004c09b81ed03f607fc0fe86d3185118f631e817512f208fc32a8cd719ca0e0c03a805301461a043d18737010a16841398447002e3d9a4bcc97907a6021403a805301461a043d186a30da2300466e82ad02460484009813703da07ec0ff81fd185331847d68cc898031a0c3c986c700a63f8a4bcc08500ea014c311863d047e33b40b980a319ca1a041c1838b0f4633bc35187371dd625e483483d50caf0fa4223463d827e41b21e9c13f018602143118d0107a618f46818657067e2a2e11e832319d1195e1208cd91a0618cc31185d50b9a18c431283630a7615446008b53185e079c2b481eb19fe2a2c7b0822c8c7b0f4c16b85930cad0f4e061808500ea014c67d81731852340c05186810f461a8c368873707a60cfc31e823b20b633a231eccfb1a060214258c6410c46301c2ea85cd0b2a152460143d3818633ec0b98c29010a344c11d863d19d104fe210813e867f188c7c6413f993204fc08b85ab067e030c64c813f022e12c41e98c2f847a33a21e9c6231e1e33fc04283238ad2289a09fc13f0b563264191823b00ea014c042833f027e30bc0b980a30d021e8c39b86d10d4619fc3d08667022a0f4a191c175193204fc617813f0b56326403a8053014619fc3d08667067e04fc1918f4719ce30b40318383073a3fec68b4c2d80ea014c05186810f461cdc35180850052001c001800500560f5408f8c2d18e20fa409b81fb013130b603a805301461a0c3c986c7010a3d4c0ed8271204d0f4e7a38cf9203a0f4c616843907a90c8e2d58d1c827f030c64c833f010a188c67d8cfd1a060c8c787823b19fe05cc03a805301461a143c187670d021e8c39b8c99010a1904272843b027e0f5264cc245048605d403a8c9919ba08fc6108cec993301d4029833f01461a043d187370d4619fc3d08667010a188c2d08c99055a30b40918015002610e413983d51f89326611f83a919c930a6061807519f605cc11f824319d23364610c1a70da709cc2d0433f8186021431185d50b9a0d8c64c833f0482045c2a885ab1842336219fc17519320cfc11d8085018630a219fc0c31932021403a80530da6028c0b9833f063d1b4e1c8867f0d061e843c986670e5a1b1c3698d130b56014c673906300c600147cf81da9a27) (ReplayFast.packedGroup 6 0x3274691827515d5077e15685d90b9a0a5c311862503be12cc5aa84e70ad209d467341df855a188c31284b315c5031606382391fae173400985d50c4a15440ef80c51891077e2e682390baa15440638fd70bb2074c14b8625055a077c6718c9d1a463ed413a8ae483bf031c11c81df1fad11ee3208b1e855318fc1548c3083a7031c11c8fd7031a074a1edccc10c4618bc2828d1109e22fda191c62f06450cfe7fa8196818b343c66e8d0d063e031429d856916b604647fa897683bf0ab431281df0ad219045b041df8b9a17542a88d1d0966077a191c5051a4a188c31282ad20ae2d442788cc683bf188c31282ad20ae337c5a941d38026188c3128c49189e315415685691dea2d5208bc11701e5063607a8117803601a2063c239022e004c6218cab0c5e031c03480711eca0ed41db84ff0331031e67c85d50b9a031c678411799e608e467c842919ae015c0098c4319563d6465e81170146029c7ae8c62827f00f403641178d0a1e0c3b386810f461a8c67c842919ae33b42599053023e11ec00a9058818f0c8c2a890328027031c12086230c4a074c15580c70026045c11e8caa822f04fc0098ca90c46074c7878cb3079a0634050809d018e2d6402985d50b9a077c08b85511f6219344ca8f951eee193c7b08391196d074e063823d027e031c5ac81df199621720c6c0c703a609040c641d3867e031a0c6c18d0c461894155818d027e188c78780c70026014c6548cb303a6045c216853b047a40f20c6c0c70482031c0c6833f867e08dc614433f815e031c0098ff8831b06340638b5903be166408b41df848a031a0c6c0c7047a063403b807919e506365ac813f018e077c11e824510ba045c02980a30cfe1e8433386550ad2063467141df818e08f41228978827f08dc063c0130c4618940638caf026a008c44180c716b204fc66e823b19da15a4121831e827f004c0638fe502f204fc06380131fca32bc3118625026a032463f80ff18523edc33387a10cfe01e40299022818f04fc06381df0476090c0bd86231e1e004c31286970c46189419f82ab0026014c6568c891eb232ec057842d01461a0c3c9872d1fe6159a19fc567004603d20efc17b027e188c0638f0f079a004c31281df067e32cc67080af03b204d4064866e83bf04fc06386230c4a077c155c13504e7008c1f341df83a60f340098053197632b46548fb1085a02bc2b3832719620e2c7be864f001e07720e9c6231e1e004c029823f0ace008c1938f3f196232b46598ca9195600c41c580af00c6199c3d086c31fc5031e5ac8273018e08ec4bc81d90c7a09cc063823b12f2188c31281350192008c09f8c2903b2074c02981df1a3232746418cf3005a03fc03b82ab1e92028a155c0530cfe1e8433382aa83bf09cc063823b12f2188c31281350192008c09f8c2903b2074c029807920462d6411d84e700a619fc3d0866703be15a46788c7b005a03fc155d04f00c1077e33f87a10cce014c643802d0961031e0bd813f04e6031c3118625026a032461481d9185e09cc09f80c703b217642e682970556109c7ed80790c46189409a80c9017230a40ec8053014619fc34187a10f26199c34a86f907b6077c8148c9118f212c607f805e83bf01e402980a30d061e4c363867f0f4219cc0fd8b591ea616548138f5503be0f4400281a304ea020c647821718b10f6e0298c9518fa12c466c42ab8e6e0f6a063c013197625e46568cb5195201e4214817b015e004c5ac8053014619fc3d086670dc2031c64482750b2a0aba063c0af0026189407a8021018e07e463a81fb1f6e093c084810d0b560bc46528cb91f7a32da0e9c273027e2d64155823b12f20764614863d12f2188c3128135019202e40ec83630cb22d64029898700f2028c34187930d2a139c0e9856920c6412c64341d380a6074c63d44e789ce328a4c3c05319e63274641807701fe11f42d2485d99fe33a42b48d02855705ec139813f130e076461486230c4a04d405c80c906c61964029885d01461a0c3c98695184209cc09f898703b221743118625026a02e42ec85cd052e30a41b1865905562a2c7ed81fb15e121762e683630baa154403c8d23193a3ed423e885c95e30d8c2e685d50aa2014c5788f530a763e8416c82ae951733fc8108c9516ae01e47e142ab930e076461483630cb2014c60082ab07b601dc0d38fb51ea9261e1b185cd0baa15440098cbb195214ec3208a4284e7090c0bd82728da7261c4c282db133509ce09f86d303b230a43118625026a032411f805304e6335c8148c9118f201dc07f8f891e4d09ce09f8a8b0da6076461486230c4a04d4064823f00463184337838104e630b2337cc9b0cde3202139c1a700ee109c1394c6198f619bc64946d3802632d46548013047e32ac0d38079195a02bc0bd8f8b0da530c625784ab1dc12a2e1218a8b03b205ec09f8c290c46189409a80c9047e3004617cce3185b3274641866f84ea03fc3374c29815a02bc7c8906a98030c7421280790c46189409a80c90172076402980a30cfe1a0434187a10f461e4c33386510d2a1b1c32a8c01184332440e98c789803188c3128135019202e40ec8053034e00640168c7304ea3d5a32ac6230c4a04d406481d918f6324c32a8cd69517004c65a8243027e004c6568013195208fc65581a7084a01e4057805302f641ca4bec3d113e9)) (q (ReplayFast.packedGroup 6 0x3422063c0c700d104760648026818f00fc31986230c4a3faa061c3d10185031613a8cda8187031c57740b7818602dc11d82431fad030e06180b7046a33ec0098c49047633b468786330c623f9c0348ccf045200fc01e8f65008607f463f8c67023a342a061c0c303a6031419f40f38946183a062c1d3030e0ab405b823b018a05cc7ac86330c5e18c431282f1061e3f9c03880690452007400d803f007a3d9418f80f304f209c4817870f0ed21aa40ef8cff190631ac367813d122d09e62ea85cd0c5e0a840f2860f076e151a0efc1730966415c82e40f3851203ca0e9c0b70476090c009836d18a9061e05b823b018a004c6218cf319d218cc3188fe700d208a401f803d1eca010c63d8c630d9e33bc08ec419027a0fbc48d40c3816e0314061824303a5030e3178633018a0c4c05b823b018633fc6618cf305e60ab40ef40c38c5e18cc0628313016e030c18f811d06460ab413c81ed016e0314317863306260c7c08e832301860ab413c823b0baa17343188eed00da0efc2a385270b9a18bc30782ad030e298442e856905e6331a191c62f0c660c4c11d8cf9047633a465e82f30c4612cc1ed411d816e03143178633062608ec18f832302390c7e12180b684f3188c3188625007e00f47b2804318ee106449d893d07a224e2061c23b018507e60218068818b08d405bc0b7196a01e40628caf195207e46568013187618cc31886251fce12c46538cab045207f436941f9995e05ec65680571f16004c61d82f11fce329c2cc8f5d18b502de06280b71a1e12cc0098c491fce12c467d8ccf0c66188c3188ced045207f44c741d3863e16a467d4119808201b2063c1d305b62c2a05bc3d9018a004c05b8c4f1a4619042588013189e3f9c06340b7816e04641ec80c503f211ec13c44b18c4a3f9c273806888f710a40b984b30c820cfc03a801308f6065c0ce813702b213a461a84e5017a1dac08f87110d5511ee31188711f9a028c0ce868509d21e0c3b384e486db004c6218ef520ad09e626e84b083f305cc03a80130bb2173462a8ce700ae12cc1e98fe704e20a5c66a8197034604dc0ed86cb0ed21aa4837811e816f0f64062817300ea004c17880b7189e338c67f8fe700ae3d2466885991eba31aa063ccd119fe18cc318862519e608a41568278816f031417883d90026188c05b836d03f23104259864110e23d7406341f986da0bc402b80c71eba004c77a86410c4628aa063c42909ba05cc03a86330c62189423d8fe70462031c0fc4599840602a47a9447b9f9a190405186850f061c34172827101f211ea1b6c4dd05e205cc03a801318aa3f9c7a4836d1eba31c21b6ccd50152080c1b644dd802618946228fe709ba139e00e803d200a07e226ec01300d23112258c013188a33a432a84b086db339c02b8f52830f188c31284e6823318bc31980c506260f640c38ce319fe330c02b82f30166004c6278cc31a4605cc03a86230c4a3d2432080a316f62cfc33f81190f42253435b8f65032213c42778d1f1dfa34820c3c0c507b20db43178633018a0c4c1ec81871eba004c3118c55187a3bd417983db8c822dea0c3c62f0c660c4c0b183db05e6061c26e8641107d0f6e319816307b6331c4b48f8318ed061e17984dd0852061a26ec62318e212cc09d894487b7004c62a83db18790db631786330626336465f836d1a06015c0c3c17300ea188c259864116f623bc0c5818709ca028c7f4876687b308fc05b41ed876a01b205bc0c502e601d400980b7189e338c6798057034e0ab47ae8cf319fe18cc31186310c4a08b463581ff0152297c0f68a650da21e8c34084dd0145077e311862516722cdc59f40b7818a02dc31e864d0caa077c7ae80131dea0ab4311862513a5077e15680c50c66188c3188625045a0f642cc81de87b3004c31186251dea0f646194655855a188c00986330c6218942eb8c4509663f9c1148ccd14be0804632803d012a01ac77e8f368c9b05cc0098c4319d2335c02b842709663d740098c4300ea318c05480a30d0a1e0c3b38ff5033213a427c84e319ee11d42398c9319e203d40118ee88c7f1a14051463d8c5e18cc062831301863d743198631045a058c31e82ad0c7e12cc31186251672297c17981ff18b918fe3118625197e319409d84b3127518f63118ce918c632f409d82f309662512061c0130c4618946218c45187a3bd415680c289cf12cc59c40b7818a02dc258cf5d0c66188c3188625045a105c25882ad03be139c680859983fe12cc52f41df8c6618c411686230c4a319425981df14bd139e311862507da12cc5a344b18c6618c4116862319d2318c67a84b307da29ec0efcfe70d9d047631785050c4633a465e8cf505e612cc2788b76816f05cc03a8013188231446218c4500ae02dc20e82ad034e028c34087a30d461b440f681fb03fe07f46198c3f008e077c7a78c35012202f409b811c83bf0ab40ef447b8026188c6208c3918aa3bd413a847a87b7412461943238966415c19141df8c5e141400986230c4a3bd46288c3d09e22d420e9c6230c4a2b9c57183d115c1031611980c4818f007403440839f4a020a062c0c502ea05ec65740c58026074c11c8fd7018e03140ef8c491a1e0c7c2b48d050962004c62483630c463fc41ed83b500da00fc01e8f6518ee259a258c30b067d077e2ec85cd052e189415681df19c6) (ReplayFast.packedGroup 6 0x30d612b82dd04f930ce34186d10ae530c636386d6985f1bfc78e8a68985b165c2b84c29832a0c42613c6b30d153086363873e980304a425d4b5b8a2e009a5acc5eb0c0d1d2634b874896af1e5c3034b5588762d4e2c083f8967f03942374b398a2e14540134a5b8992296a59bc45709712c2e0948af188ae12ea577c24b04192bae165863a95cf1b7c1074ae3893a3d02570c6d10d052a2e31685bb0c0d29ee3d282591f7e0ada536c2c90c75299e12c82b694bf01e40398a5e94cb01e403b89d294c33fbc3034a5f88760fe252dc07500e606140a349d38a1615ca4c3c6cf0d611cc602b87311f323d7c7ce800f03b925e600d81ce92ef0c941d7837892d3012404942e7855a0b9a4b3c371010a018a4a2c031015e0e8c031493d807a024a49dc0cf025924e62c78418923717840d980270a2a075a48bc17704ea03b2441c0c9029a04b241fc83f1f250c0e181819c90e30efc038485d8046032c06683810a7b14f42a085e0907f3d3c110830886630cc419785e08f6b3d8c0ee47b1809211c23d7c4f90885061e0c38ea08f5b1eb4184c30d061218ea3d6c15b09fa094c04784488457088411547ab876e01b23d4c4210e1d1e9e01080e68f4700ac1ce83f100c21e8680780808f371304340430f843e0c3a3c9c31906dd1ae60c780811f661ae20f7c20103dd1e4612c82b08f170fc4040478784d21ba438a82f489e713cc0c74783844a088c31d477d89de11d40c78fff01dd1dde0ee86c50d2e0d02078c47d01e11dd63878f748ee706c40e747558eaa063a3b7c0ef203e047a3b6c32507011dae31d858b03a11da629883808ecf196c373422b881e0252113c22b0c72089a3b0c3510b163c6c29347558eaa1aea3afc3db00c11d66206809483df00d40d2807f0cf607ba3abc6770eab1a3406f47538c5a0cae38582f686530cac19485e08e9b02a401a82030e810c7e369868a861f112c18f8446852b01140ac830e851b0a342e982948e873e5c1b8400b80f2002a3a0c0731f0d020e03980828e7b015c7aa42af80ae0aba327c0590c9d09de05882768e6f012c78347358c4a3c4a396c16b2059158e03985628e4f188462f47238096073a031c05300c5017e029805e80cb014c032406180a60182033c05300cd15c630e85708ae718742b9456f8c3a15ba2b6c61d0ad914862f2852083b7015c0ed408780e6021a0f7c07703dd047e03a811e824701d4091437180b20dc203fc07300fd0f5e03c83d686df01641b7437580b20dd21b9c05906e5048603a812083c3015c0f041dd80ae0772078c05501e103be02a80ee81db015407643d580f20f52040c07301011c7e21d8eca84db179c136426b8bce09aa137c5e704dd09a62f3826883e301dc0f842b18c420ac225ac61f09690ade31082b6856b188415a42b38c420aca321c61b0c851c763cd87588def1e6c37b47138f361dca342c7a90d091b663d486d88e231e4c3a946c18f261b02346c7930d191c3e3d090408e1b1e8439a470b8e3e1c72382c71f0e091bc638f86f08dbf1c7c36f46b58e3e1ad237cc76f0ed91b763b7875e8da71dbc3a146b38ede1aca368c7870ef91b3e3c387408d971e1c3ba465b8f6a196a363c7b50eed1b0e38887568d7f1c443a646bd8e221c9a266c78309991aa63c187668d471e0c3aa46a18f061af2328c7a30ca11a5e3d187228d2b1e8c35f462d8f6218b2345c7af0c591a163d3862c8d071eb431646818f5618b22e5c7910b95196e3c585ca899b1d8426640198cb60062328c651003119fe02b8f568ceb179c7ef466f8bfa3cf2161c625058512ee31184ba897b188c25e44b98c4612e2162c62505890b0631282c0897f188c25f40c3879a030a32cc0131f91195619683788c9b010c77c463d80263152319c01318a518660098c508b33004c627456b802631322b2c0131895139e0098c4489cb004c62144dd802630e226cc013186512c60098c3a88f7004c62443db8cd21e8c34580de87b3162c31d43d3821e063a1b6c515066d0cfe10786ed06471e1c36e431f881e13f2187c0930122065c187858f059e08a2154c1990552065a187c093012206640cb858f04463bca179cf850da10aa632482cf1db508b62c7841283bf136c26c902505cd074e80b86ca83271b1c3c9870a830f3a1c13a8e28818f135454040c58e221cf2061c237014502de3d086a08147028c68380b70146341205bc0a316b202dc11d8243030d02de05b85d90b9a0764051829116b218bc0ef8633061e031c0c98f730c62031406184170f661062063c0b70146031c13c40a383be02dc00986230c4a028c09a801b00d2313c624819380f204c40a681371ee607640098c4518723f346198c3500aa05dc019819300fe19d43d186812045064e00981fb03fe3f6c62140a3816e004c0e980b700260c8c0ef831f047618bc3198313016e031c03c81d9002631147dd8c39187a01540bb82f3045a30d405d80fd084e028c33f86830f421e4c35b8695032603b40778271099e0f4a116c0131886311461386330c46186431886251fb230cc11681ff0e26299c5368a5b0aca15ac1544323818e313a18fc0b703b217642e682970c5e18cc0ef83130535077e11980b70c46189409a801b03be2d62061c0c307a503160628c9684f3004c62341df80d2004c6278c430ad208e462a41d3818e31220c3cceb0ad2)))) (q (q (q (ReplayFast.packedGroup 6 0x32cc03b8cab047632a411f8cbb0baa17344234fd98982131c4254ae7881208647ec47e180e601dc3f187d315ce1f827eccfd301293f5e1f183e108ae0c9c2374fd3803e0f827e6c5c509693f2609484bc9f8f04a425d85df1e093f1603a807714cd3ede31a8a64908f14ec2a887f88fe73c7c135474581b211ba2b8c7eb0e8a211c7db85710fe618d42ba807900e63f1c3678fc49f8f297c1fc8fc910f1211e2b887f30aea1f8c41d884710f2297c4c38a5a908f1fcc31a857500ea01e4039884709fe140c218817d07f2261c0a34fb796161fcc2f3857500f201cc7e38fcf0d063f347db4fcf8c36187c4394fcd8ae221e431a8fc98862211c27f4fc78ae21fcc2ba8a5f0d9e179c436861f0d053f0e42f84cf10d91d163f585710e8a21e42ba87f314be1b3c7e14fc58bce15d4341862110593f0e2b885e70aea1a0c30d88868e8b1fac2b887f30c6a15d403a807900e6211c27f8503086205f40ca83f90e8a1ad40a387e29f77070c10748478ae2127424f88470ac22212532c49d09fd15c62ba87f30ae201e403b8fbb14ca30b4405858d11013eee2ba861d0bce2b822b8c61d0bce01e403b857100f201cc03b8edd041a16ac3418fb78d9e0fe23f9c5e70aea01e403b87f30b16214430e8ae1185a21523f9c7f30bce15d443f861d15c201e403b8c2d11012b9e53281c315ce1e023f9cfb70fd2163c3f94fb78aea01dc03981c3041e1b6c78e86df0bce09a42e1862c92cf097414741ad835a0792327c9670c9d07860d381e09f6b15dc2c0857f178d3ebe6928d68975b157c7d74ba997522eb42ca8bb09753166c2cb8ba89e1315644fd41ab9e120e5c0d54fb193f23ebe2b08a3a9757154c2af855d17553eb61df813e9e77131479d4fa58bc20ca47d0c51b004d3e6e18d83eb07a93d6e0678f5a8e930cf43a4843e9f2f066467d819687ef131c1fb4f9584ae3b82360c53b03b9072633b86c103913e4e0a780929f2312ec1f346b980661ae27c7c1a30e793e3636281dc98ff31fc27a4f8b82d602cc2d246d589ee18ea343d00b0daa1a1a7c4c0d908e13e1e1ff84469f0b05e423e80ee9efb3ccc7754f7784960bea0adc15b0c753dd603b81a70ca11a9634686a48d73050435c4f6d8c1e3dae2e8846a9b7f00cc0538dbe9ecf149c41fc5db08dd0a5641f8f4f04320a52396c2750e593d962cd82dd19353d8e378826e9eb30e4c1cf8d709eaf0e8c1d58ebe8dc7069c39e46958d2a1b8a041c03703fe020a7aac0c30b313d36094825d058533466688a689e931e5c3748cc283570ea41d58ec4835306ac0d4865a8a9f144c294454b8a9e173c2a54e4387163aaa6dfc1411e0d36d66da8e43027a36fa6dac141027236d27a3c2bb04cd3cf62c7808f08353c6e18e83d49e271e5c37482689e0f1d5c0404f039dea358a4b3c017000a259a77fc6970cd13bd61c8839d1d4d33762ff829919b91e1e12b87869de733241344eed86320cf2765c6690d2e0cf2750c5fd0c1d37a66b481051a75378607e8d3a9a4b349408181091bb934966f480ff1c21348e6a180fd1a692bae3128aea9a430bd468fc70b0f79319e1698c669a3b040c0848de09a33144c2a6464f8c9e0772379c6f305ed345e12e82cb0585345618c838706dd257e4af848512d511b600f80251d9a11b2689c4071a230c9c1ef4d0f859a18ea686c301060e0b02685c3350bc13426026836108ce0f22683c15318bd34161af804b0a59340e0aa8c5e9a031a0c368856c8ebb1b443ae4cff8d8e1b9a67ec0f5052d31a61648c688d3f1a7c0a34a6d8c4a29b21fac58907e933ee3248f0299f30e041e34cf78bfe183a67ac4a11e6d33c631c816302c2011404a4cef8a26149a676c58900fa0ff634186cf07f933ae31a841b09ee11a238fc0e302cd0c7e263831f0e3d33a62ca850d0ad9339e02480989983179c6604ce59ab23a0c1c58e8499c71634670c5132001337e2fe8cdd8c8e18423dac7b500c533662fc850d1dc1335e220850699ab09ac668c6f10f3e181a667c58d0c75333624e846899931b2c3764cc784ae331606e826a9987095c1354cc19dfe19d265fc7970dd219d23c7c5fb0f1d32f61e8857299731b443804cb78da215ba658c6830cbe16ca13ec5ef04f932be2c0868a84fb09f430386630f3d32b612c8f24994f00ac030900f0ac5329602480948413179c3748685041209ba0ddc62f037306e40dd85e08d0f01dc3434ca380f2109c3874c9d82f63e7264dc5f10c851016202863a9933142c2904c978bc63fbc7674c9584963b9a648cd9f020e3612647c64519130a6c3094c8780560fb40404c8389660f5233dc1ff0cf532061d3839d1c6919ee03f867b201531fe37c868a98fb00ec06f475f87421d7a2d2c0550b4931ee28c82e58c0217820c9c1a704ea07840c982e485e7093c179900a98f310b4299837098ef033c07d4c758ade31ce16b8c7183ce0b02637cf1d0e2d31a6174825d0581319e047816698cb26c42ae89aa98c3191c31d4c5f819204b262ec5970c85316e1a7847098b3176c2934c558da230b2629c45708d1314624f8f32989f17343074c4d8bce1a0a625c3ff088531263c086df1d91311e12b86f104d131160be8502988715e45324c2d8aee30b2620c45708dd0ad616d82b4987f175c2374c3d86b211ba2b8c57d0f4a1b1c2b84c3b86aa11c261cc64909fd) (ReplayFast.packedGroup 6 0x18742f3862d0cc61bc45ed87a510e631fc26984d7031606245bd8b5b163e095c2fd80eb04fe2e940d48cd90e791dce2678a1e866b0cd42c584190116162c16687728e8b1e643a2835511fe15845cf48ff8bce18741aa8359067223fc5f7c3d1063d23fe2b08b948e8b1e6460a8b6b17de187447f8745208523fe5f7861d059a31d45dd83d10bce1a0c367843b18fe0fe40be807b11fe059a63ac61d21112fbe242849311d123fe06c85ba8f33301c260909b0bce1a043cc88ff1da62fba2cec50d0b3a31d464d4f138aee42525f0cbe107ea32ae26a8a12982b0cd485a4773a1523d9c7f681530ee52f8626883f494fb15dc53e4ba5889a17248134b6f89aa2dba1fac5e717c230545498bfb0c3a15f4655833906b20d545b58bc5174a1a0c1e886cf08720fd2655cbe1182a2a4c2be861d17f60cd42f382cd17ca113c7898b6b178a1a0c31687a507a21b443788f23096a32ac08a8c110a2614ac0df873504aa09a25f0cbe1144142e62e884610c1d42de544824b17a217cc85282d71a42190a67ec2e904ba33f285ac58b0832022c29390a98bb6145c28a903708dd2f8685a835917c215dc30d85e7059a42a41ac90b2a16b2f8419a8f130aee186c2f382cd216642a634187a50da23b5479190a90b2e0f4476f909d0ada079c16b85c5058a045476c50b3898642a2789c58b08320b34789815321653c4e7898526a167162c7b34feb8c360f442618feb0d061e940f386d11daa0b0416b909c98e3097463850b183c642be1bc854ca043162c81050ad8b16343a855d02305ba3482601ca8f099e2a1a063c4d1018d2fae60184cf17d5409e813846e866b2c2c19a50a989b62ed219ac3e306b2162c19a50a789b62a0a852c5ff04ba41ee166907aa147165c2f98642a1432ddc5c184db16e1427e26d8b0ea01f162c1ac8cee8db7403c36d509d8b2e15b42de864285f3092c16686db0e2e3b2410881e700f60b040b382d702fa0be284dc61b0c3e301a84cc5ef2085425e34290838e2a0bea0a5c1852106052a84ac58315312a6e2c18a9aa0f70b0c160812520f5424e312802704c63e92848d0830291259e63482e912cd423e1ac908d864e0f82845c20304dd2fde2678bee97c32f845fb4a7d8b02160c53e4ba78aba15845d34a958b0615fc54a50898bda410a5e0c24b0f0f070c3c345bb978216ec2e18cd4a10f0d64842c58b0a4d0cd61f383350a4d05160c18144a107179c35786b51e3a18b42e1826a9fbb13247ee491f92e6161c48f503389a240ca840c1c3132141fe06e81810cb941f658e8b7905ba302283dc23b19f941e62038470a0ef180428d85e0a0eb070c4cc507389b613445f1507181160d6c20d506f959213045674bc18bc62f025b5cb6b0982131c5df506d84ae335270bc0eb0386385a7f4c5e314c12dae5e284c317f52da65b48b6b09862dda5b4c4c1098e2da24c7c1c3131d1d162f68bda84db3c74389826d0e8a14823f9c25701ba1fcc0a44cc988ae11a47998327009a0d825e0d0430d0217047f44ad19992326248ec5790afa24723a2c3390e89293e55c807d149d256656884c91255249e49384c70992256255bc0d91e65249e5e084cb12d524964928ab70996249a492c4c709922492835c45720d3013c025846e988f179c623506785ba3b9a831c62504ba17fc2f050619e3a415282cc24920b1417e08a81e71e092d5e12b878d16ad417626d8bdca0b733fc1344b5b84ba31a417485ff053208ec14745f984ae17e432d435d8a5e14a41ae8b5a999333241374f138bba1cd2767cf131d9d343e3128d0e92cf08ec4b3505982fa0bea82bc1c320ab095c1344fc7859a3f1a685c3331a153d8e7b1862c988f311c31650538592097417482c2a0a3011c049504d999209b232ec2dd0cb9412e21884fea093117c09584baa087179c5305041865a0f8281fc3c100860f22195c32b0f7940f612b844f1dc13c4e12b8f129a03187428585791a0140ee1ff846908b2115c1f35039830a0604478503781c6009a602cc0517da136c61248c19182251a81ac46908d60c9c08e503389aa2f4a817c35b167d40b61678c60a05303240734f578bda3d5a533c11514cd409e06c826aa04b191431d4ff79fee181a4e9c57913a5408e2fa82dd0c853f3606c811502c932b619a83e6986718842f38cac8ebb30cc2db85b90ae61d7425a4c338f4a30cc7918fcca0430d44677501f819e04ba32ec65d19854076289901697c3136c5f0501b830a052a80bc5fd0a8d40463bd900f9e3a09ba5efc4db17bd401663782fa836f299c0db8674a003110425184fe9fff0dac7034ff9809e106a7a4cf491d9d3fd661685971fe71b443dd86429fe30d747f7c1cd0a593fae30d8ae09fd33c741354fe58b36326a7f1c5c7056d30ce30e8c329fc30b6c3934ae1985a15dc57048c1830623027efc5e51f353f760c281449f3718742bc8f9a94f7188453d4f9b8a1630ca7bac61b0bd6298260dc57f18353d5e2428a6095ab15fc2bb8ad49def061463f4ced899633b23bec16f0ef91d0605487408d73029c35c42958c620a5233dc0a90cf5327602b8c9c87a702b41e9419382ee064a674c0571ee932ee1cb8f568f1702ac3c54a5f8b02297a3d1c0ab0f4532d620e8f9a993315e464c4cb3819e03d2655c57719d1158e05285629953191477b484780ea188c03c8cb51e1e)) (q (ReplayFast.packedGroup 6 0x6245b486a896df23c42468bdc96d3031c5b74b57890a2c9e24988e2963f2f4c2688be8958f095c5639098963303642354b0f8bc63d5a586d0bd08dd2bce63982f495a7070c8268c98958f1204563846a8353187426181a8958f03643cc40c78aba031a543c5191f41031e54380c716162afe5fc9073182d2af61a4846e954f31ec83b8a8a952711bc19c8a8f9de63262543c55d150d14863898f1d04de09a406c85c70a4211ba543ca8709a22a1c0638a89899e2fc2543ca87018e2c2c26a8bd8950f031c5858c08931f263c5654a8389b62dca52ac2570bea1c72526c60119f926462ef8c009167161c2bc8a988f0f062c3a94771883a194a33ec67d087d1cee38686728db317bc5ab46a996160c863548bf2818f031c0c4832116162fcc19080c703121aa682e8c0e8643031c1908a30899b18fc35484e286432c2c28585790c3a179406386d916b60c843b884cd09b62a0c5878abf176a070c2fa825709861a045478ee0899b142c30e85e5158e2a245e88b19038617cc12b82690dda1b9c365865b1932113419c8abd094211a2190c0c7142a031c58586d916b60fa430e850b0ee2136c28585790c3a179409b8ac715122f4458c81c30be6095c2cb8787099a2c3439d877b0ada09a426f86e707aa0c8432d47878bca2c3434047718bca2fec5438a928db32c2c06382cd0db21dc412e90a505ae1e1c45990b30db22c2c16680c70ee209743c390a1018e165c85b48b38f0e15e430e85e50f4a3b545de84db1fd62ed23c3c5790c3a17945fd8be516d62f1422787a507a23c8c5694771818e2c2c4c88771214e2a223b8c0c71616179430e85790a161b643b889911166070c12585970f0e42cc2bc861d0bca311c68083d1160526465fd8af315251dc65b48aa68db3031c58586d9214a0b5c58f89e70ee228d45268991038615e4125859709d6190c25585c120b64272526ca4d14aa092c6904495859a125258fc2cd0db209748508771163e136c54185790c3a179464a4b1f8bca18742bc87a51e462a4c5f28c03089e2b4e25a905f1f35295656990a3157d1dc65638a8917f62ef40e1824b0b2e13aa36cc50b0c3a179485086d9149a2a4c5448a8314aa165c227902321961ee236cc24b0f0e2bcc2cb8b1f038613ac811909e89d7142c2bc87b70f761dc436c87790cbe3264108856d09d616ca58fc4db157d2bce285861d0bca2a1e5938be5150e2b4a3c3cac716322c7c3c34aa797062ddc5b88aa715e617cc81e4c038af2187456981c318052ef65e890a317f52e6e5da84db17892c7e58c82dd17f52af65de833b17352a1e0e18257089e17ec3b390549503281c2618a208f13070c4cd40c783121e240638abd150e2c2c54084c119552c3612b85e521962a3e226826c9503134430d85e50c8e29b42ba86811e3a2d6c26a8a8120ae2c32543cabd018e2d6c3238b0b14da15d48628a610bca1a0454784cf150e418458b4a8f951e2c7c830c1c320c1432e12b85fb0e39432608a8160a18f31dc07b90b584ca1cd25ddc4cf1775336621d8c7e818f062454a80c698070f3412585e50c5a1b7c108807b1d921a0c3658c990ad20ce485a8cb097af092c66c4b7b8d0a2dd638a8f76818f031c5b7c1890f132c2c8198be9099e2ffa290c3390a4113ae03d8339079a42d2063cb0b16ea031c5ba85e516162dbc601824b098213542758bd70b2e16cc3c4870b16f5300e53086850e2a2dee1258cd921852dd62f28b0b18062dd45bd90c5898228aa5bdca610d0a1c547bb818b11df23bc474c4cf11d12dd65bd84cf16e93ca67949054867f070c19f50c389a2135446f4b6f89a22dba55ecb0b15793fce7f990c0980f165c60390c18a1615ba603c77b0da23c743dd8c0704d51b6e2cb856e841f070c36d820e952b15dc54a50bf87ba239285ed02f0692239285dc61f0c3a2ff24c4c55f131142d62188414996f1a0c2858cb698df31bc135469d8dd21a72854c3e70829426e19883809daf181c76b8642a12b034c07b4f758bc63dd2395cf690e5532c61258cb0a1133054831c04902c9410e2cb9022a04f08ec14282c09e4b264412589e69d2f186c30e8c249d23095c3cc4dd18a2614aa66cc18b05f531d630e9098982b02540b242e58a260b92530c61d21350fd61fa86f104d2170c2e08a60867f0cfc13440359d2e374474880350cf5301e2e0864297ef03640be816697df23941604be183ee06f25edc0f505192efe28685950add2e96252846883132c2c0c44b9f88d218d462c418983122b364598abd957a2b342678ac4957b13542688abc91672b1c55f84db15a522c645888b3091a2afa458c493090a22c244bc9a51da6225a5cbc56113412a6e47282c2919303ac71d448f8926121424788c895170b3447288ff804e12560928734891312242468495172d1226466848911c123961318265004d23567ec85708f33179c792477391ca0f444694745898e130446a44d7833a05821fec24b15190fd63cf8a8a866b0f9c20c41a98f4a3c8c76c418996162f840c48577153506265f083f50bce0b343a2818906720d641a6835506be2dac0d48c07177e30245cf861d086e2f6c22183fd090601ec63f817d02ce038c2328467004e23bc07a85171c7a418c0758b1e8353179c30f833917ee133c5f78359177506263a2833516d61dcc5df8c0917b610ec4778487180e) (ReplayFast.packedGroup 6 0xcfc27584950abe12ba24acbb317e2122c480433f806a12042a842bb84ba0b340948734841f157454a8035090217941078e970a42142c15d8a9d14d6294452c82dd04ae17d462e87b70dd21e34135844d16310aee2908e970902031c0eb8b0b131e172c36582bb0a1612a2175c4010c75083e01a8481018e0b3431290250c8a083c2e885d308d611a4256833e841f031c2408c8e806b157431280c7059a00d4324863b0b22031c17c849f093a0bac107867b09291b2e2af8bb285d7031c17c82eb093a127c24a849d093e19ee2af8bb3095f136c5cc44958abe2e7217cc0c704c719240ca8502841f177c8178129175507de1e4903f00d1075e1a7844108e213fc31a841b02b2140201ac55d04c62c2c60281d704ba083c58582631d2e2a5401a85e5059a12bc33d81f708e20ce464c86cb0e261a0c5e884c314fe0be45b641f7859a098c54a820f03ae097458585e5095e19ec01a80d901ca1254459811503ed0ff62e8846883ef09745858e970bca09bc56886f10dd20ce4316871508d211342e881f720f62a0c16b82f507fa130c5bc48b3859a02540b14495859a09740a682ed0585083e1318b0b180a075c12e8263092a00d416689911236083c2388167069e04fc07a8faf1165083e4c8820e9237098c152420f818e2a5413181d704ba2c2c275891b006a0364072820f02a62954545846906722b4454681c30aa62a5a545c45908ca0cd252ac6351789083e16682c31e0a058c16b81e700f6083c6038a9c9323075c01a825d1322053423585d105da41ea4c8c25d1891246e5f08ac2895f2b2c55d8feb15b912b6166814d0e69075e01a8a9504c612b474b81d70bbe09544c8846b17f603642e587990986283a0ebc2cd006a2a5413184ad0a423a5c2f28b0b17f6172c33d84af053e075c23884ab994a059a0ebce7901b2039413781d70de2009431683e509563ad2257c2cd0e6a04540a6846b089a07dc0d48b78895b14840638a8b161613ac14e891b0a163a5c2f28501207611044c784ad18ee3ad42578a5506f22a4e22c834908d129567168eb51d5e12ac23e8681162a29545f844ad859a3c140b181e70959246e545829f12352a2e2ef90bd08d1246e16690c71c5a1cd40a684711bfa0d6c1a7806d1ad203fc459c55f119d098e01a80c70c8a098c2e9825d19111546063864519ed0cfe205850684c7031c32282cd0c4a409401a8591178a31220fbcc0903522f3a01ac0c7059a189401a826303ee164431d84fb02ce0cfc12e907b0ba22aca19fc0c7059a12740b3807b1616127c459852117f6172c2a881c3067e177c12a8a92867f0b040f3833e83ef098c58682cd04c600d4161812903ee007c1ad808b02ce3ef4854452196622e2461282dd153112b603d8551067f0cfc12b82bb8abe2bfa0fbc2cd006a0b0413182bb08de0d240fb8a8a857707dc7664263818e127c74b88b3059a036407282bb04aa098c12e81d7218e0a7c5f2850b095a26445fd87990b96130c58e8a7e895b031c24f80e50576098c0eb82cd04ba431c14f8be50a16095406c80351d2e22cc31284ad02522f0431d891b08022fec3cc85cb0aa2070c2558e76895b031c24f849d01ca17742e9825501b20b341628bab03ce08ec11f8bfb04d61524376837f0da2300c1e685728577118c0728035018e127c74b88b3093a0b3416182c10252079c602898f0cf62a9c28585e50b9614843bd8681095615ca01ac2cd006a177c15d84ad161a2acc0b244ad806a0aec06382cd0c4a03942568591012a18ec27d8162895b00d413180e503ae0364063849f04ba0a7c15d82551d2e22cc5d58bfb0b961e642a881c3095a39122a8c55115092fee5618acb17c3136c56e4bab8bbe42fc25f403585da00d2553cbab151b1894553467b83862a14546855189b62a7201ac0c70cf62c2c27d82d7093e127416682a7053e2a6462482bd048a08dc120855117c20f8c01a8167156732942374035826e054c0e88034931f157c559403597f6263c01a4be18c6a031c27b8c49093e127424a88b320e22f04237833906922a2c65585cf17c206fc64c8713195a2a3c12b8af705f22962656caa905f22942655d09317552f06231846702a633aa33dc2ed0cf5246e0a685048cf7031c655849f054e0a7c48d860318920af411b8245048219ec23789770a9519ee24f813708ce054c33d4a9995322b6c5988bc1171119ee66b81d10cf5246e063849f053e0b3486386250c761644655902f092a1cd42f0891b02520af45f28245195a2fec66bd07518c932ae063849d093e15462e885db08b2091412083790aa22eaa624c2cd0e692f165e28c0f829a140a601c5dd0bbe0394233833711c9263e4c783d1141d2fee7368e7b0ad239da01ace87034600d233dce6b1ce237047368e75034e00dc33d4be595322b6c5988bed1c2e23f2586c5df16192de626d8bb895072de45418b8a97a32de417c8a8c89d713ac6044bc588e2102c27f4bbd81d638b25dac6010a912dde16e82f4963b2c242548bce8b972de45468b1d20fa2f02254c1c30bca17d4623905704ae1bc425485ca89d722cc1668b79151a2f6412585f30b2e2b2c0e184eb0c860b5c16081e7189243025b9c5f30bea2c525b8cd1f0c850cae16e832b20452da62fe80f38c8a03ca354c6450946335a175c2cd02520bac161418985ba19947f240c7818e))) (q (q (ReplayFast.packedGroup 6 0x41f24c7c0d1131d42762118d9ca1273ba46ce508b80ee3e72841c32d1dd142066c28cb31b0d41f62d58da080d7006c0354e5f9cbe41ee2d88d90a0eb02c40314e5f8472169c6d04e1186c610c424081f9078201c2144c2891b251ed61d8806e8dc701dc371400f8002003c3da4ddb8b62367208dcd851922046a6a7cc2f19112d7610d8758965f2cbc6bb83911d852cbe1c2838b1b052bd657a8b5d05b22cba572caf505ba0b6c5724a839cbe353c0838e108aa315445414ca7820e04340878dda92070294653489d802a0dba445c88b113a062c0c18902913b279c0c0890c9117228c44e8185111526de16e89b6835315ec0d44f3b830a3cea830c61d161d417e2638cd8a0bb10ec27a45bb81ba16ea82dc35518b2333261dc49d1875415e24e846a9a031794680504d8b1e3b922a3c5d30bba151a64ac58319291d06015874097b309645ec4de78b1a33ea6dacdb51bcd3bde2648ef6a07f362c28f8d9686bb162c1ae503d8942316a818c0250046099a41fc359107e301a802ccf5069e116419a4a9b85962a6c0fa8bee9537009c0958a9a9fdf16341af8fee9fe3024c1174fed8a2e072c6034feb97820cd27f2c61d0aee3fa25b8c2db16e229ea7e9c4c90d093ebe16d8c8f14f53e868408a2c9f371ca43a84f958252414a042c08519fd3e3620184469807021403248fb89d21122206c40d12d123be0588c02916f22dc0e188fa8b97172c47788f69eaf180414b4f5384b207ac15b49918526264407a4f2983ea0b1a78fc045004e038c04c46958b1a14a20fec35908d1071e05781a5005e07f41278695038d18fe02980af0c7d3bce012801d059a2fba770c6230c751d5605d816b0ea9390601e80949bdb01342344deb85be096c1584dbd8b1614ba5c3c0c9019a12ea59dc3dd066d2bd65c38b3b05be2bd2332c0a500c516d630e85770b6a1b442b6909d0b6e19922dac7bb0d0616d43214db39b6604f409c8dbc9b6736cc0a08e409bcf379c6cc4de59bca04ec6f54de79bda04ec6f347439b2e36346cc842d03460c641c387429daf39ec51d855314813a9651d9075136139ee2ae8559146d39e6017805e9c5b00bc0304de99bd2043c0818e2c9cef03040774e75895a039a736c0c1023d391616881629c2f0ffc84646e58dca093a6ffc3610046039a6fec477092d37c61d68ffa9bc300ac0304afb8bde17b457d4b83893e140a4a4c01b129125c612d82b292db282c03e8994929b01dc03a8dac85e706940fe82f29293008c1b0494380ee07f47a9489392da224c0c58948918b191428344f3816a13ca39ec32d0701005e00880170e7922fe26a888d917e062c0c2888c917f22fc0c18942912b22545c188c50306253244ac89512e2060447b48958316061444a4ce999d23e3236cc5e70db137062408ece9adf176c25d476589c6047c7bc87649ad33b3423444df89be18fa027c04f1595355e2018448996f179465b4a0d8aee16045064d2583e6031a00cc7330031346e0298d1a9767047c5d980609a4305e423a8aa69a2b10ac68a4cff884a0c741b74cf7817a05a408f4cd789de05bc1e9475f9fa6024a182c02d0ebd0bf618282fd0c7503c60bc80f099ab100c049801f07bd323e647871499a302bc0314ccb8bda3342656c0d918810c7e2c0831e99573a9429d8e9e99330b341614c8f8dfa32225f0c25717c1322612c82b297c3124c5f04c6f88fa3a12624c58d107e14b2173c17305cd24e60478938986b163c7f84c078b163fb252fc4c714bd2e762c68b9c9633186c58c4c058bce3e523a1c53b0e861b02601c39d00620182313c207180508268028a68840f189c10382092105300e34286810e2a3c7484582fa97f7130c3404bf9893a140a5f6cf3b17cb3c7c5344be181ba33525eccc6f14f52f462bb858117992f166fe8d6901fe38b252accbb14aa35da5e0c515069a149a5d9cf790cd12ebe168819502cd2eae300854c974f115c22d8134974b0f940514b9d8a2e072c2944b8984c204d2541ca8317152de6013812515352dce26389a296c3269c1e889a2841707ac1054b51988a0bda5a4cd251a9e37846964b4799fe15ba598cccb09cd2b4612c8ad0963b0d6420d4b198c4218745b04b0d869a11642374aff95fe2d442618b4895ff13042638b4695b718dc0b34ad185b60aca107c127041d1e2e01b878a92f300844bc4acb864e009a559caa31be234dc0818de2954f02ec0774aa3953235140848e14953303f407f8d569237246c52845678ace028a54bc45717492a368398bd909aa2fe2545c5f518692a0e5b182d9166529ee16d82f694d70f742094a55871235f233dc67b1bfd27362e890ae8f1b180447e85e08aa315443c649b785b62b7a475c02d00c1123e4759031136d1226247848893230a4c4c7c0d30bc1246e55181eb15b523f612f88fc8eb301243ac48fd84c2009a475c2dd05be2732459c5eb1dad1e3659e82df15ed1c4e766802701c611aa20bc08f082d1b2e2f38a7a8a43408c29086428cf738c407f8d6e8b97430c47584db11c1154616e852185b62ba2275c6f70f7112be2ff8494895b032c06685e0895317ac5b9449584c20a3a19fcf2920450aee16d8fe4841f117c25d4035806a120417c80350902031c0eb82bb174e00d4240820f0576031c0eb855117da2ebc24588fc8577157406380350902075c10782bb04ba) (ReplayFast.packedGroup 6 0x42da182c0bd06091b262138c828d8315bc65c82b08d570324097469d808a024a088c0dd02221a7466146998d32154c2ad89f88d3327ec2af8a368cff15e465b464f8bce3b9a2b4c2d302c11516011801f01cd150e548843b14fd14fe220841a8a7738ac6fd80ff1acd14c65ea84d517e9108e12e8b88882f2f1420b8ddd021a34ea20bc107020234b21bac64905a230a2157cb2f073a35f2147ccb305210a262c7844683e337a454141e18aee2efa0edc58d0a59046e2e88f4081f703043b740f18b1e031a076c58f082d03162ee85cf051d010e210817b0e1d005e1688312801f00fc3d54007884202ac1f684b3023e1aac35380c50cf20f540038080800b02d43d44003a10203b46ce801701f6366400190a11b1a010c693903f000a365c018839d1a36003c03c90c2800b03c46c7801701f6366400190a11b1a010c693903f00a60c940028f9d00f2366c11f8da1023614c400781238706195208dd0a11b1a14d43fc400581f63664002837881e303b46ce801701f6366400190a11b1a010c693903f00a601dc3718f9d0a6219ac0788d97064a0dec002c0431a4e000c8508d8d01da367433580f11b2e03ec6cc8383075e0012078c031073a41d2076c01701f6366400190a11b1a010c693903f00a6046c11f8d8f00ee42047ce86e30cd614c44a28ef11b2d005e00190a11b1a40fc0218d2701da005c0788d95085e09146d0401781da361407d8d990086349c2118da1084236741d98017214503ee8408003214236340218d27207e048c298842b01f5048e00190a11b1a010c69385370ff2411208dcda10b52000e0018d9081af0e4483a40038246000c29a80d6800708e46d080431a4e08d46c682331b1e000c11b80771f5236547e88f7f0cce046c03380ed1b0a32440bb82750846078208dc0431a4e0eac6cf8423193903ee1cb864e800b40fc002866b1fa2019c0ed8c9104e203ea078cd8502ee046a001cd27015a362481f8d911cf2367404f8005047208d41198da11b1a363c29a8fa90d9a1ccc0018d99072e03c4859831d0632366c6cb80f507fe32440e9c4f907721112001cd27000603b600280f4800702b46c4903f1b2239e46ce8d851b260c2c0018fbd1921000e81f8d91046a363411b8d9504ea08e46d085350466363c7d48f7f0cce1b24780809d01da000c032838307463fec6cb40f1872e31e202bc16f1945005e12182451b1a1cb46ca4005800a366421580172142363200bc0171b2200146cc81f11b4214ec0028d9900ae361405c8233046e363c6ca827503a603c20f8c0170472364200bd03f00ae36140bc80051b3211f429b8731002e0dd206bc2391b41018e06a80d70a7d001602b8d8502f2015c6c280050512363413a8d9500c607c42988237047a36446c7903f0dc50a260f885430511018e03182af1b29018e0318d27000a015c6c2802304ea363483e9092855f018c6938023048a3684774909c80c7001402b8d8500c632442118da10486363413a82451b29048e11a8d8c80c7018c04f8023209d018e03184211b39018e01180b90142015c6c286670d2203bc1bc83b31c210016011837900ae0e0c2a28f010cda018c69380051b1a08d46c8812319220ebc4a28d96824740fc033400580c6349c2a28f010cda1a647af838303b600146c8809f0245018e1da82ae800b0e0c002806283b73344002c00503b5151602b8d850046315c2a28d950ad205c46c380d501ae0e0429e87431b4115a62a28d9500ae361405c80ed0086349c64883b31b3a08dc83d454580ae361405c817701da010c6938c9107660abe6ce8421024641ea0f0c00f055d048e02b8d8500aa02e40118239046a08dc1198da11b1a36546c7817700ee048c7ce8e791b3a0de41d9853503c23d7c1da86991a4e324448b41d39ee20782091cfd10ed2078202bc02303a615140918da10486363402b823f1b1e3e7c33f4057824636841218d8d00ae033c6c382451b2a08fc6c782ad0472364481f90c500ea02e401186c51fa23de485f8f9c83a7048c6d082431b1a08fc6c781a70472364481f82451b2a033c6c380d301a2315c298853d1b3243040e981dc824716a46c88233046a363c6c681230d8a15a42988fa88ad3048c36285a91b2208d46c682331b1e069c0f886c11b3107c601183808247033c6c385a91b2208dc6ca82331b1e0ab411a8d8d034e431405c80231f563de40f881230ad242f2827d04f00cd431606781751b0d430e6cd85310e7943060b980b900460ab437190bf8246109485ec4a707ce366a2a2c3811b3114fe29f85450bc142060bc8175210142de056810f00c142ce3668f7f0e66199c1b8800700c942a61db86549cf302c473c50a7870a1e4a852c69b0d86125a851d0651b1140fe0578e798086349a72fc0af1cf1384623a8d9e9bb70cbc2374423885a108c2148d991b3a366c6c5c3b30ca91d0e11b8742980714cc1cb8c0306e51dde0588d1a851308d43a18da080871ddc0218289022d1dde3bb824300851dde6d08043048236543208d851cbe367c23a8a1e8e8716a46c840438eee36847f3807100d2362c0218e5f1b3e169c3a183b51b391dde6c682391b221ddc6cc8071076a376a3bbce5f1b3e38446ce87b31b2e0c641c9853700d23f9c0148d8b207e068c3bb4e5f90e2397c6ce50a1846a364412185a91b4141f611a8d910486)) (q (ReplayFast.packedGroup 6 0x2bfa6f6c5df1bd9263e3008245131e3d5a822c577148d3dd61fa8f751365122614785130c0212242c68b9d0d2a149c5e08359215e40c47f38623050b0f94142448989121814252828f0a26180481f81191e8a18cc85781e31f8240c4238503f8a2618042948dd10c620d7c1a690b117552d0e2938631168540d685781e32063144c1af8baaa05b0d642215001851e112c81084489fe7006c1af8fd19fba3f42525ca4b155633b44914fdd9782149c2ed85d50b9e2d0a479c893030206144794fd793e612144fb4fd18a5e14a47e3c35f16713eee08c806f0a5d31661ac8c5903f93ec62678c10949f293c4944fa9868e1c4a67ec23b19f939ee02481669bdb1cd40638ed09adf188c22b85e099973d545984bab9d9a1e325d0c357079600fc238435387ca0d4c046833497233d741e24b8d968a40d2142c0a3050a09e25b2c5db190611aa5acce2b0206359a5a2cded08d52d0e65b846e851f15741474b3f8bbe23f4256c357167d0a3e73d8a17051e28f425684db144512b63028e77166a180425640c58c020312256c623093a3ccc65180c91ade12b2062c23704720312147c6051dae28f43028e77166a0a3c3cfc49d04c50a3e4f488a5142e12345a189d704ba180430282a50f3e0b5c1478c9896870b6c3cf4b35966a28b214bccb3052d2d060f18baa966b285c26a8a3c9167160482f479f96b21e7c3858b99116529be5878a16928325042658b6492a324b42658af8923324642658a6e929f2e344a7895092ab2e44265895496032e842638b908b5f094439845a38b5e168c855475581fa1d5255bc2d302c7023c0b1425b84b60b7c55b878e92e30b7c7df8970956f1bd437e8970936f2d0c2638b408e6319240ca801685b30b6457682d90e622cd216ccb4505b226dc5804a7394e6241253ac89f01d627ca539c9b91342227c14989f2929325243844a719762292c5398457158d1a7e34f84b494bb292c53a8a7114ba13046658ab714e50a4e0c1848705252e3e766846a970f2e1c6514b8d898a132c5c6494f8986253a4e9c1eb13a5254e4a984cb09922e3a4a9c953098e253a7d0c23706213e7e09a81649eff04d47224cc999923f22379c2d903161bcc5fa4f7198ce416478d4ab19562131c555497d92fa27c2673c2d319cd3dae65984d69ecf40c43b44c27822a309a4bec97d13f93d7e5c480349a0b163c8164ce78b1e023c1174bb18c3a186c5d84c0186be341423740998132339c022846e973316a417a48cf919e2e6221ac4350eed117e7e38c0103ea117a5dac1e31769263e4c780f498f3162c63c4f4d9e2e127c7b54f41859a3d3279dc41f06dd3cbe25383de9c1b01e403a8e0c9dcb16347724bfb8c3e2fea78dc2d3011e163c1184f0385a616348124eff88fa3892778c09d00c13ba60b7818e9dcf01348314ed188ae3b422a3c5dd0ba6153412185469dbb162c1ac8f66973f0d542508b9f0c1d3b162e884a11e813afe7d089a89cf3136c5384e779cee15747d84e77975a27fa708c3b11ddd36de03980791b6d16d62cb85b49bd30b2c16045eb8bda17aa6f0c07700e601e46e44ddf893a11c2384cecd08dd0b9e0b982e7055a1c247bc812088bf117c22e80269bbb266412589ec9bb7186c3108b629b8f11d45974da185920b02569c61b188d1e263c489b294d70d1453548cf89122e8c24388ce95072b4c5414d9f80ee01cc6e34c279fba13246134b998912239c5cc849117c5367659b83e10a8a3f5a6cdc45b01cd323e0fe85db180d2f9606e8be51e752d164db8b44926f323c17b48bb926e037445d465d988a1972697cd2f020e377a694c1051a511cb6057872c9b3305cc0b88e309b2f02340734d958afe15dc47c4d93837e3f8258bc13914f517ae2f785eb162d364625485fb166530265468c088d9b00c436646db8aee1b6a105c57d041518fe03b863e806b147401a41d7893a075a6c7c4251e3536361d987ae9b13107c8534d87814a3782332c02b0cc934860808d209a2b11cc68a4cf7827233da6c2c645200135f60ac869c9a770efc7dc4d2d829a1aaa4a6c0731299349e2e685d50b4215343118f0f048a028a3aec61f0eb92de61668b7899d315e47f943f58bce0fd2658c5831961161e2c38fba9533040454c4b55898e2d52668c25f20ed32fe1928dda996f012c7974ca381ce01346294b2f82e239da1b0c049064e101c1b0477d820a1df2157c2af165e0e541c683871ae90abe1578ca307420e646bd4ca39d7a0e9c6b842af855e3afa64ecf031d59324624f864509fd320e07280e3150d31e61a8841298af131c82e4c29818e163c6874c25879a2cda4b8c971184704545784c1f89423ce20dec1e303792fd612d878e97ab127c2354bc581b243225dfc65504592ef66298e17166d2e262c78aea96cf12345de42af855e3b12569c5970b36307a541cc230b2a3092108c07d09963b741084a6da0620cc2149c0eb02210a461488241052527ee72d8e1b020635620d3c1a719d127e624f8f0a8313186c0c44945997e2d6248bc33901b22b4a062c0c50a911eae0b3815f059a2e9a0b5c16b031d1ea60858c7c8edf0d446de4133897204ca3b4c33106f102863248a6c813f125c3a887110e521aec1b780a1013e063a3a1c42b09de11cc1b78f9b092d1cc616c82df16cd1cb615682f28dc7147c0328eff06811b361d08cd71f96) (ReplayFast.packedGroup 6 0x271451f89518c3a2502467c58b18b117ae4b98c7512650c86190818712a20d4484285170ede162c2f588ce92a325446ce890792a6241c261890a92a7132c2628a0492a317ac53e83211b3a29840c3835512a225044d289b309b6269a4a8c1e3137a25164df84db139525062f1862d2132095c3788481168609a2190c5eb030e078c54a87790aba0c8422089511253250449484c9159d25064a9834f1282316c79c80d91e9225144af494192a612044a08f4911e203744b5495396421324499495192aa2544487d0990902254c74843218aba0c841fcc90f09962822190c5eb0aba1de454a84310bc61a2c3698321135e2ae452783f907a2367456443218642061c24e85e30bd6157454a87790862078c4db8e9101b225f46ef49b78bc6295c5958b110672314c26d8b1a864317ac2ae8779152a078c190497d86722c12190cd9d136e42644be8320936f2cac59084d1163517ae0c389b7129e17aa4dbc5eb030e11047da81e30c0a1de4632855d121e28244e18a17147a132c56384db08ae288a4c7cb11091a22e2488c0c9194517ae0c3895703c617ac6718f0903c615644e28a2f12222f8445349578aba1fcc4ab497d890a2c7a4abc1e312ae061c1a7855d12fa2504516497d83c617ac2ae8fe5181625c660e84d517cd255e2ae895712a125965908b2920c22c424abc55d124e3ed40f18779213225565958b2109aa2c424a9c0d918b525465678ac109aa2b624a7c58d20b5251626484c517e5250626084c912ca24a44998931988203647a4492f869e163c79b8c5b1e72116422d8d97066924b639e8b9092470d3c20d491fa0660c8248ec2cb0046006c0f98bee92332b9457a48e397ba3b4c47845558aaa238a298c53109a22f7a46cc4c711b1236e24984c711b5233e7f981ce915f22bc26484cb160522ee48e891e915f24bc26389308fe72d5c51647798c362bfa2d1c9110996282a252c5ed0bde2c4a0c3c18712890b660928b79047a0b1a108c359131d083608a87f2830f061c2b08605041a39dc289858d173a3fcc34a8bc1037e1c4c5cb8dc120e908362b0905f201e27c40c3905f041a15842898b9d1fde3b345d88b9720ea278456385a3208908360f18561030e417c2c685130d2a08440df8b97041a41d2108c60519f60a8408c8278841b3f5c7674187841a181473b851304220b340c385d10bbe1164857827d847609041604187917608341088b97059a078c25286050ac239dc14f8b95201e3d2413e80d905ae2c34237908906be31dc0948bef07ca08ec4be818684232e542b081e30c0a39dc80784a5042222bc16c88bb04fb095c53a827c842315841089074841b12942b081e30c0a39dc8078afb041a1de448c894112aa092c5bb89568ef30834108c56114ee29c425285611762178c83d8aa5156a0b7464a420d8ac2078c3028e77201e129457d8a771762178c57e8a5315da24b44a88af90ef2092c7f2807d0d060b5c1088481064606fc4e6820d0a9e0d7c1a681e703d618e45f78ade8ef32ec45298c9515d9129625286051cee1de40ca8649172a0b445cb90770902098a457c8af155e2ad4556825b154112962b086051cee403c4918779018e26dc5ca8ab1160217bc46784a50c0e41b452e879701b207ac37e8f331bd62daa491c56114ee2ec45ca85ef1fd222ee2b08f75091a27ca3bcc5610c0a39dc807895311761de44ab48bb9556132c49147798ac2181473b900f12a625545ca894f08ae1de424089cd1e662d148479029097d1de63028e77201e253c2f78ecf0c0e41b40df87970f2a03646e887791daa25c4586835f117623945258c5d03ce0b5c6d04a4b984a30b24a9c56114ee2ec44a98649172a17bc3028e771fd2120452589cc94e329c473c8a78939b144c6e8847108d23f047a289cc9497178c2b08bb10c0a39dc807833920f6412c525507b8ac22ec453b8ac708ae0a124a9cb950bde15843028e77201e254c53b8bb11fae3fa25cac56120e92abe55584c3155d255e4ab84cb172927c648284cb13e141de7a48ecf01b206fc0b38dd10eb21412582c9931472243c83b8a0894af295c5948933160a41de30e8cec9a3f0b745004b7785ba2ddc68f8c5ca0eb078c4dc50639e421d645d74a778aee160c53b448f891e190a82fc6051ced41760ca80c6a0b32a1c2a450358a262f0481a8526954b1584552504f86964212818c0470096059a7eec5131a320c948574bcb869a40c25a1c1bf1ead263e2c58edd1b7a038c7ee44898c923b8a147c5770b022f2a0f1c28f0912078c4a28c3b06aa127466684591f0633e20f1c28f0912078c2c68631168630ec1aa8ccd1ba2177c7e0898e96870a3c0f1858d0a26180481f8f450a4a25e45a184570ac20a1650089f509b627ca0f1c28f0a2618046708bc11fe6149c7dd90af11fa0d640f18d6f050a40c24c7c5130c02263c2a450018a9e18d42824f758ac2227a7abc52b0bb611a2784c559135912262448f088523421476e85cf0bba3ff41484f098ab237b65218a2f09aa286257fc61d148d25162b08f0889130a3c289900109120d542958fe707961204147900109123384318851306aa14ac30083c506ee25142a4898f0bbe09845a1494589120a3c1aa9001078a0ddc289852b037e33842c686390c6215d4810860103c62eac00d8047009641ac5a18ded1f3e3dd44928b6b128a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b8438382e092ab095c12c89b492a331a4829812b19f90c4e1228312928f070c4ca470985a61c2214bc25d052e0b0a2fcc5db0bf211ba146c25d05920ba4634823b051906f612f81bc809706540258f7e85b3239416c802683b7076c2fc8c4892830d546e841dd8a8a07721fdc4cb07f524ce4898a0f00fa2662498c50b0a1a28da496c5830b0229fa45dc8bb1f3d24a64bd84c91825249e285865a924b15dc60d490f9242132454848f992ea132460640039b66379400148919a3a348a43bc357188118a643b889081af00bc06b428d851a0b0a209c629082522ee02488ba91db062c0c0896e830f08ec0c348e398ee2bc246dc44b083522ee04a8f9e866f177c19b45318a6222ea44bcec7112d23662c0857f1791231e3228612918723cc46148c1a01a2ffa186c30d1c8914c62988bea917714c460848b9951a2afc5448c088fc32cc439843ab8fc20eac1cf83a51ae922d652a8cbb1eb122c621e8439140d226671e8c811a8921d643a89f68fc31f841cd83a31b05225e5c9843b17451d96454876513912246463843b11990a36659828c90ef10f421c88d690eb1354500484d909a3562434ce8b020e386a427c84f0a6a14dc758484f9d0a14cc746484d9d0a0e4474447e19d860ea46bb479d846a09041894797805a00ac00147958c3215941c2856a8e8b32743a28e431acd0cde2ee83368ecb03ac50e474f81d62c923a2cef5070a3582384c623199d1b8e5688b1714d11b6639e84128d8b20fc1ac8fed039a1c2233fc13f1ab10fd622783f48c531cf41e14627804a0792310cf1b0466339a303c3591e79181641f8c070bf303940718b388bdb3cf456580ec86430c8481c88c116f917ae60f9004818b08d406245e38bda36421aec51906b916b63248f208ab3146c5da45198a2a413a288c0751b6d143e22c8abc89d7179c31344d380a63c9a252c02f0dc5124e2168c02891f05d43b2448591761f8223fc58b1fd5114630e867e860b0434182400582de0012003c175000d0fd62f385f886e318846604321928e22440c5896a84ff007c046804d066907761f08b368347317c5784187847e152a028c08b00a1046e16f8bf4809706545d780c91c8900e62758c5c8033006402581870072156408d81e306aa127482d8c531eae267444c858b137a26fc0df89bb091a130c1fa404b807200642ac81e30642084402581a316462c1c59684a5098e3f920d1c04b00720c84108818706aa156408d801903c637440df899d138226ec26383f4809700e40c383550ab2046c00c81e3090222c47ab8c53037e26fc4e084c1090900e600c855d03c6270a00cc77903ba012c2ac855d030e09fc3f981a3069e006447888b509823d2465688ec8033061c2ae85590096077413f81a3069e17bc3f986070f2a1d3c1c1860508a21304247801901b23d24632401981d613042f7846f188211348378bfd10d621a436c847f1d9e3d2426985110a1e0dc401c80db0031123e560893117a5068e3f981a311b223c20d1c5ef0c0e1e542f18451098e2edc5e38ab9109e21340d144518bde181c3ca85e3159e21d443b8c0b17ba068e12b8ecf1e9200e406d81a284ff012c2ae832103ba17bc13f86071fd23f943ce85ad1f6a2a5456a8c0b0df213d4169808f17ee3d2213fc1dd009615740c388b104fe243c5b784931b2909fe02581dd0aba3ed42f186850f2e238c5878b2683bb061c24e804b0aba078c1fc8605114a0a845b38a1683471bac075827f0346077436286510a1e114432d428f8a320ddc1a2845d1675012e2ac81870236012c14783551ba206fc247861d0c5212144d7448f830e0a3c1aa90210ab2046c025848f090222c462989411502124c3a2448f830e156408d804b051e0d546e881bf20423b3c64b8b7313510a3e0c385590236012c0f18a2f051e3c241aa821112aa236c2f5411b8aee28fc8108a0c80970c842f7818703c622e428990210ef212741aa905b1876046c6718f5718a618e406c804b1f823d1480a854904c6164c44b824517de23e412b826b0dce3b542478a11098628aa47cc9a30986269a44bc5e30d0a25043cb8896917315640c381e30c0a127415083f9114e2d9c50c48af8c6a18dc11445eb9e923b3c06c81bf08de176c29545bb950e35ba1fcc0f706d2116c235432187f23c241fc828f0642061c3028c650a26127461d8f4302362e8473a43f9851e0c840c38605124a16ec1478187093a0c845d085eb0aba22bc1fc45eb893a0d3c62d8f83079516ee0c381e30c0a15642dd8ed7147e27141aa861d0aee25022ddc55d051e061c24e83211742078c45788a511f2285c2dd848d0bd516ee49988b9131e16ea492ced71f6e416a47ccfb5125e2a52457c49d1876144c7a1811b1ce917ae3bc9098851f0a3c4d785770c3a061c1908957125224944d48b0f13490a3e2ac8321030e078c45785eb1252168c1478972915f17ac0c383550a2614ac0df902119c629f44578485830e0d540f1848513822544518448587ea121424988a08bd7078c0c3855d125a259449388f912be17aa4b2c55d0aee25c460548f992ca23e448784811e7242ea47cc5bb12ca31d447c49718aba15dc4b8492d83c6061c2ae89271f6a28e4516861d14dd24a61aa90210b163c64496841a915f0d540f190211ba222bc0df8ecf0902314c48349279252249a4b9c35512ab) (ReplayFast.packedGroup 6 0x3d401183811ab203fc70d80f901a2336c4c8853d03fd001e05c80071c36010474182b71ab102e602081f91d05001e3d38dc3015610c47fe80f901ea32cc6fa82711c8e04f40038e8500b2063442680b913e605d4181828b1d0208cc0904303846e12520ffc5a71d1902e600382ad1cb61e9c07c81e30472213c2a58a4119520c0c25740079ffa37d46e18cb31c8e04f407a80b900823a0c00383af076207fc74540078caa001c74341ff821a3562021ce8b10d204342b3404180820e0c1ce80711ab101066e1804103fe08dc7408d5900a602ac0398563026e1e2c02186728ac70ab472d82371d0210846ac805307e202ac039856300861d1a2b1ca6704ed07fe0208d591cfe370c39283f10cee158c2d581ff0d823a32392c8c31ab101066e18069008239ac28f83f1006e108439283f101560ab472d86770e961e2c21f813714cf13a40cc44df81ea386a156c2ad1ab2137c70d80fd13f73e0c6fa44df99660ab46ac84df1bea042c4bece8b0d4f19347418e471bea04e40388383077e0edc7448aad016a13c433e86219eba370a26fc2ad05cf3e0c6ac42ad80b605f43104121824239f20efc4671d0600ac02d838319ca19541bc8cb31d0e1514723813709cd0486156807503be0ab403a812105ce1a9c26f467d87e219f43c540d181a203d249cc01911510ade43480ff056d240e20e8e86918719ac33248939ffa386a3dec4671d05035e6ac80d71cd51e9e2d88e7e8f2b014c3a587470cd6001400080608ec3240c0ff86c1847e39f2310c9fb0212159a303ce470b7b32cc70d45679ffa37d215bc4671be90ac62cb862b05621b0438285bd056d149e3238760856f1ef462e424982ca079c533416394d21b9c7df825905a6339c78d81e704920adc104811502fa058a1f3c7b702fa26521aec50b0c5633a42e086c086a3224c461434b8baa30d42c685190a4e0d44036862307ce332c05140ed81da319c169816301920d740768c6705a6058c0648519160103b60768567004a008c00f834b0bda24e427c833308d1159e076808f05a6163430384fd1ef6159a076c0ed0a32188410783e68c432c0431040ed81da24e41a8844a8e77192c826472787a216d2114c727191206fc37e82290e2a3cd2364c17d12f9196616d808f0cb21c5437486fd14d23f34644465994f6401c0be824902c63c6c08a8d928c7b0d642c58fd112f229c22e6c61b20cd154605687748a9300642a844f59a3e26e2273c31b07de1b2439d808089cb12b481b44d98306132427a401d803a1e9a258c4b1072e0e3c6aa44b19cce0ea46a9447b80322a0a216c0ad0162384a120cb392109073e81881ce8187039476640838106349c2a4801f00da008c01282411eaa030c565865907121592120c01f00da2c1c27340838a92007c03686230046009411d823504821394273847b0146090c7a883cd1e1e2b2c79f83e30c7a19643ca856509620fa402c842d1f1a05cc04184d88a93007c03685d50b9a2c3c693863d0a922ea2587c23509ce090c583c5a90c791c5e3c786f70e2e2d4248bc49f18a2245c6294b0589aa27ca581c5130bfa42bc121837920390a5e2be81eb168e29a213dd027052d00e62fa803904f52aae1c88796853f2aac4f4428185020a7a371c70b0de21c143714b01839a072c0134aff853617fc15247978f2e018257ecab31d392bee056806695f3016403c84251f39106e31a841a91e727a40c58a2c802f191c00b4893912623cc0c18b7e91773ccc235847108b622ea48fcc8308dd23066b284b31a8d22d6460891f17d10dee1bd88b4957b2af41c483a31aa51e163c281d495eb19241ec4aed837e0dc2572cf6706f12b7e2f38f6284db070c12c850b022a2e9c7a9826d0dfd2b6e24e8c5a95b310741f5827695ab1c3465a489d8d221ca423e842b113a3e12460c91f11812ace23a84731c452a665598ca715aa2a640858d3895ab329c6948d2a959f22344704ac9843a094a563d09508d52b066fb8d5f01fe388255fc98d0496278a55ece63072e354255cc3a9071e35aa33dc67b1a5e04340808d3c956b06740b34ab1938203ac50a4aaf9bde355407f8e12918f17fc46348b7833a2b6a028c0e500a122b645b88ac932317444c84aad88563a12555c24b13252a961b5807d1ba906f60fa81bc954312847984a8d973a009c0e6835c9513163428b81cb0a592a062ed8fef1d9929f62a2846c837306cc0dc4a798c46341253bc73d166d29d62d08dd694e30d646de4a6f9f8e17e2532c18112b929762f389aa84c328cc52484d51439097e2ef825f04c22d1423589cd01cd295e4d781c3132d29567fe816694a7151465f450f8a8a143a527cd0b07c90c5631a86390629292e0728ee708dd12be2578bda90ef039443b49918bb6177c4c84a3199662bc2506ca930e260d6c0728470837306e47f8491d85da2472028c35b00a1281e60b84c7179d27c60fa8ef2939b3ea46b449b79e6e366c62d44d78c6e135a4cac6e90dfa25f23c2c08b1ff114fe1a7853e86231e14188498f8b9a18ea4beca69178a32224bdc44114c925d634e900292e7186c340497184ae186c3cc496b88d62d146ff8468837b146c0de49659d8a2e7a148c3590521257e670903486a7007c1a9469f898a1a7a103c62b040d23ce17888f29283250481f49578c92418a252c3a309491b865c38f3285c3)) (q (ReplayFast.packedGroup 6 0x1c23989f3092e32a41aa87510e5201041b94121824237c4744412183fe16c411c8e7e819b101c743841d07060ec46ac80b1016e1c3c3a340378f7a002c7c18d5902ba370c01580a5000e00dc74484f91cb60334743842706360fbc0908e470276077c39c413b9d0e003c1ea84a70d55048609d84e6819b04840668654806f03340908f831ab200dc20e82ac82bb002c0078f831ab2001c34e815d1cd600bc0b58e8909f2100c72d8e87015a05bc213807909a505ae005800f0d3a3d2c0908431093a119c5df415d8016003c34e8f4b0b1e3e0c6ac8cdb04461b54744842102b904867c18d591d0a0484744841f02bb00dc3de41218f7a002c27c8e5b02de3e0c6ac80ad155a03347428059000e0e2c01880610cd61f1c7ce40cd893a002a01bc00f001613a4003812111de411c13b400f801613a40038137001e370c022815902a6396c7238169006e3a0c0668e89016a063c35d866b11de0aa2066c0371d06003c6e181591cb6054c723816902ba002c09b84e9000e336c7c18d59006202b40c786bb0cd601841c183a11d16111c20786d4806f003c6e181591cb6054c723816902ba011409b800b006e37c406680fb8f663562066ce8509d2001c66d80ad031e1aec350866b019a39ac7168e5f072a39fc745822b0da903363ac8b5d042e39fc73e8aad0c7d00de0078dc302b2396c0a98e4702d201d409b800b09d2001c74480b5006e3a1402c841f0ee900de01b87b51ab100de0078dc302b2396c0a98e4702d2002c2748007026e3a2405a818f0d7619ac01b8afa816f0fa42038903087d00de07d8e88801f002c09b84e9001e3a0c7c18d59006e396c05b8e89019a03ee1d380fa819b02940038d87019a19b205bc0371cb63e0c6ac800f1d0602dc07dc4671d1502de09b80071be23a141ca8d870cda1a8466b40379f06003c7418137001605347238893000e05c401b84f91d16371c3498f791cda129c2598eeb1d0d00de6ac8e8902e200ac00383a9056e361c1f483ed0cce3a1c05b8e6d094e3442007c00f014a0b9a007c137001613a401b8e8b01f6386c0b58d3b001e3ee47448e850706107c33e416b826e13a40038d590f463a2427c8e5b02d61aec0efc66b1fa903ee01b8e8b001604dc27480071f0635643d18e8909f2396c0b7818f0d7619ac0ef8d86806f00dc44940cd8d423ba201bc475006e04dc00383030e5e19e468a878b01023a1474483e907de3a1c78884a7019a391c0b880fa819b04dc0a68e5b0d9a03342234303826e002c27480071e021a84597816b1c8e053472d42b79b0e02943d040ef9ab2001c03240158e521a441b7801501dd0a2e05a80070f29019e6ac80070cd6019a090c3e907e21a746e140ff9f723562005c00700163a2407f8e8b02420e94466800b1d1203fc2768e8a824303fc745800b1d12001c14582b706aa048418184ed11e2157447a43039df629dc05c412181fe3a2c0058e89000e3a142398120856f3a2c74480071d06314c1e08f111d0e0fac27688d6851703fc745800b000e3cdc1a788cf1742174474183cb0c2a022c79e828b1fce39aa145c51f0fe622b207fc00b1d12119c2318e8301fe0fa4173828b000e336c01888ef0cd21a5c776833d06863a1418b831b1d0e1cf42d3851f1d1a39ac42e8541196d0ab632a8e8685170e141ce8e85001e3562090c8d30876238207fc4671d06002c744800701fe0e0c0908e8506320a2c7c18d5900623b2c477428b88ce3a0c1f88dc31afa011434e8e5b026e054c723828b055301a46ac428b82d202d400388ef0cda1a84278818e824312841c184671d06001c1db8d59006223bc334869702420fac8208e868243001c46e855d068503fe0058e89000e18a206bc77311bd03361da8d588017002c22440b9800e172a042cf9b0931010e1ca8477010a361a020c55511cd002e1f4800708960e0c1a78e831ffa386c00583bf0766356474280311dda2274390400b800e3ce42e540078082356402180071d120ab472d84f903320ab472d80071d1213e4005844a813b37c4742400b800e3a241c18137055a396c27c800b1b8601046ac86650016370c0208d59005602940038e890cd23ecc29c80808083001c7448871008227ea045c0e7019a11a2020c0071d121ecc7c4400b800e3a241568e5b013a0564020808b0016356409f8efd18b5002e0038e890082100c743840f07d20ab472d809d029e391c0ac8df5017a04dc66d810d1d163ef40ba83091cfe109c25980af00150106020800708923a22020c2ad1cb602740ac8df5000e3a2427c8e8b021a010204ec0071d120ab472d8f5d1ab2066427c8e8b10d2043405c8df480833d746ac40078242001c1568e5b19b60aa46ac80ff02420ab472d82b7032e0a2c04e864905e2336c00382a900823a140fd8f970f06088473f86e501ad0a2e0908007055a396c66d82a91ab20a2c07fcf4f012237d400d80ff09bd0a2e66d82ad1cb6001c09082b705523564058864905e20104742841f00b21e0c7cb8e6b0432088414542a9927a0aa47d142b7855a396c0908198851739fc4a18e7c84e3422c73e4121800e0ab472d814f1c8e05646fa81211ab205d401680410862213403a8e850162107c68d41219eba001a020c0071eba010205cc0452031010600382ad1cb601046fa8d7d1e9e163c0ac8cdb1f2d01066ac80ff1c36) (ReplayFast.packedGroup 6 0x2960058df5000a3a1c0038e1b017604fc03d8dc2813f1af43474085826e02dc4b4407b87de36fa018c053074202b44ec8030806f02f47234009801637d40a0807a800b002c6fa8005006e396c0428dc3028201ec6c580851b8600dc72d800b1bea050403d80091d0600ec002800702d60fa44388d5919ca0ada042c08508063a2401b8e5b09e210840528e85016a0fa4002809f0caa10fc1db828b1ab1029604284031d1200247418385083e00dc72d80b507d2002c6fa8007014a05bc278818f087e04e43a58e471f3203fc6c44085806e396c0428e89016a001c0b784f1014a063c09b8093003e0f7c004800b188102960048e83000a001c35d866b11de356405290a91d09029600380091d061aec33588ef1ab23e6401b8e5b000a002c6c480ff0d4d027e0048e8307060e1432a8e84810b00dc72d816b000900de00280851b8600dc20181de806f001c0028e89013e0294742873d0caa00dc70d80091d063564477866b1d1235640588053014e3a040bb80ab084208cc13840ab8f4e3a22053ce89048a07fa01bc0f9006e128c66f819c814b001c0048e83013e3564477866b0162014c0528e1b1966391c03a8175083e3e72052c2a9000e0024741809f1ab223bc33386911f09027e3108085801200140058df5010a391c09e807b10e2027c1c1865519c9027e0058005001237d40428e47027a01ec4388d591d0600ec00382b707d207b2042c0091d06002c6fa80071966386c05d8085013e3a145568f8508fa1a6c39983890f25027e6c58004810b00146598e1b02f2002c6fa80bb00aa01cc0048e830076001c74480ab010a1084742865507060edc4ec80ee810b0e1420f805f9f0a11f434d87330f250026002800b1bea001c0048dc304463a1402f8e8900f602ac09e8e470c9a356442687970cce32cc44e8e1a80bf00141dc8216801300140058df5000e101c0248093026e00246ac802d010a0e0c1dc805f1d1102160248407012632940028cdb06c23b940428e8909ee1112042c4070092024c0058df5001235640168137000a088c74280070722017e05880610cd23da4156400980923be4002c005014a1882002c0051c8e02946e18e8b079a356402f8e890806048c7428395001204dc47d813a801311cc003840d00323a0c0428d14800b057474480a51b863a2c053817b029e396c04f80051d06101c1f04005816a13b4003816f031e1aec34686b7001637d43d48009001a00120bdc0a51b860f340ae8e8900be002c83c893c814f02946e183cd02ba3a2402f8e8b09da10840038137127a0fa42038e830732029c21f874b0e22006424d40a782ba3a2409b80b5014e396a02fcd590162017a0aec15d00163cca04fc4ef000e0c5c193832d1d063a141c38473013d05760528dc308063a2c0038cd51a263c441ef814f1d063a1418b8e5b070e1d0a052c15d014a396a0aec00b02ba3df4238415d80f604dc053c19718720662052c3cd014a002c6fa8e8b000e029c0b7814109de01ec0c78f7d0d763a0c7cc8d1502b902966ac80a500bd048e00584030631017e7458e87001637d46ac802d000e017c74483a709da108403086670ce21ca435f843f07d2048c7418d1506323a12091ce8b00be3a242768d59074e1084003800b1bea00b403086710d7e10fc1f48f331a21017e7458d5900be11240058df5005a001c66d83e908060ffc2008dc31d060e8403082b70cce04dc0a0813d0e0e1a4472d8e471a42066c70d82f106120bf449d8e7f1d020a9c3b0817b05c61904746405f8016017c1ff847080bf13a4745800b1bea3564016800700be199c33687290d221d8c3518d211c36048c74183a11a2a126c7428f1103c6238a091c4e91d16356477584a7001637d401680071f0e0eb47428aad08e6124c2718e8d02f60914740407b801637d413b8e89001637d4019800700f63a2c181812305ce35641ed8d8685cf0b9c3da830486333ccc78843059d1201ec74583030246002c6fa8033000e3a1406f868f0d8611cc276849682470e340918e8486073a24055800b1bea00cc0038e8707da3c1a03dce890156002c6fa8033000e0c0c6ac807b1d0e1d5c643407b860635641738e890156002c6fa803300f6001c1118e8507b62aaa181c64d05cf3a240058df50066001c741878b0cee1a34156c0df0553002c6fa8277817602f43034223875e195210bc3ff02d61ebc72d41ed801637d4723813d1ab202940038e830f460c147448e8b03bf13e4224416b82d635641df844682d7002c6fa80ad02d619b435081df026e05043af8dc283bf112400384e91dd105ae056800b1bea00b400380610706111a0aed0831d0904ee0058df5017a10ac0038473091e129c7758e831a2a1cac63e40ff88fa16f2020c3b700e100de0f188a8801f23bc8238ad88017224c0078e83006e3a2c0058383074203fa005c0411c8e00dc745800b09d2001c23a90a51b8d010600780370082314c6964041806e3a2c23a80411d0a003c741800b09d2001c72d850102763564018866d0d46125a09dc03f03d900c601890b68083003c74180371d16002c2748007070e3ff470d8dfd113a1d42007c0411d12048474280371d161ecc6ac839500823a243d98d59001e10346e181211d0a001c6c3866d0d4600dc745800b09d2001c23984968083048474280371d160e3420f800b09d2))) (q (q (ReplayFast.packedGroup 6 0x59204ac57b197900ee0e1850b0afa09640f58675036e2a3c37686e700760c8c3688fbf0b0e082c2b785730f2202a409e83ef085205cc7d34093869e110424e897b08363d3c2804087849627ba042c51915190206628849f122101ee5a688bd01d62ba2035c0191481019e3a78be280cb1b444e9406180321284473849d11ea1354480405f85a211c445d8957018d015e07e8d40809314542964043933a260c0e189c280831e2451e403d86d24254237403787f236aa019cab91d760e5c6b64031808a03240a980e6803f2ef4648401585a6023c1248ce6801f003c73b81e3053a078c129855d13d2270c14f85ef114a285c2468e991fee1274479400f84a607446ee8ea5054a39c2005c95504d61b9c3758fbf056626d444d878f13a1002631c86351f420c52003c59b0b2e28fa002c0051d06048400a4005801e0e0c0058df5006235640168007000a19a40324005801637d400380311ab20014743831b001e00b41c184a51cd6002472d86971ed20cf41f483ef1b86414409b814f006e31f2007c01f001e3a240198e83006235640048e5b07424194745401f801e3a2400a8379003e002c6fa80311ab2002472d800719b600f44758d87015e370c73f80930f5a0c3c048403d93e600147438427007a00cc741831b000e199c38683d509b6234201ec00f0cae3a22007c0051d0e00cc74180311ab2001c1ce88ef001e27cc33384cf15a900ce7fd8014806300543da8031001611c2018c041002b00f401880091cb600540028e87000e03d4659801b01a6066472384bf09f201a4259884d093a232a018c0091cb600540028e87001637d4003813700623564016803d01ea0aa465980d31c8e00cc27c8e89109a05d425980b1176500f600a800b19b603e44c8846a806712ec05c4031831a00567428e1b08fa00f400a800b1bea386c05d80051d0e3a1418e842500b2002472d8079008633fc018869318563ecc6c783d7094e12cc7238049026e053c6e18033010202a404386511cfe07a41198e7c80930e0c035812e80633a1470d800b1bea02ec0184043801637d405d80070e5e3c047c2403d9c363a140028e87001637d40038d59005a010c024803d19fd01266ac83971d09010e6378e1a802b002c6fa8e1b017600147438e85084a001c1f480571d12010c74183ef1b860054672805e807b1cbc3998f010ce23bc45534015801637d405d80051d0e10940048e5b000e00f449e8f931dfa04dc7238e8b02e20e1c23b8c7d002a1a22021ce1b00ae3a241f48e850092370c0bc80431ab219347458477001637d40028e87000e2a9c34d8733072633fa021c0051d0e001c03080431d15018600481d31cb5012670d80571d120fa40028e871d0a10940048e5b001637d40038cdb081a053c7238171009239fc3d98d59005a02bc03081d31d1501861ca847700c200543334049881a012411587ac80af0fa40028e870012396c1f683eb1b863a0c02489691f2604dc7238171001637d405d80051d0e015c3498f790966047a02bc00b1bea02ec7428031800e3e12004c0310012370c02b806700a619fa033c0311d1213c405a80051d0e109c0b78079001637d40038f9d20261dd47c08fab026e04e4723807b00ce3a0c0058df5064a021470d8d2112ee3a2a042c0310012370c0338e83009202440fd80cf203e24ec0138a9b054e0af40d0900b1cf901ee02b80310012370c742807b027e213203dc0051d0e0c743358f9900623a2405a800b1bea001c79d809d11d63562033c057006200246e18e8909e200147438007001e19fa02bc0311d1213c405a80051d0e109c0058df50706015c741803b06360fac3a4405780ce3a141c180310012370c74484f102de00147438079001637d41d783b11d16356402980a7019a015a033c383006200246e18e8909e202d40b780051d0e001c18e807b1d06019c74584731e761cbc7cc86a10e960214279407b800a3a1c18e80311d1213c405a8427000e0fac007843f1ab21d2c04e8f991e75019e1c180310012370c74484f1016a05bc00383bd00ce1aec3a58085031d015e09b8968806305bc0028e87001637d400380571d0600ec018807b07060efc1d98d591d0a02b4030866b15f1024e2078289012901ee0058df500ae3a0c01d80051d0e001c03d8e47017a04e425980b701bd01ee01880571d0605bc0028e87001637d40038cdb089613a40778dc300f602b40598d591cfe00f411586d5043e029203dc007001637d40028e8702de015c741844b09d203bc6e1803100f6386c7d6809281df0fbc35c409389d2002c6fa80571d0600ec0028e87084e05bc03c80071ab2014c2a88f9d026e19ac80f80610972339422e837880f700c422584f709d2002c6fa80571d0600ec0028e87084e05bc03c800701761d5403d85a5026e370c23e8e8506f2008c00f832f0266024c5c48090814b055c7d140319d16015c74180051d0e002c6fa80ef1c8e03fc03c842702de00c46ac80a501f60e7c4f940ff800a3a1c03c80571d06109c0b780311ab20c6c0038383076a1d0c74240fb800a336c2398c771d0a0de41bf832f18f612e421140ef817a04e425987a9016f1a9467b409d801611cc07f897c80af015c3d9809d1ab102ae6148442813b0e5c04e405781f60014743800b1bea001c029802d015a018402b8666814f00b485b8fcb07a5) (ReplayFast.packedGroup 6 0x122c05b8965090e010c2a98a2c80a7322c0878c368087010c32380bd1e62017c07c84dd1dc615d40908017091602dc4b281770016154c4d589711479010e02f8121002e122c05b89651e6200ee2a989c2805f154c4e240178242017c3238f31002e3a844b280f900e202dc01780eb0ab62712017cd45048e0e5c71b402d8bee17ec4e24017805a005c50486470aa6183c2fe8a0a805705cc08f8029928e28da00bcf3107f2010c05e803b05a204dc0b5812100be0bc470a801705ae0bfc71280b30052014c70c802b1eba351401782191c420bcc0e38bf5132a1bd2029c2f102d602f417f8e2503f604dc7f38d45005e0894054402b9b561d347124029817a074470c805f00523afc26a8040805302f4650802d0b22122200bc03b05a2005c7ae8f8302cd005e05e803b002e00a402982391c7e00b4223844916d2074470c8121153200bc015843280a7074470c85ad1c7a10ec75f402b846633c47108153040236aa014c03b002e02f470a8ca1026e07ec014802b1c32014c02a8d45005e02b411082151b56388403f81a50391014e02a80bd0076328400b802b1c3200a40fd8e151c6205b464f813b026e0bc46a28053015a00bc11082151b563884039807f03de19dc33986790cd61c3c3508665079e064419d831e805f02f465080b08057191c10e8ee2805300a40348d45005e00ac70c821b1b55010e798804304c6270205ec26300be04840758f3100862ac202ac1f91f0611c2021cf3100be13544e5403b82d604ec016812100be191c79882f102fa0c0418580f9032a00ec02180eb156226ec4e3861d1165010e0fd8137194238c471280431c323f9c6a2805501531d046d54055844a056a021cca1026e04843a68dab1eba05640a7815b04323514707872d158100ee07c817d026e04840e8803b1c3238943a68dab02b23294238403b83a204ec0758ab11376010c66988b2805b0b440b5812100be191c79882f101f202f4627904d18c2074405483010616065482e802d00aa03ac4ce89c30fda271c4da89830086142c01d8e730b520a5a016c1d1026e048470c8e251d7e1d346d58f5d02b2053c2078411081235140918e0f113238f4706802d1b3210d2054c647017a313c826813b03a20b446308f3100be03e40908175024602a458c818d031e17ec0758e191c4203044c08993132e2554661850b0dce196c2268cf5131103060d28e15024208046d58f83081e00c420884091a8a22647078e35085a00bc060418f83a2271c4da8983008607ac737418d847a08cc00b40a98c8e02a4614417581b22a8c7ae8166824707446f18df301d6010a05ec2d10c8e0f64293817480bf017c4b28a170c8e19bc2a98a1880bf048c1688647016e017c0c783d90bae07f202fc0b702460b444d28647017a157c50b8ea1199e286402f898d1436165428680d9052e0be44e841238c8e3a8450c89a51e6226f4484812101ba330c37786f9031a285409181a18ab602da0cdc0b7031f157c50b412396d2048a0c6c18d13e619bc091c96502450636248843d09b105ee11d8d0c82f30df4777846c82ef065435440d783563bbc1d540bd82d63cc43118083017a05d41f2807101f20c042cc8c8d01ad05d6038863282e703ac1b5848b048e38dc1b48e0682e3102c221416b8c8e185a0b4ca5306f1057657f8f16828b2d844d7413b8bca297209cc49f09fd04ce3d98468825f157452041239432154c50b40c182d201d40608e3d1a8a38ec20e8776818305a403a8055020603046c18d8106361dc2052c58f011e2a4c19a408b991204e45344081811611c2005c00b0102284450284db1405020600584c31456241c51385970986127c32282630a0627940be832b014a26fa005c49f0c8a115c040851d001625ac33785530b45002e040812315e20294090812918a2340c683814d14aa127c7c181f1022a036414d812f0266267c4ed89550016245c16b85af130904ce12d82df1a9e2692097c1150c5626744da89c7001609b416b85af130502060918c5101b2127c322812115e20204094813313ae285c097825b1e62270a099cc51093e2bc40a688c512ca111a097c9ab13d231145ec4123893e314450884cb122a2bc43228c0e824324e409088a5115604bc09140a78c361a143db87150d021bdc16e85cd05ee0934053412f824222942fe8553114d048e09188a309aa2282091c55f01e602da090c9390242259405b855b114e17f478b41219142228c26a88aa823f26ac2ab89ac81ff03547a340fb8a362d02077c60112bd037e141902681a7160c57740cf898e32ba066c2e918d208cc39840bb8992080c102814a817303742648144816f02ec50080cd139e27cc4d080b9016e033c0be819513c22f6406c8c5109b627d2067c0b7019e191428140cf893e02da066c89f016e02e405d8645134203344dc825713e6127c05489e109ea1c5a066c2ed01723d0414240c381f2389a05ec62301062e9205cc0b9017721d44f940b9913e280405c89e1120a02ec4dc907f134102ee05280b6817302e450080b7093e2c144fb40b9816e3cc44dc89a1120a227c66386f1017227dc48289a10bce02dc5d889fd0aee18b405784c513e902e605b8f3114e502de00c89fe816b0b3447f40b185a23182057c08115e102a624f8262814f095c8118ad31e2a10bc0b78f8e814b17fc78b409d8186)) (q (ReplayFast.packedGroup 6 0x211c0ec80772056324a08fc64500f201cc03b811f108e3f6c6318cf31ee63d84282411f80be047a091c645029e140a08fc11f024604c44b285908263047c25186450a064094322807500e601dc0ad81511b5a08f4119823f1b6236bc6dc86411016092c42041239b0a047e3f5849f023e40942b881230c8a01cc03b813102760f647508b0b0ff20514419885101a630c40f041458986156c422413b8276216c585886b09b6220209dc6450a3a3d7c664813b1092212c26d88548277130c3fa41318276201c7af8801199204c209dc3d910022c2c098c4c31009048e24f813b0246208c322855b026104f6039807701a504c675087f8823f0b3408f813b024604c4413848b104504ee40187ff01620364628880509b6202a098c64502463a841668823104e01d403987f906fe0dac6ea81571cad048e03980771f8a1c0419180d30fe1047e03980770f8a1f043e18fc50e020c8c069405f80be1fec088c49f001503a61398f3e818304c442340bd8e021b44054c077111201e4616888480ff3f1440a405f80be01fc054888900be01fc05484d110dd02a605484cf09a22192054c0a910ad02c66178fc481531f2c409800b0c8e01d403b84a1108a02a44148fc5036e1bfc3808703037e3c7436786d10d6629a405c80d90fba02c441f886d188621aa058c07900e6212c7ec843707ee15c419c8c3f1dc502a640987cb0c8e18945ad881b05261f747718c2911a901fe02f806990b2219c26d887c80bf01fc034805f0f9901a60548b5b0592191c03c807700be26a443e881d14623b8442c80eb00d21f7c663887918aa1bb2034c07500e601dc0948fc91c162b9c6d1405f81520b243238a311dc22d6c00585710fd6132426384a100be29e4078806881531fbc05480b100ea01e403b8fc5036e1bfc38081bf1e3a1b3c3688a6914be036405e8c2d1886215441f8880817b06fc4288a79107e295c43f40a980f201dc4d4887d015221e2058c817015f135440840ad8992131c3ec407f80f201dc4448815110a01fc41780a99f8a024662a870080ff221403f87e505a221ec44480c71f2a207c2fa8129111201d403c807300ee165c0408ff510a60b5c04782c5047e36e2040c07900e601dc5aa8c21185901fe40a887b0992179c444861b00f201dc570888480d3162c242405f80f201cc03b88190f9221244218443087a03ac71c8da915ce387a02ec251006d01562258f3c80a7224455740438b1e09fa01bc1af046100be01388e51e5100b683481d480571e6412c89dc805324945e880ed1e25007625485e317e1005e238803f0101002e02f86471e6204840058017090e122c05b89650cde04ec016801d1e7225ec4d4802b1381007602f8121002e0074323848b016e19bc4d689650aa626aa00ecf3100be191c0908017091602dc337802d12ca04ec005801d04ae00a401b80dd19861b9c0178a37144a28fc30f844f124d00be02f8121002e122c05b89650c8e19bc2a98a23147224c401740378086242a017c61f07e900ae12b890d144228bc51680dd1986187c22785090ecd00a602a8f32803b017c0908017090e002c79889c1015e3cc44a2805e802f002c090805f0c8e3cc40298017059e00a41b485450056015400e85d7199e0f940178037128a03ac6228110805f26740a288c8803b00a4323800b0a8a007402f8f3106d20484017866f03ca01744ce89ad01d601fc70e405d805200bc4b2864700a6005c167802b00aa254c02f8f3101b23ed45308e91128900de029813b0052005c32382cf00560154090805f1e6200dc4df89bb1382187c0c188b2805f00a400b8647059e00ac02a80530242017c798802f006e270426789be806f00dc1498a2109b628d201bc9a7099e26a2017c0291f7218cc3238017059e00ac0058de712d500ae76d85d70c6633d47dc40299e622b1c7998017059e014c005812100be191c01480eb1bc6328406e8edb134e00ac09e8dab12d211c2015c0eb1c1e133c4d48ed117a900a632380290cde3cc44e2864700be0484029899d01ba00ac01d40299e6205ac323805f0242014c4ce80dd0056270c00b82cf190a3b6c4dd8de301d23ccc4df81fb05e202dc19d8e0300de2a6469b817d06020c2c02e8bed0cf637e4170824e802f014c090805f0c8e3cc40148ac7002e267406e812300573a844b289c5016e05e47ff40179e6205ac02f800b00a600a456381210c8e03ac00b8de301ba00ac18583071c4a00bc6d587b1012100be650807d0406268c3b58e188057378c70a8a9902823d7401b4017824203ac4c080dd002d00a6029800b0242017c3238f3101b20da400e85450e4601a401780eb1c3200a405b8ea1005500a600e872306d204840758e190a8a01a433780a9005226b2054c369024203ac00e866f03ca38742a2807f8a6e0e0471b402f9e62191c02f812100a60da4005801d0a8a1c8c03489c300fe19bc017407f9e62002c323805f0242014c1b4801d0a8a1c8c03489c3016e155c75089c480d303647508965191e02dc1be8f1f00d226ec4c18aa5138901a6075817312da36aa02ac00b03b9014e00580530dc2242a029c00b00be010e26d8914802f0fe46f1400b8c8e3db47c180d9017a3cc402f80f90242005c24580b70c8e19bc24384dd1dc615d402189ad138a28bc12b8177032a002c02987988087017c06c8121002e) (ReplayFast.packedGroup 6 0xba4164827a817b0464037852c814f162c58e40018002029a058c001099902b60008652815300047c7409f80023e2a04dcbcd14fe07ac5a54091969222a2043c087133502061ad8ecc80ff134484f4015802a1bec7b840698b0606140344079a0760f8203bc109024101d6250807080e7036400a40699fa62dd202fc3e716e1013e55d892b00fa294200fd0110ad9003654082e48003006402f87f1001a00043f4400d801a01cc03b824b01a60c8c38c82fb03021efa008c6fb200d003602787e700be1f5c00087d300f201cc03b80d30dae1b1c03440018002013c3f3805f10820034439807500f201cc432844f0d3e06043e74001802200340ac87fb0c8a007c006807500f201dc04887810e0a0204000809b098a01fa04dc00d00be01d403c8077106e21ac15a8fdf1052132c5c4884a8003003400f87fb0c8a3f3c048877f01021b4c3c087050d6a1b4402780c100be01d403b809b106e0ad4000882910960b2c1ec409b801a007c7e780910efe1b7404086c700ea01e426284b50b7215dc3d24091801a01e403b8c2d010321b426d885e80d330b43f1401f801a013c3ee84db0fb5004602780110fce013c00684d10fb9004602f800d00ea01e4039801110e621040c2869f089e2192008c4c9001a3f3c0088a5b0d6a134440985e70c5a15dc4364011801a017c2688836801b1ff4006804f00f201dc008801f0fc60244034401f80ea01e403b84c9003e296c35886ad0da23efc61682b51059007e02f807500ee208441d857702450046006801f002101a6027805f00ea01dc3ea82b50fad007e03c8077185a1e04382804f00ea01a415a801f0fa901a602f811e803f01e403b8c2d0f021c1435a807500e60ad4406812103020202008c7fb10f2127c00f400d8ff6013c06082cb013602a4034800d0fc6214443c84cb0ae24092006c61b009e01e403b8c2d0f021dfc36886b50da602b43e880018aee0044006800100ea01e4039807709960fec5a98c4d1fbe05240a3843903020d0404f80e0815b013c03a80730fb21f240c087eb010303740a140698c3602b40588577010201a43ec40b18fc6214452d898714bd01a603c807714b61ac435a86d100d102a604d805f107620cc02f804f0fae132c3fd807900e601dc61680810efe20e4369864516a610c409c409b88ae013c06082cb0ff6163c812904909720f7405485e90be21fe404d88e50b7502a625c87fb009e0304165858f204a02a443c84d510bd02a61ee87fb009e0304165858f204a01e403b8ff505ae2a6c04dc08d0b1e17ac1ad88da80ff15dc3ae404f80fe1b5c363804f015101fe027807f1012017c09e883c80ff013c03a807300ee01fc04d8129111222140588dad047e165c6dc40b180fe026c044845e8137013c04d886e815f12744e6407f809e20bc02780bd00fd026e027886309b62222027c05f01d2013c06387f100ea01dc3f787fd056a0b6c37e87150fee3cac3df40698ae616dc316404f80d202c4039807900ee3724027823d1ba5013e03c80b100e601a40788dd9015e013c04d40f180d202c4039807900ee08fc6e440b1809e02bc03480b105562532058c04f015e08fc11e82ab009e02bc034807500e636e46d8809b8c8204ec43e84cf10e5013e034807500e601dc02781f31b59013e0588c2900d204dc04d800d00e601dc02782bd1b8a06747ad860d1b7636943be8dca809f27c40928069015e02c409880ed01e23494673804f03aa0d4c02a413180f201cc03b81f31b9102c6057806900f201cc03b80b11b92144415e8dd300e601e403b8dc9047e3764320814481630f8c057cb0b00d20b4c09880ed183e2ad406c814f015e20ac2af8822815f02c405789a8829f20c40588816827720d443282db104d04c65788b370c4604ec098411f90423f14407406980d2047c0a2c14f10f9047e034808f02b20514268884a80d301a408f815b0112023c03a807708be055c0b5816d1c9608f4729416d8876215426a884882d7023c0b5843b10aa0b6c412416b80ea01dc7258213047e39342d48e5882b7355c25e415780ea01dc4198821098e1604091c6cb101d047e044845f10fa20e403a807900ee275415a87010da230b443c406980ea01e403b80690252047c41c887910fa27546168cb90569047e094808f0246047a034c15700d1056643384db10b1055e047811f028a053e43984cf10c905160408fc28277047c0948122826301d403c8077107221e443e8c2d0f021b4438287bb056a410c4ea881d025217fc12e8a4e824701d403c807300ee2d5439f8fbf024620b441d82b5110d048e03c807316aa1cfc3638fbf0b0201d403b80810ae63f8c418411f80ea01e403b883310aa214461684d10f02212c3828129056a2092074c05f00ea01e403b811f05a603a48128131043204ec724849f024504ee0748645209a0f8c07482d3204a04ec14a8c5082771914281850509463e32098c64501d24134781807900e601dc098894d1bc241046cf813b025232cc6d2847d106a216c413886510be0b6c2da859706b904ee1f18de0826304c403c807305a603a481282151b9e08fc2d48dd8826304c432280e9209a0f8c1f0845d097504c60748645209a04c409483e28263191415584b717aa220c5c140e980f201cc3118847026203a46354131908e188c0478f73026208f41f180a28263)))) (q (q (q (ReplayFast.packedGroup 6 0x49c0ab427b82ee09ec0f289d505071354113427b84f609fe0e989a909aa088a13dc01705a615e432c8259002a077c0df8371151e130419c8a9702ad011637486fd0089087e0f584d5043d09e6585815684ef005c05b855f04220062039c18500e5006600c8a3a80cf006403341478032051a0bac01902e9026e00c809a809f006402740918032024200ec019003900ae00c802a80f7006403d4273803224ca138c019123509be00c8a0684db006444b4263803223b2130c0191259096e00c88d884a300643b2424f8032376a124c0191bb9091e00c854284830064290423f80323a5a11cc0191e2508ce00c907284630064492422d80322182115c0191629089e00c8b4c844b00645f1422380322b0a110c0191679087e00c8b80843b0064584421b80322aea10bc0191771085600c8b6c842700645e1420f8032244a105c01912b5081e00c896e840b0064490420380322aa2100c019153d07fe00c8af683fb006451941f9803229220f7c019152107b600c8a9c83d700645c541e980322f3a0f2c01916c5078e00c8bf083bf006460b41dd80322cca0ecc0191695075e00c8a6283ab006457441d380322b720e8c01914b1072e00c894a8393006449f41c7803227720dec01912fd06de00c8a0e835f006454241ab803229420d1c0191331064600c892a831f00644d8418d803227b20c4c0191391061e00c89608307006449a40d3803205e4069892482f300645e84035803200d48568a3a82ef00645224029803200a20b9c20f02ad052e22b8156823f189412e85e081d30dec05b40c58b2e0f4476c85c50ad902fe06c9056817731040ab40a7923e178202ac58f0596189467381f5141a017479e86d500a901761a4805c814b12e40ab409395e2055a046c655166e22d2025c649011a16346f387090142024c025813f014a086c3f040a5811a379c2ea86948127253c046c263093a044473b407380e613ac0a5408580422522039c62b040e406c35786b31e3a1c6c13780bb05f50196611815680230044568405d86b60b62006c25d0c4a0032028cea90966393a024cd49096635ca023c2af078602da022c67514d206fc0394017808a12840058017053601142508cf50ba21852022c019008e22e4022863512f5011656d853f008a12744db81d7003222e4023cf39093a010e00c82608083006450e4017808601440238017183e003a00bc047008601441a78041001e143c81e84a11e96005c75086350669005e1a78041008e0144021800f0942005c2878cf8808301440208965054a0a42020c04300921104028800f207a33d407280d902ae10c40208ecd02ae22d456685e50aa609bc2bf85310dda3c742ac865f023e164c79285b2808301042688ebe80a301242208aa100a23ce40bb4051954201242208177009221c4021804703a22a84220834f0c46310422b806519a20174147805080cb2a840238ed680bb03a40324047869e1dbc02e906b008e11fa02ec043069e25e41204043869e0124220805d008621c425083b3054a09e439d82a505223b5c07d80c5010a02342018ecd097205ca042c2a50522061c1138737188205ca021c34f18b63ce4052804280bb0d3c2c782cf010a017423485d71db6024c0478a0d006e2e9c186409380ba24ba021c043136d02160f98c6880bb01245508441010a05dc04782cf0b1e0d3c62080bf10ee038c02e8026810b0124042834f15421104053809308c605e40b9c173117105e6167858f088212e46ab900281270d3c02484411542024a0b9c55d1169029e39b8093988205da042c04908822a84362808501922bc40bb4049869e01242c789231eba024c20981730789024e04980490b1e248c1a7822d1eba060a049c0490b1e248c046834f1e7a188c620845714d63344013891d034501261a781790c46310422b8c1f01260124810828f19a2003c07484e500cb2c6422b8c4103c612e41e68a9501b23a9405389dd04de00ac376890f1252019447c40a7935e2b5c48d89591fbd01260c4834f02f2115c620818d0b1601240538c7900623e420c6c179183e3b5a0c4c63d03a1060e78783c482f305e4049817682f340f47c184a1069e0f2a0bbc1e3117105d656180dd12c105ce1a783b30db101460288c83175505b67fe80f508b611ba0b5c149016d05662ff861082af055c0ac89e482c71d1405b415d869a0d7c47e409f8c36179c04f415b892202da0abc15702b60bc409140af895a02ba070c55f016d005600a8162815310e405b409f813e02a2006c0e1001905660ac815b803228a20acc00b093e055e5098a2b09aa2882049c09315b5053e37386e91daa1c545cc8642816b17e428a851706be02d20a4c55b0ac22902097c553025d051e5b1859716bd051616d8752817f163c04783dd068a106200ac0d9002902a6342862d0f6e02a204fc5e50c5a1bc434287b70dea17c42848c052046330c16e8a8b0ea6173405f859f01fa11e404f405f8b3617c416d805f057500062f381890001050e1698658827b22c405b413b8a8a2c3209cc239062504c6090805780ae02da019c033016d048e0ae89f88153408c21782dd04ae1c2c378866305ea0bdc82a8f15016605bc054411f8c3e1e6a024c34d0091015e02984b107520e3c02b8d3281e311641b640e98c022542060c0c112cd03860e581bc81a70d2c6f340c184ba) (ReplayFast.packedGroup 6 0x9740f98de88073083c025802f0252015422781e302ee165c0ea801913c6114c22a85c90b7e08ac16e855319d200e40c781a7038a0cfa02ac20f009600bc094811503aa006416681f305823bcc2ef825504ba007402e81770c3e1794285871d0eb61ee476c805480bb023c5c4805d19d501560f4832b042a408c10e402f841e012c31281d5003217941668093005e0b1468b82c303ce07d412a826502ee08c42858055012a1dec36887bb0c3e007438e844f03c6278c821822a80ab163c55b84fd20e217b2017c093041e075400c82cd0112292c02a8085005e00940578177013a0a24156409d841e022402582cd1496075402a8085005e00940578939012600642bc809d00da1cd414082ad05b20f44187846700a10276107808900960b3452581d500aa063c049801902ca15a423584fb15d60864782825d055a130c04f40858042038c057808480ab0b34312858f011e2adc02a84fd02ca06c407185ec812b15bc04a832a8113177c16682c703ea02740448ecc841f083c09482cd04e608dc1614273841e04a413982b9055509ce09482cd1e0a08de2ef8156841f07f4268830d012608cc09441d583aa05dc0768029059a083c2cb81f8841f063c2c681b709860f442f3861d17f61a2c3d28f1d0dba1b1c2b68edf0b8a171c0f38ed904d204540df90090589083621d81de82bb057475941d582520b340ea817302ae176c199858d005e2c04773852c83ab04a415e4037802e163c02a80ed006e112c3c240378b1e023c16981f5006e08dc77941379dae253c0b540df96021a52050c00912721924282850310e20a8418882d1014224ec84a815681432d2404bcc5f01250026004809720a604a41074009812e00241074097814215d41648091012e0a3482980df022a075409b8291031e09cc84841d5a0a604ac16482b515ea293476b409785920ad404b8af50313005c73b4097826e062402781890402062409b89390542024c63b822301d6025c6d341898122062409b829103aa04dc1488939041a024a0eac2610bce330c78e81d500fa3a4430d81ec855b07a414fc4db042d07564b981e882eb0f345a9416d83aa09aa004c2d1032a192415083751ede0022066c0a9043502460b682ad022224e406c80cd060e0a7c0488cb302ea024a14fc2ad00e105b6088893901b20ab40668307066a11c40b684f9053e0ce405480710a750a7e08880d9066a11bc2ed829e866b0ab40378111127203640668307067611ac27c8175012632cc29d80a9066a0ce619c821a867705d40a5433981ba082a19acc3d1ced0026004863a860f04445d7819505a204fc0b08cb30121033632480d9019a0c1c19a8111127206540ba4335829611bc05282b5080a4232195c59703d103363248505022224e4150814f02220364237814b02ea0b440668ba702c105d6195817486430c8473382f91aa90c8618282fb1aa50ab608880d91bbe1274156818f127205d406e832103790cae26d831c8647165c0bb4321a0ae136c0a5431d83a603740de415d89663942019c3551dde0d341af831300de035c23080d50bc2239401940d58ad60c1430c403386aa0c4c03781a11dde057406a82ef123200ca06ac355062601bc06b85d908c2119c1ac835f0c8e0b447728c1501aa04d484780a486370d341aa8b02862b17f468c824320390c4e0a7803b0bfa3c5c18a814f007617f478b844a85770384190414f829e0d5c1af8e76829f053c1ac8355088d053e70b80190bca0c74218833901c2005c0a781b703f2068c30d8ced0656083a0a7c01901c20eb401d831d068e0ee411882bb0e26012c07d801d031e038400b81b703f2063404f818905ba053c261831b19850aee01d801901c20eb41dc83bb12720aec5c780fb06260c8a15dc46501ce032415d832d83f2136c020432b8f3e003a18ec31d062a39da191c2a1082d0c761aa902c807700ec18e8443063f0d6434c431d80760c5218dc0d9062f052c2354315802e112201dc31707720d5401d83151356154c4d643159dae03cc2f483151e9a0364088864506360c743738cc2863b044476a8a3d1eca27a218dcb850cba306218acf4d01b204442a9831480770c5c1aa8ed701e617fc01d431782d6044478b8f4d0bd217fc06c8317063100ee01d89c4863306844e2431783420c564d689eb14860c5466141238222048a18ac2dd029d0c4e01080fb01ed0c3e75a8d65020e3ff4714423384660c360ef84cf03c50c2e0a580a4816f0d9405b430986ce02da182c38f016d0c0e1c580b685ff0e5405b42fd873a02da17dc3a9016d0be61cb80b685eb0e8405b42f3872602da176c39b016d0ba61c480b685cf0e8c05b42e5887a02da171c387016d0b861b580b685bf120c05b42d9894e0f8a09ac4a70269055e25d8156857b12f40ab42bb897e055a15bc3dd02ad04ae0958156825304a40ab42b58c46055a02ac01700a90abe2618726855b012c4ab40f1869a03c2155c2cb0e6903be077806a8553136c111411f8a26180408f429f802e02dc2af908700310a7621d821a852b131c0fe42938db631cc62e42918292083c26581b68293005c05b8bad002e02dc8078148851f005c070428b93c6287c16e89bc85130cec05b41b3957a02da06bc0d7016d00b60d9802c83ab096412b81d481d333e407442859352353c4ea409f8312063404f81f8824f)) (q (ReplayFast.packedGroup 6 0x52c73b80c3012e275405f80d2812f030c0fe80b703f200642f2809705a602140c740979cee052c82b8009001a025a069c0c303f200642f2861b0c5a1bc4004800d029639dc4ea90570aa601ac04b8e77029633341a3849d168a002400682b516ca063c3c6816c8187002400681f9050602dc0fc861b05b624e405b80190bca1e1a059c655061502c612581808117078c16d822680730024006824f052200642f2868500721edc069808b03ca02b626d82268073002401c89e2808b0a940b1401180120044022821f13c501160508035001e0044022827b00310116008801918ca02842f280450012003c169821f04b606540fc811d010901666198d4f05b609ba022c019042e16140048011032a028400782d318ca00642f289e303c6085c11284c7010900460fc8195001e00240508c6506c600640618939022600440228143205e1bd44f1811b09b60b840ff817300d62a1c0c34011801e02840618939085606540048c6500b20064008818d05b602b2008c4e905a6179400489e3042e161404284c3012604547d78011016605fc058411385a61794004814b09b6278c0a1857f042e130c04240c3832a002400b80c30296136c0bb89e3042e0b6c15740c398ca065482b80d914d21ba438a86ef0cc233341a38939093a005c1b18009029e3424280805b02fa29ec089847313c501ee004854905de0024151807b018506560508035038d061e15a86010f1a17841a482b7066d02de004818c80833f8408a804109b6024a056c18100b20c2405b84db09c2024c08a8fe1126e353c0e081c5016602b20c0c01101b7136c03240a18012003c006824f03120a4400c85e504b61e9476a80a1031e034c0e380190bca093c31686e303f1022e31687050d023c74045875281a700240068187037a07242f982db03c10286004800d04b60a4412781cb0442063c025c25900961e62048c18116f5012e06e8938803f0b940e1400f801e002619682b5008600246f38e77065a010c00f80090096052c24e9057168a024c09580e68013010c00f832d0011007e0c7817701a60cb40a582b50086024400f80db05220b440ca80a119a202bc0e781dc81b715dc06d40d3808602440c7804b01a60a4406d41cd89b607b20d1c4470a0905d626d81d2826f053404940c193aa131c0ec40558522030402a823303d60c2c03e8174823b0a540db40f18176052c15a860103aa025a060c1e9042e1354109401f803e030409b873d03e5007e76b80c1026e05ac1aa80170b1a0b3c11980bb003e076c4ba401f9dae03040b58355029602ec00b817908f605dc54481bf039a007c08e8156803f0364035850d1dae063c07883cd003d03a610681e881833b5c0b583550182127461d8ae308b23e0c07440c180d6068c76b816b06aa11ec2d0801703de14ac29785db0bba173c2fc863908de07d4119809704fa0304150884e83f7116423441f5a08207ce119830a83df01ac0bb850d047e25e47a281bf02d6005c1308ed706aa08cc15a814b017641a465b80d9202a180c634818f036e2b7c14b84c713a907ae0f784d5035d078662e817681b730cc0e340c580d611ec64d408585b6186c31681450de21c14364405d84ba165c30d862d0d0a1a0c658870b00ba1edc36884311eee06fc2ce817d200201aa014c0850052093c06240ad81b602b20eec9411ced075659f80a6805f315c267802e83870b7c63f41b988c605340ae80a481ef014417e88c08043008466880f68363286426d8fb0834b0be41828d668307038459a4055840e13540c3402f82963cb2006c1f9001a00640bb8231047e060c12e85970a1617940178291059607ec153818f0d061e9434286811a0211443688ed50e2a3c740f382931bd217042f982d704d2278c116864f05ee0694213824d00a9060e0068231030500360c781b1005e179c30d8291059605dc0dc81830d0a1e9412e800d0f6e1b1c2ce806a837315dc0bb41b1831e05dc2bb823f005e06f40f582910bce31340c186d104ba003403581e103ce37a416b8753030224e20c1c02f031e0a440c1823f03720c7449c4183831e00bc14885e70c361a0478e87a50d8e1a143db8183059605dc0d88cc5127106e674881dc83070a440de81830002072a0d8c5c704aa170412b829303b906a669a82f91c09069e7158eb7020e3ee46b3416f896635fa013c1b9004d05967558d6706063ab2062c5e7186618b40eb89d504421c2c5eb40b5865229f204fc29d1351027611189e3035e092c327408f9e5e055a00dc035003606fc29485dd0169006e04785830c4a006c2448084803709e404e801b09860ab204ec2110069006e13c861f011e0b3400d81d303d6179c623862d03ba097402e401b84f2006c2f382a880bb092c38586df0139006e687864b04f2187c04782cd0c5a1b7c00d80d915be080c64a8ec905ae31c402e401b9a1e09e430f87a50d8e3c8c01a802f059a006c60a811502ee0314156401b80360d7c53784710a5a13ec8184035806a021202ec20105ba080a01ac05d006a00bc2c8409d95e63b2202ec6250912017204ac1c3055100d631a802f0069023e01781a28113136c0d74085805e031a02ec02f001d01560b78686805f00bc0bb403989b607aa017c02f025200e422781d5003204542f281a904ee06da01cc03905ae00bc09481e3055e09dc10b40398072) (ReplayFast.packedGroup 6 0x3b8c00584a10222110c02082d10802103c1858e450e3e04d2020c001006a002c25080710c1600cc08880410086151c22580d5014e176c2a68243202d010e00080410222010c01a830100161284038860b19ba00cc32386550146012402283791b1a30a453640498002002c01a860b006612840a6846f197e176c2ef8ba702f642ba022c04500920b9c025c16f1a99012676084b31ca9011617d82ed009101060208043806604dc05d40418002044400584a1034206c201ac0010c8e0b441888001008200cc32386110ba211bc00584a11f7200d409b40418002002c01986470c2217442378d3b05a2263c250811108861004188830b029a014417388c0806b000425081630caa053407b81b880670004168803318c2002c2508071062625dc06a40338002002c233846105a2128408886470c62337401a860b006601042c6851307b23f7418a9089018e17840da806304cd0106000800b094204440c140338002002c01a860b0066000400584a10d3100ce29180328073006c6b140358002002c2508cdf1dde0444038803502e2006e0d2801a806b358c18981a48057000418d8cee805338bc23a8eb880430e04197873d0149006600c88e911ed006626d8018803b11dc50c401b85f63ab200cc4d111c1004600089650885003e7dc80d6801b000430785fd01ad002678b8001829200040fc818f0012003430d81790032088400782910096072a007c1f9001e010c004801913c6085426d8001129e02a4008401982ee00040fc818f001e163400c829105a6006c16d8259056200740f382170452130c032401d83f217cc16d817718ba1edc37e80db0565006e000800f0086253c00481f9001a089c0ec80a909b600460a5801108d611a45a280e3069a2ce406f4019808605e40078001129e07e40c785e70012003430d858d0d0a1edc00c8227028e136c2f98241056a0684077401983f200040bc818f0bce186c34287b7001e163416d8aed0a9e0312008c14b1272003c00082b51dca253c169858d00121b5427d81730616024c53786551966300400881db02320112008c46700da014a000c0b7001e00440a5801d15c600a4054801b05220064007801d04c2008430d801102962b8c01480cd0416012c00081d900560872014c0210c36006400d82910052262c10d85e71962190464a40298072008430d8019001e0074130801102962b8c00d8291005201f401a804e8073008430d801b052208140c885e7064632c2014c0210c360064007801d04c200440a58ae300360a4401481ab006b012c00081d703a200ae08f816a8053008430d8019001e0074130801102962b8c00d8099052200e42238c6c80430064130801b0522074c0f681bd0bce08fc01c401d80360a4400c80110296003c130801d013e091c074826d0bce186c1aa862d08d21c2c03082631eed007613f8019047e098400d82910bce1a0c3678055003607b40ef80690379006e008801b001e0024010812714de007431c815502a214b41aa89391966016401a401d8022008408a801904f2063c13080090056010406c8939003a00a2020c0bb001e423c185402b8042004415a802b0c76010427d814d062d0106008814b0032003c010812714de2b8c015801b00b214b402084aa80b302f400740418036003c0088021024e29bc2968467196624e400482a503e100ae008814b004209e431a802b08d20c5c441814f0a0d00ae01080110032003c015814d06162c341f0402b80220064004802104f2063c12782610082059c06c846700b2092412981b700563a4c1f98dcc80b300241524041996624e400c80091c82054c01ac2a516910086008809280373d1400d401d80b2030200dc00f0022007405d852500350076008814b20d206fc00c800f04c20ad400480d901c6006c65b852515922bfc1249015047e055c7498e8f0252054c04d82711b9a0fcc56f401b803606fc0fc81c70082063a00cc00f0422004400c800f0b160d640a5813b003a10647c8812b1fa1007600780110296007461e4019856a003c1ac814b187a002416a83d9003233ac00ec03101250066004864a802308e400885e700410046008801d055100460a480190022187c0f484c30c5a1c2c7bb817d006a006c0de8039812224e201ac63504662fe40d1401d82920064008801d0c3e0c8c00780011962136c10b822b015210ec0bb822500ba18e482d402182ea088a00cc1cd035d00460fc8011015a187c00482db09b60272008c0890522130c007801104220762008c4c30522003c1548041037e18140588216801f07e400784db0022028401a8231001e07e40c48019042e06bc1138223098602541b84011831e0044118800f0072002400681f9016e003c26d808a80230b4c004800d031e003c0fc818900220076261829e802308c400780b703f200642f280850159003e0c4825b001e0024006814b03f239dc0088097052212b403d805f004202bc4e681770b2e0074033806b048a0a94758406b83f202dc16d8939002200240ce8e61031607f2033c377075e03c200ec1f9016e0b6c0048939003a0bbc15180f916e2389c0c58066804307e405b82db0012052c00682b519a2008417782a304a2389a02fc06b03f202dc004800d012e0a44169807b00be063a03dc14b1cee0a440c482b500320304057807b19a204ba04bc009001a))) (q (q (ReplayFast.packedGroup 6 0x1603e8013000a11cc007802901420072002c02900f6001400a80950b42001c74d4029800a017200ec0170075001603a80f900b2001403182cb013e048411e805f00c2105c0a6806d1e0a174c0264005800a01ec2d0400580f60274022800500f6007400a800700520262050c07b0eda028200ece2719563a7c00e8ea280b301642e8813300f6028470881f7001d02861fe8058801f01f4007404580f601d411a823b035a011204fc1f1024101d60348058807701d42d88e948037112c00d400f80e201ec06b801306fe00ec0074091827a110c00d401380f6004a03ac4490035004e0098dec808b22bc03a4035812a1354005401380b201a42d08eb90a6614d475780050c4e0e02007c00f1ac60bd4753400f85c60bfc6b0400d80360244006800f00e6004c01b8fb908ce118c0158655014a006c0098055006e3ee430c809108ce00ac3b4825d01963ee40158655026a0112015c03500550036029800c805735d417c8ebc801b004c01b806d1f720032007c0370026006c011800f0c6a00ac0c14013806e3e0c0098037013e3ff46a1409f80ca004c6c18041013e01846aa409f88ea13bc50a409d87021db40fd400b80163c9204dc00b05750266005828a812f002c1a8409580162afa048c00b15fd02360058ace8117002c7b5400199220002044c00b117d021e0058894810b002c4464083a172000203fc66f000101f6785800080f73bec00040758c2e0002039c60f000101b6322800080d7182400040698bfe0002033c5fd00010196250800080c7002c17740618016067202fc00b032d0176005825280b7002c4f340598c2a0002026c6130001008e30680008027000401b8023094200042ff80f30026016c1e583c9009a1194192805911fa1784641909a80b3002c090888b1e1a067c73481071c250156005829a8097002c4454037800200dc25083171e9a00f450a84d100a900f626d803c806f00dc7fd8e0503520bcc1748e090c9a380201bce0105ce01c469a402f92ca0002011c00b004500b600589e280470a6c00dc121005a00bc00d853b034e008c32a846702c9008e000802f003600b429d81a7093e002c01b8e5d005e006c016853b034e06e40cf401b805a359c01780f500460de400d4037805e00b46b3810f02122d6475b8dfb08ce058c32a8cb302ba024a017c001005a359c0178e5d021e00da017c0010016012c0168d6719663ff46fd810d1d6e128c0cf8001001600b46b38dfb021a3adc251802f09ae0562025c001005a359c7158107006f128475b402d805a397401b8eb7020a042c7158ffd1bf500de03a8000805b000401b80710096128c016404b801600047c18f5d033e22dc0ac40378002002c7c1811700e237ec71581011d6e128c0ce402f801600dc72e802f033900de02d810916b20da46fd402f8002127c016c0011d6e231c0168dfb06d238ac0838f831acd00b608681011ace045c715401f8c6a052c15a802d037608bc0188156802b002c4f78041146a26cc00a801f122a00dc01780c701b2277c090818b010e082201bc0c7163100be0058015133627bc4d985e7008228d402a831701761204090818b005e28441478359147900be263858919b1007e00580151336287c4d989ef008228d409084c901ba01cc02585c30dde09aa00ac00b0ef2291c50f89ef1366179c0208a350aee005448a84c9030a00bc00f8017142100560058001006e277c3bc8a1f13de26cc2f38041146a015415a814b0242062c24386f31166272c50885ff002a03b40164055943e010401ec4cf146900de0058a470aee1de450f89ef1366179c0208a35006e28440178915007a133c049403d899e04a2017c0cf0df20614267802f007a024a01bc00b143e26cc2f38041146a27bc00b803705be0b9477b891480a7127c000405186260032025c6b30172133c032404380de3ee405d40418246000201ec0d9184d000e00182e91b6900e601c8305009500e66bc84b31a95009626d84d112b9002e01e8313000200e414c80f90002009408881990002010401e800b094201bc2338111008604c4070808c80870c6c0004041800200e414c800b01f2128401e8eef00de119c0128111008201440cc813080830004005803d09420c7a01cc03d06260004005803d094201bc000803d0016128466f81a51dde00e201ec00100161284088803d1f72046423785db0a56060a01ec00119ba009400584a1007a010c02981690081014e0008111004a0662028c001001612840888442809f0114185404980a60062021c00100161284088844a808300cc024803585ce0ba46bd403385f60bb41828d70804b000402180410016128401a80710c16337407c80330222191c012804905f60c146b88d3f009e30a40d0862900a20c640758a1880a30004019800b0942337416880f9006a01c40208043004a012417d8d511a7e0444323860b060a35c40278c290c5203f469880e301ca014409c905880a30004323879c809335d47198e6502060482012c0010016128401982d1006a01c402180490082182c66e80f90222191c17882e705d20bb46a18d7b0caa013c0d08051004a0cc43ce8d5b0616011407f82bf1ada357413a807f0325014600084a106f1013e57280498aca0bb430c40438002002c25080710066044432380ab0086020c2b2837905d215aa021c0010c8e) (ReplayFast.packedGroup 5 0x2c0288468802f01940104015809a01ca007c30b0e7a003c03283c7068e01e41e4400f88960c2c39e800f006a00cc19080d708ce001c04b82e1002a00dc03b8d7a802b035c185873d006a0c840078087012632cc019846700ae022444780970b36001c170801d028218a42038a748023068404b400f84f20002001c5d10012018400585d100e6118c0328009002a000c0b48011001e004a001c0030ba2002c03980650106177c00086250ed200ca00ac00302961744004800b00e6118c0328001059a30a4055808b009202a40154003801617440398065027e118c3d58ed10106052c00481690006009400a40018016004c034800100ca01ca000c01300d20004004801e80233b74008400f80d200240388313001b026c0d94001802600040068069001228d402d8093022a01a400489d505b60a1406c80268003004c00080350166002c03480730086003c233803b012500060068001002d007e0068017807a2852006c023001a13a401e84d1003200b45a78ac517ca258a006c01f004201c42748023005e005c06c8467001a013c21d8031082a00aa00bc017197e0de200bc02100e200cc2338017064200bc2748023005200e401dccb3026100e601c8109003100be01080710046005c27486550066119c0178cb300ae0062017c32708c2119c0af8407011d008e01080170086008c049830b1966195401984670261008e04984e9004e0324011812c804f0c2c62580ba80470c2c04982b509d2002c0aa82eb08850086009800b00d201ca00fc4e90895005e27480608017004c00580170046233c0cd8015003e002c00b8023152601c4238846b0102176c02280532161007e26d814b0016005c0118a93168a23f423480710c5e014c049830b01923e1c7d280d68037012c190400b8036005401786370c5e01b4029802309aa136c0a5831701260c2c2348b45196603241938b8d11fa3e9400f802100ba002c01d401b802a04840368a15005a186c023857f0bca18dc317806d00a618d4011818b1406131c45981450036056c26889d104be09e4049814b016a04ac5a28026808f00bc02a8a16805f18bc0368635004600bc7dd8bc100220de406b80fb1796011a02ac01500da1354516402b80562e6a002c2870009014e03580048047008c002404d80d2004a022c31301ad00ee57e8ab31dfd00d6020806080670f14007402b89a22eea014c037003b0c1417d8d328037186c01a84d5212e00b2009c0550009003e019802a800f00b4046808514c900160028065000e004c048900f000e003c0708a2c801f003c0328004802700140328007001e0684517400f800e0b9400d400780a6)) (q (ReplayFast.packedGroup 3 0x2c002806700e601fc0048467000240a401f800f0016001403f80070a8a0de2000c00b000a01fc7dc800b000a019c039807f000e05a423380010c7233bc00480350019000600090b500160014033807300fe001c233800901ce00fc0b4800f889600ca003c03500020b34007816101c6001c000400f80020494003c00704ba004a003c00b000a019c0398001059a00d40018625014e119c73d8fa4800b0104005800500ca0052002c071002e0dfc00e8017001e00d4000801100660c842338019007a015c003800501a232cc64c4011802e000400580ab003a00d400f8467002206ca00fc003062611ba00ec0170006) (ReplayFast.packedGroup 1 0x60004002800b00fe11bc037800f000a019c005800d000e002403f80350035003e001800108de0014005807f1ff5003600f8001800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28207 : (runProg 6 (evenMask 217) (s28207,get4 s28207 0) p28207).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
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
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h20 h28 h30 h47 h52 h56 h64 h76 h84 h87 h90 h106 h107 h110 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s28207 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4211,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1082,(R (R (R Z5137 u20 20) u84 84) u127 127),Z1082,Z1082⟩,⟨Z1953,(R Z5828 u117 117),Z1953,Z1953⟩,⟨(R u121 Z3059 121),Z7147,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z269,(R Z4691 u127 127),Z269,Z269⟩,⟨Z1368,(R Z5277 u107 107),Z1368,Z1368⟩,⟨Z2242,Z6144,Z2242,Z2242⟩,⟨Z3384,(R Z7588 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z550,(R (R Z4903 u76 76) u127 127),Z550,Z550⟩,⟨Z1638,(R Z5453 u127 127),Z1638,Z1638⟩,⟨(R (R Z2502 u110 110) u111 111),Z6516,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,Z3594⟩,⟨⟨Z770,(R (R (R Z5057 u20 20) u84 84) u90 90),Z770,Z770⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z5636,(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6870,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4371,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1118,(R (R Z5165 u20 20) u84 84),Z1118,Z1118⟩,⟨(R u47 (R u7 Z1986 7) 47),(R (R Z5865 u117 117) u127 127),(R u47 (R u7 Z1986 7) 47),(R u47 (R u7 Z1986 7) 47)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7234,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5328 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u106 Z2282 106),Z6220,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3441,(R Z7735 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z623,Z4935,Z623,Z623⟩,⟨(R u1 Z1677 1),Z5488,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2585,Z6660,Z2585,Z2585⟩,Z3632⟩,⟨⟨Z811,(R (R (R Z5076 u20 20) u84 84) u90 90),Z811,Z811⟩,⟨Z1833,(R Z5689 u117 117),Z1833,Z1833⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),Z6900,(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4467 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R (R Z5185 u20 20) u84 84),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2067,Z5980,Z2067,Z2067⟩,⟨(R u47 Z3231 47),Z7299,(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4832 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1495,(R (R Z5384 u90 90) u107 107),Z1495,Z1495⟩,⟨(R u62 Z2351 62),Z6316,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3491,Z7803,Z3491,Z3491⟩⟩,⟨⟨Z663,Z4979,Z663,Z663⟩,⟨(R Z1736 u42 42),Z5521,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2656,Z6757,Z2656,Z2656⟩,Z3675⟩,⟨⟨Z873,(R (R Z5095 u20 20) u84 84),Z873,Z873⟩,⟨(R Z1865 u116 116),Z5732,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u57 Z2941 57),(R Z6949 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z3983 u76 76)⟩⟩,⟨⟨⟨Z163,(R Z4613 u107 107),Z163,Z163⟩,⟨(R u121 Z1277 121),(R Z5231 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u106 Z2164 106),Z6052,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3337,Z7454,Z3337,Z3337⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4869 u76 76) u107 107),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1574 u23 23),Z5420,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u47 Z2420 47),Z6424,(R u47 Z2420 47),(R u47 Z2420 47)⟩,Z3545⟩,⟨⟨(R Z701 u110 110),(R Z5027 u107 107),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1761,(R (R Z5583 u117 117) u127 127),Z1761,Z1761⟩,⟨(R u56 (R u52 Z2683 52) 56),(R Z6840 u28 28),(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩,Z3746⟩,⟨⟨(R Z943 u23 23),(R (R Z5115 u20 20) u84 84),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R Z5798 u107 107) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R (R u121 Z2964 121) u122 122),Z7048,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4247,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1095,(R (R Z5142 u20 20) u84 84),Z1095,Z1095⟩,⟨Z1960,(R Z5837 u127 127),Z1960,Z1960⟩,⟨Z3104,Z7163,Z3104,Z3104⟩⟩,⟨⟨Z290,(R Z4731 u127 127),Z290,Z290⟩,⟨Z1375,Z5285,Z1375,Z1375⟩,⟨Z2250,Z6172,Z2250,Z2250⟩,⟨Z3412,(R Z7592 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z557,(R (R (R Z4912 u20 20) u84 84) u107 107),Z557,Z557⟩,⟨Z1646,Z5462,Z1646,Z1646⟩,⟨(R u57 Z2509 57),(R Z6568 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3608⟩,⟨⟨Z776,(R (R Z5061 u20 20) u84 84),Z776,Z776⟩,⟨(R u52 Z1821 52),(R Z5648 u117 117),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u62 Z2792 62),Z6886,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3832⟩⟩,⟨⟨⟨Z35,Z4391,Z35,Z35⟩,⟨Z1124,(R (R Z5170 u20 20) u84 84),Z1124,Z1124⟩,⟨(R u7 Z1993 7),Z5878,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z3182 62),(R Z7251 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1458,(R Z5350 u90 90),Z1458,Z1458⟩,⟨(R u47 Z2296 47),Z6244,(R u47 Z2296 47),(R u47 Z2296 47)⟩,⟨Z3447,(R Z7742 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z635,(R Z4946 u90 90),Z635,Z635⟩,⟨(R u65 Z1694 65),(R Z5495 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2608 u116 116) u122 122),Z6731,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3642⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u52 Z1837 52),(R Z5698 u117 117),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u56 (R u52 Z2885 52) 56),Z6912,(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4519 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1182,(R (R (R Z5192 u20 20) u84 84) u127 127),Z1182,Z1182⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5996,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u126 Z3306 126),Z7337,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4840 u76 76) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1530 126),(R Z5391 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2364 62),Z6352,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3503⟩,⟨⟨(R Z677 u30 30),Z4986,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u106 Z1743 106),Z5535,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2661 u116 116),Z6771,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3690⟩,⟨⟨(R Z887 u20 20),(R (R Z5100 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1869 u116 116),Z5741,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u57 Z2947 57),Z6976,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4007 u76 76)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),Z4625,(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5243 u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6076,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3352,Z7479,Z3352,Z3352⟩⟩,⟨⟨Z500,(R (R (R Z4875 u76 76) u107 107) u127 127),Z500,Z500⟩,⟨Z1580,Z5429,Z1580,Z1580⟩,⟨Z2454,Z6452,Z2454,Z2454⟩,Z3564⟩,⟨⟨(R u7 Z707 7),(R Z5035 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1771,Z5600,Z1771,Z1771⟩,⟨Z2735,(R Z6844 u28 28),Z2735,Z2735⟩,Z3756⟩,⟨⟨Z1030,(R (R Z5121 u20 20) u84 84),Z1030,Z1030⟩,⟨Z1924,(R (R Z5806 u107 107) u127 127),Z1924,Z1924⟩,⟨Z3018,(R Z7072 u28 28),Z3018,Z3018⟩,(R (R Z4123 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4279 u90 90) u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1102 u30 30),(R (R (R Z5147 u20 20) u84 84) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1969,(R Z5846 u127 127),Z1969,Z1969⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7192 u28 28),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z4745 u76 76),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1390,Z5296,Z1390,Z1390⟩,⟨Z2260,Z6184,Z2260,Z2260⟩,⟨Z3422,(R Z7646 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4916 u20 20) u84 84),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1655,(R Z5475 u107 107),Z1655,Z1655⟩,⟨(R u57 Z2525 57),Z6584,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3613⟩,⟨⟨Z782,(R (R Z5066 u20 20) u84 84),Z782,Z782⟩,⟨Z1825,(R Z5659 u117 117),Z1825,Z1825⟩,⟨(R (R Z2821 u117 117) u120 120),Z6890,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z3841⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4419 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1128,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1128,Z1128⟩,⟨Z2030,Z5950,Z2030,Z2030⟩,⟨(R u126 Z3197 126),Z7261,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1469 u30 30),(R Z5356 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u47 Z2308 47),Z6264,(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨Z3455,(R Z7753 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z4959,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u65 Z1701 65),(R Z5504 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,Z6740,Z2613,Z2613⟩,Z3649⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1848,(R (R Z5704 u117 117) u127 127),Z1848,Z1848⟩,⟨(R u56 (R u52 Z2897 52) 56),Z6923,(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩,Z3879⟩⟩,⟨⟨⟨Z87,(R Z4539 u117 117),Z87,Z87⟩,⟨(R u87 Z1210 87),(R Z5206 u90 90),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R u57 Z2097 57),Z6012,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3319,(R Z7357 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4848 u76 76) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1542 126),(R Z5401 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u47 Z2404 47),Z6380,(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3519⟩,⟨⟨Z681,Z4994,Z681,Z681⟩,⟨Z1750,Z5559,Z1750,Z1750⟩,⟨Z2665,Z6785,Z2665,Z2665⟩,Z3725⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5106 u20 20) u84 84) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1879,(R Z5789 u107 107),Z1879,Z1879⟩,⟨(R u121 Z2956 121),(R Z6995 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4051 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R Z4645 u127 127),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1341,(R Z5249 u107 107),Z1341,Z1341⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6100,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3359,(R Z7512 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z519,(R Z4883 u76 76),Z519,Z519⟩,⟨Z1606,Z5435,Z1606,Z1606⟩,⟨(R u47 Z2463 47),Z6468,(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3570⟩,⟨⟨(R u7 Z716 7),(R Z5041 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1788,(R Z5618 u107 107),Z1788,Z1788⟩,⟨Z2743,Z6856,Z2743,Z2743⟩,Z3776⟩,⟨⟨(R Z1049 u23 23),(R (R Z5127 u20 20) u84 84),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z1937,(R (R Z5816 u107 107) u127 127),Z1937,Z1937⟩,⟨(R u57 Z3029 57),Z7078,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4139 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4327,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1112,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1112,Z1112⟩,⟨(R Z1975 u110 110),(R Z5856 u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3124,Z7211,Z3124,Z3124⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z4753 u20 20) u76 76) u84 84),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1427,(R Z5308 u117 117),Z1427,Z1427⟩,⟨(R Z2266 u42 42),Z6200,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3428,(R Z7693 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z609,Z4925,Z609,Z609⟩,⟨(R u1 Z1663 1),Z5481,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),Z6632,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3617⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),(R (R Z5071 u20 20) u84 84),(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨Z1829,(R Z5678 u107 107),Z1829,Z1829⟩,⟨(R u56 Z2828 56),Z6894,(R u56 Z2828 56),(R u56 Z2828 56)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4443,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u56 Z2042 56),Z5964,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3208 126),Z7278,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z387,(R Z4807 u76 76),Z387,Z387⟩,⟨Z1484,(R Z5367 u90 90),Z1484,Z1484⟩,⟨(R (R Z2342 u110 110) u111 111),Z6280,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3470,(R Z7765 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z653,Z4968,Z653,Z653⟩,⟨Z1712,Z5513,Z1712,Z1712⟩,⟨Z2629,Z6749,Z2629,Z2629⟩,Z3665⟩,⟨⟨(R u65 Z854 65),(R (R Z5090 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1855,(R Z5723 u107 107),Z1855,Z1855⟩,⟨(R u57 Z2936 57),Z6931,(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4595 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1242 57),Z5220,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6036,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3326,Z7391,Z3326,Z3326⟩⟩,⟨⟨Z440,(R Z4853 u76 76),Z440,Z440⟩,⟨Z1554,(R (R Z5407 u90 90) u127 127),Z1554,Z1554⟩,⟨(R u47 Z2412 47),Z6408,(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3528⟩,⟨⟨Z689,Z5006,Z689,Z689⟩,⟨(R u106 Z1755 106),(R Z5573 u117 117),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u56 (R u52 Z2671 52) 56),(R Z6808 u28 28),(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩,Z3733⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5110 u20 20) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1895,(R Z5794 u107 107),Z1895,Z1895⟩,⟨(R u121 Z2960 121),Z7026,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4079⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4659 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1360,(R Z5257 u127 127),Z1360,Z1360⟩,⟨(R u47 Z2202 47),Z6120,(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨Z3376,(R Z7527 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R Z4890 u76 76) u117 117),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5443,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2498,Z6492,Z2498,Z2498⟩,Z3579⟩,⟨⟨(R u47 (R u7 Z723 7) 47),(R Z5050 u127 127),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),Z5630,(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨(R u62 Z2777 62),Z6863,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3803⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R (R Z5132 u20 20) u84 84),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1948,Z5821,Z1948,Z1948⟩,⟨(R u57 Z3033 57),Z7124,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4171 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4219 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1088,(R (R (R Z5139 u20 20) u84 84) u107 107),Z1088,Z1088⟩,⟨Z1954,(R Z5831 u127 127),Z1954,Z1954⟩,⟨(R (R Z3069 u107 107) u127 127),Z7148,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z270,(R Z4707 u127 127),Z270,Z270⟩,⟨Z1369,(R Z5278 u107 107),Z1369,Z1369⟩,⟨Z2247,Z6148,Z2247,Z2247⟩,⟨Z3385,(R Z7589 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z551,(R (R Z4908 u20 20) u84 84),Z551,Z551⟩,⟨Z1640,Z5457,Z1640,Z1640⟩,⟨(R (R Z2503 u110 110) u111 111),Z6532,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,Z3595⟩,⟨⟨Z771,(R (R Z5058 u20 20) u84 84),Z771,Z771⟩,⟨Z1818,(R Z5637 u127 127),Z1818,Z1818⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6874,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4375,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1119,(R (R Z5166 u20 20) u84 84),Z1119,Z1119⟩,⟨(R u7 Z1987 7),(R Z5868 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7241,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R (R Z4761 u20 20) u76 76) u84 84),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5338 u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2285,Z6232,Z2285,Z2285⟩,⟨Z3443,(R Z7737 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z625,(R Z4940 u90 90),Z625,Z625⟩,⟨(R u1 Z1678 1),Z5489,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2592,Z6672,Z2592,Z2592⟩,Z3633⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u52 Z1834 52),Z5691,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u56 (R u52 Z2879 52) 56),Z6901,(R u56 (R u52 Z2879 52) 56),(R u56 (R u52 Z2879 52) 56)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4471,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R (R (R Z5186 u20 20) u84 84) u127 127),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R (R Z2077 u103 103) u120 120),Z5984,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z3233 u64 64),Z7300,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4833 u76 76),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1496,(R (R Z5388 u90 90) u107 107),Z1496,Z1496⟩,⟨(R u62 Z2356 62),Z6328,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3498,Z7808,Z3498,Z3498⟩⟩,⟨⟨(R Z673 u30 30),(R Z4982 u107 107),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1738 u42 42),Z5525,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2658,Z6759,Z2658,Z2658⟩,Z3677⟩,⟨⟨Z882,(R (R Z5096 u20 20) u84 84),Z882,Z882⟩,⟨Z1866,Z5736,Z1866,Z1866⟩,⟨(R u57 Z2944 57),(R Z6961 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z3995 u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4615 u107 107),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u121 Z1279 121),Z5233,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2166 106),Z6056,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3339,Z7461,Z3339,Z3339⟩⟩,⟨⟨(R u106 Z473 106),(R (R Z4870 u76 76) u107 107),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R Z1577 u23 23),Z5423,(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R u47 Z2423 47),Z6428,(R u47 Z2423 47),(R u47 Z2423 47)⟩,Z3546⟩,⟨⟨(R Z702 u110 110),(R (R Z5028 u107 107) u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1765,(R Z5586 u127 127),Z1765,Z1765⟩,⟨Z2723,(R Z6841 u28 28),Z2723,Z2723⟩,Z3750⟩,⟨⟨Z958,(R (R (R Z5118 u20 20) u84 84) u107 107),Z958,Z958⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R Z5800 u107 107),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7049,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4251 u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1098 u30 30),(R (R Z5143 u20 20) u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1962,(R Z5839 u117 117),Z1962,Z1962⟩,⟨Z3107,Z7176,Z3107,Z3107⟩⟩,⟨⟨Z291,(R (R (R Z4733 u20 20) u76 76) u84 84),Z291,Z291⟩,⟨Z1386,Z5287,Z1386,Z1386⟩,⟨Z2251,Z6175,Z2251,Z2251⟩,⟨Z3413,(R Z7593 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z559,(R (R Z4913 u20 20) u84 84),Z559,Z559⟩,⟨Z1649,(R Z5463 u127 127),Z1649,Z1649⟩,⟨(R u57 Z2512 57),Z6572,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3609⟩,⟨⟨Z777,(R (R Z5062 u20 20) u84 84),Z777,Z777⟩,⟨Z1822,(R Z5652 u127 127),Z1822,Z1822⟩,⟨(R u126 Z2815 126),Z6887,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4399,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1125,(R (R (R Z5171 u20 20) u84 84) u127 127),Z1125,Z1125⟩,⟨(R u47 (R u7 Z1995 7) 47),Z5906,(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,⟨(R u62 Z3191 62),(R Z7252 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R (R Z4767 u20 20) u76 76) u84 84) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1459,(R Z5352 u90 90),Z1459,Z1459⟩,⟨(R u47 Z2297 47),Z6248,(R u47 Z2297 47),(R u47 Z2297 47)⟩,⟨Z3449,(R Z7743 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z644,(R Z4950 u90 90),Z644,Z644⟩,⟨(R u65 Z1695 65),(R Z5498 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2610 u116 116) u122 122),Z6733,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3644⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u52 Z1838 52),Z5700,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u56 Z2888 56),Z6913,(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4523,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u56 Z1197 56),(R Z5196 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6000,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7338,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4841 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1535 126),(R Z5395 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2368 62),Z6356,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3505⟩,⟨⟨(R Z678 u30 30),Z4989,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1744,Z5540,Z1744,Z1744⟩,⟨(R Z2662 u116 116),Z6772,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3691⟩,⟨⟨Z897,(R (R (R Z5101 u20 20) u84 84) u127 127),Z897,Z897⟩,⟨(R Z1870 u116 116),(R Z5743 u117 117),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u57 Z2948 57),Z6978,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4019 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),Z4627,(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5245,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6080,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3353,(R Z7491 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z503,(R Z4876 u76 76),Z503,Z503⟩,⟨(R u87 Z1581 87),(R Z5430 u127 127),(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨(R u47 Z2456 47),(R Z6456 u28 28),(R u47 Z2456 47),(R u47 Z2456 47)⟩,Z3566⟩,⟨⟨(R u7 Z710 7),Z5036,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1773,Z5601,Z1773,Z1773⟩,⟨Z2738,Z6849,Z2738,Z2738⟩,Z3757⟩,⟨⟨Z1032,(R (R Z5122 u20 20) u84 84),Z1032,Z1032⟩,⟨Z1925,(R (R Z5810 u107 107) u127 127),Z1925,Z1925⟩,⟨(R u57 Z3019 57),Z7074,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R (R Z4127 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4283 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1105,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1105,Z1105⟩,⟨(R Z1971 u110 110),(R Z5848 u117 117),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z3120 u122 122),Z7197,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z4746 u76 76),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1391,(R Z5297 u127 127),Z1391,Z1391⟩,⟨Z2261,Z6188,Z2261,Z2261⟩,⟨Z3424,(R Z7689 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4919 u20 20) u84 84),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1656,(R Z5476 u107 107),Z1656,Z1656⟩,⟨(R u121 Z2535 121),Z6600,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3614⟩,⟨⟨Z783,(R (R Z5067 u20 20) u84 84),Z783,Z783⟩,⟨(R u52 Z1826 52),Z5661,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2825,(R Z6891 u28 28),Z2825,Z2825⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4427,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R (R Z5176 u20 20) u84 84),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R u56 Z2036 56),Z5956,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 Z3199 126),Z7267,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4792 u76 76) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1470 u30 30),(R Z5361 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u47 Z2310 47),Z6268,(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3456,(R Z7754 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R Z650 u69 69),Z4960,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u65 Z1703 65),(R Z5508 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2619 52),Z6741,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3651⟩,⟨⟨(R u65 Z847 65),(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1849,(R Z5707 u127 127),Z1849,Z1849⟩,⟨(R (R u56 Z2902 56) u64 64),Z6924,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4547,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z5210,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u57 Z2100 57),Z6016,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3320,Z7365,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4850 u76 76) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1546 126),(R (R Z5402 u90 90) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u47 Z2406 47),Z6387,(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3521⟩,⟨⟨Z683,Z4995,Z683,Z683⟩,⟨Z1751,Z5561,Z1751,Z1751⟩,⟨(R u56 (R u52 Z2667 52) 56),Z6786,(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩,Z3727⟩,⟨⟨(R Z913 u84 84),(R (R Z5107 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1888,(R Z5790 u107 107),Z1888,Z1888⟩,⟨(R u121 Z2957 121),Z7003,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4055⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4647 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1353,Z5250,Z1353,Z1353⟩,⟨(R u47 Z2194 47),Z6104,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3372,Z7518,Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z4884 u76 76),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1614,Z5436,Z1614,Z1614⟩,⟨Z2472,Z6472,Z2472,Z2472⟩,Z3572⟩,⟨⟨(R u7 Z719 7),(R Z5043 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1790,(R Z5623 u107 107),Z1790,Z1790⟩,⟨Z2744,Z6857,Z2744,Z2744⟩,Z3778⟩,⟨⟨(R u87 Z1051 87),(R (R (R Z5129 u20 20) u84 84) u107 107),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z1942,Z5817,Z1942,Z1942⟩,⟨(R u57 Z3030 57),Z7091,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4147 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4339,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),Z1114,Z1114⟩,⟨(R Z1976 u110 110),(R Z5858 u117 117),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7217 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5309 u117 117) u127 127),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2268 u42 42),Z6208,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3430,(R Z7696 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z615,Z4926,Z615,Z615⟩,⟨(R u1 Z1666 1),Z5482,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),Z6636,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3618⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R (R (R Z5072 u20 20) u84 84) u127 127),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R u52 Z1830 52),Z5680,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u56 Z2830 56),Z6895,(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4455 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R (R Z5181 u20 20) u84 84),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u56 Z2044 56),Z5968,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z7279,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4814 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1485,(R Z5371 u90 90),Z1485,Z1485⟩,⟨(R (R Z2344 u110 110) u111 111),Z6292,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3471,Z7777,Z3471,Z3471⟩⟩,⟨⟨Z654,Z4971,Z654,Z654⟩,⟨Z1724,Z5516,Z1724,Z1724⟩,⟨Z2632,(R Z6754 u28 28),Z2632,Z2632⟩,Z3666⟩,⟨⟨(R u65 Z856 65),(R (R Z5091 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1857,(R (R Z5724 u107 107) u127 127),Z1857,Z1857⟩,⟨(R u57 Z2938 57),Z6934,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3884⟩⟩,⟨⟨⟨Z141,(R Z4599 u107 107),Z141,Z141⟩,⟨(R u57 Z1248 57),Z5222,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6040,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3327,(R Z7413 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z443,(R Z4854 u76 76),Z443,Z443⟩,⟨Z1557,(R (R Z5413 u90 90) u117 117),Z1557,Z1557⟩,⟨(R u47 Z2413 47),(R Z6412 u28 28),(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3530⟩,⟨⟨Z692,Z5010,Z692,Z692⟩,⟨(R u106 Z1756 106),(R Z5577 u117 117),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u56 (R u52 Z2672 52) 56),Z6813,(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩,Z3737⟩,⟨⟨(R (R Z938 u20 20) u23 23),(R (R (R Z5111 u20 20) u84 84) u117 117),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z1897,(R (R Z5795 u107 107) u127 127),Z1897,Z1897⟩,⟨(R u121 Z2961 121),Z7038,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨Z247,Z4667,Z247,Z247⟩,⟨(R Z1363 u28 28),Z5260,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u47 Z2206 47),Z6124,(R u47 Z2206 47),(R u47 Z2206 47)⟩,⟨Z3378,(R Z7530 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),(R Z4892 u76 76),(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5445 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2499,Z6500,Z2499,Z2499⟩,Z3589⟩,⟨⟨(R u47 (R u7 Z725 7) 47),(R Z5052 u117 117),(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5631 u127 127),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u62 Z2780 62),Z6864,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3805⟩,⟨⟨Z1076,(R (R Z5133 u20 20) u84 84),Z1076,Z1076⟩,⟨Z1949,(R Z5822 u127 127),Z1949,Z1949⟩,⟨(R u57 Z3034 57),(R Z7132 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4183 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4223,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1089,(R (R Z5140 u20 20) u84 84),Z1089,Z1089⟩,⟨Z1956,(R Z5833 u117 117),Z1956,Z1956⟩,⟨Z3071,Z7153,Z3071,Z3071⟩⟩,⟨⟨Z271,(R Z4715 u117 117),Z271,Z271⟩,⟨Z1372,(R Z5283 u107 107),Z1372,Z1372⟩,⟨Z2248,Z6156,Z2248,Z2248⟩,⟨Z3386,(R Z7590 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z553,(R (R Z4909 u20 20) u84 84),Z553,Z553⟩,⟨Z1642,Z5458,Z1642,Z1642⟩,⟨(R (R Z2504 u110 110) u111 111),(R Z6536 u28 28),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,Z3596⟩,⟨⟨Z774,(R (R Z5059 u20 20) u84 84),Z774,Z774⟩,⟨Z1819,Z5638,Z1819,Z1819⟩,⟨(R u62 Z2789 62),Z6884,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4379,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1121,(R (R Z5167 u20 20) u84 84),Z1121,Z1121⟩,⟨(R u7 Z1990 7),(R (R Z5871 u117 117) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7244,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5340 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6236,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3445,(R Z7740 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z631,(R Z4941 u90 90),Z631,Z631⟩,⟨(R u65 Z1689 65),Z5492,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2605,Z6688,Z2605,Z2605⟩,Z3635⟩,⟨⟨(R u1 Z817 1),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u52 Z1835 52),(R Z5692 u127 127),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u56 Z2882 56),Z6905,(R u56 Z2882 56),(R u56 Z2882 56)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4483,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5988,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u126 Z3302 126),(R Z7310 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4837 u76 76) u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1497,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1497,Z1497⟩,⟨(R u62 Z2358 62),Z6332,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3500,Z7823,Z3500,Z3500⟩⟩,⟨⟨(R Z675 u30 30),Z4983,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1739,(R Z5531 u127 127),Z1739,Z1739⟩,⟨Z2659,Z6760,Z2659,Z2659⟩,Z3679⟩,⟨⟨Z884,(R (R Z5097 u20 20) u84 84),Z884,Z884⟩,⟨(R Z1867 u116 116),(R Z5737 u127 127),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u57 Z2945 57),(R Z6972 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z3999 u76 76)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4619 u107 107) u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u121 Z1280 121),(R Z5234 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2171 106),Z6060,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3341,Z7463,Z3341,Z3341⟩⟩,⟨⟨(R u106 Z484 106),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R Z1578 u23 23),Z5426,(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨(R u47 Z2425 47),Z6432,(R u47 Z2425 47),(R u47 Z2425 47)⟩,Z3547⟩,⟨⟨(R Z703 u110 110),Z5030,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1767,Z5587,Z1767,Z1767⟩,⟨Z2729,(R Z6842 u28 28),Z2729,Z2729⟩,Z3752⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5119 u20 20) u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R (R Z1922 u69 69) u117 117),(R (R Z5801 u107 107) u127 127),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7060,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4259 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1100 u30 30),(R (R (R Z5144 u20 20) u84 84) u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1963,Z5841,Z1963,Z1963⟩,⟨Z3116,Z7182,Z3116,Z3116⟩⟩,⟨⟨Z292,(R (R Z4742 u76 76) u107 107),Z292,Z292⟩,⟨Z1388,Z5290,Z1388,Z1388⟩,⟨Z2252,Z6176,Z2252,Z2252⟩,⟨Z3415,(R Z7596 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z561,(R (R Z4914 u20 20) u84 84),Z561,Z561⟩,⟨Z1652,(R Z5473 u107 107),Z1652,Z1652⟩,⟨(R u57 Z2518 57),Z6576,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3610⟩,⟨⟨Z779,(R (R (R Z5064 u20 20) u84 84) u107 107),Z779,Z779⟩,⟨Z1823,Z5655,Z1823,Z1823⟩,⟨(R u126 Z2816 126),Z6888,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4407 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1126,(R (R Z5172 u20 20) u84 84),Z1126,Z1126⟩,⟨(R u7 Z1996 7),Z5918,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7253 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4782 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1461,(R (R Z5354 u90 90) u107 107),Z1461,Z1461⟩,⟨(R u47 Z2299 47),Z6252,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨Z3451,(R Z7749 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z4954,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u65 Z1698 65),(R Z5499 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2611 u122 122),(R Z6738 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3645⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1845,(R Z5701 u127 127),Z1845,Z1845⟩,⟨(R u56 (R u52 Z2890 52) 56),Z6920,(R u56 (R u52 Z2890 52) 56),(R u56 (R u52 Z2890 52) 56)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4529,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u56 Z1202 56),(R Z5201 u90 90),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2083,Z6004,Z2083,Z2083⟩,⟨Z3317,Z7348,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z422 65),(R Z4842 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1536 126),(R (R Z5396 u90 90) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2370 u42 42),Z6360,(R Z2370 u42 42),(R Z2370 u42 42)⟩,Z3506⟩,⟨⟨Z679,(R Z4990 u127 127),Z679,Z679⟩,⟨(R u106 Z1746 106),(R Z5557 u107 107),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2663 u116 116),Z6774,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3696⟩,⟨⟨Z909,(R (R Z5102 u20 20) u84 84),Z909,Z909⟩,⟨Z1871,(R Z5748 u117 117),Z1871,Z1871⟩,⟨(R u121 Z2954 121),(R Z6982 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4023 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z4635 u117 117),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R Z1312 u28 28),(R Z5246 u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6081,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3355,(R Z7502 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z514,(R Z4877 u76 76),Z514,Z514⟩,⟨(R u87 Z1590 87),Z5431,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u47 Z2459 47),Z6460,(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3568⟩,⟨⟨(R u7 Z713 7),Z5037,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1779,Z5606,Z1779,Z1779⟩,⟨Z2740,Z6851,Z2740,Z2740⟩,Z3762⟩,⟨⟨(R Z1044 u23 23),(R (R Z5125 u20 20) u84 84),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1928,(R (R Z5812 u107 107) u117 117),Z1928,Z1928⟩,⟨(R u57 Z3021 57),Z7075,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4131 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4307 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1106,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1106,Z1106⟩,⟨(R Z1972 u110 110),(R (R Z5849 u117 117) u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R Z3121 u116 116) u122 122),Z7198,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z4750 u76 76) u127 127),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1392,(R Z5299 u117 117),Z1392,Z1392⟩,⟨Z2262,Z6192,Z2262,Z2262⟩,⟨Z3425,(R Z7690 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z599,(R (R (R Z4920 u20 20) u84 84) u127 127),Z599,Z599⟩,⟨Z1658,(R Z5479 u107 107),Z1658,Z1658⟩,⟨(R u121 Z2541 121),Z6612,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3615⟩,⟨⟨Z800,(R (R Z5068 u20 20) u84 84),Z800,Z800⟩,⟨Z1827,(R Z5662 u127 127),Z1827,Z1827⟩,⟨(R u56 Z2826 56),Z6892,(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4435 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R (R (R Z5177 u20 20) u84 84) u127 127),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u56 Z2038 56),Z5960,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u126 Z3201 126),Z7268,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4793 u76 76) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1471 u30 30),(R (R Z5362 u90 90) u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2320,Z6272,Z2320,Z2320⟩,⟨Z3458,(R Z7755 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z4964,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u65 Z1704 65),Z5509,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2620 52),Z6743,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3661⟩,⟨⟨(R u65 Z851 65),(R (R Z5088 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1851,(R Z5718 u107 107),Z1851,Z1851⟩,⟨(R u57 Z2933 57),Z6925,(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4551 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1235,Z5215,Z1235,Z1235⟩,⟨(R u57 Z2102 57),Z6028,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3322,Z7372,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z430 65),(R Z4851 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1547 u90 90),(R (R Z5404 u90 90) u117 117),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u47 Z2407 47),Z6400,(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3524⟩,⟨⟨Z684,(R Z4998 u117 117),Z684,Z684⟩,⟨(R u106 Z1752 106),(R Z5562 u117 117),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u52 Z2668 52),Z6788,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3729⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5108 u20 20) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1893,(R Z5791 u107 107),Z1893,Z1893⟩,⟨(R u121 Z2958 121),Z7018,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4067⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4649,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1358,Z5251,Z1358,Z1358⟩,⟨(R u47 Z2196 47),Z6108,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3373,(R Z7523 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R Z4887 u76 76),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5438,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2480 u64 64),Z6476,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3574⟩,⟨⟨(R u47 (R u7 Z720 7) 47),Z5045,(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨Z1791,(R (R Z5624 u107 107) u127 127),Z1791,Z1791⟩,⟨Z2772,Z6858,Z2772,Z2772⟩,Z3780⟩,⟨⟨Z1054,(R (R Z5130 u20 20) u84 84),Z1054,Z1054⟩,⟨Z1945,Z5818,Z1945,Z1945⟩,⟨(R u57 Z3031 57),(R Z7097 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4159 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4343,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1115,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1115,Z1115⟩,⟨(R u7 Z1981 7),(R (R Z5859 u117 117) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7223,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5312 u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u106 Z2279 106),Z6212,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3433,Z7714,Z3433,Z3433⟩⟩,⟨⟨Z620,Z4931,Z620,Z620⟩,⟨(R u1 Z1672 1),Z5486,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,Z6652,Z2560,Z2560⟩,Z3619⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z5073 u20 20) u84 84) u90 90),(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨Z1831,Z5685,Z1831,Z1831⟩,⟨Z2836,Z6896,Z2836,Z2836⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4463,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R (R (R Z5182 u20 20) u84 84) u127 127),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u56 Z2047 56),Z5972,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u47 Z3228 47),Z7283,(R u47 Z3228 47),(R u47 Z3228 47)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4824 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1487,(R (R Z5382 u90 90) u107 107),Z1487,Z1487⟩,⟨(R (R Z2345 u110 110) u111 111),Z6304,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3472,Z7798,Z3472,Z3472⟩⟩,⟨⟨Z657,(R Z4975 u117 117),Z657,Z657⟩,⟨(R Z1734 u42 42),Z5519,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2651,Z6755,Z2651,Z2651⟩,Z3670⟩,⟨⟨Z859,(R (R (R Z5093 u20 20) u84 84) u107 107),Z859,Z859⟩,⟨Z1859,Z5725,Z1859,Z1859⟩,⟨(R u57 Z2939 57),Z6938,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3886⟩⟩,⟨⟨⟨Z159,(R Z4603 u107 107),Z159,Z159⟩,⟨(R u121 Z1274 121),Z5223,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2126 121),Z6044,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3333,(R Z7448 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z452,(R Z4857 u76 76),Z452,Z452⟩,⟨Z1560,(R (R Z5417 u90 90) u127 127),Z1560,Z1560⟩,⟨(R u47 Z2415 47),Z6416,(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3531⟩,⟨⟨Z695,(R Z5022 u107 107),Z695,Z695⟩,⟨Z1757,(R Z5580 u127 127),Z1757,Z1757⟩,⟨(R u56 (R u52 Z2677 52) 56),Z6824,(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩,Z3738⟩,⟨⟨(R (R Z940 u20 20) u23 23),(R (R Z5113 u20 20) u84 84),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z1902,(R Z5796 u107 107),Z1902,Z1902⟩,⟨(R u121 Z2962 121),(R Z7043 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4091⟩⟩,⟨⟨⟨Z267,(R Z4671 u127 127),Z267,Z267⟩,⟨(R Z1364 u28 28),(R Z5264 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u47 Z2207 47),Z6128,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3380,(R Z7568 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z547,(R (R Z4899 u76 76) u117 117),Z547,Z547⟩,⟨Z1635,(R Z5450 u117 117),Z1635,Z1635⟩,⟨Z2500,Z6508,Z2500,Z2500⟩,Z3591⟩,⟨⟨Z758,(R (R Z5053 u117 117) u127 127),Z758,Z758⟩,⟨(R (R Z1815 u67 67) u107 107),Z5632,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u62 Z2781 62),Z6865,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3806⟩,⟨⟨Z1077,(R (R (R Z5134 u20 20) u84 84) u117 117),Z1077,Z1077⟩,⟨Z1950,(R Z5824 u117 117),Z1950,Z1950⟩,⟨(R u121 Z3046 121),(R Z7133 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R (R Z4187 u20 20) u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4231,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1092,(R (R Z5141 u20 20) u84 84),Z1092,Z1092⟩,⟨Z1957,(R (R Z5834 u117 117) u127 127),Z1957,Z1957⟩,⟨(R (R Z3094 u28 28) u64 64),Z7154,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z272,(R (R Z4719 u117 117) u127 127),Z272,Z272⟩,⟨Z1373,(R (R Z5284 u107 107) u127 127),Z1373,Z1373⟩,⟨Z2249,Z6168,Z2249,Z2249⟩,⟨Z3388,(R Z7591 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z555,(R (R Z4910 u20 20) u84 84),Z555,Z555⟩,⟨Z1644,Z5459,Z1644,Z1644⟩,⟨(R Z2506 u110 110),(R Z6548 u28 28),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3606⟩,⟨⟨Z775,(R (R Z5060 u20 20) u84 84),Z775,Z775⟩,⟨Z1820,(R Z5646 u127 127),Z1820,Z1820⟩,⟨(R u62 Z2790 62),Z6885,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3830⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4387 u107 107),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1123,(R (R (R Z5168 u20 20) u84 84) u117 117),Z1123,Z1123⟩,⟨(R u47 (R u7 Z1992 7) 47),Z5874,(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨(R u62 Z3181 62),(R Z7248 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1447,(R Z5345 u90 90),Z1447,Z1447⟩,⟨Z2295,Z6240,Z2295,Z2295⟩,⟨Z3446,(R Z7741 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z632,(R Z4945 u90 90),Z632,Z632⟩,⟨(R u65 Z1692 65),(R Z5493 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2607 u116 116) u122 122),Z6713,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3641⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1836,(R Z5694 u117 117),Z1836,Z1836⟩,⟨(R u56 (R u52 Z2884 52) 56),(R Z6907 u28 28),(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4499 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1177 87),(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z5992 u28 28),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u126 Z3303 126),(R Z7322 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4838 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1498,(R Z5390 u90 90),Z1498,Z1498⟩,⟨(R u62 Z2362 62),Z6348,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3501⟩,⟨⟨(R Z676 u30 30),Z4985,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u106 Z1740 106),Z5534,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2660 u116 116),(R Z6769 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3689⟩,⟨⟨(R Z885 u20 20),(R (R (R Z5098 u20 20) u84 84) u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1868 u116 116),(R Z5739 u117 117),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z2946 57),Z6975,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4003 u76 76)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4623,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1282 u90 90),Z5239,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u106 Z2177 106),Z6068,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3351,Z7469,Z3351,Z3351⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4874 u76 76) u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1579 u23 23),(R Z5427 u117 117),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R u47 Z2427 47),Z6448,(R u47 Z2427 47),(R u47 Z2427 47)⟩,Z3563⟩,⟨⟨(R Z704 u110 110),(R Z5032 u117 117),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1770,(R Z5597 u127 127),Z1770,Z1770⟩,⟨Z2732,(R Z6843 u28 28),Z2732,Z2732⟩,Z3754⟩,⟨⟨Z1023,(R (R Z5120 u20 20) u84 84),Z1023,Z1023⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R Z5803 u107 107) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7061,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4119 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4263 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1101 u30 30),(R (R Z5146 u20 20) u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1966,(R Z5842 u127 127),Z1966,Z1966⟩,⟨(R (R Z3118 u116 116) u122 122),Z7184,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z293,(R Z4744 u76 76),Z293,Z293⟩,⟨Z1389,(R Z5291 u127 127),Z1389,Z1389⟩,⟨Z2259,Z6180,Z2259,Z2259⟩,⟨Z3420,(R Z7633 u28 28),Z3420,Z3420⟩⟩,⟨⟨Z564,(R (R Z4915 u20 20) u84 84),Z564,Z564⟩,⟨Z1654,(R Z5474 u107 107),Z1654,Z1654⟩,⟨(R u57 Z2524 57),Z6580,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3611⟩,⟨⟨Z780,(R (R Z5065 u20 20) u84 84),Z780,Z780⟩,⟨(R u52 Z1824 52),Z5656,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u126 Z2818 126),Z6889,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4415,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1127,(R (R Z5173 u20 20) u84 84),Z1127,Z1127⟩,⟨(R u47 (R u7 Z1997 7) 47),Z5930,(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨(R u126 Z3195 126),(R Z7256 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4787 u76 76) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1464,(R Z5355 u90 90),Z1464,Z1464⟩,⟨(R u47 Z2306 47),Z6260,(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3454,(R Z7750 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z4955,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u65 Z1700 65),(R Z5502 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2612 u116 116) u122 122),Z6739,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3647⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1846,(R Z5703 u117 117),Z1846,Z1846⟩,⟨(R u56 (R u52 Z2891 52) 56),Z6921,(R u56 (R u52 Z2891 52) 56),(R u56 (R u52 Z2891 52) 56)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4531,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1203 u20 20) u23 23),(R Z5202 u90 90),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R u57 Z2095 57),Z6008,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3318,(R Z7354 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z424 65),(R Z4847 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1541 126),(R Z5397 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u47 Z2402 47),Z6368,(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3517⟩,⟨⟨Z680,Z4991,Z680,Z680⟩,⟨(R u106 Z1749 106),(R (R Z5558 u107 107) u127 127),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2664 u116 116),(R Z6783 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3716⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5103 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1874,(R Z5752 u127 127),Z1874,Z1874⟩,⟨(R u121 Z2955 121),Z6986,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4047 u76 76) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z4643,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5247,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6084,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3357,Z7508,Z3357,Z3357⟩⟩,⟨⟨Z515,(R (R Z4882 u76 76) u127 127),Z515,Z515⟩,⟨(R (R Z1602 u79 79) u127 127),Z5432,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u47 Z2461 47),Z6464,(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3569⟩,⟨⟨(R u47 (R u7 Z714 7) 47),Z5040,(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨Z1787,(R Z5617 u107 107),Z1787,Z1787⟩,⟨Z2741,Z6852,Z2741,Z2741⟩,Z3763⟩,⟨⟨(R Z1046 u23 23),(R (R (R Z5126 u20 20) u84 84) u127 127),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1931,(R (R (R Z5813 u107 107) u117 117) u127 127),Z1931,Z1931⟩,⟨(R u57 Z3022 57),Z7077,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4135 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4311 u90 90) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1108,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1108,Z1108⟩,⟨(R Z1974 u110 110),(R Z5852 u127 127),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7205 u28 28),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1393,Z5305,Z1393,Z1393⟩,⟨(R Z2264 u42 42),(R Z6196 u28 28),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3427,(R Z7691 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z605,Z4923,Z605,Z605⟩,⟨Z1659,(R (R Z5480 u107 107) u127 127),Z1659,Z1659⟩,⟨(R u121 Z2542 121),Z6628,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3616⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z5069 u20 20) u84 84) u117 117),(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨(R u52 Z1828 52),(R Z5673 u107 107),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u56 Z2827 56),Z6893,(R u56 Z2827 56),(R u56 Z2827 56)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4439,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R (R Z5178 u20 20) u84 84),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2041,Z5963,Z2041,Z2041⟩,⟨(R u126 Z3203 126),Z7274,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4797 u76 76) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1472 u30 30),(R Z5366 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2339,Z6276,Z2339,Z2339⟩,⟨Z3469,(R Z7759 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z652,Z4967,Z652,Z652⟩,⟨Z1706,(R Z5512 u107 107),Z1706,Z1706⟩,⟨(R u52 Z2623 52),Z6744,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3663⟩,⟨⟨(R u65 Z853 65),(R (R Z5089 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1853,(R Z5719 u107 107),Z1853,Z1853⟩,⟨(R u57 Z2935 57),Z6926,(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4591 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1239 57),Z5216,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6032,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3324,Z7379,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z431 65),(R Z4852 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1553,(R Z5406 u90 90),Z1553,Z1553⟩,⟨(R u47 Z2408 47),Z6404,(R u47 Z2408 47),(R u47 Z2408 47)⟩,Z3527⟩,⟨⟨Z686,(R Z5001 u127 127),Z686,Z686⟩,⟨(R u106 Z1753 106),(R Z5565 u127 127),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u52 Z2669 52),Z6789,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3732⟩,⟨⟨(R Z915 u90 90),(R (R Z5109 u20 20) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1894,(R (R Z5792 u107 107) u117 117),Z1894,Z1894⟩,⟨(R u121 Z2959 121),Z7021,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4071⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4651,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1359,(R Z5254 u117 117),Z1359,Z1359⟩,⟨Z2198,Z6112,Z2198,Z2198⟩,⟨Z3375,(R Z7525 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R (R Z4888 u76 76) u127 127),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5441,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2497,Z6480,Z2497,Z2497⟩,Z3575⟩,⟨⟨(R u7 Z722 7),(R Z5047 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1794,Z5625,Z1794,Z1794⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6859,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3801⟩,⟨⟨(R u87 Z1060 87),(R (R Z5131 u20 20) u84 84),(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨Z1946,(R Z5819 u117 117),Z1946,Z1946⟩,⟨(R u57 Z3032 57),Z7114,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4163 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4363,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1116,(R (R (R (R Z5164 u20 20) u84 84) u107 107) u127 127),Z1116,Z1116⟩,⟨(R u7 Z1984 7),(R Z5864 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7233,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5325 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u106 Z2280 106),Z6219,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3437,(R Z7734 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z621,(R Z4933 u117 117),Z621,Z621⟩,⟨(R u1 Z1675 1),(R Z5487 u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u52 Z2576 52),Z6656,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3620⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R (R (R Z5074 u20 20) u84 84) u90 90),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R u52 Z1832 52),(R Z5686 u127 127),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2842,Z6897,Z2842,Z2842⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4465 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2052,Z5976,Z2052,Z2052⟩,⟨(R u47 Z3230 47),Z7289,(R u47 Z3230 47),(R u47 Z3230 47)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4829 u76 76) u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1490,(R (R Z5383 u90 90) u107 107),Z1490,Z1490⟩,⟨(R Z2347 u111 111),Z6308,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3489,Z7799,Z3489,Z3489⟩⟩,⟨⟨Z661,Z4977,Z661,Z661⟩,⟨Z1735,(R Z5520 u127 127),Z1735,Z1735⟩,⟨Z2655,Z6756,Z2655,Z2655⟩,Z3671⟩,⟨⟨Z864,(R (R Z5094 u20 20) u84 84),Z864,Z864⟩,⟨Z1862,(R Z5731 u127 127),Z1862,Z1862⟩,⟨(R u57 Z2940 57),Z6939,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z3979 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4607 u107 107) u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u121 Z1276 121),Z5227,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2128 121),Z6048,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3335,(R Z7449 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4868 u76 76) u107 107),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1566,Z5419,Z1566,Z1566⟩,⟨(R u47 Z2418 47),Z6420,(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3534⟩,⟨⟨(R Z700 u110 110),(R Z5023 u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u106 Z1758 106),(R Z5582 u117 117),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u56 (R u52 Z2678 52) 56),Z6825,(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩,Z3739⟩,⟨⟨(R (R Z942 u20 20) u23 23),(R (R (R Z5114 u20 20) u84 84) u127 127),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5797 u107 107),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u121 Z2963 121),Z7044,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4095⟩⟩,⟨⟨⟨Z268,(R Z4679 u117 117),Z268,Z268⟩,⟨(R Z1365 u28 28),Z5266,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2213,Z6136,Z2213,Z2213⟩,⟨Z3382,(R Z7578 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z548,(R (R (R Z4900 u76 76) u117 117) u127 127),Z548,Z548⟩,⟨Z1637,Z5452,Z1637,Z1637⟩,⟨(R (R Z2501 u110 110) u111 111),Z6512,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,Z3593⟩,⟨⟨Z764,(R Z5056 u127 127),Z764,Z764⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),Z5633,(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6869,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3808⟩,⟨⟨Z1079,(R (R Z5136 u20 20) u84 84),Z1079,Z1079⟩,⟨Z1951,(R Z5827 u127 127),Z1951,Z1951⟩,⟨(R u121 Z3048 121),Z7141,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4199⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28207 ok28207)
