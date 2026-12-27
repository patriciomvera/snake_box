import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s27847 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9060401192) (lf 90117) (lf 90117)) (node (lf 3288670247) (lf 12885606464) (lf 3288670247) (lf 3288670247)) (node (lf 14027399365) (lf 134702523744288) (lf 14027399365) (lf 14027399365)) (node (lf 1958065) (lf 7969849215037097885734) (lf 1958065) (lf 1958065))) (node (node (lf 11610988677) (lf 1008916276754251848) (lf 11610988677) (lf 11610988677)) (node (lf 11215908654132681310224) (lf 8412616117599299239990) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 102762974726248130400632900) (lf 666609716973174796) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1007709) (lf 936856480941473860) (lf 1007709) (lf 1007709))) (node (node (lf 5838921751) (lf 102260353220648) (lf 5838921751) (lf 5838921751)) (node (lf 855787295844221082) (lf 1026926274868248640) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 990912328639266970) (lf 6051252714582900473878) (lf 990912328639266970) (lf 990912328639266970)) (lf 3457321)) (node (node (lf 12819112095) (lf 9371783753541599313964) (lf 12819112095) (lf 12819112095)) (node (lf 869298094524989600) (lf 1026940568519524428) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15369789605) (lf 747685505382268960) (lf 15369789605) (lf 15369789605)) (lf 3391835))) (node (node (node (lf 1204359) (lf 12214951990) (lf 1204359) (lf 1204359)) (node (lf 26941055131661) (lf 14227767372) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336231399437) (lf 1103490771497566246) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007267) (lf 855785096081817648) (lf 2007267) (lf 2007267))) (node (node (lf 1695879) (lf 123154631229526) (lf 1695879) (lf 1695879)) (node (lf 12550824083) (lf 9150566945342316298294) (lf 12550824083) (lf 12550824083)) (node (lf 47834326425623) (lf 101164465766412) (lf 47834326425623) (lf 47834326425623)) (lf 17114710206)) (node (node (lf 1261056276323024916) (lf 125351037075496) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 69823350956079) (lf 8412724209487914467392) (lf 69823350956079) (lf 69823350956079)) (node (lf 53332690034767) (lf 6494001593950499291158) (lf 53332690034767) (lf 53332690034767)) (lf 3408183)) (node (node (lf 1335331) (lf 954857684640301100) (lf 1335331) (lf 1335331)) (node (lf 55530236715075) (lf 9150566961834990714964) (lf 55530236715075) (lf 55530236715075)) (node (lf 16577781959) (lf 7969930276531855818784) (lf 16577781959) (lf 16577781959)) (lf 3424613))) (node (node (node (lf 2483134469) (lf 15033491552) (lf 2483134469) (lf 2483134469)) (node (lf 846773498580123788) (lf 15033172054) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6375989319) (lf 16443179102) (lf 6375989319) (lf 6375989319)) (node (lf 2023543) (lf 882809992917844030) (lf 2023543) (lf 2023543))) (node (node (lf 10805715085) (lf 1144039658134208523) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669463) (lf 1008908577555447866) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287332425) (lf 7305631310497920057364) (lf 53332287332425) (lf 53332287332425)) (lf 3227913)) (node (node (lf 10805797005) (lf 1117015860944044072) (lf 10805797005) (lf 10805797005)) (node (lf 140200686117023) (lf 8265096218100487585864) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332690018385) (lf 101165136855062) (lf 53332690018385) (lf 53332690018385)) (lf 3522881)) (node (node (lf 15235113123) (lf 8486511174787770613804) (lf 15235113123) (lf 15235113123)) (node (lf 1026937276495052932) (lf 1144050653250650198) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040878283) (lf 891813892295540772) (lf 16040878283) (lf 16040878283)) (lf 3375481))) (node (node (node (lf 1188989886728896516) (lf 1008906381149601846) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 12819243183) (lf 139653278580836) (lf 12819243183) (lf 12819243183)) (node (lf 15101206735) (lf 1103512765085892696) (lf 15101206735) (lf 15101206735)) (node (lf 16577781943) (lf 936859785516154954) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403111059) (lf 14227767336) (lf 10403111059) (lf 10403111059)) (node (lf 136352328261814) (lf 9371927876426256826426) (lf 136352328261814) (lf 136352328261814)) (node (lf 136354476007636) (lf 972878684514615316) (lf 136354476007636) (lf 136354476007636)) (lf 3277079)) (node (node (lf 990895282853200020) (lf 126455380754476) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 175926223028272) (lf 8486511190180933402696) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913040483) (lf 882806692369694746) (lf 6913040483) (lf 6913040483)) (lf 3342667)) (node (node (lf 30239321546787) (lf 136351656640566) (lf 30239321546787) (lf 30239321546787)) (node (lf 44535120453701) (lf 1103464382010146836) (lf 44535120453701) (lf 44535120453701)) (node (lf 1648386740299874350) (lf 972867685774458916) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3359103)))) (node (node (node (node (lf 286731) (lf 126453166161960) (lf 286731) (lf 286731)) (node (lf 90067113590792198824411146) (lf 126456722931776) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1663051) (lf 1103478676735262756) (lf 1663051) (lf 1663051)) (node (lf 1007735) (lf 891803991993270310) (lf 1007735) (lf 1007735))) (node (node (lf 647215) (lf 1144024265575612488) (lf 647215) (lf 647215)) (node (lf 106114751766673) (lf 100061330112566) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311307530437) (lf 7674521151578461880332) (lf 119311307530437) (lf 119311307530437)) (node (lf 1810621) (lf 936857580453101638) (lf 1810621) (lf 1810621))) (node (node (lf 819742003734659206) (lf 1026926274868150312) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559227) (lf 9150539929242110165056) (lf 12953559227) (lf 12953559227)) (node (lf 6241869901) (lf 7231844335302459260950) (lf 6241869901) (lf 6241869901)) (lf 3309867)) (node (node (lf 1318945) (lf 864785692227010604) (lf 1318945) (lf 1318945)) (node (lf 6644342851) (lf 1035951066443415628) (lf 6644342851) (lf 6644342851)) (node (lf 56631493189671) (lf 855785095008075808) (lf 56631493189671) (lf 56631493189671)) (lf 3211615))) (node (node (node (lf 1335435) (lf 12886007872) (lf 1335435) (lf 1335435)) (node (lf 11068532859376786292748) (lf 15301640268) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 100344827939109294114947140) (lf 134701315244070) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2023635) (lf 972878686393663536) (lf 2023635) (lf 2023635))) (node (node (lf 7600842271574581133446) (lf 139646433148939) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437260579116744491030) (lf 9371972910223507357750) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 103367511432038939215151126) (lf 5903633724897170210836) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227907)) (node (node (lf 10404368998033136959498) (lf 1008922871206674472) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 96111964126363120197550110) (lf 9371972915721065496640) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690001951) (lf 7969741119849947774998) (lf 53332690001951) (lf 53332690001951)) (lf 3359035)) (node (node (lf 3422871587) (lf 1116987273641558060) (lf 3422871587) (lf 3422871587)) (node (lf 55531042054213) (lf 9371954912317672259668) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 7010510435711887654948) (lf 131407143297191) (lf 131407143297191)) (lf 3457383))) (node (node (node (lf 13221601413) (lf 15301959780) (lf 13221601413) (lf 13221601413)) (node (lf 3288719403) (lf 17046683734) (lf 3288719403) (lf 3288719403)) (node (lf 14027448519) (lf 1103490773510832196) (lf 14027448519) (lf 14027448519)) (node (lf 8121147447) (lf 104465953439806) (lf 8121147447) (lf 8121147447))) (node (node (lf 14027071633) (lf 864785690750451752) (lf 14027071633) (lf 14027071633)) (node (lf 135802505322663) (lf 954865381355978810) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973385289) (lf 7674584206371291693076) (lf 5973385289) (lf 5973385289)) (lf 3195149)) (node (node (lf 14832328853) (lf 1144040757645852712) (lf 14832328853) (lf 14832328853)) (node (lf 140200551866543) (lf 9371900862525073948744) (lf 140200551866543) (lf 140200551866543)) (node (lf 12986944728738600517664) (lf 7969876227838769135638) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3162439)) (node (node (lf 55528357437477) (lf 9371972904725949218860) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630687899719) (lf 8486529214475047567450) (lf 56630687899719) (lf 56630687899719)) (node (lf 15973761226) (lf 101166076379172) (lf 15973761226) (lf 15973761226)) (lf 3473785))) (node (node (node (lf 352267) (lf 900822189115768890) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 7084387493895012302902) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229322158224) (lf 5903624713299868942348) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 206716307161204) (lf 118759604600920) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14161240211) (lf 15301640232) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 9150620990736868098106) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 7305793440084505690132) (lf 1794139) (lf 1794139)) (lf 3277083)) (node (node (lf 1302559) (lf 7379517379178834346028) (lf 1302559) (lf 1302559)) (node (lf 106115691421857) (lf 9372062992111659581512) (lf 106115691421857) (lf 106115691421857)) (node (lf 15369789635) (lf 6125057710773940551712) (lf 15369789635) (lf 15369789635)) (lf 3178833)) (node (node (lf 10846928735012546469922) (lf 12482871354) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 5436416071) (lf 1103472078725873686) (lf 5436416071) (lf 5436416071)) (node (lf 2089199) (lf 7969759143044550311974) (lf 2089199) (lf 2089199)) (lf 3539327)))) (node (node (node (node (lf 548899) (lf 837764098019508268) (lf 548899) (lf 548899)) (node (lf 11611234467) (lf 116561655005256) (lf 11611234467) (lf 11611234467)) (node (lf 12175256455500754599946) (lf 1103496268921569316) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1007715) (lf 828759099868315690) (lf 1007715) (lf 1007715))) (node (node (lf 1302673) (lf 116557561380948) (lf 1302673) (lf 1302673)) (node (lf 864788446912544912) (lf 954863182332723254) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121510330671253) (lf 7969714092754625363980) (lf 121510330671253) (lf 121510330671253)) (lf 14093884496544902529118)) (node (node (lf 819742003734659206) (lf 981894675969933352) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1581245) (lf 1026926274868330560) (lf 1581245) (lf 1581245)) (node (lf 12839366271999406669900) (lf 720658410059857942) (lf 12839366271999406669900) (lf 12839366271999406669900)) (lf 3522861)) (node (node (lf 53330676293649) (lf 9371810775139363586092) (lf 53330676293649) (lf 53330676293649)) (node (lf 14161584323) (lf 1144039658134208588) (lf 14161584323) (lf 14161584323)) (node (lf 13208400238163494748198) (lf 972878685319921696) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3375457))) (node (node (node (lf 1597603) (lf 13422911560) (lf 1597603) (lf 1597603)) (node (lf 103915728511147) (lf 14227783764) (lf 103915728511147) (lf 103915728511147)) (node (lf 1695823) (lf 1103496269726875696) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 7305793455477668479024) (lf 1728691) (lf 1728691))) (node (node (lf 3288473613) (lf 1117012563415990362) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503480342) (lf 8043645209526441345082) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526426882133) (lf 7231799298206673846292) (lf 66526426882133) (lf 66526426882133)) (lf 3318163)) (node (node (lf 12550660251) (lf 1144030862041055272) (lf 12550660251) (lf 12550660251)) (node (lf 106115691405495) (lf 109956934762568) (lf 106115691405495) (lf 106115691405495)) (node (lf 69825364451415) (lf 7305703369191469744150) (lf 69825364451415) (lf 69825364451415)) (lf 3211583)) (node (node (lf 11208532131) (lf 8412670155297269645356) (lf 11208532131) (lf 11208532131)) (node (lf 97926681115941660810297348) (lf 1026940568519524438) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2040039) (lf 828755800930730020) (lf 2040039) (lf 2040039)) (lf 3285391))) (node (node (node (lf 1237127) (lf 16643981323) (lf 1237127) (lf 1237127)) (node (lf 3154468903) (lf 136354072559706) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 1103496271203270726) (lf 16040714439) (lf 16040714439)) (node (lf 7986798679) (lf 972885284000301124) (lf 7986798679) (lf 7986798679))) (node (node (lf 1543675923) (lf 1026915279751708712) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 9371900854828492554298) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120967257) (lf 7969741118750436147220) (lf 8120967257) (lf 8120967257)) (lf 3326221)) (node (node (lf 12684894357) (lf 105564659515436) (lf 12684894357) (lf 12684894357)) (node (lf 7084410014100092207262) (lf 1035937872303800392) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123709890961569) (lf 7969885235038023893014) (lf 123709890961569) (lf 123709890961569)) (lf 3293511)) (node (node (lf 125905692565667) (lf 105565330604086) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027736550504854511682) (lf 8486529217773582450784) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 130857051963562) (lf 855774095462613028) (lf 130857051963562) (lf 130857051963562)) (lf 3219847))) (node (node (node (lf 1400971) (lf 1035930178205564986) (lf 1400971) (lf 1400971)) (node (lf 1450033) (lf 864791189785149494) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 6493920523659648335884) (lf 6107619411) (lf 6107619411)) (node (lf 16712130745) (lf 7969885257028256448574) (lf 16712130745) (lf 16712130745))) (node (node (lf 5704425477) (lf 837769590141796392) (lf 5704425477) (lf 5704425477)) (node (lf 11585104751532957843482) (lf 900825484362317888) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584825608357357961242) (lf 7969885233938512265236) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3195173)) (node (node (lf 2080595991) (lf 7084387488397454164012) (lf 2080595991) (lf 2080595991)) (node (lf 106115557171377) (lf 1026937269984591948) (lf 106115557171377) (lf 106115557171377)) (node (lf 1859747) (lf 7305649331493499338784) (lf 1859747) (lf 1859747)) (lf 3342673)) (node (node (lf 10847144912193109418018) (lf 123157785346106) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 5973286981) (lf 1103486372377247766) (lf 5973286981) (lf 5973286981)) (node (lf 16040911055) (lf 855785095410728998) (lf 16040911055) (lf 16040911055)) (lf 1105960)))) (node (node (node (node (lf 1204357) (lf 1008900880973791243) (lf 1204357) (lf 1204357)) (node (lf 12550758563) (lf 125357748158536) (lf 12550758563) (lf 12550758563)) (node (lf 981897982089117834) (lf 101166210785318) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 811059) (lf 101166479032362) (lf 811059) (lf 811059))) (node (node (lf 1433739) (lf 1026937272601968724) (lf 1433739) (lf 1433739)) (node (lf 12550856883) (lf 9371900852629469298742) (lf 12550856883) (lf 12550856883)) (node (lf 9003002018649834291348) (lf 828759097855049740) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 140204310388927)) (node (node (lf 729111) (lf 116553870311464) (lf 729111) (lf 729111)) (node (lf 35738356244527) (lf 8412697187890150195264) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305045) (lf 828752501456273430) (lf 15101305045) (lf 15101305045)) (lf 3260721)) (node (node (lf 12953329809) (lf 8043681230626878980140) (lf 12953329809) (lf 12953329809)) (node (lf 15235342531) (lf 1008922871206690900) (lf 15235342531) (lf 15235342531)) (node (lf 15504007335) (lf 882793494203629600) (lf 15504007335) (lf 15504007335)) (lf 3514795))) (node (node (node (lf 172037) (lf 1106006) (lf 172037) (lf 172037)) (node (lf 97318390243469) (lf 126458065109076) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449747535) (lf 134703329247300) (lf 7449747535) (lf 7449747535)) (node (lf 958549) (lf 7969885249331675054128) (lf 958549) (lf 958549))) (node (node (lf 663569) (lf 1117015861950873696) (lf 663569) (lf 663569)) (node (lf 105015777091735) (lf 8043681238323460374586) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510288983) (lf 675621314274443284) (lf 6510288983) (lf 6510288983)) (lf 3547567)) (node (node (lf 14698373275) (lf 139646433148968) (lf 14698373275) (lf 14698373275)) (node (lf 106115691372719) (lf 1117002666804346952) (lf 106115691372719) (lf 106115691372719)) (node (lf 105785658223678075989245982) (lf 882806692101259286) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3350935)) (node (node (lf 11476983971) (lf 1144008871808516140) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276696404162) (lf 1035953265466703958) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1876169) (lf 7305703376888051138596) (lf 1876169) (lf 1876169)) (lf 3359091))) (node (node (node (lf 598021) (lf 837769595577647158) (lf 598021) (lf 598021)) (node (lf 7449468967) (lf 136354475212896) (lf 7449468967) (lf 7449468967)) (node (lf 101553310987325458780586000) (lf 1103500669920936016) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130791) (lf 936857586492899398) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 12482723880) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 1116994970223034426) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762026697) (lf 855785094202769428) (lf 136903762026697) (lf 136903762026697)) (lf 3260687)) (node (node (lf 12684796045) (lf 11543429164) (lf 12684796045) (lf 12684796045)) (node (lf 9371810785588483047582) (lf 8412697192288196706376) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 123709823844512) (lf 6272631660065350516762) (lf 123709823844512) (lf 123709823844512)) (lf 3457353)) (node (node (lf 1026915284114751620) (lf 12214517814) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035937878814244998) (lf 9372063005305799114848) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1957999) (lf 891802892481642532) (lf 1957999) (lf 1957999)) (lf 3441021))) (node (node (node (lf 9887797105876965343236) (lf 1144019867529101376) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 35737416605713) (lf 7822320307239519846454) (lf 35737416605713) (lf 35737416605713)) (node (lf 14698569923) (lf 7305577262904345001996) (lf 14698569923) (lf 14698569923)) (node (lf 1040507) (lf 7969885260326791331908) (lf 1040507) (lf 1040507))) (node (node (lf 1237015) (lf 1008906378532012072) (lf 1237015) (lf 1237015)) (node (lf 105015911276715) (lf 9371846814931498893376) (lf 105015911276715) (lf 105015911276715)) (node (lf 120410684874907) (lf 7969930269934786052116) (lf 120410684874907) (lf 120410684874907)) (lf 3227943)) (node (node (lf 6375596055) (lf 8043618180232095678508) (lf 6375596055) (lf 6375596055)) (node (lf 869299194305118384) (lf 123151745466444) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13134604257418382426148) (lf 6494001599448057430048) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3490133)) (node (node (lf 1035927981531652230) (lf 139650460008506) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13490512069) (lf 1103500666028621846) (lf 13490512069) (lf 13490512069)) (node (lf 17114718439) (lf 936849888703545382) (lf 17114718439) (lf 17114718439)) (lf 100059182333963))))) (node (node (node (node (node (lf 286725) (lf 123154362794024) (lf 286725) (lf 286725)) (node (lf 3288670245) (lf 119859653066816) (lf 3288670245) (lf 3288670245)) (node (lf 14564270277) (lf 1103490771094913056) (lf 14564270277) (lf 14564270277)) (node (lf 16040730801) (lf 7969876236634862157862) (lf 16040730801) (lf 16040730801))) (node (node (lf 774698310208405636) (lf 1026930672914726923) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 106114751783085) (lf 9150485880549023481910) (lf 106114751783085) (lf 106114751783085)) (node (lf 102762974726248130400632852) (lf 8781316788803793485836) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1711434936395595868) (lf 972885277960503364) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 47832446984211) (lf 1144016568389681192) (lf 47832446984211) (lf 47832446984211)) (node (lf 855787295844155546) (lf 1116998268757835840) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1810525) (lf 6125039690877872898070) (lf 1810525) (lf 1810525)) (lf 3522857)) (node (node (lf 10671579287) (lf 7379562415175108132908) (lf 10671579287) (lf 10671579287)) (node (lf 1597507) (lf 1117012562409111628) (lf 1597507) (lf 1597507)) (node (lf 15369543845) (lf 7305676353091263610912) (lf 15369543845) (lf 15369543845)) (lf 3440987))) (node (node (node (lf 1335431) (lf 12483354682) (lf 1335431) (lf 1335431)) (node (lf 24741897609229) (lf 704588) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162629) (lf 1103496269055787046) (lf 59928820162629) (lf 59928820162629)) (node (lf 2007251) (lf 882806693846089776) (lf 2007251) (lf 2007251))) (node (node (lf 1433759) (lf 126452897726550) (lf 1433759) (lf 1433759)) (node (lf 837769598262853778) (lf 8412724203990356328502) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 65427317907527) (lf 7969876222341210996748) (lf 65427317907527) (lf 65427317907527)) (lf 3162371)) (node (node (lf 1269787) (lf 136347495530536) (lf 1269787) (lf 1269787)) (node (lf 69823350956063) (lf 8486511185782886891584) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825498701915) (lf 828753600967917590) (lf 69825498701915) (lf 69825498701915)) (lf 3424567)) (node (node (lf 2617548835) (lf 94563771973676) (lf 2617548835) (lf 2617548835)) (node (lf 46734412128323) (lf 9371927890719907987540) (lf 46734412128323) (lf 46734412128323)) (node (lf 15503777959) (lf 972865486751203360) (lf 15503777959) (lf 15503777959)) (lf 3457381))) (node (node (node (lf 4630618117) (lf 15033171979) (lf 4630618117) (lf 4630618117)) (node (lf 846771849111306380) (lf 15301640278) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449731143) (lf 134706147819630) (lf 7449731143) (lf 7449731143)) (node (lf 8523817079) (lf 891817192172601406) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879456909) (lf 1117019160485757030) (lf 11879456909) (lf 11879456909)) (node (lf 105015642841239) (lf 1026922976333365306) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769429) (lf 7969714097152671875092) (lf 66526963769429) (lf 66526963769429)) (lf 3293449)) (node (node (lf 12684894363) (lf 1144037459110920232) (lf 12684894363) (lf 12684894363)) (node (lf 105015911309487) (lf 8412670170690432434248) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332689952801) (lf 7305766419586253045782) (lf 53332689952801) (lf 53332689952801)) (lf 3547567)) (node (node (lf 8338730055520019054755) (lf 9150593961442522431532) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026937276696404100) (lf 8412724223781565628506) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16040878251) (lf 909828290805055524) (lf 16040878251) (lf 16040878251)) (lf 3408249))) (node (node (node (lf 1138699) (lf 1026920777309929483) (lf 1138699) (lf 1138699)) (node (lf 16040468655) (lf 136354877866086) (lf 16040468655) (lf 16040468655)) (node (lf 15101206729) (lf 1071975466825269336) (lf 15101206729) (lf 15101206729)) (node (lf 1144050661371723958) (lf 972888582535184458) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 12013723795) (lf 704552) (lf 12013723795) (lf 12013723795)) (node (lf 16644513974) (lf 8412724206189379584058) (lf 16644513974) (lf 16644513974)) (node (lf 136354006204616) (lf 101165002637332) (lf 136354006204616) (lf 136354006204616)) (lf 3326231)) (node (node (lf 990895282853200012) (lf 136350985551916) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 175926223028256) (lf 9150593976835685220424) (lf 175926223028256) (lf 175926223028256)) (node (lf 13060754226330580041762) (lf 891813891624452122) (lf 13060754226330580041762) (lf 13060754226330580041762)) (lf 3391821)) (node (node (lf 30239724216359) (lf 139650191573046) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166964805) (lf 1103472078591655956) (lf 48933166964805) (lf 48933166964805)) (node (lf 13503584176538181550126) (lf 8781623046772594769956) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3383707)))) (node (node (node (node (lf 548875) (lf 136348502523944) (lf 548875) (lf 548875)) (node (lf 10994466657705893576714) (lf 136352327729216) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 99739700883462732043010058) (lf 134702523777060) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974947) (lf 7969930279830390702118) (lf 974947) (lf 974947))) (node (node (lf 9961593105864873607178) (lf 119852807847947) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 12953460909) (lf 1026920777310109750) (lf 12953460909) (lf 12953460909)) (node (lf 121510599237829) (lf 7969669056758351577100) (lf 121510599237829) (lf 121510599237829)) (node (lf 16376365244) (lf 972886377472131142) (lf 16376365244) (lf 16376365244))) (node (node (lf 86871553228934) (lf 1144019866924613672) (lf 86871553228934) (lf 86871553228934)) (node (lf 12685107373) (lf 9371900858127027437632) (lf 12685107373) (lf 12685107373)) (node (lf 6510321749) (lf 7305631311597431685142) (lf 6510321749) (lf 6510321749)) (lf 3326251)) (node (node (lf 4362346527) (lf 8043645201829859950636) (lf 4362346527) (lf 4362346527)) (node (lf 5033746499) (lf 1117015860944044108) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 882806692772347936) (lf 61029808136231) (lf 61029808136231)) (lf 3277151))) (node (node (node (lf 1597579) (lf 12885426187) (lf 1597579) (lf 1597579)) (node (lf 11068532857727317475340) (lf 15435874380) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827939109294114947084) (lf 134702523826218) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2023603) (lf 101166881685552) (lf 2023603) (lf 2023603))) (node (node (lf 1187857) (lf 139647305891926) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578662) (lf 9371981917422762115126) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1777753) (lf 6051207677487115059220) (lf 1777753) (lf 1777753)) (lf 3252619)) (node (node (lf 10404369013426501148682) (lf 1026937269984591912) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 96114251527134608856825886) (lf 9150620994035402981440) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 69825498701903) (lf 747680007824130070) (lf 69825498701903) (lf 69825498701903)) (lf 3391803)) (node (node (lf 6644097059) (lf 1144008871808434220) (lf 6644097059) (lf 6644097059)) (node (lf 55531042086981) (lf 8486529211176512684116) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870067985174806694) (lf 7305658340891777351716) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3162479))) (node (node (node (lf 11074183301) (lf 15436144742) (lf 11074183301) (lf 11074183301)) (node (lf 3288719399) (lf 123159932829786) (lf 3288719399) (lf 3288719399)) (node (lf 16040730831) (lf 1103496271069052996) (lf 16040730831) (lf 16040730831)) (node (lf 8523800679) (lf 891820490707484740) (lf 8523800679) (lf 8523800679))) (node (node (lf 14027202705) (lf 900814488306286632) (lf 14027202705) (lf 14027202705)) (node (lf 135802505322647) (lf 8043735281518988918842) (lf 135802505322647) (lf 135802505322647)) (node (lf 8120901717) (lf 828753600833699860) (lf 8120901717) (lf 8120901717)) (lf 3244301)) (node (node (lf 12684845197) (lf 1144050653250650152) (lf 12684845197) (lf 12684845197)) (node (lf 140200551866527) (lf 981894675970048072) (lf 140200551866527) (lf 140200551866527)) (node (lf 12986944728738332016672) (lf 882787996645490710) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3211591)) (node (node (lf 55528357404677) (lf 9371981911925203976236) (lf 55528357404677) (lf 55528357404677)) (node (lf 12027664488512367419458) (lf 9371972930014716657754) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 15973761194) (lf 1071957877390688292) (lf 15973761194) (lf 15973761194)) (lf 3506553))) (node (node (node (lf 614411) (lf 102263910137914) (lf 614411) (lf 614411)) (node (lf 12819226791) (lf 7379535399074901999670) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 6051198665889813790732) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583256) (lf 1071975470918910040) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7748434236364146507923) (lf 15435874344) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576050203) (lf 9371981919621785370682) (lf 34638576050203) (lf 34638576050203)) (node (lf 52233044189211) (lf 7674728321559367811092) (lf 52233044189211) (lf 52233044189211)) (lf 3293467)) (node (node (lf 2214846491) (lf 819749695282135084) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389105) (lf 116554004594764) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789603) (lf 6493992592248802672672) (lf 15369789603) (lf 15369789603)) (lf 3211601)) (node (node (lf 10847144907794660253730) (lf 116560715481146) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 5973286983) (lf 1103478675795738646) (lf 5973286983) (lf 5973286983)) (node (lf 1958095) (lf 828759099599880230) (lf 1958095) (lf 1958095)) (lf 9060024331)))) (node (node (node (node (lf 9518817198302440800260) (lf 900814492534374444) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 12550774955) (lf 13422477384) (lf 12550774955) (lf 12550774955)) (node (lf 13893198019) (lf 1103500666968145956) (lf 13893198019) (lf 13893198019)) (node (lf 1007699) (lf 855785095679164458) (lf 1007699) (lf 1007699))) (node (node (lf 1433745) (lf 981901273039798283) (lf 1433745) (lf 1433745)) (node (lf 1466419) (lf 8265096208204882935862) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406084) (lf 828752500785184780) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 14093884496544902529086)) (node (node (lf 2214780949) (lf 1026930672914726952) (lf 2214780949) (lf 2214780949)) (node (lf 1548461) (lf 1116998268757917760) (lf 1548461) (lf 1548461)) (node (lf 15101305051) (lf 6125057705276382412822) (lf 15101305051) (lf 15101305051)) (lf 3178801)) (node (node (lf 10625756967207516225552) (lf 900814488574951468) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15235326147) (lf 1144040757645852748) (lf 15235326147) (lf 15235326147)) (node (lf 13208400242012120989734) (lf 101165807943712) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3408225))) (node (node (node (lf 7158066364012550996100) (lf 622603) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292621) (lf 119860995244116) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 1103500667773452336) (lf 5436465227) (lf 5436465227)) (node (lf 1108019663920054450) (lf 7674728336952530599984) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5435957261) (lf 1144034161180262490) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091763) (lf 8412580091001303466042) (lf 105015777091763) (lf 105015777091763)) (node (lf 5973401685) (lf 7305586274501646270484) (lf 5973401685) (lf 5973401685)) (lf 3350935)) (node (node (lf 14698143899) (lf 123151745466408) (lf 14698143899) (lf 14698143899)) (node (lf 106115691405487) (lf 981894675969966152) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825364418639) (lf 7674638250666331865110) (lf 69825364418639) (lf 69825364418639)) (lf 3277119)) (node (node (lf 11476967587) (lf 9371900847131911159852) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182403) (lf 1117012562409111638) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892553) (lf 7010528450110397169700) (lf 1892553) (lf 1892553)) (lf 3309935))) (node (node (node (lf 1368199) (lf 16644137080) (lf 1368199) (lf 1368199)) (node (lf 4228243499) (lf 139652607492186) (lf 4228243499) (lf 4228243499)) (node (lf 1712209) (lf 1103500669249847366) (lf 1712209) (lf 1712209)) (node (lf 7986798647) (lf 107764488323140) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812111379) (lf 1116987273641295912) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925142) (lf 981886979388653626) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901705) (lf 747678908312502292) (lf 8120901705) (lf 8120901705)) (lf 3162383)) (node (node (lf 14832378005) (lf 109962706092076) (lf 14832378005) (lf 14832378005)) (node (lf 9371810785588751548590) (lf 1117002666804428872) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 123709890896033) (lf 891795195900248086) (lf 123709890896033) (lf 123709890896033)) (lf 3342663)) (node (node (lf 125905692565637) (lf 109963377180726) (lf 125905692565637) (lf 125905692565637)) (node (lf 127007486189767) (lf 9371972933313251541088) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315693645) (lf 7305793448880598712356) (lf 7315693645) (lf 7315693645)) (lf 3375485))) (node (node (node (lf 1663115) (lf 900825487650652224) (lf 1663115) (lf 1663115)) (node (lf 26941189365801) (lf 8043645207327418089526) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698586323) (lf 828743704692031500) (lf 14698586323) (lf 14698586323)) (node (lf 136905775325369) (lf 7969930293024530235454) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14295408787) (lf 864791188308672552) (lf 14295408787) (lf 14295408787)) (node (lf 11585104749883086422042) (lf 8043681241621995257920) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584825608357357895706) (lf 891794096388620308) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3227941)) (node (node (lf 4228112411) (lf 7379535393577343860780) (lf 4228112411) (lf 4228112411)) (node (lf 106115557171361) (lf 1117009263874179148) (lf 106115557171361) (lf 106115557171361)) (node (lf 1876069) (lf 7969732118148251156512) (lf 1876069) (lf 1876069)) (lf 3375445)) (node (node (lf 819750800901554310) (lf 125356808634426) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5973352521) (lf 1103489670912180246) (lf 5973352521) (lf 5973352521)) (node (lf 16040911023) (lf 882806693175001126) (lf 16040911023) (lf 16040911023)) (lf 327691)))) (node (node (node (node (lf 1335429) (lf 1026915279751708683) (lf 1335429) (lf 1335429)) (node (lf 6862972516324592599178) (lf 126457259802696) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921925) (lf 134702523793446) (lf 44535388921925) (lf 44535388921925)) (node (lf 679987) (lf 7969849217236121141290) (lf 679987) (lf 679987))) (node (node (lf 1695883) (lf 119855827861590) (lf 1695883) (lf 1695883)) (node (lf 12282388643) (lf 1008906378532274230) (lf 12282388643) (lf 12282388643)) (node (lf 52232775720983) (lf 891813890684928012) (lf 52232775720983) (lf 52232775720983)) (lf 17114775790)) (node (node (lf 270357) (lf 5771984936) (lf 270357) (lf 270357)) (node (lf 35738356244511) (lf 8486484164185122619456) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843421) (lf 7305649325995941199894) (lf 1843421) (lf 1843421)) (lf 3309873)) (node (node (lf 15100813457) (lf 8265042159511796252716) (lf 15100813457) (lf 15100813457)) (node (lf 14161633475) (lf 1117009263874195540) (lf 14161633475) (lf 14161633475)) (node (lf 16577847527) (lf 7674737335355692335136) (lf 16577847527) (lf 16577847527)) (lf 3309923))) (node (node (node (lf 303109) (lf 704523) (lf 303109) (lf 303109)) (node (lf 103915460010125) (lf 136353669906516) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302214727) (lf 134703463465030) (lf 5302214727) (lf 5302214727)) (node (lf 2040053) (lf 891809489551409200) (lf 2040053) (lf 2040053))) (node (node (lf 3288604689) (lf 1117015860944044043) (lf 3288604689) (lf 3288604689)) (node (lf 135802505339063) (lf 9371846811632964010042) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526426882121) (lf 7305604288900155785236) (lf 66526426882121) (lf 66526426882121)) (lf 3383707)) (node (node (lf 120409073868947) (lf 1008926169741606952) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691372703) (lf 1144024264971223112) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843297) (lf 891813891356016662) (lf 1843297) (lf 1843297)) (lf 3375425)) (node (node (lf 12013854883) (lf 8412697176895033917484) (lf 12013854883) (lf 12013854883)) (node (lf 954873085387358340) (lf 1144039658134208598) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16711983305) (lf 7969786163542802956324) (lf 16711983305) (lf 16711983305)) (lf 3391859))) (node (node (node (lf 335889) (lf 900819990092513334) (lf 335889) (lf 335889)) (node (lf 7449600047) (lf 139653010145376) (lf 7449600047) (lf 7449600047)) (node (lf 12396576851988690042896) (lf 134704133816400) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712130743) (lf 972886383511928902) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 12885426216) (lf 10403094675) (lf 10403094675)) (node (lf 136902151184567) (lf 8265123232001670463546) (lf 136902151184567) (lf 136902151184567)) (node (lf 136904298930377) (lf 882806691967041556) (lf 136904298930377) (lf 136904298930377)) (lf 3293455)) (node (node (lf 14832279693) (lf 119858310889516) (lf 14832279693) (lf 14832279693)) (node (lf 9371806279240076607646) (lf 8486484168583169130568) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 123709823778976) (lf 6493992588950267789338) (lf 123709823778976) (lf 123709823778976)) (lf 3490121)) (node (node (lf 125355399856260) (lf 119858981978166) (lf 125355399856260) (lf 125355399856260)) (node (lf 1035941177416278150) (lf 9372063008604333998182) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 69826438291535) (lf 8781541981979301953572) (lf 69826438291535) (lf 69826438291535)) (lf 3473789))) (node (node (node (lf 81000834017446539126980612) (lf 109960223178824) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91880723694654925561987088) (lf 900819986804178998) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698569875) (lf 7453151215494289850380) (lf 14698569875) (lf 14698569875)) (node (lf 1007707) (lf 891820484667686980) (lf 1007707) (lf 1007707))) (node (node (lf 3691175955) (lf 1035927976698888232) (lf 3691175955) (lf 3691175955)) (node (lf 105015911211163) (lf 105558888251456) (lf 105015911211163) (lf 105015911211163)) (node (lf 120960977617098) (lf 936830092662407188) (lf 120960977617098) (lf 120960977617098)) (lf 3260711)) (node (node (lf 6375858207) (lf 8264979109117012951084) (lf 6375858207) (lf 6375858207)) (node (lf 869299194305118368) (lf 136347495612492) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13134604253569890156580) (lf 828753601639006240) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3359063)) (node (node (lf 8486322024707295297670) (lf 109964048269376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119311039013063) (lf 134700241502230) (lf 119311039013063) (lf 119311039013063)) (node (lf 17114718415) (lf 972878685722574886) (lf 17114718415) (lf 17114718415)) (lf 102263909990440))))) (node (node (node (node (node (lf 548869) (lf 123151745089547) (lf 548869) (lf 548869)) (node (lf 1333091880732508196) (lf 123158187999296) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14564335817) (lf 1103473179177041956) (lf 14564335817) (lf 14564335817)) (node (lf 1712305) (lf 7674737338654227218470) (lf 1712305) (lf 1712305))) (node (node (lf 253969) (lf 1035937874518523976) (lf 253969) (lf 253969)) (node (lf 11879702701) (lf 9371846809433940754486) (lf 11879702701) (lf 11879702701)) (node (lf 102762974726246480931749908) (lf 5903633720499123699724) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007261) (lf 8781623064364780814404) (lf 2007261) (lf 2007261))) (node (node (lf 10256777044239291965458) (lf 105558888153128) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 846779546229620890) (lf 1144019866924712000) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6510321755) (lf 6493974572352735019030) (lf 6510321755) (lf 6510321755)) (lf 3195179)) (node (node (lf 12819095707) (lf 864785691555921964) (lf 12819095707) (lf 12819095707)) (node (lf 4765294659) (lf 1144034160575987788) (lf 4765294659) (lf 4765294659)) (node (lf 1099004218327990436) (lf 7305703374689027883040) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3490139))) (node (node (node (lf 1597575) (lf 12482723851) (lf 1597575) (lf 1597575)) (node (lf 26941055082509) (lf 14630469708) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 1103500667102363686) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007219) (lf 891813893100847152) (lf 2007219) (lf 2007219))) (node (node (lf 1695903) (lf 136348502523990) (lf 1695903) (lf 1695903)) (node (lf 1499191) (lf 9150593966940080570422) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 7969885229540465754124) (lf 52232641372183) (lf 52232641372183)) (lf 3187075)) (node (node (lf 50031738740763) (lf 139646433067048) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823216705591) (lf 9150593972437638709312) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690001999) (lf 7305658333195195957270) (lf 53332690001999) (lf 53332690001999)) (lf 3473719)) (node (node (lf 2885984291) (lf 981879282807177260) (lf 2885984291) (lf 2885984291)) (node (lf 46734412161093) (lf 8412724220483030745172) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143526599) (lf 6272640672762163413028) (lf 131407143526599) (lf 131407143526599)) (lf 3506533))) (node (node (node (lf 10000375941) (lf 15033524320) (lf 10000375941) (lf 10000375941)) (node (lf 846773498580074636) (lf 15435874390) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449862223) (lf 1103500668712976446) (lf 7449862223) (lf 7449862223)) (node (lf 8121147495) (lf 936853188446388286) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940557) (lf 1144050653854679160) (lf 14026940557) (lf 14026940557)) (node (lf 100617327796375) (lf 1035930175722324026) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288981) (lf 720657310548230164) (lf 6510288981) (lf 6510288981)) (lf 3326217)) (node (node (lf 14832378011) (lf 1144039658134208552) (lf 14832378011) (lf 14832378011)) (node (lf 105015911309471) (lf 8486457146985404858440) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332287299617) (lf 7305793441184017317910) (lf 53332287299617) (lf 53332287299617)) (lf 3195205)) (node (node (lf 1351717) (lf 9371954890327439704108) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 9150593986731289870426) (lf 1630279) (lf 1630279)) (node (lf 16040681643) (lf 936849888569327652) (lf 16040681643) (lf 16040681643)) (lf 3424633))) (node (node (node (lf 106507) (lf 1116992772206690358) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 139653412798566) (lf 11745452199) (lf 11745452199)) (node (lf 14027399313) (lf 5534689831825006821388) (lf 14027399313) (lf 14027399313)) (node (lf 2039929) (lf 972891881070067792) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 14630469672) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261814) (lf 9150593969139103825978) (lf 136352328261814) (lf 136352328261814)) (node (lf 136354476007624) (lf 7305766418486741418004) (lf 136354476007624) (lf 136354476007624)) (lf 3490073)) (node (node (lf 990895282450497676) (lf 139649520484396) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 175926222913568) (lf 9371954905720602493000) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504023779) (lf 936849887898239002) (lf 15504023779) (lf 15504023779)) (lf 3457357)) (node (node (lf 56628540153895) (lf 105565599039546) (lf 56628540153895) (lf 56628540153895)) (node (lf 4899528773) (lf 134702523645972) (lf 4899528773) (lf 4899528773)) (node (lf 13503584176538181550126) (lf 1071946878650400804) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3408255)))) (node (node (node (node (lf 286739) (lf 11543085067) (lf 286739) (lf 286739)) (node (lf 10994520702000933650442) (lf 139650862661696) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12175202411205714526218) (lf 1103489671851704356) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 974931) (lf 972868785286086694) (lf 974931) (lf 974931))) (node (node (lf 1187979) (lf 125353654517836) (lf 1187979) (lf 1187979)) (node (lf 11879686289) (lf 1035927976699068470) (lf 11879686289) (lf 11879686289)) (node (lf 121510599237781) (lf 6051225687487578062860) (lf 121510599237781) (lf 121510599237781)) (node (lf 2089087) (lf 972891875030270032) (lf 2089087) (lf 2089087))) (node (node (lf 100065692762246) (lf 109956263641128) (lf 100065692762246) (lf 100065692762246)) (node (lf 1548475) (lf 981890277923536960) (lf 1548475) (lf 1548475)) (node (lf 6510321741) (lf 7674566193072293806102) (lf 6510321741) (lf 6510321741)) (lf 3391789)) (node (node (lf 4362346513) (lf 8265006130714777223212) (lf 4362346513) (lf 4362346513)) (node (lf 13356277955) (lf 1144037459110920268) (lf 13356277955) (lf 13356277955)) (node (lf 13208400242012121219142) (lf 891813892027105312) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3318163))) (node (node (node (lf 1335443) (lf 13422878792) (lf 1335443) (lf 1335443)) (node (lf 11068532859376786243596) (lf 16643981388) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 100344827939107644646129676) (lf 1103489672657010736) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859795) (lf 1071957878195994672) (lf 1859795) (lf 1859795))) (node (node (lf 139277) (lf 1008926169741606923) (lf 139277) (lf 139277)) (node (lf 11437512784544503578646) (lf 7379562422871689527354) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287348821) (lf 6124994653782087483412) (lf 53332287348821) (lf 53332287348821)) (lf 3260675)) (node (node (lf 85232590957989897410068490) (lf 1035944469373550632) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96114251527134608588390430) (lf 9371981922920320254016) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 69825498701855) (lf 7305676347593705472022) (lf 69825498701855) (lf 69825498701855)) (lf 3440955)) (node (node (lf 3422904355) (lf 954857684774584364) (lf 3422904355) (lf 3422904355)) (node (lf 46734412128261) (lf 9371972926716181774420) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892581) (lf 7969741127546529169444) (lf 1892581) (lf 1892581)) (lf 3244399))) (node (node (node (lf 13221666949) (lf 15435874315) (lf 13221666949) (lf 13221666949)) (node (lf 4228259887) (lf 125358956118106) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 1103500669115629636) (lf 13893198023) (lf 13893198023)) (node (lf 8523800663) (lf 909834889216999492) (lf 8523800663) (lf 8523800663))) (node (node (lf 936845490254913676) (lf 94563100622888) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 135801968320663) (lf 8412670162993851039802) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769417) (lf 7305658332095684329492) (lf 66526963769417) (lf 66526963769417)) (lf 3260685)) (node (node (lf 14832328845) (lf 100067101294636) (lf 14832328845) (lf 14832328845)) (node (lf 140200551833775) (lf 1008916274136924232) (lf 140200551833775) (lf 140200551833775)) (node (lf 12986944727638820388896) (lf 7453376400973216923670) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3227975)) (node (node (lf 10773096719422698307588) (lf 9372062976718496792620) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12027736546106405347394) (lf 9150621008329054142554) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 15973564586) (lf 7674701308757696561188) (lf 15973564586) (lf 15973564586)) (lf 3539321))) (node (node (node (lf 1155211) (lf 1008908577555300363) (lf 1155211) (lf 1155211)) (node (lf 16040452263) (lf 8486340043499488362550) (lf 16040452263) (lf 16040452263)) (node (lf 5839167571) (lf 6124985642184786214924) (lf 5839167571) (lf 5839167571)) (node (lf 206716307144792) (lf 7674728344649111994430) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1220629) (lf 16643981352) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909034) (lf 9372062984415078187066) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 52232909840411) (lf 7453376399873705295892) (lf 52232909840411) (lf 52232909840411)) (lf 3326235)) (node (node (lf 4228128799) (lf 819749695953223724) (lf 4228128799) (lf 4228128799)) (node (lf 106115691389089) (lf 981901273039798348) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892579) (lf 828752502127362080) (lf 1892579) (lf 1892579)) (lf 3244369)) (node (node (lf 10847144912192706764834) (lf 12482953274) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 48933703852101) (lf 134702523662358) (lf 48933703852101) (lf 48933703852101)) (node (lf 1958063) (lf 7305703377987562766374) (lf 1958063) (lf 1958063)) (lf 1105931)))) (node (node (node (node (lf 1106053) (lf 94567328825388) (lf 1106053) (lf 1106053)) (node (lf 11745452195) (lf 119860189937736) (lf 11745452195) (lf 11745452195)) (node (lf 14698537163) (lf 134701181026340) (lf 14698537163) (lf 14698537163)) (node (lf 1007667) (lf 936849888971980842) (lf 1007667) (lf 1007667))) (node (node (lf 1695889) (lf 981901276328181844) (lf 1695889) (lf 1695889)) (node (lf 3959873587) (lf 8412670160794827784246) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834406036) (lf 828753600296828940) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 14093884496544902398014)) (node (node (lf 188437) (lf 1117002666804314152) (lf 188437) (lf 188437)) (node (lf 1564735) (lf 1144019866924793920) (lf 1564735) (lf 1564735)) (node (lf 14832853205) (lf 6272631657866327261206) (lf 14832853205) (lf 14832853205)) (lf 3211569)) (node (node (lf 12953329823) (lf 7822320301741961707564) (lf 12953329823) (lf 12953329823)) (node (lf 13624729795) (lf 1144050653250650188) (lf 13624729795) (lf 13624729795)) (node (lf 16040911075) (lf 7969849211738563002400) (lf 16040911075) (lf 16040911075)) (lf 3440993))) (node (node (node (lf 1089541) (lf 14228185172) (lf 1089541) (lf 1089541)) (node (lf 103915460059301) (lf 123159530176596) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436465223) (lf 134701986332720) (lf 5436465223) (lf 5436465223)) (node (lf 991349) (lf 7969876242132420296752) (lf 991349) (lf 991349))) (node (node (lf 270353) (lf 1144034161448697946) (lf 270353) (lf 270353)) (node (lf 101717107957927) (lf 8486367067296275890234) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348809) (lf 7674521155976508391444) (lf 53332287348809) (lf 53332287348809)) (lf 3449251)) (node (node (lf 12550627475) (lf 125351037157416) (lf 12550627475) (lf 12550627475)) (node (lf 106115691405471) (lf 1008916274136842312) (lf 106115691405471) (lf 106115691405471)) (node (lf 69825364418591) (lf 7969786155846221561878) (lf 69825364418591) (lf 69825364418591)) (lf 3309887)) (node (node (lf 12013838499) (lf 981879282807259180) (lf 12013838499) (lf 12013838499)) (node (lf 117111478853765) (lf 1026943867054456918) (lf 117111478853765) (lf 117111478853765)) (node (lf 16711999689) (lf 828759099465662500) (lf 16711999689) (lf 16711999689)) (lf 3342703))) (node (node (node (lf 1630343) (lf 17046757502) (lf 1630343) (lf 1630343)) (node (lf 7449468971) (lf 125359358771296) (lf 7449468971) (lf 7449468971)) (node (lf 53331750412361) (lf 972886379418288198) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986667575) (lf 1071964475802632260) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812127763) (lf 1144008871808172072) (lf 1812127763) (lf 1812127763)) (node (lf 9076626847213796245654) (lf 1008908577555529786) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622493385) (lf 7305703368091958116372) (lf 123709622493385) (lf 123709622493385)) (lf 3211535)) (node (node (lf 12684894349) (lf 11543347244) (lf 12684894349) (lf 12684894349)) (node (lf 9371810785588751548574) (lf 1144024264971305032) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 123709622460577) (lf 7969930271034297679894) (lf 123709622460577) (lf 123709622460577)) (lf 3408201)) (node (node (lf 94569074278532) (lf 12214435894) (lf 94569074278532) (lf 94569074278532)) (node (lf 927851487757353094) (lf 9150621011627589025888) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7315693613) (lf 7674737337554715590692) (lf 7315693613) (lf 7315693613)) (lf 3391869))) (node (node (node (lf 1155085) (lf 105562176667712) (lf 1155085) (lf 1155085)) (node (lf 35737416622125) (lf 8486367065097252634678) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916739) (lf 7010429357724455305228) (lf 14295916739) (lf 14295916739)) (node (lf 16711884985) (lf 972881979425620030) (lf 16711884985) (lf 16711884985))) (node (node (lf 14295408773) (lf 100061329932328) (lf 14295408773) (lf 14295408773)) (node (lf 105016045559979) (lf 8265042170506912530496) (lf 105016045559979) (lf 105016045559979)) (node (lf 104576584816600607743361050) (lf 8781541973183208931348) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3162407)) (node (node (lf 6375596059) (lf 837764093791649836) (lf 6375596059) (lf 6375596059)) (node (lf 106115557105825) (lf 1144030862041055308) (lf 106115557105825) (lf 106115557105825)) (node (lf 55531981545509) (lf 738678306127511584) (lf 55531981545509) (lf 55531981545509)) (lf 3391829)) (node (node (lf 1035923583015338118) (lf 126456320278586) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12101460473106039095364) (lf 1103490770423824406) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 17114718415) (lf 891813892429758502) (lf 17114718415) (lf 17114718415)) (lf 1138728)))) (node (node (node (node (lf 1597573) (lf 12214919222) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 136352864600136) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 101166210834470) (lf 44535388921869) (lf 44535388921869)) (node (lf 111830139851395718072385586) (lf 7969885246033140170794) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1302663) (lf 119856096297046) (lf 1302663) (lf 1302663)) (node (lf 12282388627) (lf 1035927976699150390) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 936849886958714892) (lf 48934106488855) (lf 48934106488855)) (lf 140204243271870)) (node (node (lf 729109) (lf 119852807847976) (lf 729109) (lf 729109)) (node (lf 69823350956091) (lf 9150566950839874437184) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810645) (lf 7674584207470803320854) (lf 1810645) (lf 1810645)) (lf 3326257)) (node (node (lf 15101075617) (lf 9150485875051465343020) (lf 15101075617) (lf 15101075617)) (node (lf 15235375299) (lf 8265123246295321624660) (lf 15235375299) (lf 15235375299)) (node (lf 16040911047) (lf 7969885240535582031904) (lf 16040911047) (lf 16040911047)) (lf 3375461))) (node (node (node (lf 565253) (lf 14630838362) (lf 565253) (lf 565253)) (node (lf 846773498580123812) (lf 139652204838996) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6375989323) (lf 134704134553680) (lf 6375989323) (lf 6375989323)) (node (lf 2007269) (lf 7969930285327948841008) (lf 2007269) (lf 2007269))) (node (node (lf 5436088337) (lf 1144037459715145824) (lf 5436088337) (lf 5436088337)) (node (lf 101717107859607) (lf 102260353368122) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401673) (lf 828750302298767380) (lf 5973401673) (lf 5973401673)) (lf 3178761)) (node (node (lf 8043618172539877081226) (lf 1026940568519524392) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200686117047) (lf 954873077937373256) (lf 140200686117047) (lf 140200686117047)) (node (lf 53332690051161) (lf 936849887629803542) (lf 53332690051161) (lf 53332690051161)) (lf 3408193)) (node (node (lf 15235080355) (lf 9371927868729675431980) (lf 15235080355) (lf 15235080355)) (node (lf 1026930679425286276) (lf 1117019159478976598) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2040009) (lf 855785095276511268) (lf 2040009) (lf 2040009)) (lf 3473779))) (node (node (node (lf 598033) (lf 954863185889493046) (lf 598033) (lf 598033)) (node (lf 11879702699) (lf 126459138850916) (lf 11879702699) (lf 11879702699)) (node (lf 12396644407632502259728) (lf 1103512764549021776) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17114783975) (lf 108863999950918) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013707411) (lf 13422362664) (lf 12013707411) (lf 12013707411)) (node (lf 12886417590) (lf 8412697184591615311930) (lf 12886417590) (lf 12886417590)) (node (lf 1117015867454554312) (lf 891813891221798932) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3326223)) (node (node (lf 846764701211852940) (lf 123156845821996) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1581121) (lf 9150566955237920948296) (lf 1581121) (lf 1581121)) (node (lf 1013430876934635680) (lf 828752501724708890) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3162443)) (node (node (lf 1026915284114751620) (lf 123157516910646) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035941177349128326) (lf 1103463281961631756) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 69826438291503) (lf 7969930278730879074340) (lf 69826438291503) (lf 69826438291503)) (lf 3506557))) (node (node (node (lf 9887797121270329483274) (lf 981894675969933323) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11215841098488869093392) (lf 8043681236124437119030) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 981901281160872082) (lf 7674512144379207122956) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1007675) (lf 7969903274725300846660) (lf 1007675) (lf 1007675))) (node (node (lf 5838659603) (lf 1144014369366392872) (lf 5838659603) (lf 5838659603)) (node (lf 102816351084699) (lf 981890277923455040) (lf 102816351084699) (lf 102816351084699)) (node (lf 120960977617050) (lf 972858889681436692) (lf 120960977617050) (lf 120960977617050)) (lf 3309863)) (node (node (lf 10805829787) (lf 8412553061706957799468) (lf 10805829787) (lf 10805829787)) (node (lf 869299194305052832) (lf 139646433149004) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 13134604257418382180388) (lf 7305658338692754096160) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3424599)) (node (node (lf 26940786663461) (lf 12885524544) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027399367) (lf 134702523695130) (lf 14027399367) (lf 14027399367)) (node (lf 17114718383) (lf 101166210596902) (lf 17114718383) (lf 17114718383)) (lf 109960223064104))))) (node (node (node (node (node (lf 155659) (lf 126452897726504) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 125357211287616) (lf 1400875) (lf 1400875)) (node (lf 972891882211819716) (lf 1103475378200330276) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 15973613744) (lf 7969885243834116915238) (lf 15973613744) (lf 15973613744))) (node (node (lf 647199) (lf 1117002667811340360) (lf 647199) (lf 647199)) (node (lf 12953460911) (lf 954863182198439990) (lf 12953460911) (lf 12953460911)) (node (lf 102762974726248130400518164) (lf 7305586270103599759372) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007229) (lf 7969930297422576746566) (lf 2007229) (lf 2007229))) (node (node (lf 100615985488019) (lf 981890277923356712) (lf 100615985488019) (lf 100615985488019)) (node (lf 855786745484361882) (lf 954868679890862144) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6241869909) (lf 828750302432985110) (lf 6241869909) (lf 6241869909)) (lf 3260715)) (node (node (lf 12819095703) (lf 7822284272944942678060) (lf 12819095703) (lf 12819095703)) (node (lf 5033730115) (lf 1026943867054456908) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 7969786161343779700768) (lf 1892455) (lf 1892455)) (lf 3277149))) (node (node (node (lf 1204363) (lf 12483387450) (lf 1204363) (lf 1204363)) (node (lf 11068532859376786292772) (lf 15033172044) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 51132727140365) (lf 972868787232243750) (lf 51132727140365) (lf 51132727140365)) (node (lf 2023651) (lf 936849889374634032) (lf 2023651) (lf 2023651))) (node (node (lf 1695919) (lf 139647037456470) (lf 1695919) (lf 1695919)) (node (lf 34638307581975) (lf 8486529194683838267446) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151174) (lf 7969930265536739541004) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3195139)) (node (node (lf 10404224882845061103626) (lf 116554004594728) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 69823216705567) (lf 9371954901322555981888) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825498701911) (lf 7674593214670058078230) (lf 69825498701911) (lf 69825498701911)) (lf 3522871)) (node (node (lf 2886000675) (lf 1008900880974053420) (lf 2886000675) (lf 2886000675)) (node (lf 55530505183301) (lf 9150593983432754987092) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805726941383) (lf 828753601907441700) (lf 135805726941383) (lf 135805726941383)) (lf 3539301))) (node (node (node (lf 11074117765) (lf 15301640203) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 16643981398) (lf 1433647) (lf 1433647)) (node (lf 14027448523) (lf 972881981371777086) (lf 14027448523) (lf 14027448523)) (node (lf 8121147479) (lf 972881985465417790) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879587985) (lf 837764092583575592) (lf 11879587985) (lf 11879587985)) (node (lf 105015642742935) (lf 1144016568389828666) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426865737) (lf 7305649324896429572116) (lf 66526426865737) (lf 66526426865737)) (lf 3178765)) (node (node (lf 12684845205) (lf 1117019159478976552) (lf 12684845205) (lf 12684845205)) (node (lf 140200551866551) (lf 9150539933640156676168) (lf 140200551866551) (lf 140200551866551)) (node (lf 12986944728738600517712) (lf 7674728322658879438870) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3342661)) (node (node (lf 55528357404707) (lf 9150611975841031946284) (lf 55528357404707) (lf 55528357404707)) (node (lf 47833655337027) (lf 9371954915616207143002) (lf 47833655337027) (lf 47833655337027)) (node (lf 15235375275) (lf 972878685588357156) (lf 15235375275) (lf 15235375275)) (lf 3449251))) (node (node (node (lf 221195) (lf 1144014369970962486) (lf 221195) (lf 221195)) (node (lf 12819226795) (lf 139654620758136) (lf 12819226795) (lf 12819226795)) (node (lf 15101206673) (lf 5682263784414951669772) (lf 15101206673) (lf 15101206673)) (node (lf 1693419988264583256) (lf 114361558089808) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12013756563) (lf 15033172008) (lf 12013756563) (lf 12013756563)) (node (lf 16644571321) (lf 9371972912422530613306) (lf 16644571321) (lf 16644571321)) (node (lf 1117015867454554312) (lf 7969849205141493235732) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3195163)) (node (node (lf 990895282853150860) (lf 7084369473998944649260) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 106115691421873) (lf 9150620998433449492552) (lf 106115691421873) (lf 106115691421873)) (node (lf 1876195) (lf 101165405290522) (lf 1876195) (lf 1876195)) (lf 3490125)) (node (node (lf 56628540137507) (lf 109963645616186) (lf 56628540137507) (lf 56628540137507)) (node (lf 48933703852103) (lf 720658411603361814) (lf 48933703852103) (lf 48933703852103)) (node (lf 1958119) (lf 828755801064947750) (lf 1958119) (lf 1958119)) (lf 3441023)))) (node (node (node (node (lf 548883) (lf 11543863340) (lf 548883) (lf 548883)) (node (lf 11745468587) (lf 13422395464) (lf 11745468587) (lf 11745468587)) (node (lf 12175256455500821782538) (lf 1103490771363348516) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 974899) (lf 8781623047872106397734) (lf 974899) (lf 974899))) (node (node (lf 1187975) (lf 116557292945492) (lf 1187975) (lf 1187975)) (node (lf 12953460881) (lf 1116992771199696950) (lf 12953460881) (lf 12953460881)) (node (lf 119311307415701) (lf 7305631306099873546252) (lf 119311307415701) (lf 119311307415701)) (lf 69826438225983)) (node (node (lf 100066162565254) (lf 954873077803057192) (lf 100066162565254) (lf 100066162565254)) (node (lf 12953559213) (lf 1008911876090413120) (lf 12953559213) (lf 12953559213)) (node (lf 6241820749) (lf 7969714098252183502870) (lf 6241820749) (lf 6241820749)) (lf 3457325)) (node (node (lf 6510092321) (lf 8486367059599694495788) (lf 6510092321) (lf 6510092321)) (node (lf 13624713411) (lf 1117018059967332428) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012121219110) (lf 936849888300892192) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3342687))) (node (node (node (lf 1597587) (lf 13422362635) (lf 1597587) (lf 1597587)) (node (lf 97318390292645) (lf 17046683724) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114897932) (lf 1103490772168654896) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1859763) (lf 7969849220534656024624) (lf 1859763) (lf 1859763))) (node (node (lf 2214731789) (lf 1008926172627337306) (lf 2214731789) (lf 2214731789)) (node (lf 11437512780695877238806) (lf 864793388808405050) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48934106603593) (lf 828744804740546580) (lf 48934106603593) (lf 48934106603593)) (lf 3293443)) (node (node (lf 10671579283) (lf 1117009263874179112) (lf 10671579283) (lf 10671579283)) (node (lf 96114251522628260181950494) (lf 9372062987713613070400) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 52232909938767) (lf 765694406333644822) (lf 52232909938767) (lf 52232909938767)) (lf 3522875)) (node (node (lf 6644129827) (lf 8043735273822407524396) (lf 6644129827) (lf 6644129827)) (node (lf 97926681079912863791333380) (lf 9372062998708729348180) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16711999717) (lf 747687704405524516) (lf 16711999717) (lf 16711999717)) (lf 3260783))) (node (node (node (lf 13221798021) (lf 16644104312) (lf 13221798021) (lf 13221798021)) (node (lf 7449485359) (lf 126458467762266) (lf 7449485359) (lf 7449485359)) (node (lf 16040714443) (lf 972885279906660420) (lf 16040714443) (lf 16040714443)) (node (lf 8523800631) (lf 936856486981271620) (lf 8523800631) (lf 8523800631))) (node (node (lf 1204243) (lf 94563771711528) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 9150539925943575281722) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288969) (lf 7674593213570546450452) (lf 6510288969) (lf 6510288969)) (lf 3293453)) (node (node (lf 10805747853) (lf 102266124582956) (lf 10805747853) (lf 10805747853)) (node (lf 140200551833759) (lf 1026930672914841672) (lf 140200551833759) (lf 140200551833759)) (node (lf 123709890961617) (lf 7674737329858134196246) (lf 123709890961617) (lf 123709890961617)) (lf 3260743)) (node (node (lf 10773348921001831055364) (lf 102266795671606) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12027736550504854519879) (lf 9372063002007264231514) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 15168258218) (lf 7969849213937586257956) (lf 15168258218) (lf 15168258218)) (lf 3187075))) (node (node (node (lf 1269899) (lf 1026922978950807610) (lf 1269899) (lf 1269899)) (node (lf 16040583343) (lf 7379562420672666271798) (lf 16040583343) (lf 16040583343)) (node (lf 6107603027) (lf 6272559594774731063308) (lf 6107603027) (lf 6107603027)) (node (lf 16712130777) (lf 7674737351848366751806) (lf 16712130777) (lf 16712130777))) (node (node (lf 5704425491) (lf 17046683688) (lf 5704425491) (lf 5704425491)) (node (lf 11585104751532957909018) (lf 7822320312737077985344) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825608357357961290) (lf 7674737328758622568468) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3277089)) (node (node (lf 6375612447) (lf 8412535047308448284716) (lf 6375612447) (lf 6375612447)) (node (lf 106115691323553) (lf 1008922871206674508) (lf 106115691323553) (lf 106115691323553)) (node (lf 1859779) (lf 7010501426313609642016) (lf 1859779) (lf 1859779)) (lf 3293521)) (node (node (lf 10847144912193109426215) (lf 119859250413626) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 5436416069) (lf 101165137092630) (lf 5436416069) (lf 5436416069)) (node (lf 17114718439) (lf 7969786164642314584102) (lf 17114718439) (lf 17114718439)) (lf 94567060045864)))) (node (node (node (node (lf 1138821) (lf 981879282806915083) (lf 1138821) (lf 1138821)) (node (lf 12550791339) (lf 123158724870216) (lf 12550791339) (lf 12550791339)) (node (lf 14698504387) (lf 1103478676869480486) (lf 14698504387) (lf 14698504387)) (node (lf 811091) (lf 972878685991010346) (lf 811091) (lf 811091))) (node (node (lf 1302667) (lf 1008922874092453972) (lf 1302667) (lf 1302667)) (node (lf 3959840787) (lf 9150539923744552026166) (lf 3959840787) (lf 3959840787)) (node (lf 9003002017000365523092) (lf 828755799320117260) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 14093884496544365527102)) (node (node (lf 270359) (lf 1144024264971190312) (lf 270359) (lf 270359)) (node (lf 35738356244535) (lf 8265123235300205346880) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810651) (lf 6493992586751244533782) (lf 1810651) (lf 1810651)) (lf 3244337)) (node (node (lf 15100813471) (lf 900814489246040108) (lf 15100813471) (lf 15100813471)) (node (lf 14161600707) (lf 981901273039814740) (lf 14161600707) (lf 14161600707)) (node (lf 15504007367) (lf 7305793446681575456800) (lf 15504007367) (lf 15504007367)) (lf 3490145))) (node (node (node (lf 106501) (lf 14227767307) (lf 106501) (lf 106501)) (node (lf 95119232770189) (lf 125358553464916) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376005711) (lf 134702926594110) (lf 6376005711) (lf 6376005711)) (node (lf 958565) (lf 7674737344151785357360) (lf 958565) (lf 958565))) (node (node (lf 401425) (lf 1035951068658057312) (lf 401425) (lf 401425)) (node (lf 105015777091751) (lf 900822185827434554) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769431) (lf 7969669061156398088212) (lf 66526963769431) (lf 66526963769431)) (lf 3514795)) (node (node (lf 14698111123) (lf 136347495612456) (lf 14698111123) (lf 14698111123)) (node (lf 140200686117051) (lf 1026930672914759752) (lf 140200686117051) (lf 140200686117051)) (node (lf 105784551419033653416149022) (lf 855785094336987158) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3326271)) (node (node (lf 15235063971) (lf 1116987273641639980) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182341) (lf 1117015860944044118) (lf 125908377182341) (lf 125908377182341)) (node (lf 2040037) (lf 7010555471708161441828) (lf 2040037) (lf 2040037)) (lf 3482023))) (node (node (node (lf 335877) (lf 17046683659) (lf 335877) (lf 335877)) (node (lf 4228243495) (lf 126458870415456) (lf 4228243495) (lf 4228243495)) (node (lf 53331750395977) (lf 134703462727750) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114800375) (lf 909835988728627270) (lf 17114800375) (lf 17114800375))) (node (node (lf 3422773267) (lf 12214255656) (lf 3422773267) (lf 3422773267)) (node (lf 9076653869361651826838) (lf 1026922976333447226) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136904298930389) (lf 7969786154746709934100) (lf 136904298930389) (lf 136904298930389)) (lf 3244303)) (node (node (lf 14832377997) (lf 116559775957036) (lf 14832377997) (lf 14832377997)) (node (lf 9371810785588751483038) (lf 8265123239698251857992) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 123709823844560) (lf 972859989193064470) (lf 123709823844560) (lf 123709823844560)) (lf 3424585)) (node (node (lf 125355869642914) (lf 116560447045686) (lf 125355869642914) (lf 125355869642914)) (node (lf 8486430125394151096454) (lf 9371981940512506298464) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315497005) (lf 7969885242734605287460) (lf 7315497005) (lf 7315497005)) (lf 3416479))) (node (node (node (lf 9887652990688889487364) (lf 1116998269764829248) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35737416605737) (lf 900819986133090358) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916691) (lf 7231790286609372577804) (lf 14295916691) (lf 14295916691)) (node (lf 1121531563521802424) (lf 7674737355146901635140) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 116558232961156) (lf 981884780365135912) (lf 116558232961156) (lf 116558232961156)) (node (lf 105016045559963) (lf 9150485886046581620800) (lf 105016045559963) (lf 105016045559963)) (node (lf 121510733373595) (lf 7674755343157132083220) (lf 121510733373595) (lf 121510733373595)) (lf 3211559)) (node (node (lf 4228112407) (lf 837764094462738476) (lf 4228112407) (lf 4228112407)) (node (lf 106115288670369) (lf 119852807929932) (lf 106115288670369) (lf 106115288670369)) (node (lf 13134604257418382426180) (lf 8781388857392947822624) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3473749)) (node (node (lf 1035927981061849222) (lf 136351925076026) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119310502125765) (lf 1103496267982045206) (lf 119310502125765) (lf 119310502125765)) (node (lf 17114718383) (lf 909828290939273254) (lf 17114718383) (lf 17114718383)) (lf 100064618266664)))) (node (node (node (node (lf 1138823) (lf 12214255627) (lf 1138823) (lf 1138823)) (node (lf 26941055131685) (lf 139651399532616) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928551710789) (lf 882796794684669990) (lf 59928551710789) (lf 59928551710789)) (node (lf 2023669) (lf 972870984309342250) (lf 2023669) (lf 2023669))) (node (node (lf 1433735) (lf 123154362794070) (lf 1433735) (lf 1433735)) (node (lf 12550824099) (lf 8412697182392592056374) (lf 12550824099) (lf 12550824099)) (node (lf 52232641470535) (lf 972878683977744396) (lf 52232641470535) (lf 52232641470535)) (lf 17114775742)) (node (node (lf 729121) (lf 123151745384488) (lf 729121) (lf 729121)) (node (lf 69823350956087) (lf 9371927879724791709760) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690034775) (lf 7969732112650693017622) (lf 53332690034775) (lf 53332690034775)) (lf 3359031)) (node (node (lf 1008911880453079184) (lf 9371846803936382615596) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1613893) (lf 8412697198885266473044) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 891800693458386976) (lf 16040911015) (lf 16040911015)) (lf 3391845))) (node (node (node (lf 1409392645) (lf 14630469643) (lf 1409392645) (lf 1409392645)) (node (lf 792728653582860428) (lf 14630469718) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731147) (lf 134704671424600) (lf 7449731147) (lf 7449731147)) (node (lf 2007253) (lf 972874282844225584) (lf 2007253) (lf 2007253))) (node (node (lf 5436219409) (lf 1144037459983581280) (lf 5436219409) (lf 5436219409)) (node (lf 135802102669479) (lf 981886979388571706) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901719) (lf 7231844334202947633172) (lf 8120901719) (lf 8120901719)) (lf 3211529)) (node (node (lf 10805797013) (lf 1026943867054456872) (lf 10805797013) (lf 10805797013)) (node (lf 140200686117039) (lf 8043735289215570313288) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690051105) (lf 972878684648833046) (lf 53332690051105) (lf 53332690051105)) (lf 3440961)) (node (node (lf 12013887651) (lf 8412724198492798189612) (lf 12013887651) (lf 12013887651)) (node (lf 8412670170696942895236) (lf 1144040757645852758) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136354878750920) (lf 882806693040783396) (lf 136354878750920) (lf 136354878750920)) (lf 3252619))) (node (node (node (lf 598057) (lf 100064618528822) (lf 598057) (lf 598057)) (node (lf 11879702695) (lf 136354743648356) (lf 11879702695) (lf 11879702695)) (node (lf 14027448521) (lf 134704670687320) (lf 14027448521) (lf 14027448521)) (node (lf 17114783927) (lf 1071965575314260038) (lf 17114783927) (lf 17114783927))) (node (node (lf 14161191059) (lf 622632) (lf 14161191059) (lf 14161191059)) (node (lf 136352328261814) (lf 9150566947541339553850) (lf 136352328261814) (lf 136352328261814)) (node (lf 123159866671304) (lf 936849887495585812) (lf 123159866671304) (lf 123159866671304)) (lf 3227927)) (node (node (lf 990879889287708812) (lf 125355869110316) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 35738356162593) (lf 9371927884122838220872) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859683) (lf 828753601236353050) (lf 1859683) (lf 1859683)) (lf 3195211)) (node (node (lf 125355869642884) (lf 125356540198966) (lf 125355869642884) (lf 125355869642884)) (node (lf 1646665) (lf 134702523580428) (lf 1646665) (lf 1646665)) (node (lf 1648378493358686254) (lf 8781587017975575740452) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 3539325))) (node (node (node (lf 11611021453) (lf 981894679258415176) (lf 11611021453) (lf 11611021453)) (node (lf 11215908654132681342992) (lf 8265042165009354391606) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1744981) (lf 7969660049559096819724) (lf 1744981) (lf 1744981)) (node (lf 1007725) (lf 7969930296323065118788) (lf 1007725) (lf 1007725))) (node (node (lf 3691241495) (lf 864793387331960872) (lf 3691241495) (lf 3691241495)) (node (lf 855787295844221098) (lf 1008911876090331200) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 120960977551514) (lf 7305604289999667413014) (lf 120960977551514) (lf 120960977551514)) (lf 3326247)) (node (node (lf 10805829783) (lf 8486340038001930223660) (lf 10805829783) (lf 10805829783)) (node (lf 869299194036617376) (lf 1008926169741606988) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15369789637) (lf 7969741125347505913888) (lf 15369789637) (lf 15369789637)) (lf 3359067)) (node (node (lf 2751782949) (lf 116561118134336) (lf 2751782949) (lf 2751782949)) (node (lf 14564270279) (lf 1103472079396962336) (lf 14564270279) (lf 14564270279)) (node (lf 1958097) (lf 1071957877524906022) (lf 1958097) (lf 1958097)) (lf 9060319272))))))
set_option maxRecDepth 524288 in
private def p27847 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7d602981f483f3014c0fc421b80e2086a758c0711d61125631f849487af01541eb411180a20442085c0510215161631e8584893318fc24c44938c7e124a24bc63f092d19de31d867687b301541ec43db80aa0f6a764c3951d913a660298e988df7014437d4fd18ade00ca7c9c30f0479057e0bf810e82bb057c344815c84f7093405d835f04f5020e036821d010514be298852f1f260cba1eec05507b93cb633a84e48e0f17a435046e98e0e1ba239ac78d0e6926d629389b48ec31ce43b046fd849602c479682210df93f3e03280b1044a010403b410980a605fc15e81089f9b06c41368fc580a63f12382c17f01511b66382820c81171b640454fcb819611240544fc987d2116a7e3c21d04f93f162cf81f49e1f1d2435e46d381163c3c3694fc380d61ac47d44fc18dce1d2a7d1c05307fa3e8a37ac6f501153efe1288f2c9f7b032c7dc4fbb8e961d7e3e8875e9f7301c412e80a89f6f022c36987cf0d7a018400181de9f6b0a340544fb3809e0ef27d8c05304be02a27d7c3ef08b13eb60b9806701aa0a9c7a346db81161b6c7d5c78d0f66178a76bc2011dad3ea6219838b1f4f0fa41e64ed79dae3cb236bc08b0dae3e9636080609f47168c1ed46dd8dba022a760c5431d813e86369808a9f3f1a3c1af84ed163d077e0ef81ea9f273e4c0454ed79dae0a027b6c67505c11eee3eb87bb0c391bf603b8f6d0df93e7618e88f09f370a2c1be4f998d821c5a7cbc35f05013e562a1845c8deb1bd40f7432d8d1e0cb27c9c6d90e671ec43994f91843a0a42384c78d0e110436028810c9f17014406c8f8a9f1f06cc1204f8d80a23e2e0bf810a8ea71ce43a946b38d66022a7c4c047046e3e1e0d981d48dab1b540454f3b85d6022c79d81269d83022c22e8ec10da53e167b583649e8306c47a04f838cca0b8a7c0c66505cd3dfe36086ca84130bac1044f7d8a0a11c428f84f09ef7147c5e94f7984c20d5a380cf61040a1c043e44f618c6a3d827bbc27706c93dd618e83608e571f5c39547078f621c1a7b9c67505cd3dc63b887390da13dbe3848f6d8f1a1b3a7b5c7c50e7d3da63348f678d061f0c3eb87d48e031edc3804f6580a2036408646b78d6e1de27b1cee30a913d8632186688f031f5c3c047c58f8e1f12785c6db01151576231855c8eeb1f5c3ba47299e161ca234ac64d0a4e1a523f0c7e30fc23c4a79cc20b0e0b022c79c87049ebf069c2c581f08df31efc37c4f5d830e0ae408746c18f7e1b02087c051021d3d6e1ae82809e8f022c7a381049eb31f8c3944f57819215540cf4f5580da020a7a5c7051e9609f2364c7d10d913ca6794827c8d771aec34a4f318c3a3cc43ce4f458dee3d0e3e887048deb3d1437c46b38da61f3c36346b18ea6022c35986dc8d4b1bd437e86a50d621af43a88f428e9b1b5c04546ab81161b4c36b86a50d561af43a68f439e8601827a9c7bf0e993d460d381ea9e9f0e2c25283d09e9b01dc13d86c91e971f4438a4f4980e6111c05446df8f7e1b7a7a3c6df1e8b1efc36b471b8d621c6a7a1c00507993d061358053056e07ca79fc7b10dd13cce79986f49e7b1f3c37a46e78fa21b9a3a4c7cf0e913cee3738f398fa21b5279bc36f06ad3cd604882908df7036408446e18dc21ec437d4f338f9e1af2798c7e30f713cbe35886fc83bf1bf404586b10db5075e0eb801b03bd3cb60d381e89e5709ec794c08b0e261f3c3694f27891e03da792c6430d263c8e75386669e4301541c683d89e3f007478ec03103a93aa634986bb8fc21aec3e9c7d30d0504f6037813c86ab190c754435386aa028c1a94f1b814a0d5a393c5ef0d391ae635c87269e3306ec0de86328d6f1adc3e54f178c7e1a2a78ac6450ccd3c4e3218efe9def3bdc39446b58f8a1ad439f83609e2309c41b04f0f8d4a1da422d44a78ca20f242534f0d8cb618ec16d8676836f06dc0194f0b8d761cea784c64f0d293c1e0c783629e0b0d8c1568f038e761c7e3f1871e9e03151c3ba87d70f253bfe33c86949dfb04041564efb83ca0aaa77cc6570d391b9635b86e48ee71dcc3bfc7e30efd3bde3f187c09deb031c1484ef38d6a1c8c156477b8fc61dea778c37d1ddf0a3c14380a89ddb195425c810109513bae188868a9dd3099c10d4ee78cce3b962a38ee38f8a1f1c3ca4ee18c9e0c7c1554edf8c7212bc23684809dbb006401783ba9db701341e14ed9836a06cc1824235836608d410d4ebf872a3afa76bc6f50f9e1c4a76ac30b06093b4e187868a87ab01541ea474f8e9e3b463d886e09d9f0f5c2d0c5970b4218ca766c6370afa3b2e34187a10f8e1f620dbc1b5036e18ca764c055089a0f52763c67509cd3b1667e8cb9093a33ca761c63b0cae19da760c7cf0ed13afe039844d08313af62a9868a9d7701cc1c7844708313ae634183610faa1f5c39e466b8c9213443354eb786261a2a75ac4ef1d671a0c3bf87e30fa53ac60dc821a9d5f18d433485791d5b1f0c3cfc7d70f3d1c3e33d85090bae089c341870f0f6e1f6a755c50509e13aa633486931d4f1f04752c7e30fc13a8e31a8647097e19aa750c635099a19b274fc6350c9219aa74ec47508ee00ca74dc67d052a0c5c1764e99837209940fd4e978a0a19ec28f847109dd3a5625a84571d1d3a4e74984b709762bd2749caf1099a2c3a748cb13164a12d457b46678c6a199a747c3c907e9) (q (ReplayFast.packedGroup 6 0x97c86e490f925624641d3890e837f06fc0e08632a1bf01a41248f0aa1bb06c40fa50db86263eb27ddc43b07160f447dd84108d47068c35150d9818e0ddc14850d784ae05ec3a650d583fe068c0e650d3808a434606182331ea9433e3258692a19b031c0c080a8a19739441f78e64a19311441ed50c784ba08bc862c1b30435430e0c0826106de0d423f0c7e10f81430685880a900de0c1285fc41d083631da85ecc7f0232319285dc4190ba10ac606480c118f90aa6154860f056142e6276840aa16f012c07b50b584c20a42859c7970f7942c603882670151034606880d518cd42be027858303b542b60278032a157198431950a98492069410f820aa14f060c0708110878711341e150a5830a0bec1338350a1470bec77450a181863d5284fcf4f06f5427611e824102ae08ea84dc33105320bfa753c3251d3e3a9c77f509983ca37c284bc5610af1425623684ad0905424e28c868aa1231464249508f84ce0d62846c26904690f0e1ca83d687730ee400e83c2a11701241c783baa1131de43de50878a4614142a450858a2a11cc24a50838eea1e7c2bb8617090110b628783ab085942062398496a0ff0c74178507d8272059283dc2131da941e62558556a0ef0c3434550758ace1722839c6250d1541c618a8300a0df145c09c84fca0db3b8c333506b8a4613ca834c7790f96199a833c6430ccd41961338356a0c7063c2a650618ad615a40194fb5850a3ed282fc30b0d15411e2839046a0bb17dc2fa80a90336119c2ad505b8bee02a282ccf6b06c5066e0cd81970151415e10985caa0ab084c17f50538516181a828c315209f17a434e504d9ece199a825cf7d0f0641263e28666a08f11bc27a50458ea23d4c797874d001207aa821c06b087e1e62820c06d018202a281fc01903a940f61c683f707a918762c787a30c3940ee175832ea073012c0ed4f0f879a3c3c030474f894a1f3c3a78104a06f18f40ed50358ada1722718ce351c720fc47184e3587ca0fac71a50338b060ef41e084030a2a1252818c0b30086109403d502f8d7a0182816c0491ea940ae0bf836f033d40a62a8868a9fa3061c08545a78ae23f422d2c5a50b4e18ca813c51d0d15409632f869a872f0e641cb8632a047067c28d900e9e7701a41298f3a8db301a412982eb0db13cce79981ea86eb0dd4345502182aa1a2a80fc44907ad407607b851d02c5406e13080c706de0a4280ccf3303d1405e21b8798a02b01440c380a8a0270dc43455011854a043a807c1510d1540367818360a01717ec34d50098bd21732800c35706b20c34800470580a21c12803c0a708d140162aa8ec6a0070bac0b98126a0030a641824fff8626090a19ac33501513ff62b685ce9ff70e141e54ff98bd602a27fbc3850d4d3fd628786829fe7159c2e74ff1884a01e27f7c3fd07a93fb622483d49fd716741ee423b84761a2a7f4c5b703ad3f9e1c683d49fcb00c41de4fe38f321b7435e875300c200141e54fe18c761a2a7efc4a502093f763d885e09fab3f541a84fdb871a0f727ecc02303a93f5e17483509fab09bc34d4fd3870a0f327e5c36d05b93f261c683f9077d3d2e1248f4a9f870f7c2344faf830e043a7d6c0c51ea93e9e3a083629f430e4c1c886329f2f05d43cc4f958492087c0d28f4b9e96082a7a7c1530d153d363de87970a8d3c9612581fd1d2302c402082251d213c2606484689daf1d9c3de4ecf81b2042a755c3ff07b50b5e1ef8f2c859f0b3c31582d69d2705ec2974e9180ca3d3237ec0650df91aee33c86ba8fc7015476747df817e3f223eec43b1f851f6e1258ed6841301a410447d981723eba3ebc4371f291f561268f968fa3095c7d647cf887a3d3a1aac67906a91f1e7498e908f7f01547e547b9886a3e9a3dbc04b03a91ed633c8f248f6719e478444f38cf613ca277c67b09dd15ee31b857a824f019c093407b80ca01ea105c069041504a60338128825b019c096407780ca01da206c06b081904ae033812a881701ac205440f80d6103a03cc06500f101f6032807c890f18e424344858c721212241c63909050836034820c882301ac20846698c6a19a2348c6790d210bb633e82ec89eb19ec27a44f18cf613c23d5c67b1d550bce33e82f285e319f417842ef8cfa0bba336c6350cd9120631c84808d2719e434946978cf21a5a2bec6370af915de31b85768af318dc2bc477d8f8e1df23abc7c70ead1c8e3e387228f431f1c3d047a98fae1ee23b1c7d70ec51c363eb870c8d531efc35446f38f7e1bca3ccc7cf1f411a8e3e786a28ebb1f3c3d547438f9e1d723a0c7430e811cbe3a1872e8e231d0c38847038e861c0a3cbc7990f2d1e163cc87848ef31e643bc47678f321d9a3adc7990eb51e8e3db87a88ecb1edc3b247598f6e1d623c7c7b70f451abe3f186ae8e731ce43da478d8e721e3a3b8c7390ee11d1e39c87468ac71e342b147b18f1a1eca288c7b10a211e2e3d8878a8ddf1ec437746a78fa21a9a3a2c7d10e891bc63e886f08d071f7c34147bd8fba1a0a3dcc7d50d051e6e3ed86828f0f1f64341461d8f7a1872357c7b90c39158e3cd85628a231e1c28840138d5e004a356c6ad00251aa635480128d4f1a9c00946a38d46004a7d1c4491f453df633d8f7c8d2b19e434a4ee980e23ba211ac07104691066039841883e7014c0f941fb80a607ea0fbc05303ed) (ReplayFast.packedGroup 6 0x453626684b51149452e18e8f12a27f0f9c8a3913ea2930c44170514787be1fdc2725145813a023c8a1c19f101d44ee28585489e1f00440018f0ea23f0c3488f48218baa208289cc30f05160e026b9c3ef1a89203e02891328fef203c6b986750fee136441683e92249203e4078d72a26b0fa41f78e4aa21f1af43a483ca9ae716dc89c910f2276014c00a8023226a076c6b988611b5a0ddc8a0c2031bdd35ce0ff82011ae60ddc6dd5139a28244e2887d141227644e404e808f033e0054011886103fe443c6b95141a2761fdc89fc05507d23a2a89ec46d090144e62de87fc9a2712746894ded80aa014c6d5cdab040637b2893d127110212bc44f5127895a130443d4f999f3209f23fbc5b70fee0274047819f224e005401181db227244ec6b981ff0fe135ce0288d1f022e35ca89dc5bd227944e689d886180a6014469481171afd1fde89c912700a6014400a802305b6218489d8d290b6e076c6d681171afe0ddc6f782030fed32b602980510232047465648a380a60144451513b907212e442048a38232344a430d13905b644ec89e85b510c2228a89ed13d113e133c43d513d897212f4440513ba272449c89d80511aaa0b6c3fb82011c7a0ddc08b8da0a27744e489380512276181469a82010fe144ee8868015004616ec0ed82db0fee181445bc20103fe36ea403c3c9100d218625c8861116e07944015139a24e014402a8e691cba35041f5849d226f16f443d48a39146217c0f28800a26b014473481191a8144ce8998117023632ba899ccbd022a341a082c1f10dc20412898c021002a03da897c1151a79449e33a91270142023c2348e66a25b045c6c9512b813a023c188819ea253045408b8cc499c7350408a8ce2a24f19d42028e66a24b015472e512386c244863a087e8a23f145c09c8160996b045c08d8cb4a23b08bc148511b866e0c241be51198a2e1a2a88bc05300a20d1c14c82d8a22b01540288d3b022e36323fbc80102021fda889c20103fe36d2712c2011c49444600a802303b5443e2db81daa21b02840478468a217092c0ef46a58d4a07aa781cf0306c5070e3168631038544260c1810aa20f068c882c25903d5440e28e8492a203116487fcfa50ed943f622883d6a1f3168c86e50f3814a02540cf509b871e1062846c65f0d393ff6276812c9e6705c406a81049c9305e47854e2b84a207c26e1c0e502211bfe6e186fe9c33082c3858dc38e72177a44bc8970bbd0ede1db804b0b09359e0c78d5da0b219b2697c12305dd3466184909a9943014c0fa80290151325e3e1879f0aed3236184868a8bdf17bc32e869a915f175c214489d8ba62272455c51b0ab5228632f833d0d3d22761d385769123060485848718ace3fcc84685c88ecf15842e9857708521d9c3d2486f8ace083c2e5486b8a0a148c2774859863e0d8a408c07300e23ff23fdcdf307ca37d20f1cd1503c519ae799806083c71fd4335881110b243cc04c806d002e00a40f987fb10d6078c0f288710b5a21bc0ec81c9192602b468c806f1aba01cc6e1887110b2026404b8063054e36f41ad81710d1a17bc6468dca90d72044039806d002e01c40148de7192a37dc11082231bd6369c30281d90b0637e46f9841b10d5214e03980710b9919ae424866a902b195c34f47278cba1c9a335c8150cd6214a413c225192d20860e4857c902b1fd441088ab115e0c4433e88151142224441384c50a1618e4036806f194242cc2378189113a145c0b14ca18a1618e4036806f21661ef40c4877902ba03b424148af862201b4038806f0a3a058c40a8ca11ace386417582211c920dbc71548ab916a22bc28e87f5104222ac87c48af86223f82455c657113a228429188aa90431fd41888821116a34bc45748b580e601bc28b84fe90430c443fa8821116a34be32b8677101e22fe31d9026916b1fd48798099012e0d6c038806f1ace392417581011a5d22be45f88af0a4e22d245fc51f0a6222fa87dc1011a8142ce8598548a1f319dc407c5bd09bd19ae335880ea1ef1f0c333509d8ef2120244cc50f2099203e42488448cd7203c33588958a3a0c4478b466b904201cc037866b0a06142c28284ff112919ae29d867d0cd6130c84e466b80e601c433585d51fe6226284ec6350cfa3a7c3e187a9104f175c4134db78bb21a4a6d9c07300e23fca6d4c51310b93696036801700e200a40ed82429a2b0c3c036807105160902424c31100da01bc4244c8d887e1b6a44bc7b11e15223631a832506a91fd63fa82e290bb01cc03784fe9093146c0ce81628cd718d442e88971ece19aa413c07300e2175444647f5a1e60264039801700e200a431d81f3062235641bb836d1042209c3fa8d1503aa203c64681c91fe62122646c071191934561bb831100e24272646cc8d1a2a0bac6d482011b6d34566d98d15054e369287ac46f09054076039806f0a2a43d277ec6551df9356e23684b3090535660368027002e01bc80e815c991b01b4038806f191a35641108d5aa1eb11cc28050f3812e009c08845958b2a18ca878c79b0f1e15da877c0170052076a876c2ad0d7219a2446cff3111940260398071201143a632490e89de73bcc3f350eb8d720ab2874c2ad0cce1ae635c87cc9e0b192414a83171e09439e35b8482a113422424050e58d120e02871c5e90c0d1ac635883caa1c309940dc81f49233))) (q (q (ReplayFast.packedGroup 6 0x4082601c1ab180603b48a84c03823606aa5fac51b0d15223e447868a900f0c7488b4801a25201546f686fd83fe36e2245c0151fb102be057807886e31a341ac42d7804a005428c83ba83570dc41ef805500a6014424582d707de06ac6fa8d251c0a3cb42aa81171af906ae16b803d09160dc40d588070a9e155437e880100a2015408b8d3a9003153c02a80511002045c65948018cea3a048a646fd813e01540118cc11b1a300c33a88010d1635c418981ff02b23c941869149191e361410d82a50dfa360a403c0a10356023c7e141ab85ae0fbc24581ab00aa33bc3ff88069173146c273480780a201546a781171b3605447a748018cea008400a802301ee0b9c3db848d1da50b5e24581ab06e20f7c02a8e4b19d2312440082d7100e365c0a89028900f0154725867519d20624271848d0ab520061ef910d0356122c02a80511a8a0dc42aa81171b2d122e1f483e503560dc41ef848b1d02200433a84e3091a4532400c3e907ca06ac1b883df0142023c02a805122b234e423481170aaa362a245c05119d632c48868555022e32fa0d5c3df004a00541de81ab0b5a017c4038800835722e41ef837103560154012801517ea32946778cbb0a76150c6608ec72256122c89f4cbb80aa335433a8051196605e421b80b900a633341ef8025002a32ec65e874d0df20ef42c18cc703fe068c08b81e919820a9415382e106da339265dc05500a232cc66484e900aa335433a8051196605e421b80b907be32ec3a686dd0df21e3429b84e3091201540288cb300a6333401280152066017c0808cc719db068c0f44cbb80aa01940338c79028232ea66ac05300aa3334125825919aa180467a4cbd81420154035909b19d9329665283708d6f1adc3364bf586e245bc65280550aaa01446648cb291730f7c0128015077622e41ef8371091e2fd465e8ca78aaa44325fac051022e32ba45cc3711172329466f48b987d20dc402a8ca519b9223e012801509160eea248c3eb07e2392a1b8c3710a361242357c6470ccd12468b78371035601540118e7b0a36054c45c8cfb09223a1c6ce83ef0a861abc73c449187be0154028912707e20fcc73b8d4f0922126c44748b987d6014c028802307ca0fa473f8e0b1aaa458c2528ddd03fe20021b8c1ab06e22fd473d805500a2329c67d88b907e6353c71b849b22e522e602a8cfb00a2008c7438e391aa20fbc73c916319e6155c45c81171b39329e01183e507d60fa473f8e3d22c637742ab8ca697eb0f7c028916f17ea0f941f5913119e2403c65b4cf183562fd425283df06e245bc1f283eb19e2451c8b98cd699e344c4029900f19a12fd68b7805500a62fd46668c21201d2fd68b7805500a233c45fa900f196533c61b8916f07be01546788cd51c6245848aa4cf1840206ac8b7917100aa33c4629900ea2e708044005171893620028b7c3df221945b634583730ab10dc61b886051cf7015473d8cf107e633ba73dc3eb07d233e21b8ce7b22de45b41b8809f011e0c4c148516f87be028404781510ab211a28b6c0551e4f3c9c1f583e91cc93c9e72d83f31cb139ee1ef80550d1643d43028e7a9d07314c1f88c489cf71ffc44fc3e907ca0fac73f47ff98a20fbc62441ab87be06ac44f8e7b07ca0fac3ff8f271d051ffe0d587ff113e39ec8a3d14722c305442ac515f834e077a8a3c3df07ca0fac3459131a1ea31327a8c2511ea139ee3ff81ab113e39ea894c271040237b273dc3df00aa3a2c62b83f11cf63c9c807d00f0ab1445e3f08f60a217089479441eb8df207aa0fec1fd221543d601280150c7e18f41df4f27804a005424883ba9d03008400a8e809e4b027c0478021002a0a447758e818c7e03da71ac1391bab0a641804d4b8cbe445a667c50721e9227e3ff8055113e0fbc1f28e8900aa01442aa8d53022e367a44fc1ab113e1ffa652c48f2261227e01080151e4e0154028889f07d239ea44fce810aaa352c08b8d988fff451c3ff480383fe37123ffc89f0ffe06ac1f483eb10060f941f480531cfe380c3028ccf1c69227e8a38ca507be02840478055113e39e41f7915e994b1ffc6ea81aa917302740478055033e053c1ae8f251949200e029802322c64584401489f8ffe1fdc45c84bb113d37561ef80a1011e11a401280150776123c67d805500461abe8b186af19e533ee02a80531c0e0fcc7024cf39bae0fcc6ea4cc9822e33020d5c05519e61ffc1ef81ab221a3322667c201100533261f283e919d6333c8888cc8999f014c66786af83fe200a0d5c3eb07d2014467e8cfb1972155489441a9835606a4357516b8b1245a633386af0f811ffe29d87fea2cf079440551658d160dc4173514d8d160c4417347ffa28e1ffc1ef914d07d6028404784691d1936862b08576994f014c705824b03fe01446aa809d011e045c6d0819f029e0d747488ca6a2c7160c81c5161a2c207fc1018e0b0c0a37ba8b0cdad1bba08043028dbaa29b1fdc8a687ff0fee01540298e871c0e181471c8201101601540288d510cda1f2c3cb81170a95457e2348e86a2bb0274047819ea2b734e408b8d8aa2b339648abc3e51c9d020e041827ca223160c8885155804a005489fd15307791ffe1f783f3227e115c1ef87f700aa139473c805500a6381c0128015077a160c6eb81ff0ffd454e31e868aa2a301540288d0b022a33028a7c6430d21) (ReplayFast.packedGroup 6 0x142c5bf5177894a32028bac5270d2145ce2b086451d5d45c618a8f10a2df198416a516d8962131c5a650898c7242228b2c6570d35458e32986371ed145863228668a2bb114c2ec8606873b00c400e839ca2b30eac06951558f0e1e840695151861a04e427e86230d154536184829906620c021cec39d071e329a8a4c5850b720eea42dc03910b5451e138823ca27f12c45204ead81a63ab48334f23a1063c8a7f8c4471fe144c62e98084a25f0d1c895c65f0d3d3e9e7d387e8a2530a641a282fe9d973b2c2bc51278bfe1a6a888c2310c0d44360398e9d092612541c780f30065442632685310d7544160528358a203183477f506da0da152287dc527176141263219048a1eb18d431b8a5ea1b700e444448878072221a86bc03910e53cee18f8f3aa1ab18d44274e838c8e3a0a866c18506ad4256017801d01ed3e167c28666a0d70b9c605503b8c9e0c7c34950338c16199a242c48520571de43d250298cba16aa796cf2d0fcd3c9633c8f24a04b1f0c3364b978a46149c5cb477388de411c3b98480a043420c3e1500f817e1b4a3bfc77f0f21401600e81daa00714c487d4ffd8c3e1a2a7f8c44f0c0d3f6614482449f87028c0cf4ee39dc619b23f0c7e10ccd3d9e1d48ede9ebf41a42404f4f8c8619345234f3ba0b23a7a796c7c51ec13cae31a863914753c963d487c31ec13c8e3e190669e1f00e44164ec7898212b45094ebd8366076a67cccc319f2150c67e4eb18cf2190c8264ea79ece19b2748c527191d3a1e26084c314393a0e25b904c9cf702e48804d6789a2359a73cc64f1d4d39de02790329c7b05cc79d46d982e61b623b3c3a70ecd1d3e0bc874e9c63094c81d47df88721f7a3eec0b90fb91f6e05b87da9c57031c8154e0b82ea3ff2429c5d910a5381601d90d49bdb02cc7f84ddd84c243326dcc50520d5082612982088faf02f43eb47d581761f526d5c2551ebd0d5631a83549a6714546994ce5809e3392644c433191102be01f80ae9b3703848844d85863e1eca6c1c50b212935ce056807c839f16640e7423584ce08d26aac2651d61353e2c586a49a9b13f431883049a8f09a40544d4589aa155a6a1c7c50cd122ae0ce88aa9a6704e465a4d31836207ca696c4d70ced349e3d085789a37135468d4d1d83921fca68dc4732121343619e908c9a1307242ea90969a03097c0fc4cff805a00640ed4cfb836207da67ac0b70d4933ce31882d499e30ddc40046a59e1e1a92677c1a71c5533ae5b685d7135d2f6e28c84948ca31944323864d17b524361d583a9121933a60d1825703d133961178cd58b0633360d981d8997f144c65ac47309f9323e3218cbe99130e1c20d840a990b0d6c1ac830906092fce2ce90fc8dfb36ac10086fc911f0d5c81283509003031c0cf82910fdf146c75b46f3830e0d6216bc2130479073e31386210c5a3c640e6c25f03e906ae0d181e9039e1bc437b4127896612e425f8ba681a7174c2bb40858c8a158464b86688107162c88240398142023c02883df0106200401c83eb07d2355423480391002020c1ef805107d60f946a482d70ab20f7c1f5805107d235541f28d4917f2014c69486051a6a08040698c8b1d7a444468f822506261fba01cc1270072200404183df07ca02148b7888f1999049e01c8801010606ac895805101da0fa48b78c8e807320043798083035600e4644408580a243d45f9403987ca00e42aa83df039a046c042805100a6342468180d30cea18148888c851a0a34041008126839b0f9401c855500a20f7c029811b1a12340c68880d30c0a11046428d0500ca02b4100824b0daa1bc48888d01034608940e64c8987be020c4008ccd00a21bcc0d580ed00720fa46448c8f996a3432644c67500a20b5c87a91111a3a459469980b700a2014c69381ff0d160dcc64781271911333602883e507d2351a664c50708de1202601c7c30a0e11bc6014cbf9e461a420fec1a303f932ee18f911699670aec15986329963153c345423585ea08d2653c1d50b09321e15290a486e3178c1b5837081a743d40694c038eea1202407c47d0c65200608a81aa8de706ac08a86f3010601441f58d3e8de706ac076880f01060f7c02883e9194e44ba069c0a1011e005423490db05ae1a2a041c1ab00a2015404181151a75020e04181ab022a034a375c4eb025105062bf8ebb0b91034e02a8051023a3542041c3df196606ac6018cb1007201540288ca72222200408a805d1a9e34c468d8cbb1a861bac64380830282034c67f46eb80a2015402981151a4a00e4032822521aa354c379843721ad049e0d1824b1d2232fc1ae86cb0df207a415282e08107014402a80531a4a092c1ef90f5194e353c0478015024e1bac38d8082824f014402a80531a4a092c050809f0046050467f806702e6400c09481271a5a13a4174909b0436353410e84331e560d746474cbb80a201540298d252222346c0d1824b0cea43d41b68cbb054a07a437b86c9197e323c6434cbf844a01da65dc36d05c132ce0d58c031966045465d4cbd854a3db265dc05500a235cc6a74cb3a2de154c1ef80551976329c8b68cb299770f7c31f90051d0532ce02a80511966047408a8d50996715548ae4cb181da0ddc30086051ee60f7c0508055004a005465283bb077a42142bf84190b91329665283f307e239da652ce7907de3a1a647d15d0aa2)) (q (ReplayFast.packedGroup 6 0x131c2618b6496132b245844b2f965e2cb45858b1f18063c526c8ce471c520d7c6c851bd863a0bb2763cb990a622e72267cec7099d2c8e8898dea920746f459148fd91fa3a6c4814b1d809a03da564cb1d0a462c92550cac90a622b2a54bcaa1151e2a5c5418f01154949be39187e6a4db0c74434526b8cb6499a934c51b1fc1037e06e80df0c65499e14e82d0a4cb06041ab5253a4a6294a03ec40d0e8601f2931c13d02b9498628b84faa4bb4934189863d0b6e16e4300868b048214740ab815b24b92c265818b1d16123c0457b525fa4be49847968a1d147628b47808a50a4c3287c5298a2f1e0228f292fca59191e296a92ec4dd24b745b41738ce0a4b3198c3194b838a462e845ae924f1705495e1e48e888db3069c36c4b2395ea2c5c5918b0f0a620f2472e524f88ae493a92aca0513f6280c4fe89ff0a463c02929d0ab14b6287c5178a3d23b63c02928c94103ca2f52860c051013a0d5c16744bb89764304647524b88f613f2860ca030a622802801c2e723c935363228bbe96ef19a47b091a491330c741aa46f38c6a12c444c43038626084c6a68b770ace084c2e585cf089e0c4c31e8419249643042db85e90c0217b416f905f0482053418186f3200533866c8811b19c1493e1d284c11cfd493631e87eea497159c10985cb0b9e113c20c90c124953cb6796914ea18300941098313053244a417f83432182180403f8240a497159c10985cf0b96113c20c80250cca2ddc03983130c7a0b7c30085ed20be090403f814d02ae056c0548303030e44ca5bfc31f0f692dde109924b0426159c2e785cb089e01cc20c802504260c4c9238333060604c42f680a8866b2dfc5c28e9116ed0cce1998334a4970c4c6a6c1390a2e3532924c51b1da5491e189807f05120902583c4cb160d2d4e00a802500aa0f0420344bb940212ec4fd4b07897e2c1a264d247099212cc5a949ad943e12ec5244997935a131c2588996935b26b425d899495df2bbc25d8b06a48f2e6c25e8b46a48706749215245945e142452948138072204a921c51b0ab12ef63258bbca007291c4f08a512006299a920c09301220d628f3d1e70ccd48fe0808d3ea47b09841ac523b863e0d8291cc3ab24351c462848a20845b1c4411652378ebe1daa91ac3a7104148ce1d592328d3b0d242fb869ca4670ea4599505d8a36417434d519188de46425dac4bf17693a0e31a8e82a0e304045f744f188de1f0c3e087811d4a41c427847e18c861f82824c69520921f9a918c18f0202341a825c4b7209548be2868b74a45b1c3439e522b9ee211623a1c7430d8d48a605f824f1e51489e2878a26a44b0eac516522387560ea459a478b81161e2c29b493b923e142449d522184ee089a90fc45716bd487608a8d34936b148c4da51bd8a4646f2388c7110f4d486e1d48a0e890f03b42435219874a39fc73e841d1945485e0b08163242b011407b44cf899e12e459e504b8c8e412a909c0a508d148462648a16a41f0394086520d8c6a3ac2859c18f2165482e00d802d01ed3c061d2845709823c04664520980920592903c4710a3e3bb278ec04f1e3a0eea902c2b705fd423e182908f0601480e13c827501154806286850b144141a632390691dbd47fe2868f249de30c347785179831e0d92855d17921553bc609881451de11d9626083a508ae120421487650eed47f6091815c8d5b3cfc35651fb874a33228fcc3a522fd47de00d8031077547d61d28772a15742ac286850516d942ae5b7850917393d7e30690888acb18f42b290aa971b2e341d28b648c1f186c3078f5ea3e72ea42668b48a3e309dc1b051ef962a2be42538b2c803f01bc00f91d0a3db2f143b9c5070ee547ae14f82fea2db45b474384d1024e2e6a8b6d1ed22da47aa8f6cb99174e12ec5a051eb96c612bc5db51e99a7e045467051e78c8619243228aaaa3cb042c1674ca7806200742b48ca6a3c712dc50951e18c92191c4ec477f8a0a151c3bf84f2a3bf139424951dd899e12e450951dba3b6294c28f8a48a3b7149c2918a3ea3b3134425f8a40a3af0c348e18301030205828eac6351d4d474e286850514494746180830300e20a7a8e7c06f00e20c0a8e6c0c32059472e0468097033e35628e4c4bf09a62d328e3cd951ce6150c73a429f853e0a8401951c58cce29c6324864714e1470e0b081650182067a8e0c3370d3d22be22b88ae96ab12dc2668b54a37f06641be51bd8a4e2c32891d1230d2546ee29384b7191d45fe33d917ea373174c3de51b78baa021287dc52321f546d618f8694a36746cc2848505171546ce5e2850d170546c65508b1d063e2f3a8d7c5310a462eda8d6ca270a12292a8d5ca4d0a0a29528d4d1a90a0a14345c251a9971a14245e351a788ae151a57fd1a715fe142458b51a78a0a143457e51a58c8a191c5df504d8c6a41328d1c62f05fd468628a8473092642148cfc38f009a0ef28cec51508e6466e02791998096125a8cbc5230f061f9c6dc90719e26048c8384eb984ee3ae28cac63b0532196c31946b584e21ad4334519384e2181a772cee520cd46462388b9aa31f17543d4518b8a0e462a84ed09d0f4946362368bb2a3170eac3b951898a0e143c5c051878ba60eac844518589820ea42404eb38c723aca8c1c7a10e7d4606283850f144945fe2379088a2fb0eac841517b8a622ed28bcc5070a1e) (ReplayFast.packedGroup 6 0x47c486b412f825e0284181894692f738a41008dfa928f18f418685670b0a011c0ea8ed9029a1a2a4a1c15517e924062ec85ca825f04bc31e8bf502aa146c2718558917319445de47db8cce299a0d5c26b03e904be56a8947014216b431e85670b0a2b6c8b680471eaa024c86e8e17018603047d683c30812145c7c485cb0bb21a2c0a5815909fa11ac26e8ce105be0a9409788b903561f6c47ec943140906ae26e8ac9063a201c0d548b99b2a046c67348079ec20d543e6831d0e82201c47e8527156e29ac2938f771201201e4bd852712ed04be517812f139a2f645d78b690bae201c3b2412f917228f450f83a51b2103ae097816102fe03aa584c52316112b5656a89470142159c2c2804715ee2b6a591c31d06c52c4e4b191f111d92c16477827712c92bde7aa809508312b6e2b390750b9e06cc25a4ad5928e028465347db9c3e38fc3ed8e0c9593368c73a835f1c7d2ae65828b2e94d7150c535835f1cda0f947374a6b9c660f9471b494b8f861dd44a587cb0f2e1e04855921f0a8e13bc2378b7508ae2d224a5cbc717522e3466449478ace251a4a4d191231a2e824a3c0a10b0a08dc5cb49438a4e28c4511924f142523f69388354814318f4050830d204e23f24a0c0f3026a475a47ec5ad11f9240e53c8a7f09862a0a47ec0a10c7a0c345fa89030ace422c2e790750bd601247c486010d163f6c7aa851702b6055c0a683bb01220b9c47e8fa1211e0c041659132922f175c8bf49038606028247ed0e111f923fe32190eb20cd23f617c890291e724544a08457124502862d680a090e719844db86328f8f0c7453541ab95ca149c56c40a18142087402490a1014208744ce81ab0a3640b4060855a8e5328f46648a528357028410e863d157206aa260c31d23e21ca417841c38f9a1d043e1870d04ee47c4114831d0bae27a20d5c583014208740e1835305be40b404981f90d2223bc0d587c7064323fc7ce88f283570e7c05081ab03860b7c10e902d018214742bf863d0eae1a2c0ac84bb0cc60c840df848910da33820d5c1c305be0d4c2c180a10ae645b426e8b651c52371c723820721c2093401d82031bf6130447f81aa8f8f384c6de821f1c411d5e25a90748983130447e894b0e5a1f148f346919646444c6d341c39946028425d839f03860c8683a85d914ce0c845648b13164a2c0c57b8b2b0d223a543ab87e68643296453391db0d221f9c3ab8321126e248c48a8e95128d0c863f4874123e20c744fb41c39946028410e902d097602ac152839f00ea2ddc3e187c90e1a1d640e187c706423fca436c4d123910c8610390750bb221b41aa83211e5921b64a489168387328c050821d038635547f944bb88e649820e1c0a1043a40b428e80ab054a070c31e90750bb21a2c1aa8c8f029613fc25d8321a3b60c741908ad515b621b474941c396ee1f043bd87c90eb21f0c386821d205a023c2c18049073e245c0e1846b0c26183493091a9127241320e1c06d00ea250c2398e9d10e6070c1038948928749844398949040e3fca48bc917128521ce43991ee929309dc11489398bae28ba48bc939124a245c74a89489cfb0b54731c0e50c65385e049809106ad364651e8a5b143e29242858ede9947028410e8049205a0eec049803104363fca5b2ce291b8e087c70b44b58b9e17b410d40a1814218f425a8ab9a11640b404a8ab9213523564cf805f11a92ae6239851d09fa052c34549bd8f861f24395875920fe25ce4b9897f12f625dc74a8974936f0a6c5b249b580a6027c860499d80923eb2481d16d09ba0b9c55c8d91120639a225ac57f014218f483a85cf0bb217fc2f585ed1fb6086c0188049205a0eec060851d0d16052c28e855b09fe26d46518e631e5a26dc4ce84b5138526d64de89b512b926f64e289bd0a3e26e2731cca3191e258a651c9c5133e26e44d589cb08ae495a591c20316452e5e92e85ca96cb0a740194901926e240444c890491ff0c7c19288fe964f00e43fe4b1f84da07d2574d1db142d1a4634886970c962ba418e8b2a962b44b46a04b098a4e2eca560cb971d8d2ae617388ef1bf607fc6e348bd89823c02439cb27162a147c58f486f830e0d5a434c4690c0d201e285922e8143012445e83130c7a159c83a85cb10de2fd484582110a3a201c05084e52219201e845807f00da426c55c90db0072221c43d888110e621a42938806957311cc28e80a9121704cc27e48bd862618f488c83358b720cd2459c8bd1166147c45343358b6e0cd247cc4690122032409e90b702b923de47b852311f10cd631e8313204e0cd247ec8fd12152a868558b09164901f664f8e291cc63994058841d086601f245cc7790f96296c7508a1e866b49742e28303062618f42ff86010d16140c28d88b9219e09142c18b6522da17645ea87b5066a0c7492a4335991e2ae45509219066a148c5604b65994613062608b6523e5328e9398ca31cfe39f420e8a2ea19f146c0ad815724b522e631e831311721a2a5eaca5914a2148c92f4bcd8d2e433c5e6852317a949d64f589e9074a279a585cb69074a2eba582caf9160a0e945855273945e28f41d28a1e9e0349cc3368b69179e2ebc5ca8f0117b149ce3e187cb0eea1e5c90f8cc916922dd48d38ba8a43f2f1c5c2921f0a8d49c618e89f0980718c41684ab9957214c455b44c196d22ebc2608bd896cb)))) (q (q (ReplayFast.packedGroup 6 0x3642403c2e70d2104ce55085ad0786009433687c11d4a159c44380a10c862ae418681331e3a050c2ec85ff191e1a4c18a84dd100e23f20a1cab70366172a099c30d0fb601cc2b3858522923b7400d8015009a2adc2ff85ed0266057426e814302fe0b9c8f4414385ce042c8f441338266050c5604ab980fa454a550c8871fe129ae18b89e2826f04dc9254149814e052247bcf870b95221e03e870e9103097413185ca8e1f18f43458567061a1c3c3bf839d0c0245242e5801b0ad3097410d407d8a3a146c8b6888700fa0514012851b0a3a145c28186891102062415d85ad0ad23c2430385d911ee2a8455c83151baa29aa55ccfa71799245e0f28b1a910f147428b8025110e2c2c47bc9af122d221e03e81450a36147428b85030d1200944a382171dea0aec3ed90750bb216b433687cd0e82062444388f7160a0d9247bc66d0f9a1d047968b7f0f6a0c54180829911ee3ddc4a64887a4aa2ae22b4c569110d2ade30385cb08d2024c10d49c38122484a03ec07d1102145c4d7851d00fa220428b891785761f6c3bf407d91020aec28b80a1128e1f6c10b90750bfe245c28d851d22da2204281851b0a2e0aec3ed85670b0a14741cf90750bfe251c2ec8ab7004a02844e182fb02ba01348a4838309ba01f46e38c9f044a38a248bc9171592012c098815c9593251c0388917002a2b0606680a8938713749298ac11542270c5848ac89583419c64787c315821dd4664848108da28fa597c0a31e692c2e387814c95b7385c85a4ab7804a0b9a48bcf87128d22060128517029a251c12e8291012a22047c34887939a2e545d78917179d220600e841909cf180483a414d8ace161430090750b960e3c12e84190293025414840258c7a0c445fa83110c7a409c0124043808637b2012c3110c7a1a2c18880a1004a06640ca8149051609041458d15041e0aec23480a920a6221c01c85d922da21ec4448e91110105260a681490a2e139c4d7cadb05761f6a273c14d0e1e05220a6c303062200940a9814502923b640ca81990a2e07544a38017002a053410b80a9057717ac7f89074829b4534273837706de0c04150811122da47a2012c5170622028431e814d051644e4120837d0ace0b8c15d82b3067618cc4d785eb0bfe03348588021004a11f24d7d05320ea111c1cd494b993e399472890cb084a2ce2434c093014e21a2387d0c70657159c17ec6010b950b060c2813c829b052411d90b7029208ec0a68517062202840ae813d030a0df48638946847700b481f414d86220534145913906fa0cc4171414da2da139c281856705d2145c0a481c506220d74050863d1e5635644a382071f0e0054027804b02ba048c17d82fd06f60df477882e304e2181430084310b9210240a682c104762ada160cba9178e2e343b9423b8cda471c4a587c302f61e04195870f165e3a120a6cf2b09ce08ec0a68b8319f2046c6d1423ba0ce1f0c3c0823b1496411c56084f28477419c3e2919704760b04319846b135e2c2c6758f248e1f411c5ba870f13652cbe5af8ba3074a2e120a6cba7178a05343b94b0b942a0e945124149862218f40a4868a95ef0e3c0194ad5871e13d67f884188293145c05083110e5213d405083110e52145c0a48153028a2b540ca914d0ace161476e811122da139c8f44ad585c6453427a48bd871e16120a4c51701420c44394814906f60e0445e84f589ea1dfe3bf9074917b145c2b389470b0a0bec30085c902ba0e7402691488293028418887290a2e052427a877f06221ca428b84f520e91dfe2b384b50e6f006c018914889eb0e742b389472292106400d80a70435052628b850301420c4439485ad06ba18f42b38585073e251c87082e3229a0cc4091814906fa1814300907508120e7420c843122da0b8c27382e909ea1cdc27391c711de22f40bd832b1bc607fc70744f585321dfc11d82c10c6611ac27a87c31ec22b5227ac7750f02120427a8b9c847708ec6618117196d1dfe14c8cf904760b04319846b135e294429187730efe2d1c22b8b72935f3d843e187c50ec61dd48cb848116da2cfc45789ae8e6f2ea43b98bc68657096c19585e10e721cda56ad1ed174d251e2b385cb0b9e17ac3edc39d08311ca614582448ad32c2c5ca423b822a046c687414d974e2e2c1d28b6281430284188863d047632340ab814d22720e048e6894685f30be492c414d814208ec31e8c8d029a4534171439185c644e211dc0a1062218f481380a1062218f411d8ad50a06145c28d815712860e7c024908b07763b7401880250ad20e443ab807f051608f41be9075062a17642f590b1067645b415186330c822bdc3ed87750e512bde1aa8bd49287159c2c2423b81420c4431e894315aa145c0ab823b051644e41be858119660b8a3edc7c30fb508ee02381d50ad608ea56ac31122a5250e05083110c7a1a2c28b8f890c5a172c7f985eb07370e6c20c423b9f12011c0ea803115ee173a097c2d51fa20b42050cad5025e1474050863d1286125c11d862d0b09250e0ac8bf48477011c31e8ad5128604bc28e823b1f5a156a595c51d23bd2b5631e812f15aa409a592c47323bd2b56097851d014205642728498952f46bc5d985271789270e54b89c2956f2da45d78b9523ea2f3a54bd0ab17162d8c5d38bc50bae47e2535caa1215646c418f8aa50a462a5a409c813164e) (q (ReplayFast.packedGroup 6 0x23562718c3e919313542ac48bda0b219a22fac5f520b522e61a0833f015122be29187b2904f01fc7ec40998b9635542d5401f861a01bc03880970132400400f4813a3a646b23bfc31d0d751d5e283917e8e6f0c744f347118c8622e2243c44708d1053614f814c80fb1434741402580fa0c4c01283358a3a454a0a6c51d128200ca012c07d062600948a9413d81263f0a06dc17d027902860b3816301b642da012c02500fa028438885170a361cdc2b38b97090e053419a8413218e00bc47c86068e6f250c76e8b1d0e6e426c0a64737814a43cc9314711860601f2387c1ff1be119462b58736898300cc09a91d0890f145c5cb814d218e13d20cdc6511a99053619a907480fb16b403e413389a22dba03ec63d004a01f409984ab090e066c0a68bf48337066c2648132833704cc0cd89ac829b13040a6423b8bda2204303419b890e04cc255863d03362fd411d84c18982421215dc5ed0b9508ee012807d029a121a0cdc487026612ac03e80250336265c15d863d0386159c2c2823b1ec21f343a085590aae06240cb85ff16463ddc1b1885905ce042c2e588f1062a4384167419b890e04cc03e80251dba3c740cd42bb95de12c42638af0833718f40e184ab0ace1c3c3bf8737057601cc45e80151ec21f343a085590312065c0cd85ed132e172c58390e11dd22c8c7bb8859200623c2307d1810e2228ca243c133090e299c5aa8a5a890f2b0401289af10da04ce2d68132876718d49228ea683870c345fa4133890e00940e1813300fa0534307839f0766299a307c4730c7a183c5fa43b3890e0284012807d026605340e1863d17ea0c342b38a0d076616148ce8f870b960b9c58286011c450ece33687c90eb21f0c31a83b307b2235451785d714ca287c4fc867d0f521d5c5244487838604cc31e8bf5061a49cc53384871e5627e433e8a2f0bae3a9c2878a3c890f26ac4d989cb133e143c78a87c30eea3b7c4dc41c3890e04cc31e8bf500fa00940a6847303860e7c307c4970983051c65f41c3890e009403e8133029a18f45fa830d0386159c4b18a6313ee23b4505864b063a2c4c39d8ea50d2617642e58cbf040e048c26041c3890e009403e8133029a407431e8bf5061a159c32186670f9a1d0440981c30b0a23248ce88f68387121c1d98025026618f45fa830d0c86199c3e687411026028403e814d203a159c30788af1192172c10381c3063a209a0e1c6430cce1f243ac863513d227d44f388d90bae070c75884271d1e27b2464c5ff0bd626f2457c3d90c86199c3e487590c6a28244fe89fb0bae3ac450087579d1e0f242138756904f190c33387c30e561ed42ec85cb197e081c09182f08c1f190c33387cd0e821f243ac860f12c2254c4a78b23031225642ad84531d1d1d5e1738c9a8c1f260c02f88c8829b18f45fa830d0ace251c4c780710b0a053456482bb20ea1d5c2ff85ed004625ca243c1330c7a2fd418680250142121c3078a2d104e28ea307cf610f9a1d0430788af24ea0c748f888e111ba0e9446f48af93fe27f41d289fa8c1f255c4aa83a512a5121e795830d090e3cac33c8963141628ec4fb8a2d11da0c742eb850f1d71121e1868f610f9a1d044578f610f861dd44ab8939090e183a4dec5ed12e7066c2ad48af915e25cc4de831d23e2238428788de937b27ac28789e8930f087c1b04973a0ce1f343a08eb10bae237c46989e8915f22bc4ff850f13f922be4de8eb08c1f419c3e687410f861dd4395830d115e255c4aa850f0c1e12042368977164621c40c491fc9273255c2878954915f261c4c189850a1e3b7c4c441338b5a04ca25dc50d14b504ce0998567097625cc2c244bb915e04cc03e839f154224e453389cd145e296c570840909752b8633687c30ec618d42eb850d1d4e10a433e8457157527364e689ab138a272c4cf866d0f921d6457b493980fa22bc550839f23522b8453386350cda1f1457f89390f0d2b8633d867d15c12bfe3e48759135627144e5899f15ef3a544dc48af8b5a22ba55cc5e70b9522be457802500fa2a844d7ca0b14b227dc18e8b130e763a9434a8a46915f22bc2b38585026625ce03e8ab9061a26ba457c02500fa04cc5508973115e419c3e6874115fe0c748f888e715ee237a57fc9e913e22bde31a85d723fd22be1cf802500fa04cc4b990670f861f1431a8679115e102425d8aff0f0e26f62eb89fc915f28143b189fd13f6143445749738ace25cc2c28aa1135f2c944c7c947218e26ba4b9d0670f921d641cf898f0b06454c1868973159211cc4de4973a0ce1f243ac90750bb225cc3da49bd861a419c3e48759073e263c2b38ac912e60c3483387b50bb2172c27e8207024626f24b9c31d12e52b260a68ad4931f26144c1898f131a3a544c44901840e24024a5c06f00e20c12469c31d23e1209e1d28a1c8ecb115c28587650852184c76b41439c22209c6d84133958201f438785670266009405088d31e3a0aec0a185ff09ba0b9c4a54ab79c82394c3478e5491a72b0403e870f0b5a159c09980250efe22f400d82bb156e171458f84dd05ce2d9434888d2958301f4550c63d20ed204e86b803924da204a47ec07315ed22f645e9148910f06240ae4871863a0bba2a6c50b0a9904ce03e8133006200741ce81d522a60c343bf413380fa18f4099868b061a21c43bf41338cda1f0c3ba813324e6) (ReplayFast.packedGroup 6 0x226e1899268911306e413281f290f707e4051810e90eb11341ca83dc90cf002c00881de90bf111421c854690ab11142f2484b8a2613f2420c26d03f120f605b8f9900c12056219845a8fef013c0ee47ed896e41223c4c51908c635123aac53702521b9c3c445338a66022a38ecff10bd61722356c5eb0b951a8e20b84fa8ce70c3c7cd4655809e23f22dac4b1135e419a2c7c24b19e9152e0c08f368a4b3c640fb44a38b463f6a250c0bf04fa116c3b8871c8383086c0e085c8871305e47ef43658ace172a19ec5e90b950aa628a8cb4835f1dd43aa40ef81de20e20d4c33d05c503f628b8fe081e337ec1538e4681df03bc07e82a51082014c0288f0f097204046948d3f05c616d457b40ef81fa1954152858f0552210404f809d095606a43fb85290a3e1a7c18a81010fda3c3c41e887709b220d431c850b08da12841a8882306ca19f414a87210f761cac3ba8d83227a03c4077838905de0bb409481af0d591286154809d011e47040cf911e835303f432a858f055204040d4884f1d461f0438f83658d3e470418a8823052a0ab218dc0b700c10c660ff86a283530a94420809d011e067c42540fd8b1e03f4450881c81fb163c07e81a910820aa404e808f033e12e4292803900aa014c028881d1052352c0c788230cfa12842a58be71a0e342c18d84a3093e0d8c1b283150632080405b881505b21a94427829322d5152e0c784a10fda1494294803900aa008400a84a5222a045418d8cc106c60d9407b848f0632080405b8d970e9a00f47d244a180aa014c0288d03094a35f218dc73f0f8a3a8c33a884e8353210425c809d011e20744508829033e063c02a80511a1e12946ce40fd8b1e0aa4420809d011e014425c80fd10be355c08b8da3033e0db434f40fd8fee163c270884109721fdc86a809d011e01540298051109e1fb440e86af0c8e22846a587c10f961f34414819f10461e5c3a0818f10ce19f47c283631a22152c6c08d9f091e093405b831b094203f421a8d990daa06a401e8ff68b1f0aa4420805300a2163c25588750cca20e435787c11d4a215434a831509c218fc28e8673103a0b6414c8823063a3bac41446739082163c43a883910aa12ac35787c11d4a19cc43a82a51f0519ce02985270ce61a5243cc56d20ad21de010801509b203da43ac8391082213c42a85270fed219e0288867198a045c65c4867822a046c68846718c9a3bcc34a458f8ce2210402a805110aa163c43388388b1f163c4208875097221da43ac8550ce221d443bc8a5007244da43ac84100aa0144433c5271aae045476246718ce22152432c631060119c6010801501ee19c441c467395c237f2338c671111219ca42fc05500a23504734849d1cb919ce32687f710820144427883d096e14146ab811720d919c642084730a2a13f458487f71072213c25b80511aae04fc08b8da28553210415484b910710b86314906e85530aa41708671013a1fdc43a8841011e067c0c782e71b2519c615482e110ea210404f809d10ca229432b865b06b2217c453831f007221ec33986711c8d19ce154809d011e008400a84d90ce603dc8a1486590ce0b8442088c50cbe0aa432e88c30c520b7c43288410a3e22c404f809d00aa014c02888771a7637d41538b0b20de0d4243bc05300a212948b38d2290cf0aa417088750cb62104293865710ce02740478051033e063c0808d070ce6343a43ac84110ee1fdc32b88790a4e21d2170c2e1108218a444d881d1d3e1f0c3958b0910aa20e428f883d16262c6e18a8706962741bc28b882309fa0a546974b0b80aa014469b84a51c852c2642085271071226e32f889b10712c1628687a895ff02fc1b242e18552023c04e819f0cca014457f82e116292bfe57f809d0552199402980210fc20c548014aff90722bfc32f885495ff2104154808f013a067c332884b85c2212a577c13911670c34180484b80a220a4918881c8fe33a5c2c9c4090b91163e2688840855f114c82942a9907221045828aef116612dc32086670f921f043d1871f0b262bfc32f881d0cba212c32082af0552186418a86a10bb2163a2c9c6410cba212c32f881d094a1fc425b86670f821c7c3e487a30b260c5419b8823160f0a5415545938d4217642c94b0595de197c40e883900aa014c0288aff160a04046924b05908222cc5778aff0cbe207441c84b70c82199c3e0871f160a186c25082ae960b20e432088b3108212dc577865f103a199c3e0877b1dd92bfe32f881d0cba2bde42587f183ca1fc2577c84110720154029805110aa149c5778d531c12449408b8d9f0fe20ddc1008e3a95df210441c88550a4e22cc25b86650c522bbc83387cb0f2e210441c88550a4e014c0288d2b1c1a138408a811719a636042a4848d027e141427e883c95df2bbc4258661103a19943f082e315c12bbe2c58c8e95c301441538d409167210442788390fee195c44dc52710a9222642088b30a4e148c44d487b90f6149c44448c5918a149c452485f90be149c4334ac98a16130c8364ac180a60144317862705a91a8e01d86a3205d2a862018496939b439c33349cb852a0c5c15549bd8bd241d24d7c7c30eea44f24cbc30b20a9263e82b8213234525ce2d48b1e928f05cc71842d786160b5a09bc517026d2506188909e91f318dc8c7428385120a0c05448f78a121e1a478c5130ab5))) (q (q (ReplayFast.packedGroup 6 0x3b5e3028c7c9dab002c63783d10b0e4382763c88900d231ba762c2a503e53b0605c86d69d733a146384eb183e600b40864ea784be24640fc8e2318d53a860638704881b10cc1c3840c9d3b092c74ac60118e13a4e2c3826518de097c638826d1906091c86f87b10bc604163478c80800f001c00481049d2307c43708f329d1f08fc10f820311950b1e63282c718e909f6124821f04f9398e0718e629d0b031c73fc11718d139d663d887518f139b608b8e049c7f12947024e3d886e3b0271dc06904a61d3271bc24b04a231c47de8c6e9c670ac421a8e31886610e463c8c7b1906167443a4e2383fe31cc15e8c6c9c3f3e848564e1982ee31cc15e8c649c2f03840854e138c02320a708cc651b36319a462c2470492092c1278c6f18da23146414ca982f205d46548c648a5314a422e4e0f85620fa4101803b1a5538261b58c729c0b04446324ded888232026eac181100136c61bb8c729a5702e40304cb5817e11723aecd9118da06c405f875d0ed21eb47a987b108860fa422e85290b0e438486e8c6f04d6437c63a817718ca07dc385c2bd18e514a61f484430f720f3c65a852919010c8e12480692152087c3858f430e721c5436a8d2b064609fa6d5c2551c3136662e28c831902111412e8291045e36646358c6d034609642ef87ad0df207c415282dd18e5367e15b8c729b3343842d882e718e5365e034915e9b2b42946334d91817e09641008d8187d22d226a0c24b112d33de0bd8c808cd70004004866a996b0014005824f017e10d436e87390bbe17842c3858b18da320405f824f0d1e31d413590dd0dae080c6354ca9a14e319a13dc169021d064e13d835f02da064a2cdc2f506263ba22cac59b0b292fce1fc8bf298bb402c05449ab8baa174c4d54aab899613445d24a7594ea2bac18b8aaa94db29d418f831d14d92aa674f8aa8986f046408e811f1951242e28b890a91ab235467b842118f92356212841b18f51bc605c90ff10291b4605d8f948b5311444b985a900620f720a7c63b05160b9c37886d1051623540a78d411f1a04545f64c2b89c230fa5e3ccb518b1235646a86850c0a156a46acca3187e18ec31f84e08de330ac05c86f10d0e30dc01d863b0c7e0a2c10e82e71b0201dc3658f530d8201840ff8c1b0c0234bc2d18c430b0e16cc61d8439178e0f3c25f88d4985718ec14582e71855308e22287988de330dc31e863b0c7e08741ef86050c0216fc2c38d9118ba1bc461185a318a2312e1f28c4a8de307fc88386f70de238126c8c63b07be18fc14583f305ce23526c0c63b05ce2f7a61bcc37045e188417e4d59870e35626becd5508b5356620d88151aab1dac3af840c9aa70a946d54c3785162ff631d906a902b106c40a46d18c760a2c1738bfd0da202d40568c01029e2f7a368c021004e30dc7da8bfd01b22fb431e8cff181600ec146828b043a1b44674c11718011b460178019086218f431f814f033e2f7c29d846100ee30f4368877108ba0f7c1f783bf187130de31e8cff181600ec5fe80d917da0084013802d0c3e1894142821d014a045c6008ddd029e0b4c61b8bdf03e602b403b8c1b0d9607fc15386f919d130ae3028c3c97fb0a2c31d82e71a82181461e80b9019e008401386850c3e1a1c1468285022a046c5f68c0101c21c140bf8bfd086243cc82e8165046630ac8008e3d186d353e0bf8f569a8318ec1738be4996712ac3428557194732cc31d863f194612b425b8a3a994718ec6a08ca29a9b30ec2528c409a9711441ee4d4589622d3a6a0c4b114b134d67b8845a9a5f438448c824298970ee46254d2b84aa1782007c00f079534966808889157134462a98f089a1f18bc2e18c848f8f0c7c3e34d0d8bae08aa685c5d313251bce32386f2890711b425884829a0f3a7c77b8e9a99f3252c3178cc099eb01b40388ffe99d713545ed494b8612252a673cd8919c3045c69b4cd3822a3362662c2991295330e038806f05323b52660c07300e2173a65fc7cf1f82382a150c5e922220cf209dc567005e084c15090571fe63b54227813b083132e687081cf0b9508e631e8238996f489451d4cb587d2314a659c63f196628c2618c0b9016e30c20f6c1a303fe07b2659c4c51481329e4738a550392257211cc23903ad328e31f8a34993f084c68c4c9b9e6215da601c63f17aa132c5184be78ac243c25eac63b148d2f360d986548577188415d4bc78c7628725e2c56d0bf2172a5dec3171d360d841039146976701fc1224ba9881240d25d3c63f17430c4c813434f869e042a5cec2d105aa061c73e810a972f420c87b4b8d80363f925c2c5f91a191ae61928649160e1ae47b04b83874a143c2e98f22960f079458343c1878213541de4b75806200a4011801b061a47aa5b9c63f0a2a1a2a5b6c523229d2da6344824096cb01342494b63864a0a541764ab98ada2ae25aac51d092d2cb62f39034956b18a46014a75965a2ad41928a749693110c6a74b47815a018259cc65303ca272a592c44907b52c4e45c869e8e33072452f46ef93be07244a6419383261bbc38c4b0b823e045c69f4b09823e045c69a4af783f207d415f8f1881ab03540944ae1837e086a4d7c38b09da1042462c1b91f890e4e1c983bc918706fc774436786ce1a2a458c01911610bbe14a82ee916300bc1de48a78872089491448a5822631ca3a3c7470da1) (ReplayFast.packedGroup 6 0x15b46a54181804e0084208859518ea0a2463680e118ce019c07280e3011200bc5ee818118f21f8c1ef83f907fa0ffc63b8c7d18fe08046388ddd18d205ac1f18c808303009c01080d1082202a4055859518ea0a2463680e118ce019c04481811906162c100844318e23774634816b18e63c2c15c836b0f62490434685e483030a240c08c6c935f1a641658c848db305d464044119de2165463a841118e60ae413d441188620a2463680e118ce019c0448f0b0dba1ec43b086d9190610442268c790b16177a208c0e118ce019c04484310dba1d8436c84108e17382c640441198f610c403380890dba1d8483a841109da3202208c431005e0064208838b070e31e463b83f907791b662188451089e31e464089af18f5165638580e501c62f742ca870b10aa03846338067011205cc1448c6d005e38dc36e876119021b6463d84ed1a9710441c58d4a8db3319c2e286d918dd38de64084411a97352c63c48558042009c06880ab017202a42258c7c8e1703846338173051231b404480cf0042009c0688c830e1602ac05c80a918fa112463c8c810b161a3c71b87af10a938de05c8c7d1902111c63d84ed1e7e04a2385cc830e1603846338067011205cc1448c6d114a1b743b08f0b0f6200bc6408e370b1631e443a83d91c6231ec1fc8c7d09da322463b4e378d1e022442a48a5888610fc73a470b81a21c2c330810e8e1703940718bdd0ada18ca144c70b0511103e068810e851300b40f940898112091c016828903e50f3e7058c7a851302241448c8304b60f3a144c089048e00b47e24089990231b41288c6f04b2320c2e28c7b04ae31d414482fb18ce0ba41258c71004e22940108ddd18d238dc63e8089019e13b470586ed0ec21044207838b217e31e481e811f18fd0a26636824b18e203440138247114a095c63a80211bba31a4054825118de0964641802d17ba3ba4144835120ca0a7475380e503752296636825118de092c638825718ea0964641824701a22f747558eb106b6152c1ab829d18d20dac2e18e7d059622946324eb184b2320c2278c7b08a231e41c58c8104a231bc12b8c750112033c17482fb18ce13b470586ed0ec21042755c2590bf6320a71bc259190603442258e369d4f1a642e186329d3b1a6c31385c89c2305ec13d82b918e91e2e0bc81751c210f8e02a8541095610dc05c80d117ba1e643b483e3217a01cc1ca844d1d7e13a41ee878b021e165c00c847b10e51e2e2a080b901a21e2c24d8d558216319246ac43908a631ec46a83e3070e3552748c03107ba21d41ec843118f63a446404e9582de38f2748c3ff07f231fc63b90bf0a820e1c6aa87d89c630ff47f64e2384b212942c58e909aa710e4221843f18fa31e463d80730f7d25ce21c825b0e99246667b8c748fa3034408545658b160f3218dc20106350f8e05c845318f62354219845884ab095477b8c6c84ab0e1422183e30b0e0f347a984ab04aa31c405b820318d642f47a082bd18ea222413d8e3b18dd095608f8c6901a22f7412f8cf0801f003c0bd816f18ea31a4704826101a22f74400400f87d202e4221825500d2022c3cc86dd1da21af43a985650fa2162c63689191a0231ac152803b00c23a9c63284a5001e0e223e8c06904aa110c2b280b91e163cbc36e875307d203443558eed18ca3a9c6368d53021d159605c86dd0ea60fa406885870d563bb4632810b021e0a740728e230aca33fc63546d384aa082a0bec069043e3ca2068c0d11e3a31f43e88c79014a0fcc1f7897318fd034678e8c7d01a21f4471840d182fa31a4068806718ce060c0dd40d181a231b47558c831d3a3aac6418f1d18fa02e436980d118da05a47db818184023a520becf1d18fa02e436980d118da05a40be818118ce31d403382571f6e08047558e1318e11b4e2c387d118f23c7463e8169014a3ac476c83d707860e3463d806b217e1b4a758c0d118da095c7584ed99db21f441ff8c788fa33c7463e80d118da05a43e88c65030e060c0bf8c7518ce3204634825700ce02f41f48e3c9e470f847fd47d19cfe3c7463e843501a231b40be818118ce320463a80b9094a1f42758ceb118e93c767558f018bfe320a77bc2011e293ac60c08187037631a24b9d03d18ed231e1fd8b2481a303440518eb118e50f3e6cf8c74860f168c0fa40d181a23aac64140d19e0203440ddc11718c903460d881b918de06ec0688c6902fa0604633830718ea0bac3008c6f18d631c411f821f118d03460688c6501463aac6418c731dee0af469840d181463c741528eab022e017c6418c691dee05f40d890dd01a232044b9858718f20e2425284410dc61d4c1e74f1d814607cc0d88eab1dee320a78ac60518e13c060518fc49def31ac1018e949d573aac76ccc7f217a047c0bf8c689d573aac76c8c689d57028c08b8c6518e63aac7588c6c9d57029477b811718ca02d40b4818718ea096c0c18c6700ce3c2c3d88c810d1e21542c3858b1d5631e276ccef702fe05f40c08c6518ce320463a8ed918da3bc412d868f00ce05a405286dd0fa21ce425285e318f2161c7554ef7888a3202758c2bd1d613bce2218439087e31e463e8c7b07f63b2276cc11718d23b64778c0b701723b5c6384eed894a0f3a76cc18118ea096c640868f088a05f4633806702d2028c04586dd0e661ce42f1858703f24384152894718dd)) (q (ReplayFast.packedGroup 6 0x33c12e826118de31d415383e3071107c60e68c7100b631940bc81eb18f212940418c670112033c068826310aa07bc7a381f1054a0a9c6348c7506de04d41a841f180b606ea092c58b040204920e6c0b700b631940bc81eb18f212940448201024a162c64181cd03df01a403583cf18dd073602d8c65011205e463981eb18f212940678f47022e42f415282a718d231d41b68f6c824b411443383d0810704940418c8300b63194010802701a2098c42a83dd0106320c02d8c6502e2019c0f58c79011210c4227844b0dba31ec6408c7d0ea60732092c0831906016c632817100ce07ac63c808918e202dc20886dd0ea60494227844b18f6320463e81cd871612941f483ca824b31c405b805b18ca05c4044806708221b743c6812518da07bc1538c75054a0734091802f0032008401380d119020dc40f881eb18f2016c63284a502e200bc346853909d213b420c8c7a86e307ac63c805b18ca020c6418c71039a07bc152812518da0a9c63a8c81094a02dc0b8808900ce104436e878d0daa1b9c06783710d1a14e427683cf8b8a31ea1b8c0d106b6171417483ce83e30d6c14f8c8483df07ac63c8ded18e202dc20741cd816e020c641812518da016c63281eb18f209bc63a82a71bda103a041c12518da016c632817103d631e4044858b0886020c0e68c71016e07bc15386a518e9073604181eb18f20494636805b18ca09741308c6f18ea069c1538e231901020e0f58c79024a31b42c5805b18ca033c010802701a2073404180ab017202dc09680a918fa31c4153844718ea31cc6408c7b06d63f5c65f408383d631e4221812518da162c02d8c6502e2019c0448f0b0dba3cbc3a981ef03e231c41008083002204041e841f180b631940928c6d03de31cc1538c7503d631e422181710112019c78587b1039a162c068837083df07ac0f78c78839b07ac63c8443024a31b42c5805b18ca05c40338089054a04b478586dd0dea3cbc3a981f10022017c1e6412d83d631e402d8c65019e008401380d1015602e40548c7d088e32043a78c7a824b00b40968125016e07346384125825a10440168125081d10460f58ded18f104b6016812d04d6367c0f9412d9de231d42cc859f025a07ac63c8c8303df110c0f7440f83d631e40f7c05b18ca019c0b880cf011245dc7a3412d83d631e4641844300b631940b880670112033c017802d054a083463880b703e6222436a80a718de1b9c175812d09d242ea0f6c44918f907ae02d8c650b2a016c63281ed082231b463982a718ea103c0f78587054a022401780190042009c0688bdd0d4a07ac63887bf06d631f41ac835101721a3432e829f0b2e16743198c8301d2319c03386da83d7103c0f78587011200bc05b820103d611441ea83df0cd63eda0f5c089016e103c0f785870402365c637805b18ca07b41538c75054a320c6a081eb00ce0d746ca41eb816e3504140800903d61c5a352c26104ce31c463780b70402365a208c5a303dd103e0f7840f18fa10e42ce8c82881f00bc2188fee87a731d48588c6e83df016c017840f07b107b602d8c650112033c0178411086211342248c8118f631f40bc806b01721b747a38771093631fc0f683d907be0fdc40a8c7683db1044640805b18ca10c40bc844918fa02e40678089089a31ec0358f47093631fc7858f2f0b0e0f4c08b8c7318d2168c33a8c6d09ca138c67781ef03da154423b8c6f040231ac24b8ce518e11046017841107a916962d280608b87080418d85a5800607a22cac1791901104602d840f87fe42f21f1c6e119dd0f7674280a8841b097c0168ec4824b0a940fb405b824a016c641826d18da08341348c6f04c631c41008fbf054a103a144c19f18d10836092805b190609b463680e118ce09bc63a826918de0bac0d38089041a1bda02dc28901c2319c03380e501c602245ee83e318e2104402d83dd0b4231e21eec4430daa02e476b405b88221bdc09283e318e2097c63680e118ce097463781a70512019c04488a50daa0f7463c805b01050f7609280a7005e0f72208c0e118ce04941f18c7104c231d412e8c6f05d6097c63681a7011208367a1820c87c70f8c6368c73057a103a1f1c201005e0f8c21c844318fa38c463c43e3816e0a240708c6700ce022409280a7005e03441f18c790b16404437a43e387ba0f542c383df1f6d0a2607081818db2319a092c0e501c600bc5ee8411024a31e42d083dc82d731ec2c38874824b04946418181004e00840688411015202ac2ca8c75051231b40708c670112162c22183e318d205ac6a543e38156360415841258302009c01080d1082202a4055859518ea0a2463680e118ce019c07280e3011200bc5ee87e3135e31ec2d286a51c6e18cc2e18d0f18de0a940d38fbf0dee1be47a1875f0e9a083409283e28d4b1f8c2088bdd01a2038407180e50b2a31d44d78c7b0302009c01080a90156319c04480cf05960d6c1ac82e906ba3bbc63882810e2a1b9c38545a597ba034407080e301ca165463a89af18f6161c2d286a518f126be2e085c5135e18ca352c181004e00840688411015202ac2ca8c75051231b40708c67011210ec6a5816b18d20ac41f486a49a97019c37a82a51f5d1f8e013802101a2104405480ab0b2a31d40708c6700ce03940718089005e2f7434c8633190205d42e08c7b087a13b436e876107c7) (ReplayFast.packedGroup 6 0x2261fe8c78810f00ec10180610d861c6c13e405b80b63e8c63c405b806a0994637826d1906016c221826b18ea003c05b8087064631aa043c1b1215d016e63b83e500b600d41328c6f001e09c40438cfb1d1e31aa043cc7707ca00f402d803504da320c221826518de01a41358c75048e003c0e68c69010e080c6358c7301d219d42aa84e4810f02dc70c86d680b700d41328ab8806b014c00780b701a200d463e8f4918f601ac0438c7900b610ec10185ff18d631cc64190dd1e8234c415e824f0b0e31d463281770e9a3d4c3e78c80810f00d463e805301a21124054802b0b460ff480f405b990200d463e800f000e034404383eb0bfe31fc641805b049e02dc8218713000e03440448c69039a39b2044c24f1eb63d5a043c43b00d600d463e800f016e17fc641824f03f61aac36b858700764374635405b83e205e47024035801e021c63c843500b6161c2cf8c83049e022401a820318d631cc3ae8f410bc6041463a4035816e0a2401a8005007a00ec3dc8c7718d61d442c181b10e363f1c0ec4089886a0fa405b86bd0d8a1d243b8852880b7003c06890dd18d6080c0fa817d1941003e638800f1e2a31f402d8c6d04be021e2d181ee80b73c5463e8c71001e015406881cf00b610e42198c8318f6098c03980a880b731c47098c7100b6022463782511e2a31f405c81bb011231bc0d38c7318e2016c043891904c20dac3008291190608746d541cf811231bc1288c731e2a31f405c8c71001e016c21884511902320c0dd8e1102f231920ddc069112d02260448c7303fe31ac78a8c7d017231c4007805501a23ee40dd8ce5089a11441bb836b18ee320463d8c8318d231d41f7806b04b205b471e40899e2a31f405c8c71001e015402d80d118e6073c7dc8089086211342288c6b190231ec64181a300d6441c12c8f2f050e077a0e7cc731e2a31f405c8c71001e015402d80d118de01a41288f510df23cbc13d81cf015210c47858c81050f38447248c64839f01cc0e7880884f731bc03480b904c609846418c75123225ca0e7c5970b3a1742044cf1518fa31c4007805501a23ee4672844d18ee31ec01e8286801f18140078c7900b6034463e80b907d210d41838c7b1f523d4c3b6808918de01c47d88c6d0c02116c64190bf04b20e2467281ff18d5022663c805b18fa0c1c63d8fa90ea23cbc0e7808918da094467783510fba0a9413d8c648113081c183800f01a202220e7c207060e31ec63c8c7d001e03441b88c6d0113073c04485d086e3016c7d4874b1e86069c12887dd0c02320c48c86d304c23e421a8c435017231cc1b58c7512320a9c71d86f919dd0c1e00780d100e63ec46368c7d18f218046418259071207fc63583070516122c77743078c02320c63e8259071207fc63583070377097488e400f98f2016c1a8868903760dc43008605190631f41cc8c6d1a5e16cc2d683d118f632040078d9918dd0f461f480b91f523d4c3b6881518ee0f3e28e83b8873309641c481ff18d608bc1834389817236021b8c28b0377016c3008c830c0a31f40a4800701a20dc46368c7306ee31a40dd8e6c86e30fa4218825918e60ddc1b58c6918ea32043eb868f1f561dba1a8cc7917ba0dc41a8814886e32f743008605190631f43458231060f0c1c6374351a02631ca144c3e91a550a1e1f786f080b7016c76b41ed9cda31a202dc0b90c02320c0f68c6d0b1631e42c3805b078631ec1438f2118ed0a1e21f83ef1ab1016e1ef805b0c02320c1fe83ff07f231dc63f858710ea31f406888d50a761514144405b83da31b42c386010c0a0a1c6418c7d04b2162c63c805b017203446a983c318f632040358e0918ea1a3c0bd86dd0e72178202dc3ff18fe047c02d41ed9dae161c8708c6f01a21804641825f194207b463c8307801e32020f6c25f03de07b2163cf1903e9083621a83e11fa506e663c8c6d049602e4218800701a23644641844f18f63204035838b07d21e2c78587990e9a3cbc35e8f53079638fc15285a482fb320405c8431036206e46358c6f049205f40fdcca903e305e40bd82c683df3a4418341eb818e31a40e6cc7303770af40dd412d8496001c06886c10df2170c85e82a5022103a663f824f016e0fac0748c6d04022d22074ccfb057a42f2073c3fd0786407c1cc85c8811309b42cf8ca081070e345f9405b9b6231a2005c7d1000f07ac63c8ded190200b40038c6d039a09ac762800718da0734135805b18ca05e40f58c79094a020c63380e901ce0224067802d17ba0e243718753025a3d1c034806b001631bc63d83d10b0e07ec2e382c90c6504b6016812c839b001c636802d18ea07340f780b718e2097c096c12d0b0e07d20f7cc7503e207ac63c80cf00b631940e683890dc61d4c36f800718da05e4252808318ce039c044802d1e8e38ec0058c6f07a209942c381ef03f6320c169865f0d1e22a20f8c1eb18f2033c02d8c65039a0e2437187530dbe001c6368179094a02240f88f471c763b520f8c08318ce03a45ee80b718e2097c57b8587025907360038c6d041a31c405b82a500b631940bc802d03ee3a4c0f9400780b6319400382a706e231d2003c1cd18e207ac63c81f11906162c1a8805b18ca05e42528089019e04b40038f4686e3073463881eb18f207c4641858b06a203441528c7306d60d648b282e486a307ac63c805b18ca))))) (q (q (q (ReplayFast.packedGroup 6 0x1d045914351896e1aba191ceef00110c6e0eb8f8f03b50c1e2d385ce85a714348d342bf899a11542958ee484f7167c420426d84da09ec49042b180ea08840a142ad872e0f52143ca190503283c13ec3ab142109ee487826d074a244a136c90d121d09a67ea869e84cb0c5c1928af884ab111c20c42478836107c7a6422d887a42e2106c289086a443a0b0c163008a05820fdc04b008e05920f9c7870c2215da0f8c30f16e507be1cb83d883db175c2e989ba83d7173c227909a83d32a5c5ec41df83be080c0ff8d7883bf35ac1008d6883b308b42bc41cf84260c2c12141cd949a23944ad8d09149d06ee2f38878837317b47fc41a38c223aba0c0c647147d048633681210dca1f2a0bec30d05fd049e093817d099613445cc417d824e2edc09384c5173505ae69e811519bd04b68f48119023a32ba092c6290c620b4a082cb1f0b9503a6145837881a3196c6cd82d2819741d41c985c8811f0ab424d87b281130c9414a8101097e23fa043c4b100b501be7aa815c80b711b41d5850f0901015610985ce806b0c34007c63f204d002e21b817b0f310026188837c800b10dc059841d09da04a43768f3f0ec21b34205800500f1001e05e90168007012447e40018016319473f8001001e031c4628c708003003c0008e330002000c00780cd000e31ec6f6817c800f10f46404003800237b463c800f012a024c06880cb1aa631f4641843318f60e547f54001800631b4000800b18ca045c6398c69056e3f2a001c00b18ca000c63581a300aa001c35e8f3d03d231cc000800f0156045c0828c690f320db40044007800631ac01d8055001631940078095217a045c63482b100b60a2401a8c76800701540058c65001e023c003811718d20ac403786bd00b631dc0018f2f010e01a40358c6f179a31ea043c00f001631940558e491901000e02a800f0016319408b8c69056201bc35e805b18ee013c001800118e60db485e8cbd03d1000e02d8c77001e023c04680070342000c0198289071a31e2037c00100163194639811718d20db402a800f01562f7479e80090f3204140b88fbf18ce31bc11a81450d1500260348067001231bc6338c8703d101560058c65001e080475c4035a07a31e2000c00b18ca003c75c8001006a080c10080e918d606c46364035801e02ac0058c6518ea05dc02a874d0df21e6435e8001012a021c63b806f18da0a9c37a85c30112161c02c8289006901be000800b18ca31d40bb800f015601543cc86bd010e31dc049800701a239b46348d3100de31aa02ac00118ea002c632800f0126023c003806900d600246378c7b00aa31ac0d9865518ee03a404386bd1e7a04946988c6c824b0a9c0f440e9801e024c10081f318d9021e007800701a2016c15881ec80ab00040058c6518ea080c02a8c6d054e1fe202acec7000331d4000805518d901be0078095010d015602a806718ce01ac63d806918de003c04a8bdd21c231cc2cc8661056a18cc27c839a80ab002c6328177001e02ac04987990e9a1af47a9808900aa01bc6388c7700b6080c63590f921ba31e42c3820c8113002c632800f056239fa037c00b18ca05dc00780ab0f321af404a808f011a001c5ee845300aa31c40668c73056a0afc0378c6b010f383c2518c7880df06c470f405583d6003a01acfdb18f10006152800b18ca31d40bb800f0156025485e811718d20ac40638c71040200d463b903d18f20fa404380010012406418d4035807a016c1f786d70d7a002479e81e8801f03a402a8c7d024a01bc63c800f006a31b41258201016e022463b803d07de1b5c335806b02d50226092806f18f2003c01a8c6d0496080405b838d01121d340358c7b025a161c33583df1d9104b60378c7900d631ec2268fda811301bc63c808907aa0224092806f18f2003c01a8c6d016e11442268c8318f601ac1ec85871a810226007803518da080402a8c7d0d82016c63b806f18f20f7c1fb812c80b700f41f78d2a80ab17fc044806f18f206e4641806f18f21124068805500b624648588c6f006a31b4092800f0496080437f8f5080b7060463d806b00de31e4224812500aa003c01a8c6d0496080405b80d10376365c02d83d2837701bc63c80890373161c592405b824a003c01a8c6d0496080405b800701a2016c37a408980de02220c0c06f02fb31e41fe8ec8824b002c85e806f18f201540688ef31906320421b843d18fa31ec1fd8f490be60f0a084c59d21910416152800701a203fc702406f80de03a600380d102161654632406f800e0344085806f18fa3c04007803518da319412580b7088645dc092406f878a003c01a8c6d0496080405b80d11b2206e41f48435190601bc637807104d202a40288c650b2a1fac043c74d0dae3f8c37c8003020207a2037c03518da003c1008d9119060f140dc808718ea09bc074859518ca4054037818081d300d463681a700d210d41f4800f0496080405b800701a21d347f186f903d204046aa4087806a31b40d38069086a003c1258201016e001c0688cf70e9a1be40f4805b854e355201ac00f006a09b48c9803504ca31bc1368c83001e02dc02d83df010e31ac0828c7307fa10142008c7918fe31dc12a80e8820b091c1328c6f04d631d405b800701a204140be87130faa0a046398c6906ba3d5c08490bc82fb01a405b8cf70f3104161368c830886) (q (ReplayFast.packedGroup 6 0x189c7a485cb018a20a243bc67b106a0d1c53e8349006a2cfc2db85b116b224440fc8b5b077248cc430c1e5183d185633d85e9106a185430487c50e4619a45ae8ef90b620c541a3891116b63bec53e42918cf6216c5798b1b06c105f62f488770c5620d41488349042e05f2148c6a1002a0a4433d883510ee216c579865716ba21fc3048860852320d443b862720ae216c04a82910e3921de41a869d2016005433d887716ba216c579887f106a185430485e9209e16c44888315068e0d2c5ad8a7d015207943fc82ab04e2403243bc0150cf6216c579887f106a18242f4904f10c30c541a580a90d6a1fe242dc835109f0cdc38348358cfa279a414c31505f6221c1b140db81b6059a104c67b1d6901060208223034a01dc7b7820890030dbc6ea47fd9cc6042a090c4bf0241077e3048613139903fe72d8dfb01df162c735409f8ba6169200ac0151e1d027607f817b21d1005607780150043118c455401580423dcc00a40538a261a2a011c5152101005600a802280a3487466b402380461ff4010809f013a08040ff883517fa33c4427402380461ff404f809d00a630944308dad10024502011c7fd013e02740ef801500463a0440088350402080c45140238ffa0144656811d023207fc655401580463c3c00a81db10b600820efcf0f0042008c0ef88771051077e42787fd00a6047c0ef4877a072216e2dd82e6909f03bc78786050b7222945a948399a0a04646c348358ffa014c41a81191b7607fc6f7483580a60144416cd1703fe3482411c30d1c69202e27484188ffb1ff4411880a9053014461b48238b7a2c9a40ec317130e3a6a3fecf810041194e189823c8b4b19ec47b4529896e1692096c5d30ca500e62e9856122a9008601c882900420054294847f01ee4514427812d00a20054010847f01ee44cc0c48053103904b60288015004211fc07b812d226615440c4883902022fb47829077104514a641a87fd1e1e20a4028882d10b614a441c485b80a22c2c0298051103b207441c82cf1d460c5482c482d89aa03ba3fec039109d03c60788d3e8d83138c7284269891e2c7201cc039105a09a402880530d822b048ca89b51d8621dc26d914484d320a404f809d0b7a09a41ac885b0b621ff418f90da8ffb00e4029888521321ff242dc5bd10b509a607786570c7602740e18268915311b48b445f98ada17e481448a58a32232244fc631104e08641824897809a482243cd07320f5219e20e8d7290ab476c3df8a4a88fb144c28c847c843f087c64947318d360d6a03dc433083a11647b8807a82e705cc4a382eb0e621b9c095482788f611e401944398872117240ac055089e415a404c04703b51fe623386068fd719e433e8aec8fc713948d047dd834e094410547d78ae208442e547d5823235fa3e8c30b042609023e7c0671f2d163e1f4858e8f7f296c2988a408f7b45ec5e947b98a7229623d0c8ef0f2b07244b2437b830e05fc1bd8b2e858305740b3851705811e2e03482490e991db6109836483b3175413b81c903b11d963b28b8f0bae271a3b2c5d50ba626a23b0c5d50ba625520d7c4af1dbe06bc1fa44f595722cb411884f48ebb0ab42d5470b8bb21c2a3abc5e90d351d463e38aba8c07174c3014711863a1d2235bc6b70e211c5629187148e9f113c20c474b840209b23a4c3631ed63d8239cc20715711ca602785831f911c5e53589f884af0c5c1774133899604ca129c25704a6379a38ac31d0fc11a5619286948e272a5c5e7453f8ba614fa196c17b06590e260c783888e23142c8c2470b8c9a45d237fc311237d1bae0ba86ea8df70c44413440d88361032338c6210ce11be621a8f228def0a2c7c946f5806e2d1a2a5c2610a9500ae3468710803f00ac00f419b8cca066a378c6390ec9130618684c08ddb0a7473e46e58a3a443200fc017003d066e321819a8dc70c3c39444c988761322370c51722a11b7e5a58b5f0a4e2d5a36dc5c90b9e11446a3443d83ae076c0d98b68836f012c0db42cd887a106c2a18c89246e1f62162c02f021a0b14166839682ef05dc78546d9861a0c4c2b446d380920e3c1de46cd8162442a196c25b06591b0e0c290b08d8318a467946bd82f61a3c36d46af913e3292355d1351cb11a9628c84d70aad19c6313862f03dd19ae13581f88ca714341d584c3172d180e31a8787209a1e84305889c8be7133416987930f2a1e7c3e290331139091e3de87570f0a091c277438996463dac1c445e3a04219b2090c101024117460cc83808b87194c5834599820216622d2cf630d5d0c6e145831b0e51044e23686470986142c3338ac90f861f043ba877b0906044c254459da09a199c3088c968b330c9414a86708b2f00942df44c5831e131489d4595852a3bf22bcd1211dfd157e26b810b01b203945ed45459b861bec24a453f8a1e45f229cc6351e4914ae26391fa8a5312fc91f44cf8d42180c1be44a38ac22272245c63f2125116e2638b8281d30c3c074445582de05b43f0434f8cbe0b441a782d4887f138423184e28877134c25f84cb1679107e2679211168212f45cc4411891e3b6a207c0691e71102e063819e87c701342478edd01ed0f8621c900e87bb35ec08b8d2287a715848ac43d18c920f1631a8f68873319f414a87ba8727157c3058db70b950dc618e920d20ce1f843e6853f06e10e26268906686e3) (ReplayFast.packedGroup 6 0x90a55dc50d07891f8667a88d5176602a225bc7e1146212dc51a48419a022104303491181ea03cc48848699a0207e44208868955b07945044aa78626454a54ec2011c4125ce46d81c912a11bc64d783c4841b0e14106443992e6296a096c5d70a1e0e94096406f821e429c7b2809102fe01ba075c10d021e038c07540138cca004a069c4c301a50d2605f8438834718240d142db8a2e0d220efc30b03bd023e326808e83d707ac2e540d185b603420f9c63703e50f8612783e08cff0e94378420d87d208320d1c67f03450ac613882b0800f05bc00341938176064a002c1750009096612c8b48921b473c486475d8c521d72366c0650d992a4e6678bb0952313445da4a7f9456143c51c47318e6229fc5494731898612dc548444b88961cc2542c1191a6d1ef687d87bc950319243228aa694ff12c454d4a7584b23a52536ca6d14e929f68c48b710a122e7a53dcacd0a1e2b0a51fc645147d29e69009227146929be5c8850f175929ae17183789483024c048809503320d6c19146bd888a1af251fc6470c922a724e6c63f20bd0c8619088ee93772b8c2868ac28d27190c349412d825a26de3098480935f281428689fc82cf011c02581668bef028c3fe434d869a17dc84649a98a363baa1bac3750ab5263e3339067234925ce4f8831d1409041687081048fc3130c89f40fb81f61f82489c51f17ad240e18e910891ff174c58248af97722f446c18baa824b049416347bd8f7a2f0a443c4190062086a0e0c1c10b990c6e187831a9107204c90647c78c7e11cc31944bb897628ba3ddc45f08ca02a21a1c343068a02a23aac1171a791b7e11e8809048116d60a78b2e8ac72d9424a44498c8614142918ee6855b112415641138a4e044a1d6c67d11f10e8e20a84fa868f366c16c42af868e208a132c6791d51078619d80a882070c2c4c7409d8a4634cc4cc4089943a004e0448013013a25cc4e390670f823a9408189e7064a285c45787c71429040e83387c3018a2a0453f810303e225a453b850d11f1040e53f90670f823a943e18643018a29f44d7852316da23e477385d9055e25a204ec01322da004c04e89c713ce419c3e08ea5142e1a54509409d8026022430a80c5150a2a0453c890314fe419c28587c3013a0c5447c89690ce606243218a7f14f22b242938a7a813b18544db8a8480270224188851b1e2e02244e989c713ce004c04e84ab2485027632488871421004e5a18d4512261ae44418325052a192431a80c520ce23fc3e187c10e3e2cdc1558b4f0a1e078423685b502061eec1d683a30ac6004a044c61504ca271c4f38089013a26ea07dc6df0a4614c45a6409d8712285a044c9d313ce185413289c7013a0224578409d939a26a429d82950c6a3a7c73c8b7f21d21f0c3e2809d088a022407d872b10e22cc404f8754939b02245a749c78c2a287a4ddcaf50fda2bc24dbca7f0fda29ea3e3c3251eb20bbc09182a88ea3067400442658ea229bc3a8826515591d463a883170f8e2a1243fc87f206926d628e9076935f29fc2828a7c912f41446b34861862a359a24cc86114310ef60e48a1881b7036c0b243818a3a421424a849908ee11d41de88970092036a0d4c00903520e024d4ca1d130f12fc5094595862e063c7818594912f225c1de4973a3c6285a465d17314351d7631686310eb9227e11288ca802b005444f4827802a209a0dbc015036d1b6e00a86da8d8700543614307802a0c1a191c015064506e600a81b8928f00547a44003802a000a32ac0150ca9246600a8c5c90e700544394911802a4182487c0151625243600a91ea8507005414148b9802a22e22fac0150be9130600a84c0829b00540a648fd802a23f2199c015066523de00a89b6853f005414f46e5802a1b92448c0151121235600a8fb49193005482048c5802a3bba054c015015100ce00a8032914717a482b86270d35221e4148a0e910b05f482b487f9d9216aa43cc5d700f920d618885170bd220d2425c3110a2e212c34548778ba6283a430c5d51a15216e2f487070d3618a4313865f09fa429419e484b802a36a4311861f1216417241ac68b0c3e1a6a2e0c5e90d36170438386290cbe0cf4852884a825b4224306904c81a7143c1d5812d0c16183484e80d2905314fc87b4565899615923d6c40916591a7659685be813315b404c4681840e172a30ac5d10bcb17a48b245d18bde16fa2d3c0150d3e0d0458982830ba1159629f9024873718a4805839a850f0c2c43c41df8426468c02a40c58cf2287c41a80c50cae1a740ef904f0b6e16c41a381f90772286c14388dd10c2274a1a5c30d223103160ef80c5106a18542b38565069645b22b2c6150ace077c34086090cf2169c2f485ad067a41d426e8ec918c6315422190e1184e09642c585e516ce2d445a287ad0cce3d4c3e185650eea0e1489e45a78c2a159c2d346158c2a077c8b6861503be13740ef83b9050e313a351c015104e1a8c0194615818a169c2e0c5130c5a189c27d85c10d35169e06288350697144c2f486a1067a1a6c17a8ffc86930c3483e42918ace0cf20efc0c51a6620d20bec0150b4d016e8ac902b00b5031658d867b0bd205f45ab8835006a2cfc0628ef909ba3a1c62340c5802a19ec41a8035167e17a430a873f052209c4303817d16ae216c579868106920d2c43b8b5d0986077c076869b1d3a))) (q (q (ReplayFast.packedGroup 6 0x18d425888a884fb212428d83a30785044e53e83c4810f30cc1018c1280eb015440a8418804301d4043814114c228bc0108a5b01a61de451e40218282021c332819d061e0a2c01091390ce60b8c19c833b0fc216fc2f884610c0d01d6043827d174e01d45108a270226288a169cb6d22ba112203ac08708522e9c37b828b05ae09f437180750df634547b087cb0f2e1f243ac87c30ec61e7c321842f0d2a034c16988e1142213443a881b9032a0cec00447518c0e16cc2028b9a8d2b2e0c51a442f8ba629e47b087c11d4a1f0c3b1866514d60c541aa85d90c0e114c21783ab1462275c51a869513d509f637b828b061e09f43a8826706761f8423088aa8853021c21487798c7e14747694429828228dc2148a550226290a214c14111d2008402f8a1884fb06743328390810f0504214827d16b223bc5178795010e296c28681a316be0f12043c27d085224e44778a3d12ca28bc1d588210f4a1de40438a4884fb225413e42d38ba6128c16949398c7e1464775427d8852050449c827d119b3d843e18a790cf223e213ec939119a3d843e1879f0baa072413e8d090cf223e42d98a7e885305042148a60964f3b2404c4429828210a44af4ac9833a1572214c89502822b22169c50d099a0b4c22b83a70a46149c2148fbb07e924ae51e8a2f01a6296a466cf610f861dd4188851b119a238446f853f010e300c34548cd924224ac28788cc84fb1e7c2be827d2436288213ed23504f92b2651485d70a7228a42878a3692731d8449c4aa7875615f249cc9390a7129ae1888a6a943f2c9c59849b796b629524a1c31122310d1e2639068828316e40a0891103d50c0614c8347060101ee059807a8b2717642c949118cbe1d5a43cca1f00be23ba2fec6350bfa1f0c33386091ebd17f63ba85fc87370e6c2e4443b814e3c6a1a5c62d12222d520f5c6650049036e28e801901ea036a0a0c9b7028207ac19a830d062627544e7894d13ba276433e88788283250c21d866506960c0c2b381408877145c553834b8cca26dc1a541eb8cca10ec1818ac90ace250c0a0c1eb041e250c0a08b6917492b2621d886d86262b222fdc219029910ee5d985fb136e10ec332834b0b720a4401a820710da2eaa5d9c66517492eae46d8d0711b12e6614a82f2936f1994356c9b706220c4c4a18ba50b822bca1a5c63d128605045d28af306961ab24dbc63d17e910ee33285fb05be250c5d2843b0a3a2e9c42d8af2887719942dc85ad087626da2fdc665028322541888567128618f45d285b9223217a40a085c920a60e745cc85fa899f11842674b99866e2dba5cbc4c709012dfe6e382031c512da62f48b69071e41d25b4c5e916d241d2579c5e9173126de2718b968cc7198c3e345fd936e1ea22fdc9430ace47dc76e8b7f0bfa17ec10d8af2974b16e40124b9fa1c248125cdd0e1116d2e6683a81410c0e052484d4b979b8e07fc1018dfb1c52180465c41418bfe0502308c21b0c212e3e2638cc89707132c4144b818ba617544b548d18ec22342466c6430cf23d841e287c311a223e42e988cc865715a419548d191a2175c490470f8e1e36f225ac02f005a12d42e582550476086a5bfc36520ea086c053909a95cb3efc7a287dc95b317a432e85b310ff15b443f493b8bd2181c3dd85be844f089c91691f0895b2b9456784ad15b1247648e893a96e7192414a90ec96cb072459f4b479f5e043c0bf867280730eac01c4ae78e0e17a4565c33f06822afe3dd9052923b1414286891c837b07dc44481bd06791ab62f4856706ca41d43568415012608ec2dc84688d5b4314328821a8c27189c3148b65168d184635684b4890b184433d867d0c262b9c55f848515952dc61da80228bf7007400d85fd0bf6086c20c85ce8adf172c2e6856f08310a2601d8288901f3e844074b6f967a106257bcaf706012d664d58b58968f433427e4a938bd22a4c3ab86070c4e15a419e4a938eae09545a3448389062a4a5b4c41916cf1a84052888e96cb09bc13385ca96bf182c59f4b5d852a0c5c8744b5b8ba617544d34b599722175c4e44b5383da2e025a8c5d30baa26125a7c63717cd12161d5848522b12d2628791868787242c054418585fe0d6417f8185060907061e181c100622d225a6c17f0a892a16542855519cd1676304859c8a0322d441384fc88f304e428b8479082e14025a5c0a722092d262b784b493432d242e985d513412d264d885d716e12d1e31384b4950b2a147234b4396fa2a2418f8afa968319642724b3f8c6e3b2a0e0c3d721fa0f0c05381c0896b12d42e44b3d8bf61a8256fc67b0cfa2b7a573c67b0cfa2b7254bcf7b17951c4e33e8ae683d32a5c0f487130a3e2f0259bccd31a6d2cc65d283a5170d2c9e1d383a916dd2c6e2c185be96270f0c87e9074961700bc1df4b0785820df2582cc8b022e324257cc11519f909660ff82588133179c04c44cf9172133a57bcd9b059d1ab6356841884f7222413d836495db37ec08c8d22892312445764af59d821b5c0568c9c95e7250c47e8ff295e337d41f48df895d32ba473440738b961734039817c916f22dc6f782031b590146578820100a12bc666881151a511aae355913522ad2bb672883e51cb506be1d281ae95c70e941e481ae9593145c8a947318e6247520f9c6690f861f143cf81f2958719f41e24ac1896220a2121c07100da) (ReplayFast.packedGroup 6 0x43146af82fb1be1001e03280c91bf237f421b800707ce03246fc80ab012a1da422c84251be640f421843e7819237e404a83df094e37ec1f683e71be63f9c6fa44a7894e02542e3903d1be5171e06483ef1bf1129e0648af0893b17146f340c9819211360488d7b07470f7408d83a28863047c6fd442187ba0e8e7678cca870f357c6cd8d2286d3460c684428782720a1a198c6751c710cb61898245047a02043104329805e22c40118418864709241d143098b060ee2180c49d116d08b628d8556843312f42534217870e1084116874300f105b633a8d50828b1a241b4855a81a3346418085c50b8e327c35a81d7042e086414c894b229a0cc418480d106ba0a94098832308621c742268447004222ac2fc8145065a05b46f28ddf065235da196cd6f1ba23734194c54314b105b6174825b0bc21ebc3998329065a05b46ba45e184b617842ef868f0b0e376442e858b1b5d051686c814518163232191c323033202a2180c299129645341988131060217ac0dc88c50dfd0c061848d1904320a64596885d0662184c2e4862706011ad645080d1174917e62fc88ec8c270cc4184829915ed17e638c89628557193c155926f0f650c0618483008b870c942e1430185322e7c180459b862a1ad436f44f58c6e286224bcebb0aad124e38383c38b6e2e9216dc601045e0d92151c73713f5085690784fc837f25cc50340db806a036c2d98ba70cc21ada06dc27d0ada33042f38b2d157218fc2b986650b66222424982df0dca036c24782a30062085410c81bf1d9202245a086ab08ce11841e18254854703d407985e71572222437282df0ada3304596863f0ae600cc0ed83950bf23d94595848b03861b642cd87bc81b7179c2d98ab911121b9413e86650ae60b7c596851d0c7e125c1cf88b1171a1b4c1c7865511fa0a8c84d80a701b6084c0e181490d22234448e81f281b72ae406d84f504350a8e59685e70c7e15b455c88890dca147424b88b1171a1b4c151865d0caa0b6c309866505be22243f1810d09161b643dec6910c0e0c8454242a38b5618cc75f82db05451b96314887e892714748d08ebf0b5618a42b18493171a1b9237ec6fd0f7a2eea2cbc1d70b7216060d98fe90b2e3ba42cd8929004a16048a985e9066e172428b8f1f04aa10640a490e2925306cc2cb8ee921463fa4666801d0096011c16d815d1252095434e49299252406c30349298bce16fa2cbcfe9125217a42f3859692533fa40eb86a1004907ee0fd8ccc896b41ec31780548727186425a83928b271f0c3e087811d4a164a058c0b10f151f662db8614883710cc20d87d8905b2e44545831f16011bf63de8a96893b127437e82030402344a259c4b3097224a224ec6fd093a20b2113c277044d24668798f08847f2224680823e921b006458548ff8126401a221c44508863972457d0c90d351d66314875891532a8424a48919bea11046fe4873a0ca3de412042518956490c09341a7834e0944207486b88ae2b8a42ed0e103560bfa2b5c56b03a216123fbc65b1a591b6e22686da869715fc1a541dd83ba1fdc8cc46bd8cc21af2424c63711fd117e829845f0b7d20d633c867d1301200618980fc8fc323940e4895a824b196c31d8125059d034614c833101a245321dac0f5076a2d523cad26b23c91de607a8b708eb318b43188b9c8ea30ea451040398c6e143c01c47138532265a35ed16f01b204ba35bcb271659188610881368bdb020406d45a783722afa1b5c6290ead04de28b813706d50d6e1ff85aa85830b0462941618062401200ac1390a2e41bc0b080148667169c260431b8a62288a13ec6650ae609f4010869521de0a2c535833f068217bc49d430786820cfc45c89190c4e1c7213ec57304fa2e9c34a427d8ae60c443518da5051619940108a6b062a09f41ad83070b7e0c6c2ec835512550c6e67f83111b4a0a2c82987d708be076c36f83330102012c4488b06860f2904109924684fb33fc1888da50516146c0ce87ef02ce188c310903706361c7401887d7042201fc2f6830704fa1062351c5730d2b075c010460b8baa2d92301c207178913c60e284f08be3084c0c245a7843224322c9cb6d0b2621aa2cec3a9171d0d6e55c8b2d0bce075c109820f045e3fc482985b31e12270c33984cd06b50e6e316839a8b1f19e438945078a322732280c615167513c64cb917105ad133e2b68872899b2ae44448ad8896b081c8de41f38c6a07cc305860921e1079e0f38f4a896313342e98603074e16721a3c3a9068d121628b850086cf08041b344838a0e13c2224c30f0b4d10be31b8c9a87030c4c1c0442984b61af21d1c0bd1d290986130880086d721743514367886a163a19dc4c30d6d0b061f28c4c82b718a49304021804222840a080210cca056c1458d150df629ac1a0833f0bea2464565865d0b7d056e01085e9074605040108665201220d444a90ab0e0e0c541a0833f066e17bc335893b0b7e0dac861860507be28fc34d82c10c3e03b41b3848502b610bc19d88d107890cee51f842903920cea217cdcb1ada324c6d38dc51b9202f40328a74885328fc55586670f861f043ba871f08510b061a09009118a0cdc41a83111d3a1a6c209862715260cf425a801b21a20b02214caab090622bc54a85c315990e8e0108849033a0c444558467099d0cee4a6894f12c225644ab82950ac2)) (q (ReplayFast.packedGroup 6 0x35ec03680431be6114c0208d7b1836020c691817f00c20f7c578838d01560f6408787590b41018664a80371bd601846d386911f9e3dfc6954061808637cc0308df7071e02c2030cc95006e107421980608107010c6f980411af60454665813f02a2357c0b8848f192a114c201808315e2028c1dc40839bd6019404187291bfe369c34888a6814737ac64a85831b4e1a44122889e80f30364134406d9bf62bb408e8f8b199501860598d3500f1010e1f78c95008a10940598d35008501262a8822c808b10dc6fe40418312046c08f83dd199637ec06c8dfd00820114086810b1b361af40528d5f1fb621d41ed8df31bee0fec27682cd1bf101160208189023e37ec08d8ccb07ba01140368187116602946af8dfd01b202d41348df30ff600f4086834f054a2ad4168890b0c82012484a9215192a085c20c8df6809337d401e81871be202940518d5f112237f40b780b5031212340308c9502c6012410b831301ba221c6fb406188fe061c6f880a31bea05bc05a81590186127c06e80c9070a00f40c38df1014a019c0b780b5036603841e680d70d7e0184348823306f5035e0d98da7034200c41c28df100ce062460c8c1d0e8a1a9c1d880d70aea1064869861d1bee37ac1bf8f9e81c33d4c3a6824d21a637aa061ca1309aa2152036c189074501160c48d9b07b901060c4811f1bf637f408d8ccb07ba036405a8c1b0c6218ac3178045192a00dc06182a505860a6414d8df104d237cc07080411bea22442fb8431006e37f40b780b5042e37dc0918df1006e37f4036809701bb379c12980dc812f019410d85c5043a37fc03b825b0d65010606c8c1b0216366c04b8d5f042e37dc1ca88751d9206dc1ad8da70b8a01046f340e181b209a46f9803707be1fec7648d9b1bee085c6af40c38312046c6658f6507b901b606180499abe37c401b80651bfa085c7fd8df71ea638ec3a68de704b617146ff40458312047c6fd811b19960f7405a80491eca060c6af8067030e37c4051804500da37f40b780d9054a0a6414d88f701ee0e0c242848f0192379c12982eb01ba2b4c2768df7072a37d444887fb0d61037617580670a5e0bac033812b02e63cfc29940c99be2062410d821d046608dc6f5837f0d220d7c0c989070a3e2412003c44d0192332c00381150156348a064c091012602544648c95006e37f4003862b0c620f9c0648df9011a306c06e813f1abe05d4070820b036a06dc1c181db03aa15cc2c1821d1be610948188747075d082e0488093012a232464a8065006e031c6f580c91bf237f421b83e70d22369c37a8af5044a1afc12782490d9237fc6f388670b8a37da070c0c71bd602440498095119232541f380c91bf2012c02686911b4e37cc37a82251efe40c2055c0e31f1901ee212922b008501261ee80e3021500462c18690800f03246fc8095183637f400385411bf600446fa83ff02120f6c3ae85a0802302440498095019237e46fe85431af6232464a8037018e37ac2a08dfb07ce01246fb807b084a00446f98dff071e093c055883d0d2202c62c180af88063eca055cdf9084a37cc6f5821d044a08846d38de7009e335203dc0491bee02440498095019237e42a18d7b1192325403280c71bd610dc1f3807b0442379c2e28dff049e0f843ef852d1fba1dba03dc091012602540648df90a8635ec4648c95086e0f9c0558d351ae501260648df90a8635ec0488093012a232464a8437071603246fc841d07ce02ac6be4007819237e46fe843707ce001c6fa8049192a0a246bd80c71bd600dc0578df7083a0bec03d82731cf502be0638deb015e03246fc843707ce02ac00884590ed61b246b98221093900460638deb00ca03246fc843707ce02ac04a8091084a17146f98de7213609240088f430e121b5472481751a46385c6af4011844209241c7820b215206840088da70caa11ec19180b102ea05e46af80e11a450c8e7a983cb094a39dc7c58d22851306241f640c384d237ca057cdff015e14da060c4e9213502be03280c91bf210dc1f380ab049e0d243b487990f9e05e41c34049800e37d46fe80af1bee03246fc8dfd018201246f940c188361dac3af840c809337dc03580c11af6030c6f580c91bf20f9c02483231bcd012602480c3019237e42108289046e3352144c6910512369a210c6c50ee21082057c0c91bf210dc1f380ab015e1172210c3e7019237e421b80ab08b902be06080c91bf210dc0558769094e030c21040079bfa02bc0034421884237aa057c0af1bee108429bcdeb018e11321f6c3ed0236332a210c24f049212746ff43ed8122171a057c0c91bf210dc04883ed0ed61d7c36485371bd6030c0638c951af6107405784208b8f3b3c1ee4537849e37fc0648df9010610346f943ed87ce03246fc80ab08b2107464a80c3196a37aa003c0c91bf237f421b8007192a030c0608deb07da03246fc843701561da4253c7cf08620f721f6c3e7019232d46fc4007819237e46fe843707ce02ac04a8065000e348c0bc87990dba1da43c68459084a10746f98df71d7e13a429b849b207a37ea003c0c91bf237f421b80ab012a024c04680071af63a846f583ed0f9e10c66cd8d5e87db0f9c0648df901561da422c8349084a37fc0418df285f700dc6f58065019237e421b83e70156024c20e807b08b239ec10e82210ed21a446f387cf0016) (ReplayFast.packedGroup 6 0xb0e2db82c3059216f41dc42c9862222fa161c2c31e1a01bc188863b1a92409c2de826c80df04345a3801900dd0b0e78682870202235a143c28711c50aee14581d6806f00dc5214289a39e1fd2143c5bd00be284a13fc05f13a509ce67f90b682e73c342d8828b02e622da134cbbb15ae0c7458842638c6e23a2130c7d51a05097633a869084a7148c241424986d247c211fc3a70ea108de26385e28087193c021406d862601b211accfb047d085618985ec82e3029410a40d582e20352119c0710bf504b6263812c84430c445834217856a2e7a10ac0a70895069e2b083ab085d064e18e83928323084c31282bb0415061e9288aa481d305940b181b714b2239c0ac89dd04fa0b8c52a85ad14ae07940744159836e058c0ac85b9032505660ac8a5482e733ec74c86f681d303a4335800482c7058c52b819102ca058c52b81730bde296c51381bb13e219f455c82070c6e174c0c389dd16c61cbc3418813062603f406d8a58830f289c2e9816314ae17bc52d8187102616c43dc418782c6295c330884502ca05cc31f85ef14b606ec4f88ab9040e2cb42b68a050a2a11cc3e38417099e0a4c2b191bd09561cb43e29067100229620b9ca2702c6295c53c8a350b5a29542e983ab0b6216cc0c38a5882c7161c5028165043a05cc52d864b036e29645bb87c30f821f343958ea50e3e1d040b189dd207636142ec85db042a27c45918f751d36272c0b780bb034d08560b282130206415c5a5862d20de15ba0b1c2170b0e06dc0b98a5916ee1f343a087c11d4a1f0c3958a5b0c9628140b2821506aa3c4c45e83610bb2176c2ee80bb02c6084c110416386ca058c52a422193e2296c5028207237a0bc414b884302de022c79f87bf0251085e2c381b702e629645bb87cd0e821f0475287c30e5618d452d8679140a210c10a83551e2617642ed85dd042e27c45918f750f5205bc13880bb01163cfc1108207237a0bc414b86ea844305943eb836506261b7a10bc16505321db452a84f122e508560b283150e2610e2105c30b0be105ce0db891102e50756149863282e7161c0de81728327064c473416582ca29640dbc8e70b7a064e02f8a16832316b452a417393ba239c16f807682cb25740c8816514ae05cc0c981a18522165c0a0419392ba19940c8816514ae2e940b9c17314a906462eb8a2682cb25742d68a550baa059452d80db14f228d4265920c82cb13342d68a5512ba239c65381650baa2e143938a05062a1ce411341658b5a329c473895d14aa17543328a5b1ec21f0c3868ab902ca081c9108a04830f45b42fe4159944e15cc0b28a5702b20eac44a8a3482eb29e429c4173994e45ca0b2ca59170a296c7b087c314aa1a5452c85b3142e059452581f1144e28d48b6853e82cb1dd42ce8ba7146905660ac81638ba6289a0acc08514b102ce420800480f702cc03d4155909617020a2c8490f8504ee2878f672056128a095c8a104f9043e068827c81c3180435040dd8b6e2e9408780e1003a159c06e871d0c7a0a442f4907508321c1c11a8052821f16dc35640f78bae1e1a070c493249a16dc07085b901ee138c11640f78916146406e90e30ace08ec38e855b028a499417a82f71fe60aa43ed40e1a49a159c06e871d0b72119c2ff836520ea3e1c249839d2292038424540eb8b6e16e427140e18d8608d42c28ad5071e0aa41dd40dd8b72139c2b3863d01ba0a2c1ce85b70b5a18040708365003600642b480d1191a11f4249833705f10386273828b073a159c31e860501c2452428c837481bb139c2b3888101ba1814300836501c216141c783bb0a32122c1188ef50ab50386300836505b63e1a06ec4e701c2159c44086050c02415c77a814911e20372070c01b09ce159c440863d01d618041958365046203840298b6701b903ae2b3858505b60caa070c0190036139c31e80030c020cac1b2823100a603740528873092503762b3841921360e7416d858481af052438e40c994c624dc1e4891481871bbc46b40b58f422982058c2c9058d02b62b6868081573d9490780ea814718e44eb409783222bfc2a640558ace01540e881d30276105c019408388de164a03bc1e5000901b6040824080c3080471640458a2e0a1a021c277063e448a020d0a7042900fe1fc8f20806f238c0e48958802311a428c83b8800f16fc3028010800b01046bd806d007e001c64a8037015a01940028df9008235ec2ff86051bfe37ac127804300ee1b1c367871b04fe0d747ab8169184637f2021c21d044208946f385811b4d00fe00284051bf100160028007808235ec0aa815718361a2a002c0431be6001400380a515da40f40218df3000a2bb46918dfd08a637d457884a50806284a003c0051a4601046bd800718360454665902300c201046bd80051a46306c08a8ccb04c22502002c061008637cc64a80b308a601046bd8007183605fc7c5810f0216366c66582a5005a009c0678d5f007e01140518af1023a02ac5098dfb0162138c27285191bfa00140ba8df7010602d41658df101ba097401a8096816b499c34d854b061a0592058c17f021600bc00c810f0cde1e543768e2b0afe157c1df40ab808235ec7c58ccb008637cc08e84031bf5028e0208d7b1f16332c64a8d9b1abe05fc08580cf008637cc05183f7023a37ea051cec91bfa00146fb408384c6113c38240618082)))) (q (q (q (ReplayFast.packedGroup 6 0x3f20bac0fb02e906de450882a82eb19a404e40fd81f620ac04e827d10c616b48b0884c81f720ac3e180fb01fa05d40f888470e1a0194034880d0baa34741154175908e20dc3b18833024301ac03285d3085903f63e188950f02035207dc0fb013a19944278ba481f71f0c07d863d01ba22843e181590f02019c03588571b72250c41f40d580ce01ac06a40fb8e56019c034881f1732209206ac837208e20fa04ec851013a01ac07d812102ea03f406a88ad102e222c2eb8035112619fc2de887c81ab05d409081b70a0a00d433d806700d6203441988370bae035207ec175061a03f20bac82b0bca04840338069104a215c83f831d0e561cf41b08b2302ea09dc0c7881882eb3c1c4024121900204845d38a79106e20fc033806b0cf6411c31b8785237220ca090c5b7108d03ee44d809d1056203403280dd108e16c4426856103b21fca04ec09d0596214206aceb3208d027604e80d510a220fc07d805100ce20dc26c883b105e11c428f8f7d0f061df410c85b1109903ee4198051095601ac0338773074a462c41785bb108d0356428863b128502760db88ba810b063c8434075812e18fc28e8eb700ea174c0958097015602744cd83a7010a036c4e0409d80ea04ac04b80ab0a1a02742588968813b09f42b9809d0be618544c18cbb133d02762b980d501f6004c04e899e81f7143425840d58ae6185203ac12b12aa2e9c04b40338c5a11dc2398475042201d410a8032812f02ac53c8097146a035459a834716f1035604b8a350156488c53c812b0ae6174c898823713362d840dd8012812f035406980d509860484055812b0ae6025c30a85010026264c53b831f008a03ea04bc0d507520cec30b84c30cda1f0c3cf857b038a04843e687410f961e5c53c80970f821c7c395846f0c360d1c09589a306262a245de817503fa07844518abc83fb0c7c1aa82bf19763cec296923b1dc217640c4827103fa1f5c09b888a83c32e4c0dd8ac682eb0cec261866d0f861f343a087cb0f2e1f0438f846f0c1a0784099c9e912aa011451240d59442035409080ab025615cc30a8013132a05d40dd8b4481ab29e425840ab81aa02ac090c13304fa27f413e829f13fd02ae09984bf04fa035409580ab174e2612055c27d01aa471407487c10ef604cc06a827d025602ac090823312ce481c4c5423384fa04843e187810f8204cc06a81e7046629ca0f3d04b03ce3a5a119c27d02421dec09980d5240e280a055c5d30a3a04cc06a827d0256199403e867d14d225c418982e5015641c2099c27d01aa29c40958989161e2bec2e9850d04662c340228aaf0cfa04ca119c67b01aa09f45878afb0a1a174c538813389a24132090c30d239608ca06ac0d5006a04ca06ac1330256048406a8ba712ed035609080d50cfa0b6c54d88490f86134433642db8cfa03542e98649157603a2090c0d50ba6048433e807d01d10b3625f810116b904864e789f101aa14342e9813304fa04ac09082cd01b625fa166c9f10a3a199418982e5015604045f78e8282430d443e0877b22620e7c0c79207024203b40118ba712f1035609982cd05b627a48b087c10e3e1f0c2b08645025603545d3896a81ab1cac31a83171d36095c4e5839916e61f7423886e901a90b3616682db96f22a2455e83171acd0b3609980db158a2a342ca8b88853f191c560413394f204ac09985d303e60eac166867b053e255c0228a32853f174c0f983ab053d0b3653c83d10e610a7e8f08ac313d504ce09581330cda1f0c3e087cb0f9a1c7c3cb8741053e0b3407491e1144227544f481e11a0e180c51542cd853e04ac4518954853f28bc099866d0f823a9407489d5236a288a0f3c123081212d20bac5d3025618d48b0913122e61f0c3e687c507560714395874102ea26cc54c8313177a2b4402285a51745020e189804515fa148c041862f09050786395831713962ce474d809703ce0d820b3c5d9031209c43eb81378626145c1968167026d04ae16681e102560b6c17582f71726143417c87c3075a00d457542338ef211e409c8233053e0c1217cc351177d0bde06d81e085d70b6c0f082cd0256036c5eb42db859a078409585d50c6a0b6c51791610f861f141d689f91a66169452942db859a04ac25d42cd859a008410e857303ad0b3616686430cf2175437842cd8c8619a43e08ea50baa19e41e282cd01d214344f482d186e214f48a542cd8baa078407484d11a66220a0f0c12b119a24aa095c0e90baa476433687c30f9a1e7c395874103c229e4286812b01b600d44f48a2b212e20744ea865f112d04ae09589ae83c3476433687c3075a17548ea867b0c1207844f7830d144a20a40078a3283c304ac28b885a80b30ce40f0405780b2015c46e42c98422076a014c01700510b0e171844885773e3c122421180620842014c0291b66090a108c57104220a1a147d19b03b5090e0ed8242850f172c3a785ce81271584305408d8122024c046828f0f76438a13fc195001105ce5f2868a82af055c872406f83622022028c5b10b6e3c3403782cb112a16f420f82c31e1a05cc67d8cff057642dc0284173850e0b2c44a841f05863c340b982c91a3e040413f42cb8c7626a2164c05f077a254a161c287058612f446e82c90966146c56442c9850e0b0c25c82c9033a06da164c287058612e40db82870a3a0b0c25e855d11b9) (ReplayFast.packedGroup 6 0x2cc04b81d90f86286430a80c50066043c06589931092266a065ca1d008a13944c382e715d100ce50e802514320354059809703b21f0475287c3018a254c18984e51b4a284c1c0803301ea440c074919f1092032c385850081ab287401280b303b21f1450c8635018a29e443b8786816703ec50c4097943203ec0954025813a0092009ca190026070c03a408d8eae005e30f808d0fde023406e8017001202340aa86270c3e17a419e85c90c2a118c87180d70a36106434580310db1012650389df1a0e27ca00bc097011a055432f865d0cae19045318949145a02cc00b80d5009228b452f85d302aa294433d89e107a6069c3d382950e0627dc88d827100d223b42fc82048093195c32e8a63148e297c09d8049143902ce32b865f0cba02cc0758a5e8167195c0468a2d148e197453180970cbe04ec0598a1c81d7298c13d80ea8093118c30f830f20a60a2c34c804906f902ce2318a6305be01a405940d581ba023204bc08d01ba195c51d8615011a146c30f8eb713420554320868d07be01f433d860f0789023632f80d5012e023432b8f2b0286197c0048627067a02741038a4d13be281c68382e113e5050e04e865f0c82189c33387c30f8a1e040a18627148617a43f8414380122e1c5518b210b4a0cf44db82071146341c4f840d5811a29e432b8a3b0cae291c074865d14c628b406a8a5f0ac2016a06ac5b910d6287204ec00700c5023632b8126802f17bc00b406b8286035410f8c98802f02742f280170b7e02340ad831100d5056e80488a1066e430c183409d86da0dcc04e40178366018a004c0090366005a014c4972121005e0318009801206541a086730d29002634a831102b6061c004833f002e189c7fe86990b9200a412a8947088e0a0c00e807f087a1bea00bc8a1030e002419b81710622056c3328211002e0b0a0d4cee30a91061e0f188a1030e066418881a906f20a2410c400983e207f40048b3d050507c6450866505c60c440f8837883c7061c19b88a10332088c0f188b88447061c0cc809b0431061e0fe8187012a08662fa9052842b33fc01041fd8622369200bc0170485061e1418665030d07c6187836f03530ddc0354187862206a20adc18702b607c434a8199012222d4188828300fe0aec09b41f182b622d445c890f0d4218a448585f482b710540ad900a813b027434f418790da018a075c2df00d20012003c303000e16e40d980dd07860a442f48707045e083c87189c3111d032607588da800f16e42db85ad01ba05040038313066a00944368651019245b426e865f069a22bc89381f5116e18048468a1d0c7a1abc793857f1dba0acc40740078b6e06cc16f80dd0b5a16e443481f1028216e42db85ad01ba00140c3800706260cd40644007800a298c0f2800715062a3c22b880283e316b42b581f70b6e06cc16f8141000a298c034c06911d906ce1e188a10b7218f4769828b0366159c38e85b71a220e420d9c28b21c506be5d3806283430c3419940eb955a2742064ca7911ba24bc49b892311e603240d7406381d6225403140eb80c603ac4888af305221c1c85282a881d7018c4de839d0522159c2c280d71f0e467420c406381d60a442b38063109e06842c281b31dd21c1a0d0c0dd0b6e03ac031884f0b720a442d68b1b0342438c328832a834323fc8fb821a80c7037448885e90b6e0b7c14885ad1d3200144de88750342298c2dc916d00c503862d6869503e2208c18a82af03b21f343a087c301c228640fe8b0123e224820fec1d90f861dd40968a3681c31e7c07087610afa208446e80b511c2116c46f41f192be255c4ac829f12a9079e0ec87c30c6a1ea429c867b14a50786197873502e9076648886690c8e3d84524405580aa10a20bbc05502ed002e02a800a83ab015436b41d380aa0c620e8c0552405073602a8e488377015435341b780aa1b72045c0550115060602a86d482eb0154785412180aa1aa207ec0551e5103ee07e88dd039203ec090848a81fb03ec31f851b0d16048406d80fc82430c4c4a940fd8baa232a07dca110aca283a077cb091071038611f82808157148c2988a9a80fb294c03e80ab0c2a16f452840ab8b72285203eca1500fa16e4450827d149901f603e8a15015616e452640ab93de19f451285d30ae6060433483c50f86183c3cf8ba701b6073203ec8a30156031430a8999166603742eb8b5700fa284a055c5b9225e19942d981d705be06f407087e10156302c0e140e1953e2f2403b893c81ab050c15882231b69027632f865705c601ae070837880d307944f0404988c60124769406788a61d9a032c6391fe9018e0778e5a80ab027402a87c30cd2191c41d405580ce018c02a863f0386203404e812b00ca211a033c06300aa1e0407d835d013a141c0b180451076079c41f4065861a0cd202ac0551065018e39580fb00ce01a4412907f04ae0bc442b881f062a44aa02ac7630e1a027431a806b00ca01a407e88370a1e015403181411036175c114842b0f5209c4229867921c62302031c70d038a0484406405580aa02740a0884680ab05d43c0872b01f6018c0348847103e035474d8055104905d63c0872b01f6018c0338069108e035431e856703a607441818827104a41fc42b82f30cbe0752090c06500d2343207ec763024220da07dc0fb013a03f47b081b710ad03f604e81750c92)) (q (ReplayFast.packedGroup 6 0x280c041895b14a2028406d81d90f9a1d043e08ea50f861cac2ea89ef149e234c3888f751132452c2ed9173031a3e540b78275011502863468ba51499020e0058ba10016001c52881d9012e02843f780ad16322ac44ff8b1701a6020a056c0a1000e27bc108831314a2190c109859b0e25022e18e91bd05e20a5c0948f3f011502860038a5103b21f0475287c30e561e7c04b8a4d140628cc18e839322b2289204bca51012e028413e86a303b21f0c3cf8ba714660f4c51240a194a2025c52780db146615945124097949a29440048ba4810f3d843e1872b111a021c5b14093874e1e24009408f8f9a1d043e1872b16463dd436891bc8113002c82f407b80f616f400940878bb202b203dc05f11c9016e005868a80ab0c9414a872d0e5e1f1439187e920ce023c5d8403d9ec21f343a087012476245a01dcb5303da17544d2400b8c7a18fc01e801300b6002c1dc82c107e20fac624400b80aa016c01e800b007618f431f83b9189a3e8c3a58c2480ab016c01e801300f618f431f8c330772024a01ec00b0c7618fc21f800b007a118c651403d801617fc62f80a118a6110404b8c4502f601ec619824d016e0f7c0058c610b66015405c858b007a30940ea90e10112021a04bc61f0142002c23183df012e01ec06385ff0d36328c62f8c3318a6318422280b7049e03545fc84a502f203147fd40d58d0a188c15c90a709fa0352063c63f0016118c31d81270173100462640a187fa002a04bc00b0076002c31d863f087e30fa02dc00b0c7618fc21f403b8c7618fc09384630991002e03d8c3100b632cc342863d0c3e18ec311800b186630fc2ab8c5918be2fe47ae82e3057a10dc6cd8c450d3e309427e817b049a07a437e82010141002e03d8c3101720f7c02d86850c7618fc270853b0ab600ec5f68beb17ee2fec173843706da11745f88769049a002a01dc63b0c7e138403d85b30c0e18f47c6802d19fe2c7c04b819d05ce2ff401d8004817332cc03d86070212004c31d863f09c62f1a02dccb300f6181c06381c51f9a016c5ea863d148603e42ec80b90ba645cc2f38a44817318fc04680b90f6a2df205cc63f011a187c312831505b209f45a1405b80f6181c31e80c702c2035c0eb821d1f9a32cc2ec863b0c7e02e462d8c3518ae30a412583e9086a08041b384a101d6162406c805b125d03ae31e863f011a191c33387c30f3e3cb449883d3128902e60bc84a50171035e2288fea817301ec6288c2f184202e421b824b040203f2063ccb300f6181c2ec863d0d0e18ec31f80c701ae025c2cf90e10b5208f407585f9011a02d464784a5040630ba075cc15094a303a06bc63b0c7e035c06c80eb125e298c2b0805b124503ae03d86070bb2035c06c863f011a066c33387c90f4603ac49689310ac2323c252858c81d718f431f808d01ae066c31d85bf01b22b0431f808d00f6181c2ec80eb123e46ec49240eb8d0a18ec116855b033a0ffc1738d4c81b318f447440d780f6179c30340c780f6181c2f3863b196618f431f80c7126a24dc493808d033620a448d40c780f618ec31e85bf1966181c343809721c216a411e80870806031c6088c151812301c6078c0d186205e421b878b1ea61be2063c63d006d021e03d8086817301ec61840a1825603f204bc09704060804602409780f630240ff8c16811301ec31e868703620222049c07b07e230b2044c6df03ad01ee03d80891d9218f431d869c811301ec009863d0c7e181404483b90ffd0226302807b002618f431f83e9189501ee03d8092807700ec1ef83ff080a100c0448c3b187a30e462084a501720e145f681d3019e3e3203dc097018e0f7c31d85b505ce067c3008c4300f62f7c11c8bfd014230fc1ff8405187630f405c8259000a097c0a78ef480f718ec173807b014230fa03dc53b07be0ffc2028403088630f403d8c3881431a143438119023a2fb47c58172812f18ec31f837701e9024e050809301b22ffc04b80d681b318ec31e80eb014218ec049802105cd028634286870c7e08e4050409381f6300434286870c7e024c08d818302e6036490b40fb98021a14343809302363b3c0b940f5833a0944615409797fe18ec17186850d0e18fc04b8183020e485a075c14f0bf1035e04b811b1d9e2f8a06ac63d0c7607a403a86fc818b1d4c0db40978c7a18fc08d811717c209cc5f4409399d22fb2044c40508060ffc61d8c3d041a30e2019cb590f51004e00985b1143600cc06288dd0112024c2c389fb0026014414586f721c20972044c8dd14260d74049808906260352044c0130b6e13d450c835d0c96024c044809713a6035c15188770d75035e41880b3804a073a04bc0130b6e13d450c835d012602cc15281e5063e025c15589e705260b5c142820a81ab004c31d85270a62058c0298a14818b004c2db8a190ac2022400985b7143207140628877167d024e00985b70112031450c88dd0126254a065cf2f02e902ce3ec8012811300cc04489530a06004c31d8eb6812f158419282950c9607942e182ab0e421c941cc87a3093e1642044c503002602241868fe08113237400985b7143202241ae82a30491022600985030c763bac4fd4033802616dc4e3402580fe02043898299068641ec40a813502f9004e0128a190c2a2874019827d0112004c31f81910932283c50880c50de6284a019ca1d004a) (ReplayFast.packedGroup 6 0x14c0b8414583b21f0c0e280f5025728840d18849146903d60e2804103b21f0c0958013028a0eac0468a2f05160c3c0ec87c11d4a037c07a800d02b212dc16941458f3e15ec2be85610ba616cc515412b80820c3c0ec87c30eea1e7c01081c500b6140c11f857b0256185c5cb412b8f3e15f42e98a20811f2e9c020c6a30081021627d800c80cb0aa4006404182de01940958145010a20d402089f1109225d2020c0650256021441a808f008207643e08ea5028a04ac31a89650ec2059416887a882df244402040658082244403240418ae6010403a80bf00c905162b987c303b2010403a84630b66146c05f9079131d036e00d801d0c2102fe3c4808c811f021403a812b131a076441a8145130901963b0863500ca036c0b7808f12a227f405f8a0882df18d4517896514ca02fe8b091b70f8a061a047c085011e1e242b980130082134c1d381d922623ab43e187c113ea1cac7528192811f02144aa89e914560c748b09173236e0924388817d222e0d540e581c70316063423184450bba004c047818107420a5c0dd40658ec2021403289fd13d228bc18e818311bd01960b7806513fe116c1d58013226216cc50440658cf2021431a80bf0e7a1cfc3a087a90f8a01940ec89eb02e6275a0b7ca3d053e292205fc08502de02fc29c850f12ad05be33c8573008216cc0b789eb139e27d4287916282df118c18e817c817f02140ec85390f861f04287879f1d4a27ac18e914b1eea2264388817d088a09e413a816f08c605d400987b10946177a042c0bb010a03a453c85051a660032042c1890ba602ec09589a70312064400680bb00ea07643e687410f961e5c15282e916a213448318d6722f2063c04280bf049a06a40bd852103c1064605d807510462d6c4308b50831302ec03a81d90f8604ac31a85390f5219ec00682af104627144308990830f0e7c1d385a50026346c00641839ec21f343a091f112a905f63a485390312140c2ad41798ba62a9a0b9c31f02e600340bc872d0fce0bbc2758f1282f319246a141738c92350c18f85030e5a1f9c1778b630d26048c10385d909fa18b42e54113801a19ec0894171811a183c0f34163895e004a0adc299008a41ec012800d02461f44788873d0e761e0475291010f55053e237850b048d050e188805a82830c4c06f413b9ca639342768d60826f16dc1dc412d8d5e101c00941298462016a087c1550019002e0058eb68163002c058410980160ab2083c00b0eb103ee00582c681f3002c4a140f580164922075c00b03dd014e005805281bf002c88c40d980161ff206bc00b0fdd035600582c481a7002c46140c780162b82062c00b0a4902ee00581c28173002c06f40b780162fd2056c00b196102860058396812f002c319407d808201f40a08309008216b40a0807d000e3c7c589866501ba004c26e82e3092101f60208665002601f403185ad0ace050478f8b13012e0edc3db8f87036a198c14340978b063c7c011809705c61aaa04bc5ff04aa41d203ec0070083020c009807d0cca01041dc8097098e0ea405640978082275c00586650026020c0508041077201f4172808d012e01d418f823f1c82070c1a940a18082020c04689ad0cda1f0c51e853f145d0106005808300ea01043f787608083004c04180b900823d843e687410f823a943e1867908fe025c03a853b016e02844ea8cbb063e40ec222895509a623e442c836108aa074418d8510816f004c04180b900823d843e1879f0f821c7c752872b012e227430c80b7001a34cc0c989cf063e3bf44f640b98016020c04b80750fde02e42ea85d3170200d44ba82cd134502e6005808300ea05540068097002602dc0e189e913aa0b3451140b7874e14240f94041801626b4041804100ea1fbc006867b13560eca020c07d010601d469983530cca0b9404b851b135a010438b8ce11ab902b617286c0812f020c009807d0142134c53880968143002c04187ef00e9025e3338b510f861e7c4fe83a712e615f2041c07d140e277c52182cd13e6002c4da80828117058c3f68a42810f27248f889448107023453089df0026134c04680830f861dd40438a3712be04b4514408780fa281c005801309a6023404187cd0e821f0475287c30eea48ec81d8f3b04e217640c4818f0fae04dc0068a3719921fbc50f4083a0ce2aa203ec01304fa00245308f610f861dd40058311112a446451b800d0a5628a2021c31f00862404113407b8642339a02ac6ab0025003603d800c807b16f401dc05f002500360068a53011a06bc526800d00fa294401d86450cd21f0c3cf84a3144900ee0068a5314a2023401d800d14a602340d78a4c801b2944346800d007a2e9454f808315ba01545e486b912790156528803d012e00343468ba501062a7c56e829516320c7c55c820700aa0bb2041c00b012e00f43468a51001a2e9458c8a9f063e070c5e187ed176100f60058a51001a01d43f7895b14a2025c006808313b6280c47282770392021c01e4083801629440068075038627ba01dc0db149d003652881d90f9a1d043e08ea50f861cac04b8083007602844c589790e223dd444c914b02de093c05d84450116060420786e7001a06b40948870814329440ec868d174a293405087c30cf2183c47c403b801602840418a5103b21f0c34686790c6a070c53c8ba500761ea2050c035012e))) (q (q (ReplayFast.packedGroup 6 0xa628c802880b305542f4839b0eae189c00b833d0b921464848812915a9009602c8213114601a455c81130616017c661834505320c1418181230006158401287d1039e0a3446a81c5037217342048415001a02dc07984f31a4e1e0a012c05f19860092034c059062a011c02f8cc30606000c2e9808f011601d404f852702b5017e1098ab90226011c16f866b00d2001202cc51b0111011e023801300be0052023c07f008e083c09a80a51a2a0a2c13f8059061e016c09986e305c6055a099c1331a2a2b9a09acd150b4d04ce0d985b3061e016c28181c5008e044c1098003018a158459f80cd8ba602a2023c30f051606cc120823d008e0504164407f8516119403f8199019904c6059812b806603a404180a90c9a1434293877e8007000c52f4069800601a2089c00314c503e600185f881ef000c65b40f5800612b2079c00303d103460018ade818b000c3f540bf80061d9205ec003235d02de00191b28167000c52340a9800628b204fc00316f5023e0018b028117000c5c540878006282a041c00313ed020600189e080fb000c51d407580062e52036c0031781012e0018bd88093000c5d7404180062b3a019c00314cd00860018962802b000c476400f88e60032004c299012d000e01980150626003c00186650012345414580f90042085410882c90dbe0204025820f044206640ca80a90372117a004c0410012298400a80d7001e010402489f1137601b42938ad680db003c0208ab3002a035c00789f100822b5c0c785288093005406b8041140e010418e808a802b00cc004804114c200cc001804114ba0054019800f00ea010435c89f2802b00cc00a804113bd00ce33280091749005600483c30012003c020858f002a07643e28635145200cc4be8a7b01ed00ce00481d90f86005400780410b1e1a540198049013d00ce020863514de00ca024c1d90f9a1d0403a80410165005628e81430cca00245d280150cca000c2df40158cca00245d2800f03b21f343a080750f1203d4047809e80132444046807d00120dac1da4009811a01f4004800f0a3a010402985e906d602fc45480f300e6081c5488048801f0c3400a800f011900565d98014808b22240fb866b16e900560228015000601d4332806d0d2a075c16f808321c21a42041c04500da1a54332801505be075c0018075010618c431580c50d21020e18682ff030a0c145a5826f027215ba036c0450d2a00540228b2f247a01b42cb8d2504e219940208003150201d416f870f16ee20b401a86e10f9a044c3a08b590bae281c91d896e80db00540228b2f247a0c3417f862f05f9011600a830d04260114142828b030a18bc3009056808b084c16b806d008a0b2200ac30d016e07643e18781061a331414c80d1017a000c03a80410cca04ac04390e10106145c09c8aef03f6005480d88068107010400180bd03b21f0c3c0812b0266021c870829901a2199437e8083062a22cc0989002810707643e687410082020a099c1d90f9a1d0402080d1061a331400c802f03421bf418a8083a22e020a043c1d90f9a1d043e187810082034414c80bd061a01d418282ff024604d409c8315001a021c2ec85cb0b9a01cc3168409076a411c4d891f113fd04ae1868cc505320114109802520f6003489487d1024604d446a85eb102a22142e6862d076a10248d5904709e62eb42918a34817b000c33281eb0b7d021e0ec87cd0e8201041aa8083810e2ca2001c0030b5a01042d98082800702f414c8661000602640708b2c8007035c05e829b053215b40018ab9043616cc47f823a800716b455c8313165a179c330812b00b604cc2d985a30026145c0a28003079e1814355414582c208bc12a860682572cb42f380bd0cc215b415a812a80070c4c5968811017a0a7414d824500fe020400188f7072a104c2d9846900a904ce59685e70ada04ae2d580e18b663b2205ec0bd0cc216b407085b301761ada070c6610ada025c5968757081211ac0ec87c30f02010407087c7001a46ac09940e18cc215b404b875708d6076453c81590b66038435b40bd81ae16b40a280bd01d216b4020812b0a4e290a095c08d0b5a04aa05ec5ad03b215b4330809708d605140468a7900822aac0ac87cb0f2e1f0c3ba8587165a13e483d858f0bce03a42a3845320a6475405e8bad1722108c24040bd8f961e5c2a48547017a1f043bd8ea50082190c8a78f1304b6217c2ef82690f6205dc25441598f861e04020800d0dfa1eb427741458ada198404b846b03b21f0c3c080410f8e00348d58b2d0bde1024099c6fd09dd04ae0208a6081eb01044f940b391a6257a04fc041140d023e020808f17a6234c4df408f80820e240c78f77139101d604788ef013a01d2047c0750d1a2eca03ac04111d1014e04e83c28047008c0064041811e010402980d700e9014e02080d703b21f0c3cf809f038a014c059817913fa027c0e281d90f861e7c0598179011a28bc04f80b303b21f0c3cf81c502f2010407a80e9098607643e6874113d21c547ba88991646059c00640f580820c4c0ec87c30f3e05e410e82e9053205641298132816707643e1809f038a04aa04fc04101ae03d4046804119ea07643e28635001a027c0598a2f0c6a07643e2809f13d2014c510815913fa130c38a40b38166010207ac1410081014e0108041061e03d451085d3028a) (ReplayFast.packedGroup 6 0x52e35280008293157c000414580a229b20a1c0511a9d050602881be827f3b0c000413b80a2052209cc051165d04de0288ada82630144879412b80a24192093c0511ead048626d80008227196c00041018cb2000207cc4d9000103de028890881cb01441ab40dd80a20d4a068c05106b1033e0288a08818f014446d40c580a2274205fc675000102e633b8000816f135c00040b380a22792049c0010b6e024c54a40b180a2280204dcb4911bd025e18680b10289015e0008051053a00b432d81f505aa21bc935404b807223ba013c013004e05ac06e80571d920f8c02540578166363c013816b02a604fc04d80d0804f014400080b31b1e05fc00980570076366c7c5810b02be337c0168027003200bc06780e5053a196c08e80971cca02dc26b90f3027a102c28e814d07aa232471391c31cb23274189834b03ba031c6e281551c2a3f3c46781a50d9604e409040b78002196c14e80970166363c00984df0aa2003404d8ec9009615fc48640b38026047c08d87551cca337c03c80551d92366c767809b014a019484a83d48153004c43c4059800212ac33a8059026a362a04ec0511419026602882dc8127174c543403d807a0002046cdbf073e023408188c71b89023e01580d0811b370409a8dbe81170f5c02a40878772394c01d826c80a300042de8001112a01440ab84de805700ac09d408387b20152040c0b9163901a62d7800080933c845928e4102063912021ce47025203cc7218f211c8101066de82031c4100ce09b8000805704d40ac4025800216c41ed40219bb204a46f040158b620002009c5bd0001003e2918a4880073a240948e8c8003023400080b70282000405980f7011e010400186371206020a000c08f0056000400780f7008200e400186370261003e0078ceb114a001e09f80648003009405f80010026022c33d80070005004e07b8025017e00e4062802b001e00040018b2b073e026400080690151001e054805f0131000601c80f7013a00ac01c8033011e001c01080870a32010402d8001009215b407c801500860202000c02b0166036c01c8093015200cc04780f7018a01040808003022636845a7879d0f4a1e9c752875b0e82049c0098363028e052c08d84270001021e07b80828083010404341278c9a3bfc2988064820300e408080070041040601581270f1203dc059808301a6044c02480a90006017c01c803301ee020c0208087063a02cc1a9808105ca390408088b1021a34da093c03901ee010404380b30006175431b812a813b01040198087063a020a03ece51026a396a020c895005700e40208167018a3cac04e803300fa03a4093802b0a46053c054402b8056027c0a1402b810e010401581730072001c01080331e56027453c86790f521cf40ba8082808301f47958041015105d64698014808300e40204173861a454c07b4171813605be09981599cba358c2768e56823329142988912821f040c0998e4a81eb056466d40e19c8204d472140dd9a7a0464732409981f23b32025ce4f026a3962024cb2d05d2009433080e101310106019850f0126037405d80830a36000c04e810f0f361e3c3e98f591d4a050c04381930aed00ae04e8087013e146c33d851d1e56012c05480390082059c015804913e203d40a74049863a00ca015c02b0065010628e8f2b0096059c04f804113fe012418e802b8a061aec015867b0a061f4c75286bb0c1a05ba025c0390a36012c04f416f8a06082434b85d91751059e01c8ba501ef00d405d800302ce29e409380b301ee01f489e87770f1e208400a4167804a008200fccf9003d0516432800c813705147304095814a025404d86da82cb34fc0948d3a82b7395409a8e5e82b304d466e41578a36050a0aacc9d1c4e08946e241459cce13b46b240bd801e01fc24a406d888e202a025c0bd0096147c036408b8a0a1424045409381520374001809301ed043e33c867b021e00ca0a0c0390065004e1fa801282730f1c009413587ca004a099c3e9002504a61f5801282070fbc009405d80ba004a079c3f10025037e1f9801281b712f400940d38792004a006c4fd0019034627f800c819b13dc00640b18272003204fc517001901fe28a800c80eb144c00640478cd609ac05840258072001e03a85d9000e0094081400781ae03a4003850d0151001e019800721ea011c043808301ae03a404f831d013a01fc35d40b78a1202a203ac0d701d202a4286809f008e021c00390f5000600cc33c809d109201d204fcf4f006501d603a8264813b0234047c0cd0005023601c8ba480ff149c05940758fca0c5418e903b01061c4c04040678b1636b2031c31f11e900e62f280670072018c05f80a900ea19f404140758072018c2f78113002e000c2b080f9167e01a628680e880732e9c03e80670282034400380030bde044c01c80a880cf00d418685ef0226027400180df015201f4006867b0071017e1d3801280b3363433a8d9c8053104489940178bca02a40aa85e500b2005c80585e900520e6c827856f008e0cdc06940598bca03743c485d080530554006850901ba000c2f480290bde1d5c02c81130c4e005c26a85c90916004c2048067054100a604687570916055448885e90736003428480dd0006189c32e833d0b92044c2048ebf05ca00a426a80130ece114c11d86ab071e0f045b782f501b5)) (q (ReplayFast.packedGroup 6 0x153c23080ad01ae02340ad8147016a023c043880b0d1e003407081ab0031005e00580110242014c002815500120ee4011400980160044090801507b60f64338801701aa0022011c0110016048402a85550236016200ec00b000a004409081550065005e002800b0022048400a811307b6005c0754009800a044c00c8009014a059c00e400b802a002a00ec0d9059d00660838004802f0a6400280a702ce0492005c013002e270c0058017003200442b98411024e44cc458810a8033004400b88c709be002c2b980191b3601940158447003a042c7678328803b004400b88c70032366c26f80650056024424340198032004426f801d00fe008c006801f828e016a00ec019000a005c30285ff0022231c08988ff01f605dc02c8b15023205cc030807a80330064002862d020a041a00cc005002e17fc089801b005a0a6c09790e100e5005e002801109be044c00c8017005a00c414d83d9025e015424480fa8033004426f800b0ae6029c09e83db00aa104424480191b36007a00cc0110ae600a402a4017804e001408981f500320b54092829902ce005c1ed810e803300140fa80190022137c00e803500ad00766cd810b014a01941ed805511fa05c200cc01109be009c00c801d07b2015400b8d9b021601940b780a50181005e008800b0ae61044002811302ee44ca005c053002602a4005803b01ed002e52e800b002e00ec49a40178a4e005a005c00b1b26063c00bc03b127d002e09883db007639740698934800b004c00280110016050c853801500a600e47b28faf021a21ec0718cff0c0a1a4445980168017001400a800b000a004401390a7241e014c087807902be007e013810f079e057400686d302e1005e0ab8cd902363622005c3d907b600bc0528110800b005400b80e9001602c406280c7019e001403b8599008a02ca005c01700160094074801101f229e400f88d7002212ac0c785490f223a946c2804a803f005c005802501d2004407c8a79007e010400f8a388083004407c84ab0146010433c8093216500fe0218a4513b2007e00b80e9003e00fa021c01700160094074801101f229e426287930eea356c0768ce2804b005c0748025009600fe01f8005819202740de8004807f00fc01c8a65149201dc2ca804513f1010601c8a98807f00e44f140258a4e02c452288e313b2007e0f2831f003e0012005c0170072014c012826311de19e401f800b11a201040218a7904da1ea46df87e5194e030c0a091b511c5010e01c803501ba055c02480e08083014c01c8011077200d424780dd02ae2cda005c053174e002c1dc826d0082054c8ad40419a72045466d403f804a014c00881d702c233fc5d380af04da34e408a90b719b5009600b8053004a004401f81d702c2002c05780410086015487e86068087027c01c801711fe270c80f806d0bfe03440ef806e8083004402980af0c0a020a01fc01700a600940088691007e0f3c0058139029e00a201fc01700a60094002801103fe0232012c1f903ee029c47f8031171a022a00fc66b1a0233ec0204017802e0044090803a802f005c00f8026802f009400880170aaa02ec028401f804a00440908017003e055c59b810307c6390200fc025002e23bc00880b70242007c021920b212a130400c804d007e043c1ec845100d209b455b4043804a005c477851b166e338c0218531012d010e03180b0807f004405b8121212a2c741ea810e804b005c05d80dc8023004c042804300d600fc3028015164a02ac012804701a6014c230846703ae01f400883b9171a15640bd81f7060223aa023c06b007e181405c8629002a2c94055805303ae01f44ce8046804b01ac01f8605017218a400a8b250156396c06f802500a6075c023c04711c5009601f8015164a397472d80b90c5202ac012849b00ea14c469d8553214e003201fc015004e004c01f406b8156004c035406f800a2a74030814480d70054035813f007e009c592807d00a618142ff80b900861fe4314846100220ee45c68089051e0374348816c80d701ac0558d251112014c037865280d702ac035823481bf01f406f817c80fb05e403e4025804a021605c810102650096012806b820202e2012c13f14ca04fc477806b010a029c09f88ef00a6004c01280b9022607dc67d8b8d02f22dfa042c08503f202ae08980b8810b04fc477806b800a079409f80b90226278a030c00500c2162c712404381e204fc0298015017200fc3148113004e2c940bc886911fe00cc4e18b8d11620014068851d0ac604440ed88fd008602140b28691054e04a447780ab1cb9011e058813f0d224384023823500d6010c4b6831f137103c600a8013026603c42ff80fe8267004c30280ff807e009a078c013007e009c592807d0172044c099813f10d223fc01989c301fe14742a280d101e223ea099c97b19f62dfa03ac53100ea156201fc17f026600fc06f8e5a82ff037c0818e5082fb2674013417b8a3a2d320bcc12901e6392a0bbc2d5059e0a640a6417582ee037c0ba41779cde04a47394175826639c2001c00301be04cc74541738a3e03a20b6c1570085020676d857f010101ee499818f01610146028807a81930144064416b80a224620b3c051087500061988000827b014409e415982da00020abc051064105563fb8000824b0494000414f80a2102a0a6c05124c9) (ReplayFast.packedGroup 5 0x200e40298013007a238447488ef0cf2238c0b1846d0135000601c8013003a14740008495001a0022000c00501ae002c08980030c6204240078005032e05240038015003a147402985ff00b6075c0a88011148a00dc00b80011491005e6ed81291bc500460298011016a036c2988af91aad004602981d7004214c443c400f803a002628e85590009001e03f801d000d000e001814b01d100160748003803a000c28e91dd000a001e05e801f00c9001643c85231b4600ec0c780c6800714ec00a813107b6007400380050006004400740058a7605aa000c5d90b0e001400980010012014c0eb80db006e047408f80f30252331c6e98d71001a3b6a000c013000100260e08299002d000601d85d9000a161c00082990012005e00b80e70142181c09d83d680130174000800500a6075c00b801d0056176c2ee864b003600bc0118019004a162c09a8d291c06045c08a826100123342012c1d71bae381c013814119da045c7978363039a15e200dc01d0d1e3a2c00e85870b163834186802480032364002805303ae00742ed85dd0b0e1a3417481c100020c740a0802d1bad000601d85870382014c0eb85d9003a01740178023003204dc303800100ce375a000c0011dd204ac014801b02d203bc7d686cd16090006018858b00023e5470e40319bde3e546f4402f803a161c0ba8e711b9e18142c58e2f1c023e548708e1a800b004c01d80048013003404040058bb200242ee85db0056238c009821d003a161c06980db006200ec02e80331c0e00bc0024033803a008c65c8e7100020c9c07e400585d2087400e868d15ca3874038820f000a181400080fd02d20c9c0728e70805f0ba434681671ce20c7406340098bb2004c3eb821d003a00ac2c3802f01a6036c018803b0012029c0fa8e0715ca387410988d8801317642c385dd0bb600ac017801301a60074018803b00ba036c10e80090c0e32e47038ae510a6001470e40098026036c00e8605000203f429a8e8a800b014c0048607000a23546eb8169019633b2018c3db0ce20252017c02f00a6290a017c5d9005e415c4f6402f8bb200bc2e6821313d900be317862d00260074204802f13da41ec0448123019a02ec28e841f0ee628c2017c39f00be48e48818b6a805b034c058402b854a002a014c267029900160278ebc80030004002402782b20012012c2170009008e15b8004803b02fc00240198572001200bc113001500460a581730005003628e815100b5001e00380bc801702640024009800a02fc096400580720014008800b0242055402980150012005c00e80f500aa482c84a82730bfe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27847 : (runProg 6 (evenMask 217) (s27847,get4 s27847 0) p27847).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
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
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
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
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h4 h12 h26 h28 h30 h64 h76 h78 h84 h90 h102 h107 h111 h116 h117 h120 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s27847 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4154 u84 84) u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z976 4),(R (R (R Z5343 u26 26) u90 90) u107 107),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u116 Z1856 116),(R Z6310 u28 28),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7601,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u78 Z290 78),Z4486,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1207 u56 56),Z5448,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2157,(R Z6898 u111 111),Z2157,Z2157⟩,⟨(R u62 Z3182 62),(R Z7809 u111 111),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z5106 u84 84) u107 107),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1496 u125 125),(R Z5602 u102 102),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2346 u125 125),Z7188,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3512⟩,⟨⟨(R u71 Z739 71),Z5234,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1658 u128 128),(R Z5726 u102 102),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u116 Z2590 116),(R Z7420 u111 111),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4256 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1079,(R (R (R Z5363 u26 26) u90 90) u102 102),Z1079,Z1079⟩,⟨Z1931,Z6422,Z1931,Z1931⟩,⟨(R u121 Z2951 121),(R Z7688 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4596 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1280 121),Z5486,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2204,(R (R Z6998 u28 28) u111 111),Z2204,Z2204⟩,(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z5142 u84 84) u102 102),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1562,Z5632,Z1562,Z1562⟩,⟨Z2403,Z7216,Z2403,Z2403⟩,Z3574⟩,⟨⟨Z811,(R Z5258 u102 102),Z811,Z811⟩,⟨Z1715,Z5766,Z1715,Z1715⟩,⟨(R u116 Z2647 116),Z7479,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4286 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1126 u118 118),(R (R (R Z5383 u26 26) u90 90) u107 107),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1995 7),(R (R Z6558 u28 28) u111 111),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3018,(R Z7733 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z362 71),Z4691,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1377,(R Z5535 u102 102),Z1377,Z1377⟩,⟨Z2253,Z7075,Z2253,Z2253⟩,Z3353⟩,⟨⟨(R u78 Z680 78),(R Z5176 u84 84),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1589,Z5665,Z1589,Z1589⟩,⟨Z2459,(R (R Z7254 u28 28) u111 111),Z2459,Z2459⟩,Z3619⟩,⟨⟨(R u65 Z856 65),Z5293,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1763 u102 102),(R Z5816 u107 107),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u117 Z2757 117),(R Z7524 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z4342,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u71 Z1163 71),(R (R Z5407 u26 26) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u120 Z2064 120),Z6698,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z3059 121),(R Z7754 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5565,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z7133 u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3427⟩,⟨⟨(R u78 Z701 78),(R (R Z5203 u26 26) u90 90),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5688,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),(R Z7354 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3670⟩,⟨⟨Z919,(R (R Z5325 u26 26) u90 90),Z919,Z919⟩,⟨Z1819,Z6102,Z1819,Z1819⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z7561 u111 111),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4172 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1044,(R (R Z5347 u26 26) u90 90),Z1044,Z1044⟩,⟨Z1871,Z6358,Z1871,Z1871⟩,⟨(R u57 Z2938 57),(R Z7615 u111 111),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4510,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1222,(R (R Z5455 u102 102) u107 107),Z1222,Z1222⟩,⟨Z2164,Z6912,Z2164,Z2164⟩,⟨(R u126 Z3209 126),(R Z7824 u111 111),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z540 u76 76),(R Z5121 u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u126 Z1530 126),Z5615,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2356 62),Z7194,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3524⟩,⟨⟨Z758,(R Z5238 u107 107),Z758,Z758⟩,⟨(R u1 Z1669 1),(R Z5733 u102 102),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2629,(R Z7444 u28 28),Z2629,Z2629⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4262 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1100 u30 30),(R (R (R Z5367 u26 26) u90 90) u102 102),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1945,(R Z6438 u111 111),Z1945,Z1945⟩,⟨(R u121 Z2956 121),(R Z7693 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4619 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1362 u28 28),Z5498,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2212,Z7038,Z2212,Z2212⟩,Z3321⟩,⟨⟨(R Z621 u14 14),(R Z5150 u84 84),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1574,Z5642,Z1574,Z1574⟩,⟨Z2408,Z7223,Z2408,Z2408⟩,Z3589⟩,⟨⟨(R u1 Z825 1),(R Z5266 u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1726,Z5773,Z1726,Z1726⟩,⟨Z2658,Z7492,Z2658,Z2658⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4292 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1132 7),(R (R (R Z5389 u26 26) u90 90) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2010 71),Z6602,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3022 57),(R (R Z7738 u28 28) u111 111),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z5060 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1385,(R Z5542 u107 107),Z1385,Z1385⟩,⟨(R u12 Z2257 12),Z7090,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3373⟩,⟨⟨(R u78 Z685 78),(R Z5186 u84 84),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1594,Z5671,Z1594,Z1594⟩,⟨(R Z2477 u64 64),Z7268,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3642⟩,⟨⟨Z877,Z5302,Z877,Z877⟩,⟨Z1773,Z5823,Z1773,Z1773⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z7528 u28 28) u111 111),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4374,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),Z5418,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2078 u102 102),Z6886,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z7763 u28 28) u111 111),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,Z5579,Z1447,Z1447⟩,⟨Z2295,Z7145,Z2295,Z2295⟩,Z3446⟩,⟨⟨Z705,Z5210,Z705,Z705⟩,⟨Z1635,Z5707,Z1635,Z1635⟩,⟨(R u121 Z2541 121),Z7398,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3689⟩,⟨⟨(R Z938 u3 3),(R (R (R Z5329 u26 26) u90 90) u102 102),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u4 Z1825 4),Z6178,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 (R u117 Z2853 117) 120),Z7574,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4200,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1056 117),(R (R Z5353 u26 26) u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1897 u53 53),Z6382,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2942 57),(R Z7633 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4556 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1229 u84 84),(R Z5464 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2180,Z6942,Z2180,Z2180⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z545 u107 107),(R Z5130 u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5619 u107 107),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R Z2370 u14 14),(R Z7199 u111 111),(R Z2370 u14 14),(R Z2370 u14 14)⟩,Z3534⟩,⟨⟨Z778,Z5246,Z778,Z778⟩,⟨(R u65 Z1694 65),(R Z5742 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2637 u52 52),(R Z7449 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4268 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1104,(R (R (R Z5373 u26 26) u90 90) u107 107),Z1104,Z1104⟩,⟨Z1977,Z6514,Z1977,Z1977⟩,⟨(R u121 Z2963 121),Z7705,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4642,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1366 u28 28),Z5513,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2245,Z7045,Z2245,Z2245⟩,Z3326⟩,⟨⟨(R u78 Z628 78),(R Z5156 u84 84),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1580,(R (R Z5654 u102 102) u107 107),Z1580,Z1580⟩,⟨Z2413,Z7241,Z2413,Z2413⟩,Z3608⟩,⟨⟨(R u65 Z840 65),Z5271,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1736,(R Z5790 u107 107),Z1736,Z1736⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7502 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4307 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5395 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),Z6634,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3032 57),(R Z7744 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z5067 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1389,Z5550,Z1389,Z1389⟩,⟨(R u12 Z2261 12),Z7103,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3380⟩,⟨⟨(R u78 Z690 78),(R (R Z5195 u26 26) u90 90),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1600,(R Z5675 u107 107),Z1600,Z1600⟩,⟨Z2493,Z7274,Z2493,Z2493⟩,Z3649⟩,⟨⟨Z897,(R (R Z5314 u26 26) u90 90),Z897,Z897⟩,⟨(R Z1791 u3 3),Z5838,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7536 u111 111),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4404,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,(R Z5434 u107 107),Z1182,Z1182⟩,⟨(R u57 Z2095 57),Z6890,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u116 Z3106 116),Z7778,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u12 Z455 12),(R Z5088 u84 84),(R u12 Z455 12),(R u12 Z455 12)⟩,⟨(R Z1471 u30 30),(R Z5589 u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2318,Z7154,Z2318,Z2318⟩,Z3489⟩,⟨⟨(R u7 Z716 7),Z5222,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1643,(R Z5711 u102 102),Z1643,Z1643⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7404,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3696⟩,⟨⟨(R Z943 u3 3),(R (R Z5333 u26 26) u90 90),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u4 Z1833 4),Z6198,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 Z2857 120),(R Z7588 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R (R (R Z4126 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4227,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1067 117),(R (R Z5357 u26 26) u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1919 u102 102),(R Z6409 u28 28),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z2946 57),(R (R Z7649 u28 28) u111 111),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4568,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1274 121),Z5472,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2188,(R Z6982 u28 28),Z2188,Z2188⟩,Z3255⟩,⟨⟨(R u12 (R u4 Z555 4) 12),(R (R Z5138 u84 84) u102 102),(R u12 (R u4 Z555 4) 12),(R u12 (R u4 Z555 4) 12)⟩,⟨Z1555,Z5626,Z1555,Z1555⟩,⟨(R u126 Z2386 126),(R Z7205 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3548⟩,⟨⟨(R u78 Z798 78),Z5250,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u65 Z1701 65),(R Z5754 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2643 116),(R Z7465 u111 111),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4278 u26 26) u90 90) u107 107),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1114,(R (R Z5377 u26 26) u90 90),Z1114,Z1114⟩,⟨(R u7 Z1987 7),(R Z6538 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7714,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z4666,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨Z1373,Z5524,Z1373,Z1373⟩,⟨(R u12 Z2249 12),(R Z7050 u111 111),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3339⟩,⟨⟨(R u78 Z635 78),(R (R Z5164 u84 84) u107 107),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1584,(R Z5661 u102 102),Z1584,Z1584⟩,⟨Z2427,(R Z7249 u28 28),Z2427,Z2427⟩,Z3613⟩,⟨⟨(R u65 Z849 65),(R Z5284 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1759 u102 102),(R Z5802 u107 107),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7515,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3833⟩⟩,⟨⟨⟨(R u12 (R u4 Z156 4) 12),Z4316,(R u12 (R u4 Z156 4) 12),(R u12 (R u4 Z156 4) 12)⟩,⟨(R u7 Z1148 7),(R (R Z5401 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2052,Z6674,Z2052,Z2052⟩,⟨(R u121 Z3046 121),(R Z7749 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1393,(R Z5557 u107 107),Z1393,Z1393⟩,⟨Z2282,(R Z7128 u28 28),Z2282,Z2282⟩,Z3386⟩,⟨⟨(R u78 Z695 78),(R (R (R Z5199 u26 26) u90 90) u107 107),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1604,Z5681,Z1604,Z1604⟩,⟨(R (R Z2503 u111 111) u128 128),Z7308,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3656⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5318 u26 26) u90 90) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1815 u107 107),Z5852,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2825,(R Z7549 u111 111),Z2825,Z2825⟩,Z3876⟩⟩,⟨⟨⟨(R Z269 u14 14),Z4466,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1196,Z5444,Z1196,Z1196⟩,⟨(R u121 Z2126 121),Z6894,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7799,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z493,(R Z5095 u84 84),Z493,Z493⟩,⟨Z1484,Z5597,Z1484,Z1484⟩,⟨Z2339,Z7163,Z2339,Z2339⟩,Z3501⟩,⟨⟨(R u7 Z723 7),Z5227,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1654 u128 128),(R (R Z5718 u102 102) u107 107),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2582 u52 52),Z7412,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3713⟩,⟨⟨(R Z968 u84 84),(R (R Z5339 u26 26) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u116 Z1847 116),Z6218,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u117 Z2862 117),(R Z7592 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩,(R Z4131 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4162 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u4 Z982 4),(R (R Z5344 u26 26) u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u116 Z1858 116),Z6322,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u120 Z2914 120),Z7608,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R Z296 u102 102),Z4491,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1210,Z5452,Z1210,Z1210⟩,⟨Z2159,Z6900,Z2159,Z2159⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7812 u111 111),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z509,(R Z5114 u84 84),Z509,Z509⟩,⟨(R Z1497 u125 125),(R Z5606 u102 102),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2348,Z7189,Z2348,Z2348⟩,Z3515⟩,⟨⟨(R u71 Z742 71),Z5235,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1659,(R Z5730 u102 102),Z1659,Z1659⟩,⟨(R u116 Z2602 116),Z7427,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4258 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1082,(R (R (R (R Z5364 u26 26) u90 90) u102 102) u107 107),Z1082,Z1082⟩,⟨Z1936,Z6430,Z1936,Z1936⟩,⟨(R u121 Z2952 121),(R Z7689 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4602 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1282 u90 90),Z5488,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2206,Z7012,Z2206,Z2206⟩,Z3317⟩,⟨⟨Z599,(R (R Z5146 u84 84) u102 102),Z599,Z599⟩,⟨Z1563,Z5633,Z1563,Z1563⟩,⟨Z2404,(R Z7217 u28 28),Z2404,Z2404⟩,Z3575⟩,⟨⟨(R u1 Z814 1),(R (R Z5259 u102 102) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1717,Z5767,Z1717,Z1717⟩,⟨(R u116 Z2649 116),(R Z7483 u111 111),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4287 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1127 u118 118),(R (R (R Z5384 u26 26) u90 90) u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1996 7),(R Z6566 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3019 57),(R Z7734 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4702,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1379,(R Z5536 u102 102),Z1379,Z1379⟩,⟨Z2254,Z7078,Z2254,Z2254⟩,Z3357⟩,⟨⟨(R u78 Z681 78),(R Z5177 u84 84),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1590,Z5666,Z1590,Z1590⟩,⟨Z2463,Z7258,Z2463,Z2463⟩,Z3620⟩,⟨⟨Z859,Z5296,Z859,Z859⟩,⟨(R Z1764 u102 102),Z5817,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u117 Z2758 117),(R Z7525 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3859⟩⟩,⟨⟨⟨Z194,Z4347,Z194,Z194⟩,⟨(R u71 Z1165 71),(R (R Z5410 u26 26) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u120 Z2073 120),Z6699,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R Z3069 u107 107),(R Z7755 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5566,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2292 u76 76) u107 107),(R (R Z7134 u28 28) u111 111),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3430⟩,⟨⟨(R u78 Z702 78),(R (R Z5206 u26 26) u90 90),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5691,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2530 u53 53),(R Z7355 u28 28),(R Z2530 u53 53),(R Z2530 u53 53)⟩,Z3672⟩,⟨⟨Z922,(R (R Z5326 u26 26) u90 90),Z922,Z922⟩,⟨Z1820,Z6114,Z1820,Z1820⟩,⟨(R Z2850 u56 56),Z7563,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4182 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1046 u53 53),(R (R Z5350 u26 26) u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1893,(R Z6362 u28 28),Z1893,Z1893⟩,⟨(R u57 Z2939 57),Z7623,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4523 u102 102),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u120 Z1223 120),(R Z5458 u102 102),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2173,Z6913,Z2173,Z2173⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z7827 u111 111),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5126 u84 84),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u126 Z1535 126),Z5616,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2360 62),Z7195,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3525⟩,⟨⟨(R u12 Z764 12),Z5239,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u1 Z1672 1),(R Z5736 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,(R Z7445 u28 28),Z2632,Z2632⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4263 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1101 u30 30),(R (R (R Z5368 u26 26) u90 90) u102 102),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1948,(R Z6454 u28 28),Z1948,Z1948⟩,⟨(R u121 Z2957 121),(R (R Z7694 u28 28) u111 111),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z334,(R Z4620 u107 107),Z334,Z334⟩,⟨(R Z1363 u28 28),Z5502,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2242,Z7039,Z2242,Z2242⟩,Z3322⟩,⟨⟨(R Z623 u14 14),(R Z5151 u84 84),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1577,Z5645,Z1577,Z1577⟩,⟨Z2409,(R Z7224 u111 111),Z2409,Z2409⟩,Z3591⟩,⟨⟨(R u1 Z827 1),(R Z5267 u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1729,Z5774,Z1729,Z1729⟩,⟨Z2665,Z7494,Z2665,Z2665⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4294 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1135 7),(R (R Z5390 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2013 71),Z6610,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3029 57),(R Z7741 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z5061 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1386,Z5543,Z1386,Z1386⟩,⟨(R u12 Z2258 12),(R Z7097 u28 28),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3375⟩,⟨⟨(R u78 Z686 78),(R Z5192 u84 84),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1595,(R Z5672 u107 107),Z1595,Z1595⟩,⟨(R Z2479 u64 64),(R Z7269 u111 111),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3644⟩,⟨⟨Z883,Z5306,Z883,Z883⟩,⟨(R Z1787 u3 3),Z5827,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7530 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4380 u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),Z5419,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,Z6887,Z2083,Z2083⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7765 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z436,(R (R (R Z5083 u26 26) u84 84) u90 90),Z436,Z436⟩,⟨Z1461,Z5580,Z1461,Z1461⟩,⟨Z2299,Z7147,Z2299,Z2299⟩,Z3447⟩,⟨⟨(R u7 Z707 7),(R Z5211 u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1637,(R (R Z5708 u102 102) u107 107),Z1637,Z1637⟩,⟨(R u121 Z2542 121),Z7400,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3690⟩,⟨⟨(R Z940 u3 3),(R (R Z5330 u26 26) u90 90),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u4 Z1827 4),Z6190,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z7578 u28 28),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩,(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z4206,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R u117 Z1058 117),(R (R (R Z5354 u26 26) u90 90) u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1909 117),Z6386,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2943 57),(R Z7643 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4559,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1235,Z5466,Z1235,Z1235⟩,⟨Z2183,(R Z6949 u28 28),Z2183,Z2183⟩,(R Z3233 u64 64)⟩,⟨⟨(R u12 Z547 12),(R Z5132 u84 84),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5623 u107 107),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u126 Z2377 126),Z7202,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3545⟩,⟨⟨(R Z782 u14 14),(R Z5247 u102 102),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u65 Z1695 65),(R Z5746 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2638 u52 52),(R (R Z7450 u28 28) u111 111),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4271 u26 26) u90 90) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1105,(R (R Z5374 u26 26) u90 90),Z1105,Z1105⟩,⟨(R u7 Z1981 7),Z6518,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7707,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),Z4646,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1368,Z5515,Z1368,Z1368⟩,⟨(R u12 Z2246 12),Z7046,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3328⟩,⟨⟨(R u78 Z629 78),(R (R Z5158 u84 84) u107 107),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1581,(R Z5655 u102 102),Z1581,Z1581⟩,⟨Z2418,Z7243,Z2418,Z2418⟩,Z3610⟩,⟨⟨(R u65 Z843 65),Z5276,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1746,(R Z5794 u107 107),Z1746,Z1746⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7503,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4308 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5396 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2030,Z6638,Z2030,Z2030⟩,⟨(R u57 Z3033 57),(R (R Z7745 u28 28) u111 111),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z5071 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1390,(R Z5551 u107 107),Z1390,Z1390⟩,⟨(R u12 Z2262 12),(R Z7104 u111 111),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3382⟩,⟨⟨(R u78 Z691 78),(R (R Z5196 u26 26) u90 90),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1601,(R Z5678 u107 107),Z1601,Z1601⟩,⟨Z2495,(R Z7275 u111 111),Z2495,Z2495⟩,Z3651⟩,⟨⟨Z909,(R (R Z5315 u26 26) u90 90),Z909,Z909⟩,⟨Z1797,Z5842,Z1797,Z1797⟩,⟨(R u62 Z2789 62),Z7539,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4422,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1183,Z5435,Z1183,Z1183⟩,⟨(R u121 Z2115 121),(R Z6891 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3107,Z7787,Z3107,Z3107⟩⟩,⟨⟨(R u78 Z473 78),(R Z5089 u84 84),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1472 u30 30),Z5590,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2319,(R Z7155 u111 111),Z2319,Z2319⟩,Z3491⟩,⟨⟨(R u7 Z719 7),Z5223,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1644,(R Z5715 u102 102),Z1644,Z1644⟩,⟨Z2560,Z7407,Z2560,Z2560⟩,Z3707⟩,⟨⟨(R Z964 u84 84),(R (R Z5334 u26 26) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u4 Z1836 4),Z6202,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 Z2858 120),(R Z7589 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R (R (R Z4127 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4231,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1070,(R (R Z5358 u26 26) u90 90),Z1070,Z1070⟩,⟨Z1925,(R Z6410 u28 28),Z1925,Z1925⟩,⟨(R u57 Z2947 57),Z7656,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4590 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1276 121),(R Z5474 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2196,(R Z6994 u28 28),Z2196,Z2196⟩,(R (R (R Z3258 u111 111) u125 125) u128 128)⟩,⟨⟨(R u12 (R u4 Z557 4) 12),(R (R (R Z5139 u84 84) u102 102) u107 107),(R u12 (R u4 Z557 4) 12),(R u12 (R u4 Z557 4) 12)⟩,⟨Z1556,Z5627,Z1556,Z1556⟩,⟨(R u126 (R u78 Z2390 78) 126),Z7208,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3550⟩,⟨⟨(R u78 Z799 78),Z5251,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1703 65),(R Z5759 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2644 116),Z7469,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3773⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4279 u26 26) u90 90) u107 107),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1119,(R (R Z5380 u26 26) u90 90),Z1119,Z1119⟩,⟨(R u7 Z1990 7),(R Z6542 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7715 u111 111),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4667,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1374,Z5531,Z1374,Z1374⟩,⟨Z2250,Z7061,Z2250,Z2250⟩,Z3341⟩,⟨⟨Z644,(R Z5165 u84 84),Z644,Z644⟩,⟨Z1585,(R Z5662 u102 102),Z1585,Z1585⟩,⟨Z2454,(R Z7250 u28 28),Z2454,Z2454⟩,Z3614⟩,⟨⟨(R u65 Z851 65),Z5286,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1760 u102 102),(R Z5806 u107 107),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u116 Z2706 116),Z7518,(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3835⟩⟩,⟨⟨⟨(R u12 (R u4 Z158 4) 12),Z4322,(R u12 (R u4 Z158 4) 12),(R u12 (R u4 Z158 4) 12)⟩,⟨(R u7 Z1149 7),(R (R Z5402 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2053 u56 56),(R Z6678 u111 111),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3048 121),(R Z7750 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1427,Z5559,Z1427,Z1427⟩,⟨Z2285,(R Z7129 u28 28),Z2285,Z2285⟩,Z3388⟩,⟨⟨(R u78 Z696 78),(R (R Z5200 u26 26) u90 90),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1605,Z5682,Z1605,Z1605⟩,⟨(R (R Z2504 u111 111) u128 128),Z7309,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,Z3658⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5319 u26 26) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1816 u107 107),Z5868,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2842,Z7551,Z2842,Z2842⟩,Z3877⟩⟩,⟨⟨⟨Z270,(R Z4478 u107 107),Z270,Z270⟩,⟨Z1203,(R Z5445 u107 107),Z1203,Z1203⟩,⟨(R u121 Z2128 121),Z6895,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7800 u111 111),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u12 Z496 12),(R Z5097 u84 84),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1487,(R (R Z5599 u102 102) u107 107),Z1487,Z1487⟩,⟨(R (R Z2342 u111 111) u125 125),(R Z7164 u111 111),(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,Z3503⟩,⟨⟨(R u7 Z725 7),Z5228,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1655 u128 128),(R (R Z5723 u102 102) u107 107),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2584 u52 52),(R Z7413 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3716⟩,⟨⟨Z969,(R (R Z5340 u26 26) u90 90),Z969,Z969⟩,⟨Z1849,(R Z6222 u111 111),Z1849,Z1849⟩,⟨(R u117 Z2865 117),(R Z7593 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩,(R Z4136 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4163 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5345 u26 26) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u116 Z1861 116),Z6350,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7613,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u7 Z304 7),Z4494,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u120 Z1212 120),Z5453,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2161,Z6902,Z2161,Z2161⟩,⟨(R u126 Z3205 126),Z7814,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z519 u3 3),(R (R Z5118 u84 84) u107 107),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R Z1498 u125 125),(R Z5607 u102 102),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u62 Z2351 62),Z7191,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3519⟩,⟨⟨(R u71 Z745 71),(R Z5236 u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1663 1),(R Z5731 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2611 u118 118),Z7437,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4259 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1088,(R (R (R Z5365 u26 26) u90 90) u102 102),Z1088,Z1088⟩,⟨Z1937,Z6434,Z1937,Z1937⟩,⟨(R u121 Z2953 121),(R Z7690 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4614 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1341,Z5492,Z1341,Z1341⟩,⟨Z2207,Z7018,Z2207,Z2207⟩,Z3318⟩,⟨⟨Z615,(R (R Z5147 u84 84) u102 102),Z615,Z615⟩,⟨Z1566,Z5636,Z1566,Z1566⟩,⟨Z2406,Z7220,Z2406,Z2406⟩,Z3577⟩,⟨⟨(R u1 Z817 1),(R Z5260 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1723,Z5768,Z1723,Z1723⟩,⟨Z2651,Z7489,Z2651,Z2651⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4288 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1128 u118 118),(R (R (R Z5385 u26 26) u90 90) u107 107),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1997 7),Z6586,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3020 57),(R Z7736 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4730,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1381,(R Z5537 u102 102),Z1381,Z1381⟩,⟨(R u12 Z2255 12),(R Z7079 u111 111),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3359⟩,⟨⟨(R u78 Z682 78),(R Z5182 u84 84),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1591,Z5667,Z1591,Z1591⟩,⟨Z2472,Z7265,Z2472,Z2472⟩,Z3633⟩,⟨⟨Z864,Z5297,Z864,Z864⟩,⟨Z1765,Z5821,Z1765,Z1765⟩,⟨(R u117 Z2761 117),(R Z7526 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4362,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5411 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 Z2075 120),Z6884,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3071,(R Z7759 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5570,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2293 u76 76) u107 107),Z7138,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3437⟩,⟨⟨(R u78 Z703 78),(R (R Z5207 u26 26) u90 90),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5692,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),(R Z7357 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3675⟩,⟨⟨Z926,(R (R Z5327 u26 26) u90 90),Z926,Z926⟩,⟨(R u4 Z1822 4),(R Z6130 u28 28),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2851 u53 53),(R Z7565 u111 111),(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4191 u26 26) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1049 u53 53),(R (R Z5351 u26 26) u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1894 u53 53),Z6370,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z2940 57),(R Z7627 u111 111),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4532 u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u120 Z1224 120),(R Z5459 u102 102),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2175,Z6918,Z2175,Z2175⟩,⟨Z3211,(R Z7843 u111 111),Z3211,Z3211⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z5127 u84 84) u102 102),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R Z5617 u107 107),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u62 Z2362 62),Z7197,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3528⟩,⟨⟨(R u12 Z775 12),Z5240,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u65 Z1689 65),(R Z5737 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2634 u52 52),(R Z7446 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4266 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1102 u30 30),(R (R (R Z5371 u26 26) u90 90) u102 102),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1949,Z6502,Z1949,Z1949⟩,⟨(R u121 Z2961 121),(R Z7696 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z4623,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R Z1364 u28 28),Z5509,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2243,Z7040,Z2243,Z2243⟩,Z3323⟩,⟨⟨Z625,(R Z5152 u84 84),Z625,Z625⟩,⟨Z1578,Z5646,Z1578,Z1578⟩,⟨Z2411,Z7231,Z2411,Z2411⟩,Z3593⟩,⟨⟨(R u1 Z828 1),(R Z5268 u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1730,Z5778,Z1730,Z1730⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7497,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4295 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1137 7),(R (R Z5391 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),Z6614,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3030 57),(R Z7742 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z386 u68 68),(R (R Z5062 u84 84) u102 102),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1387,Z5545,Z1387,Z1387⟩,⟨Z2259,Z7100,Z2259,Z2259⟩,Z3376⟩,⟨⟨(R u78 Z687 78),(R (R Z5193 u26 26) u90 90),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1597,(R Z5673 u107 107),Z1597,Z1597⟩,⟨(R Z2480 u64 64),Z7272,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3645⟩,⟨⟨(R Z885 u26 26),Z5312,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1788 u3 3),Z5830,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7534,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4395,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),Z5426,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2086 57),Z6888,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7771,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z440,(R (R (R Z5086 u26 26) u84 84) u90 90),Z440,Z440⟩,⟨(R Z1469 u30 30),Z5586,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2310,Z7152,Z2310,Z2310⟩,Z3449⟩,⟨⟨(R u7 Z713 7),(R Z5213 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1638,(R Z5709 u102 102),Z1638,Z1638⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7401 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3691⟩,⟨⟨(R Z941 u3 3),(R (R (R Z5331 u26 26) u90 90) u107 107),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z1829,(R Z6194 u28 28),Z1829,Z1829⟩,⟨(R u120 (R u117 Z2855 117) 120),Z7581,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩,(R (R Z3911 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4220 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u117 Z1062 117),(R (R Z5355 u26 26) u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1911 117),(R Z6390 u111 111),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2944 57),(R Z7647 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4560,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1248 57),Z5467,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2185,(R Z6961 u28 28),Z2185,Z2185⟩,(R Z3234 u64 64)⟩,⟨⟨(R u12 (R u4 Z548 4) 12),(R Z5136 u84 84),(R u12 (R u4 Z548 4) 12),(R u12 (R u4 Z548 4) 12)⟩,⟨Z1553,(R Z5624 u107 107),Z1553,Z1553⟩,⟨(R u126 Z2380 126),Z7203,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3546⟩,⟨⟨(R u78 Z787 78),Z5248,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u65 Z1698 65),(R Z5752 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2640 116),Z7457,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3760⟩⟩,⟨⟨⟨Z35,(R (R Z4274 u26 26) u90 90),Z35,Z35⟩,⟨Z1107,(R (R Z5375 u26 26) u90 90),Z1107,Z1107⟩,⟨(R u7 Z1984 7),(R Z6522 u111 111),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7708,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z4648,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨Z1369,Z5516,Z1369,Z1369⟩,⟨Z2247,Z7048,Z2247,Z2247⟩,Z3333⟩,⟨⟨(R u78 Z631 78),(R (R Z5159 u84 84) u107 107),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1582,(R Z5656 u102 102),Z1582,Z1582⟩,⟨Z2420,Z7244,Z2420,Z2420⟩,Z3611⟩,⟨⟨(R u65 Z845 65),(R Z5277 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1753,(R Z5796 u107 107),Z1753,Z1753⟩,⟨(R u116 Z2700 116),(R Z7512 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4310 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5397 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2035,Z6639,Z2035,Z2035⟩,⟨(R u57 Z3034 57),(R Z7747 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5072 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1391,(R Z5552 u107 107),Z1391,Z1391⟩,⟨Z2279,Z7121,Z2279,Z2279⟩,Z3384⟩,⟨⟨(R u78 Z692 78),(R (R (R Z5197 u26 26) u90 90) u102 102),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1602,(R Z5679 u107 107),Z1602,Z1602⟩,⟨Z2498,Z7283,Z2498,Z2498⟩,Z3653⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5316 u26 26) u90 90) u102 102),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1813 u107 107),Z5845,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u62 Z2790 62),Z7547,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3874⟩⟩,⟨⟨⟨Z247,(R Z4434 u107 107),Z247,Z247⟩,⟨Z1184,Z5438,Z1184,Z1184⟩,⟨(R u121 Z2117 121),Z6892,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u116 Z3117 116),(R Z7791 u111 111),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u78 Z484 78),(R (R Z5093 u84 84) u107 107),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1475,Z5591,Z1475,Z1475⟩,⟨Z2320,Z7157,Z2320,Z2320⟩,Z3498⟩,⟨⟨(R u7 Z720 7),(R Z5224 u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1646,(R Z5716 u102 102),Z1646,Z1646⟩,⟨Z2570,(R Z7408 u111 111),Z2570,Z2570⟩,Z3708⟩,⟨⟨(R Z966 u84 84),(R (R Z5335 u26 26) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1839 u52 52),Z6206,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u120 Z2859 120),(R Z7590 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R (R (R Z4128 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4254 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1076,(R (R Z5361 u26 26) u90 90),Z1076,Z1076⟩,⟨Z1928,(R Z6411 u28 28),Z1928,Z1928⟩,⟨(R u57 Z2948 57),Z7669,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4592 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1277 121),(R Z5476 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2198,(R Z6996 u28 28),Z2198,Z2198⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u12 (R u4 Z561 4) 12),(R (R Z5140 u84 84) u102 102),(R u12 (R u4 Z561 4) 12),(R u12 (R u4 Z561 4) 12)⟩,⟨Z1557,Z5630,Z1557,Z1557⟩,⟨(R u126 (R u78 Z2393 78) 126),Z7210,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3551⟩,⟨⟨(R u78 Z800 78),Z5256,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u65 Z1704 65),Z5761,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2645 116),Z7470,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4282 u26 26) u90 90),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1124 u118 118),(R (R Z5381 u26 26) u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1992 7),(R Z6550 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7723,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4670,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1375,(R (R Z5533 u102 102) u107 107),Z1375,Z1375⟩,⟨(R u12 Z2251 12),(R Z7072 u28 28),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3351⟩,⟨⟨Z651,(R Z5166 u84 84),Z651,Z651⟩,⟨Z1586,(R Z5663 u107 107),Z1586,Z1586⟩,⟨Z2455,(R Z7252 u28 28),Z2455,Z2455⟩,Z3615⟩,⟨⟨(R u65 Z853 65),Z5291,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1761 u102 102),(R Z5809 u107 107),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z7522 u28 28),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3839⟩⟩,⟨⟨⟨(R u12 (R u4 Z159 4) 12),Z4332,(R u12 (R u4 Z159 4) 12),(R u12 (R u4 Z159 4) 12)⟩,⟨(R u71 Z1158 71),(R (R Z5403 u26 26) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2055 u56 56),Z6686,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3055 121),(R (R Z7751 u28 28) u111 111),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5560,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2289 u107 107),(R Z7130 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3390⟩,⟨⟨(R u78 Z699 78),(R (R Z5201 u26 26) u90 90),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1606,Z5685,Z1606,Z1606⟩,⟨(R Z2506 u128 128),(R Z7310 u28 28),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3661⟩,⟨⟨(R Z915 u90 90),(R (R Z5320 u26 26) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1817 u107 107),Z6030,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2843,Z7557,Z2843,Z2843⟩,Z3878⟩⟩,⟨⟨⟨(R Z271 u14 14),Z4483,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R Z1205 u56 56),Z5446,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2131 u107 107),Z6896,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7804,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u12 Z497 12),(R Z5101 u84 84),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1490,(R Z5600 u102 102),Z1490,Z1490⟩,⟨(R (R Z2344 u111 111) u125 125),(R Z7167 u111 111),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,Z3505⟩,⟨⟨(R u71 Z733 71),Z5229,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1656 u128 128),(R (R Z5724 u102 102) u107 107),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2586 u52 52),Z7416,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3719⟩,⟨⟨Z971,(R (R (R Z5341 u26 26) u90 90) u102 102),Z971,Z971⟩,⟨(R u116 Z1850 116),(R Z6254 u28 28),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u117 Z2866 117),(R (R Z7594 u28 28) u111 111),(R u117 Z2866 117),(R u117 Z2866 117)⟩,(R Z4142 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4170 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,(R (R Z5346 u26 26) u90 90),Z1023,Z1023⟩,⟨(R Z1866 u68 68),Z6354,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z7614,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),Z4506,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u120 Z1217 120),(R Z5454 u102 102),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2162,Z6910,Z2162,Z2162⟩,⟨(R u126 Z3206 126),Z7823,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z531,(R Z5119 u84 84),Z531,Z531⟩,⟨(R Z1499 u125 125),(R Z5608 u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 Z2354 62),(R Z7192 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3522⟩,⟨⟨(R u71 Z748 71),Z5237,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1666 1),(R Z5732 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,Z7440,Z2613,Z2613⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4260 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1098 u30 30),(R (R (R Z5366 u26 26) u90 90) u102 102),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1939,Z6435,Z1939,Z1939⟩,⟨(R u121 Z2955 121),(R Z7692 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4618 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1358,Z5494,Z1358,Z1358⟩,⟨Z2210,Z7027,Z2210,Z2210⟩,Z3319⟩,⟨⟨(R Z620 u14 14),(R (R Z5148 u84 84) u107 107),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1569,Z5637,Z1569,Z1569⟩,⟨Z2407,Z7222,Z2407,Z2407⟩,Z3579⟩,⟨⟨(R u1 Z823 1),(R Z5261 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1724,Z5772,Z1724,Z1724⟩,⟨Z2656,(R Z7491 u28 28),Z2656,Z2656⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4291 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1129,(R (R (R Z5388 u26 26) u90 90) u107 107),Z1129,Z1129⟩,⟨(R u71 Z2007 71),Z6587,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3021 57),(R Z7737 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z5059 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1384,(R Z5541 u102 102),Z1384,Z1384⟩,⟨Z2256,Z7088,Z2256,Z2256⟩,Z3372⟩,⟨⟨(R u78 Z684 78),(R Z5185 u84 84),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1592,Z5670,Z1592,Z1592⟩,⟨(R Z2475 u64 64),Z7267,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3641⟩,⟨⟨Z871,Z5301,Z871,Z871⟩,⟨Z1767,Z5822,Z1767,Z1767⟩,⟨(R u117 Z2764 117),(R Z7527 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4366,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5417 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u120 Z2076 120),Z6885,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z7760 u28 28) u111 111),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5576,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2294 u76 76),Z7141,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3443⟩,⟨⟨(R u78 Z704 78),Z5209,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1634,Z5700,Z1634,Z1634⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7359 u28 28) u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3677⟩,⟨⟨Z932,(R (R Z5328 u26 26) u90 90),Z932,Z932⟩,⟨Z1823,Z6173,Z1823,Z1823⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z7568 u28 28),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4192 u26 26) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1053 117),(R (R (R Z5352 u26 26) u90 90) u102 102),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1895 u53 53),Z6374,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u57 Z2941 57),Z7629,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4554 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u120 Z1228 120),(R Z5462 u102 102),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2177,Z6939,Z2177,Z2177⟩,Z3231⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5128 u84 84),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u126 Z1541 126),(R Z5618 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2365 62),Z7198,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3531⟩,⟨⟨(R u12 Z777 12),Z5242,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u65 Z1692 65),(R Z5741 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2635 u52 52),(R Z7448 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4267 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1103,(R (R (R Z5372 u26 26) u90 90) u102 102),Z1103,Z1103⟩,⟨Z1950,Z6506,Z1950,Z1950⟩,⟨(R u121 Z2962 121),Z7701,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4624,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1365 u28 28),(R Z5512 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2244,(R Z7043 u28 28),Z2244,Z2244⟩,Z3325⟩,⟨⟨(R u78 Z626 78),(R Z5155 u84 84),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1579,Z5652,Z1579,Z1579⟩,⟨Z2412,(R Z7235 u111 111),Z2412,Z2412⟩,Z3596⟩,⟨⟨(R u1 Z830 1),Z5269,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1735,Z5788,Z1735,Z1735⟩,⟨(R u116 Z2694 116),(R Z7498 u111 111),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4306 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1139 7),(R (R Z5392 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2019 71),Z6615,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3031 57),(R Z7743 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z387,(R (R Z5064 u84 84) u107 107),Z387,Z387⟩,⟨Z1388,Z5549,Z1388,Z1388⟩,⟨(R u12 Z2260 12),Z7102,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3378⟩,⟨⟨(R u78 Z689 78),(R (R Z5194 u26 26) u90 90),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1598,(R Z5674 u107 107),Z1598,Z1598⟩,⟨Z2491,Z7273,Z2491,Z2491⟩,Z3647⟩,⟨⟨(R Z888 u26 26),(R (R Z5313 u26 26) u90 90),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1790 u3 3),Z5837,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7535,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4400,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),Z5431,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2089 57),Z6889,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u116 Z3105 116),Z7777,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u12 Z444 12),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R Z1470 u30 30),Z5588,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2316,Z7153,Z2316,Z2316⟩,Z3472⟩,⟨⟨(R u7 Z714 7),Z5216,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1640,(R Z5710 u102 102),Z1640,Z1640⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7402,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3694⟩,⟨⟨(R Z942 u3 3),(R (R Z5332 u26 26) u90 90),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u4 Z1831 4),(R Z6195 u28 28),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 Z2856 120),Z7584,(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4223,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1064 117),(R (R Z5356 u26 26) u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1914 117),Z6406,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2945 57),(R Z7648 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4564,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1254 57),Z5471,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2187,(R Z6972 u28 28),Z2187,Z2187⟩,(R Z3235 u64 64)⟩,⟨⟨(R u12 (R u4 Z551 4) 12),(R Z5137 u84 84),(R u12 (R u4 Z551 4) 12),(R u12 (R u4 Z551 4) 12)⟩,⟨Z1554,Z5625,Z1554,Z1554⟩,⟨(R u126 (R u78 Z2384 78) 126),Z7204,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3547⟩,⟨⟨(R u78 Z788 78),(R Z5249 u107 107),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u65 Z1700 65),(R Z5753 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2642 116),Z7461,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3762⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4275 u26 26) u90 90),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1108,(R (R Z5376 u26 26) u90 90),Z1108,Z1108⟩,⟨(R u7 Z1986 7),(R Z6534 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7713,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z4654,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨Z1372,(R Z5523 u107 107),Z1372,Z1372⟩,⟨Z2248,Z7049,Z2248,Z2248⟩,Z3337⟩,⟨⟨(R u78 Z632 78),(R (R Z5163 u84 84) u107 107),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1583,(R Z5657 u102 102),Z1583,Z1583⟩,⟨Z2423,(R Z7248 u28 28),Z2423,Z2423⟩,Z3612⟩,⟨⟨(R u65 Z847 65),(R Z5283 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1758,(R Z5800 u107 107),Z1758,Z1758⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7513,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3830⟩⟩,⟨⟨⟨(R u12 (R u4 Z155 4) 12),(R (R Z4311 u26 26) u90 90),(R u12 (R u4 Z155 4) 12),(R u12 (R u4 Z155 4) 12)⟩,⟨(R u7 Z1146 7),(R (R Z5398 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2041,(R Z6642 u111 111),Z2041,Z2041⟩,⟨(R u121 Z3045 121),(R Z7748 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1392,(R Z5553 u107 107),Z1392,Z1392⟩,⟨Z2280,Z7124,Z2280,Z2280⟩,Z3385⟩,⟨⟨(R u78 Z693 78),(R (R Z5198 u26 26) u90 90),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1603,Z5680,Z1603,Z1603⟩,⟨(R (R Z2501 u111 111) u128 128),(R Z7287 u111 111),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3654⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5317 u26 26) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1814,Z5846,Z1814,Z1814⟩,⟨(R u62 Z2792 62),Z7548,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3875⟩⟩,⟨⟨⟨(R Z268 u14 14),Z4462,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1193,(R Z5443 u102 102),Z1193,Z1193⟩,⟨(R u121 Z2119 121),Z6893,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3120 u128 128),Z7798,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5094 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1476,Z5596,Z1476,Z1476⟩,⟨Z2330,Z7158,Z2330,Z2330⟩,Z3500⟩,⟨⟨(R u7 Z722 7),(R Z5226 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1649,(R (R Z5717 u102 102) u107 107),Z1649,Z1649⟩,⟨(R Z2581 u52 52),Z7410,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3712⟩,⟨⟨(R Z967 u84 84),(R (R Z5338 u26 26) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1846,Z6214,Z1846,Z1846⟩,⟨(R u120 Z2860 120),(R Z7591 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4255 u26 26) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1077,(R (R Z5362 u26 26) u90 90),Z1077,Z1077⟩,⟨Z1930,Z6419,Z1930,Z1930⟩,⟨(R u121 Z2949 121),(R Z7682 u111 111),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4594 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1279 121),Z5482,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2200,(R Z6997 u28 28),Z2200,Z2200⟩,(R (R (R Z3260 u111 111) u125 125) u128 128)⟩,⟨⟨(R u12 (R u4 Z564 4) 12),(R (R Z5141 u84 84) u102 102),(R u12 (R u4 Z564 4) 12),(R u12 (R u4 Z564 4) 12)⟩,⟨Z1560,Z5631,Z1560,Z1560⟩,⟨Z2402,Z7211,Z2402,Z2402⟩,Z3572⟩,⟨⟨(R Z809 u76 76),Z5257,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1712,Z5762,Z1712,Z1712⟩,⟨(R u116 Z2646 116),(R Z7471 u111 111),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4283 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1125 u118 118),(R (R (R Z5382 u26 26) u90 90) u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1993 7),(R Z6554 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7727 u111 111),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4672,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1376,(R Z5534 u102 102),Z1376,Z1376⟩,⟨(R u12 Z2252 12),Z7074,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3352⟩,⟨⟨(R u78 Z679 78),(R Z5172 u84 84),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1588,Z5664,Z1588,Z1588⟩,⟨Z2458,(R Z7253 u28 28),Z2458,Z2458⟩,Z3616⟩,⟨⟨(R u65 Z854 65),Z5292,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1762,(R Z5810 u107 107),Z1762,Z1762⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7523 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3854⟩⟩,⟨⟨⟨(R u12 (R u4 Z161 4) 12),(R Z4334 u107 107),(R u12 (R u4 Z161 4) 12),(R u12 (R u4 Z161 4) 12)⟩,⟨(R u71 Z1161 71),(R (R Z5406 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u120 Z2062 120),(R Z6690 u111 111),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z3057 121),(R Z7753 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z5077 u26 26) u84 84) u90 90) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5564,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z7132 u28 28),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3425⟩,⟨⟨(R u78 Z700 78),(R (R Z5202 u26 26) u90 90),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1614,Z5686,Z1614,Z1614⟩,⟨Z2507,(R Z7322 u28 28),Z2507,Z2507⟩,Z3663⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5321 u26 26) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1818,(R Z6062 u28 28),Z1818,Z1818⟩,⟨(R (R Z2848 u53 53) u56 56),Z7560,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,Z3879⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4484,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R Z1206 u56 56),Z5447,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2136,Z6897,Z2136,Z2136⟩,⟨(R u62 Z3181 62),Z7808,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u12 Z499 12),(R Z5102 u84 84),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R Z1495 u125 125),(R Z5601 u102 102),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2345 u111 111) u125 125),Z7181,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3506⟩,⟨⟨(R u71 Z736 71),Z5230,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1657 u128 128),(R Z5725 u102 102),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 Z2589 116),Z7419,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3733⟩,⟨⟨(R u4 Z973 4),(R (R Z5342 u26 26) u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u116 Z1852 116),Z6294,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7596 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R (R Z4146 u84 84) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27847 ok27847)
