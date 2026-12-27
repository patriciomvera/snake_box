import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s35959 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 9328607284) (lf 972878685588357156) (lf 286725)) (node (lf 1342130966025822242) (lf 8043681230626878980140) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 16040714439) (lf 1103469878763061256) (lf 16040714439) (lf 16040714439)) (node (lf 9224480056518695862450) (lf 7453205256490795139080) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 95118293082253) (lf 8633850931400998748188) (lf 999903583229689918) (lf 95118293082253)) (node (lf 100067571941522) (lf 136347495612468) (lf 100067571941522) (lf 100067571941522)) (node (lf 136903762026697) (lf 1103509461987557396) (lf 136903762026697) (lf 136903762026697)) (node (lf 3383707) (lf 828743704692031500) (lf 3383707) (lf 3383707))) (node (node (lf 12416376981) (lf 1035951070067343388) (lf 8781650096957661364312) (lf 12416376981)) (node (lf 106115691389105) (lf 981894675969933370) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913024035) (lf 1103492970386636836) (lf 6913024035) (lf 6913024035)) (node (lf 3195205) (lf 6272613642368306118676) (lf 3195205) (lf 3195205))) (node (node (lf 778273) (lf 126457259802696) (lf 778273) (lf 778273)) (node (lf 1035937878814244998) (lf 8412670170690432434248) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257893) (lf 1103490773510832196) (lf 15638257893) (lf 15638257893)) (node (lf 3424633) (lf 6272613645666841002010) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1335443) (lf 128652189450298) (lf 882806693175001126) (lf 1335443)) (node (lf 26941055082509) (lf 1026943871886327852) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 1103490769484300296) (lf 14295916691) (lf 14295916691)) (node (lf 974903) (lf 747672310303211528) (lf 974903) (lf 974903))) (node (node (lf 1695919) (lf 8043600157037493141532) (lf 111063023091786) (lf 1695919)) (node (lf 101717107859607) (lf 1026920777309962294) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066955) (lf 1130514567211335702) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277079) (lf 828747003226963980) (lf 3277079) (lf 3277079))) (node (node (lf 14564139169) (lf 128654404042796) (lf 14564139169) (lf 14564139169)) (node (lf 5570617411) (lf 123159932780602) (lf 5570617411) (lf 5570617411)) (node (lf 59930162274341) (lf 1103512761730449446) (lf 59930162274341) (lf 59930162274341)) (node (lf 3244369) (lf 891794095449096212) (lf 3244369) (lf 3244369))) (node (node (lf 15100813457) (lf 15034171482) (lf 15100813457) (lf 15100813457)) (node (lf 44535120437257) (lf 9150620998433449492552) (lf 44535120437257) (lf 44535120437257)) (node (lf 13355938164705535475754) (lf 134705073340496) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3408255) (lf 7010528444612839030810) (lf 3408255) (lf 3408255)))) (node (node (node (lf 10000343173) (lf 136348770959446) (lf 7969885243834116915238) (lf 10000343173)) (node (lf 846773498580123788) (lf 1116992771199516724) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 102762974726248130400518164) (lf 1103466580496564236) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1121531563521933528) (lf 1071957875511640072) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12013707411) (lf 864776896133988380) (lf 891817185193279550) (lf 12013707411)) (node (lf 16711688377) (lf 9150485880549023481910) (lf 16711688377) (lf 16711688377)) (node (lf 1810651) (lf 1103486372645683226) (lf 1810651) (lf 1810651)) (node (lf 3391789) (lf 828753600296828940) (lf 3391789) (lf 3391789))) (node (node (lf 119857170497674) (lf 109963377180726) (lf 119857170497674) (lf 119857170497674)) (node (lf 55531042021381) (lf 8412616123096857378880) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029942616103) (lf 1130514568956166192) (lf 61029942616103) (lf 61029942616103)) (node (lf 3440987) (lf 6272631657866327261206) (lf 3440987) (lf 3440987))) (node (node (lf 12013887651) (lf 954857684640104492) (lf 12013887651) (lf 12013887651)) (node (lf 128106595131529) (lf 123159932780630) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943823) (lf 5682263782215928414216) (lf 16040943823) (lf 16040943823)) (node (lf 12214919222) (lf 828753601639006240) (lf 12214919222) (lf 12214919222)))) (node (node (node (lf 145140366778372) (lf 119857237147676) (lf 101166881570864) (lf 145140366778372)) (node (lf 20401618993) (lf 1053947873035026484) (lf 20401618993) (lf 20401618993)) (node (lf 47834326425623) (lf 1103500665357533196) (lf 47834326425623) (lf 47834326425623)) (node (lf 210014640652382) (lf 8560181037701221892104) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10182981059645083369476) (lf 1008922875233206300) (lf 8560262135479863541828) (lf 10182981059645083369476)) (node (lf 532543) (lf 1053965470321688630) (lf 532543) (lf 532543)) (node (lf 15034212558) (lf 1130507970812559392) (lf 15034212558) (lf 15034212558)) (node (lf 3424567) (lf 8191327223218675843084) (lf 3424567) (lf 3424567))) (node (node (lf 103914386186389) (lf 15704342586) (lf 103914386186389) (lf 103914386186389)) (node (lf 15369543813) (lf 1008926176184057920) (lf 15369543813) (lf 15369543813)) (node (lf 135805726941383) (lf 134704671424600) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391851) (lf 7305766419586253045782) (lf 3391851) (lf 3391851))) (node (node (lf 1368103) (lf 981879282807029804) (lf 1368103) (lf 1368103)) (node (lf 129207314768067) (lf 8634103167064992415834) (lf 129207314768067) (lf 129207314768067)) (node (lf 679987) (lf 7305586267904576503816) (lf 679987) (lf 679987)) (node (lf 15436177510) (lf 7969885240535582031904) (lf 15436177510) (lf 15436177510))))) (node (node (node (node (lf 1106053) (lf 136348770959412) (lf 8191210142822503530532) (lf 1106053)) (node (lf 129204227498147) (lf 954857684774584364) (lf 129204227498147) (lf 129204227498147)) (node (lf 22549241928) (lf 1103473177297993736) (lf 22549241928) (lf 22549241928)) (node (lf 958549) (lf 8560009900915381501960) (lf 958549) (lf 958549))) (node (node (lf 10537246853) (lf 864776894657495068) (lf 909834889216999492) (lf 10537246853)) (node (lf 11363716796102272647188) (lf 1117012562409111604) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101272265) (lf 1130491477466808342) (lf 15101272265) (lf 15101272265)) (node (lf 3260681) (lf 7453151215494289850380) (lf 3260681) (lf 3260681))) (node (node (lf 14563942551) (lf 9150611967044938924060) (lf 14563942551) (lf 14563942551)) (node (lf 106115557171361) (lf 1117002666804314170) (lf 106115557171361) (lf 106115557171361)) (node (lf 15369789603) (lf 1103509463061299236) (lf 15369789603) (lf 15369789603)) (node (lf 3162439) (lf 720657309608706068) (lf 3162439) (lf 3162439))) (node (node (lf 516119) (lf 119860995244116) (lf 516119) (lf 516119)) (node (lf 44535120453701) (lf 1026930672914841672) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257865) (lf 1103492972668338246) (lf 15638257865) (lf 15638257865)) (node (lf 3539321) (lf 720660608143589402) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1089541) (lf 1035933476740448320) (lf 972878685722574886) (lf 1089541)) (node (lf 11068532859376786243596) (lf 9150611975841031946284) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1744981) (lf 134699301863432) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 7231916385199915925512) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879456909) (lf 8633895967397272535068) (lf 127555697705040) (lf 11879456909)) (node (lf 105015642742935) (lf 7379562420672666271798) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956933029675210) (lf 1130525562327777302) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195173) (lf 7969687071156861091852) (lf 3195173) (lf 3195173))) (node (node (lf 972878685320429716) (lf 12885426228) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 14161584323) (lf 126458870415418) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076771388835266596) (lf 1130507971483648042) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391829) (lf 972858889278717972) (lf 3391829) (lf 3391829))) (node (node (lf 1335331) (lf 15302656100) (lf 1335331) (lf 1335331)) (node (lf 57730333810761) (lf 1026937269984608340) (lf 57730333810761) (lf 57730333810761)) (node (lf 1126030764498763978) (lf 1103503968992739416) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 10470088732) (lf 101165405175834) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 11074117765) (lf 125359359090788) (lf 8781623047872106397734) (lf 11074117765)) (node (lf 11879702695) (lf 5771837492) (lf 11879702695) (lf 11879702695)) (node (lf 119311307415701) (lf 1103472078054785036) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056427) (lf 855758701360300040) (lf 2056427) (lf 2056427))) (node (node (lf 14161207443) (lf 8486367050803601473564) (lf 972881979022901310) (lf 14161207443)) (node (lf 1414164371814629402) (lf 8412670160794827784246) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101304989) (lf 1130514567479771162) (lf 15101304989) (lf 15101304989)) (node (lf 3211569) (lf 7969786150348663422988) (lf 3211569) (lf 3211569))) (node (node (lf 51129505521691) (lf 125356540198966) (lf 51129505521691) (lf 51129505521691)) (node (lf 117111478853827) (lf 954868679890862144) (lf 117111478853827) (lf 117111478853827)) (node (lf 108203214782563847118798918) (lf 1130525564072607792) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3514795) (lf 828753600967917590) (lf 3514795) (lf 3514795))) (node (node (lf 55528894275619) (lf 1116987273641361452) (lf 55528894275619) (lf 55528894275619)) (node (lf 1044945627757707400) (lf 126458870415446) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1076488969238724782) (lf 7231790284410349322248) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 12886040640) (lf 7305703374689027883040) (lf 12886040640) (lf 12886040640)))) (node (node (node (lf 13490069641) (lf 128653330300956) (lf 7305793455477668479024) (lf 13490069641)) (node (lf 106114751766673) (lf 123158724673588) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511432038389123694614) (lf 1103466581033435156) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1720439936224313406) (lf 1044909887320621064) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 10537312389) (lf 981870486714236956) (lf 999907975236288582) (lf 10537312389)) (node (lf 105565935550638) (lf 9150620988537844842550) (lf 105565935550638) (lf 105565935550638)) (node (lf 123709890961569) (lf 1103500666699710496) (lf 123709890961569) (lf 123709890961569)) (node (lf 3440955) (lf 7305586274501646270484) (lf 3440955) (lf 3440955))) (node (node (lf 121506840682637) (lf 12885606464) (lf 121506840682637) (lf 121506840682637)) (node (lf 56629748359235) (lf 1026943873228505152) (lf 56629748359235) (lf 56629748359235)) (node (lf 9076870068535266394310) (lf 138004280049768) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3285391) (lf 882787995705966614) (lf 3285391) (lf 3285391))) (node (node (lf 1324114369164140578) (lf 1116987273641410604) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 14832722061) (lf 1117018066946818148) (lf 14832722061) (lf 14832722061)) (node (lf 2007251) (lf 8559964864919107715080) (lf 2007251) (lf 2007251)) (node (lf 94567328546860) (lf 6272640672762163413028) (lf 94567328546860) (lf 94567328546860))))) (node (node (node (node (lf 1597573) (lf 123157517262902) (lf 972867685371740196) (lf 1597573)) (node (lf 1053936882281627786) (lf 8486457131592242069548) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1728595) (lf 1103478674856214536) (lf 1728595) (lf 1728595)) (node (lf 2007253) (lf 738665111048454152) (lf 2007253) (lf 2007253))) (node (node (lf 1187979) (lf 981870486713958428) (lf 1044942878038360132) (lf 1187979)) (node (lf 34638307581975) (lf 1117018059967332404) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 1103478675795738646) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 8559955859918876213260) (lf 3195149) (lf 3195149))) (node (node (lf 10805747849) (lf 105564659515436) (lf 10805747849) (lf 10805747849)) (node (lf 869299194305118368) (lf 1026937269984591930) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15772442819) (lf 138001058676774) (lf 15772442819) (lf 15772442819)) (node (lf 3293511) (lf 738671708118220820) (lf 3293511) (lf 3293511))) (node (node (lf 4362346525) (lf 128657088397396) (lf 4362346525) (lf 4362346525)) (node (lf 48933703852103) (lf 8412697192288196706376) (lf 48933703852103) (lf 48933703852103)) (node (lf 136904835899593) (lf 1103503967784779846) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391869) (lf 6493992588950267789338) (lf 3391869) (lf 3391869)))) (node (node (node (lf 4630585349) (lf 981894678989979720) (lf 7305766428382346068006) (lf 4630585349)) (node (lf 95119232770189) (lf 864791188308672564) (lf 95119232770189) (lf 95119232770189)) (node (lf 46734814781461) (lf 1103503963624030216) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 855785093397463048) (lf 2039929) (lf 2039929))) (node (node (lf 792721505079361672) (lf 954848888547131420) (lf 1071975470918910040) (lf 792721505079361672)) (node (lf 9076653869361651925158) (lf 1008911881861595190) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 1130491477735243802) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211559) (lf 828750301761896460) (lf 3211559) (lf 3211559))) (node (node (lf 1269787) (lf 14630469684) (lf 1269787) (lf 1269787)) (node (lf 15235342531) (lf 1117018059967332410) (lf 15235342531) (lf 15235342531)) (node (lf 125909316706469) (lf 138000118448170) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359063) (lf 6051225692985136201750) (lf 3359063) (lf 3359063))) (node (node (lf 3422871587) (lf 126459138850916) (lf 3422871587) (lf 3422871587)) (node (lf 119310502125765) (lf 8412697198885266473044) (lf 119310502125765) (lf 119310502125765)) (node (lf 9224444022773874507946) (lf 5460866824533992112136) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 85770967367708) (lf 1071957876719599642) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 13221798021) (lf 94568469331996) (lf 972878685991010346) (lf 13221798021)) (node (lf 12819226795) (lf 136347495383092) (lf 12819226795) (lf 12819226795)) (node (lf 9003002017000365523092) (lf 1130496974353940492) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 208914994790492) (lf 7305793433487435923464) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 1220629) (lf 900805693153017884) (lf 891820483728162884) (lf 1220629)) (node (lf 12953559197) (lf 123157516828726) (lf 12953559197) (lf 12953559197)) (node (lf 1826911) (lf 1130531060154433562) (lf 1826911) (lf 1826911)) (node (lf 3375413) (lf 972878683977744396) (lf 3375413) (lf 3375413))) (node (node (lf 51129505521685) (lf 12885426234) (lf 51129505521685) (lf 51129505521685)) (node (lf 125908377182403) (lf 8486457142587358347328) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108608643239) (lf 138001461477438) (lf 128108608643239) (lf 128108608643239)) (node (lf 3457381) (lf 792716003158392854) (lf 3457381) (lf 3457381))) (node (node (lf 10773348927598900822020) (lf 819749695953223724) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 181425458995266) (lf 1053967664244621398) (lf 181425458995266) (lf 181425458995266)) (node (lf 1949872) (lf 8559955857719852957704) (lf 1949872) (lf 1949872)) (node (lf 1106006) (lf 972878685319921696) (lf 1106006) (lf 1106006)))) (node (node (node (lf 1400971) (lf 774704901707366428) (lf 972874282441506864) (lf 1400971)) (node (lf 864788446912544912) (lf 123159530078260) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426882121) (lf 1103478675661520916) (lf 66526426882121) (lf 66526426882121)) (node (lf 3219847) (lf 8560289124092278980616) (lf 3219847) (lf 3219847))) (node (node (lf 954848892909928580) (lf 1053928081825906716) (lf 8781623065464292442182) (lf 954848892909928580)) (node (lf 12819284142) (lf 981890277923356730) (lf 12819284142) (lf 12819284142)) (node (lf 123709958062240) (lf 1103473179177041956) (lf 123709958062240) (lf 123709958062240)) (node (lf 3350935) (lf 6272586620770541846548) (lf 3350935) (lf 3350935))) (node (node (lf 8117288054694580748428) (lf 126456722931776) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1468229559387750471) (lf 8634103152771341254720) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 9076870068535266164902) (lf 1130512370872401982) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391859) (lf 8560181045397803286550) (lf 3391859) (lf 3391859))) (node (node (lf 819750800901554310) (lf 8043645201829859950636) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13557596300) (lf 9150639028225121796196) (lf 13557596300) (lf 13557596300)) (node (lf 2023635) (lf 7010456377123196321800) (lf 2023635) (lf 2023635)) (node (lf 954857688331354156) (lf 7305676355290286866468) (lf 954857688331354156) (lf 954857688331354156))))) (node (node (node (node (lf 1597575) (lf 105562444922938) (lf 828755801064947750) (lf 1597575)) (node (lf 26941055131661) (lf 1116987273641639980) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839151171) (lf 1103486371437723656) (lf 5839151171) (lf 5839151171)) (node (lf 8121147479) (lf 7010510420318724866056) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433739) (lf 819740897981153308) (lf 972886383511928902) (lf 1433739)) (node (lf 101717107957927) (lf 954863182198292534) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765570287955625001034) (lf 1103486372377247766) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3227925) (lf 6051225687487578062860) (lf 3227925) (lf 3227925))) (node (node (lf 14563844233) (lf 119858310889516) (lf 14563844233) (lf 14563844233)) (node (lf 1597507) (lf 119852807929914) (lf 1597507) (lf 1597507)) (node (lf 59930162520101) (lf 134701315129382) (lf 59930162520101) (lf 59930162520101)) (node (lf 3244363) (lf 972878684514615316) (lf 3244363) (lf 3244363))) (node (node (lf 106113677893777) (lf 15301640278) (lf 106113677893777) (lf 106113677893777)) (node (lf 48933166964745) (lf 1035951073020133448) (lf 48933166964745) (lf 48933166964745)) (node (lf 59930565173323) (lf 1130534361642156102) (lf 59930565173323) (lf 59930565173323)) (node (lf 3506557) (lf 828753601236353050) (lf 3506557) (lf 3506557)))) (node (node (node (lf 2483200005) (lf 116557292945492) (lf 882796791798988838) (lf 2483200005)) (node (lf 103915728511117) (lf 981884780365135924) (lf 103915728511117) (lf 103915728511117)) (node (lf 102762974726248130400632900) (lf 1130534357481406472) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1693419988130267224) (lf 101164197216264) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 5570207763) (lf 1035913683047759900) (lf 7305793463174249873470) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 7822320307239519846454) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820701) (lf 1130496975293464602) (lf 6241820701) (lf 6241820701)) (node (lf 3162411) (lf 7969714092754625363980) (lf 3162411) (lf 3162411))) (node (node (lf 85772310036618) (lf 15704342580) (lf 85772310036618) (lf 85772310036618)) (node (lf 1613893) (lf 7822320312737077985344) (lf 1613893) (lf 1613893)) (node (lf 1099004218327990436) (lf 1103486374122078256) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3178841) (lf 693636811356061718) (lf 3178841) (lf 3178841))) (node (node (lf 15235063971) (lf 136355146301546) (lf 15235063971) (lf 15235063971)) (node (lf 119310502125705) (lf 8486529211176512684116) (lf 119310502125705) (lf 119310502125705)) (node (lf 1957999) (lf 828739306377019400) (lf 1957999) (lf 1957999)) (node (lf 1053928084040663068) (lf 6272631663363885400096) (lf 1053928084040663068) (lf 1053928084040663068)))) (node (node (node (lf 1630343) (lf 105563585773596) (lf 8191327239711350259754) (lf 1630343)) (node (lf 16040583343) (lf 981890277923356724) (lf 16040583343) (lf 16040583343)) (node (lf 52232775721031) (lf 1103489670241091596) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007229) (lf 8560172030501967134728) (lf 2007229) (lf 2007229))) (node (node (lf 46731190509573) (lf 8486403079600620503068) (lf 972885277557784644) (lf 46731190509573)) (node (lf 35738356244535) (lf 1008926175512969270) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025195727) (lf 1130496975696117792) (lf 123710025195727) (lf 123710025195727)) (node (lf 3506485) (lf 7305793435686459179020) (lf 3506485) (lf 3506485))) (node (node (lf 88521223397517) (lf 14630469690) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377215173) (lf 123158187917376) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108608413863) (lf 134703731900490) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408231) (lf 972878684648833046) (lf 3408231) (lf 3408231))) (node (node (lf 125355869642914) (lf 9150404810258172526636) (lf 125355869642914) (lf 125355869642914)) (node (lf 15772278987) (lf 1026943874973335642) (lf 15772278987) (lf 15772278987)) (node (lf 974931) (lf 6124994647185017716744) (lf 974931) (lf 974931)) (node (lf 1835147) (lf 7305793446681575456800) (lf 1835147) (lf 1835147)))) (node (node (node (lf 147336437276676) (lf 774704903586414620) (lf 882809992917844030) (lf 147336437276676)) (node (lf 3557187603) (lf 119852807929908) (lf 3557187603) (lf 3557187603)) (node (lf 1549304248486494280) (lf 1103489670777962516) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3326211) (lf 6051198665889813790732) (lf 3326211) (lf 3326211))) (node (node (lf 12282159251) (lf 8486484144393913319452) (lf 1044953867785797712) (lf 12282159251)) (node (lf 175926223028256) (lf 1053947873035026490) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181475939) (lf 134702523777060) (lf 7181475939) (lf 7181475939)) (node (lf 3522881) (lf 693635711844433940) (lf 3522881) (lf 3522881))) (node (node (lf 8117414157133615890572) (lf 13422477384) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 127007486189767) (lf 9150639008433912496192) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731273498697) (lf 1103500668712976446) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539315) (lf 8560262110191096102934) (lf 3539315) (lf 3539315))) (node (node (lf 8486322024707295297670) (lf 8633941012189639344172) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893198023) (lf 1103464381204840456) (lf 13893198023) (lf 13893198023)) (node (lf 2056371) (lf 6125039683181291503624) (lf 2056371) (lf 2056371)) (node (lf 123156846174252) (lf 855785095276511268) (lf 123156846174252) (lf 123156846174252)))))) (node (node (node (node (node (lf 548869) (lf 105562444922932) (lf 1044936279626416164) (lf 548869)) (node (lf 1342130966965346338) (lf 1008916279237083180) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 16040845519) (lf 1130491476527284232) (lf 16040845519) (lf 16040845519)) (node (lf 2007157) (lf 720650712538939400) (lf 2007157) (lf 2007157))) (node (node (lf 10537279629) (lf 9150359765465805717532) (lf 1044939579503476798) (lf 10537279629)) (node (lf 29140480991253) (lf 123159932780596) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564368585) (lf 1130534358286712852) (lf 14564368585) (lf 14564368585)) (node (lf 3178761) (lf 7010429357724455305228) (lf 3178761) (lf 3178761))) (node (node (lf 14563860629) (lf 1053965468576858140) (lf 8781695132953935151192) (lf 14563860629)) (node (lf 106115691389089) (lf 123158724673594) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504023779) (lf 134701180911652) (lf 15504023779) (lf 15504023779)) (node (lf 3227973) (lf 828750302298767380) (lf 3227973) (lf 3227973))) (node (node (lf 221207) (lf 128656283091016) (lf 221207) (lf 221207)) (node (lf 1035941177416278150) (lf 8634031099575349706824) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 136904835916005) (lf 134703328395332) (lf 136904835916005) (lf 136904835916005)) (node (lf 3449251) (lf 828750302701420570) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597587) (lf 136348770959418) (lf 891813892429758502) (lf 1597587)) (node (lf 59926672416805) (lf 1035951071141085228) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698569923) (lf 1130512367248523272) (lf 14698569923) (lf 14698569923)) (node (lf 7986798679) (lf 8781397851398063046664) (lf 7986798679) (lf 7986798679))) (node (node (lf 927837190414745734) (lf 1008906382558543900) (lf 1044946176573243466) (lf 927837190414745734)) (node (lf 135802102669479) (lf 1035927976698921014) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245066907) (lf 134700241387542) (lf 122610245066907) (lf 122610245066907)) (node (lf 3440925) (lf 7010456379322219577356) (lf 3440925) (lf 3440925))) (node (node (lf 14564139145) (lf 136350985551916) (lf 14564139145) (lf 14564139145)) (node (lf 97322144410151951708749891) (lf 1026940568519524410) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 107598678076773038304280644) (lf 1130534359494672422) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293521) (lf 7969885233938512265236) (lf 3293521) (lf 3293521))) (node (node (lf 15101075617) (lf 125358956118106) (lf 15101075617) (lf 15101075617)) (node (lf 57730333745221) (lf 9150639012831959007304) (lf 57730333745221) (lf 57730333745221)) (node (lf 13355929156955920744490) (lf 138003608223824) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3441023) (lf 855785094605422618) (lf 3441023) (lf 3441023)))) (node (node (node (lf 11074084997) (lf 123159933149274) (lf 8781559997477323096102) (lf 11074084997)) (node (lf 846771849111306380) (lf 105557411708980) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119311307530389) (lf 1130488178260787212) (lf 119311307530389) (lf 119311307530389)) (node (lf 1121531563521933496) (lf 7231979435594699227144) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14161191059) (lf 8043645193033766928412) (lf 7969885257028256448574) (lf 14161191059)) (node (lf 136352328261814) (lf 954863182332723254) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853149) (lf 1130507970409906202) (lf 14832853149) (lf 14832853149)) (node (lf 3440941) (lf 7010510422517748121612) (lf 3440941) (lf 3440941))) (node (node (lf 1286173) (lf 116560447045686) (lf 1286173) (lf 1286173)) (node (lf 11953868501719538221060) (lf 8486403099391829803072) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 57731273252903) (lf 134701986218032) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490139) (lf 7305649325995941199894) (lf 3490139) (lf 3490139))) (node (node (lf 15235113123) (lf 94563771777068) (lf 15235113123) (lf 15235113123)) (node (lf 128107668906121) (lf 1026940568519524438) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943791) (lf 5903624711100845686792) (lf 16040943791) (lf 16040943791)) (node (lf 12214951990) (lf 7305658338692754096160) (lf 12214951990) (lf 12214951990)))) (node (node (node (lf 17717329929) (lf 15033663516) (lf 972878686393663536) (lf 17717329929)) (node (lf 106114751783085) (lf 1116998268757737524) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232641372183) (lf 1103509461450686476) (lf 52232641372183) (lf 52232641372183)) (node (lf 210014640652350) (lf 8781541966586139164680) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10537312403) (lf 8412670146501176623132) (lf 8781623064364780814404) (lf 10537312403)) (node (lf 4228341815) (lf 1117015865104990262) (lf 4228341815) (lf 4228341815)) (node (lf 14967062734) (lf 1103490771094913056) (lf 14967062734) (lf 14967062734)) (node (lf 3522871) (lf 8560262104693537964044) (lf 3522871) (lf 3522871))) (node (node (lf 103914386186381) (lf 16643981370) (lf 103914386186381) (lf 103914386186381)) (node (lf 125908377182341) (lf 8412697187890150195264) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805726941351) (lf 134705074077790) (lf 135805726941351) (lf 135805726941351)) (node (lf 3441003) (lf 7969849206241004863510) (lf 3441003) (lf 3441003))) (node (node (lf 56628540137507) (lf 123156845510700) (lf 56628540137507) (lf 56628540137507)) (node (lf 8634058124478159274122) (lf 9150612001129799385178) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13651122103079349665842) (lf 7453160220494521352200) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 15704612970) (lf 8560181050895361425440) (lf 15704612970) (lf 15704612970))))) (node (node (node (node (lf 1138821) (lf 100064886734902) (lf 8560145024297365651492) (lf 1138821)) (node (lf 783720904639398026) (lf 8043735273822407524396) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 2752593) (lf 1130494775062216712) (lf 2752593) (lf 2752593)) (node (lf 958517) (lf 8781370829800298774536) (lf 958517) (lf 958517))) (node (node (lf 11610988677) (lf 900805692213329948) (lf 107764488208452) (lf 11610988677)) (node (lf 1387172460461588500) (lf 125359358771252) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 16711950553) (lf 1103472078725873686) (lf 16711950553) (lf 16711950553)) (node (lf 3293449) (lf 666609716033650700) (lf 3293449) (lf 3293449))) (node (node (lf 12416376969) (lf 11543150636) (lf 12416376969) (lf 12416376969)) (node (lf 106115557105825) (lf 116554004594746) (lf 106115557105825) (lf 106115557105825)) (node (lf 15772475619) (lf 1130534359360454692) (lf 15772475619) (lf 15772475619)) (node (lf 3211591) (lf 7969714097152671875092) (lf 3211591) (lf 3211591))) (node (node (lf 778263) (lf 15034122324) (lf 778263) (lf 778263)) (node (lf 48933166964805) (lf 1053952271081717832) (lf 48933166964805) (lf 48933166964805)) (node (lf 136904835915977) (lf 1130514570432561222) (lf 136904835915977) (lf 136904835915977)) (node (lf 3187075) (lf 7969714100451206758426) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 1116998270033264704) (lf 999900283486847014) (lf 872488965)) (node (lf 97318390292645) (lf 8634112148975479734316) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933972369429) (lf 137997836746760) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130743) (lf 7305703361494888349704) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805715081) (lf 9150404801462079504412) (lf 130854232637520) (lf 10805715081)) (node (lf 135802505322647) (lf 7822284278442500816950) (lf 135802505322647) (lf 135802505322647)) (node (lf 9224371956933029675162) (lf 1103509462121775126) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227941) (lf 6051252709085342334988) (lf 3227941) (lf 3227941))) (node (node (lf 972878684649324680) (lf 13422362676) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 15235326147) (lf 128657893703738) (lf 15235326147) (lf 15235326147)) (node (lf 107598678076773038304034852) (lf 1103490771766001706) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3424597) (lf 999880487445594132) (lf 3424597) (lf 3424597))) (node (node (lf 2617548835) (lf 15436873830) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852041) (lf 1035944469373567060) (lf 48933703852041) (lf 48933703852041)) (node (lf 1126030764498763946) (lf 1103509466550960216) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 10470121500) (lf 972878684917268506) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 13221601413) (lf 128657893974122) (lf 7969786166841337839658) (lf 13221601413)) (node (lf 12819243183) (lf 119852807700532) (lf 12819243183) (lf 12819243183)) (node (lf 9003002018649834406084) (lf 1130493675819008012) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056411) (lf 7969849198544423469064) (lf 2056411) (lf 2056411))) (node (node (lf 12013756563) (lf 8633941003393546321948) (lf 1044939574134571070) (lf 12013756563)) (node (lf 1414164371814563866) (lf 8486457137089800208438) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1810645) (lf 137999044706330) (lf 1810645) (lf 1810645)) (node (lf 3244337) (lf 855785093665898508) (lf 3244337) (lf 3244337))) (node (node (lf 15944730714125) (lf 126456051843126) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907571876035) (lf 8043735284817523802176) (lf 125907571876035) (lf 125907571876035)) (node (lf 108203214782563847118798886) (lf 1130531061630828592) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375461) (lf 7010510428015306260502) (lf 3375461) (lf 3375461))) (node (node (lf 55528894341157) (lf 819749694074175532) (lf 55528894341157) (lf 55528894341157)) (node (lf 1044953874296258696) (lf 128657893703766) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040927409) (lf 7305577260705321746440) (lf 16040927409) (lf 16040927409)) (node (lf 13422878792) (lf 855785095008075808) (lf 13422878792) (lf 13422878792)))) (node (node (node (lf 900799099506311300) (lf 136349911810076) (lf 882802289357127728) (lf 900799099506311300)) (node (lf 12953460909) (lf 1117002666804314164) (lf 12953460909) (lf 12953460909)) (node (lf 1777753) (lf 1103472078591655956) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 8191327221019652587528) (lf 3162371) (lf 3162371))) (node (node (lf 14295474325) (lf 123155771998236) (lf 1044943972181082182) (lf 14295474325)) (node (lf 12886466742) (lf 900825483422728250) (lf 12886466742) (lf 12886466742)) (node (lf 123709958095064) (lf 1130525562998865952) (lf 123709958095064) (lf 123709958095064)) (node (lf 3473723) (lf 675621313334919188) (lf 3473723) (lf 3473723))) (node (node (lf 103914386137229) (lf 119859653066816) (lf 103914386137229) (lf 103914386137229)) (node (lf 56630687899719) (lf 1035951072483262528) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266394278) (lf 134706147819630) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309935) (lf 891795194960723990) (lf 3309935) (lf 3309935))) (node (node (lf 161635054829607) (lf 7379562415175108132908) (lf 161635054829607) (lf 161635054829607)) (node (lf 14832672909) (lf 1053968771675144294) (lf 14832672909) (lf 14832672909)) (node (lf 2007219) (lf 5903651732698609958920) (lf 2007219) (lf 2007219)) (node (lf 819749699509993516) (lf 828753601907441700) (lf 819749699509993516) (lf 819749699509993516))))) (node (node (node (node (lf 1138823) (lf 1035927979182309430) (lf 8191327236412815376420) (lf 1138823)) (node (lf 1053937981793255562) (lf 8634031084182186917932) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5839167571) (lf 1130500272620437512) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 7969732104954111623176) (lf 2023543) (lf 2023543))) (node (node (lf 1187975) (lf 123155771719708) (lf 1071964475802632260) (lf 1187975)) (node (lf 11437512784544503578662) (lf 1117019159478976564) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52233044189211) (lf 1130500273559961622) (lf 52233044189211) (lf 52233044189211)) (node (lf 3244301) (lf 8781316788803793485836) (lf 3244301) (lf 3244301))) (node (node (lf 12416458901) (lf 109962706092076) (lf 12416458901) (lf 12416458901)) (node (lf 869299194305052832) (lf 1035944469373550650) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15772442787) (lf 1130507971215212582) (lf 15772442787) (lf 15772442787)) (node (lf 3342663) (lf 828753600833699860) (lf 3342663) (lf 3342663))) (node (node (lf 10805813393) (lf 136353669906516) (lf 10805813393) (lf 10805813393)) (node (lf 57729796874311) (lf 8634058121173113978952) (lf 57729796874311) (lf 57729796874311)) (node (lf 16712016073) (lf 1130525565549002822) (lf 16712016073) (lf 16712016073)) (node (lf 3416479) (lf 828752501724708890) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1409392645) (lf 123158725189704) (lf 7453340380972290916390) (lf 1409392645)) (node (lf 103915460059277) (lf 900819985864507444) (lf 103915460059277) (lf 103915460059277)) (node (lf 51133264076869) (lf 1130525561388253192) (lf 51133264076869) (lf 51133264076869)) (node (lf 13872496543863466164312) (lf 882806691161735176) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1204243) (lf 981870486714007580) (lf 1044957171689521246) (lf 1204243)) (node (lf 9076653869361651925142) (lf 8412580088802280210486) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 1103472078994309146) (lf 1810525) (lf 1810525)) (node (lf 3227943) (lf 7010483400919983849484) (lf 3227943) (lf 3227943))) (node (node (lf 50031738724379) (lf 1835060) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161633475) (lf 1053968763756265530) (lf 14161633475) (lf 14161633475)) (node (lf 128108474179749) (lf 1130525563669954602) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408215) (lf 6272586621870053474326) (lf 3408215) (lf 3408215))) (node (node (lf 11208532131) (lf 128658162139236) (lf 11208532131) (lf 11208532131)) (node (lf 128106595147973) (lf 1026943874570682452) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742821) (lf 5534653800828964536328) (lf 7315742821) (lf 7315742821)) (node (lf 85771235803164) (lf 7969849208440028119066) (lf 85771235803164) (lf 85771235803164)))) (node (node (node (lf 1122439) (lf 10469408796) (lf 1044936280029069354) (lf 1122439)) (node (lf 16040452267) (lf 900825483422728244) (lf 16040452267) (lf 16040452267)) (node (lf 9003002018649834291348) (lf 1103478675124649996) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056413) (lf 882780299124572168) (lf 2056413) (lf 2056413))) (node (node (lf 29139004465171) (lf 8043681221830785957916) (lf 7969885260326791331908) (lf 29139004465171)) (node (lf 12684992669) (lf 1026920777310191670) (lf 12684992669) (lf 12684992669)) (node (lf 6376087639) (lf 1130534358689366042) (lf 6376087639) (lf 6376087639)) (node (lf 3391797) (lf 1044936278015803404) (lf 3391797) (lf 3391797))) (node (node (lf 10477894764999764770828) (lf 13422362682) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 14295834821) (lf 8634031095177303195712) (lf 14295834821) (lf 14295834821)) (node (lf 131407277777095) (lf 134703329247300) (lf 131407277777095) (lf 131407277777095)) (node (lf 3506533) (lf 855785094336987158) (lf 3506533) (lf 3506533))) (node (node (lf 125905692565667) (lf 1008906383632285740) (lf 125905692565667) (lf 125905692565667)) (node (lf 181426532737090) (lf 1117018059967332438) (lf 181426532737090) (lf 181426532737090)) (node (lf 15973810352) (lf 5682272789415183171592) (lf 15973810352) (lf 15973810352)) (node (lf 1138774) (lf 1044936279357980704) (lf 1138774) (lf 1138774)))) (node (node (node (lf 1663115) (lf 7084324429206577840156) (lf 8191327243009885143088) (lf 1663115)) (node (lf 1466419) (lf 1026937269984591924) (lf 1466419) (lf 1466419)) (node (lf 66526426865737) (lf 134702523645972) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227907) (lf 5534689831825006821388) (lf 3227907) (lf 3227907))) (node (node (lf 1237015) (lf 1116978477548617756) (lf 8560289158177139441734) (lf 1237015)) (node (lf 1581121) (lf 123158187737146) (lf 1581121) (lf 1581121)) (node (lf 123709823844512) (lf 1103475378200330276) (lf 123709823844512) (lf 123709823844512)) (node (lf 3375425) (lf 828747003763834900) (lf 3375425) (lf 3375425))) (node (node (lf 8117414157133615939732) (lf 128655746220096) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1468229559387742274) (lf 9150611986836148224064) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 9076870067985174806694) (lf 1130514569895690302) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424627) (lf 909809593470238742) (lf 3424627) (lf 3424627))) (node (node (lf 1035923583015338118) (lf 1008911881190506540) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14765605004) (lf 1103458883646619656) (lf 14765605004) (lf 14765605004)) (node (lf 2023603) (lf 7305604282303086018568) (lf 2023603) (lf 2023603)) (node (lf 94567328825388) (lf 7969759141945038684196) (lf 94567328825388) (lf 94567328825388))))) (node (node (node (node (lf 1204363) (lf 119856096297018) (lf 7010528451209908797478) (lf 1204363)) (node (lf 24741897609229) (lf 1008926174841880620) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839151123) (lf 1130507969201946632) (lf 5839151123) (lf 5839151123)) (node (lf 8121147447) (lf 7231871349203642138632) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695883) (lf 7084369465202851627036) (lf 999907981276201030) (lf 1695883)) (node (lf 101717107957911) (lf 100061329965110) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765570287955625000986) (lf 1130507970141470742) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3277077) (lf 6125012663782550487052) (lf 3277077) (lf 3277077))) (node (node (lf 14564139157) (lf 15033794604) (lf 14564139157) (lf 14564139157)) (node (lf 4765294659) (lf 125351037157434) (lf 4765294659) (lf 4765294659)) (node (lf 59930430971973) (lf 137999850012710) (lf 59930430971973) (lf 59930430971973)) (node (lf 3342667) (lf 1044936278552674324) (lf 3342667) (lf 3342667))) (node (node (lf 123705863938193) (lf 15435874390) (lf 123705863938193) (lf 123705863938193)) (node (lf 57729259986953) (lf 1053965471529648200) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030076801067) (lf 134703731048522) (lf 61030076801067) (lf 61030076801067)) (node (lf 3539325) (lf 7010510430214329516058) (lf 3539325) (lf 3539325)))) (node (node (node (lf 4630683653) (lf 123159530528852) (lf 7969876236634862157862) (lf 4630683653)) (node (lf 103915460010125) (lf 123157516566580) (lf 103915460010125) (lf 103915460010125)) (node (lf 102762974726248130400632852) (lf 1103463281961631756) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775456441) (lf 972878683709308936) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1812127763) (lf 1053928081825677340) (lf 882809985938522174) (lf 1812127763)) (node (lf 12953526455) (lf 900819986804178998) (lf 12953526455) (lf 12953526455)) (node (lf 1567303803656110108) (lf 1130500273828397082) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 3195179) (lf 6272631652368769122316) (lf 3195179) (lf 3195179))) (node (node (lf 981870491076804746) (lf 16643981364) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 55530236715075) (lf 900825484362317888) (lf 55530236715075) (lf 55530236715075)) (node (lf 1099005867796758692) (lf 1103490772168654896) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3277145) (lf 8191048005539336503318) (lf 3277145) (lf 3277145))) (node (node (lf 11476983971) (lf 819749693805723692) (lf 11476983971) (lf 11476983971)) (node (lf 128106595147913) (lf 8634103163766457532500) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960551) (lf 7305541231908302716936) (lf 7449960551) (lf 7449960551)) (node (lf 11543863340) (lf 7305649331493499338784) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 1122313) (lf 109961632350236) (lf 8560262121186212380714) (lf 1122313)) (node (lf 1450033) (lf 123158187737140) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 1103490769752735756) (lf 52232775720983) (lf 52232775720983)) (node (lf 1810621) (lf 891787498379329544) (lf 1810621) (lf 1810621))) (node (node (lf 46732801187861) (lf 8633977032190565351452) (lf 999906875724660804) (lf 46732801187861)) (node (lf 4362592315) (lf 8412697182392592056374) (lf 4362592315) (lf 4362592315)) (node (lf 123160269373646) (lf 134702523744288) (lf 123160269373646) (lf 123160269373646)) (node (lf 3522869) (lf 891789697402585100) (lf 3522869) (lf 3522869))) (node (node (lf 103914654638235) (lf 1835066) (lf 103914654638235) (lf 103914654638235)) (node (lf 125907571875973) (lf 1026926274868330560) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143526599) (lf 138002266783818) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457383) (lf 999900282413105174) (lf 3457383) (lf 3457383))) (node (node (lf 1026915284114751620) (lf 864785690750566444) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698504387) (lf 1035951074228093018) (lf 14698504387) (lf 14698504387)) (node (lf 974899) (lf 6493929528659879837704) (lf 974899) (lf 974899)) (node (lf 15301927012) (lf 882793493264105504) (lf 15301927012) (lf 15301927012)))) (node (node (node (lf 147337511018500) (lf 8043555121041219354652) (lf 891817192172601406) (lf 147337511018500)) (node (lf 3959873587) (lf 15033090100) (lf 3959873587) (lf 3959873587)) (node (lf 123709622493385) (lf 1103490770289606676) (lf 123709622493385) (lf 123709622493385)) (node (lf 3449251) (lf 6124985642184786214924) (lf 3449251) (lf 3449251))) (node (node (lf 100065692762246) (lf 8634058096983858167836) (lf 1071975465952673872) (lf 100065692762246)) (node (lf 175926222913568) (lf 1116998268757737530) (lf 175926222913568) (lf 175926222913568)) (node (lf 6778806339) (lf 1103486373316771876) (lf 6778806339) (lf 6778806339)) (node (lf 3547567) (lf 7969687075554907602964) (lf 3547567) (lf 3547567))) (node (node (lf 270363) (lf 119860189937736) (lf 270363) (lf 270363)) (node (lf 127007486173379) (lf 954873077937373256) (lf 127007486173379) (lf 127007486173379)) (node (lf 66527500755017) (lf 1130522266477199422) (lf 66527500755017) (lf 66527500755017)) (node (lf 3252619) (lf 8781623039076013375510) (lf 3252619) (lf 3252619))) (node (node (lf 1400875) (lf 9150449846254446313516) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 1130485978969063432) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 828750301493461000) (lf 1859795) (lf 1859795)) (node (lf 1035922481624170540) (lf 882806693040783396) (lf 1035922481624170540) (lf 1035922481624170540)))))) (node (node (node (node (node (lf 548899) (lf 9060401204) (lf 7305766427282834440228) (lf 548899)) (node (lf 96218878664867) (lf 8486403088396713525292) (lf 96218878664867) (lf 96218878664867)) (node (lf 1071978770998051014) (lf 1103472077786349576) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 991349) (lf 7969714090555602108424) (lf 991349) (lf 991349))) (node (node (lf 11611021453) (lf 819740897712701468) (lf 1071961177267748926) (lf 11611021453)) (node (lf 1387172460461703204) (lf 1026940568519524404) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 16711885013) (lf 1130488178931875862) (lf 16711885013) (lf 16711885013)) (node (lf 3211529) (lf 7231790286609372577804) (lf 3211529) (lf 3211529))) (node (node (lf 10805764233) (lf 1117015863360159772) (lf 10805764233) (lf 10805764233)) (node (lf 106115691323553) (lf 1026930672914726970) (lf 106115691323553) (lf 106115691323553)) (node (lf 15772459235) (lf 1103500666968145956) (lf 15772459235) (lf 15772459235)) (node (lf 3260741) (lf 7010483405318030360596) (lf 3260741) (lf 3260741))) (node (node (lf 516123) (lf 136352864600136) (lf 516123) (lf 516123)) (node (lf 1035941177349128326) (lf 9150539933640156676168) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108608659657) (lf 1103500669115629636) (lf 128108608659657) (lf 128108608659657)) (node (lf 3473785) (lf 7010483408616565243930) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1597603) (lf 900825487650652224) (lf 909828290939273254) (lf 1597603)) (node (lf 59926403915789) (lf 1053965469650599980) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698569875) (lf 1103492968507588616) (lf 14698569875) (lf 14698569875)) (node (lf 7986798647) (lf 7010528434717234380808) (lf 7986798647) (lf 7986798647))) (node (node (lf 9731940489) (lf 8412535038512355262492) (lf 118759604551760) (lf 9731940489)) (node (lf 135802102669463) (lf 1053942375476838454) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245001371) (lf 137998776270870) (lf 122610245001371) (lf 122610245001371)) (node (lf 3473693) (lf 7305604284502109274124) (lf 3473693) (lf 3473693))) (node (node (lf 828750302433935496) (lf 12214255668) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 13356277955) (lf 1053962166686400570) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280612) (lf 1103478677137915946) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3342673) (lf 8191246162823429537812) (lf 3342673) (lf 3342673))) (node (node (lf 123708011454609) (lf 128657491050586) (lf 123708011454609) (lf 123708011454609)) (node (lf 48933166948361) (lf 981901273039814740) (lf 48933166948361) (lf 48933166948361)) (node (lf 13355938164155175485482) (lf 134705744511056) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3473791) (lf 882806692369694746) (lf 3473791) (lf 3473791)))) (node (node (node (lf 13221568645) (lf 123159933182042) (lf 972868784883367974) (lf 13221568645)) (node (lf 846773498580074636) (lf 109955995090996) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 117112149942421) (lf 1103469879031496716) (lf 117112149942421) (lf 117112149942421)) (node (lf 1121531563521802424) (lf 7305766411889671651336) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10403111059) (lf 1008911880116764700) (lf 8191246185913173721150) (lf 10403111059)) (node (lf 34638576050203) (lf 8043735279319965663286) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305045) (lf 1103489671180615706) (lf 15101305045) (lf 15101305045)) (node (lf 3457325) (lf 7969759128750899150860) (lf 3457325) (lf 3457325))) (node (node (lf 18143888236565) (lf 119858981978166) (lf 18143888236565) (lf 18143888236565)) (node (lf 11953940565910847266820) (lf 8633977051981774651456) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 61029808365607) (lf 138000521101360) (lf 61029808365607) (lf 61029808365607)) (node (lf 3342685) (lf 738672807629848598) (lf 3342685) (lf 3342685))) (node (node (lf 8338730055520019054755) (lf 123156845461548) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1044953874296258756) (lf 1053962166686400598) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040911055) (lf 6051198663690790535176) (lf 16040911055) (lf 16040911055)) (node (lf 1138746) (lf 747685504442744864) (lf 1138746) (lf 1138746)))) (node (node (node (lf 9731907717) (lf 125354795368476) (lf 1044936280431722544) (lf 9731907717)) (node (lf 11879702701) (lf 109956934729780) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038939215151174) (lf 1130534357749841932) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 210014640521278) (lf 972852292208951304) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 14295408787) (lf 8486457122796149047324) (lf 8781560015069509140550) (lf 14295408787)) (node (lf 516151) (lf 8486529194683838267446) (lf 516151) (lf 516151)) (node (lf 123710025212065) (lf 1130514567882424352) (lf 123710025212065) (lf 123710025212065)) (node (lf 3359035) (lf 8781623033578455236620) (lf 3359035) (lf 3359035))) (node (node (lf 88521223348365) (lf 109964048269376) (lf 88521223348365) (lf 88521223348365)) (node (lf 8412670170696942895236) (lf 8486484164185122619456) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143297191) (lf 138003608961118) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457387) (lf 8191210135125922136086) (lf 3457387) (lf 3457387))) (node (node (lf 161631833481250) (lf 1035922479140782124) (lf 161631833481250) (lf 161631833481250)) (node (lf 14832722117) (lf 1035953273654001764) (lf 14832722117) (lf 14832722117)) (node (lf 2023669) (lf 675614716265152520) (lf 2023669) (lf 2023669)) (node (lf 16644104312) (lf 972865486348484640) (lf 16644104312) (lf 16644104312))))) (node (node (node (node (lf 1204357) (lf 900819990092513334) (lf 891802891542118436) (lf 1204357)) (node (lf 8633859947400709554314) (lf 1008922876306948140) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 22549241928) (lf 1103475376321282056) (lf 22549241928) (lf 22549241928)) (node (lf 2040053) (lf 6125057697579801018376) (lf 2040053) (lf 2040053))) (node (node (lf 11611119757) (lf 954848888547082268) (lf 972885284000301124) (lf 11611119757)) (node (lf 1499191) (lf 126458870415412) (lf 1499191) (lf 1499191)) (node (lf 16711885001) (lf 1103473178237517846) (lf 16711885001) (lf 16711885001)) (node (lf 3326217) (lf 7969660049559096819724) (lf 3326217) (lf 3326217))) (node (node (lf 14563860617) (lf 100067101294636) (lf 14563860617) (lf 14563860617)) (node (lf 106115288670369) (lf 981901273039798330) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007363) (lf 1103475378334548006) (lf 15504007363) (lf 15504007363)) (node (lf 3227975) (lf 6125057704176870785044) (lf 3227975) (lf 3227975))) (node (node (lf 778303) (lf 125358553464916) (lf 778303) (lf 778303)) (node (lf 57729259987013) (lf 1117002666804428872) (lf 57729259987013) (lf 57729259987013)) (node (lf 16712016101) (lf 134703462613062) (lf 16712016101) (lf 16712016101)) (node (lf 3219847) (lf 6125057707475405668378) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409359877) (lf 954873081225707592) (lf 1044936279760633894) (lf 1409359877)) (node (lf 103915728511147) (lf 9150638997438796218412) (lf 103915728511147) (lf 103915728511147)) (node (lf 51132995625029) (lf 1103500665089097736) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781943) (lf 792708306576998408) (lf 16577781943) (lf 16577781943))) (node (node (lf 11879456905) (lf 864776894657544220) (lf 999917876880851032) (lf 11879456905)) (node (lf 135801968320663) (lf 864791189785149494) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029609626) (lf 1130534358420930582) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3309861) (lf 6125039685380314759180) (lf 3309861) (lf 3309861))) (node (node (lf 972878685320429704) (lf 14227767348) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 13624729795) (lf 136354475212858) (lf 13624729795) (lf 13624729795)) (node (lf 128108474425541) (lf 1130512369530224682) (lf 128108474425541) (lf 128108474425541)) (node (lf 3490133) (lf 1044916484390387732) (lf 3490133) (lf 3490133))) (node (node (lf 2885984291) (lf 15705309290) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874249) (lf 1053958868151484500) (lf 57729796874249) (lf 57729796874249)) (node (lf 1126030764498567338) (lf 1103509466953613406) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 774704907143184412) (lf 999900282681540634) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 11074183301) (lf 136354475368568) (lf 855785095679164458) (lf 11074183301)) (node (lf 16040468655) (lf 15032860724) (lf 16040468655) (lf 16040468655)) (node (lf 9003002018649834406036) (lf 1103473177566429196) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 958557) (lf 8560145008904202862600) (lf 958557) (lf 958557))) (node (node (lf 14161240211) (lf 9150449837458353291292) (lf 8191327250706466537534) (lf 14161240211)) (node (lf 1414162721943142426) (lf 8634031089679745056822) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832803997) (lf 1103500666297057306) (lf 14832803997) (lf 14832803997)) (node (lf 3309873) (lf 891813890684928012) (lf 3309873) (lf 3309873))) (node (node (lf 51129237069845) (lf 128655075131446) (lf 51129237069845) (lf 51129237069845)) (node (lf 14295802051) (lf 1008922877649125440) (lf 14295802051) (lf 14295802051)) (node (lf 108203214755541699262988326) (lf 1130534360165761072) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3391845) (lf 747680006884605974) (lf 3391845) (lf 3391845))) (node (node (lf 55528894275589) (lf 7379517379178834346028) (lf 55528894275589) (lf 55528894275589)) (node (lf 1044953874296242312) (lf 136354475212886) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1949928) (lf 666607517010395144) (lf 1949928) (lf 1949928)) (node (lf 13422911560) (lf 891813892027105312) (lf 13422911560) (lf 13422911560)))) (node (node (node (lf 1155211) (lf 774704901304713244) (lf 891809488611885104) (lf 1155211)) (node (lf 11879686289) (lf 116554004594740) (lf 11879686289) (lf 11879686289)) (node (lf 48934106603593) (lf 1130493676355878932) (lf 48934106603593) (lf 48934106603593)) (node (lf 3187075) (lf 8560262102494514708488) (lf 3187075) (lf 3187075))) (node (node (lf 14295408773) (lf 1026906483659030556) (lf 8191327255104513048646) (lf 14295408773)) (node (lf 12886466734) (lf 954868679756480570) (lf 12886466734) (lf 12886466734)) (node (lf 1013431976714764448) (lf 1103509462792863776) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3506491) (lf 6051225691885624573972) (lf 3506491) (lf 3506491))) (node (node (lf 121506572181645) (lf 15033958464) (lf 121506572181645) (lf 121506572181645)) (node (lf 1468220762355195970) (lf 1053965470992777280) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 8781695141208057757862) (lf 138004682702958) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3482023) (lf 7969885235038023893014) (lf 3482023) (lf 3482023))) (node (node (lf 127005875298467) (lf 7822284272944942678060) (lf 127005875298467) (lf 127005875298467)) (node (lf 14765605060) (lf 1117019166458445926) (lf 14765605060) (lf 14765605060)) (node (lf 2056439) (lf 6125012661583527231496) (lf 2056439) (lf 2056439)) (node (lf 94567328596012) (lf 7010510435711887654948) (lf 94567328596012) (lf 94567328596012))))) (node (node (node (node (lf 1204359) (lf 1053942377691824182) (lf 8560262117887677497380) (lf 1204359)) (node (lf 1417261) (lf 9150539918246993887276) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 134702523547656) (lf 6107603027) (lf 6107603027)) (node (lf 991351) (lf 6272640657369000624136) (lf 991351) (lf 991351))) (node (node (lf 1433745) (lf 1035913683047710748) (lf 909835988728627270) (lf 1433745)) (node (lf 11437512784544503578646) (lf 1117021358502264884) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909905947) (lf 134702523662358) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326221) (lf 5682272791614206427148) (lf 3326221) (lf 3326221))) (node (node (lf 14563942549) (lf 116559775957036) (lf 14563942549) (lf 14563942549)) (node (lf 869299194036617376) (lf 1053958868151468090) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1876069) (lf 1103490771497566246) (lf 1876069) (lf 1876069)) (node (lf 3162443) (lf 891813891221798932) (lf 3162443) (lf 3162443))) (node (node (lf 12953329821) (lf 14630469718) (lf 12953329821) (lf 12953329821)) (node (lf 44535120453641) (lf 9150566955237920948296) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117020816129425608) (lf 1103509465343000646) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3441021) (lf 7010501423015074758682) (lf 3441021) (lf 3441021)))) (node (node (node (lf 2483134469) (lf 123158725222472) (lf 7969849215037097885734) (lf 2483134469)) (node (lf 103915728511141) (lf 954863182198259764) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933972254741) (lf 1103509461182251016) (lf 48933972254741) (lf 48933972254741)) (node (lf 1693419988264583272) (lf 891813890416492552) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1543675923) (lf 123155771768860) (lf 1071978769453793374) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 8486367065097252634678) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241869909) (lf 1130494776270176282) (lf 6241869909) (lf 6241869909)) (node (lf 3309863) (lf 7305631306099873546252) (lf 3309863) (lf 3309863))) (node (node (lf 6107389979) (lf 15301640244) (lf 6107389979) (lf 6107389979)) (node (lf 15235375299) (lf 1117019159478976570) (lf 15235375299) (lf 15235375299)) (node (lf 1099005867797004484) (lf 1130534359763107882) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3424599) (lf 828747003898052630) (lf 3424599) (lf 3424599))) (node (node (lf 11476967587) (lf 136354743648356) (lf 11476967587) (lf 11476967587)) (node (lf 110514274869385) (lf 1035951073825439828) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742765) (lf 5682227753418909384712) (lf 7315742765) (lf 7315742765)) (node (lf 123155772399644) (lf 8191210137324945391642) (lf 123155772399644) (lf 123155772399644)))) (node (node (node (lf 1237127) (lf 100066027552796) (lf 1071957877793341482) (lf 1237127)) (node (lf 12819226791) (lf 954868679756480564) (lf 12819226791) (lf 12819226791)) (node (lf 48934106587207) (lf 134702523580428) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056381) (lf 7969876220142187741192) (lf 2056381) (lf 2056381))) (node (node (lf 46731190509587) (lf 1008916278163341340) (lf 8191246189211708604484) (lf 46731190509587)) (node (lf 105565801250972) (lf 1053942375477067830) (lf 105565801250972) (lf 105565801250972)) (node (lf 778331) (lf 1103472079396962336) (lf 778331) (lf 778331)) (node (lf 3424565) (lf 1071957875780075532) (lf 3424565) (lf 3424565))) (node (node (lf 10478164982626875817996) (lf 14227767354) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 15369576645) (lf 9150539929242110165056) (lf 15369576645) (lf 15369576645)) (node (lf 131407277777063) (lf 134703463465030) (lf 131407277777063) (lf 131407277777063)) (node (lf 3539301) (lf 891813891356016662) (lf 3539301) (lf 3539301))) (node (node (lf 125905692565637) (lf 8412535047308448284716) (lf 125905692565637) (lf 125905692565637)) (node (lf 1486246157188948034) (lf 1117019159478976598) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 1900720) (lf 5903633718300100444168) (lf 1900720) (lf 1900720)) (node (lf 14630871130) (lf 855771895499833376) (lf 14630871130) (lf 14630871130)))) (node (node (node (lf 1155085) (lf 7379472334386467536924) (lf 8560262124484747264048) (lf 1155085)) (node (lf 3691421747) (lf 1035944469373550644) (lf 3691421747) (lf 3691421747)) (node (lf 1549287205854937160) (lf 138001058529300) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3293443) (lf 5682263784414951669772) (lf 3293443) (lf 3293443))) (node (node (lf 5838921751) (lf 1008926173768138780) (lf 8560262138778398425162) (lf 5838921751)) (node (lf 35738356162593) (lf 1026926274868150330) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859683) (lf 1130496975964553252) (lf 1859683) (lf 1859683)) (node (lf 3408193) (lf 7010456383720266088468) (lf 3408193) (lf 3408193))) (node (node (lf 8117414157133615939724) (lf 136352327729216) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 113812943986883) (lf 8634112159970596012096) (lf 113812943986883) (lf 113812943986883)) (node (lf 1908841) (lf 134702925742142) (lf 1908841) (lf 1908841)) (node (lf 3473779) (lf 972859988790345750) (lf 3473779) (lf 3473779))) (node (node (lf 1035927981061849222) (lf 8412580083304722071596) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120959836651660) (lf 1130480481410842632) (lf 120959836651660) (lf 120959836651660)) (node (lf 2056419) (lf 7969687068957837836296) (lf 2056419) (lf 2056419)) (node (lf 981879286095626284) (lf 7010555471708161441828) (lf 981879286095626284) (lf 981879286095626284))))) (node (node (node (node (lf 1335435) (lf 15033524282) (lf 7969759143044550311974) (lf 1335435)) (node (lf 59926403964965) (lf 8412697176895033917484) (lf 59926403964965) (lf 59926403964965)) (node (lf 14698586323) (lf 1103489669972656136) (lf 14698586323) (lf 14698586323)) (node (lf 974951) (lf 7305658325498614562824) (lf 974951) (lf 974951))) (node (node (lf 1433735) (lf 7822239228152575868956) (lf 1044943977549987910) (lf 1433735)) (node (lf 105015777091751) (lf 981884780365168694) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765561280206010400794) (lf 1103489670912180246) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3326229) (lf 6272586616372495335436) (lf 3326229) (lf 3326229))) (node (node (lf 12416458889) (lf 125355869110316) (lf 12416458889) (lf 12416458889)) (node (lf 5033730115) (lf 128649974693946) (lf 5033730115) (lf 5033730115)) (node (lf 59930430971941) (lf 1103500667102363686) (lf 59930430971941) (lf 59930430971941)) (node (lf 3178833) (lf 7305793440084505690132) (lf 3178833) (lf 3178833))) (node (node (lf 123708011454621) (lf 15704342614) (lf 123708011454621) (lf 123708011454621)) (node (lf 48933703852101) (lf 1117015866312949832) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030076604459) (lf 138002265931850) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359103) (lf 6494019610548032061466) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4630814725) (lf 15033491542) (lf 7453376409769309945894) (lf 4630814725)) (node (lf 846773498580123812) (lf 1026920777309929524) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 102762974708232082422267924) (lf 1130484879725854732) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 136905775325369) (lf 999900281473581064) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10134659219) (lf 7379562406379015110684) (lf 7969876249829001691198) (lf 10134659219)) (node (lf 136902151184567) (lf 1008916279908171830) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305051) (lf 134702523695130) (lf 15101305051) (lf 15101305051)) (node (lf 3244331) (lf 7010501415318493364236) (lf 3244331) (lf 3244331))) (node (node (lf 119857237680266) (lf 12214288438) (lf 119857237680266) (lf 119857237680266)) (node (lf 55531042021443) (lf 8043681241621995257920) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892455) (lf 1130512369932877872) (lf 1892455) (lf 1892455)) (node (lf 3359067) (lf 7305631311597431685142) (lf 3359067) (lf 3359067))) (node (node (lf 12013854883) (lf 94561892728876) (lf 12013854883) (lf 12013854883)) (node (lf 128107668906181) (lf 8634112170965712289876) (lf 128107668906181) (lf 128107668906181)) (node (lf 201218077835366) (lf 7969624018563054534664) (lf 201218077835366) (lf 201218077835366)) (node (lf 1105972) (lf 738678305187987488) (lf 1105972) (lf 1105972)))) (node (node (node (lf 17716813828) (lf 116558702215196) (lf 8781623050071129653290) (lf 17716813828)) (node (lf 167130062790700) (lf 1026926274868150324) (lf 167130062790700) (lf 167130062790700)) (node (lf 48934106488855) (lf 1103492968776024076) (lf 48934106488855) (lf 48934106488855)) (node (lf 137455329837244) (lf 7969885227341442498568) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 46732801122309) (lf 9150485866255372320796) (lf 1044942872669454404) (lf 46732801122309)) (node (lf 4362592311) (lf 1026943872557416502) (lf 4362592311) (lf 4362592311)) (node (lf 15034212570) (lf 138001058627616) (lf 15034212570) (lf 15034212570)) (node (lf 3359031) (lf 7969885229540465754124) (lf 3359031) (lf 3359031))) (node (node (lf 121506840682651) (lf 15301640250) (lf 121506840682651) (lf 121506840682651)) (node (lf 15369674949) (lf 1053947873035206720) (lf 15369674949) (lf 15369674949)) (node (lf 131407143526567) (lf 16443179088) (lf 131407143526567) (lf 131407143526567)) (node (lf 3539303) (lf 1044936278686892054) (lf 3539303) (lf 3539303))) (node (node (lf 125355399856260) (lf 900814488306401324) (lf 125355399856260) (lf 125355399856260)) (node (lf 15772246211) (lf 1053965472737607770) (lf 15772246211) (lf 15772246211)) (node (lf 811091) (lf 828744803935240200) (lf 811091) (lf 811091)) (node (lf 15301959780) (lf 7969876233336327274528) (lf 15301959780) (lf 15301959780)))) (node (node (node (lf 147337511141389) (lf 1008900885000323100) (lf 104465953325118) (lf 147337511141389)) (node (lf 12282388643) (lf 125351037157428) (lf 12282388643) (lf 12282388643)) (node (lf 136904298930389) (lf 134700107169812) (lf 136904298930389) (lf 136904298930389)) (node (lf 3514795) (lf 6272559594774731063308) (lf 3514795) (lf 3514795))) (node (node (lf 10805764245) (lf 9150566931048665137180) (lf 1044957166320730192) (lf 10805764245)) (node (lf 106115691421881) (lf 954873077803057210) (lf 106115691421881) (lf 106115691421881)) (node (lf 7181492323) (lf 1103489671851704356) (lf 7181492323) (lf 7181492323)) (node (lf 3457347) (lf 6051252713483388846100) (lf 3457347) (lf 3457347))) (node (node (lf 270359) (lf 15034024008) (lf 270359) (lf 270359)) (node (lf 927851487757353094) (lf 8043735289215570313288) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 66527500738633) (lf 1130525565012131902) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375481) (lf 6051252716781923729434) (lf 3375481) (lf 3375481))) (node (node (lf 58827831877675) (lf 7822320301741961707564) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714443) (lf 1103466580228128776) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 7231844327605877866504) (lf 1859763) (lf 1859763)) (node (lf 1053936880133685292) (lf 891813892295540772) (lf 1053936880133685292) (lf 1053936880133685292)))))) (node (node (node (node (node (lf 1161964990027153412) (lf 15033524276) (lf 7969849213937586257956) (lf 1161964990027153412)) (node (lf 129204361732267) (lf 9150485875051465343020) (lf 129204361732267) (lf 129204361732267)) (node (lf 22549241928) (lf 1130493675550572552) (lf 22549241928) (lf 22549241928)) (node (lf 958565) (lf 8191075019440519381000) (lf 958565) (lf 958565))) (node (node (lf 95118293049477) (lf 85765799706652) (lf 891820490707484740) (lf 95118293049477)) (node (lf 1387172460461703188) (lf 1035947767908483124) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 136904298930377) (lf 1103469879702585366) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227913) (lf 7305577262904345001996) (lf 3227913) (lf 3227913))) (node (node (lf 12416458903) (lf 8634103132980131954716) (lf 12416458903) (lf 12416458903)) (node (lf 106115557171377) (lf 1053952271081603130) (lf 106115557171377) (lf 106115557171377)) (node (lf 15369789635) (lf 1103503965503078436) (lf 15369789635) (lf 15369789635)) (node (lf 3342661) (lf 7305631310497920057364) (lf 3342661) (lf 3342661))) (node (node (lf 778267) (lf 14227783764) (lf 778267) (lf 778267)) (node (lf 1646665) (lf 123158724788296) (lf 1646665) (lf 1646665)) (node (lf 16712016103) (lf 1103509465208782916) (lf 16712016103) (lf 16712016103)) (node (lf 3506553) (lf 7305631313796454940698) (lf 3506553) (lf 3506553)))) (node (node (node (lf 7158066364012550996100) (lf 1026926277485690944) (lf 101166210482214) (lf 7158066364012550996100)) (node (lf 11068532859376786292772) (lf 1117015864433901612) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 981901281160872082) (lf 1130514566271811592) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 7986667575) (lf 7305676339897124077576) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805715085) (lf 8486322014807327686684) (lf 122058139484240) (lf 10805715085)) (node (lf 105015642841239) (lf 1116992771199549494) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410684874907) (lf 1103500666028621846) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178789) (lf 693631313797922828) (lf 3178789) (lf 3178789))) (node (node (lf 972865490509791368) (lf 475188) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 13624713411) (lf 125359358771258) (lf 13624713411) (lf 13624713411)) (node (lf 107598678058756990325784612) (lf 1130500274902138922) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3375445) (lf 8560181044298291658772) (lf 3375445) (lf 3375445))) (node (node (lf 1008911880453062800) (lf 136354072559706) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 57729259970569) (lf 123159530094676) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407411765419) (lf 138004682096720) (lf 131407411765419) (lf 131407411765419)) (node (lf 3539327) (lf 891813891624452122) (lf 3539327) (lf 3539327)))) (node (node (node (lf 10000375941) (lf 1053962168901124186) (lf 8191327237512327004198) (lf 10000375941)) (node (lf 11879702699) (lf 116553870164020) (lf 11879702699) (lf 11879702699)) (node (lf 121510599237829) (lf 1130491476795719692) (lf 121510599237829) (lf 121510599237829)) (node (lf 1121530463204868280) (lf 7453340364479616499720) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 12013723795) (lf 8412580074508629049372) (lf 8560181067388035842110) (lf 12013723795)) (node (lf 1414164371814629418) (lf 1008922876978036790) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1843421) (lf 1130512368456482842) (lf 1843421) (lf 1843421)) (node (lf 3178801) (lf 7010555458514021908492) (lf 3178801) (lf 3178801))) (node (node (lf 18143888236557) (lf 15033876534) (lf 18143888236557) (lf 18143888236557)) (node (lf 13490495683) (lf 9150485886046581620800) (lf 13490495683) (lf 13490495683)) (node (lf 61029808136231) (lf 1103503966308384816) (lf 61029808136231) (lf 61029808136231)) (node (lf 3318163) (lf 7969732112650693017622) (lf 3318163) (lf 3318163))) (node (node (lf 1351717) (lf 1026915279751774252) (lf 1351717) (lf 1351717)) (node (lf 972888033719779464) (lf 125359358771286) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040911023) (lf 828743704423596040) (lf 16040911023) (lf 16040911023)) (node (lf 12886007872) (lf 7305676353091263610912) (lf 12886007872) (lf 12886007872)))) (node (node (node (lf 13490004101) (lf 126454307012636) (lf 7969849220534656024624) (lf 13490004101)) (node (lf 12953460911) (lf 981894675969933364) (lf 12953460911) (lf 12953460911)) (node (lf 103367511405016791359471638) (lf 1103464382010146836) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 210014103650366) (lf 999873890375827464) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 117108525670547) (lf 9150539909450900865052) (lf 972886377069412422) (lf 117108525670547)) (node (lf 106115691372719) (lf 8634103147273783115830) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025179297) (lf 134700912476192) (lf 123710025179297) (lf 123710025179297)) (node (lf 3391803) (lf 5682272796012252938260) (lf 3391803) (lf 3391803))) (node (node (lf 103914654638221) (lf 116561118134336) (lf 103914654638221) (lf 103914654638221)) (node (lf 1630279) (lf 8634058116775067467840) (lf 1630279) (lf 1630279)) (node (lf 135805189808295) (lf 134705745166440) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162479) (lf 7305793441184017317910) (lf 3162479) (lf 3162479))) (node (node (lf 161635054706722) (lf 1053936877918699564) (lf 161635054706722) (lf 161635054706722)) (node (lf 13624713357) (lf 1053967672163516516) (lf 13624713357) (lf 13624713357)) (node (lf 2007267) (lf 7969669054559328321544) (lf 2007267) (lf 2007267)) (node (lf 16644137080) (lf 1044923081460154400) (lf 16644137080) (lf 16644137080))))) (node (node (node (node (lf 1335429) (lf 981884783653765174) (lf 7969885242734605287460) (lf 1335429)) (node (lf 1053937981860438154) (lf 8412670155297269645356) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 22549241928) (lf 1130496974085505032) (lf 22549241928) (lf 22549241928)) (node (lf 2007269) (lf 7305649318299359805448) (lf 2007269) (lf 2007269))) (node (node (lf 6346382602072256233604) (lf 85767678754844) (lf 999906881764573252) (lf 6346382602072256233604)) (node (lf 30239992635415) (lf 136354475212852) (lf 30239992635415) (lf 30239992635415)) (node (lf 1117015867454554312) (lf 1130496975025029142) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3178765) (lf 8191020978444014092300) (lf 3178765) (lf 3178765))) (node (node (lf 14564139159) (lf 11543199788) (lf 14564139159) (lf 14564139159)) (node (lf 869299194305118384) (lf 123159530078266) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15504007331) (lf 134702523793446) (lf 15504007331) (lf 15504007331)) (node (lf 3260743) (lf 7305649324896429572116) (lf 3260743) (lf 3260743))) (node (node (lf 1318945) (lf 126458065109076) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 1008926176720928840) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241481) (lf 1103500669249847366) (lf 15638241481) (lf 15638241481)) (node (lf 3375485) (lf 6272631660065350516762) (lf 3375485) (lf 3375485)))) (node (node (node (lf 2483101701) (lf 109960223178824) (lf 1071957877524906022) (lf 2483101701)) (node (lf 97318390292621) (lf 100059450884148) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132995624981) (lf 1130522262853320712) (lf 51132995624981) (lf 51132995624981)) (node (lf 136356019617974) (lf 7969786148149640167432) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 11879587985) (lf 900805692213379100) (lf 1044953873154637912) (lf 11879587985)) (node (lf 7010591510958326464662) (lf 8043645207327418089526) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224362949183415074970) (lf 1103469879971020826) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162407) (lf 6272613637970259607564) (lf 3162407) (lf 3162407))) (node (node (lf 972878685320413320) (lf 704564) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 14161600707) (lf 1053967664244621370) (lf 14161600707) (lf 14161600707)) (node (lf 128108474425509) (lf 134701583564842) (lf 128108474425509) (lf 128108474425509)) (node (lf 3539285) (lf 5903651740395191353366) (lf 3539285) (lf 3539285))) (node (node (lf 2886000675) (lf 16644833400) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745161) (lf 1117009263874195540) (lf 57730333745161) (lf 57730333745161)) (node (lf 1126029114627145898) (lf 1130534363252768862) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 819740903416971292) (lf 1044936278955327514) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 13221666949) (lf 1053968765970890854) (lf 101166478917674) (lf 13221666949)) (node (lf 11745452199) (lf 125351036928052) (lf 11745452199) (lf 11745452199)) (node (lf 9002984002601856041108) (lf 1103475376589717516) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 893021) (lf 8781505937789120135176) (lf 893021) (lf 893021))) (node (node (lf 7748434236364146507923) (lf 7822320292945868685340) (lf 8560262132181328658494) (lf 7748434236364146507923)) (node (lf 12953559213) (lf 9150539923744552026166) (lf 12953559213) (lf 12953559213)) (node (lf 1810589) (lf 1130525562596212762) (lf 1810589) (lf 1810589)) (node (lf 3326257) (lf 101164465651724) (lf 3326257) (lf 3326257))) (node (node (lf 18143888187405) (lf 136351656640566) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369543875) (lf 8412670166292385923136) (lf 15369543875) (lf 15369543875)) (node (lf 128108608643271) (lf 134702926594110) (lf 128108608643271) (lf 128108608643271)) (node (lf 3424613) (lf 765694405394120726) (lf 3424613) (lf 3424613))) (node (node (lf 10773348923200854310916) (lf 7822239236948668891180) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663051) (lf 1035953265466703958) (lf 1663051) (lf 1663051)) (node (lf 15973810352) (lf 7969660047360073564168) (lf 15973810352) (lf 15973810352)) (node (lf 14228185172) (lf 101165807829024) (lf 14228185172) (lf 14228185172)))) (node (node (node (lf 1269899) (lf 6715389547731715719196) (lf 7969885249331675054128) (lf 1269899)) (node (lf 12953460881) (lf 981901273039798324) (lf 12953460881) (lf 12953460881)) (node (lf 66526426882133) (lf 1103473178103300116) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195139) (lf 8781623031379431981064) (lf 3195139) (lf 3195139))) (node (node (lf 117108525670533) (lf 1035913683047989276) (lf 8560262136579375169606) (lf 117108525670533)) (node (lf 105565935550638) (lf 105558888153146) (lf 105565935550638) (lf 105565935550638)) (node (lf 123709958095008) (lf 1130534359092019232) (lf 123709958095008) (lf 123709958095008)) (node (lf 3522875) (lf 6125012668180596998164) (lf 3522875) (lf 3522875))) (node (node (lf 6936696433977169445004) (lf 125357211287616) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1468229558448218178) (lf 1117015865776078912) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 9076843046387410583718) (lf 1103490773108179006) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359091) (lf 8191246163922941165590) (lf 3359091) (lf 3359091))) (node (node (lf 127005875364007) (lf 864785692227010604) (lf 127005875364007) (lf 127005875364007)) (node (lf 120959836651660) (lf 1117021365481701482) (lf 120959836651660) (lf 120959836651660)) (node (lf 2023651) (lf 828747002958528520) (lf 2023651) (lf 2023651)) (node (lf 900814492534374444) (lf 7010528450110397169700) (lf 900814492534374444) (lf 900814492534374444))))) (node (node (node (node (lf 1335431) (lf 1116992772475125814) (lf 8781623046772594769956) (lf 1335431)) (node (lf 26941055131685) (lf 123156845740076) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107619411) (lf 138001058430984) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 828753600028393480) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695889) (lf 1116978477548339228) (lf 108863999836230) (lf 1695889)) (node (lf 11437512780695877238806) (lf 900819985864540214) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909840411) (lf 138001058545686) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195157) (lf 675616915288408076) (lf 3195157) (lf 3195157))) (node (node (lf 12416360585) (lf 11543429164) (lf 12416360585) (lf 12416360585)) (node (lf 869298094524989600) (lf 1117009263874179130) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 57731139264549) (lf 1130512369261789222) (lf 57731139264549) (lf 57731139264549)) (node (lf 3195211) (lf 101165002522644) (lf 3195211) (lf 3195211))) (node (node (lf 15100813469) (lf 1835094) (lf 15100813469) (lf 15100813469)) (node (lf 57730333745223) (lf 1026943873765376072) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925227) (lf 1103512763877933126) (lf 1925227) (lf 1925227)) (node (lf 3473789) (lf 6272640667264605274138) (lf 3473789) (lf 3473789)))) (node (node (node (lf 4630618117) (lf 1117002667811340360) (lf 7305793449980110340134) (lf 4630618117)) (node (lf 97318390243469) (lf 100061329932340) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132995510293) (lf 1130531058946473992) (lf 51132995510293) (lf 51132995510293)) (node (lf 1693419988264583256) (lf 909828288926007304) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1812111379) (lf 1026906483658801180) (lf 1071984267011932264) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 8633941017687197483062) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869853) (lf 765696606900404250) (lf 6241869853) (lf 6241869853)) (node (lf 3326247) (lf 720652911562194956) (lf 3326247) (lf 3326247))) (node (node (lf 120407060603027) (lf 15435874356) (lf 120407060603027) (lf 120407060603027)) (node (lf 8338874188302428700867) (lf 1117021358502264890) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1099005867797004452) (lf 134702523875376) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3490135) (lf 7010456384819777716246) (lf 3490135) (lf 3490135))) (node (node (lf 12013838499) (lf 136354877866086) (lf 12013838499) (lf 12013838499)) (node (lf 128107668906183) (lf 1117015867118256212) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315693613) (lf 5903588682303826657288) (lf 7315693613) (lf 7315693613)) (node (lf 123155772432412) (lf 8781623041275036631066) (lf 123155772432412) (lf 123155772432412)))) (node (node (node (lf 1368199) (lf 10469457948) (lf 7969849217236121141290) (lf 1368199)) (node (lf 16040452263) (lf 105558888153140) (lf 16040452263) (lf 16040452263)) (node (lf 48934106587159) (lf 1130507969470382092) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007261) (lf 8191237149027105013768) (lf 2007261) (lf 2007261))) (node (node (lf 46732801122323) (lf 8412616103305648078876) (lf 8560181070686570725444) (lf 46732801122323)) (node (lf 1564735) (lf 1116992771199778870) (lf 1564735) (lf 1564735)) (node (lf 778327) (lf 1103473178908606496) (lf 778327) (lf 778327)) (node (lf 3473717) (lf 8560145011103226118156) (lf 3473717) (lf 3473717))) (node (node (lf 88521223397525) (lf 704570) (lf 88521223397525) (lf 88521223397525)) (node (lf 13490495621) (lf 981890277923536960) (lf 13490495621) (lf 13490495621)) (node (lf 135805324288199) (lf 138001998348358) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359079) (lf 101165136740374) (lf 3359079) (lf 3359079))) (node (node (lf 94569074278532) (lf 8633895976193365557292) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698537163) (lf 1117021358502264918) (lf 14698537163) (lf 14698537163)) (node (lf 974947) (lf 6051207670890045292552) (lf 974947) (lf 974947)) (node (lf 1835143) (lf 7969849211738563002400) (lf 1835143) (lf 1835143)))) (node (node (node (lf 1206988891270258692) (lf 7822194192156302082076) (lf 8781623053369664536624) (lf 1206988891270258692)) (node (lf 3959857203) (lf 1117009263874179124) (lf 3959857203) (lf 3959857203)) (node (lf 1549304248486510664) (lf 1130507970007253012) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3318163) (lf 5903624713299868942348) (lf 3318163) (lf 3318163))) (node (node (lf 1252047979033059346) (lf 8412697168098940895260) (lf 999917870841004112) (lf 1252047979033059346)) (node (lf 175926223028272) (lf 1035933474257109050) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913040483) (lf 1103478676735262756) (lf 6913040483) (lf 6913040483)) (node (lf 3440961) (lf 7305604288900155785236) (lf 3440961) (lf 3440961))) (node (node (lf 8117414155484147122316) (lf 116561655005256) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 127007083520195) (lf 9150620994035402981440) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500755045) (lf 138001460625470) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506547) (lf 1044917583902015510) (lf 3506547) (lf 3506547))) (node (node (lf 1035927981531652230) (lf 8486367059599694495788) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14765555852) (lf 1103463281693196296) (lf 14765555852) (lf 14765555852)) (node (lf 2056403) (lf 6051252706886319079432) (lf 2056403) (lf 2056403)) (node (lf 123156846141484) (lf 7969786163542802956324) (lf 123156846141484) (lf 123156846141484))))) (node (node (node (node (lf 1597579) (lf 126453166161978) (lf 855785095410728998) (lf 1597579)) (node (lf 59926403964941) (lf 8634058105779951190060) (lf 59926403964941) (lf 59926403964941)) (node (lf 14295916739) (lf 1130511267736879112) (lf 14295916739) (lf 14295916739)) (node (lf 974935) (lf 7453232278088559411208) (lf 974935) (lf 974935))) (node (node (lf 1695879) (lf 819740899860201500) (lf 1071965575314260038) (lf 1695879)) (node (lf 105015777091735) (lf 123157516599350) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610379350171) (lf 1103490770423824406) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162391) (lf 6493947545257412608012) (lf 3162391) (lf 3162391))) (node (node (lf 14563942537) (lf 126455380754476) (lf 14563942537) (lf 14563942537)) (node (lf 5033746499) (lf 136347495612474) (lf 5033746499) (lf 5033746499)) (node (lf 57731139018789) (lf 1130525563401519142) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211601) (lf 882786896194338836) (lf 3211601) (lf 3211601))) (node (node (lf 12953329809) (lf 16643981398) (lf 12953329809) (lf 12953329809)) (node (lf 57729796874309) (lf 9150611991234194735176) (lf 57729796874309) (lf 57729796874309)) (node (lf 13355938164705535475786) (lf 134704670638160) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3383707) (lf 828755800259641370) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9463472261) (lf 15033524310) (lf 891803991053746214) (lf 9463472261)) (node (lf 792728653582860428) (lf 1035927976698888244) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 102762974726246480931749908) (lf 1103464381473275916) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136904835801273) (lf 1044936277747367944) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10403094675) (lf 7822284264148849655836) (lf 8191237178713918963774) (lf 10403094675)) (node (lf 16711622839) (lf 8486403093894271664182) (lf 16711622839) (lf 16711622839)) (node (lf 14832853205) (lf 138001058578458) (lf 14832853205) (lf 14832853205)) (node (lf 3326251) (lf 7969732107153134878732) (lf 3326251) (lf 3326251))) (node (node (lf 981870491076804746) (lf 105565330604086) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 55531042054213) (lf 1008916280579260480) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616135) (lf 1103492971191943216) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391835) (lf 720658409120333846) (lf 3391835) (lf 3391835))) (node (node (lf 15235080355) (lf 864785690750517292) (lf 15235080355) (lf 15235080355)) (node (lf 119310502109321) (lf 9150639019429028773972) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943847) (lf 5534689829625983565832) (lf 16040943847) (lf 16040943847)) (node (lf 1138740) (lf 7969732118148251156512) (lf 1138740) (lf 1138740)))) (node (node (node (lf 145140366778372) (lf 10469687324) (lf 855785096081817648) (lf 145140366778372)) (node (lf 20401496108) (lf 1035933474257109044) (lf 20401496108) (lf 20401496108)) (node (lf 52232641470487) (lf 134699570298892) (lf 52232641470487) (lf 52232641470487)) (node (lf 7449862207) (lf 8191246156226359771144) (lf 7449862207) (lf 7449862207))) (node (node (lf 10182981046450943836164) (lf 954848888681562140) (lf 8191327254005001420868) (lf 10182981046450943836164)) (node (lf 4362592311) (lf 1035951071812173878) (lf 4362592311) (lf 4362592311)) (node (lf 123160269373646) (lf 1103486373048336416) (lf 123160269373646) (lf 123160269373646)) (node (lf 3408183) (lf 972854491232206860) (lf 3408183) (lf 3408183))) (node (node (lf 86322065875085) (lf 15435874362) (lf 86322065875085) (lf 86322065875085)) (node (lf 14295801989) (lf 1116998268757917760) (lf 14295801989) (lf 14295801989)) (node (lf 127008828350631) (lf 16845832272) (lf 127008828350631) (lf 127008828350631)) (node (lf 3228009) (lf 1071957876451164182) (lf 3228009) (lf 3228009))) (node (node (lf 125355869642884) (lf 954857684640153644) (lf 125355869642884) (lf 125355869642884)) (node (lf 15772377291) (lf 1117015867520909402) (lf 15772377291) (lf 15772377291)) (node (lf 811059) (lf 7231799291609604079624) (lf 811059) (lf 811059)) (node (lf 15436144742) (lf 891800692518862880) (lf 15436144742) (lf 15436144742)))) (node (node (node (lf 9731940485) (lf 8412490002516081475612) (lf 972881985465417790) (lf 9731940485)) (node (lf 12282388627) (lf 126450683002932) (lf 12282388627) (lf 12282388627)) (node (lf 15101272277) (lf 1103500665894404116) (lf 15101272277) (lf 15101272277)) (node (lf 3547567) (lf 6493920523659648335884) (lf 3547567) (lf 3547567))) (node (node (lf 10134659209) (lf 1026943870812586012) (lf 8560289168072744091736) (lf 10134659209)) (node (lf 106115691421857) (lf 109956934729786) (lf 106115691421857) (lf 106115691421857)) (node (lf 6913024067) (lf 1103490771363348516) (lf 6913024067) (lf 6913024067)) (node (lf 3178821) (lf 6125039689778361270292) (lf 3178821) (lf 3178821))) (node (node (lf 516129) (lf 125357748158536) (lf 516129) (lf 516129)) (node (lf 8486430125394151096454) (lf 1008922878185996360) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1621353597059760200) (lf 1130534361105285182) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3408249) (lf 6125039693076896153626) (lf 3408249) (lf 3408249))) (node (node (lf 1342104577746755618) (lf 900814489246040108) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 14966972615) (lf 1130488177992351752) (lf 14966972615) (lf 14966972615)) (node (lf 1728691) (lf 7305631303900850290696) (lf 1728691) (lf 1728691)) (node (lf 1116987274916986924) (lf 101166076264484) (lf 1116987274916986924) (lf 1116987274916986924)))))))
set_option maxRecDepth 524288 in
private def p35959 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48e612d85d4a46f100c26f5235814a1c22916c25b0ba209649165233826633663058cd8a45b0bc415d82ec99eb096c2e84ce599ca05f46504cd984ee48b2364c6c9190a05ec6444c5199b205ec0be8cb923ba323a625ccf518963142359c77b0d6533d6110821919e948c63bd8686a45f192c3248c2722c2308a916c28523120b22915c79f0dc948a63058285236218d2364c17d030632c235dc6bb0d92097a625c2171895489e016805ca3e317e42f691f1056a0bc2912c78d0d21488e3258649196a33242a39161198d449e2f18651224e1dba35cc6b9026a080a340c6810cc9488629291e98bc647a43a5521f8092023a90ec1af2426080490dc6b10f1a1aea90cc19d062d48561ff920e9a47088412f470980da00fc04746af81fe05ca336c6550ca600fc020817680c300ac33b806103ce1a0c002866d0e120dba33bc6af0d6a19b433b86830e22348c030470d8ef61c32363d1dd05da0bc4179828d04c21b1c33686af03d6485290bc6b50e8e1c4290ac135196936be6758daf1ac9484e0d781e6a41f192c27152098042084a8f6c2510425477603791dc84bb01dc12e91eb8d221b263c686c88d9b19dc36651e3a3b6333c0c58c84a3b7060c0c38ca89a47000c1b7416580da05948ed4cef8f161a7a641c5890ad1319612a8057053a07c20efc6550c92077c904806d190633bc12a8c65047a06ec1094d0b86020a741754cef9906342c69181ab03be085432a91e319de47f46a6823d04a20bc41768d6d851a0bcc9064d35a3da1aba641d20923c633bc9088cd323d60a340ef82311a6a320c33686af23be348c15481831959320e8f5920903be08dc6a68d6d1872478c67782150bf217b434186c700ba483c12e802d05e6320c176811304aa0ad2908c15923f147ae8f18cef23d60baa907c0fd00ba00b46414d6da3c633bc08e8d6ca41b09748ae81e4a4171e2c357520983be481c632d1fd18c9481e32a864924070904122807104a2480a902c245240706d4109520187f6138a8ffc78b0e1147f612591fb860a0bb20efc1df1ad9473e32a91cea3f3192c8fbc06f027947d6178824b062d47662fc85ed00aa015c15a91d883bf077c8f88c64a3e70c0417651f186060bb20efc1df05d60c0c632d1e319dd077e8f38d3503be092c6a682171a160864632829f195a01240eb80212386060c66951ef8d3e47b63c586828d2f1e3434b51eb860635b28f4c79f0edd479e324867180e219c28a4c073229147963d087618f261d828eec64b23b919c6128820e83bf478c677867119a6060c6568daf1ad907660ec800f03bd36be14f830305d519c68f18cef0c9601bc09e8157028605646418c65006601dc34886710d92478c6778daf05da0bcc182825d1a99478e325817b02fa334c65691e180de47728efc1af03c936be32580990142477c2718daea3bf192c0c58187195a334c8eec0c50281476e023808ea3b3027417851d7812a0bc28eac1b303e1474602991d0a3a7134427751d18caa01ac091811f239f0254056831705d9473630a86632397445431951c980b20c941c051c7802200940eb51c58cc61a063ce86810f1f1e3c32851c38c9647060378140a37f0ffc27151198c2a44628dec5750b9946ee12c82ec8dc718441a984cb089519fe33f86e2a313462437241bd837a06fc30051b98c1a0b04322467d8cfa1e1a8dbc6110cb946d604183f6a36718543325183a3061b928d8c77f0da71e4c369467b8f0219ec37b82f6a35f096c17b51ad8cda46ae38e8408a353188c1b58464a34f183415f8644a34b465417651a38c56183415e8644a30318348c051a1a29e009a8cfc6810de546763108664a3370be414a91998de61b763cf86dca32f133432e5195814213828c9c48d22f946462c985cca31f130c32e518d81d605ca36ac6d505f219ec37b518b8f3a46263cf86d0a30f0a1c8a8c65122a21b5231bc6050c6d4616260865c8ee71dcc2f1472b8f061caa39ec79f0e79460e3cf877ca303161c320517f815e09c28bec60d0b2619028bdc19d09e545e633d86e1052945de23287270e631e7c39846a38d4645d63c186d4a2e709bc13380a2a25b17d42f3912ca2e30b4432e516f84a2082a8b6c24f041945ae265835d07d945a61a180070dfe1e2c335516789820f7c1f645358c1e14d28b2c62105be0a4a8b1c60908da104c21c516180e60fe419683e2a2bf457c73283931cb9457e8ab8e69072e396a8aec6af0f161b1a8adc3ff09b54566167865ca2af0ea41c88e6086fb01641be46a18ed21a822abc54f0aae18028aac09b013e009a8a9c6510e9e45463c18794a29f06dc0dc8600a29b01641fc837ca29701cc3248c3322930fec1f1514780b219043148384a28b17342ea824d2287100c05151418186109a89fc4c707e544f626383f68c8f1834323513b80a602b4035513980a60f040355137880e1c243c5871ca26b194417b87910f261bd2899c4cf22630b4c32e512f8bee17a4896c2d12257133c32e51298932194439e91278f3e1e3a892c253041d448e0dd820aa243181431a8525223f1dfc3a6c7930e9944762fb85e92237131c32e51198c6a445e33191158efa444e3cf879c8277033409d51118c0a186c31b510f883e1084013510d84f60b64163510b8376093c0fc5109882e1262883cb5908e22cfa882cad108e22af2319c6050c65) (ReplayFast.packedGroup 6 0xfec6658d9d0282167401082131a61310e6a28da300c31ae40308c9b0142026c35c813d1b3248541fd8d1b0b3a362a030cd4500c20284324809b0c960504010821323ba1ae409e91db07f606246568ca10b3a323a030c6b9027a334c03092891885018635c8cd3072a04f465a854700c2310e66483fb199d018635c929100c2310a667c65f199d351635c86550ca6192c1268d1f198635dc03791f90282005405f8d570d72325c661923d07fa100c2008d731afa35c418f8d44a3b71ae464d4daf80de47e40a08015017e355e6ab80a29a3f347c6c9c6b9241e326a6abc0a9015e05e26a2c39508c6017c1b68d2da3fe1a0a68bc6b90c9619246618d2900de345a68fc6b90806326a68dc6b90c9619246638d2d1a2f48240a04c9b8312063465491dd199d1ae664d86b90ba132968b085728d73476c35c825905e2345c68d82a90306329268bcd171a3e476c69ec25905e20a3417682f322b9347e8ed82591a2e1ae4178828d05da0bcc3248d3100e2498c8f38213241a346a68bc6b91936351235ccc9b0ba21ae464d8d1f04b20bc468b8d33053a34f268bcc9b1a2e100c20081871b25347e3258d57080636ba35ccc9b0ba2347c1ca8c9b0d72192c32485b923b60b5c12c85c90baa16242c085870aea2e445ca86072231476e68f864b1aad34ce32492c09a3f326c2e88d1f0142100c6d78d5b23b5347e64d85d10142326c20181871b5e347c6a482ed05e20bcc14692bb22ba34ca95dc0a101361924109820f241b06a410a920c9aaf138c6d74cdd80da01cc1f94c9b99ba092464d82d723fa4aea69ec4011aad326e66e81850306326c6a880570542497c01080fa9a27181488c4cdd9a26092c176830123fa05ec66e4d139a2606146bb4d13830a344c6d7864b09c61ae41ff840307f635c46bf8d730a8e0c7c69e92b2a58f1c2c38bc78d0e2d4af6038824701454a9613680a29b5f06140c38d7c9a7b1c2c3c6871707a1345e324825905da0bc42e482f3051a175429e85750aa634f49528d168d7336bc32586b909c54aee098817b0d9233846adc2a905e1342e05492c49907192c3248c4780e60f8a35ccdaf0806174405081851b5e0ffc95e8daf0806174405081850d7235dc17683011abd1ae66d784030ba206146d783fb25761ae46b98d0b1ab51ae609a92bb030a36bc2018d7f188e0e541ff80a1013e167464181f3035246b435c4c838c920e5458385f50bda320a95dc1851b5e311c1fd80a1026a4aec6b982ed0602356a95dcdaf080617b41ff85f50ae606146bf80a10c92167459985472575311e6d784030ba206146d783fb258e311c9488d2923fa3142623c18518ae47f40bd8c46a58f194c03a83f2a58b015c12480a2a583095c96052c38742101a6ccc3ff08063662960c5c90aaa17526d3c4031b4d4afe20184e29b5f061c0c28d7d23b605ec6d75291848e4a4295ecd7105da0c046ab52bb9a260bb41808d109aff077c6bf52b9805601ea95bc2b9020e0ac295ac2490ba14ace18f91df872a0dba8aed15d23bd4ac632983f2a55f085c26a4da39b4e197c6d152ad8b020772955c13d1992334a954d13706dd4a9e91887209a970eb42064d3d9a96154c69e52a583d645768ae8260a54709ac8f347718f261dc42f152a185b624f294fc2df15354a7613583128d9748c4365529b805e017294cc24b05e14a5e12685c88e071dec381529583b20774949c1b504811c4e3788712a52301b4324822f041d4a3e0248231251b06d40eb528b849a1732944c07124c54a1e93282faa50b02a4138528384ae173a940c26b048131960d98c64a4ff01dc02f927da4621a4a93dc2c503fd475602b91d4a4f3092c1765277811a090a928c60524a149d62e285cca4e7470c05f8178a4e30b6c17b526f848e084a931c64924c549b60c5818923660b24935c7a10dcf1e4c37346958e4a1bc434a5269815208dc138521f80da02a411b921ea4cf068c27952658f021bda931c1bb049e084a930c7470ce9497e12481f0a4bb18d492dc6510efe1e4c3c85259801a00fc0bc813e8cfb19f439651d58492475292bc19709e54956178924d84964932929c30105d5494630a8634a49f47f48e192110042003490381d6a49b09642e8524b8f421cfe3c9873ea45b096c2ba919f8b72173a642c4d31af904f6324922d12c204f44b982db031e0be48cf86f4827b48b4642813d19860c0c65f413da45a192c32487e3032a04f2642cc8501e619244b085f90bda0b5c171894d05760aca3c0c7830f01325e66191dd193532169168c97020e192491687e30c96321409e8649032e26b2916c64912c2195491682d705b60b8c4b9894d05760c4264bcc972493477465f522d8c92258432589a5133a187c26986650f421e4c373922c8e531e4c394519f8f261b9c8cf52478c1609dc143519f8c9248b44b046e585ee467c372524584ee0a12921c06f0c920844920c021238548fe2bb9120a47b01bc325802b005a315c63b80bf02be04fa91dc27b05c60b220b2c0a702c948b6164827712711e763cf879d2365473e302827705921b943cf877d0c69332665c859d1991135626a8cf48d8f02ac8e744d58bda17e412c82f1245a48ec15a91dd0c961924487891909aa172429e86c689ab100c09a84d5199d48ee12c82f1245a476432482a9247617240f984030042470c8f1523b8aaa)) (q (ReplayFast.packedGroup 6 0xbe23cbc4c7034d0cae19583290c011e5636e86d086eb085c0d683748f271aac35e425d806a088412e47918d0a489403c478d899e0ade0b3865c855f0abc2f982b68f17485c1b747838c36473a3bdc18324d91dde30691468ee715d48af476da20e2dba3b5c05318950f8e02c83e28ed30eac8ab47678c96452a293c6070a4d14a630385288513182c14442878c160a1a145c60b051510f6304843c88831824220443f8c1210fa21dc60908750a1630582848c6b181431a46398c0a18e221cc609087114ae303852a8a47181c29145258c0e14923b2c7830ee51cd63c187348dc31e0c370474f8f061d3a3afc7930eed1b063c986c08ce71dec33947498ef61d7a355c77b0d551a663bd86988cd71e2c33547158f161d9a37dc78b0e291be637d86f88ddf1bec37746db8df61b6a3a1c7490e851cde3a487368e5b1d2439643238eda0c8a3adc76d0ec91d5e3b6875a8ea31db43a846798f3e19e2378c79f0ead12ee37884ba8e4b1bc439247078de21c1a3a3c7470ed51ab63a386ac8e771da439d466f8f1a19ba380c78d0e011aa63c686a88ca31e6c32847798f3219423bbc7910ca11dd63cb86508edf1e5432845e38ef2178a3a2c7770bc51bf63ba85e28cf31dbc2f144bb8e8a12ea191c6fd0645001e33c80068ceb19d400346738ce6001a337c66f000d19ae33580069993015c92f4cc78c164912661c07122d932fe038916e8a6f183c29b41f180ae07c22d5c6490b5507e602b81f883eb015c0fa41f380ae07ca0fbc05703ed084e0388212841701c4105420d80e20832107c071041d32ee0389122842301c410846418c1a1902226c611089912ae32584aa8b5f19242d744ad8c9612b2257c64b095d12a632584a886ff01641bf40fb80aa03ea047c06d011d14ee307853a8a73183c29c44538c22114a227c611089d112e308844a88a3184422845ad8c9216b22d8c6490b6116a632485a880d7014c03546438c1a190a322c60d0c8904ee037813a827301bc09c413f80de04fa258c64b09610e0602c8380870701641c14337879e0cda65cc071197d32d6030922e992f18a48c04c77865a453261cc043227530de02b910a9867018461c4c2f80c230ca615c061185d309e0308c2a984701846134c1f80c2308a60dc061183d304e0308c12981f01846074c0b80c2302a603c061180d300e0308c0297f701845fd4bf580c22fd25ffc06117fd1c760308c1a8d93018461b46878ef61a1c91346c58a22009a35dc76d0d8905c6167823c82df05c432d816e8d5f1c74205438580b20e121bac6bb04010cde0a085f90bda0cdc8ee8c76866f0cdc94c8140866f050412582ed25463224364865307e602b40a085ed0bf20ad48ec91fd0caa194c3578141049602b403680a3007e17e42fa85f7046e01ac0e280f9004e0dd41a383368e371bc438d4c89982e1b260a0824b23e505063648cbb1912305c3648cb900a632248ee806f0caa194c32591f9028202fc0bc8129014a32d235ac00724c21ad2644c6c900c2322408e8c1b23ba01846614c898d9204c464b86c9031247740bf8c88998706245fd4c97992e05f4670469fa35a1a7a65fc64924dd32ee90892b0982f018460b4cb9808201bc32a86530c96496265ac06b077e0fb2658c1b303b932b60d981da9953025c27146c999521b2465f8061023a2ffa654c6c9196205fc6614c8f80e24492364c1850d9206146474c9b84a61722649c053008601aa647c17b19c1315e03886550c9248141074c5196c20b6c5904c4b8b1201aa384c10b05711abe35787089887071401346c980c2306c08e8d508d734a8449f4691891213ca1f1c3bb00d5077e44c82df1159018603083e304aa0bc415481df0d2247f43648ca907f6323a348c1df195a0f8a0efc06107c60954178829d05da4a2432a869103be0c5c90892070d7213549278c4a8d730f8c03081df0ba21a44037825500ae47e4176865505e20a7418b81990146100c1548c93031635220efc69100c20f8c12a82f105524a248fe8c8f18a232a420181de8d2301841f1825505e20aa494486c923c6310c8fe869087c701843258649193601cc35c91dd0282008c1f180a107f647c465446b9993601cc62b80610d72192c3248cb51976331c65c825105da0bc410982f3051a009495d83e2998f315c35c8cbb196a19243258c9b22c2331c1e780611992077c91192130cee0e546654cc99a7a018264dc0610c961924664806f028200848f6864b199201bc0a0800d0042477462b80610d7204f466781df19363144908920709aa075c625469b8ed21a6a628c6b9027a31442ce8ce4999f01848ee864b04b247c495f8ca9a3ba32a40be818b19d532a664481811951332662b80610d72192465a8cbb199201c48f382510426085417682f1035235b2664c6b900c2310c69e8cb898ef49e494c83010569315e03086b90bf217b412582ed05e20c0492482b48d23100c69940618d72018464b8cc30c9601bc0a080bf18ee47e40a1923d244e1a143c6869102fa3384908807918ad32b62e883fd1a65328610a825e99373504693859d1a99018668f85d10d7204f432586491a8a01846618c971afe01bc0a08023193616746b983e307f6062c6be4c9b80c2345c1238d2880c301846c94c8f8caa194c3258dae98871ae4955406180c2310c050809b0d7204f432586491b4e) (q (ReplayFast.packedGroup 6 0x2c03881d710223d041628fb91b5e3c0475e5393a2a2331a7a0c215001600740eb80711e823c047fac60f0cb90c1e7988fef060d3ee60fe884a9d771dfc3698cc69d3b3a7c0eb8f8e860f4e4c036807100de0c1c75d8fb91d3a3a7e036806f0436085c74f4fb985fa1eac0998fb91fea3aba75dc2fd060e1eac10a800b003a075c7c781331d763ee47fac2c51d653af675e82191fe93ee69cb8f8d0fa93c063df81cb0fb932de0fe8cb69de313e42924eaf80e23bc4757814702963c02757cef100da01c473e81451d5d3aee03680711d76051c7dc539380e601bc32e85e9272612bc3d587d500da01bc0998c4118d2053c6574fef813201cc1788140908f211c3dc4fe9899206740ba4f419fde3d041488fe8a73b07f42d0539b882a10ea7c6c07300de12fc7c64f31899e3cc29ccc43b1f3b0a1c7c8c6db0e5d3a7674e82211f393e3e036807100de3a647c782191f213e3620e84ae9e630b44036806f032a05d2797c00b003a075a773cf8d05223cc26abcd5705223b9c797814f1d294e1600d80faa70713448ce4d5780da01bc7bf8eef029e3a6a65bc07100de0b3465b8d569f031d6c3754ef180da01c40378e9d1f02053c77852818486002c00e81dca2f301b40389280908f04cc4234ef5a7063e8a759c06d00de3acc77a4f058c364e62759d3851e0a052c7594f85a2f21e8a77acef51f094e1e36d9386a7330a5431b867f0f114e5e00d800b01e14e5613b9186a727006c005861101e14e46015805f24fb49f495c538f832a0c428cdc61b04f60b648cd4ea7829e0514753538d8eca1e8a977d2ef0edd4e2e3bc8438a713196c18b53878f1218d277acef5029e3a8a9c2c145028e3a0a75cc14b1d714e0e76581471f954e0612781bb03e54dfe1d3851f12fd4df61249378a6f707040e18600a6f306cc0f95377835619aa9bac0af061a09c29b9c31f0a8e0dca9b8c59704194dbe30e8662a6db02bc051536b88020e0a9b4c247045606d410553679da600cc78d479d8f3a1df29b2d11f0c694d8e27c8528a497492c24d53618e36001a9afc0a71d154d762ce8374a6b716741e9535984960ba29abc24b04e134f601d8d3ca6ab01c412880a2a6a709540f853518cde1a129a7c0510a6607729a6c051004d4d2e13482cf010a09029a4c53f06dd4d1e050809703e6003c0355345818a03ea995c3f926554d0e12882e8a68345d437b533f85c6444488a8664a67b133c0468178a677444c330533983461314279533789ee14923a5c6f10e95488627b9220a66b131422553338c56163432153318bf614d2997c41d0dc54cb620e844aa6570cb41bf5329889617dc32e53278e9e1d8a992c60d22614c8e2fa865ca64319042f78536a63f09d436d82848ef31cb43bc531d831e13b298dc4bf083a113298cc6050ebd4c5e20e8450a62b192432e53138b1e14d2988c08d07ed4c1e26086150a0a0f7c25493070b514c3e20e930d86ba1142985c0af2613451427553078b721344330530584ea0b7c14a53038efe4bb2980c35d0a714bfe05f8138a5fb1ba48ba9246a5f711bc3c3843aa5f314142d452f7833a0c4297ac4c107be12a2979c509004d4bc62dc85cc8f0f1cb43c386368e831d04977c72b08754bb630a8636a5d71dfc31b52e98672148a973c0ef08a14b962848507004d4b8e20e84a8a54b099495252c9896a4b22970d26505f1066e0cd80a2a5bf11fc27552dd831e13ba96dc0eb08994b6623792cca5af046c0b952d58a0a14da92dd25b0c654b4e13585d0a5a309dc16652cf890245f2966d25b0c6d4b2e27c85a2a593105424e52c184a20bc295dc06d014e028a958c00d03ad4aae26084aea54f0c941d8837ca5471d5c37e52a1988e0c9c89e4f3b809a077279bcf3703064a8279bcf3b1e6e062c7da4f3b831206140c68f3aa543061c0c28f64a5230c7c1cd925ea5130ffc09d84a30336136a93cc14f00ed49be30781dca4db142c2d45263899205e2930c031071e497e1b78d2d9a5a017a92cc0c5027104ee251813aa49f14fc2de5249891213c2922c0ad2273011489c523d817e055c09c522f806e01ea911c13923ee033425452178d06017a35ac6b503cd4856017805e8d8b144c362455b8ab61584300433186620cbc3005211898e0fb2907c39b0a86017c69a81e6a41b0c2c32e5209847205ac91a5205849602bc1828270a3e706ac94d8d3503c947c68a88288a3db0c1c32e51dd80560e843c851db875647666a2805ea39f141429a51ad849a09c28c0c3c3025145be02a80a28f231e4402f516d89ee14a28afc2392235455e11c865c8f2706b41008793039d453618d836ca2971704051514785a6090a8a1c0bd01f544ee29e837ea24b0ffc1c2512384b2450a885c3ff070536be28285ae8d331a643494da7864a368e1ff837c9b3b1a4c03c4d99805601726c9c277058d362e392840e9afb132c2264d77804a07726b9c553070935c604a82ec9adb08ec32e4d57a4561e3a6a8c32506f9353614682c29a93018c6a2d2a7081d3506306865c9a7b10d406f4d33864a0e12698c4cb0cb934a62008d27864a0dfa68fc31b06dd346e20080a28373075c0dc85ae9a2f1acc3904ceb864a0ecc1b24ce58092029c11d8ce182ce023a669c25905dd333e1aa912d0a69332e29983648e6f1cdc3a24c4b8756103a3cfc32506c91e6e32887998df2) (ReplayFast.packedGroup 6 0xd92a07d40f1b86014ca0d941d823638f2a0dcdc30fae503c02984e7023637ec029805502fa3772957d2af181d505619b8c22a73712d49cd540f8fae370c02a940f09ce505408d9417283305f47ab541780b201541ca817d1ea9505602c811b28273f3c1ca8fcca8233f641ca8fdaa81f0164a07811b2135503e1ca811b214d503671983891c71502e1ca90d8a8133974a03d0d30742439a3fbc2d30fed50162ed8286a8071dfc9e5c6d31dad410602c805720824f2c81f5401a01e0eac8064f2b9e560eac1d690ee9e57439c1d790ea9b871f5c6e1805900a6372c79083ab1e463c9402a8ee909ce05f47834dc38fae370c1cc839500aa3cac7758f2909ce05f478453ff8cf21df26e1c0531b8e4ffc6e181211b9f373c1c88dcca7ff014c02a817d1b7d4ff633e8632a7f70e3472953f989f216cc29253f78a0614da9fac4f70a454f160f3828d278915c6369828a8adb15c42f7856ca7e7425c9d6c38f2115332e00c800919953e1e29993ac8d33053c34c4ea59d4a3e1c0a58eb49d4b053c0a28ea4a7e33fa431c53ef87d6455a9f6c6150cc14fae1ef85a8a7d308e413853e785b646ca9f2c31f07a14f8e00a91c09b831dfc6dbc6d305091fce3f986389b6b36d46e18db1028e37026dacdb51b6e052c6f54db5829e05146da53e1839616dc295469980f21a6406f53dfa7a638d292fc0050002497a6f4c05900aa014c6f483931bc14f7602c80531c120e4c6ff53db84e217528d4c41323514f66167826b062d4f5602c93d527af0e541d08f1ca7ab01640298dc99b960e246e453d3872a0e8484353d18c560af43214e71872a0e4c73853cf882610e2930c31b24c14f362c983caa797016402b805307220eac70e53c99e020a129e3c6cb04bd4f1602c80551eea439c14885472192334c87d53c385ae0ae29e0c2d127794efe22e87d0a77b192c8c253bb85be46749dcc2f7276f1be43d353b585a60234122533d85a64cf29d9c36b0fa14ec67c89246a75f140c2b753ad8012005c0ee47378c461cdc8d446778cee079a9d5c5fb0bfe07129d4c4c302f14e9e18d838b06d94e960d581e6a7470f441a187030e314e86200837e9f8b3f0c1ca8fc49ab709546ad539f812e02542e444a3894647029ccc1bd03e14e5e0538159011d4e4e19a8600a607057c97f5179814a01aa88cc19b1e61414e3ba875b0b3d402e1e7859e9fdf015402981a3024d3fa63bf874d0a453ee624086e29f433c041434f9f8bbe0a227cbc33f1f2b13e42914f938bb2176c9cc4f31899213ba218c5dd086214a2781c3df07e91eb628187ac86b70b4c046824086970d2c1ad80269d5f0b7c17c4e9588fe4c6a65bc60b2725211680c90250b3a40ba40ecee7037306e440a881c907f414c769821920c9204629983f0901f01cc0388eae837320540dc47eb89960fca3d6c5850a6906e63d6884d037220fa26dc07300de130c25643ef8c52190a0dcc1b9060e026c04c83ef09b60bc43f582e321011fae26988448f5f00740f843ef860e3e3425886430c8a1304039806d0f5e0ef41f747af80e601b400f800b0b1a0d941fa44b1813601cc03785f109c212c20dcc8110f5a205c183880f1d3e1ebc09981b90fd5203e183807300de203c25e84af0be2212624586448f5b1eb44088815898e33720dcc07300da002c038806f1f3e3a840fe821b102a06e47c947ada70a0c1c3d68f3110923e3465b8f031d2a2112781c605013201b4038801d00de12dc099827b1f3e3a8479a821f0ca21bbc164829103e23e6265bce950f6d212e0d18316909333743d68f31098e12cc13d861b0c0a01cc03887b7107613044228415026632dc4258daf0b5e212427a85b7224d32de13d85b5196d1d163a28ef38e5a10e275ec4cf07e53abe2f785ae8ff316e433147f18ebe4c0a3f6c5bf0b9d1fa63af877f0c711eb618387ed0fe23abc3d6806d0036002c03787f90fd203c406d81a30feb3c0c77981471d011fb6183809900da00740378f8d0fea07c426587ed0fd64e1404c806f02663cd47cc829105e23e8a3f9c77f0da6491a3f6c7ad05a23af2183c2c10fce0c1c3f68ee70fd63abc66e827b0c361fcc26587f08fe71eb47ca846f0fe53e563f480db1f1f0a1c36d87890c6d3abe74f87f89aaf3abc75982c51aad3d0623d844a9e671494780c7510dad1fb618387ed1dcf0b3c8bc4ed784ea0a1a183c3070f893b1e036806f099a3af607581769d3f0b44036806f1fd13a7625e865c9d2b131466e47d9a2ea331a3dccefd028e39e2183d3851e620c1c3dc87ab0fb23a7c75747d98f560c0c79981330faa12f43ec48478c0a0b8c88c47b9860e4e1416087e71e62026400e81f1042a01cc036800b00e207f474e830126ea1ee46d785ad03b6172c2df8847058a3a54751c7dd0aee1f8274aced70436402a423c215003a002c0ed809903e201b403787c3108e086c7738f94908f3a5474d82911d451ee640a87b9108e355c74fc4cb272d355e036806f1aae3aca74ec3070cb6026474e82f10625211e26088469d3b0854036800b003a0c0c74e82c51d8e075c75e4e9d842a002c00e8e9c860f4e147f7800b003a0c1c18683031e023ccc74f8f8f24de3d02799c099003a07c4038806f1e663e5c7d082910f853c060d18f009d8f086c10b8ec69e830c2432e4f0186120c0c1868099003a07c410a807300da)))) (q (q (ReplayFast.packedGroup 6 0x6ac35a43738cf618e204fc387016a027c04e80531c024f7418f8ccb1bee00e40d580070e261c6c9b9837307a6382c29e85970b91381e090805302fa380a6f5c6ad0f82111c090805302fa062c0c18e071bd612949f14f55894a04fa79ec1d70a713c8e306848e9db71f0422386ad024205f4a0b4eb586020bba3e0c687088e1f043564ea98d1201723e0cea905761f0407a87d09d530e6c1ca81211d5205f47f34ea9872a0e3c0908ea91f0e05f47ed4ea980b2015c754817d1f893aa61ca81891d52512c146817d23e63ef2754c39502fa3f526fac4270c011ab641e868701a2015c3568399071e0e543eb9425208a43647f792270d06482c7c3901123e606ac9e24ddd829e051475446ad8d0e4efc3564d9d8dee32fe3c092508d5b20f4068805500a61ab409347a9898e13ca356c0530d5a131c0c18df528821ea2356c44700a632fc04981a70d5a30b461581831bea057432e4cbf80a60c0c0c48e4a8f53014c791479798561972356c05302b6060c6fa444780a6111c02a8ddd031651242238053284638f427387d68cdf1ab40e744478d0e0e6c1ca8059088e4fcc854929b1f0e3ffa223c68707360e5485486850f2e111c41e8687072a4894016801507ce3b3c03c8143029604e47d44447907a1a1c1ca80551eae02d402b902728461a1434b8683005a0e1c850831f26ee19bc7ff904f199610a422380df028650fc1f947978d0e0e3c1ca908a8d0f1e5c02a80591eaa1a1c3d487d709ce062c84d47a9907a01543cb805301a204aa3cbc687287a20f402c87971d6a1ea483783ab20d91ea675a83870f52506c343883d287a00b402c8053183e024c00c80091e7a02d465f8d9d2082489c342868b0d2e1aa43668f87280206ac1f58edb06ca14540e78215056e023a76dc093001210a406f81431f85367602c8f2a997f0164795802d00b2489c34292251f0e32fc76d83ab1db932fe02c801700f650d410a82191b3a32fc7f84f3d80b201547b683ab1ed53ad6090868680ef088403b4d9d80b201547a1818920091ea6343943d00b204843d447cf867e11b48694797870e01646ce87968f7b1ef41d083a721d51ef686883ad21ad1ea6a0383ab074a43423cbceb5061a01640298c1f01a2027c04e809300321e5c79e865d0b964dd41f982d3045a069c09087bd0f52036c3e78e95089a311c2fd85aa9e7b016479e4eb5861a1e5c75a4f3d82423caa3cbc093099e1e5a75ac05900a6307c1c391571b3b506ca154687a87a20f402c94551f9a3cf47e4868700b2338c0298c1f22ae0fac7ec468780b200b475a8fc70d0e36727eccfd907423f7a7e3c059002a050c7f14f3d907a0164a2a943d002a3cf40a18fc71fc704e47524fc7907a50f4a2a8f3d0286489c34586cd012600247e1cca1011d3cf602c80551e7a02d491386850d521a5c01680df08523f7c02b80591f860e1c04e80190012005c1d083ad28223f8c66583651f7614540d581cf042a085c1058fc6a8ab20f4a1e805900aa05f47b59439a44e50e4346545389921972a28c3eb0cb9513e26083f2a89b0b6ca14544b813a0ba2a24c83d01a201540298124a88f00540b181388e6f104c39b5445813a024c8f68270a887053c03c543f81260024118808e8cdf06bc337543d80a6016402a8de11c6a1f5ca1e84c709e650fca2181891c89510e184809d05d9510600a815b027150fe02980591842307c88d543d80a6016471a812100a601646ff805502fa378234cc0330d31503629a8f1d8bf611426dfc35d1dd520f66df883d00b2014c78e940d1c693c7641e8dbf1e39505e02c80531bfb37f470183891bfd3c76a0b8f1ca87701540298ddf27f70e246f253d587264fea78ec05327aa37326e7c4cf08a136fe78e83a11b7e373c02c909702363c82a1ac22100f53c7602c883d1b7e421c6e7811b1e393bae28185349b7f0e5441e805927e6373c41e838f072a046c78f483d907a373c08d8dbe9b871be417b4dbf9b7e370c02a818b1dd5455e04e809323da455c1384ee9824205e26dfcee9072a370c0298055031636fa774cdc3286a016402a818b1dd150e6392840aa86f06ac0f25435907a505e08d8dcea12b07f48864f158cfa18e26e3c6db0515210e6e38f15072a3c5a41ecdc300aa20f40c58f56907b370c84a884300a6373c26883951b8e0454277805300aa20f46ee50959b9e016478a9097022a014c02c8e35282e3f32421cdc300b2131c26083e527c650dca1a909510863e9aa1bc05309824f8c1f284c71c6e37bc421c497108550d60048dcf088e133c00a839501e23c5aa19c6190c6d373e6e184d12846373c3eb811309e150c631a8f29a3620a1a791cc2b185a19726e7c0591b9e3ca479183ab1e413ca61cc83951e51373e02c80531b9e372aa11c059284650c41cc8395214950c684c83ab212d509602c8053281e1dcca1283911cd150bea1790d3075e435aa17c3a5074e43baa16c38f07360e64870542b9b1a509e1d08d80a81f0e64a07483d88c620f2a12c05900a61dcc736540f872a0e6c87c4dc38fae131ca15942707320e546e187d7281e509485254279b861f5ca07942b00b250b41d59427212d50b602c9427213150aea0787d71b86509ca1154298f3a4942a13c4c7284b044c279542380b2014c71a8e3b072238e2a10c2e91c89507e9c38ed6a837006400486110c1e) (q (ReplayFast.packedGroup 6 0x447c31c54af8a06160429b54ad8aee18d2822d045087d52ae30592cc8ef31de422054a9926e24e42dd936ea94f0ff42e447998f321e9aa52c5b30ebd528e23788ea9067006441954a1a2a61492a4fc2751b81527609082b4a0a713e42d99052a937025c6235499a48e0a1c13a8aa0a92f15ec4d854958266235aa49c7690c6d52460738026a91f46c431c548d8c3e134c340548b810a02c2a44c23107ed521e0118c46a5cf132c1af92e6a90b0b3c6a04a918c0a181c548548388e22f2aa40c2d926e520de00c8836a8ff0064412547d85be4dcaa3dc35f07ed51e609892d0a8ef133ca33547580424702a39c0d1050d51c61aa8fc8a8df096c17d5287a50e18daa36c46f178d4b2e2d992caa8d7188416f8662a8d303440988176a8cf065c277409f89fa185c04f5465a312364a9cac60b27294c462639310a8c70b6c9289183a306364aa30d24728bf46c4928545987fa094ca2c545d838606d429b545b859e09ac15d830ea8b3084c0128c46997f32fc3d14b8b88de11cc5c55457a316198a3d6c3550f59515619c8534a8a3031409f544b8c6e413e3bf86d30e52413aa24cf910875511e6e086389ee71b5476b47638c2a3dcc3b154058ebe1dbc3bf9175280a18d2a1fc5830a0650fa775c5831dd551163bc843ea88718fc6fd543f8c5215a23b4c5710efd128e2518768a87b134c5e4543b89a6420297dc41325f550d62d98b68a85f00440ee542d8bca1972a12c3fd0ba1381e703812ca8474b448c48cc6a8371e7431b541786d61522a07c58d0a6d169627e85bb0b49501e16d8b30a8070cfc8b154018b26175297dc0db25f54ffe1aa8538a5f7186497d53f380a20fda9f1c35707ed4f7636d8286a7ab11bc79453c5a8064442794c27501b63ca488853bf8c2a187c54053b38eb61e943315373a5c244429b8c36126c7075429c533f8b1e0d541e45311834613ba93fc6050c1229da93cc36107ed497e3af92278efe49428f7c2db19b11a8e351828aa39711047c8828a905b006441651798376093c1095157817e03c28a1c2c3025144c62dd8b28a09f10ec822c5e1050d410612985d0a00b0b0c6b04ff18c424cfa070c03b01c1111e2bb84469e5702bc79544678c32119a6edc06d1bb53fbe01a94349fd30e6c9ea4fe7a85a50ba7cbc5b31f2d3c0e2608f029fc7092c9b64fdb806649e27ecc02b24fd3d062628f409fab00cca214fc9899e4c427e3c5b326c51d9e16f919c87c702b41f146ab80c21d9a2a8c5510d553f1601f91789977093c65d4fc38a8e19da7c5c4031f0f094c0514f7787fe4a9a7bac47b09d53dce3c086349edb06747984f51836607c27a7c5f10c893d3612481f681c310d40704f3f804200340ee4f3983ee095c95a4ce1814e3382795c30d034d3b6e0d981f483d3497c0f44eb98bfa15ba74bc5ff0569382e8f7805e9c0f450c0974677a4be19da700c04d01e1119e237841308cd37766ee8eb91f1537a6262844c9bcf02bc2784de5872a1ef23b9c62d0a0615a2251c4a30ee51da62518e690ed239b2251d40f1e55033606684a29bb7014c05291229bb310742554dd78c020cac6eac50f004d374e30a91cb0cc136ce18e83d09997154c9d04cc38376330a5fdc0cd094e470241ec3fb094a137a3fbc51107ba16a23dac85110ca072c42946ad899244c2355c5ef0bce17d42fd81bd0d5309240f941d1835607940e886a90d611a1e025808e888f185c27b8fe90c690da627b8577013f4ffc31a40778a8e079a00cc0550d0e027c00c807707320e547ba407780aa014c6f383911bc9006602a8053013e111c343801900ee04846ea4077872a01540908f3e803301dc02a8053013e2fec343883d070e0064016838f072a0e6c35583690cba13049f184cb070e015c02a8e011e9a3ddc74b8f3907ca332ca2180b71ee61ab47a2436986d20fac7004369870e0e3c3558dd8803320f404f805500a60da46d9814f031e01dc00c80d10f6a1abe267817886d3014c04f805517f201dc5fd868728a2380203bc09f0d0e01dc19c838f287501de223801902420154029809f0d0e20f403b8dd51bbe3794029809f00aa111c41e8de91f0e375c1b48ddb0fee36cca2386af1ba60b4c0a287b48fef20f40a782210fee1ed21b4c65b0cb201540298bfb22ae51146d982d3029e1ed203bc1210cb6196402a805317f600b41ca839b1c023ddc7c38f451e7e4a6c3418685244a01dc7a89157288a3a5c10a927880ef482c02a80571e9a06ac0f3836900ee3a5ca238f39016e4dda03bc14f00ed376602a805317f61972355c05528363272349c6930d56073a357c09300aa014c0049447011e374c0b3817b1ba9006602a809f00a600646f286871c0237a41c3805500a611fc6658dd700a6015402b8dd903561abc90593b303cd00661c38687013e3804263941b00aa014c5fd8447107a027402b80190012005c016839507363ddc7a681211e7e11fc1b28ccb0a2a3d140d5929b0d061a1437d92250d52510c0e78e97042a455c1f38f511ee6085c18f83d326e23d3a700c05528760e3c1ca8f689bf3132c2284df78712399a6f5c4b5082a10e23e0c661222a18da356c68f063e4dda04fc4470d5a1f0404f805300ae04840be8df8813f20f434384470d5a1f0476d8deb1c0e0e1c09080b500a61f5c23f817d1c024f7404f831f19960dac6fb80390d6b) (ReplayFast.packedGroup 6 0x1902af1c6152bc53ba62668ee90899064e0c980a2ac1f133c1fa5465998e0b6ca32560d84ee09d454f560b8c1e582a8c5d18b28d5582e169912b8c9244aab04c4e10955581e84081851f59581659f8b6116d62d64269836b2135517ea2f8cc6810302040ba5603884a12aab00c2db124d57fe52c84d314ad32fe65f93ecabfb0b7c8e655e18992495a219c6150c0e545c219925e9413578489f49ff941211cc23789fe9413282423889fc97172e2c5c1847117593da659c847116913d9e19f9152887f0a0c21f4ddf9ed2377c1ca8f66abf7072caad47ef80321fba2d1c1fb0b4557e608883c6abef0e5433b45a3879e168aafac4f90b3d57ce21c95f188262652af7c62d0ad557b616f82f6abd710542098b56abd3072c48a55e78f4651aaaf2c695081541de1d68c049dcb41dc7728221202d45f6315917cabc7187c3108ad6abc30fec95055dfa76e198a3ccc2df0f3251aaaeec7170e3d576e31484872bb3162c32055d7890e13ca96ec4d125b9575639693ceaba7065c3485515882a5452ae8cbc708e256845cb55cf97d251b6a368bb2aab355642924dd58a1a3752ae6c35307d93f1e2d9860703961dbc8ba874f1f8d572e4c5846f132d57262698a16aadb0ce4ab655c7869a1142ae2c5e1093514a62db8528a59b181c966541b8c2a506a3f8c5b30c0e1fc2294c60703961dbc3a7917505160a1406885df0a521142778c5b31de1570e1e783ecab8309d43108764945b16dc2d98a2cab7f1a5420352cd83964b32adec6fb0d1d56ee2bb89aaa5d7186c9754fc79f8e10d41454a138b6e16cc5094ef18c66447c77855b98c52161c32155b79f2210fa925c61f082e134c9258664ab6b022435755b38b2655c2ad8c13102e556be160938eab5b13dc3b854d98c525362ad5c4cf1a8114a619c8528ab531d9c8c5d18b2991569e075848508994ece9d995a493ef16ec4fb55a589f21682ad1c1cb27934f247785341a6820a1aad0c3532add4e4e1fe9393188d346e02c8d1aab3f0cc41c2539984ae4e62acec53500a2075a88bd1170c6d566e1e7833907d955c6246957086970d2c29a5599aafa12baacbc021004a109a96bc12125ad565604b84e0ab271d7cac8c7a10cc14ff630c93fd22c507fe0d686730d7a07fa96cc61925b1563e13a8294a59b194436d82850bb64b32ac6c98f0af625daac5c61b0c2e2b2aac4c50903ad49e6267808924f13c5678a843cab0f12d45ef5585896a2d82878cfc502492fb65ce8bef179a2fb41b585bb21e1560e1eb83ecab03400471d91f3205155feac094e12afd56065d38bb708e22dfaabfcb9d08da2f3279ec0250022141c79e557d87f613823f4c6050fd155ee037806d02ed55e67eb8181219955de30d86191559461e3059186aaeb091c1065573890a55c61608646aac31334ab0556f899a03ac2418452aa1b03aca86547388221784a3954ab8c3211c4a5553b9a772198aab6c411089555ae26993ecaad315bc2b5956788020df2ab2d46b05be4ee2a39d47308a1558e8a781d6aac31214aa9555f8c3652aaaaed2350791556e92891210efe177c6db55598bb64f22aabc047011d55562c983c4a1b7436c874838f1ccd554e0758452aaa33c0499b531f8b6e4c7aaa7c9070b6e2202aa6c575252f4a5c2e6554b8396246aaa4c62b090a469a98fc1cb263d551e316850f0c01551602380a9011d550e2698bccaa832f7c25b8904aa7f132c044947aaa7b224c25b8a82aa77181496655398afa2592a9bc1cb123154d6265953381d6114292dc60524b554c61d483a3072e4342a82d50517b154be26592deaa5b0ce4a8b552ba23e18ca3b1c57b0ec652f2a94c6050fe1549e0b2913caa4b140c2c08534aa4731dc2b6552189fa53caa8fc471178d538ea718fc690ff16cc2da887e93eb16cc4fa551d87fa174aa8dc62d1bad4c7e305931ea3cb16eca5e91e526dd19ee33d8634aa3316e467a55178b664d947ca54dd84b65372a8ac417175d544ea5e91e52a113bce2db875e8ea70cfc7cb8ef30ea554460e58910aa1f196c1fb51b5899e46d28a9d1531f2954360ca8178aa1701441b255098b7618743305507882a4e2a975c2750ee24baaa82c4d3178d540e0ca8172aa0312d454154ff8b26191a4fac5b513e953f62f285e70ad153ee94594a6a9f3311c1fe85cca9ef131c27554f58b2612343234f9d9f3a1102a79c36b0af611c4a79544988da104ca2454f38c6e1e14a78c7570a9153be0e5923f89ee185c91f54ed84ea189433c49c78b6616d44e354eb8c2e28faa0bc4fd0b76505a979c53b0a6e0d8497954e98aea1752a73c5b928de1742a72c5b929a1538e780828aa5174a2c2ea5297a52e17528d7d1af0b9d4cce15f9332a9c311bc2398b86a71718249c554df8c56535aa4fd49f2221370630a81cb04ea370431b51518c124542a6ec18f05f5536e2be8f96a9b3161ca6bc2bf0c8545f6243917ca9ab11bc56954ad8c2e52b2a69c5b90ba1534612d85d2a99f16242e654cd834613b2a65c1cb299309d4142539386664e4a6e3cdc70ca1531e2c685cca98b1604a57856d0ba61dcc8ea54c3838e52baa60c1cb05150cd60128011066952fe0508097297152f627e85bb0b3d4c7e98f8650a9770ff405154b984e25092a5bd42d0ae50cd619a83271e7952d606d944b9f26512aa59c5bb14bd3dce16f8f72a963))) (q (ReplayFast.packedGroup 6 0xb8624782e117da0bda253c48f1f8a01d432f89e321f639bc87183a113ed0ade2ba804903ae06cc94784c30c961384b0984a7091e0adc6a682d72c5a47344ba4d4d9a9a41fc8339057206a0b0c146915c9a9b06348568d4d208d58ae86490c3217a0e2459f42b7891e0adc7eb85d097db1bdc3c092ed17d93f5e12c85c8856f0adc1708fd702f63ecab09c4c30c96584aa26c4c307d93cf6061883329723cf4036860f0a7217ec2848089289a0f5c01385fb098604dcb04544d8986192ca2684aea0bb2bdc2bd8aeaa0b3417432f9058aaf355e44f554b9a8ca3cf404680c3010652e26e1cdc3142944c66639130a60b188498254b9899e0fb462380a1297158a60549050ac3b028417654c5a7260fb2a32c08d0186141429c941301060f64a3254b385b60be2a32c04900da075c94780170b56170c05154138a0a4be42d781b52c753cf604680c31e79167e27e85b50b3d411e82c907322ba411a836c5b50ec541ae30a9251222a5872716ce2d20d60e3c8364dfba82637ea72ec38d1cb94f6e9d085d2a20741fc858d0ad0cbe42c2880d1c325ad1e56a64879526092be633282db2c51298631c87c10efe29843698cc715f1405e3d087a30e521e049769062a00f55e44894fab8a8e26da6e1cb55162e2efc53b8c4383fa5192061c08d01861604a57804b03ae020c9ed80250142171c1be94c4952b17c4ab441d18c5a3dec30040c3818608540e885d525164a124fbc93f25da2e7249fc77f0f121b0437c82290b6a2d149388b0685370b6c54b41d1818608540258fc500da183c296853303a202a413884cf07ce0d741a7809d0142091c124824b282a19740b1816b19c20a6c2778dc30586049427180fb084a4aaa14dc04b1f8a01b4247957f1f560b0c093829b01f2310a0e8c3e7018608540e885d10b721324299852d0aea012c036860f1eb2058c67084ef09e61344201846b1ba624fc6d785c9013a095c12c834f1b860b0c80b894fac6a253a49fc4c901860854277840300da401c129910283a30f9c1ae81d08d7358d435c41d193ee0b0c17585330aea030c7e285152afe123c54a90011c7641fc0fd9381005e40a4b1a81d1127e24f4a31894ea09b58aca595017a09a3fe410b905ea00f0844b1d92f893ef0d7480b89f704aa0bb24fbc1410096030c10a9017069e133c03680571ef632ec6d785330a5a0ce4307848f2afe2a5480382a30542180420889f7165a0b6c5b749f78aea3f14b1e8f1501a2049c0ac81671eb244044fb563d92ce586616d8954a00f419c803821720ad56065aa82db162d440689882db2c59314631c877f0e52344c4c58deb18a1405e80b91bb0ba1418e4d38deb1325405e02580c3091e0d3c04185330a5a08547e2806d20c6405c4198f7b038a009c07180f920920ae40ac85f1019d405eabf828d1f8a560410a820f01420dfc1298fc509c2440480b8159020e3cda831c06d25f217042e1963b002e028a828d39f0ba12a568319001042e4142156ca5103fa2a52061c08d055a02a4138824d01861732abcd63d124543f68798e7121f91fbe1c983ad1c69030e7e2808d00960ab405483e704e20924a0a82471b5e028404e834f06ba133c12d833900da183c2ba852d0a6619740b1816b19c21fbc27784f31b8611ac2689579004e4eac25780c313f64eec4ec4dc39ef60714abc80268fdf0f9c26784e1095a012c19c8fc500da586401381c504fa0b0c097846b144e030e4f2925101861e243f7865f1b850ab615685d4ac7b15ec48f563b8b5e170c10556398a0a16bc9468536855b0f9c1565613895651360b1865c93cb27943e0504184ae07127bdc27d2c713d66b18865c855b0ab42e849f79f6e060c7bd49e58fde51344f285bb13cd1fbe4fb89f8855b02343f790412c7614cc2968575009601b430785b9099e4c041a782ad2c6219740b18ce109de100c2e482572af2009c0e2827d1eb155e6b0984e29eb3243c486884712450ab602584cf1f8a55e4050840305da050432e816302d63384256963d0042123cabf84272c7e07dc0de82ad05463d640be8fd0ac7f123c0e2827d058604bab1ec7ef00963f1403680272c33123c0979049058555e602584cf0fde3f1403685c904ae09640a0865d02d633842478127025e0b0c14d8c43209303e409340c3818658644f65041ac760234820820ea02f0b0c14690170cbe55e280bd0171cde47cc824409f8c0a027ab1dc52d011a01b497c85af0b82170c1059103802e020c05150cfa206433c32f90feac7309fc01356379eb6060c7d6563585be0b8c4a847cb80321f2ab19c25703e558c68dd8140a22f185488b4fb19f62060c7af562f8cc2199c30e8b3505b62dda3e0c6150f813eae83f81851f5558b65b685bb16d552ce6e9942929660b8c57c54b3956e16ec55a4af995f216ec57b4a61a9662982b15d25128521df416d82df22262a94a848aa2a26344c45955629966e16ec59a5101a20243b48238e6b21ee589e2a395f6ac3b58743315625899a443c01380e70899588e2bd892aac4347040bb561f89a232fab0ed46b05b62a7ab0dc08d1d794a7e16d929e818718e406191ccac3318e43bf87291bd62abc4238af0ac2f11cc57f561585b60b1a140c2810655584e21284ae95db2bb41718aaaabfb1b843d140c3abfa1dfc16d8729153237ac54e40c18182030c3005611891a) (q (ReplayFast.packedGroup 6 0x8848394bfba9a6445a2cfc6390efe1d84175904d058641ac16f82db0cbe2a942cf8aa2939715d42e885b9193617248e6825713963dec0e249cb85be0b6c4e5482d899e030c41683f2952b0b6c164482d8b4a056c79e476393ca25cc4b8906d12c919c660981410ce2301a2d2c15b0baa133c06183f307be2de42ba815b099e030c2e885b907ee0ce46284561899e3fd210fc82d003237ac418416181220264138409381260274138415b96f2440426780c302b65494a57836103ae005c0b0415b899e030c1f9815b16f244047db85cc82b72de47ac8335190644046238073079e3edc0ad927304b6133c061860f0aea0fdc93c8339248a14b429986390f121be417d818f05ee1dfc39488332bda0b6c10f8f7b09c249fc24790b1004e071415082a3024e18040688411087a586210fd04d0586272c5518a97154a197c76a9055043e1d8a0adcb792202133c061947f02b605861f994af2a4a0d840eb81b3035200742c081b718722f7c1a785031eb2183c6238c832a4616e43e0865d09a22a54255951b1bae16940b082c30ac2123c8148ed121323c6471d8033241d1696a8d82c3091e42ba0adce6f0186513c5bc92ed0efe1d8473791011f6e51fc9398f59206a133c06183cf00e60cd45fd85a51f6602bc962864b0c1e0fdc93c865d0a66056c270927f09564eac01345a5a0ba55e44b9897103fa16927d9c4e1219e048485990b70cbe420a5fdcb791cde192c8808fb70b9a39bc8808b79099e030c30785750b02172c1f983f724f20cd419c852d0a66491431c877f0e5201cca3f92731eb240d48c68f7b091e138493f8027038a440c15182a10c02049c2088bfb01a23ecc21e963ca4ff04dcb015273848e083a8c6caf32c5a211c5584e6f96f23d6488084cf018639bc1f9515d89c212b27acc0a11eb1440626780c307e60fdc19c83df21c6096c976877f0f121ca437c82f705b625546f58b20a1f7091c12685aaa1c72de44b650df83fa0b1a833c50520cd41ae82f8ecb04423fe2833c5372c7241660288534a0af16043f65047a9c256327d9cf6303063eca81acd7126ad3ede9cf91ac9f63172c97c4f59812e09c279ed4251cdf0cd462344d5a3ce135410c8c0e9a9b00dc03c4c03836a08420dbc5fd036e56725f6c1fd28452f7e01092b096f30b44061860f099e19740ca8b77a4e605d25afc327004d0ade12c82f082db09ac12240c38186183c168816d099a19747e28c17056e0c0c8c685f7099a057c98642b78c1e0b44266865d0e3a05040468335031a1aaa0b6c0c302da133c15b4b5584a2084a156c2ad13910ade1688fc50c1e19742fa8c17180e14e41f3814106020c0c6098c03056e05ec5ff46718c9219c495742b787ce05043249241011a0844957416d81860b447e2860f02da13240ce9453182e0adc59ac11b09e52be62ce820082db030c1688fc50c1e2be40b6865d182e046cabf8c2a95f3030c26782b780920b44307865d056e02340eb42b785a24904a81416399060502061c2b701d6058c15b84cd018620de23f84528e6f0a146638275154d058e15b80c302c61cdc266860f264614e239bc08d00920adc06181d7004220dc8e0860f01860adc02481d72a4a058c28485350e6e20dc26684dd166a03ac96b8afb02e60424b1b47378092075c41b84cd004a1cdc2ba8af8966b13349944af9a4a21e2437c84cd09ba0e0457c80eb25ae05cc0c781091f6258dc32f82f92c092be62669552906f133420e95328e6f172c7ac865d284a320a0b1c2b7099a030ca92860f0caa058c0b5816705a6114422985f10bf617fc20e841f084211ac29c8535070201240eb928f0aea06cc41b85ab0b721cdc16b91cd135d1cde26e87372c0e0ac457c8afbaa862f7a57cc4dd20d6581241bd4c5106e35c41f68c470ba2028413848378092075c0d98fc50e6e049415880fa8e6f1cdc16146d588e62e3a360c6d505090ade15b84c90d8211ac92b46c1856e132406195250c1e1b0429c853b0bea141c284850528a6058c0b58167106e2be224ac6e70ee212541644af989de45241f646c1811a01240eb80250d8127de305927e906f17ec26484ab09a2022427985fd0bf601b44fb8837004e033c08780f905d6253c530cfa302f63f2a4fbc5750bde17f48269429197e0b5c2dc85d10aa224fe1588737821e0ae2360c2b70992023406195251f8a183c02481d70042142429a8575127e27dc0248ce509de134432a81d700424a3c0e384270d82453c2d586130b72374c39b49f78992514c60b910118551b0602481d7038e01d432a8ce5229e13bc30984d10d8124fe024857503ae071c26480750c96514c0b18ce509de13444fb85f1127d27de32589f7229d24fe257861307be1b0239bc6610f4224fc3698b17198e29da360c6c114c22d1c5318b7915f62ddc5aa8b5f0c1609dc27e87368d831b046e1893f15f2198249fc7a10f461b4c39a893f198e24ea49fcb1f166a46a458446c1a4a22794a1487c10efe1df416d85b90d821cc42e8825b127e08a42da8b1d166646a458a49f789420fb2253c25503e50b860ac815f025d0adeabf94652972130c325808d018654943078f3d038e01240eb928f0a1214d42ba8083289a0f5c15b825b0b9609c432e824b02c6582499584a1091e0b84b159059094e43dc87690df14c20e245a344a7891e197c25382c51f6d) (ReplayFast.packedGroup 6 0x57d62df926ca1cb053c7504e9b829e051474d4af7a0f6150c80f4ab595ee0b8c55a504384a6084a372d10d05b21b9281ec4cb08a53abe9db8eae9e17182425c875e9e0f11f43204eff9dfe40f429f90429dff150c2a090e49ddf3bbc7434eb19d6239ea77dc01100d53bde7468efb028e3c2a777cf07028e3bda758ceef028e3bfa750ceb1028a3a82aebc38b086a233a7c1c14b1f0557364da893b0396248aab1c0432ac51ebe3d780a2854707dc0f982a3037946de26291b6ab4f0b440ba4f2d9e5a0e5479355a5892204fa5ffd1f917fd567630d8619157556461e784a8aaf31314aac555b84f60b22aacc47f09e50a0601280230501554e021853503b954ce28185830a6d093e0dd824f03e10cb61fc832d070954761c88406aa370f7c955551384ae07daa83d55b0bae5562a81c0db29c312e4a255433a78e017a33ec67d28654bae30592ea9eeb13147ba54cd89a24eeaa62c6170b7619829c6d38d0cc952fe26583f6a5474a8c2a454b98a1615aaa54d4250b8216a2a3fc7570f49519e2dc92d2a8cb12dc3af50ff89f21d443ad90ff0a494a76167929c8f2b18843ca5459892e3e627c2c6211f0a4672a2bc07100da08fc3dd545384be1b3e20487250d9d513618f836c8387083c10581c30b514e760628f5485ff0bfc32e535786360e2c21a8342a6a314142d55329a6521bd26ecc4bf1bb14d0602c805306a60f1a996d23b0dce1bd4a594077835601da96dc4cd25b54ca637392e0a6471304255530d81b63b5a970c27705914ac61c790dca55f0d64989527fa8d657f48b2526380ae01542fe85ef0569483e13b8678a31b1b4c13b86790ebe12cca3951319c2e151c71a5103805e4ddc90b5101a6a2017a87fd06d038e07ec11e50fb84d61752871c26b0b9d433e02c8053267d3c7678e8538a16f1594b1950b1811a583a849c4c72bad41d62d995f4a0e71334ad3506d8b665692835c4cb2b99418e2d394589f2b16cc7ca505d898649fa548c4bf265921263058a908f1718ac15f884886d3181c1b440778a8e1e2c03b505b874200c402f4ef38c0e3bca3bcc6090ef109a613482630145415626384eea09b036c923504b88fe37a2820d2e10c6940d6126936ca02f11fca665013a68252ca3cec79d0c71401e122824304c6084a7fbc5ab197615ca7f9c06d00e60fd27f3c06f00e612ba72ecfe71caa39747364fb385b20bda7b4c50706a214d279ec4b52a0d2d0e5a185bb16893c668fe81408ac7158c3004ee585a206749314ee389a213b2061c62d0add024e0618093099a2d7a770ced10481108620e842123813b5628481d30a6d2de68bc8ed10ad51e5ea2e82128127024c16980c316f252bc2c081d30f2e09042e98ed18b7e171c1094dc385a63fd2609c54313012de606184cf07ee024c06182d30f2e09045bc85332c36174ca8e85a719351e5e04980c316f2133c169860f0f2e065c5bb94528f2f30e426782d3091e55fc3cb4b79899e0b4c3078245167609b4419836100d62924010865d0c962ddc60b81132c412cee12182450a720994284850504252926121824504ca084a416c4fd27391d8e16d9457198d056e15286008127056c049846b2bc11cde2e190fb0ba110f62e185aa844f07f4113421f89a24c7417c41b79ed211bc2398b3a82b7133c0618b5f2afe024e2678b790186183c0ad821f105a5494a5785810a060ce402881c7102a0d741a7913f0b9a175494594bf0b72024c0cd92a1190613bc5ef81d7036e134425084a5036655a4a8d816f0c2603443e08dc32b221b4c3948737087a104c540421f82b6133c5bc80c3043e44f489f833906ba0f3ca5f92a128ce13442528763124629242da89b8949326dca8989b88ec7185431b87c10efa1e242dc91130df217342e891b30aea096c3b182fb05b6063c0b780d112aa3c542f084131f1e29225facfb70ba9135660984d517e9279613b8a94843f133c0618b5f02b6030c89e815b0a0a133c5bc80c3067244fc1ef821f127625d44b182db136e405c831936f0e4e16e491589e4843f44fc1ec83df102a185431b877f0e52087c76a8ed10ba13b562dc85c30f82066c8e94ed1a27e0f641ef88150a0a43ec0cd8ec989c613ba762cdeb13e13afe10b82f69cdf0d4420f84509baf0d74a924c518b7e16aa601c2171b252fee2dc84d10ccd056e0ad84cf01862d7e1ae83f693cb16ac4e5c1fb1b2520ce3248ff4905b1414a5785810b7e504c2d58cbb2a45056e0ad89ae8b4b51d4105459fa0f2423c32f909289b74e7c2e9433580e62d7a0adc335099e030c0ad83f3295e54941b081d70366548c2dc87c1031a445a0adc82d200e2de4976877f0da60cd42d2815b0186123c26d81c70b3e20cc52d8cc720b9167e976877d22261dfc369859e90670b6c594857b160520b65bc85a5066a056c061882d09a220cc4f2482d96f24bb43c486f9066a16940ad80c3091e43fc41689f313c60604a5944db89b614da419c48f105b41d4771822104324054601905a89b7142410884db20963b2410d8ff6866b056c19a84d129a61f0219ac4cf01860fcc26780c3066a0fda2cfd117226252a226dc4db042e088476244db9d7e08647f94335905a0f5c2c08335079e133c93f84db21c62de42d288330aea056c06183610a5a14cc01389cb0b3e3dec2478bfb18a2197c7728c9b20821722628d0131dc2))))) (q (q (q (ReplayFast.packedGroup 6 0x20d26f6c35926623d026ddc4cb06ba3fca6abc06d00e2451a427cea30025207e75787668fa701cc036835507e1004e0098dba8f7b026c039806f22b9004e009809b003e0e14009809b00e601b464b92a707e11ee630390528ad317cc2fe85688f5f12241e544b184ee404a183c57507361ef2009c30700261f9a174c7b91dd902ee7558f7d02963bf2009c0130c56398a009c7c5103e1f4c3d587c30f92026413d82d905d2004c0e380bb109e3aca05dc7c9031e1b043df40138132207c17493850f921f0c16c84b10fa61eac009809b01221ebc2ba80bb109e355c0c78121192e19043f086130a82577a3e9c84f0fa502ee039806d00e201bc80d8f9b1d8640cc7a590311fda06b401580bb07360c7c880484f81a21f0c3e480130136024404c87af0aea1efc13a82870da2444c36e946b22ca16e42a0856d0fc11f4e3e187c90026026c04880990f5e01b4037857502de063c3df82750c4258d43e282f92bbe1bdc2dc86e10ada45942a087e08963207c2ba86430962026c271809905de1f243e187c50faa1f4c16c943a903f15d49e8881c8937105c24d4307860e15d4a6f87e6902f052c7564307860e15d440f88170122002c3d6806a902f207404d80990026024417487af275e18a440b82c31be620aa40fc3072cc2026caa648198da65322405cea51ddd0c1e183880b0fcd204e2f98eb890170244005857500d6464c246880f2cde1732258c07300de17c425884bd095d0c1e78387e110163c1c18385750a861f9c04c801d27a20bb40f987c51c4e3862405cf07060e202c2a188131032207c4274de38582190a40fc09905e2378a40cc07300e216b2409c8130c42026403785b905e22074414881f05be577c0bd8df09017026400e81f900e201bc70a8ded05e2386440e82c510320b7c4054e1f80e601c42d74de3a70a026400e81f9013601c42cb85c91bc6387c711854310260b8c40f4e239c2a16747114e1f9c4a16747274de3813200740fc80731c8e378c70f8eff0522204a783c0991e0e486c31682f0a4373c1c04c857505e2535c6dd4f3788920d92783c06f0fce486c9c28f3700e601b4314801f001615d493d95db1e0e0d941f8527b8136138290dc6291cc715d4a6b4e2785b61f226f9c2df1c610c1e73183071b77205442643078aea18a432182bf0a7a0c1c04c801d03e23874005967100e2389c6dd921b242536ee0388e27035e01bc6f9806d1b76026410d927b2841398e2ba87e10fce398c3ee85790132006c00e81f30f9a387415f80fb0f8637841488e452ae20bba731c5750c86026c04c801d101e18ac2e481f91cc6150470e567183ba383ab37c09b0132325c2e4566da43e17523b4c76924a13c76265835d1e394f767ca95170eaa176c9ee48b5916a12e4587566b8046108cb34c139255554aea958f94accf599c25b84b51161599e45984b9161959961eb84d90951598e3258b24acc301c40398daea6c70d8c9b14bdd8a12074c9804903920612dc5ee55df85b6577ca59565d84f2034c1434551a70215442d55329a65252cab28c60f2cc1382e61a8e0b1b4959361d383ad0736360cb268d8ca23f447c293564f872a33fab23c4d125e958e61ec85a8ac5b036c42a4e0b872a36526dbc3951b1d23be64f9261193920163a687d19b6e177c29347b38cae0fda06ac0d5132d1ec636582608d3f4b142b5442b816a03da0d8c1ab03620a1206ac0d508d620140cb87b10fa2591cb168435085611cc06d96392c9e23443d9965111dd036630d93872991035640281a30fa211ac068860d0c22597406a82c314da2a0421a84732cc6299206ac28d2cba11ac40281970fa20344306861114da2a04447843508e6036406a8a652cc6047434f91d91946382c07b469f98522fe434f80f6acc704ac6a983c11acd597640281970c1a041c082965d1502223c23980d9182a47646ae4805900a11ac32b84f314f535de0288d7706c9285eaa589a8900b58b406d8657142e591c23988d10d22201250bc0d108d61f4450b860f267a5954aa58bc6942f195c23584f30c1e18345e38bcd2a0e16dc99e8a16acc308dc0ec565f8bbe0a12b2ec61114d9596e18982c2acb3183c02181dd036a076432c8fc51872090239cc475274e47fc39c56578cb20eec1f18fc50481595632b84f2aca718444c556518b124c2ab27c4f70c2e18d41b4877f05061d3429351e9a3d2148ab26c0512c7d592e5bf80db11a9222e522888b0266299ab23c60d2c8d58e6307963914f910f62f3843cac93036c46e51538b66454ab23ca810c1a18445d780db11e5410630d9040ac8b241406d8bb6ac8711cc5d95641808a1e7ab1fc60f0c221e7a549c0db152558e606d88eca617195c9855309a06a17323e8c57508d6195c3e887d3132e4d5c984530b8baa4c2c279563781b6218ab16c611130d4d5e32b8ba7834213ca41cc03b26ad201630888eb14f6036c5d347b18c2220e43d880db100958ae22e845b1b210b3613b81fd0599544ea898f4d0b9d586625c9186a32f1844169919686670ccc2508c46ac270344923846b291d583e97f92aa9c2338441cc900cac13132c1ae844aa06b100c81a56078caa08f4338425d85ea0972afdc6150b6e57eab02c6110c9612fc32e560382c60c9c0a05177809e112a872d3cf082645da7c1c2e304f60b1a628c50b18a13a868728f831d41) (ReplayFast.packedGroup 6 0x4854341868d19de1c942798d1501ee312c6514ccd9d5e23bc08d80bf017a33340c18ca69d5f01dc3078f3f19f2008c00686111aba3b141b28d531d5e0e846a24eafa0b63572477ceaf11de042408780c519b605ec65e48ef8c1e3cfc03b8023001a23bc6818c6b005a3b0c307861106ca33f4731c3a118fb351482d48ef8c1e01dc00a801b254a31f4011800d0c2200bc7318ec506ca23bc5bc91d891df183c306859511de15d432b8eed07f20fb2776c18b03121e747768395284d3bb6306898491df14f464e88ef20b615643418c8d24164e92762c077005e3b0e1c391d89cc701dc01780b31d5e099400a801b254a008c006802104da328c76186831d8a3bb46c6818b1b42398c1fd85891b3607cc18f93771a313bb620083b70b993b16307860d0c220d946c1937f1b4a165429e92611b1a0ffc0c58da09d874a6c03b4eb9871e3632757cc7d00ee016c3078f3f04d6341464080f9025636b6653828d031247cc6bc829d1a393206306900498fb01dc132846b0c1e3cfc00a801b0cae348427984eb26da0ffc1fd8c81020e35646358c7d005e476a6acc02d01aa476c6c6845d19453206235805b0c1e3cfc0598021025603e40f88d5d19f235546ac8d0f07560c7c88143e398e6084e68a80d480ef183c79f800d004209b4132821300d60e1c64085cb07c616241e1924503e601dc32b811d02161a446908d97994e05f46744d21932e3456306965308de26ba03bccf91aa635ac6aa8d0f063601da640c26d002a006c13285cd190217140514c8184d6099413682130b9a005400d80210bca17ac0f98d151c9e03e415c82b51956448c08b81231b5a32046d5845b01a934566cb8265004207cc13582130bca17ac7578eb31a2a03e409182b49a2b09ac132802103e6365c13682131d5e3acc2e68015003617942f5930b1a420ae415a9123022e3ae42a18c8d1a3a31bc68a80d49d73327c6c78c7b2c560352759c60d058635542a18d0e9d5f17340118eac9b2f17340118d971d5b10041c24d978426183c79f8d971d5a048c67c4ead8c1e3cfc6cb8cff0426005400d930b1a0a3484645845d1335365e1368213002a006c6cb930b1355365e006806b0c1e0efc091810d1cc6354c6b18c951aaa147c2318bce9a4303fc0858105018a4cf465e8cdb18e605144314d15802a006c231845d228a36a25fecbfd0a82150c6cb4bfd9a4214fc68a4213842630a25c4c46f1711084e135800d1d4a03e45fc80230042183c2f285eb0c220994756821306ca2ff46758589077a30840f98c2d056a117408980d517ed2ff6756826b1d4a03e45fc801500363aba109c2131d5a09ac1368ea501f22fe400a801b04ca08545fe8eaf8b9a40d40c58c3097fb307475280f917f2005400d80210bca17ac5fe858903e60ae415a8fe30242044c1e38c2d17ee0ffc06a845b18612ff675280f917f20a34059860f0c1a165429e8eaf18420c6c1b7870b0e1e4894350922f030603dc0c58bf317fa11746188159034e139c6164eaf81f2005400d86570bca17ac30686110ab20ae415a8fe302420ffc61684eb2afd084e756826b001a3a9407c80230c1e17942f5860d0c220e1c10983650b2a30741c4839d184230b42ac949c9d5b09ac75280f91d572fe40be8c009d4b18341618c149d470fec0514e63802a006c8a24b7984da0e1c1098e6316f236946c18d8d07361f146144e25a7024df41214b799d4638947318213070e195c32c85cd1852360cb268e2704862de41f94ea384263692731c2131cc60e9c6d24e63842638946144e4f8c1a0b0c6b34e47a44a4ae2712c213070e09b403580451b06084c6d283a31b3e048c6ae421384260e7c1ce83a11b5630d40918d6684270e1c1098fc51c4a389c6c383ad1839389e025963e9c4b382c1c983ad1841084e2e683870cae183c32c861104ca38946f983f30486169c1938365001e084a5bcc5a70bce1794192963f2742003c5bc4e259b0e0eb41d48c1d1b0a048c6a94df38cae183c308805107e6213e1938364906b16fca5c47419e9a093c6284499882a1d0424c48318b6e0cfc762482f85b60b7c54f482589be1ef4051480f819604e214dc2df05351ff6494951112dd0066324860d0032197426384c109b9006600c85cd0b824a2c2ea87fd0c82203c9b6865b09e61382406ca69248e2c0a3fec5cd0916170427047fb857e0aba3e9c395071239623e6c0ad0f8b011403547bf873e439a3d5c00f004a0d9200cc0190f551ede733839b21d11eae3eb86490f56131c6a047ab8baa1eac3eb86490916196c12d860d0c82191c31591ed101a4eec41247ab8fae1eac24586408f5713442f892f5003220bc26988308027004c3db87cd0ff6389431887e10f9252bc0e387bf0f8a47bc09987ab0fa6024a3fdcee70f6e1f34005801d03ae52bc3f047cd80261edc2bd87d30f991ede3df80130fba01c44278c510fc61edc3dd857d0f9a389441a85770ff601cc9668fc70ff9355e26495d29077072c621483580e612d441a87fda0d620ea3fdc0710b6616dc3fe8c510ff51ede6f980130fba15f43e68013042a1f74302800b00e200740ee884f28ae355c628825b0f6e1f8c3e285b305b644d2712c7d5098220543de4e23882611bc21d4e1581b658626f9cee70f9137c66ee8ef68f6f01cc83587b7097220ee40a883a8f6f20543db4835902a)) (q (ReplayFast.packedGroup 6 0x3c1e2ac81f29dff13142284efd88c60dc277bc0590026028c125922d1cfd352e6a58e8a9827008415480fa83d30a3477b86832416304c73981e91cf60a74777c1891d0507a61cd854303d1304e02d8ef70d0647fc777839b0aea0d9c150810f1cf60f2c6094ef7872a018a777cdb10a7a0e548ef800323b13bb622e8e8d02fa048473b4ec5863a0f4a761c2550d9e39ea759ce7305523a0a757c0af1d4305f473b4e4f88c6332a6b1c18b030239cc73b81051ac636c2723c053015a028a712c1071d0137ce0878e809a6b079469a80629b6f0cac9a64dad9d020a847394c6182fa31847394caf995e060473b474987221d22657c18b195d358e656802f23b135660848e8c99bf39fc9c0825f042e39f266bc3011d01332e07d8e72998310042e64caf820a39ca656c395072236c408f8e8c9957085c12f4c998cbe3a0a199c3fb066532361da87c4990f04747404c819d161b3e2a396271b623a04091811d1d1a39dca8e83910e421c341b78371063e116474486cf1d1d1d2674681231d011c560318db08d9f05f40bd86ce85ff0bfc741818503121b3e73a8e730d6712948f042ff987a30ec17f82ec8aff31bc74040058a7e0e4c9548393000a1c84204400586363a1400280030d9e097c10a853f072648c4359874900be079c2bf8db11cf614540228cad1cf2085c73e8cc30b2e493c38a91aa8d9f0e4c3674c6f820e39dc0bd93451ce931860858e80989b4bf49704c418766332a5b9c44d25b64bfa57acaf52816395257ac389071e39923facea10fe92ad6a038b7295472a8c55982e315e92a8e16f82db15410d1e55a82df05b62a8a07bcab105c62bca059c4cf07d901de07b8077068e300462081130242041c5fb8c2d17f2035422e845b184230c402c80b2988303dc1a38c1496f316542e6434780ee0d1c08e8123190e33a21a3c07719b60d1c08f8d60868f0d1c639807719b6014c06a8105192a117422d8d551ac602ce1ff80b287c734146458cff16f231aa1a3c077022e044466d407781ee18341358077051a0b0c752834701fe31321a3c26b0c1a01dc14682c301ee3a940c7865702fa32540868c8109e60f8a03bc0f7068e310403b8123068e3132358c04507ed0d1e03b80f7021a319a03bc18f0cae13cc3588c6100ee03fc1f18d6080ef063c3588c61068e01dc3088129008203c40468c6f0cb209b471282430ed606ec76885cc98c3063c630812c8d631834135834705860a840c786b1190f195c2798d20987f100461f4c6f8c1e32c261fd0b70aca00941c2434781ee0d1c61f8c6118cf043c60a4c6181ee063c6169655182a04041098bf6987f0d1c07f810b18e6063c1a3810d2caa042c1098d60868f03dc6208347189a045c09186b1031e195c32c81790c1a1844279817d187e319c0a780d511c211bc4824c4d82fa32521a3cc4d068e173402c840101650d1e62685eb0bce08dc11781c501ee01dc1358c61188201b4029803f1f8a048c0138347078931a60be8caa98c317942f3856f0bd60ad47278eb31295313611785cb01ee3104626803f2cad31360c786570c1e179c2f2860d0ae616543488c41078634843584c4182fa2fe2358c17d194d03de6268c4104d6183416186b1053e0a7414680f723e605f46464c4d988209ac30682c30d620a74626828d01ee47cc66b46b1989a3104358810f18c2337c0c48c8698c33104358810f02fa05fc64c46b18d62016c306826b1882313407b82c318c231a4093861100ee011c0af8c6f190e060c6574c6f8d62016c306826b1882313407b82c318c231a4093861100ee011c0af817f1932060c6604c69851a040415091f318dd3186626826b0c1a3104161828d01ee016c32b80d1024e0a8463084f3042531868f98d1c989b09ac3068c4105861ac403680f700ee195c2f285eb04da09940898121020e31340cb8c6123f60ae496284eb07fe35646d64c6198ce060c09c8c68989b310408381130d6231346338f2b02b2060c6344c4d98821834135810702420b0c07b82131b5931166db8d9e988303dc358802f00ba1a343928c411aa635742048387072a389c6aa4c41a5863572358c0770d6231546208121021e3112620cc4d1876195c63080d51a2a13cc0cb8107027230fc0c18c40989b04040898c45987e05f462246b18d6237ca5bcc45d01a91ac632c80f7038e090c307860d042a0e1c5bc85950a7a313462f86b11a3215641278d8d0732367c6ae82a10242328c0be8ce68d634e9472386b0989b1834307838716f2165407b8395189a4a6c10a927c989b14f462d8559189a4a6c69a93a49be708549c84047808e03c26c5c40919df1c7c38b83d281ef03dc67783871b1608dc67e8d031c4e593a6c5c3870cae362c681839507e631dc67f4d8b870e195c6f983f699df099413582151a92340c934939118bd333601691d8998b1c84659d23100c523be02780f081ef00c407b82371a060e8402f868d046e362c681440f8a8633c207bc3390f6502ce307865904da4a9495e806d250101de3078f3f11de02f405f80771916060c65940778c22183c662800d00460d9432b88ef0c1a09ac757811b022613cc1c382c3051a02f403b80b3199a485468a86830d1a33bc39280f7081e328a662c8ef017e02f47618cc503063272761c26b0c1a3abc161828d11de046c08980bd00ee02cc32b8ccd074a) (q (ReplayFast.packedGroup 6 0x39fc0578e77025e0a7c7cd40058d9e000412d8e25016100060658e8706f6032c743809d000a39ec0008e7303123a0c02c93551cfa0574341868b24161b34909825f195614f410a8e79238e0e12000ce8b01963a1c0028e7b0d9e36c406480fb051a0574341920b03ca07ac000853d1a660dc4742415d9d16032c74386cf1b62416c0318e85070e3542065ce8b06ce001473d86cf1b62589c0658e93037639f4038825301460154739818902ba3a0a0ddc0051cf61b3c6d883950cee14f4b138e9306ce032c0d781bb1d0609640ae8e7322de01bc0398e751d120c7c7eb8cb30b2e1af438c8203026a0f520aec259019230f461d8183031605f473a8e8f1cee01bc05194410cba057424f813e8377001473d81af0d9e36c41ca80051cf634d40c4857e800b0274002825719e900167458057013a096c0f48e910026028c15481bb1d0e00147498d63080607e47598e8e85533a4404e825b0552157c74342a98a7a1b3c6d883ad013a001474983fd0e2507a604e81e91d0e0aa429e854f0d9e36c435b8029000600c401791df1d0a39e4388853303661b3465081da8a9f1b3c6d883951a890aa60f48e87013a096c3678db126f239e401786b70d161b3466f41e98ab2304a04ece7f05520164740809d0aca4af204ece811cfe0aa402c81e9013a3a442ce854f014615961ff8e8f18de15922a7ce7d00e61f842a78e888b3b092c802454f8a9e154c2d88e930b3a1f8a154ce8703d21b3c6d88e8b072a0aa4389457f851a15fc73942a9855201cc9628e7b1d0e027474885cb19023a4a154ce8703d2027474886cf1b62172c7498e8b0e2a3a241fd82a91d1d1c563678db1072a44dc95946b7872a017a1b8c3a123b107a6745809d1d220dc42e58e9303d239ec2a38e8700b21b3c6d886b7048e4af413883ff04563a3c73c802f23b63a340c0818b1cee042473946b7813a3a442e58e9303d239ec2a38e870a7a1c549958e890d9e36c473e86b723923a1238ac09d1d22172c74983b31d0a0dec02c92bd1cfa14f41968e8b0d9e36c474486b7863a16746a5437183d239ec29e809d1d22172c1338e931d16151c743805906e20e1c1d98e8506f64af40518e7d00e633ba1bdc3ff20263a3a1b8c37107fe3a3c66b8c9886e30164051801f06fd07a629e8ea0813b027429e8d17013a004c2a085431d263a1c1268d1a813b0dc43ef8371013a18b402c80570aea204c02a82b51d0e1b3c6d881e91d150276740837106f6027475a437b80aa35621b8c7151d260dc435b8e7a86e3321c38a80130aea4b141bd8e870ad23a2c3678db10736004c0648c3d18760dc473c91d5036618b46db8e850ac600c4696437b81920dec68f802922aa07b46654d1f8d9e36c474583ad23b1321e6438d179d4239ea0dec1bd03e50dc63678db1073600bc064929100be3a2434183fb23fe3a3c1b88efd1b5a393a643c7151d261ade3678db10d6e06bc73e9369035639e238ac0130d9e36c41268e8b190e028a389ce8925661c4c3468714990f0ff474484011d0e4acc389868d075a1c56367871498c30eec2ac934707051b3e6438c611ced158e1c48d1e81973a1c73d86cf1d260ff42018e891d1e158c0c0818b1cee39cc64380cb1b62345ca264d639d26100c74781b31ac639e20ddce7f08020fe47498e8903e606cc0dd8e7926ba39f2759c18b031a3aca609cc131e0d3a867a68e8105420a746acceef1ce53106282853885ff0c9462040cb88b23562064ce8b0196032473b40cb81963a1c6438cad1b620bfc68bc7130d1a018a17fc0cb1d0e32b468b8e8f1d423b0ca26836d1d120c6c74283e505fd0326064817d1ce53b0e0658e87019239cc7768e9303123a0c7618e8a9ddb032473982591ddd3a860658e87019239cc7768e808aaf129427141e7892232a2065cea11b623bdc29e80cb051a03247398023206239ec1488e831d02062c0be8e8f1cee0ffc18193431cfa06bc0f3920b0d06155a818c0cb051a0324739802103e209547774ea1819239cc6438ea0a037025c1be4ef780463bdc1c240cb81963bde1ff8e8f1a2f03242b2c18b1ce5032e011837d070e159474180cb1cf63a2c01183850a7a345a065c2550195159606481891ce5157e2b285d28197006c00a80a3019239cc0108c3d1876062c0be81831d1e39dc73a92890196157c0f9455780c60e1c1be40c9a036028404a80c51cea03240638023002a006c0c3817b030a3a3c73b8e832246321c12a8e931b6239ec2ab8e871f860e646ac4557987a30ec77b8e910aae0e1268bc4091a2e07aa80dd01b1d060bc414f8e80a03703140c28e748e9312442714567a646311a2afc55f0ace18022b1c3950e9236c22aec55d0ac531be0c68c6f053e3a0a809c18b030239cc7128e7699df3a24657c4070b3a0c746774c13804a0e14756838107fe3a4c6578c131cf5352e67792c298273a3c0c5818d1ce6304c7414caf87fe3a3c0d490131d221adc6578db08d6f15040f386b70e4a352a809c38707760ecc6d88c7d1d09332e0108ccb003a005c0c5817d03123a3c73b8e8307fe3f8a802ce83031239cc0bf81071ced3e6e0bf8e8282b709fc064815a85530e540c6818b03023a0c7398e77055214f47cd42a9872a0aa47cdc1091d1a11647cd42a98a8e39ec1548f4c9fdb0e248a64f9ba26e0dc27bec291286d3d2e28585a70ad5) (ReplayFast.packedGroup 6 0x10940674f8b80e23e2a88ac4d314f534c63088d30a223444488a946a8197032c03553a7880617428f0c16f27524782963d3e5258e51329d2c4c70baa0fcc05493849ec3116422d8f60a7230fec8e1802319054e3e2f985fd0ad54e161f9868707d928b65168a290b6a2fc29bfc65b0cb219546b6823507ee14cc2ea5373a95e160411a85d4a6db071c663535f87be49b29aecccb0ae54d6e169886aa6af58242fd9300a65304c4994534d89061592727ce4f05f14d0e7c8939a859707ec165533994b222240998a42a2a7181c8a95331846608ec29c83e70b5d47ae30d94309fdf235425b8b8e9a473fbc8f58d22a6471814a0253138f621742984d623126d4bfe16d812a8e330ff438c52fd82fa0be2977c65b09d613cc26892eea5ef196c37a87a105f23b8c9f352ef831e207a971c06d047d367692682ec8257367417c40f183e64e04124823e802b008c00880f08013002400a805302554b66a9c896ea03b1854a1842c9826612dc1644e978d6e095474b4899945e226406d8a9883bf01442998cea835b06b40ef412b81e204aa0d6c2db25b106ae0d681ab20394b66171889a9dc7063c77152cfa7624e6a518ca43247628c2966d22b0bb62a5295cc2d92ab54ace889936ea55317f473b5291969a12e44625289867e15fa940cb510b762d4a93dc95d0b66258275aceb525d949a6a1a8b6ca4cb24e445d80db1629498e588930d116d497e64d823ea4bb071c8f748cd8afe2332927c145296549267c88288a45f0b6ca0d522d8306556a063c0c701f548a6171919c88cb105c2698464a43703940768026893312d424c47d387261f4a909c3db2cd5089e2da8226990f179c64351fb8996571a26ad20709a9479625e96649a1701b4685417184d605c28efc02b00bd47562449356a37711649d351b9897e4b8a8d9c6492cc510ce2d98432a35f4fb4b1751a18c124b623a2c6090e89401e1679006a33316cc9d9517b8b664f228aec61929e50da630b8368a2ab11fc99c4b778caa2dda774c0eb1dd145362da95a2a297182cae0416d859e05b28a3c4c70d2144de2609582a20309f4aa350e78afa525a85bc07f27c541ce192832f08a1414e63b83f29f0f16a42d784011f0d40d602691a0a06712948a44e978be23a5a57ad03315ea0e641c8838b1ca540cea049033074a0e7472d5033a1a20eac7285031a7be425a643c5ef0bfa17d4643501781de039c6ea4fb99f7217c496745918b220d5429a85ef2c21404e1ae8f690a6a17ec2848dcf25ce5242802c58d27a13e7e0f9937d0a1214da0dac1b520853e6e135929502d93e06314943f275e4fdc12b8f509ecf120c9974f4f85a258122d0c2d10b4107160f681c49e97187c16d9271276e199279bc34908953c1e264917a9dfb0344ad84ef78c0a497a777c62923713bb616c955b028a4dca761c18f04b64a1a75dc4c5202d3ad693294b29d6711ac3e04eaf879e4842751c4f70af215222d8c2cf0b613a861b2804b227d3a4e2238339295a1dfc8c6877c9d2313041ed834f07e93a3e2d985b713f13a360c0817f0f393a2e303860917013a26821823e9d0f14140498e8586aa4c4a741d3090ba93a06265844a9cff013c79b4e7d97be380273dc277051139e626484f29cef0acc15a8255037939d6099955a9ce718249774e4fa3320a4a712c61b1be7181492e4db785c627a26d8c27b0ee136b683984851e9d10fe394860b087e1dc26acc60b0eea19443a886db1ab1358e2db81cb0e9a1b4c6acd65f0a491fe627a85d70ff216aa6a5c3710bf6546a69acebb25d934b6210816e9a3f45cc0dd401784b234b469a80171a3e32a4252944e80af0094ab440178806138412c8d2d1a6a46ec1688179002e172c279811b062d005e20184e300b2015c00b82d104b2100c25282f105760c5c93180c31fae09acb1d4d35ab4e0bb2696c4c3099248da68fc259224601bc17695a71d3e130c91b434b8bfa09fc13e834a9a3713dc31185e29a2f10741ef960f08a133d62d98f66855314141b88c411e0606d40248231055133be1aa853a99bf15dc30b9228859346cc3d086e70e7e57141644cd787f61c62665c33106f932b61fb84c1188e0fc22d0c2bb271d0b1e2d08f81058d32861679604993302fc09f4c8786620e02640d29f155931be012820b0422094c3fb4c3d8a260dc261dc021001a076a609d1611e9631425dbc74d0da63e7c29248d38c1644d241ec5c322951f8e1af8df88fc316fca6747b1847e091432d906307e51c661938c468e2b068492447138972234a388c07300ae095ca5d46cf80e63a8a35bc5f10bfe0aca33bc2d125ed16c6135830e813b015c04e459d82620b1425783cf23c915fe25c80db276211022b2c3532079113e1ac844f0bf64c4a2afc5b926a115662dc90e28a9f0a5422d919c893f07f47c143858b7246ba1bdc7ad01250dc61ef85ae8553023c04a916704190a7e013910f069a373a12fd587176d080e2fe85ef056107e612c80a283d745c413841e9a43e133c8b8926883770b44189415d863a4d6a002c3f122c213041fb4001837639fc00082f30f620012000c15d1ae20002002c001000a39cc0be8e7726be062c74786cf1b62416c0318e85195a0eac7438f771d1906ee0028e731d5e00020aec0051ab1032e04a81f08193139c41e409d836636da002cdf3019203ec00086cf000a)))) (q (q (ReplayFast.packedGroup 6 0x2c0a87fcb3f26f64bb4a0d877f09a21b9c87f929984f648ec0c18f04a1ff2bacb24947c967f4dec54b8aa928363ad4268818f20aa2af233bc7df253219da533c5f71a61280617192ed0efe1b9c5338d351b82364c0e38b3f1401145e28b897c95ff16cc87f45178a2e0674264894112a64c5c57f4b3f83f605c257fc19d2c5d145e9bd962515fe5254b268b3f04f6186c3028b97290211ac07592db2636104453496530a2e50a2b29cb8f09a62e1ab26d25715fd592e7f8962b1d6959260c79054a92b2bfc92b8b0295ff25f457f937b2c4a52540cb81b72c5d58fe7c2963582fa207aa4ac4c904f6186c0cb948108d613b426886651f0a52543d0562fac463fc257fd37b2c4a2bf45818aeb15fe51f4a0d962b831e588ab13c08d099e05d2b12cabd152e495c5548abd032e2ae455d846f245e588e2689054ac332b045a395230da209ecaac8151050e29aaa91c2e3222648ac8ce84d12a46556aaacc81f265a1344a91c1311bb14e3625f938c99b30b8c0998b910a3a33629c6c1a32ab1145e9c685172b512e4609984b71721093e1279522ac2306740dd4e8b85c609ec3108b9f170a3a2c20a84b5224e1d7c3c784f90f4248ac5d18f8303f61fe2b02c0db286154e6171827b0c2a18dc782877f292b1b9c9165481a90206047f84b918f1e48ac91d4b7da92a2e42389c713119e12e425b8b7ca6f70a6c554829b05c62baa936d53924d908469bd8210a9770a148bd86d70aea1d6ca5d90e2abf309bc2e855ef859e34c2aedc2d50cb93a4e27b86170c0a3a4aae9c1fd25952c0645784b71601571e04a81a6ab8b09dc8a655a3ab4624aaae0cb092b063362ad8d4c91dae071ca6ec0d129b956ae19c947325d5568e0e58912853f4b9c14f5587952e27746e08a44a9bb4cf4a6e93b4ab07560c535527785a649da9aec5fb0bfe4d72ac1c1cb140d495e266847f24ad554e30c8df2a7c729a45c7964b2735002600493e29f1700247c5540b8012502aa04c009281140d60049034a437002490d4f8780123e1a80bc009202d3a0e0048e82a0270024809434b80120d2a367c0090d9d446600491189bab00246ea4d1f8012347a41ec009107907e600481f8853f002414f41d180120742972c00925c920960048824a61700249854269801209a20c9c00903250cd60048334aa8f0024b124f7b80123dea979c00925e54af600492bca6ab00249aa4fe380123f8a952c00925494aee00492ba833700240cd51238012448a8b9c00922e5451600491448147002405140278012009a887c009221d54e663b8572aa2312e446a54f3a44612b2a6bc2f703f6096c1ad54bb8b7241d2a5cc2d12b5552b62459256a93b55fc2359475898e499a9e6c3cf2be94d06afa859499c3131ca7b84f31412029c6709385002245227fbc50b1fed1c4e25a8712a62f11ac279530f88de2aea958c57713012bfe2378afea4333a848b352178d8a18028a3c4bf261d1b1600486c4a21359245c250cf88d64c6c0db455f83f6157a81cc34d1d013a66004808d276a099413684cf02ee3a64b0d83d907ae51d45244ebf83da57ba66fce1b0a8e39423ebc38f20711f2e18d8342801300243eb81a3228e1f2a3f2c27719bd1f7e168921886433fb41b6832108711f6e1c78fde8f8f0b4488d467d89a244222a5c1a3228d0b6625f931680b3482c90b405385b23afc8864009801252743e540098fae002433e82bf0fca014c3ef80590fb615dc3e394ad0f121be43c2875709ee185c3e59147031e0bec12d85d10b7253dc2a4854b09a252e23d7c2d30479016686787ca80a71f2c02c80530b121ebc3eb467d8cfa1f2a7b2d0c51ec947ae13a91ea8cfb002402c8053058612349e6405588de19f425c92b080131f5c02980550f961224096819700124d043e554b98a8e150c65f549d89121f5aa4bc4b91c4551163148644a7334fac2fd92f4a56311bc9e74f63a18a3d8a040c19901011f4e4c289b50af226da2f9c7d31cd24ac487545698bfa17cc2fc85ff0ade4e642b44de58aea43ea3e9cde50fa63982768ced10b2950361ae84cb281945468a882870bc25112a48c5b92315515e2668452a88316342429320889f120c22741b38a1206cc29b543b84ee1b4c6638771038e13d429b53279f2a4c9c83a5407899e0fda784c04100d5285e7e283f085d3285c49940bb81760ba275bceb70296051c7844eb78002051475b540591ea445626988ea9d3301bc05140bb8176053c0a28e98a03744545414cb19da6053c7e94c61864a0ed480d40cb808606cc658806b012a025c9bc80cb18c23544a0347bf871a1efa956d0e121de0e2487c4ee1917a04cc59e40cb808606cc658806b012a4de40658c3903ba075c7e28ee08d2b1a542054ee1a6e63b82065c043196201ac04a93790366032ca028043196201ac04a937903664ab247ec8fd09a623caa1ac1332495509e20386958d2a01ea9f1d10f08a14316862846308b6430a862d0c508ba4332658ccb127c606cca0381b30d5132c62c78cb0a843105c5a5540b8c961804a04c4250846009aa03c04303ba140caa946a98d5258cc2e9540583661dcc0ee53ed864e40ca9f1c1b300860d540ee514180860772658c043196111162229140a7bf57e427953d19c0223bc29c53c9809207729dbc36b10154ece0d782008a27144c10485aaa76354a41d48ef6a753) (q (ReplayFast.packedGroup 6 0x171c26083570cba42dc9f48cac8ad70d9c06186150aea15b438a95cb0c6e1df4398862d057224fc07980f9079a15ac2dc850d08ce262a2b5c575002615ac1ab8dd4831b030c2ba856d002646f42e3818d00d2028a2adc81306ee3dea0c6c0c30aea15b438a95cb237a18b441a801329d206344098377140e3dec0548357195906363168575127e156c6bc818d1b51156e316893f079630ac1bb862d0572156c07c8426940f15d4061856d237a171c00980a28e2b004c2ba8715140e1732286c969222e0b6c4ab40c3973e46f42e284e10a1a09f413f82730bfe46f430a85b9173e2cfc96c80c308d61f0488b8b9d05b646e425f8a451f1e0344228835f0669030e28685ff237a2cfc0618e81064a559a286d1bd0b722e7c59f86110c5a004c66584d109ba1f04325841d097e11ac2868600999746f42e285b9173e2cfc308862d1996030c23587c1222e2e7416b864b083a157449f40c3967e004c2ba8d7b018607b475dc4cb1d161134225834d24353a2e265841f1d16443a6bdc01309961432665c6112ace332c20f83250ca635ec2254e8ba4360d7c229450d8a1e143270ac4cd0bf6405c2264d7b8c2231dc1be8ccb237200448398061028247445ce941c8a1b17ec286921b08992e7e59f8b8988fe2baa59fcb7d237a16e45c48b3e80ff01fc0514b9daca62e462be89a880ff1304a2784a900fe50225c6c65707d92e268de85b916fa1f04268861525b215d42ea8ec320a92e1e11e93c904812df6581897908de25da5a3c57d12b92cfe96c9117167b0b6c4ad4b21896a2c8259ac8b524f654a24e3c9c712712c168bb844c960715f4580c47313192bae0098575158353dc74187a8949f40d42284a45948a15f45274aa9821213ba503c5c7014515b62e283790ad90a7e075829e940715f4a8f4a018972224a4eec4d327cd235e0d081f8909f12f4279481d896e50d2406c4b925f51fc625c84b511ed1d9623d932e8e8704dc9d446ed8826036c924843a8a2f51aca8c95ec887b4ed4b0d8fc900a2213a0f0c1491582145c21e8b9d11ba2c245cf81e10dda4e345ca46ed85c612dc099924b1719078646e827b0c0e2e1425c8a6b2212078450395830b6e47c20f0c6ed172a12f4167864b0cba179c2f285e914d609ec30382e30c424c3436886db22261b7491582932476364c0f0813103f612ac2578171171a13441e781c70826346c33494bb174216e49368ba28ddb09ec30386210266105491d86e90dda1d943a184f709f21fc4964443d829210f45ce47f197424f345d1443d8a2e05245cf843d24ae1fc221ecb090cee29ac0ce84c905a22b04171843d2b8204c459a8172887b192c5848a6b033a2b0413d929d0d5a0bc412c825121c605c421e8575038e45ec5d147f182922e14584851714d606745ca87f1259e11ac3d447f182922e7c584851714d6067426482d115820b8c06881730262570494e91c125823cfc0b845178292145c5ce477b8c92465a28bc14916122d1c5608b9f0c0e29ac3bd88dd0fe211ac4068611098a145c2d98ba325de4c52406d109292a3dca3f8c149168e2b04535877b05d62c2413d82e30fe211fc6bd92ef236d145e2628b4715820b8c3108b910a2e58645ca47f191ba2e7c5c291091c2a15fc96785b306722e545d183df24211dee0a48b9f15822c2417182eb0ef6495c3f8477b8b6616dc5d18a070ef619246a786ac8fe305245358b4716120bac560827b05c62e7c7458b950c961dec6a786ad2b0657040bd86c08ef729ac5a38ac1032e51dc3d484d1023656a499e95828a2f1e6c77186808293145c0a489410ef61fc423588d7103a2c0c5cb89dd2a464c6c368880c93bb25ec3028133172216cc2db813d2bde280a40ec517029225043bd87f1103a254c171846b1d7613443d494290aea3a0a46bc51710b51fc6976877f0efa1b9c46b87f105c6556ca91813314022df23f8cb0516061fc465095868fe31314976877f0c222c0477989dd059e4c543f88b0691af22bc7f884d11d7623523bdc149293a2504a9c877a91a354445bf487583163c123bdc517029225043bd92ed0efe1b4c57e930d14891dee976877f11ae22bc17191170b724b4c373887524763e0c0fe8ef3026207ec46d8d4b0e250b2616793148293145c9bd8b3f155205243bd8b0308d6186c46a88d109a20b243328b8f0f424c6c369880d81a22032468c27b0c36234491d86e90dde1b843d3854f170d234609881331bb22e3a3bdd2ed16061dfc3be86e72a46556c46a8133171d0526554861b26f62bac2359625029222f4a7b84d10592199459e87a1219e1b4c0688ed714a5052613d846b098a186c770877b1712063c27684d1285219942bb87a10f461b9c3708f832ab60a4c0a491351de616cc90e477b84f611ac468818f09da13443bd8f8491a3207c8cd845b11a13b86a4a932d2ab22df2575d2ed28361dfc3be84d10dce2baca91955b2c963b82575c4c515d651f423f931c95534dec54b8aa921fe441487f846b25325254a5952998de6444c94c93e6a1ff506c75a84d1031e2af423f84c509d92cfe59f90ff2afe11acb1281b708d652545c4c27b0ef6466a5c0cb8917015896575930fa61e52560c787a8a26b181477b875f226a15d43d0825b262f467ca35530f903e4a6626894f6a1ff2cfc9878ab8967f4dec59f861b21fe18dc3bf86e72532) (ReplayFast.packedGroup 6 0x24d44d9891d05c607f48c192ec9d5b00144a0857d129139de08a811b062139761ae853a995b186430b8a7e9707283425a8a1a96ff0d3c29a4b43810a0fca026c049009a05e20c9c19302f128065008a7080cf0d440334a4f86ba14d21e2c4f528a90d8ea0484a8869752f4268959085fb45841e240cb85fa1972033c50306c601fa002c0670aea001421380670aea0d2c2e6928b0baa032c13887ad273e1e1e2828e84819715d403380cb0697001403380130aea0d2c2628f6904061e1c76a89fda21e486c82548d1898a100c96f4787800a15d42e685b9251617541a584c522aa45fc27784f309a23aca3b9d20d09dd080e0068363040615d47b4860f002614d42fd85f50bde293a298c39b072637321a5c067000a15d41a584278c1e17342ea84c7084e136c1fe929725aa08d498a44db84d644fcb18915e884f175413585cd0c1e54942e29373069e446c6ce81628697019c002863101260d2c2ba85cd15d617542638ee1274a16e4235824d25aa17041ef8f9f1872136c2988e7d084d14c62718aa889b74dd4b1187c0884f0abc9028124869752bc8e39525295e0144281862d0c1e004c2ba95691ef607b42e685d5274a502c2df85c5243e4a82067c78708710016067800500cd08de5ac846f169906cea5188e081973a142f785f50bf60d548e78cef0f5a183c87d85cd252e558c200933e800b3a142f785f50bf615d41aa91cf19de1eb4009834b0c1e06cc1e683c501960ddcab18005046e174c2008fd683673a14283857519de1eb400984270366048c99f8ead0b99109e74285090a0e1eb41aa80f9021a009c99f8049065a0fc20d9c5fd0365080e00985750a7614dc1b192e4836717bc0d9412f8a760d3c97940cf8aea136c101863100ce024c3b98fb7025e0d845a184db0a6255fc976877f0e520d3c19c848f0c1e004c2ba8c2b019e03e41528027229e51740e98411084e0dc478288d1087227f45c140cf8c62019c04987731f6e04bc1b08b4309b62dfc15d8013069e3decabf848f0aea049cae39379019e17c415c82d7222e3cac8cf40cf96860aec318806701261dcc7db812f06c22dfc24781272b8e55fc976877d2226004c1a78f7b0aea397476a8027019e32b498391f69cbb4dd42ea44db96860aec0098067025e0d3c1b086311f6e123c3b980930aea4bcc96a80f916fe32b4093806b015a136a656c575034e3cac26d4b7f8c6255fc976877f0e52472419c848f0aea034408b84a311a211044bb49fdaa5216d44fe4b438026019c097834f06c23dec3b991c90c623edc04985751686080c318848f0aea128c4bc897710b620344954b438c1e004c2ba853725e617ec2fa85ef01f239da101cc390ba906ce15a81b3056504be3b980670aea14d464385070bde17f42fa85fb0a76071c8e786311f6e55fc24786150126183c009812f25ca03e473b8203168601ac052809719592d0e73b82bb1cba2d0a101c0d1022e3974a498a68825f1dcc03385750a6a321c2f785fd0bea17ec8e7853b0c623edcabf848f0126183c026804303aa3974101812f25da1dfc3948b4316fe137489b84e096ff18c4abf8b7f098249642554b43a5da1e2437c8127031e571c15182b905ae0be45a19116825f010c0268575025e571c0d3917f09b5080e2ba853b0086013429a8509057604bc8058203060a1752805d63326fa173a7dbc0130aea3e6e7b4835d281a14d47c7c50924352dfe9f18b7e9e0b15ec4d541b38366129a3b9c62d0c62019ca92835d2afe123ca5785750a060d3cab480cb1856183c028801303da009c0608f05012641243b98f85812e069a3b9c0672a4a52bc028834f002618b42ba85032ad207b47bd863106ba55fc24780cb0c1e502c1be87730b72128cb2987c09e0b5494a5780510a0618b42ba834f2ad207b487d81d69d87173476193a498074bb43c486f90efe1b9c16d8d35180649c2771c2db29193b862e694fb27493b0e2dc900a9d0316dc2d98a2a9af711ac5754ccb802615d42e685d5107a01dc7db406780ce2cd46658d0b89122baa665c06717392e7e0d18690973b56ec4d44b4785a2543259fc6b703792cd687392b121ce25fa0e1c1c30b5929165a38952909f58dc4c540678026213c0334a078026213e2ba85cd102717542e291728e2b1074b07456d8b6624822b5d5371261156e1678f9a8a1b11c44cc44d58c22192c20e86008187505426a40678186019c8de85c50b8e120c0098575014601a41a983cc86f30d4c1e241ef802615d495285d4831b2c14013407f8c22443c0e84067831a07bc03380c3002646f42e2807e831b15d4061856d00ce004c2e685c700ff138427180a30912068442740678a1a019c28585bf27d5019e28680c300ce07b40f7801306f201fc26080c306f218542ad818d0c6e1e2437c8067002615d42ea825b254a342c1fb83390ad649c459a456b8c6e1dfc394929112d254ec9e789f513210de61eb837880ff417426080a300fe42dc1ed80268a1b030c2ad818d237a16e4286856b0f811c262df85cc86f317141bc8404831b15d40c6456b89a626822adc5752b96063693a871480cf030c2ba856d0e2a572c03382d70aea4bc488b4067818618b40098575031a019c2ad83778e120ac20c6c0c30c5a15d40c68813127e0f2a0c6c18d0c96030c2ba856d0c5a20d4009837729d215ac2f5938f1ef6))) (q (ReplayFast.packedGroup 6 0x297452b846f1de12d6603e850d1aae2d6492b81b696b3186c5ac8db10c661dfc3a68fb29b63065c99e4b598c360344075941f14a914362868db10f5b18c4049450d9b6201f430d850d046e18cc3be8b4d16b2104c3d68b6b09fa3cdc52d4db18a1a01f430d82370c661dfc3028b4d16b22da420984f91b622bca286c50d2b42441a286cf9f01d63c740e3850c9f3f01f430d86330efe1d84369874d16d249a427c8f9527f20ce40e385a31f3d439e0e393569d6723ac25b8bc093df295c4f78eb316b5433e76b8a5c9bdb163c6f650b78c6a1dfc3b085b309f2545c2339120a163074c29c4a4384ea290a7a0c6350efe181427c95170ee20ce47a04053a99224840298960a0fb252448695fb124941ce4a18f0b10a94176a388092a093119c7ca4f4188223d02809c1c71e39402e36994c91d7e3b5a7f4c58f19dd039e07780e725c93f2e78e930101de039c6dd92e49f8f3f2419a961a9f6f186c31985b30efa09d4aaf8ba512cd3ece4b787fd27f1290e13d8a429f3f296ca6589f29de316cc778428f8826186c1474ef19de213e4a958467838e0ce42d1428f89fa027c1b5854d051e119a75fc1c701a23c72197c381065e112a74cc47f1e0d2dfe305920e966b0b4c74c4081859e02023e9cb350fa5119630f846496ef143c75f4445899252b2194c32908892b9e04b8ae68a0f194c5bb42a78a0e2dfa063c2a7018d3e7620f91fa8cdb19b400691f90caa194c325803f008258827c0c60b2319153e30f854e9eff160c7c04d1b8c0e346a68bc4c11a2d2dce2108b729e6f182ca764f059b76404a573c09b2289275e03e8ae72bf6275a2d1d2770b4642c275ac33b09f6148a759c27522993ac631c877f0da61d3427c95ab1f293ab6848909d071242a20cdc19b02e52b0640a8ac0974b181427c9517085a19e2562c8df096e2e9244ec89d097212d4450489d958a12dc44e4e9b918e12dc5b14e4790e212dc4f04de595923c2c4524ccb96923c2c4604bb5917612e458a4b03a8422d22522c6050ede37cc3a785d70c32186c2918ad2916b2ed425c890089b7036c71140cfa9aa2b2203ec07d019e15d424182fc870b120c22684831e6e486a0f7c18f1d6901f606781ef070a0234002857521f60bac5228143042a0e1c31882c320fa3b2cadf807c85df331ca648aa083df0e14177809703dd0bbe177846b15d6572a177cb03070a15d426d842705dd136e58183850aea43ec45a8ccb29d22e742e683fd09b50bbe00283850aea43ec7c280a105de18c400282c3148a506c0c08fca9b7f01dc88d4b03aa9a22d606787ad019e342c6df95cb0aea291488b85b929a22914ae580050c2a18dc3c486f9116a0bdc9348b029b7f37941c245698bd615a20cfc19f04de01a40584ac79bd657ca40bceb11d36205c7bf48b5958e4a447d988b49af7186ca754b7da87a2f6a1c2c38516fa033c2ba8cef24f25624742438596fa033c6ab838517392df62ba83851dc22df2518d33914612e46265835320d60fdc196955c971315dc4b84b7d870a033c2ba85d5252e17341fe8b9d19de0d5490f83f08a1b527c52d43858a1a0e14ad080ce9027183c8b843858a1a033c6ab95cb019e14346ab8813148a15d488b92ed0efe1e2437386f9070a00144a8891b1562127c5b648138026033c2ba8813299d066604a809703320bc468f4ac796fa2b1a5b8cb7113aa16cc4eb4b718b6a16dc5734b03ab9654a24face8f13ea2dc2522c0050d7121fe43f954e93fb120c54847659426283c2da8bba8a1b033c3d680cf0a1a1d9442884b9122a246c23d8aea8ecb033c4fe8a4510ca12e425b898d13521d944d14a45819e29142358dc110a612e4496847b126529162ba8aeb05fa280e7cf898a93fb033c002857510aa12e44fe894708f60bf2286c50d140615b448e4a038b6a16dc4d9450d8a1a280c30d80cf0aea54ec2358aeb05fa572a501c0051219143606785752a5211ac57582fd0a1a24cc98f8275230e219406d898c8a1b143450189fc85fb0d4c835932f05f9280e00289251f8e25224fec00512851436002894c819f033c7db8a02819f291406789fd0a1a56324fec0cf261114365818d7b13fa14348054b0393fa25f255dc4b901b63e724fec9fd148b18c40498a03819e2cd24fec0cf2612033cac680cf000a15ec239894b0c3618dc3bf86d3261a219a286cf2910b5080e38a931a819f080c5c480ce840725f406780130aea280c55d84c50a1a3b547b4820313f914365018de50afa3acc52292d90a1a520255dc57515762e42183c3071fd239441cf8e5a8fdf1fbc71c839b212d280e2ba8a03157736fc0674a039d5a11ac5758a02940f185433140cf960652bc0e380cf140e29967828976940f001482440cf960615d450394af038e0014067847308de17340db8abb29222992067cb030aea391ca5781c72a4a0ce43188093084e3e7c30a92ed019e1dfc2f086d3050a24ca824c92d293e250a7cfc4b910c539f635c86629c8f281c31880131606024ca5780050aea39f45ef82c30b9a17142e385d522fe391c07d81249e0b11c44c34b7d8972228a581cb7d16063e7c6f28f051d6505263188148a01700144a04f059e0a4b627cfc0050c6215f40a44f2b830251f2782d2ed0efa1b7449a930502fa51f2759c00512912c0e002863102922c0c756c0050c6205242be8a451d5a) (q (ReplayFast.packedGroup 6 0x7423c9d2cb063a4e8a09bc137004d07be30c9520813f2794927924680a7014c04f8793156e2034454893900fa49443c486f903de11ac3d494f7031e134417d9519197d07bea818acd08fe1ea40f78aa4901b18c43c987c90f2613240cb8053013e24e44eb82d3011a415489e817527da586a067c4732a05027e44d80cf00a6027c327807d0c2a18d4839877e813f185403e8053019e226c77b85b5013e21bc4e789bb101a274204fc053019e226c03e86350efe1ca4369877d013e1e4c31882c3084e163c2c08a4514ae28dc44f904d1535295e2c784c70c1e11bc2098e23279e226419c913d1f8a305c6b6853909ea2dfc4924a4595862b2c55c84fd0b76457244dc79316b2027a0b2caab14ae55dc44d863301b61dfc3948aab1c462ab2067c6310f2611fc0b2809f9602014c51e8ab3013e193c3c9807d15a6186431a877f0da629140678de5032e2c0c595c9d518062a82581d33d01a25262522cb01148a1e4a580c05300fa41f430a8b01013e014c03e8b03042a13e4259864f0c6a545c890877f0efa0ce401e86d30ec2250c25c8437067a2e94442924704f2570c0ff4b038c2a42da580c61500fa1e4c23f951706724cd4548841f29ee45249084a57955611bc556409f80fa014c04f8a571dee16cc51e88a51592033ca5a4a5780fa014c3c9809f032e295c51e8ad31592033ca2591a101a24cf45b84a578b6637cc6ab86190c0a567467a8ac2813f014c03e879308fe027c2d98a4588fe1ea40c78053156601f4551812a813f37cc30c8a372646034404f903c9197228c25b8ad8919336ec78e930101ca03b4972479380a6251a04fc3391489014e04f87931272186c03e86350efe1b4c3c486f90dce014c4b947939192085404f861b00fa24e413a8a570a2a2c0c465943124ca186c31a877f0dce036413a943100721e4c88648cb813e24e44648a57160609d430d807d1602232a581c2750c3601f405c846b28623afca4f4a57813e24e413a88c90c3601f44b9943114ae21a406d899094af186c03e86350efe1b9c49c82752862034406c86310c0a4d344348b0308fe3a54825903d08220ce43b881e11656295c28c8bd1165e11c47764b2b896e053495c8b24960724e413a861b00fa18d43bf86e7286218c40f094831dda2caa580d60516a5295e03e8a4494873f1412248c9813e186c03e88c90c6a1dfc3c486d30df256c449c48c98c6223240cb87c91aae023489e933d0f52586c1938e7e9193027c5b640d38972034a233c4f92a2e119c9fc48c1aa4e1ea245ecbb3096a2f620ffc1ff259522b65ec84b711fd059626380b924ae0d741618165207920a657e847116151f266ab80928d4f024c7428fe90a1249e482e81d68a1b3f14922824482cb05941fb45078c3618d43bf86d31dae034480980d8887b2c045c0409f8c36027c03e863505bb1e2437c877d2226145a147c08d087a141c6df41cf81d636c207ac2dd01ea0a52069c4b5118502e66dd8bdd1d16582204fc0b9039e143430d807d0c6a1dfc369809f01a60a3c2da89671e162162147c9bf10e64c344f640d38a1a01f40e780b9013e11fc35385f7083a33848db409f8c3618d43bf86d30c620b0c04f896701a61f2452b40d38c3618d404f89670efa1cc43c287570efe1814209846f1052034c25c8889051e22b42c0943a905312242c790ae813f186c31a877f0da611fc6f688bd013e11c44148a56917b1b4c5298829a1ce532204fca4308fe42bc2c086a7082217ec04f936310522f7488746a788fe582233ec4c709120fb490094f6889f0cb41e34237abd62c0a05cc2370a1a01f430d86350efe1d34369844f017219f47788a548cfb06dc7db444f94ba231c9868b4e81730e1c30d86350efe16cca8b844f0172295c52a846f086e54ea05cc61b2a2e18d43bf874d27f200f427c85b30efa181413a81c91c4a1dc46658ba5017210648b4444f8e524f2c4448a57292e295211bc1cf0a1a08da1e2c4f90a4655b433c423780fa08dc30d86350efe1cfc262847f078a034474a8de908a6104419c951716b629745a08b631d3611c4aaf92eb0b3219f4a7b43c58c3618d43bf86d30c0a433c76b85b32a2e22243af8339096e2a4452c423780fa4d3430d86350efe1b4c06890cf14863d020e7c2370a1a01f488383c5089e4a44069c61b0c661df439887850eae1dfc39480d314ae294c52a8f9722c5034e28a861b0c661df439887850eae1dfc36986051dae53243af81c7007216d4a57828f261a034c59c8b4916a213f41b581cf1e6d0a3e45e88c1117e0a3c464444f878a24a403e861b220e18cc805877e839f153420c937703621a9c0e743c580fa186c88386330efe43fc52d807d220e132c7588b6882cb059491a8e06846f143430d807d0c0a3ecc2c7844f046e18cc3bf929119de071c40c8a5714aa290c1e247c9a61a2302227c44f255e03b407287c925c93ece286861b00fa3ecc11b86330efe43fe9488b690c0a52927d9c07d09061b8c17e84110b12290c04f8b6a9f3f16cc6f949ef894a4802286c50d16b227ba1e2c72908264f3c1e287709f2f0ce4147952514bd2d666ab87ac93df2d6403e850d032e27bc6ab861b085206dc319877f0e9a4cf47d949ef81a227ba778cf9714a527be30d807d0c0a18d43bf86d31de23b5c4f78a5d082613e452187709de3186c36987611dae) (ReplayFast.packedGroup 6 0x16dc7b5890d01b242b43da4f6b8b6e2714437c86f1ed616fc9694f6b90de145440a84c70c6209ac2ea8f6b09121652437c86f0b7e3144afa95f90ba20f6495e486fa4a21dfc30390c70ebe18c428a886f096e436449895372a0d436626383df289e459c9d29385014e3ecc2ca486fa18e145443787b52bf648fc44a50d3883a433e9f592f5219716e4b0f4a5794ae2232863c5150b6e21bc48692510efe1b9c85680d9121542b6856890ea16f0fec8b950ad9f0648ec0fd81310266352c2b5486f90de21b43da80d8a13f0cfc74e49d788f6275a840c4d32496051440f507d8efe1e2436986e70df2027a83ac3cf03fd41ce9238cc701a214645bf8411209541c606d828b0a424112837c50b03a141a60fd961484a3094472a503981b64c8a52bd5fb105d143e40a8a56838b143c0e24dbd8c2236f220fc41f2071417630391e8a09f0b6c97b419b8992066a0c9d57b032540fe28293308ddb12e437641e9aca207a2515c4731f251f964f387e5145524f613a8277127940c674f9013a3ca028a805d4671a252bfe96985b915fd3e3e2dc88469b6331dc6d8430b86163daa780cf0127c13ab62bb8937263e252a5dbc91d0aee247a4ebca9113ad2846174852b266e2a34928877f2bf62edc21a8a10837706540dd4307860e048c75644ad80de01cc2564de788e64ff26f0cca91bcd20a6414846f2c2d019e307864b1f1a1074548910100cd2e6e80d93e686c70cd41b14b0b8c1e18047c7844c94db520c5cd48df96921e2437c877f0dce1b4c53688df013e2c2a6e7c41716fd039e2fd80e71b9d36d62fd85f525512d1e20e84bf1bc103be266800d01de588240bc4cd168d030606093d0817702ec6da91f3102d071613e81c4842318b4661820f191e0844050935c9fef4e9c270484b8576212a6f0cb731bc13ede26e90ad2132429471d83952ca53ece1de84f29f5b0ef42754f9381b63e4c82786329f2f036cadb930c9eeb131405687c500d611fc07684529ed7174427981a5834a20f27a0d48f2619366693e8d989e5b2bbc9bd836b068d3c7e32d824494f729ec2388a689de3068441e4eed877a123a76fc6cf227d3b769ff80929d7f25144d28919093e2562758c41310bd3a762398dea9d3715d496a807c944b192490b4a21944a16cc5104e71823a13ca737c50b24d939b618f936127c938b62c485d297ab07ec1e78dae975309942e845858b0a2ea2574c4152be12b5e20b95ac954b2a9456b862315d12a96312862717a926268a38aa490c3218425b84b9131137d6ae589ae9b9b15d48e7807c97e3174490f936907ee014436245f39c5a37342f9432b865614e2514ca2917e10cae1958df49ccb58a40474e5789ea4ba272ac83d0b55382672a8e1e941713d4704482f905e12e425b8a0a9cab17ec7f3444f889e0fb254dca9908de2a6a6fed2b91ba2443243bc3bd22cd20be43b84b510f503de41780f69ba307ec0988d4a93db3cb46e84831906227b23edcdfd28220e843ed4e4d86a652fa717c4d10b724e62715c1ad15da2bbc02a894e9a534cac69485a89b7b132c98a4b5996b236f2714d36b0b99239e23688e6974f122432d8ba691d312d425c88e894532cc40fe8a289bdb192c8c747799c4a2b72218c7750ef24e2c3a8843098df14446378dec99032ae49bd4aef99020b8c94f8aee972f2e5cb218be88f6f1edc1d68e711cbd1efe3df95311c5243741c890d68f7f4ab43df90d90726434a714c39d071643aa5c2d1cd170922fe72690cb072a431a069c0d3117d2bb657682db05be2a62710c64b1d3938768648e4b072a430a70dc6072941384e1bf93a1265602840e14e09ac7616a26fbc5550b5537ce0c58fac9bdb0f742d74de1ab3212aa670c6532c060fda5accce11dbd0ea66f08b59075e0e8c1d48e5299df37b4677838f074243026f6d0bb1c860e5485c4de9a6564e8497c4de5a7ae3c7c1c78f209b9b0e841ca90689b9337246e64de196b237841d2839d1cd1378672c83ab21b9377e01183649b7f38bc838839520dd2d665ac8dbf073e0e847364dbf9cca0e9c87c424f8b7e57d41278c509b6316fc7fb4cf58a1214e2677ce4507123922670c3ab072a3b72665cc7726d64be25d9cbb31c2d2c066ef8b0127f6378229fc53f0a82150c84f453fa04614fc8174c2798ee2ae25eec01107012f5e62893510b292ece8118395204d2ea663b855325f12e2e72b8df71cbd2e06129820a8d8b16ac2d680730d892d6687090d9075a39525a7ccc926a60c4a5a0ce1320220e5480746cb809e0d9202ec2610d960172597d65321023d6c148902a96072e2c5eb8bbf08da2e8a3ebc7d71c42386c1c48e1c8faf1f5c1d08395206d1f5e3eb903e8be738a41c48e2a860f0c1c2f94b0187420e3c7b54ac3984e306c1c48c1e8fdf1fbc5614ab9a0622ae49d68e38959b118c84f4ac39c7e42a41ca909c8de31bc439343ef8b060fba55cd3d3071238ca55bc0a105e12ab670494431c092a9678e8dbb06ba132c73783f7009200245ee808f012e311c8b54a6fa9ee48049084a57a9ee1ea42c48e82948b13f42dd950908b215224ebc4c508a63dd48df93de911b275c44884b51119275e25c84b714dd218643084b510b922fe45f84b7169527463a687611f2a566c83a49cf8fe22ec425b88e293772ea425c88ec9153240425b8bda9137484c7bd480d9baa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48dcb1c425182ca44b470f819910620944178483182ca44b470f8199037620f4b1c91728b4b0b4435795a7017e470200bc165033a1ea482a846b09a2005c2d286390efe19de6b186768f3b331c4f34677921e3fc44864017811a4a7400b92d28b4b05940ce87a908d61854319877f0e9a415474f84cf0b4a24e44e88f950b720ce42e890b7242116960ce87a9225e44b426787371d3e0b440cc867720624b5c2d28e548f070094a174713abf6277a288c2cf11210e168e68e2f0f3909be26584831d160e120b2c1650afa14540a4826f00a61f8413781650afa14540a48053113a1444389857717121e0c6858b290aee181c66c8bda8f0715dc31886070a2a0f7c8358783116a2ca46fe86e90dde45d4328851d198d1e0e44288308e2705942be8515029209bc2bb87830e25227628881650f0615f428a814904de014c431857715d61f84235953911711e0e13785770afa14540a4878300a622741ef88a111962a7c07b8ad9286a2b42450caeb0fc2275c2359503159522762bb80532bea252a3c1c0530fc2229a288c26f02ca15f42bb851502921c4c28880530afa14540a487830aee15d444e8a5b151a16fc2e9901b04b64eea44ec57d0a2a05242bb805315d646f43f0846b0b72444452f47838aee0f7c26095f520d60fb453a833900aa29fa389c0530fc228fa288c0530fc222520b2c26f02ca144438992510f121be413780f728521e0c449c18105f11e0e5798ab1118a2d8409987828e27185431a877f0dce2a0c07b8a3b112639d4526467d81b65012288c26f02ca014c1ef85112372134407b94288a2309bc318816500a61c4c26087bd0a223dac8b383391c5642b4a1485fb2c8d145ea358e2f0ecd05960b289d70e2609bc0298615110a18d433e826f00a6294c30a86350efa444c44286310a2a145c5bc85b91139227e27b915c913b55ac5778d1291030dac23884648a2f185431a87890df21df4889877f0dce1b4c13788810a2e2d9457890731d2522064508aae8cfb1e2437c877d22261dfc37389c51462145c51789dd146d059630a826f00a61c4c52988850c6a28cc3bf877d0f121b4c37391130df219f450081650a2e18d43be911304de227477b888111be277454c48818efe22042378a9b20fa227a440c729273637ac44c85211a69059631a877d0efe09bc30380d3046e1d7c51c816501b2148428c843e8cfb1e2437c877d22261dfc373826f00a6294c44289d3110228c433e80550a2e28da33ec3390cf9294e32485bf18a2174403b822d223528ce13780530e26221431a89f30f121be43be91130efe1ca428a81491466427c57688df082e28e417b825b0ba216e4ab54a3996a22aac51ac4f71e6d28ce31a87890df21df4889877f0dce1b4c500c26f1402145c4504a0d8b2a1752450ca9d013e2282500cb4b155e4c3446149f38f121be43be91130efe1ca44e289d3213e28cc28b8a5293a71e2437c877d2226295428b8a34938b1e2437c877d222628e428b8a58910b205426383df11220fcc43ec085047220f42e8471390fa09bc30a87130c6a1dfc029888504de18d44e2877d0dba444c4e989f3139b4c140c58766910b1d342db95fb1de62214a9e487d8c2a1c4c31a877f0da627344e9887d138a4c34506451184de014c28a84c107be459c1f9804b0a220d924e6c5b72bf62802389c71304de014c16a8dbc8e27273438949eb891253da4e6d2510f121be43bf826f0a2a18c4029883114ae3bcc24487a929ee063c2688cbf0b72174412d82fb122120c63f090d88e27131c13780530e2620c4437c5bf0a1657d42e8873727d60f648bf8ec88e2709bc02985150c6a1dfc3be878922261be443787131de6273428b89ea90df0f7c8b38ea10a23144421190ce906309bc029886f0c6a295c3bf8ef715ae1ca477985cd0baa16e412d8cbf09a253dc82a846b031e4a1c4184ad78a2a18c42ca486f8c62145486c426f90de15d487d886f00fa15f42ba851504de05243f08b9084df21bc56b886f00fa15d41ef84c10baa09bc9c24ad780fa15d428a8709176e21847564a0b8b722742500ca011c4a28ea448c4c107be4ef42f393eb168620f20d2cee725a606942e182f12539221620e83df1a2e59a419c80211416148a440c607110e22144488895111e09ec56b430b86161ea2437d25110de22041678ae10f092bfe1678ae184d62bfa437ce5710de24e444092510efe1b9c57080d9038e05c40fd8f8312c1395e44092d30b72344c16b8a1383464a724f1c6fb2355275e1a989d6910321bc75f88810a2a278c8708e5714423bda440cebf10de2204928877f0da61df44f190e114263c2c4e995231419284e28a89c716e24c34a918a12a1c349443bf86e72bf624e424f8a3a93c7278cafd8a4c910321bc928877f0e9a220275fc86f24a21dfc3a690e10b72431c44092510efe1b9c303851521ce3afca32813324762dc2873d2510efe1b9c75f84b71de63bdc2d989e6910314543da93f9127257ec44050e1997e134498850c7902a131cafc85d1270a0f5c8b950ad86e2433c10494089ed7022c1ab8f029caf286c25b887c90df395c16786491a6221bc928877f0dce1b4c499894701b2071c0b881fb1f06255498688569caf21bc928877f0c0e3dac3af8e572a96541a72bd2510efe1d34a9e8a01083a433c72b8d169ed749443bf86e70a2a) (ReplayFast.packedGroup 6 0x3dfa5bbc7290da63c2c5a0c4b920e115de16d857725fe0604a1448cd800a57ea44ecb411c220eac1c88e0e900f02ac89c409f8df21b6c377809e8f7741e483d8e3120be00c41c79432836706cc48247439b6e2762338c2db2b022334531456992ea0b6c4b1455da04e425c7d590aa869b26dc4c2886b276e267a151c58f054614e492285d0854730e42e8429f974216ec5d1427384ae0a8c2ae8555053215a20e8c7251b71021e717808703b618b40e842118c2a54b20edc01700a50746043861103b6192c20e8f4f1f1a4b9c029827304220742139c1db1f1a021c7a78053083a4b9c2fe8dd5202e1d0a0edc1db0bf613d41398e15202e11ac6fc8339053e2cd40e3911f0c710a7e2358087053e16dc9f8429f88d652c47ca892084e7205476382d30f7508461a6953483b708449738087099a145466e8089100e22741398b77053e16240a0961b23a2076c60b8671053a5052139c4cd19ba08449738515010e0224403889d08d6184430081d104e609fc1a68f9d1f8e0fdc068816b223618e43bf874d0da60a1c49c82e927f10a7e2668cdd25ce1454403889d053e2ddc2aa85d10caa54d41f392451dd2305a5bbc6c9024635a214fd1610a2a201c2668cdd0ae617146238023053d201e3088025220207b44038c4722c217142b948078282586c8f388068423021c26686110a2a17dc2ff953f19ba022488781ed142241ac1084a11a7263292108d53f099a337488785f70c22586c108880783b207123ddc8072bf61eea043c087011120d63168a20810f142c70f85bf2bea31449f583dd106a021c65d8a110b1238da508c61125ce2842043c50b0c92144c0434835abea0f7428585bf27d6387c324883516ee021e169808700fd38de2f88e6e9c5f00140444def9c6e38f424b8dee9c57407c718907b1f864212712c07d1ded384e89185d09bef15d491c4df38b02093a3fcc5df20d21fe26f2c3550125377e63b91c907d9282e26385d50ba215d45054dc7839645b26e2c60b1b8d11ee23d85649b834b0caee8db29b7b154c9b54db9871210226d8c48d21e134d67b08f649a3f39141c88e489a370eb41c98e449a1700346ef4ceb898e4c525facbf5298d33663158644984f37bc7d483951f4d2f6e7668db9072a3b3a5dbc38121312e7636d8d1a97234e1c145432988860ca41e34b8b800a344a5c4c5a70b912d362c4856e966312e48724ab5956a50d459843598bde36d2073c35901ce14d25a5ceb71f123adc7538ef895272a4c86d4b43a31239ea0ead181024904be76a802703aa04ba59fc00f03aa0d840458c41200d2a4e5c5839507424352284c5092161293682a8ee11cca00441b09211149a452226dc4b909b51cd620984b90f421e8c3948735087646a4549487990f6134c43c4a4da18e29342e58fd7062902ce19691c901652ca62dd85b52b252c2e1ef9668960b187ca84947f282d1ede3db90fc86a310745488b0506a23dec5854af3990e472429a4ad787f23e1a565c50b197637da558c1f32b2e06f2557c34f06c23dea147c2d324ae065c1474aab907a173254fd235089d2a7606d89929537285406d8882906b18b46288cbb10692a664c584b513412a3626094f29507187430f899a94ff137461744318c0e10c2412c64f1266262c4cb89ab12b609dc4124a759272072c4904a718c56183459f82ae94cb37147878f112bee3c3252fc1331511295e6f28dc894ab13641eb94f2949b12f426c84ee947f11b451d4753882611b43a9482588262092448c2d1032a224251dc4130c461d12468c8d10ba128e60998b08946f132c1f64371a5ea4fac1b895951f1520963118a328e8703e43a145c3a7d64bd42e085c32b2a2092519c6072441070e1ec81c29463124c9f34a2fab0a2d32512ca6508de11cc4bc4a219b6257d2508c64920dd1ac67e286b100d528067e283f681df071c0688b34810f021c07749f3907a4b4a4e9c339264d2716005801f06ca3fca46fc4c71fce404a33bc07125c5022600b867702ca014c324851511be023416993b501124a5246fc07722651dae2ba824f0fa519de00b80530a2a19dc2ba857711be2bac384893708d62edc6e0894a8cef1454318801700a627140b288df058605243b5861524ae065ca3b87a909a211ac319877f0cee27ca4e2c8df1aae059246fc515002e0bac31882c303b20ba407b8ff88ed731bc1ef944f2bea3f142ca876a919701141b248c586ca1b2cada4089899e02249f94207840e0d6a45ccc27016522d61ef92189143048408d933c8afb54045384017802e15f428a88a10a960522450c01700fa15f428a81490fc22e7244ec41f2a8d1f96a4391c08ed7384c3f74017a4aa005c0b282d11a6244bc0a080eb102e0f9c6fc4251a21e28920ddc1bb1be63cd20ddc183030e3d6a00bc165032a059400b826b253a4b041ad401782ca06ec8968016837706540b241b98bda50b200bc16504a2005c3f285150372066492a82d1112244bc2678631062206ec68f85c50b9a533c3b58149113a22d44508cc9004200948e0836525ae2bd2450c8a1296d22d68b08ceb016522862f6814107f215ca44ec3d7289e4aac9a2848f02be049a3f2c01704a21f9428a889d0b6e28823f2c6150c661dfc3a688a127f224e4afd87e491431454174489d8a2a18549b28a10912303a4ada483187be020ca2744df89be)) (q (ReplayFast.packedGroup 6 0x18e2131ca99140612cc3de912d04c620c441e93ea84c7280c54c825f0966098c325881312b626ac28885bb0102193c30b86350efe1d8441685118102193c5f394ef1271111e54c8081164e0b8c12f8a070d561e845f386e7093d098e897826300f90c3e5018a990c9612cc409425f84be0c3c547425f8966280c54c864b1026097c5f4830f94062a6432594b884bf12cc50182d11532192c6a08081165a072c896912f04be15d4ae2837117dd098e896837084bf12cc54c8a03225e44b42e184b314060b4454c864b1a8237b40408215165a2fbc0fe82630b9e49cc12f4263810208545968bef03fa323c12fc1d919e5052611387d90d85020654c814914060204223891b09661ef415d808d05a205dc13483d72c3505de901830e8293111c48d84b302ed020648d84470966052404081778f7a14420a4c4471406246c3cb814904be005c45e408192360524223857d002e2b8c3108bef165a0b8c0bb8575010204c491d86ef0f4e156433141778c9e280c48d81770292111c00b8ae31f0607ec5aa417789f21ba4375874f0eb641249fc408182922b8c2598a031236023422382d1010205dc068864d0d9e098c1ad93b503f6071c5968a8f16863e0a367c6cf2c3515f62238a0312361e5c0a48be915ba01f42be464d888e280c259912f095515f60a484471406246c3cb8be9032a4cf406891eb151505260a484470c1a280c1688b828293111c50184b3290a02342be814104d616c4a009425057a0524641457d84d6481a28bc17703f651e2223c57d123619342be891b0fe6280c04685170c9e2be4517861524a21dfc3a6876108ce2db41ef8f032bea0ce42238b6a95f3256c2be8af912352c860688f1495f3280c28b82cb85a6494497f82db0efe1e240c786e70df2589c16582f68fe7280c071851716d22fa459387f315150b2e12d813105960d6a3f9ca0301c651b413b86390fe6511c57c87888a2f145c326cb6f14060b4c2598a8f15862cb228bca03096601f428b8a2f011a0f7c1f94517800a280c28b80e3011222f228bc07d000a280c071808915ba145c59387a10dce37f22cec00528510b1e13b82db0966193c326861d0b7613f49b782c70f421b9c3b889e508221672587c61f0c2a28623f2c4f90c9e46642ed82c6836b4ed40da835a8afb183450184b30fca2e0c992864b0afa2c84587457d940612cc992864b0afa280c25993250c9628bc567c2db159d2e0e5018ded17051f9650182d312351aae31082e30cc61e843738f831ba248ea353c1c71d350d2e259864f06965312286c46d23510d5695593ab28110d3e5d78b1f0afe2a020fcc3d907e5074e7a981831f4504de061860f22be44fa061c5f526e2038c09b82a70a6e14d41aa966d0caa030c03587cd012a315c12040c38c961924a7c81410186319460b41378ca604dc0e985332911074e324813722f2038c32a85f50a720d541a7850d17fe074c1229415030e1aaa0e9c07107ce0214117814129a630cc8918187185d04de2fa8655026e090c29c823d07ce491464441378ca614cc1fb808501c6194c2998ff30bea0fb40e9813717fe30cc1fe81f9030a1c720e9c0e3243e534a09bce851f89038eb05808d099e0b4c93c8ebd19ba038c0bb8b3503a604dc1fe94c70d4d038e7e4834f099e33740718bd5025d04de3f28e91026d1e5e3cb8bd58b1a1a9a3cbc79716ab09ac1ad4797ac161e5c12990e295fb0b4c98a473da09a1b4439e922b25922f549684837898a20da57cc1c70df253723d7c60b0ca21bbc65b81c711a6364c12d81fb0f5d2b3e56780d1248e1b44369922b0dea535c6c94acf899e0234169933d02ee063c9944acd883a2c2a561c2db011a2b0c37a86d30dce491ca3492e0958752cc938818f04b6589c9da813124b92a6e3049150851f13246e18d57051d2a5e32584c11fe9039e049858f01cd28e6305876e809b067426482d102da01342ad4a058c161d7a457d0b5159a3d7a0f8ce1d03e2347a455c55504ae4de240cc8ab01b62b3a38dcd351ec511de22c84768d9342a49b394271da51afe01691da88ef0e2c8dd870f0e7611da19bd5bd00f10b1616283371c060e447024337872a0e647f242c59fbe37fc1d58fe083e30eac1cc90c083c3124426e41af953627220aec1d92b9a34220a4c0110046007c01286490c96222c0a481e1181607c40a08c23282a475c55b8b552382303cb0381af0f06471c0ae8259224645bc8f1415d842a303c61985cf15f214cc35f8c1b0e3605720f8c64b0c920044011802522c20cd456141e1999207c412b85d0829300444458c1712a600444458025029215d40f08c0b0c9617d42f686490d92494c65c9415066e1c746079161196a4dec162856f0a8609ac09e81fd14091b26a74814883c3332494181f082930524008888b10320784364858712820044445898112a619244c185bb05c635fc15b871c91173f14035809723ae338240cc64b10322e5404988dd147232ea40cc5ed0b1a190436481230c8505263258649002218c40a4807d012632ec44581490c62024c324807d19a22a5c457881923d6071c06d88c915f93346318814901263344099885a99a3192c4bd4cbba3f217d43248bff19a20a8c0358581273d2066928945f0efe206454b4ca58c420a4cafe919c9747140c2c186292ad23d44050825706fa50fa5d0ceeb1eee) (q (ReplayFast.packedGroup 6 0xdb2001c00306d9011e0238ec08007000c810804f0222385c7319026809f013c08184f10259013e01b8f551932409424881530006408408890271b82385a001d027009e408c08190290722089c3909231000640941f38ec123be031c70b4227809e408c081951d2051000e0819029072200dc3869231289a116422e849f20563d2470b80fd23be3f040018ec083cf040c81483ab0c99013e0819029204e013c70b83ab198a079a027c04f00c60ed403541e7a04e040c625902882cf343c6888d6c82af409c5d983ee819b09ec3904037806e3b04096816b1a1e344488d4037825a050c01b9021018e385c06681e7099213cc7988f77176503360ab83af1f31031e1138166806f00dc81481190286385c8ee9026806f098c7a480371f3205ec07e8fc0806f098c7a48143018e408c1c580370f220de2063c1571f8201bc1318f49017a343c688818102fe40ac80f83ff268a031c15580e92b3e0cc4066880c86db060c7cc4263830605f47cc81571f81054e0be8fc0825b054c07e8f4902a60db4810804f025a060c7cc815722ad054e7e08153044f03fc1314153a04e3f04113902b06da40840a983871c2e11d4001864d1d81000e031806d2aae0f9c81284070e421c7c918871700be48540018feb07a608c44228561a24611de0bf901e88eb385c7e08153070e050c0f38ec102be11260bd8f98844f089c8138153070e03fc1f7cd491c2d0db61b6902b0b860db481580fd044d0ebe07e825e86db0ebc7e0811106da409a1d7c3390206054c0be8f4901fe0f1c1ff84e084f732cc70b41e780561e420a9c27b0232385c0a99021204e079c8108c7d204d09ee814812d2afe054c810806304f6409c784836d89ba124470b905b0d061bec6d9957d204909ee81586312052054c810806304f611dc64b902307021914008862b00d6381a13dc11101fa385c7a483a508b625e20a9c103025a40a4abf81532046409c1c88979093e11747a480fd19b2381a081c1151f82040c131c17d1e91077e2c694c70032100c1f7929682a704b4027806302a601ac0ef90291c2e3fac94d868d0e4a312c81341dfa052018c0ef902d0f8a385c1d7897c82a7054c7cc810304bf060c7a44153825a013c3cf806f017e4b949e884cf02be414a096c0d10852409c12f902904c609ec811836d1e9211242b08e170ba60c94075812d14d223540c786c308ea1cec344818323be485435181528d87116c6d1902a8ba715842bece17204e398c810456184c6018c784444980c60e741d590211c2e013c035436d84be40a4813836d07560de607f8e1686db097c131827b20460de40758c7706d90de66d38a9122b50db6812902b23722e3ca28945884f7097c81490270722098c4bc845920562d1c26e426384be40a4813826306a640841b69023078e127c13d436d87761aaa13dc25f06a6408413183872052409c214836d20460eec70b905b04f61a221b6c35320420e1c12f902908521ce213dc73b08e9098e12f837904be0d4c548826309961b8c2f88c1307d9098e196906a84bf120c81384492042079c21481191c2e00c482d86850e021f2c1a19023063a31dc81241e78742046470b416995f60224a82416782223f020a3cfc102ce05a46878d110cb903167f185d280c703140318ec0818b15840628263204e02940558ec11f82079c810827b0286053c0a38f131f32097c64c90250922278c6d9427b814a3b0481381e72042098cadf8d4c83cf079c630902283cf409c0558fc1014a3b0413d9029018a098ca8e87210e3e1c3438b92251faa3c4c0f3800306da127e22e80ff1e91079e0528ec101563f040f3849e84f709ec03185611d81127e7ea807927ca127a031c263014a385c2be806283a3074434646ab9cc6385a326cd4523bd15f634687250af9031681580c51d82029c2e1c1811f8115f613184098812409a062d02b018a089e0c58f48818b40ac2ac8fc10156061c7cc80c51c2e00ac13191df0d0a489411345619c2e00ac813826323b115660c0902a84c7409c04b838704c640a41ce839120423544811449f9e26097c8124263893e025c13192a72041098e81383a11c2e029405582631d81127e13d8bb2888f04347a4427b814a3b0481380ab04c73f04af28fd502323c4a12fc143028e3e6405f8f54844f01e40a181388103111c4ad8227010209ec84a81fd0dca097c37787a704c6096c2c69316861f16e4a354227844e0c3a12fc447051a097c2ac82c780a626ba131c95b088e020413d81fd0dca096c84a86eb0eb61ba43a782270c9e2a2c27c906d0b72173c2ba82630a4909ee11385591271089e2ac8561058e111c4ad827b04be1564040849f16d207f40e594cb229a1b5c2ba86bb0eb6089ca72906c8ac326b4163895b088e020484a86e922ea098c66342c784be25b4040895b0ab22a644d682c71886530c4d545599532111c4ad83df05c61aac2dc93990b5a13440fd919d24d63e0a223c447128d127e12f8b6c888f127c22394de893f127c00289ae888f111c2ba849e8a23163c049449f84be26bc4ad896d05b64bfc0c0859c888f15d42c3858d04c620944d4430f94b6097e54c8a0305a2020410a825f061e37b40ec8263057633e2131c081042a0ba212fc25f002e098c5018a99010218c432582d10ac22c9c56e84470b724d7c03e8be7093e48aca67877d172e) (ReplayFast.packedGroup 6 0x4a921dac4e31eb20fec09b429f853e22ba0f5cbdb184e052c42140e19e9a253c2ae80e120f60e5471540998132026c2e441c1acc207040f581f99de217420f5c3b50382131c324860f241a141439b917e8383070428287370c1e131c98a864903f208e40f480a903d614e41b0808e876b183c26393150a0a109c11685cb0b5507e626381f92cc2141439b80a3098e0fcc1ef8ca920a907060e084c707e60f7c28290552952138a0e0c60f098e4c5428283b526023a1481f85d50b1a144429c83e7270a41543d485af195217445c08021161617c409c81c120ae4e047e283390b7215d4268846b27a20b541dc8dd313090ee688584d108d619241df80cb1086309c6fd814507710efe235893f07720efc6e9834f154a0dac5988992877f374c4db43b99ba621aa1dac5d50b1a144482a860f098e4c542999167227a08ec0248ca9011d0ebe46e8b0914d648cc5ca437982661cf21b7c4e909ca53da1b6c2eb19021eea1a2c35d06a616521a1c9e905b627ea198c61d16510c76299858107ee012473242ab924a24340e5894884f7122c3d44263ab9a33e212fc3f32c524e120c6c41f0319093625c8f9284272fdc1098c2c844f22fc68d90c1073639220f3c07d2a2d07464c4835d099611fc076841f01720fdc047949b146d060e0fe87e482cf140c29a92a71efd055ea68927082a723cc1b588dc828f25d4aef8962825b3d6495e4129887a152ca364103899e0b4c046851724ed03f6323859300d6003402080fb025103868988e40819b0a9c5d140c9826648ea063c2db171503162c090fa817b01f4aa9406387664722023c93d050d00fe49189b912c657345f6893a806f2bdc8414033812a093434f4003808e00fc08180372052409c01f8033204a000c789902100760c741ce843506861bfc38286fb0e763b142cb8063077640b403e847880c700cc50b4037806e047c7e0403f806e3f0403181090006408c81480bd1c2e0e64789802d007d02f601b8fc1020a018e81180371f823d240ab806308ba047c814406382ae3d2401990252046018ca2680371f82047c05e40bf88063f5a05ed027072240a2031c0031e2600cc812831f00c61c2c38787170d420f4c215818b03060624146902b1f32407c03791232582211201fd1d9204d00de0c08477006e40a40018f13204e00fc35f8e16807f031c76080372052409c81580031e2600fc05e9023018a02fc81040c5806e40a481380632056031c760806d224640bc01f80bd204600cc812831f019240b41e080c4819303249a440c5818e0312064c70d01f902f6031806d224640bc019902507fe03249aa9019081a1c8c6578747204216f419283b5227500fe8148387073a0e448108da7204500de8158037007e02f406380c51765032601980631bb64d5442240c59f8a3b0205ed02b204e000c78980bd199a385a05ec0bd007e018c3e240bd8066409401b9023063e031405e871f081102f638b8033204a07841e8403f817a00fc05e80c58066484205ec3870066409401b9023063e000c7898063077e0ef470b902d005a017c009868323fe0dbc2b0853e807f408401b9023204e00fc1e18e1700f3074482d403fa04200cc8129027204640b46dc87210e3e1c3438b85631b6614fc2489236806f3ddc8109027006e0e1c1dc8c7d1c2d00de1ff837d00063ddc0198f9d006e0fb4260915a8067409c0199023007e031463b840707720332019c0791f8211240648557204e00cc81083892056101c3908cc50e1a02f470b40c980f23f041fd8558817b02f47f640c5806640841c3838918ee408a03cc07300c6409c03c902307f2028c039803f204e01e481183f918ee0edc0848f49018a062480f40c584b2031203cc033204201e470b905b0d1a1c940198db9204101e608f803e806700fc0018f1307ce3b04019814f02963f047cc81091e92062c064902a807f01e476083e70afa01e476083e72042409c81480031e2600fc81180bf825a20e201fc0791d8200fc04680031e2640a41f39021086a00ec813839d207a02fc7cc80b701c23fac0a38d3d119e1a741dd8707205a147c1a2414780063c4c0a28fc1020a097a070c0791d8200fc1f48166807f000c03c8ec107ce40f481080631e2602fc7cc80b7204e00fc0478153028d00fe0018f13205210d401d839d007e012470b8feb20b61a143808697068a57a40704153889202fe03c8ec1017e40ac25281e71e9247dc0ac815283cf02fc359902a825b1c0c07ec7212a3902fe03c8ec1017e05642e140bf817e01e4760902909a2000c78983e7204240f421a94f711c102fe0a1818b24b23d2203cc0031e2601e405f8fc080f303f403c410380c6323207ec0031e2600cc0a1814b1f3204147a4818b205612948fb40c780063c4c05fc14f006501e681480031e26385c01691db204d00ce81380031e2600ccaf28078817b116423184472051013e2ea8c390a6d00de0318037191a011e8138e17000650e47894037806e408481386ab077231dc90840378f52408481386ab008e00dc7a49021204e40a41ce80031e2610d463b8b7b08b640ac27283ec808f0eec575902c806f00dc082857c806f39e42788fc1204240a40018f13086a21740018f13028a3e64263939d07d9000e09680370206000c7a480bd204e013c07f8e1703ce011a027c4c501fa13ca001c003017e)))) (q (q (ReplayFast.packedGroup 6 0xa2e25c8f9681eb189c07a4199812206620d2c48b09e503364be81a5088a03320d2c97d034a259442d80cd0f162504495828b12ee064606d81911ee50a2e49581a512ca03343c5829b1282122c262828b1ee63b5c0c786d109da444c9c1428b819a1e2c4a081a512ca0a6c245885b01a24c6c4bd8979096e42020d2c0cd034a122c4be41a5925603348d1894104ea18841608eef0c8e25e44c085750b1a25fc4be81a3034a4f64ad18a33082645544bb41a580e625fc2db85b3122606944c1424f85b61fe2066c0cd12fa26141278005011209ce039897e849f24ac4c2925112ca093c42d907d12a5093e4be8965130a065c92b9055144a13449178952826f16cc23340cd930a24ac0668575000a01f44a08017049e25fc0398dcd1d360d740e39047293d0336066897f00e625f2066c985125649443bf95fb122609ac4be85150baa282c2e885950b7e260a02cc02f00b250da05cc97f00e62af2026c08d009900de2c880cd026e0314499825f006e0b0c714827301722b7c5e48b6b05161214a2081c705d643143ca428b95be097c5e48627018a2dac4ad89330c16262c209943b0dea1e8418781568173097c0628933006e0b0c7148273026e02e4040898b0516188c3128ad08517256c4be8e292c1a251c175829f0c1613d42ee940f0a6a50ec0e383390dbe331c14586d908d657544cb429f932e104c51f8b7f06721b449b6853a817324cc062825f006e0b0c24280b8853316ec3b1428b852a43144cb427392fa031412f8933006e09cc09b9595044e048c3e287be84e7334c9ac85ce826f031407b40379daa07d409b89af0c8e190c2f7853504e60bac07b8037135509ce1d88af2826f014c28292d5038e256c66386d1245604dc2d780f7139504de02992d5038e473c4ad8cc70db61e2436c872d0a0a583419c8e8506ba0f7c694898b0c2a0bac07b827301c604dc57b863484e70de436a8aba84bf031449985750b1a160412f89af00a631040e380d915be185c31a877f0da65834142425f8b1e16342ba852d0a66097c071886284bf26bc4be930103dd031687d858d018a26ba119c53307d605b2062c0c521f608cc5ea886284af11cc4c54233a1f624cc119858f0aea185c16780c31a62262c0f780db283e2af2119d0fb046624042c787ac8467163c5cc857512662b7c28381ef810228ac4c541eb800a0aec2d882d72015077e099895a819b161c06694ae83a7161c38441c18a22333c049415f883a0b647818d1702be546a0c2c1cb03fa331ca1186d1245606146c9412f854e04ba0dbc0db1315059e002925082c3160c64b95251efe0ec41928ba327ed051e03e89b682772264145413791b23a7447c40d381b62a6a065d0590a6d02762da8e2481334afc2e8408f836e0b6c414407380e61ea482a8815098e0704307808f0b1a424ca6381df0baa0a9c94584030c7a0df42e493af2a663bac0b38c65053204dc5ef96030139023e3e4807320aa131c0e0860f013252bc0478e210cba17d4061853919ae097a047c1c100e6415404c94af098e04ec12f833301a658a41fd808f0022311c46f8fe92aae3c743d483611dc215d401492350caa442c23584d10c1e0b541798a4d04ce431c15d80cb021e09cc2dc8dd3130a17cc67787d7160201741488dc91032290209dc1c1013252bc06996290caa3fa403987a920aa442c23584d1102a131c307821522b208e404582331f8a109c2e885750b72100c2e4912309c6095c0a3833906ba0f9c29683550276203c30086131ba626dc9ad834f03a619c40b0866914d61cd453b41d3966e2c1458441618ce215fc5c28b05177d051e29c85fd0bde24fc161836c81a70264a57807320aa205426381c107e60fec06992a524be1742069c0991fd244f403987a920aa0704a5784c707e60fec94b8575064e40cc88584d1102a051c2e890510b72448c1dc8315023632fc1a6409980e6415440a84c701a602641f9913d07f614cc2ea8137028f45cc16a409981a6131c0e0823b0131034e0399055098e07043078e210cba28240618099a43e0c742ea40738382183c04c80d300e6163c29984c7227a339432e809301860c7208acaf502422ae2039c0730b9a4a2c2ea84e909ce0264307813722fe06743b9921f022a0fda09bc23501c3030c7fa40738132183ca7b84e51d0617540398f19241a197411a816081a7163406985350382531c2ea811501c259bc74194f6822b47f40a083fd2c0503862c684e909ce175405794c70132183c6a08773046a46b2069c58d013217d42f786410c8613a42ea928b1a8208d49ba409981321634245932081330264a7b81a3028e02640cb818f08d6047c2748121021211fc08a8c171fea17342c785750ba2096ca5781c10c1e205416a8265254a08e46ce813707f229541fb91f7067203841578ab10c26074c31c92870efe034c11b872908722d4c59c8b4916a24a040f741d3a6b60d3c0f5829e81c3014c07089b6828f02640d181a1032e063c1b794f7023e0484084847f028e305c16a8ff4828f52bca7b846b0382183c2138d9d0aea051c029863906b20abc35b877f0a721c4412b88df0e520ce491181d310c22b1cb1e41478b72051c4db4099a95e068c1da81c101323a0c2ba90cb136e16e40c781478c3a051a1dcc60f257e0b5471043b5834617440cb860f076a388426c82d5102a) (q (ReplayFast.packedGroup 6 0x575a251c3ff213a128c85444ad83163d72251c7c52122127e1c480cc88f70c5c8a04479953a24ea23bd0b30a86426a23ad6690bf616ba233cfc92c361c642e6445b8b722de2081c0d1020506d6267826b25a64c540da445980e60312224c073126510ce0738080884f38bc213442b8672057a0e1c0a10385109eafd893285cf0b9c05143a9885624ca1a8c3df2c1d0d2e52f8a50862f4a4c1224315982e1b1c035430f884e24ca17ecc7318ea1972144c2891b4503f616080fc85130ffc892858b0eed09ee2658a67089909ce78094ca83a30d940258244838b128c8e483a8834b19b444540fd834a191c2c680fd135203f432381d1038a468c1398575128e09d4aa5891b051216dcaa842738b620c3c178421185a256ba0e8c0fd288a26aa0d2c93301fb468c0d18e07034a468c07e41c58c8a03442f88d7d03a2071207ec4bd2712378407e41d183a2079e0d1827a83a324cc06d91a310c60b440ca8e07062e02b407e41c5a8ea262a0d0ca3d01b62292094cbd3156a2f8a05ec5950b7e2f5a047c129011e4554033c06700fa3bdc04780bd00a611ac0d08b5d02ce1df4a7b911309a24f9c58e41a1811e04a492b8073017a014c2d98b5b11da059c53e907d163506360d09578817b019c05e84710c3204a4047807d0c6a06342d989d704e50636094808f031a275c5a2418d9272023c09489d724ae236c83e8b068253023c235807d0c62071423786190252014c0c681d116062d4c31a87890df2143c3d48bbd031e13dca73845883a306340e280670b6602f20c6c12900a6023c0e2846f031a11ac03e843d1776143c5dc84fd0b761162094c18d0252071430c806700fa3e7c047863103cd07160478631038a07440f3c54b160507460c681c503a2019c71241d18b6604a20e2c63100a60634047806700fa07145e88b03175a24e40b3877f1aae2ddc47841c588d63bdc0b385b30efa10f4a7b91130a1e1344a628bce831b01cc047d5cb038a023c235818c838b023c068806708d601f45368a7b264616cc2239357038e1da20c6c6e30bee4cbc1a9841f099641ac69882fd1c9a311c2c4844f24125092047c46b00ce01f4047934d14da111c8a983392079023e047806708d601f42b2903d131229b419c9153088d023e235835d28ad019e108846b2bc2019c430818d00ce0844235808f0c3211c40e281d103ce0ce453741d180fa236c23d80d11272518445d41c588e201f425b81c5172611ec068893928c22c920e2c4b700fa186431a877f0ec21d34238842903ce4fe401e879303f60594235861903ce0ce403e86350efe1d349fc81c709661df427c91130f0a1d5c7f98ebb038a074418a8a8683a3193c7c08958811f0634033864f00fa023c27c885f096e18540f3863506721dfc3be8a791f022c620c6c067042206341a5835103a223b21a8c34b096e07445e1434b91d22b120c6c067042211c40c681d113ae25fa0c6c073139d023e47884b71789019e235863106a2019c5818a91011e0634238835d17a106361ae897e811f0594235863106a2019c5818a9106724c6c068864f00fa18540b3877f0e9a148c2ef94311271019e1a88211096611ac03381650c2a079c19c8a9108d653dc2689267011e1672033c46b06a210cc548841d1f1a184432584b30892014c0b3877f0efa1d84889834b08b6019c880801b0319116e1ae897f08e22f3a224c46b042212cc9334433842201cc21e435188d64cbc1a8843308de1124108846b08b601cc2878bb888b7084403e85bb09fa11642a5805288b318640b38cbf0f0a1164a784449842201cc5dd443386a211bc0b2899102ce1df488987850eae1dfc108861908de12cc235807d03ce0c5419c881529ee143c505913713a21344589825b22e63d2c94043518422193c235807d265e0d444dd81650c2a059c3bf8761089210cc0f383392422143c1e794bd1755112647884b917590d46039821184220204235807d06a23acc30c847112663fbc2b280d1286209dc4ad4351810212cc235807d0c963e3498d8a9101a20ce42248a6d126647ac88293dd088e4d5c1a881c70c262e42224d32f01010846040846b042203ac98d4447aa3e25fa108c2112b420202215d24712b508461088081096611ac53680eb08a6185419c81e701020d74ae84211842211ac75984711fde01f465f8903010216ec2154211810211ac03e821112063acc30a84710c6a594c3c2877d0eae444c18a842b85fa1624454421188560204259807d01c6023422495d107ee08445e5442b80fa489c215844712b60204373844917822f2c24982cd1265112623895a12ca5111e04084b308d63acc238965306a610e617e8e4d0b122a7a215d5c91435109e663895a881b4b840a29246881324e403e93f88037008400d8ebb1a150ff631495d887f3186c8ba878129921a9c31a43ef857a305a1e2c60b11a632dc328825b038e1bbc4e5823c877f16cc71243b989c24bd21dac6290c7a2bcc3f743b18a0a293a1b7c98b0c56469c4d4848d01020334a0194d90e4e26ac39884d70a190db68f687ee86c74d0c76b42e1899e05cc3578fc505c24d146d843618c36563a1acc5b71b8d0a7e2f7829e86ab503c76e434f9c3e39521a6cdbb1f350cae307832a864b16cc1e2431d831248b218ac61d14890c1e18387be861f09645d4429f8bce36d214dc4ad06c5) (ReplayFast.packedGroup 6 0x1dfc39486110102183c4c593cf178d0c863088081000a059c6ca8c3518c636943bf91df13161ca434193cf23fe0c82134c2bb04d2098a202c2bb1acd00ce01983d70cae1c241968d3307d900ce019808f00fa359c6d582ad8242043c6348cec841f183c30680772b9a076432b8b9f04ce083c6798a29055a098c18082bb19f62fbc3a18185165900ce01991d50c1a26ba019ccc10bce17940518033252d0f5e04b8aaa80cf019c03e8daa876b347402c8d0484c7183c30681d904c50ebe32b86b08657183c174431780ee0bd630682c30c1e076467c87fd05564d6416f8d4e82bb183c306815c85cb183c0ec8d611a0a0c0415582e51af10b161d08d86854f05f464542a585b61e6a07ac6df01e90a8e3af86510f4214fa14cc6070ebe1b7c16f930502fa1e6a12fc09f0f4d091613b8ba4848713642e642379de255e2103ca532af23bc45bc4193899e03a6169808d15fa081c03b85e7276a0c5ca54819301d249ba103c265040d034e25c80d284630b3c135884a84570b4c5614227abea128452984dc834f27b429881a6841724cc0f788fe840b498c44c40b9811202e20f4c82f111a57ec4e741d18a0213fc33786748357186c30b958b1af6229c55f847304990586174830e81e3542c0e8400b80161fba065c07d138e2dc443f8f410ec902e6040877880f7082c1078021161500de325860f05aa461200cd3330b2202e42c68019006e18a403d40378196163405c8019006e19045d08bf481970b0405c80730196137205cc1ab01fa02e408490050b1a4d14ab980372ae20b0432185ef281e2f7c29a85ed054e52e447780f104ce07a40e380cb02c20e04a89846b00e6000c3fa940508ee266c44a8537114d02e60d5858d2ae600dcab882c10c8617bca078bdf0a6a17b4a5c88ef019640140b0951301e2143407e80730a2a049490280b883571634a6f80f10b1a05842c88e290a1a4d640d58227019906ae03980f6834f3c846e583ad1e4d02e61da8b2f017103c62c685d4806f01cc99980368187030c039860f277a1372061c01d26fe52bc03dcae7252d0076078807b003a14cc061822b046204fc2e840c380f6030c00e852f0c1e16ac6d785cb0cba0fa412040f1803a14cc32d823b07ed01ee0788073003a071c03d81670efe1b4c187415ba5760fda078c073126601cc4ad858d046601cc5b7858d003a071c2c089b700e62fbc070c61d053101ee039825e803b1604070807b19ea056c07892450b1e01ec01285810702163407088c900e6116467a815b01e208cc19c801d01c615d40d382430cb60fcc95283d7046d069e2c7807b004a16041c080e100e633d40ad80f10b960074061860f045a3fd48c283e509ba101495240f1848a08fc32d82050ba2529c1f9407b81c201eca878b3a80f7163407088c90b1e01ccabf84590b0203c428a82150a5a47240ad8a49075e0a8c0d3822d019a2d6444e803503561a4c03d4237aafe020462391491f0a58748fb8563019a15a4b1e82371bce377442f42378ad258f45748f14834f03840ad83af0ba1056e2c7858d02b60fcc1ef88332626172c1168bd682b7196c1f28fb1048903862c7858101c214e464380e10b1e3f142c6807308b22bd406640e18b1e15842ab8fc5010a01b407180c30b1a16042ba823300e60ce4557852d06ba0fac1f380e1047211648e4957f1fee36740d394f30ac608dc7db860f054a056c1954237aafe03346df82c505ea049c4b3823716422dba2b1d0cd03e2594a070c3eb01c11586061860f18820fac81f865c8aaf1634163c23300e60b1a22cc8c9091d0ebe2e58e88846709ac2e890fb0aae08cc9a5808520c620440b6423388b23b9c11982e728b508ce13585d10b72116487d858f17aa40142ab82cf0c1e025c2e0840101862cfc32e806b046614248218171038e0aec2d88ab905ae2e2c1d7455d9f8a05b22acc253284a2e222abc2cf152d14fe3b382df0df2224a29bc27513161bb448044a38396128a28bc48b192d14468c385e11ce5143e485890f10a215fc48a450d98721f3429d450782ce4c643bf45038e26291a27ec95d084e243a060c60f018101060208d6089e3100c27044e9a11614cc7ff44e598a24b543e944d980e6165225ece1320a9075e38a82d8819756e4306858d0c8643ec9e085f10bde503c0658bdf03ae4a3461e966907ae4a5a256c48501f9128e2db8d58886316dc0e58f3329910fd698680db28910e2e0e584308433036c80e413f8b4e0fc2032c06504360884692406599e6086467b404181aa31ca005c00b0156010407f84e51fa501060058065027e02ac7e980ad1f8a010427290a9021a42bc0c090b31b4e42441ce86c8827f4274854813f215e05be1c880cc827f002c05584e91fa501068328ed3042a088441f928d2005002e00590b300820414256404183023f4a005c06b0022002c6d1909c80173f143e2806b001a0044020813f0016424419b90af023e05bc26791c1094a0fd219bc38b019904fe78d90911da6050c658814b023e04147d790af1eba04fc7aa84912146368c84e838b08ba4b1a005c06b0022128c005837d2139002e03587c5212200a40068fc51da60c6c0058faf027e3d5424890a3066e0f42005cfc51da601ac007800b0f8a42440208f1b097a3f4c05b84d9215e13a608684e582fa3d7226cc4350d3112f608f90af1d76))) (q (ReplayFast.packedGroup 6 0x33403c8033072a367c07984e70ba205747508d9b004a0c640f281db1a050796307878283b7339c0198d4300f24a6c0bf86830d1635d437d86cd224609641e98cab2916165c1068d2e82bb339c019807907ce02c4891817f1ae903ce30880cd072a3c8c6cf407981e6057401985d503b607940fb8ca3194e0edc1de8c9f00f232720fbc1e5006617540ed838703ee0ef40878d5318fa35720fbc1e503b60e1c0ae8d9f1ac204046668c7e83cb03cc0ae8bf918ce30b20edc0f302ba00cc2e885d50cae18343088dbd03b62fe46168aa9091d076e06686570c1a1844622848f09de04246518395193d07566c08d83072a30720d9c0331a86398c60841b18aa61652079c0330baa174430780f30f0606840ec8215031636846188d471b220e54a2941a1880235ca079c15d034203cc01985d50aea183c30681b10b2a06cc0ea89b709ee183407981b1136e00cc2ea860f0b2a174432b865903b636a468383bd2b9a0fb42ac823c83b7188c308860d1326104c49d80330ba216e42ea85750c06118c951827712c5075601985d50aea17442dc80f30362183430785950366184430a86330f0a1d5c0ea898f09ee1f04231854883ab00cc2ea85750c1e03cc0d8860d0b2a06cc4f580330baa15d430886150c661dfc39485d10cae1964040842712364f3c11e83390ab20fb20d9c60f0c1a18444da898d126a09344328d57135106c601985d10b7217542ba860f0c1a18442df85c50b12171c2aa80cd03621f744da898d126a09344d4911910c906c630686110362264c3f389b90ea6020425c911910d506c62f285eb03b60ae416b9116834318340ae80330baa15d430786111332267c4978987049a217cafd93b5122d057632b860d0c2211ac2758df481f3068456440d98cae1a42054c0d903ca49448d881b080ef11bc06a4067ac9e340a032c03300ca314c6248217189d015e0198d3b1ade338c12e8c5a807b03e460e803d180900ce05480570066183c306861100ee07640338c052b9a27fc0ae40678066019a0aecc2d182a043c0908eaa815300cc05480bb98ee195c05d90528153015c307815d1b1a01dc0ec8cff015200bc34a415d80660334307860d072a0e641cd8d9f00ee076468195cd1aba04847468ce680af183c10a81d900ad03e6018802f19f9015e019805700cf02b41d74057842a019c05480570066183c30685cb0b2a15d406685e70bca2fcc6148c052b9a30540ae8573184209241c893751d1a3002054c0570066033432b80a918be0e548298c5a815300cc307860d0b96165432b81b31aba03e40548033019a183c2f385e50cb218446c68573071e09246c1928526ea1a1c18085a1118a00945a741b3815200cc066860f0bce179432c860d0c220e541d5815d285615cc6c7868700960924247819706ca4a140128d55060216845a7415d8066195c07ccc770177389c1f640578066033402b8da518c63f147058c351c4e0b1202bc033019a183c306805709ca01f4ae68c491a063f1483b40678176085403380750066183c30685cb0b2a195c2f385e520a615cc5658cc2817708540338057048e00cc06686570c2234240ae8da5044a359c9d89375010213cc676846b1d19015e019860f0bce179430685750fa61c24aba8cc300ad019e32b803300ea02ec8298067019a1f3407c83951a5e086c68140f9981a086c60240bb80ea1eca033ccff043634aa019c0330cae3372019c0f901760aec0d9803300ce19641888d5b03aa03440fb81670efe152c36983a883ef03e405d82bb00ee098a07cc033036603e42c481f6836700cc05d820f0cae2e7c0d983b70b960e1c1098c15000635547e18d6a8427019c05d86570c1e2e7c03b81d906020cac66a817f19f506ce30780770c1a18440d982e52b9e005c4d7420f817600cc32b83c3173e01dc0d9820f0c1e02ec019807703b2195c5cf83c30776019c2ba860d0216045c1f18d212b9a3a34674420f8c1e18441318d61002e51b20d9c2bb020b34846b040f984ce02ee03386570d221844040803301761834033857504b6183c03b85890b96076417a855101f234843fe95cd06e61fa416d927a81f3335467c82a1054d02ee03b810500ce0e1c30781d905ea09c494280ad23aa0a342f285eb0cb218343088d71056224fc15c80f9020247841098139076a02ec0d9410580ce0e1c32b860f0bca17ac125807703b20bd414682b1127e0ddc15c86910202084c69083b480cf0414033824b04920c5c0a5c5e50bd64ada082c30d006601040a58c14808304141dd83c3022232546aa8d6108ba01020a5c195061a0e1c32b860f0cb218441078cf92ca2076479f8e0118aa085409c82fd1fb2052c65e420f83460c141868033070e195c2f285eb0cb218343088d211ac23bb41db8e770212354c6aa82fd192a0acc18d80b522064984001853d1e99019e03b917e806700cc033820f015a02bc1e580770c1e18340ec95cd04c6335408782a6841f019c019860f0bce17943068321041e0ab403b81d92b9a0f5c67f82690e8215bc1e442ad80ce0ab2107c32100ce083a1e4c60d136e544c207432180ce00cc30682ad00ee3d648d692c529fa2ff44db42ad80ee0572033c321079200142028d6715560ab403343c98792122498543c98c1e02244d4432180660e1c05680a923aa0f2c1e4846b06720c8430a80890c6e) (q (ReplayFast.packedGroup 6 0x7c08e810b1b2d00f6009802b003e195c08e86911a2900c60158031003e048c01f403188d600ac00f86571ce23482009c01f006619640188a43002500c6b2c801e8027007c7e2801f0056045c0918031019a004c32b86590c1a18440bc803d0082014466a8c491a0a053c47380d480a3004c307860d2b9901060198c6b18e20884000403d819a18343088a15035e31fc2368a18806300ac08e801e802700ac00f811d006216e42688cbf007a00c4015801f006619643068013000a01a4891965a807b00f401884d10b7203343e0847101a900f6015801f0cae184401e80cd0246045c63f84f304ad00f60158051007a00c400f80330cb2183408580690082004c00291230626450a020d0cb006100f600f83c300b100c6015801f006200f40918040807f045c63f403d807a007c32b865901a205e47e2802b003e048c0688031007e015c67481811b5100f6015801f024600ac028803d006216e401f804100ae33a40bf911680af184421a898a8083014430895cb18fd00fe3088041131600fc03b8c7880a3045c00f403f803e00cc01f4041803e00cc6c2803f8782175201ec0310c2200ac00f86570c1e033412b803f1b5200f46c2898b12660114685836511de009463f829b0cf900fe091801e807b184412b860f1b3e0e7c4c5833f041500c6015801f0cae048c276402b806600ac01885d5003e0f0c08240318062359c01e8dbd1aa900f66ae80cd007a0e246a9403d803e195c3078611008a0d941938fc507e500c6015860d019a18440188d55072e00f2018c02b0c1a033430880311aa60e8c01ec48f1ac100c600f860f0c225902015c01f0066195c2ea802b078600c46aa85532216047c27740318066175400f802b078603346ae86570c1e18441c48d53023e01141b284ef19b60c9c1f98ddb02fe353a015cd5d0066175432b84f31ac200c40158d548063007c17f83bb1aa600be1ce80cc8057007c0198d5d0baa0e4402080cc803f195c2f4802b003e12bc017401f805600cc2e88057003e179c2f28067169a156401783cf0b7217542ba80790c1e19642f4805d2a3600c427383c706720f9c1ab8241252a019448e9327124100be01780788063036402b402b80f200ac252802f80660262015cb8d0062016432b803f00ce00c402b801f0bce17945a68079006617442018c9b0066015c2e885b900a215d400f838700f213440158d3b19fe00bca198215007900ae01980570b2e01e401885d11f16094c2018051077a195c2f385e900564aec27984df2916020c03d402b80ae0e1c03c80a900560c7c02f402b805600bc624405f80be1a0c37d8ca909220f52054c057070e00cc69f8d0118ba00bc110943280a300c400f8057070e3084612831f00a2165c6c58c2880a3019c00f80570bce17945a68079006617442018c9a807f4a3c1f9403180f2015c00f85e70bca019c5a680330c1e196430685e90b5e02c42dc80bf006230846048c19017600fc0ec8f3f04824704b34815902fe300201fc07909a200cc32c8c05047a00f2018c0310cb2179c03c85af016216e426880330baa15d4028823d007e00f467b403f815200fc07940a9805a00ac0178c49260631aa01fc0330cb208f402b85d5077a15d4098838700f2134432b860f0c1a017ca19868300ca482c025939709e600f401f80a9126503ce0338057070e3434678802f042e50ca028c6590066183c2f4805103b23cfc94a808d2cd24702018c057003e179c2f28067169a01e42d780b1017e04c401883c701e6019c02b83870c1e17942f5860d2866017c10a868b0d9a0984179803f127e014a079c057003e0f1c2f385e500ce2d3403c85af016202fc0198d391a6e06240878c908177150c0a34031805a00c40158c7926063162058c0330ba1019e02b807909a200cc32c85d50ba215d42c488ab0b723ce49c0823d007a33e4150829d1916062467d403d8c1e1834033401f80ae01e426880330c1e1964306801f00b215d42c485d10b7200f44559381180a08f4033ccbf2b9900f602b8059076e00f432b84f300bb00cc2e884f100f100f601985d1007a01e41ff865700ba09640ad405d829601e400f80570066195c7528b9f1fed016601985d4807b015c01983b30ba9007e02b80330baa0ecc1db85d1003e0e1c307860d0c22068461f8783007a017c346872500ce37d402b8387007a017c34687250cae13cc0c78059080e360a02cc057070e00cc02f868d0e4a1a0c90585d50aea183c30681b3080e34646818ca328663df402c805d042a4104ae6406780ae0e1c2038d9e803f01e41ff8057070e00cc307860d0c2217542e883b7034230fc3c1801f004603ec14680671bea0ed2033c0d911ae052a02bc0bb00ae0334033839907563632033c057019a00cc2ea85d118520e441ce8c2105fe307202bc057017630840668067183a0e24614406780ae30b40338c6717f1019e02b80670c1e18343e985951869019e02b8067006601e42e884030b8e05f495d8c0080cf184430780571aee2fcc0198c111a46301202bc0bb019a015c03383a11d71019e0ea80cc80af03cc6c786110c1a123c01985d10c22183c32b89c5019a01e42738ce302ba362419383e70d96542c0588c5b18f6019c891814f00ad057603c8d8d0066183c30883cf08163a8438f83190e2e0f44248809881e7183c3088657138a) (ReplayFast.packedGroup 6 0x1b4c9e293991f1e081209ec63102671dac03e40b9802e186c319877f0da6526410288470b72431c05c40f9802e04a403488a5159203e4a7040c9825201a4066813d0266095c0644133834604a400b813d139e010405480690c2a10f40a780f9293e557c31b877f0efa1b4c3739113040a48ec7c192290266087443c414f898e010400b905509a232a49c283cf09324f14564413da2aa04f20a5c47115a5051e0998c4c827b005c094861515ba541422388ad008218dc3bf873f027a126c0ef8864827b3fc458d412982523a6440b80171f8a0b447a78d312a0a29fa094c013099e224416880a900d2005c06681d9262a19746f6807d1116301c0208c17131a0aac20a84b508e6494497587e918561dfc96b873f026212742cc813c8193005c56e88ff1e52262a054c0a9002e26a2054c0a9033a3a7c135929d033212f2054c013015201f41678069002e04a488e8e210082051c92891eb0efe1b4c37380c901a2412c1024147802601a40548129059e388402084c722b2005c03e8aa102662ffca2f81c70ab904a603e8017114a241c13a92510efe1df488980130dce185416786051c4222dc020884724520b8c7c1859b092902a600982cf19d501a600b893480bf004c0544059819a01cc02c857b135d01662ba92d5038e26dc002894b293e24da020c05900d2017c020844516c102c655c80cc80d301a402c801901fa010416880b1032a0b049ec81d9134615ac17094b90232301a058c04100b201a405894b901ab0af407e82d107de19b408f91d1062102c602f80590f162d82034c0592b6625ac02fc93101aa01a402f856b01620604ad440d580b201a416f828d05e6010426780d481e7182c15140d585a64c940dc82eb2326069438e406980b225143c58068816309d416f86c080bf016400c89a280b302c44d3804100b2014c02f8e871345017e4d3808900b3269c02f8059119a292c4d3805f00b2109c06a81670efe1d340028f9506721d8406cceaf2ba5016606a805f134e010401f805900e62f54782808080b3017c06a805903fa269c00280b116c6518c542405981aa017c2da89a70082141c02c881b08662c8a02fc04100be03cc06c80e316450366020805f134e059c3bf86d301b203cc02f804101c62a12079c04100be03544d381670efe1d843a680050c2a04da02fc9a701aa165c50d807300be287206ac9a702ce1df488980050162035407989f113c24bfc0c093e681e7269c0b38041134a3a1c079877d222600140588427119a292c52c92ff2c564f9a082d257084d03ce3bf86d301622d8c5918a8501df331c13b809c81ab004c02080d523661ab44ad40d581aa01044d381670efe1b4c06cccc701de491a06ac9a7000a02c402082cb14b102fe928877d22261dfc37389e5030e4f9a058c01300820b4489580bf134e02c400b81670efe1d843a680050c2a010409b89a4817f004c4d380b1002e0104168912b00bf059c3bf874d000a14542b593f900be102205dc1c706a902c64d181c1008102a6168912a813349443bf86e728c23bf4166407985be1b4436991130dea087c3b34041934201cc4d18041126101de3248051802601da020c9a1013201e40208051134e1f543c5848b128a325c16f829910c23ee475d818d29ee033488584e3001e01acb0e81f080f301e404cc05112d501e602089a70032004c4d0848b0f16268c4a285b3134a192403bd2ef2235019619f80cc808301dc03280790132059c054907d00822c8c0b3877f16ee2c32054c04100ca026403c89a111ee233443d80a914a623e42bb88b2815301dc02088f711f621841df409982ce1dfc394807900ee0144461896709b62d5a032c9a100e6019203cc9a100f2014452c89a102ca059c3be878922261be42638a4b2966020e96e93e680ef020c03b816500a2059c3c486f913422bc423f957929ee063ca37809881072684041807702ca059c3bf86d3248e03446638277000a358c3a6877d098a1854302847f20960c942088b7f09ee2684028809d13e22d945b3822729ed02763c486f90efe1b9c93883752c29020e03b8165000a26840288a5908fe1ea40c792ff149501de4d08079134201dc4d0807300ca059c3c4805116c6027c591407b8f523bc401e407980e62a1203bc07311ed01a6aa4801906de2652033c01d06990196028803302ca2b6a02ece9b26ae584c78e405180a2268202cc07316450146498805d00b2269c0288073123223344d1405f943e23345f0405d80a201640f589a680b301644998059095a56cc06680fd08d623d44c5895b00324a245ec40598f160146028805d008201640b28adb11ee2ec43f8827501b6512c10c846b15d62f6202ec04100a205948aa8bd880a301444d3405980a22a240b284491509015e8e783e520cd014607e848b095a0204ad980cd126623d456c898b07ea2f02020c073134100fe2cb809c80670a340b2803100662da201ec51305a900ce146803102ca231c5ad8a5d27aa259c029882700663b5c068904b08fe063474a85fb29ee20f490085a880670a340188165118e2d6c9ea89670c361b6c3c489d70c6e11c4066403185be00cc12d803129a6344a019c2df0c3619ec018c5750b9a16e42ba82df0c3648e49dc402b8252242200fcbe5084e288a009c0b10026007c019802b07861752015c031005600f406a402b8056))))) (q (q (q (ReplayFast.packedGroup 6 0x2240b3877d000a05943b0874d0c0a1d7c040812b13ce26f44ef86151f2a4fe45d28339067a0d0413c81a5a0ea4842095c01f02ca021c30280830ebe0204044800502ce1df409581058c0a3a3c4ed89bf13f2259c3af86150489021e2138165011200146b180830ec21d3449c8f95067248441e795d3124d007e0829257010e020c4998515034a256c749801e834b14542d98e8113ea15dc4f340838106256c04189330a2a165c044816702ca1b4c0d940838b2e02240b381650da614540d281af010606ce13b8cc7013a1ff2041c089010604ac4df41afa4ae06ba095c005025506be0b281a5011200142db8c6f1aae03343948515116a010484f896702570b6c09541a5811231bc6ab80050a2a243c2db8ef724ae140c45a84b5008105963bf81670111039616d92711bee04aa041c5b70112059c3be9113000a13244de89bf01064bfa06cc51502ca059c3c480e505aa131c06c81a5019e271a0d2c5b30b6e145406789f510fe027c4f340d985aa05940b3877d22261dfc0d280d9039604a4302875f0dce0104723946504ee21cc5188a9481b3131c16a816502ce1dfc3a6800501b23e54067893881b30b540b281670efe1d843028339035e24e4094804128ca221c06c886c835f059c3bf860522ce01040d79465111106be0b3877d22261dfc302804128ca06ae44389dd111d06960b281670efa444c3bf86e70da61d34002860527f2149429585df06720a1449c916700825194443824f1111039628a816501ca059a0d0c00503d2141a0cccb41097240e2095c12b1dee50a40c784b323a505d63298649149249040ba4189832a194c325808d0b490136119804c830f11b4066417985a2033a0b4c4f509a90576b11866482b7036c6264159898e01f20a7d08f2112125c7d2414b95ea0f1c06641458082192c07f4103998e491c0e381028027004c0da413d80264fba099c013037904a60098e20822b004c14040ff802644ca07cc0130f1903b600991008127004c8f6407d8026456202cc013223500ce009865c80573ee4ad0802b0906393404992350fc20162015c07d1ece275c26583531fe609bc28481691092120c22585f70822568472683ed079e03b407c802b011200ca015c01305d613740209541129e00ac89490bf0a4235b480440f980260b22076c35309960fb47268f670906112c20f8c470bee34c411c9424806700cc56e40e58efe1b4c0b040cf80264c52064c0132bb501f600983530996120cab7934d01ca112c07685f10bf617fc03e8e1f04a239341f680c90b4e082491a95451c5a113a064c07d1c9a4d340768483083e132c1a9844b01ca27f4ab786c5019248d419481a10799032603e934d06a6132c1f683d91c9a120c22585fb1c3e17c42ff808518a2113c08b80ff05663a5c17382ec80fb01f4049c3532ade120c265843880fb120c1a984cb0896107c9a689fd00fa0fb42278c47022e03fc08880a10d6e4f64176407d80260d4c24189fd09963fcc75d844b0bfe17ec2fb85f103da2844835405986a6132c22740578b0a332a027c4c1008100de06680c900e6033c01b807d0c62024c49981ef10c500de06680c900e6033c12b86310a0a00dc119801d0a6a37cc16182eb00b234a48418f2d213900de06480370b02013c6208631019e024c0e380cd00e6095c2ba81ab0c661dfc3698933299207bc451404f8192033c066807304ae18c404980370aea16040d58633067203e406480370b0214146948533067215d431880cf012601cc04080cd04ae0f7c9f5944f1dda172c7e2889d1b7e143c11187e8806f03246f980130192473c28286490c62033c04980cd00e6095c69480370baa013c02b836c806f18548e7833900e600dc31b80f980821dfc3948deb1315033e064812901f2160406785052602471c6f485330c2a15d43188093019a132c1548a010c5e04cc81e8df908d61044319877f0e7e04549478b5e822b01cc26e80411b5e0f3c08a8a9314ae1f6ca02814502a21272099c01317be471cb308649206a110c57a41298192033c31880930252132c4c4955716bd04a602980c901f216049cf95f881f3004c0648f690c62033c0498e5d1e5e2f7c1d880f90bf617d42f79035131103e652780c8819f032431882c7003a0ec2065d271042e5852064c08900d301a40658b6900d2032c0648ab28197032c067844705ba4bb2067c0cb00d2032601992570191032e06580cd13aa28f4550814b1805032e03480cd019600cc4528a3d154241f40a592ec81970324034877b00a5032603480cd019200cc4528a3d019e2b22064c0c912ce2acc52e847304ea2a8c43a941a8193032451e8a7305be11cc06540c98026032402980f908d611cc12b8ac9141e2c4426481970252413c98a412989921b4c37382ef221a085ca6684ec81f32a8c976877d0f121b7437c8b2b05f205f41b040c980a619241698aa301924bb43bf877d0f121b4c37391130df20bbc17b81c704b608f40fd8d930a7e2a82065cf2b2835032600986ad04ad02e600993c08153004c3e3406980d2455406480690c2a02e405480cb0c6e1df4a9184fc8197005c4a440b9819201a420e812908d64c6c1a8808e80d3005c21e8017025201a431880f90c3602e406586db0f1204cc31940cba9323fc410240b989a201a407c861b0192005c0548129027a18cc05c877f0196) (ReplayFast.packedGroup 6 0x1074325862d01da486c041406f82062582014c00900aa02240b3877f0dce1b4c00b802900de01c40818b1c80e301c4037800910d101c602a806f0052007c0048089000a005c0478b1d049a2eb465080bf12d100a603680cd00aa00a42d994aa8053002402a808902ce1dfc36980b90112059c3bf800900aa1b4c0148cc712c100a606880290012005c0e38b3510d100a604481670efe1ca403680cd2806007c260864b001201543698789000a005c28a8ef7077e01c401480d1248e49ea038cb15013e01f44b34029811201540b3801f00120efc3c480170052027c650800912e500a674a895a803f01b406680550112059c3bf86d30efa010400f8cc7005201c40438519295501c60148009077e2672014c0550112059c3bf86d3003e1b9c00b81030012193c01488610112059c3bf874d000a148c19c80550efa18547c04029808212dc27c8868803f007c00b8089000a059c3bf8009005201c44b0806f8b6601ba038c041096e215a037c507011100a604684cb0e9a0fdc19c8f9512c1007e04481670efe1ca403680cd0082427c00487610e9a001400b8b150b66185409b96671c49002602a8009011200140b3877f038e201419c86d3198e005c00f823b227a256a00fc08900aa00240b3877f038e1b4c663864900b2256a005c38118ee57d2004c0e500da145431880290016002405e85d4801318c400b806d005203940058515041201c433b84cb07be0f74989921b01160f9c004400b8c62145400b806d0252022409584cb0c9233740058c512bea142c117820907ba007c03f400b802e0224036826d019a01540b3877f000a145431885951bbe0c1c00583390f8a01bc40281c50082137408d87b7034e2df41418369082e265a094c815040d00a6072806d0112059c3be9113002e14543188029032604a440a8a5316f216e4778905509a246ba0afc2d3006504a603680cd0112059c3bf8729002e057c037c64909820f7c0b08e092bea01bc0068475045a00ca014c0e500da033402a808902ce1df400280170a2a18c430293b50cee04a412b808102ca1fb40b4849124260f7c0b0806f27b61854247800d0052496c80a90ef21ea2c2c0e485191cda104413c867882d301b4066808902ce1dfc394815e82cb01b4066808902ce1dfc39485150c621654afa83df02bf010484f898a8253294c50640e58c9201b400b85150c620b3c135816d00660fa4038d3410ba901b60388649002e03940af802b00aa02240b3806d047209ac02c816502d101b603880e500da05d426381f90d2101c60af802b00aa02240b3877f0e9a1e0400280170c0a05dc2d98f950ede0ce4040886100e204a20bbc99116ee21a2072c017011203941678ee704d617440cf82bb107a05da072c0e5098e05d6015898b02cb02240b3877f02be01545bb886281cb057c01580550112059c3c486f90efe1d3400283f706723e54402816916ee059442c88570c9e0394040416990ba259c83e895482cb1dfc39486d316ee411442c8283013a215a0afc0550112059c3bf874d000a005c0af8b35038e3f2419c87d082bf005c01580550112059c3bf808d05a61e2437c872901a215c40e393b504b6057c0ba80fe82bf063c0cb819505f602044b48e2312cd031e60b80588173491c4b040a182ce1e2437c92712a32031a02ac055126501be324889b2812546c97a8371077249648d285ef014204cc15c4055817201bc3248089002e015402c887d0c62145400b806f02be022405c84c702ca294c656888500aa059c1f983d902d24a942e841698f121be42dc87b104b605a42689055031e0becaff4169a6761df20b2c4c70c9201644428a531e7e08ec11a8bf1227a17542e0859509c63eb20b0c2091879057e00b819300dd04ae3bd8016817301bc324801702b224ca037c08902ce1e140028017127202e45708933017202240b3877f0e9a10240e38761127216cc00b84f9000a3e5419c85a3025201ba05cc089000a059c3bf874d12723e5419c8017126601c689e8239141501be02081670efa444c3bf860528ca06ac444405582ce1df4889806f00e2205440088031a962e6a00fc4cb28f5005e05c801f002e059c3bf80050a2a01542db84271ac624e4263805f102a31bc067830b22aa06841ef88b510ee4e9202ac0b9003e005c0b3877f0da6015449c8a750f39015628a801f002e059c3bf86d30256243c02f87b500aa4134af4915502c1015600f801700aa27040158835003e005c02f80551382057c020802b019a059c3be8731123e2204497415f800a18c41ef815f159a434c101841d2bea0d14010827f0bde11aca8d86a9070a49649e14055803e145400b805f02561ed40b3877f1e16148402a89c28257242c00f86490a2a005c0b3877f0e521b4c0028cc702c202a4438819922aa277a05cc0b90082007c00b800502ce1dfc3a693f90b661b4c28a860528ca1ed40b0801f002e00140b3877f0e9a3e5419c84cf1fe60b440198a0b1eda484478391b504ce0fec9c882e71cee066a05cc01f002e059c3bf84f90b661d843698515017205845058ec30b96431a082c4a9008103be4f293e70262134424980d99bb20102043c6191b9d020e20e8f8d05b23e743f183391ef605a4291401f81b214540b286d3011200140b3877d0106007c0438105025616cc4e380ef13cd04ae043801f0106)) (q (ReplayFast.packedGroup 6 0x47f464240e9800e02f42248849037205540b18041126602ec16d8189051e13240748d7f007e067c3f281fb06b6172c233419f85b61d7c3c791c50f721e8491585db0cce125c54a418981760b6c0aa80ed00d21e3c8e281b52599058e3258007017a1124424815501760b6c08893bf2389044610a80ed051e044404041558312058c0cf8933110a05520b1c03f0b66058a0cfc0690346067c01f41a38b6a16cc03780e30371067e3248069033e06e42db80ff00dd067e743806882ab01040aa8007031301bc2db8163889206e20aac64f017602f416d9435020504fe03981a0822301bc147801681db02e40aa847f0312010474a864b1f1a054c09f841d01da4554015841f23ca0df4066816302221ea20c4c4b701c9054e23f8eba827f05540d580b90966193c30e81890372054c01581ab033e13440d1802b019a15e433087a10e9a274409f93f4833f107401580cd0af213bc8dc8dd925ea0f3c91e803f1dfe16ec4e941538172055401580cd035606240dc861d008212dc0d78153033e068e2dc8242833f3a8ca3f8660831301cc05c4171807e03340d5807316f206e494b85b90b963a8c505875882b302dc0ac896682c70bac0c481f082ab039425c8052827f10ac01f40f1819a2bbc7968aed0f9e2a8a045cfcd0c7e3f82042c1c5019901d613b8275011500a64998c4d12b5004e0d38e1a8013072c2d994e329820ce436b913d0ea21aec03a93f91bee08a2003c26b1dce001c0ac85d10012481c0429123097a53dc181811f182d00265098007800e00a41358233001204fc00940098012001c167826b046603c40128b870ba23b442ea413f8012001c2474029859e08cc014855c802717442ea81b1029500266508009002613740cf82cf1a620aec6b24013846200261358009056e1742004c5b1253a0b3c089812104f5001e003803f00123b9c4f9400984d61744003803f04664d2c0428009027d001e13582cf0ba2004c003942508062a340b1905502a9058e1678013000e09aca1285d108062a340d18155800e09ac2e88401284a055416b8233037217542ba8aff0b7207040d587a50c3a067c3344155859e08cc94e85b1028200cc090811d078e0fac004c3570ab5001e13585d10382165c64d823303720704167801304d617442ea85750b2e3f5c2d8929d031e2bfc36b86a5005605c412081c70f0601d40b180330012130415d80e5000e06d40aa41c18b1243ea00bc01712b624cc266822a802f005c07741bd8f421992002c0052c8906e600289b4836f001423c41b5800a0d2a0d9c0050685054e0028152835f001447e41ab800a26da0d3c0052b990696002856883430014596419f800a2bea0cdc00514590666002935a831300144a74177800a56020bac0052a2905b6002954282d300144044167800a21320b2c00510810586002882a827700145d74137800a2c7a095c0051799040e0028a8081df00145b740e5800a21aa062c005120902fe0028882817b001453140bb800a294205cc005135d02de0028a1481430014513409d800a27ea04cc0050ffd023e00289e8811700145534089800a2c5a043c0051045020e00289d880ff00144b1407d800a2862038c005133d01be00289c880db00144914069800a225a02fc00512750176002897480ab00144794053800a264a01fc005137100de2bc80cc8063107402040299f8a30e423d4007a992331c09d40058052059c3bf86d3000a001c01b8073006100de003802902ce1dfc369803701a201cc1d44037800e00a40b3877f0da63c740e38073061d00c64998863036e0ea2003c0050052001c49a89a910ca00c44ae81670efe1b4c003904d22aa2632018c005000e219449a802902ce1e244b7809f12b900160148007006e00144b7800701422572002c007006e24d401884c900520014168819d009a247402f89b30132257201bc073006300a40b3877f0da6001c49989a9006225b401b891b12b60c3c13b81c700ba020401f809c806f001c07189a88063001c4d48233006226b400389a9005224cc0b3877f0da6246c4ad8cc7007e071c02e80808063001c4d480291266059c3bf86d30a0a256c05d8cc68053001c0148037006224cc4d4891b128e256c49e82e307f21ba43d190df1f06281c2af89ac806301cc0038030806f00a400380370052001c06289a8806f01cc018c54b00d100a601480530a0a3a1401b4029800e25bc0188948803f0b6402040178312465a004c4b300f9001e03680cd00aa02240b3877f0ec21b4c3a68005002e085400f80290c9e3ad4a8381c7039a002427c8f950672168c003806f05b2075c06883cf050e09e40ff406f800e002404481670efe1d84014864f09f2005c02a80052a0e071c3a68f950672168c03680cd29b6073475a86d3042a0204458965d0349001e004808902ce1dfc014864f002e015400295070e9a3e5419c806d019a536c0e481cd1d6a007c32584910dce1b4c92380d105b202040ac8967000e491c05b89e4800f001c83e84ba8013015404481670efe002437386d3002e01bc0bb808902ce1dfc369805500e2491c0688017000a1d3437380090052193c00f864b0efa444c74980830c5a03bc5f5815916e901c600f8017011200140b3877f0e9a1b4c3738055001200a4327806f242601b406685150c6220845da8b1d00e22ccc22d889e80e3) (q (ReplayFast.packedGroup 6 0x1c4009805d002e0012038c0050026073c02ec013000a495c4ad805f0372020c0e58cc70da2444c002807100b9024e0028cc70da2444c038c2db23de04c4038861f0cca134426980d88107004c0029257014101fe32886ef0ede45d4206879a80fb03b40dc8607000a52340c480310a52017a009c07f010601f40cd803f037213e407686070eea1d6c05c8ec30aea004a03ec005005603b403e80930356075c0384093837216dc30395f501260f3c0e0816d1de606dc894407d800a00ac03e81d703560284049c0050996016443740838106016403f80ed0372022425181b28113016405e82db0175020e03f800500561f4c2ba80ed037202e42e693a50e1216e41e787b9007d01fe002802b01da020c044813703ae01fc0d54089810603a407681b90c0e02240cc809300ba027c32885b3007e294c05c409380b2001401581ab03ae25a404f87a708b64dba044c0830112058c038881d01c90226698800480bb016402e408380b2069203fc1370372181c03f948d0b6600fc529895a80ff001409b861f0372181c03a807f003a00fc2d984d70d0101fe09b861f0372181c26889ef0d0216cc0da4075800a00c4265860701b2071426881c10d0216cc01f4059800a455405c4053a4ae0012026c4e1003b0704003c03104190016026801d05a2020c03f8059009a014c00e82bb00ea02044fb8007000a1dbc8ba8285038e069c1aa84f502e9020e0b1819f00650136026807f00b200140d0407f92660166039801d000e014c0ec81a7001a016416884c9033a00cc3d4811b18d9016600e854b00e60074003805303b2069c00684c700fe31b402c8093061217542e887a90b2a154c2aa853d0246299203fc073002a1b2c08d88c080a7017c00e8007000a02e4039800d034e0504003806d09921f7c0bc825b00fe052401f40418c12104c30f8678803b0104499805d0082014c00e8081000a32dc4fb878f2456281437a827701960282029c04112b50076020895b000a01740208081003a0b6c3d7401d80a6007402e405393160106029805f00ba010436886d322261bd403f82db296649c40c7825b20aa2fec2e8404180ba01fc4fb8005008203b4041865080830b6c03981b904ee491c66381cb0106194425a8163051e1e9c0cb80410bae0572041c6f90dde52cc0bd89e4808319442178b0f0bc5007600280ed01d24e5407480ed000a036c16d81990789001605c8089003a00140dc85b7018602dc020818700f901060dc85b3007e16dc32781b900ca01f49e78727245601045108c510c5a07ec7c18082808306e4032861f008206aa061c005037216cc01f864900b22054044801d0b6e001c529819903562de40aa861d0b7209dc07080c302b205dc12f86628187019406140e188d63bc43d440c395760552044c01d000a06e42d9803f0c9e256c0618a5303561f4c5bc8089026e13dc30e81d70b7201940c393cf0de21522061c005037216dc047404183ae135c872401d800a06e42d9803f0b6e007403e80411aae152c05f864900b2131c04781b3103a07045d393848083007400281b90b6e028200ec07f008204ac020898b008200140dc85b3007e00740c980c4803b01040038005037205542d9803f003a2ddc0d586f50b1216fc0ab80ee8083001c00281b90b6600fc3248a5300b206ac0cc8155098e010409d896901b612c40c78690808300140dc8053003b09dc2098b9d20990016002803f0b6a08640aa801d01c637945ea837b013a023c29d81ab038e038200ec073131601cc10c8005007e16d40aa80a10256030c00e8167018a03bc4ad812f05b620740ad804f0346010210cc005007e16d40038073014106be0eb812a800b01cc4c581af00e63a1c0aa87872afe1414002813700aa0de42bf81c10672504c29c400582aa193c2098005041310ec7c883a8835f59840aa80e300fe039402981af06f2013a0d7c50526e241341bc86d1038248ac2d781fb04124b4409881af038a068c013414f829e07e46f74217955a380c0b78dfe840b08140f880cd1c7108161028e3e82eb578c0ba9126842709d43108e4e834303b49ca81a0841f076c71a41bda11638e41019096836f17640de41b5abea00fa0d7c1af036a07120b9c20f2141026e04b809b15ad05060768dc4815319ac347400da2aa00340f3804d836e0392006c0d1033a13241688173009a3b947b6800d2c22016403991c324864e4461d96071bb61742006c19d09920b440b98e9f22e6100c1fd80a9238605042e6800d060248447d98314841f429c24b8fa8841b0624082420b806206242264207929600dc4a4420583fe42a2020c131008103361c980cc84070e3c06641ff872a03320fec399019907e61d080cc83ef0eb406641f1873603320f7c3a5019907b61cb80cc83d70cec06641e9873e03320f2c38d0199077e1d380cc83b70eac06641d786d603320eac491238101062558040838b12bc02041c187be01020dac3e1008106c61ed8040835f108c02041a3884a01020cfc4c30081062625f804082c7192c02040e78032039a088c8b9019903a6499810301761124424800702aa03a4324828f01da02f416d948d110a0102074c007017a02ec16d844910920554074875f0f4224cc081861f054a58ac33240e9800e02f405d82db01d216e425980ed0222192c0208933011a17440818a0909de) (ReplayFast.packedGroup 6 0x12026c025012e0df4055814b009a00243d5400b8016029c72f816f1cd5029e0ed81ff21d9013600b804d1afa17c404380c3002e029c3f58095012e02bc2e885c9038201346be85f1010e1d24a9785b9031e475c08380f70e3600ec4cd82f925661bca026c0ab012a044c04380b705e203bc026406980d2239202ed01103fa403202cc13f00ba016209fce5321ba07c4868413b9b46052a08ac1150d9501be00a806f0d9503c6071806501d1022e05480cc800b022c002400d801a03c209bc217000904bea6f8004807b003401e412d83a60012095c00d025904a6538800481ef003407b4123801a2bba08fc00d1f09046e0068e7c823300341764103aa92001207ed17d000903be00686b881db00340d640e9801a2a8a073c00d068d039600687fc81c7003457640e18ff6001206fc00d1eb103560068d70819f555400240cda3260012065d561000903268c88004818f00348d240c58c8e0012061c2bf000903062468004817f121c00240bd8916001205dc641000902e631d8004816f18ac00240a98c520012051c48100090286006896e813f00344b3409d801a216204cc00d1251024e0068972811f00344b6408d801a25c2044c63f0009021e322800481070034488407f88fa001203ec00d12a1015628e805480f701a4471404580d2217201dc00d12d100660028019126a16cc4978413051e242c493938b05b64bc40c140359b5a001200dc0050852020425c844510a9000e00294f50036000c84b401b80760ffc853801b0316060401a4003800a000c01d8097192638e40e3801b090a0d9c1028203037a13a46bb403b800a00640028003003612146bb878303b2422c1be8215212e02c418d810d02323f1408f80431eae3c5c7678fcf03ba02d401d8fdb035202a201acf5702123f3a001c005003200147ff801b0916000c1744023a80e011468587ab066a3af2001cfff00360854001906100463b3c6cc8e39021a047c7ab817d1f9d008e10a8fc51c724f1c94d400380063b3c7e28005011a08e400d848b1abe56e46a0813d009e0fa405881e1070205cc01195a48007001410a8fff003600d4adc826d04ca01ec0868119023e1f340358f571e2e3f3c845800f002202d47ed81f307021a3c001909706364dda03dcd991c71006e0028c97214a006c03e807b1c7101f6002801b0c8e00b41c080971df5006e84b8005214a07b485481fd1c720cdc84580190c8a006c403862b1f9e03eca0c407b83de4724845403183fe403a003c005031200c4225834907fa0a24196800680ef53fc0024075890a0012039c4cb23920cba034c069131501b628b800480d324b402f800d000a259c034848b00e603cc25980791dae01b44aa4073801a259c2d98077132101a6034894280db05440a6932c80d300143c5898a80bf001400c898c801b0014160800500be079c04080fd08d601a4006898b08260822034c00500be56cc034806d01fa11ac42f898712ae15fc032807180122662006c00d00d201b402f884e80df14b40604069800a0b4403494b901aa08440ca91f480d30014a5c859300d101b600281e7126501a600285ed1bc5019eadc800480bf12b4002405d83be079472d405780ae07dc0f480cd1ca1015e02b8e59093e398202cd0eb040639a202bc1f903fe435a02ac51b2395014e02980551c8a07bc8614055866e080c7254053a17a390c0fe90b8809b38c483f81fd03de41ec8e49078807f161c002402d800a161c1c14017992e0012009c5930009002e87490f703fa399a004c019000b002c00480670009002e00480590016001401584cb017a182c04e896902c201cc6eb80e7002e1db40d58ddf01da134c0f081d70662426c876803f0246004a005c00b002f00240028dbb0312058c02c80e70191002e004800500160d7401584cb00da16d401f80731bae07840b681ab140206bc009c009000a0d7401583b100ae435472f81f921d1002e0048013027e002400282db00160594081860b00fe039c02a400b85b62074771860b001601a2009c0ed00120014009808701cd004e0768009000a002c04981c71f95002e004800502d2039a004c0130016002459e401380120172005c0090026002c095881d12b5002e00580090189004e00489330012256c02c800900260b6c07740138016002407681b90026187c09540138c0e001403a813125c21bbc3d386510cca16cc268801d007d00260048005005611fc0c694f7002e004c7ba802d018d004e002818d005600240948815002623442e880a30b8e06ac30e8170805b099411c8ede802f0014015847f083e53dc6d184cb2af2002409480130226047482588370416307c199874907e604f44684009902a06e400b85b700160024081808900f9002600b800508fe002c26581b9005a00fc00494f7031a4e140688333209500b600281530016132c02c802d007a033a016c2370009005e002847f0016132c02c806f0132054c00b819b00f6033a00bc059013a002c05f80ed0372181c328809f011d002e02f8071002e014c002800b009a17040e1400b800a00ac00b807118de002c029801303c205b484d802d25b617c451087d30b2a43ca016c143000a10a40758f250246043c72f8f6f005a02d406f869b1d5101c600b877b0009005e0298071000a00fc00b81b912b620ec050407180a6017602c80ee8027)))) (q (q (ReplayFast.packedGroup 6 0xce47d080d10aea13dc30e8527002607340e481d71dae1b5c36886730eae48ac35e854d27663e0c03e400380e2019c2a085470122000c32784b3003e021c208853d0076009419c93f50eaa1b6c76b80d100ea1132012c417082251cc228844b0da201640519113004a3dc4148845f2339007e259864f09ee09d4305861d146a1dc482e86d10e660ce476b80d1086e027c00f8453007611ac23240038122019c2a3854100e213dc13a860b0c3a14f4052865f0522000c3b8873308d200ea001c087082200ec0038417031200947b880590006082a052c09104ea187405286df0f420a5401d80a708be1992053c09100e202943d0861d04ea1b7c01d84f70c1628d48a586d11dae0a1406880a70a421dba053d19d0a9e134c3a28097013d029603880910c3a09d430584f70ee21b4c76b80d1010e00ec20b809780ea082a048c07109ee09d4305861d00df0b7c03593052c6a4bf437a877108be01ba033c06700e209d430e80890122027c01d809580ca00dc27b8187082628ec327905c812301c4044803709ee09d4305861d0a7a00ec0eb854d0eb21d743b8867f0822105c14b818908ae009403a90ee811316e406440078076105c209809f0146082c0038059011243bc22b8f708113118422a8f78810f027c03cc413007501de03882750c16532c2db81cb0dae1b448ba87510dba28d41ac933708220ce42a0803722ca1dbc259842d013e028c225407180e20024050407180e20b7c13a860b0c3a01ac8b293050a8a58d422f877101e901be01d861d05be01ac982817d0316207a035c67f0dc21e9c37b88930cc9019e13a82df042606046524035806a1592001c10f0005018e450800280b3040400140578216000a027c11d000501360618002808f02e400140438112000a01ac113000500b60018121002d008e0c082df04ea58fa00ac2df04ea58fc27b82df0046005417b402384ea188430586f50dee1dc4370930508be217a00ac62110ae54640c095de8023000c05e84f309d6047409d400d805601d4048800d1d75003e05e8078800b000c0a5808900ae0162001c02d017a019c011802d0182003c09780110006018c0214003805a03040078c170162001400181e107f6013c7fb83f3027a037a001c02d00060042002c01109c200b4001c00f0212008c01680c1025e000c002801503fe060471e40158302426a008c02d0182003c03a8011016204441c18381002a047c0924011804600b4060800f025e305c03a80b70022049403784cf006605ac011802d0182003c09780b700ea305c008812500de3af419380091cfd00460118011008e00d492682ae808f09f42ff80b7026658cc95a4011804602dc15a82b304aa0462007c023005a043414f80c11f8a02dc00780e105661adc9a393810bf209f40949633012a46543e2806b002216ac1f89407101e159a007c0c701aa00b40608fc5004604343e2806b001e02dc25382b5280e203c0dd40438006442c63b8ddf0166013c92c814e806b008c01681090069008e011802d268a042492a80ef14c100be2db838a8047019c01680c1005e133c0118c17001200cc0af81d924aa000c02380df014a03bc0214047a4aa305c01780ef20be3fe46918ecb01f205ac0924023805a01d401780c100123f14011402f805a01d4004802f009a01dc040802d08d601144d4806508821cbc36d8047126501de017807700890216b16892480ef58dc499404d818200b2021d07b03fe38c2017c0bd005b005c03b802d000601dc042804d008600bc04b80870bda0024155805101c9010e6498f2f238e2f7c021800d004d00be800816f005e3ff48e48ffa810b01dc00b80850006031405580ad0f9a05bc01780a6818b002407180c50059038e6498043001a0772062c5d129ee100c7e286771e3e08fc2798ef11935029e0358bdd210d025e05b8086805b02140718017018a000c0b7802d2272018c403959521360604075402d82de00bc04380b7018a421c0168ab7012d021600b80a701890136026808481c7005c03b80c5010e02dc05585d11b7a000c84c804d093e423489c880723ae3f440bf907e8157031403b8003009a02b43e6806b211a004424f8bb6814f013400140a5a656349c1f6404d814a0134031820f21310296052802f03b638ca052d08d03f238ea04bc16f210e10041ff859e809b05bc0ff8e3a806b0464157402598ee442c082401d804a00740ed816f1c89009672490c103fa432200ece4b03fe430a006c025012e01340058009002e0dfc07b91d7001a232c071400d8016005c04b800d0216045c07b91d7004a0dfc052804d004235f4abc820b1a5a1384ad280ab01da1c6c475400d802e025c00580ad012a03dc8eb80a5009a008400684cb006a55e427085d10b920074ad280a71dea218a006c00b002e025c07b91d7004a0dfc00488cb001903de05b80c3010d03ae7e8816f1f99003600680ae81c702bc07180f101d6061c09140eb82fe3f72057c0af2186432424f90bc815f02bc8608337217502be017816f217102ae6f8880b02de2d2a005c017012e00941bf800b001202aa005c1030012025c012801706fe0084005813903aa067c5b980ab8f56052a005c04d0f52005c04b84e1004203ec012837f009a049c068814b00161eac07580d912b603dc49981472229029e27980f6800b15d409b81db03fe) (q (ReplayFast.packedGroup 5 0x104c0038015122d008e27b8019006e019413980230076245c00e8415002b007c0a280db0029008e312801904ea025200ec0012296579a00cc019007e24dc04c80190086187400089272bbe063c3d489328033000c0048027125a24d4032892f030e187c00c8023279e1c9c88985cd0b7200743314019800624b4499892f0826187c01381870132002449a8065121616dc79e938b004a058c25c8937025a214c00c8938804f004c49980bf1581009627b80370002075c291874b0a91008e001892d096a12e40b180ff10a5008607f809c803f3b5c36891130dba273200ed6010131000e02680ef24aa007c0158021005a266c001802d00fe0072001c03b12b62b4449986210006008caef4021803e55e44cb401f803e495403a802d006a0076039804f0039007eabc895b24aa007c03a8021004a04d42698fb4804b132cabc813100520344210844c804355e406c820b02620344014401f83c2134430f86650f421b4c1d480d1012d002e005803f25e1002e0058621000224dc04682df00d64c1497e895f0dea1b9c18e400f926e023448f85b7299603cc259800f13550036572806d15b9002e000894b000b01b44a34001a5e2004c00485bb000601344a692f10006013400580610b720004265803300861f0c75d8021007a032c0218ebb06be003428986c502561742000c00325e20134005801f00c2016c02380430b72250c3e1894900ca1fdc0138005022a0d940258025042a064c6cc80850001009e29e85b91aee076479f8031042a144c01385471b32012476c403180b63b6c92a805301e240dc0fe903a804b0aac02e81db0061007e29e80890b76000c026801e80174bc4009853d0b76000c026800b003f01444a6400b801216e42dd800325e201340058089003e495429e85b9129a0aac07785131c8a07d4012401f80861744922925501de02ba005d2f10016004c2dd800325e2013400f894d0012076429e8edb008616e42898f3b269e49540298cdf207a03c200fc0430012038a005c04d25e2011c00185bb019a010c005804f00ae016400f8fbf02fa3d1a02ccfbb02fa3d0a00fc16f1f7a05f47a2400b8a7a007c7078c3703ea075c0df800b069e2b52028c383190e026a012c5471c31007e70685471c1d000e00f80030131007e00185bb12721924978804300a224ca001c61d0c1609d403884f700de09d430e860b00e213dc00f87710dbe000c009914b0dd228d436886fd00ee0a342dd85b9012603bc03e8293052a3e0c663924703c6151c05a81fb040207342d686bd079e19cc0f58322803f000c021807700e209d42dd841100f2027c265803b089a112c20c841b01a2) (ReplayFast.packedGroup 4 0x4200dc46b002e2f94026930f15c900560038015009a000c00080690032219c0c8894a802b005c05e8003008a000c040801708d604b400c8065002a006c43480db00aa034a00dc00300ca020400b846b003216cc0698eb127150056001808122a600644348abb04ea01344a64005809a0012003c0a10002001c0468019000600fc09680a9017611ac04f8093013a16cc25c80db0a21001e0508019000e00b4096809300fa13e413b801501a2061499e8082802b000c04f8015050d001e04680018042001c00c801b001200040268948800300240508001042a51ac8c587a10da64c3476b88650072035c0a281d1082a0072010c003000e0064305861d00020024050891d009a2524074956523161e64111818f238a020405e87a88037000c02f80078006000430e8007013e00640228955159e57a43b140158076010436840078032000430e80070a2a14f40268015040e019400d84a322a624344a6864901fe21545bb87a10235006e026801a802b013400980c11582251a003c0010046030427b8019019a17b400380150042104c01d918b003e147421780f280430a2c00e809d1aae023a00ac51f23162bac047400789ee005419c80210862001a010c0010c4a09d430592a306ce033a00ac4f704e6001c145801d0042020a003c013082a))) (q (ReplayFast.packedGroup 3 0x11ac0088005028a37ac39584b5025a005451c85b313590056036800e800b000c032800f002e11ac00c8005002a00ba002c00f002e0054007812d000e001400c860b0ada0a8a00ac0bd0035000e0078017017a000a007c001002a00044d8804d001600440038065009a0064000894b04ea007c310946b231649fc00780dd01ae1e840a286b5096a105427d843e8007000c4c5401b8006020200ac003131d0036000800c80230054432804d0006005403d801901b612e400080070036004456e930d0db21cb421d8413178d00460018001000e005403d801b002201b45724011898e006406d827506c62aec19c92110362) (q (ReplayFast.packedGroup 1 0x4ee2002c009000d000e004800f025a000c0028015003601344d98019001a001c30582a30b6a2472002c00f002e018c00840038032000c032800f002e) (ReplayFast.packedGroup 0 0xa000c0458001000626ac541801301fa002c2ea825b01ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35959 : (runProg 6 (evenMask 217) (s35959,get4 s35959 0) p35959).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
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
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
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
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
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
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h8 h15 h20 h28 h30 h48 h63 h64 h76 h84 h90 h93 h102 h104 h107 h120 h127 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u15 (R u7 Z308 7) 15)
  have u3 := (R u15 (R u7 Z311 7) 15)
  have u23 := (R u15 (R u7 Z314 7) 15)
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u12 := (R u76 Z546 76)
  have u79 := (R u15 Z705 15)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35959 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4260 u90 90) u93 93),(R Z7527 u28 28),(R u1 Z6 1)⟩,⟨(R (R Z1046 u5 5) u23 23),Z5250,(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R u71 Z2022 71),Z5970,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2964 121),Z6787,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z287,Z4933,(R Z7738 u28 28),Z287⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5388 u90 90) u107 107),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2282,Z6162,Z2282,Z2282⟩,⟨Z3341,(R Z6891 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z575 76),(R Z5037 u48 48),Z7850,(R u76 Z575 76)⟩,⟨Z1637,(R Z5524 u93 93),Z1637,Z1637⟩,⟨(R u57 Z2522 57),Z6378,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3633,Z7070,Z3633,Z3633⟩⟩,⟨⟨(R u15 (R u7 Z714 7) 15),(R (R Z5133 u20 20) u84 84),(R u15 (R u7 Z714 7) 15),(R u15 (R u7 Z714 7) 15)⟩,⟨(R Z1815 u107 107),Z5666,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u120 Z2693 120),Z6602,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3860,Z7295,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4408 u93 93),(R Z7589 u28 28),(R u65 Z31 65)⟩,⟨Z1088,(R Z5292 u48 48),Z1088,Z1088⟩,⟨(R u121 Z2119 121),Z6002,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6813 u104 104),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z332 71),Z4958,(R (R Z7754 u28 28) u104 104),(R u71 Z332 71)⟩,⟨Z1375,(R Z5425 u93 93),Z1375,Z1375⟩,⟨Z2332,Z6212,Z2332,Z2332⟩,⟨Z3427,(R Z6922 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z5069 u20 20) u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u1 Z1674 1),(R (R Z5559 u48 48) u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2579,Z6446,Z2579,Z2579⟩,⟨Z3691,(R Z7153 u104 104),Z3691,Z3691⟩⟩,⟨⟨(R u76 Z802 76),(R (R (R Z5165 u20 20) u48 48) u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1831,Z5700,Z1831,Z1831⟩,⟨(R Z2741 u61 61),(R Z6678 u104 104),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3882,Z7334,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4616 u107 107),Z7614,(R u65 Z63 65)⟩,⟨(R Z1126 u118 118),(R Z5325 u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2162,Z6038,Z2162,Z2162⟩,⟨(R Z3118 u128 128),(R Z6847 u28 28),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4982 u107 107),(R Z7777 u104 104),(R u65 Z421 65)⟩,⟨(R u76 Z1439 76),Z5452,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6258,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3528,(R Z6961 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R Z5090 u20 20) u84 84),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1732,Z5592,Z1732,Z1732⟩,⟨Z2620,Z6512,Z2620,Z2620⟩,⟨Z3737,Z7203,Z3737,Z3737⟩⟩,⟨⟨(R u65 Z854 65),(R Z5198 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1860,(R (R Z5789 u48 48) u107 107),Z1860,Z1860⟩,⟨(R u120 Z2854 120),Z6732,(R u120 Z2854 120),(R u120 Z2854 120)⟩,⟨(R (R Z4130 u20 20) u84 84),(R Z7413 u28 28),(R (R Z4130 u20 20) u84 84),(R (R Z4130 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R (R Z4913 u20 20) u84 84),(R (R Z7692 u28 28) u104 104),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R (R (R (R Z1207 u8 8) u20 20) u23 23) u56 56),(R Z5348 u90 90),(R (R (R (R Z1207 u8 8) u20 20) u23 23) u56 56),(R (R (R (R Z1207 u8 8) u20 20) u23 23) u56 56)⟩,⟨Z2204,Z6086,Z2204,Z2204⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6867,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z464 u12 12),(R Z5014 u48 48),Z7813,(R Z464 u12 12)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5490 u48 48),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R (R Z2452 u79 79) u107 107) u127 127),Z6316,(R (R (R Z2452 u79 79) u107 107) u127 127),(R (R (R Z2452 u79 79) u107 107) u127 127)⟩,⟨Z3575,Z7031,Z3575,Z3575⟩⟩,⟨⟨Z684,(R (R (R Z5111 u20 20) u84 84) u93 93),Z684,Z684⟩,⟨(R u102 Z1757 102),(R Z5625 u48 48),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2656,(R Z6554 u28 28),Z2656,Z2656⟩,⟨Z3803,Z7258,Z3803,Z3803⟩⟩,⟨⟨Z917,(R Z5227 u93 93),Z917,Z917⟩,⟨Z1914,Z5824,Z1914,Z1914⟩,⟨(R u57 Z2947 57),Z6757,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4172 u20 20) u84 84),Z7470,(R (R Z4172 u20 20) u84 84),(R (R Z4172 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4308 u90 90),Z7536,(R u65 Z19 65)⟩,⟨Z1056,(R Z5268 u107 107),Z1056,Z1056⟩,⟨(R (R (R (R Z2053 u8 8) u38 38) u39 39) u56 56),Z5978,(R (R (R (R Z2053 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2053 u8 8) u38 38) u39 39) u56 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6791,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4939 u90 90),(R Z7742 u28 28),(R u102 Z291 102)⟩,⟨(R Z1312 u28 28),(R Z5395 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u76 Z2286 76),Z6176,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3355,Z6895,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z579 76),Z5045,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1644,(R Z5530 u93 93),Z1644,Z1644⟩,⟨(R u121 Z2542 121),Z6394,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3642,(R Z7077 u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u15 (R u7 Z722 7) 15),(R (R Z5149 u20 20) u84 84),(R u15 (R u7 Z722 7) 15),(R u15 (R u7 Z722 7) 15)⟩,⟨Z1819,(R Z5674 u107 107),Z1819,Z1819⟩,⟨(R u120 Z2698 120),Z6630,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3864,(R Z7302 u104 104),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z35,Z4452,(R Z7593 u28 28),Z35⟩,⟨(R Z1102 u30 30),Z5301,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2136,(R Z6010 u104 104),Z2136,Z2136⟩,⟨(R u121 Z3046 121),Z6831,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4962,(R (R Z7761 u28 28) u104 104),(R u71 Z363 71)⟩,⟨Z1384,Z5431,Z1384,Z1384⟩,⟨Z2342,Z6224,Z2342,Z2342⟩,⟨Z3489,Z6928,Z3489,Z3489⟩⟩,⟨⟨(R u76 Z595 76),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u65 Z1694 65),(R (R Z5567 u48 48) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2585,Z6460,Z2585,Z2585⟩,⟨Z3708,(R Z7163 u104 104),Z3708,Z3708⟩⟩,⟨⟨Z811,(R (R (R Z5172 u20 20) u48 48) u84 84),Z811,Z811⟩,⟨Z1835,(R Z5755 u107 107),Z1835,Z1835⟩,⟨(R Z2766 u118 118),Z6690,(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨(R (R Z4050 u20 20) u84 84),(R (R Z7357 u28 28) u104 104),(R (R Z4050 u20 20) u84 84),(R (R Z4050 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4652 u48 48),Z7629,(R u65 Z67 65)⟩,⟨(R u71 Z1161 71),(R (R (R Z5331 u90 90) u93 93) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2177,Z6046,Z2177,Z2177⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6851 u104 104),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4986,(R Z7787 u104 104),(R u65 Z428 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5467,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2390 126),Z6272,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3546,Z6988,Z3546,Z3546⟩⟩,⟨⟨Z656,(R (R Z5096 u20 20) u84 84),Z656,Z656⟩,⟨Z1740,(R Z5608 u107 107),Z1740,Z1740⟩,⟨Z2634,Z6524,Z2634,Z2634⟩,⟨Z3763,(R Z7217 u28 28),Z3763,Z3763⟩⟩,⟨⟨Z873,(R Z5206 u90 90),Z873,Z873⟩,⟨(R Z1867 u104 104),(R (R Z5797 u48 48) u107 107),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2877 u127 127),Z6740,(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨(R (R Z4140 u20 20) u84 84),Z7437,(R (R Z4140 u20 20) u84 84),(R (R Z4140 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4917 u20 20) u84 84),Z7705,(R u76 Z185 76)⟩,⟨Z1222,(R (R Z5356 u48 48) u90 90),Z1222,Z1222⟩,⟨Z2215,Z6106,Z2215,Z2215⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z6876 u104 104),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u76 Z477 76),(R Z5021 u107 107),(R Z7824 u104 104),(R u76 Z477 76)⟩,⟨(R (R Z1600 u79 79) u93 93),Z5501,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2493,Z6334,Z2493,Z2493⟩,⟨Z3593,Z7046,Z3593,Z3593⟩⟩,⟨⟨Z693,(R (R (R Z5118 u20 20) u84 84) u107 107),Z693,Z693⟩,⟨Z1768,(R Z5632 u48 48),Z1768,Z1768⟩,⟨Z2660,(R Z6564 u28 28),Z2660,Z2660⟩,⟨Z3823,(R Z7267 u104 104),Z3823,Z3823⟩⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R Z5233 u93 93),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R u102 Z1959 102),(R Z5841 u48 48),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u121 Z2952 121),Z6762,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4192 u90 90),Z7489,(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4344 u48 48),(R Z7557 u104 104),(R u65 Z23 65)⟩,⟨(R Z1074 u93 93),Z5272,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2083,Z5986,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6801 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4944 u90 90),(R Z7746 u28 28),(R u71 Z318 71)⟩,⟨Z1358,(R Z5406 u90 90),Z1358,Z1358⟩,⟨Z2295,Z6190,Z2295,Z2295⟩,⟨Z3373,Z6899,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z5060 u20 20) u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1655 u128 128),(R Z5545 u93 93),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 Z2550 121),(R Z6412 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3649,(R Z7090 u104 104),Z3649,Z3649⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5153 u20 20) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1823,Z5681,Z1823,Z1823⟩,⟨Z2706,Z6642,Z2706,Z2706⟩,⟨Z3874,Z7309,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4482,Z7598,(R u1 Z39 1)⟩,⟨Z1108,(R Z5314 u90 90),Z1108,Z1108⟩,⟨Z2145,Z6018,Z2145,Z2145⟩,⟨Z3071,(R Z6839 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R Z386 u104 104),(R Z4969 u93 93),(R Z7765 u28 28),(R Z386 u104 104)⟩,⟨Z1389,(R Z5436 u48 48),Z1389,Z1389⟩,⟨Z2347,Z6236,Z2347,Z2347⟩,⟨Z3500,(R Z6936 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z599,(R (R (R Z5080 u20 20) u84 84) u90 90),Z599,Z599⟩,⟨(R u65 Z1701 65),(R Z5575 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2596,(R Z6476 u104 104),Z2596,Z2596⟩,⟨Z3716,Z7174,Z3716,Z3716⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5178 u20 20) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1846,Z5762,Z1846,Z1846⟩,⟨Z2771,Z6713,Z2771,Z2771⟩,⟨(R Z4086 u107 107),(R Z7361 u28 28),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4904 u20 20) u84 84),(R Z7648 u28 28),(R u65 Z71 65)⟩,⟨(R u71 Z1169 71),(R (R Z5338 u90 90) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2187,Z6056,Z2187,Z2187⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z6856,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z440,(R Z4993 u107 107),(R Z7798 u104 104),Z440⟩,⟨(R u126 Z1542 126),(R (R Z5474 u48 48) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2401,Z6288,Z2401,Z2401⟩,⟨Z3563,(R Z6997 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z665,(R (R (R Z5102 u20 20) u84 84) u93 93),Z665,Z665⟩,⟨Z1746,Z5612,Z1746,Z1746⟩,⟨Z2643,(R Z6536 u28 28),Z2643,Z2643⟩,⟨Z3780,(R Z7243 u104 104),Z3780,Z3780⟩⟩,⟨⟨(R Z888 u20 20),(R Z5213 u107 107),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R (R Z1893 u5 5) u38 38) u39 39),(R Z5803 u107 107),(R (R (R Z1893 u5 5) u38 38) u39 39),(R (R (R Z1893 u5 5) u38 38) u39 39)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z6746,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩,⟨(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z7449 u28 28),(R (R (R Z4154 u20 20) u84 84) u107 107),(R (R (R Z4154 u20 20) u84 84) u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4923 u93 93),(R Z7723 u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1229 u84 84),(R (R Z5375 u48 48) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2250,Z6126,Z2250,Z2250⟩,⟨Z3320,Z6881,Z3320,Z3320⟩⟩,⟨⟨(R Z491 u90 90),(R Z5025 u107 107),Z7829,(R Z491 u90 90)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5513 u93 93),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6350,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3613,Z7056,Z3613,Z3613⟩⟩,⟨⟨Z700,(R (R Z5122 u20 20) u84 84),Z700,Z700⟩,⟨(R (R Z1790 u3 3) u39 39),Z5639,(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨Z2664,Z6576,Z2664,Z2664⟩,⟨Z3835,Z7276,Z3835,Z3835⟩⟩,⟨⟨(R Z964 u84 84),Z5239,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z5858,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u121 Z2956 121),Z6770,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4216,Z7505,Z4216,Z4216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4372 u93 93),(R Z7568 u28 28),(R u65 Z27 65)⟩,⟨Z1079,(R Z5283 u107 107),Z1079,Z1079⟩,⟨(R u57 Z2097 57),Z5994,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3021 57),Z6809,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4952 u93 93),(R Z7750 u28 28),(R u71 Z325 71)⟩,⟨Z1369,(R Z5421 u93 93),Z1369,Z1369⟩,⟨(R Z2316 u61 61),Z6198,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3415,Z6918,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5065 u20 20) u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1659,(R (R Z5551 u93 93) u107 107),Z1659,Z1659⟩,⟨Z2567,(R Z6430 u104 104),Z2567,Z2567⟩,⟨Z3665,(R Z7133 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z798,(R (R (R Z5159 u20 20) u84 84) u107 107),Z798,Z798⟩,⟨Z1827,(R Z5688 u48 48),Z1827,Z1827⟩,⟨Z2725,Z6652,Z2725,Z2725⟩,⟨Z3878,(R Z7322 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4554 u107 107),(R Z7607 u104 104),(R u1 Z43 1)⟩,⟨Z1116,(R Z5319 u90 90),Z1116,Z1116⟩,⟨Z2157,Z6028,Z2157,Z2157⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R Z6843 u28 28) u104 104),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4974 u93 93),Z7769,(R u1 Z396 1)⟩,⟨Z1393,Z5444,Z1393,Z1393⟩,⟨(R u62 Z2367 62),Z6248,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3517,Z6942,Z3517,Z3517⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R (R (R Z5084 u20 20) u84 84) u90 90),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1712,Z5588,Z1712,Z1712⟩,⟨(R Z2611 u118 118),Z6498,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3725,(R Z7183 u104 104),Z3725,Z3725⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5188 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1853,Z5774,Z1853,Z1853⟩,⟨Z2825,(R Z6721 u28 28),Z2825,Z2825⟩,⟨Z4108,Z7399,Z4108,Z4108⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4908 u20 20) u84 84),Z7682,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5344 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2194,Z6070,Z2194,Z2194⟩,⟨(R u126 Z3206 126),Z6861,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z458,Z4997,(R Z7808 u104 104),Z458⟩,⟨Z1554,(R Z5481 u48 48),Z1554,Z1554⟩,⟨Z2429,Z6304,Z2429,Z2429⟩,⟨Z3569,Z7009,Z3569,Z3569⟩⟩,⟨⟨Z680,(R (R (R Z5107 u20 20) u84 84) u93 93),Z680,Z680⟩,⟨Z1752,(R (R Z5618 u48 48) u107 107),Z1752,Z1752⟩,⟨Z2649,(R Z6546 u28 28),Z2649,Z2649⟩,⟨Z3786,(R Z7253 u28 28),Z3786,Z3786⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5220,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u102 Z1900 102),(R Z5817 u48 48),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u57 Z2940 57),Z6751,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R (R Z4164 u20 20) u48 48) u84 84),Z7461,(R (R (R Z4164 u20 20) u48 48) u84 84),(R (R (R Z4164 u20 20) u48 48) u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z4928 u107 107),(R Z7733 u28 28),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u57 Z1245 57),(R (R Z5382 u90 90) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2268 u12 12) u48 48),Z6138,(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨Z3327,Z6887,Z3327,Z3327⟩⟩,⟨⟨(R u76 Z522 76),Z5031,(R Z7844 u104 104),(R u76 Z522 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5517 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),(R Z6362 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3619,(R Z7063 u104 104),Z3619,Z3619⟩⟩,⟨⟨Z704,(R (R (R Z5129 u20 20) u84 84) u107 107),Z704,Z704⟩,⟨Z1797,Z5648,Z1797,Z1797⟩,⟨Z2669,Z6586,Z2669,Z2669⟩,⟨Z3841,Z7288,Z3841,Z3841⟩⟩,⟨⟨Z969,Z5243,Z969,Z969⟩,⟨(R u71 Z2016 71),Z5962,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2960 121),Z6780,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4228 u48 48),(R Z7522 u28 28),(R Z4228 u48 48),(R Z4228 u48 48)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4264 u90 90),(R Z7529 u28 28),(R u1 Z7 1)⟩,⟨(R (R Z1049 u5 5) u23 23),(R Z5251 u48 48),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R u71 Z2023 71),Z5972,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2965,(R Z6788 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u102 Z288 102),Z4935,(R Z7739 u28 28),(R u102 Z288 102)⟩,⟨Z1296,(R (R Z5390 u48 48) u90 90),Z1296,Z1296⟩,⟨(R u76 Z2283 76),Z6168,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3351,Z6892,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z576 76),(R Z5038 u48 48),Z7851,(R u76 Z576 76)⟩,⟨Z1638,(R (R Z5525 u48 48) u93 93),Z1638,Z1638⟩,⟨(R u121 Z2535 121),(R Z6382 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3635,(R Z7072 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u15 (R u7 Z716 7) 15),(R (R Z5134 u20 20) u84 84),(R u15 (R u7 Z716 7) 15),(R u15 (R u7 Z716 7) 15)⟩,⟨(R Z1816 u107 107),Z5668,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2694,(R Z6610 u104 104),Z2694,Z2694⟩,⟨Z3861,(R Z7297 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4416 u93 93),(R Z7590 u28 28),(R u65 Z32 65)⟩,⟨Z1089,(R Z5293 u48 48),Z1089,Z1089⟩,⟨(R u121 Z2126 121),Z6004,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3032 57),Z6817,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4959 u48 48),(R Z7757 u28 28),(R (R u71 Z333 71) u79 79)⟩,⟨Z1376,(R Z5426 u93 93),Z1376,Z1376⟩,⟨Z2334,(R Z6214 u104 104),Z2334,Z2334⟩,⟨Z3454,Z6923,Z3454,Z3454⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5071 u20 20) u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1680,(R Z5560 u93 93),Z1680,Z1680⟩,⟨Z2581,Z6448,Z2581,Z2581⟩,⟨Z3694,Z7154,Z3694,Z3694⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z5166 u20 20) u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1832,Z5703,Z1832,Z1832⟩,⟨(R Z2744 u61 61),(R Z6680 u104 104),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3883,(R Z7353 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4622 u48 48),Z7622,(R u65 Z64 65)⟩,⟨(R Z1127 u118 118),(R (R Z5327 u90 90) u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2166,Z6040,Z2166,Z2166⟩,⟨(R Z3119 u128 128),Z6848,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4983,Z7778,(R u65 Z422 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5464 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2384 126),Z6260,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3530,Z6962,Z3530,Z3530⟩⟩,⟨⟨Z652,(R (R Z5092 u20 20) u84 84),Z652,Z652⟩,⟨(R Z1734 u38 38),Z5593,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2623,(R Z6514 u104 104),Z2623,Z2623⟩,⟨Z3739,Z7208,Z3739,Z3739⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5199 u90 90) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1864,(R Z5790 u107 107),Z1864,Z1864⟩,⟨(R u120 Z2855 120),Z6733,(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨(R (R Z4132 u20 20) u84 84),Z7416,(R (R Z4132 u20 20) u84 84),(R (R Z4132 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R (R (R Z4914 u20 20) u48 48) u84 84),(R Z7693 u28 28),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20)⟩,⟨Z1210,(R Z5350 u90 90),Z1210,Z1210⟩,⟨Z2207,Z6094,Z2207,Z2207⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6868,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z467 76),Z5015,Z7814,(R u76 Z467 76)⟩,⟨(R u63 Z1566 63),(R Z5492 u48 48),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R (R Z2453 u79 79) u107 107) u127 127),Z6322,(R (R (R Z2453 u79 79) u107 107) u127 127),(R (R (R Z2453 u79 79) u107 107) u127 127)⟩,⟨Z3579,Z7032,Z3579,Z3579⟩⟩,⟨⟨Z686,(R (R (R Z5113 u20 20) u84 84) u93 93),Z686,Z686⟩,⟨Z1758,Z5626,Z1758,Z1758⟩,⟨Z2657,(R Z6558 u28 28),Z2657,Z2657⟩,⟨Z3805,Z7261,Z3805,Z3805⟩⟩,⟨⟨Z932,(R (R Z5228 u48 48) u93 93),Z932,Z932⟩,⟨Z1923,Z5826,Z1923,Z1923⟩,⟨(R (R u57 Z2948 57) u61 61),Z6758,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨(R (R Z4176 u20 20) u84 84),Z7472,(R (R Z4176 u20 20) u84 84),(R (R Z4176 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4316 u93 93),Z7537,(R u65 Z20 65)⟩,⟨(R Z1070 u93 93),Z5269,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R (R (R (R Z2054 u8 8) u38 38) u39 39) u48 48) u56 56),Z5980,(R (R (R (R (R Z2054 u8 8) u38 38) u39 39) u48 48) u56 56),(R (R (R (R (R Z2054 u8 8) u38 38) u39 39) u48 48) u56 56)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6792,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4940 u90 90),(R (R Z7743 u28 28) u104 104),(R u102 Z292 102)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5397 u48 48) u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u76 Z2287 76),Z6178,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3357,(R Z6896 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z580 76),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1646,(R (R Z5542 u93 93) u107 107),Z1646,Z1646⟩,⟨(R u121 Z2544 121),Z6400,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3644,Z7078,Z3644,Z3644⟩⟩,⟨⟨(R u15 (R u7 Z723 7) 15),(R (R (R Z5150 u20 20) u48 48) u84 84),(R u15 (R u7 Z723 7) 15),(R u15 (R u7 Z723 7) 15)⟩,⟨Z1820,(R Z5676 u107 107),Z1820,Z1820⟩,⟨Z2700,Z6632,Z2700,Z2700⟩,⟨Z3866,Z7303,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4464,(R Z7594 u28 28),(R u1 Z36 1)⟩,⟨Z1103,Z5303,Z1103,Z1103⟩,⟨Z2140,(R Z6012 u104 104),Z2140,Z2140⟩,⟨(R u121 Z3048 121),Z6832,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4964,(R (R Z7762 u28 28) u104 104),(R u71 Z365 71)⟩,⟨Z1386,Z5433,Z1386,Z1386⟩,⟨Z2344,Z6226,Z2344,Z2344⟩,⟨Z3491,Z6932,Z3491,Z3491⟩⟩,⟨⟨(R u76 Z596 76),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u65 Z1695 65),(R (R Z5568 u48 48) u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2586,Z6466,Z2586,Z2586⟩,⟨Z3710,(R Z7164 u104 104),Z3710,Z3710⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5173 u20 20) u48 48) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1836,(R Z5756 u107 107),Z1836,Z1836⟩,⟨(R Z2767 u118 118),Z6694,(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨(R (R Z4052 u20 20) u84 84),(R Z7358 u28 28),(R (R Z4052 u20 20) u84 84),(R (R Z4052 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4660 u48 48),Z7639,(R u65 Z68 65)⟩,⟨(R u71 Z1163 71),(R (R Z5332 u90 90) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2183,Z6048,Z2183,Z2183⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6852,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4987,(R Z7789 u104 104),(R u65 Z430 65)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5468,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z6276 u104 104),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3547,(R Z6992 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z657,(R (R Z5097 u20 20) u84 84),Z657,Z657⟩,⟨Z1741,Z5609,Z1741,Z1741⟩,⟨Z2635,Z6528,Z2635,Z2635⟩,⟨Z3775,Z7218,Z3775,Z3775⟩⟩,⟨⟨Z882,(R Z5208 u93 93),Z882,Z882⟩,⟨(R Z1869 u104 104),(R (R Z5798 u48 48) u107 107),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u120 Z2911 120),Z6741,(R u120 Z2911 120),(R u120 Z2911 120)⟩,⟨(R (R Z4142 u20 20) u84 84),(R Z7444 u28 28),(R (R Z4142 u20 20) u84 84),(R (R Z4142 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4919 u20 20) u84 84),(R Z7707 u104 104),(R Z190 u84 84)⟩,⟨(R u120 Z1223 120),(R Z5361 u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2242,Z6114,Z2242,Z2242⟩,⟨Z3317,Z6878,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5022 u48 48) u107 107),(R Z7825 u104 104),(R u76 Z479 76)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5509 u93 93),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6340,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3594,(R Z7048 u104 104),Z3594,Z3594⟩⟩,⟨⟨Z695,(R (R Z5119 u20 20) u84 84),Z695,Z695⟩,⟨Z1773,(R Z5633 u48 48),Z1773,Z1773⟩,⟨Z2661,(R Z6566 u28 28),Z2661,Z2661⟩,⟨Z3824,(R Z7273 u104 104),Z3824,Z3824⟩⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),Z5235,(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨(R u102 Z1968 102),(R Z5843 u48 48),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u121 Z2953 121),Z6764,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4196,(R Z7491 u28 28),Z4196,Z4196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4352,Z7561,(R u65 Z24 65)⟩,⟨(R Z1075 u93 93),Z5273,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u57 Z2086 57),Z5988,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3018,Z6802,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4945 u48 48) u90 90),(R Z7747 u28 28),(R u71 Z319 71)⟩,⟨(R Z1363 u28 28),(R Z5410 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2299,Z6192,Z2299,Z2299⟩,⟨Z3375,Z6900,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5061 u20 20) u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1656 u128 128),(R Z5546 u93 93),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u121 Z2551 121),Z6416,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3651,(R Z7097 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z5155 u20 20) u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1824,Z5683,Z1824,Z1824⟩,⟨(R u120 Z2709 120),Z6644,(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3875,(R Z7310 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4486 u48 48),Z7599,(R u1 Z40 1)⟩,⟨Z1110,(R Z5315 u90 90),Z1110,Z1110⟩,⟨Z2147,Z6020,Z2147,Z2147⟩,⟨(R Z3092 u64 64),(R Z6840 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z387,(R Z4971 u93 93),(R Z7766 u28 28),Z387⟩,⟨Z1390,Z5437,Z1390,Z1390⟩,⟨Z2348,Z6238,Z2348,Z2348⟩,⟨Z3501,Z6937,Z3501,Z3501⟩⟩,⟨⟨Z609,(R (R (R (R Z5081 u20 20) u48 48) u84 84) u90 90),Z609,Z609⟩,⟨(R u65 Z1703 65),(R Z5577 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2602,Z6484,Z2602,Z2602⟩,⟨Z3718,Z7176,Z3718,Z3718⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5179 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1847,(R Z5768 u48 48),Z1847,Z1847⟩,⟨(R u62 Z2777 62),Z6714,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨(R Z4088 u107 107),Z7366,(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4905 u20 20) u84 84) u90 90),(R Z7650 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5340 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2188,Z6058,Z2188,Z2188⟩,⟨(R u126 Z3198 126),(R Z6858 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z446,Z4994,Z7799,Z446⟩,⟨(R u126 Z1546 126),(R Z5475 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u63 Z2413 63),Z6292,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3564,(R Z6999 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R Z673 u30 30),(R (R (R Z5103 u20 20) u84 84) u93 93),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u102 Z1749 102),Z5613,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2645,(R Z6538 u28 28),Z2645,Z2645⟩,⟨Z3782,(R Z7248 u28 28),Z3782,Z3782⟩⟩,⟨⟨Z897,(R Z5215 u48 48),Z897,Z897⟩,⟨(R (R (R Z1894 u5 5) u38 38) u39 39),(R Z5805 u107 107),(R (R (R Z1894 u5 5) u38 38) u39 39),(R (R (R Z1894 u5 5) u38 38) u39 39)⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),Z6748,(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩,⟨(R (R (R Z4156 u20 20) u84 84) u107 107),(R Z7451 u28 28),(R (R (R Z4156 u20 20) u84 84) u107 107),(R (R (R Z4156 u20 20) u84 84) u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4924,Z7727,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1235,(R Z5376 u90 90),Z1235,Z1235⟩,⟨Z2256,(R Z6130 u28 28),Z2256,Z2256⟩,⟨Z3321,Z6884,Z3321,Z3321⟩⟩,⟨⟨Z493,(R Z5027 u107 107),Z7830,Z493⟩,⟨Z1606,(R (R Z5514 u48 48) u93 93),Z1606,Z1606⟩,⟨(R (R Z2506 u104 104) u128 128),Z6354,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3614,(R Z7058 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z701,(R (R Z5123 u20 20) u84 84),Z701,Z701⟩,⟨(R (R Z1791 u3 3) u39 39),Z5641,(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨Z2665,Z6580,Z2665,Z2665⟩,⟨Z3837,(R Z7278 u104 104),Z3837,Z3837⟩⟩,⟨⟨(R Z966 u84 84),(R Z5240 u48 48),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z5954,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u121 Z2957 121),Z6772,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4220 u107 107),Z7508,(R Z4220 u107 107),(R Z4220 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4392 u93 93),Z7569,(R u65 Z28 65)⟩,⟨Z1082,(R Z5285 u48 48),Z1082,Z1082⟩,⟨(R u57 Z2099 57),Z5996,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3022 57),Z6810,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4953,(R Z7751 u28 28),(R u71 Z326 71)⟩,⟨Z1370,(R (R Z5422 u93 93) u107 107),Z1370,Z1370⟩,⟨(R Z2318 u61 61),Z6200,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3417,Z6919,Z3417,Z3417⟩⟩,⟨⟨(R u76 Z588 76),(R (R (R Z5066 u20 20) u48 48) u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u1 Z1663 1),(R (R Z5553 u93 93) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2572,(R Z6432 u104 104),Z2572,Z2572⟩,⟨Z3670,(R Z7135 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z799,(R (R (R Z5160 u20 20) u84 84) u107 107),Z799,Z799⟩,⟨Z1828,(R Z5689 u48 48),Z1828,Z1828⟩,⟨Z2732,(R Z6654 u104 104),Z2732,Z2732⟩,⟨Z3879,Z7323,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4564 u48 48),Z7608,(R u1 Z44 1)⟩,⟨Z1119,(R (R Z5320 u48 48) u90 90),Z1119,Z1119⟩,⟨Z2159,Z6030,Z2159,Z2159⟩,⟨Z3106,(R Z6844 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u1 Z398 1),(R Z4975 u93 93),(R Z7771 u104 104),(R u1 Z398 1)⟩,⟨(R u76 Z1426 76),(R Z5445 u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2370 u38 38) u48 48),Z6252,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3519,Z6947,Z3519,Z3519⟩⟩,⟨⟨(R Z647 u79 79),(R (R (R Z5086 u20 20) u84 84) u90 90),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1715,(R Z5589 u107 107),Z1715,Z1715⟩,⟨(R Z2612 u118 118),Z6506,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3729,Z7185,Z3729,Z3729⟩⟩,⟨⟨(R u65 Z849 65),(R Z5193 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1854,Z5775,Z1854,Z1854⟩,⟨(R u63 Z2836 63),Z6724,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R (R Z4124 u20 20) u84 84),Z7404,(R (R Z4124 u20 20) u84 84),(R (R Z4124 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4909 u20 20) u84 84),Z7683,Z141⟩,⟨Z1182,(R (R Z5345 u48 48) u90 90),Z1182,Z1182⟩,⟨Z2196,Z6074,Z2196,Z2196⟩,⟨(R u126 Z3209 126),(R Z6864 u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z459,Z4998,(R Z7809 u104 104),Z459⟩,⟨(R u63 Z1557 63),Z5482,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2449 u79 79) u107 107),(R Z6310 u28 28),(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,⟨Z3570,(R Z7017 u104 104),Z3570,Z3570⟩⟩,⟨⟨Z681,(R (R (R (R Z5108 u20 20) u48 48) u84 84) u93 93),Z681,Z681⟩,⟨Z1754,(R Z5619 u107 107),Z1754,Z1754⟩,⟨Z2651,(R Z6548 u28 28),Z2651,Z2651⟩,⟨Z3789,(R Z7254 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R Z913 u84 84),(R Z5222 u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u102 Z1902 102),(R Z5818 u48 48),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z2941 57),Z6753,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4166 u20 20) u84 84),(R Z7463 u104 104),(R (R Z4166 u20 20) u84 84),(R (R Z4166 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4929,(R Z7734 u28 28),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u57 Z1248 57),(R (R (R Z5383 u48 48) u90 90) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2279,Z6142,Z2279,Z2279⟩,⟨Z3333,Z6888,Z3333,Z3333⟩⟩,⟨⟨(R (R Z545 u79 79) u107 107),Z5032,(R Z7845 u104 104),(R (R Z545 u79 79) u107 107)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5519 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2515 57),Z6366,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3620,Z7064,Z3620,Z3620⟩⟩,⟨⟨(R u15 (R u7 Z707 7) 15),(R (R Z5130 u20 20) u84 84),(R u15 (R u7 Z707 7) 15),(R u15 (R u7 Z707 7) 15)⟩,⟨Z1803,(R Z5663 u107 107),Z1803,Z1803⟩,⟨Z2674,Z6588,Z2674,Z2674⟩,⟨Z3854,Z7289,Z3854,Z3854⟩⟩,⟨⟨Z1023,Z5245,Z1023,Z1023⟩,⟨(R u71 Z2018 71),Z5964,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),(R Z6783 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4236,(R Z7523 u28 28),Z4236,Z4236⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4278 u90 90) u107 107),Z7532,(R u1 Z17 1)⟩,⟨Z1050,Z5253,Z1050,Z1050⟩,⟨(R Z2024 u104 104),Z5974,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6789,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4937 u90 90),(R Z7740 u28 28),(R u102 Z289 102)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5391 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u76 Z2284 76),Z6172,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3352,Z6893,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z577 76),(R Z5040 u48 48),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1640,(R Z5526 u93 93),Z1640,Z1640⟩,⟨(R u121 Z2538 121),Z6386,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3637,Z7073,Z3637,Z3637⟩⟩,⟨⟨(R u15 (R u7 Z719 7) 15),(R (R Z5136 u20 20) u84 84),(R u15 (R u7 Z719 7) 15),(R u15 (R u7 Z719 7) 15)⟩,⟨(R Z1817 u107 107),Z5670,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2695,Z6614,Z2695,Z2695⟩,⟨Z3862,Z7298,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4422,(R Z7591 u28 28),(R u65 Z33 65)⟩,⟨Z1095,(R Z5294 u48 48),Z1095,Z1095⟩,⟨(R u121 Z2128 121),Z6006,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3033 57),Z6820,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4960,(R (R Z7759 u28 28) u104 104),(R u71 Z361 71)⟩,⟨Z1377,(R Z5427 u93 93),Z1377,Z1377⟩,⟨Z2336,(R Z6216 u104 104),Z2336,Z2336⟩,⟨Z3455,Z6925,Z3455,Z3455⟩⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u65 Z1689 65),(R Z5562 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2582,Z6450,Z2582,Z2582⟩,⟨Z3696,Z7155,Z3696,Z3696⟩⟩,⟨⟨Z804,(R (R Z5168 u20 20) u84 84),Z804,Z804⟩,⟨Z1833,(R Z5753 u107 107),Z1833,Z1833⟩,⟨(R Z2745 u61 61),(R Z6682 u104 104),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3884,(R Z7354 u28 28),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4624 u48 48),(R Z7623 u104 104),(R u65 Z65 65)⟩,⟨(R Z1128 u118 118),(R (R Z5328 u90 90) u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2171,Z6042,Z2171,Z2171⟩,⟨(R Z3120 u128 128),Z6849,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4984 u48 48),Z7779,(R u65 Z424 65)⟩,⟨Z1461,Z5465,Z1461,Z1461⟩,⟨(R u126 Z2386 126),Z6262,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3531,Z6978,Z3531,Z3531⟩⟩,⟨⟨Z653,(R (R Z5094 u20 20) u84 84),Z653,Z653⟩,⟨(R Z1738 u38 38),Z5594,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2626,(R Z6516 u104 104),Z2626,Z2626⟩,⟨Z3749,(R Z7210 u104 104),Z3749,Z3749⟩⟩,⟨⟨Z859,(R (R Z5201 u48 48) u90 90),Z859,Z859⟩,⟨(R Z1865 u104 104),(R Z5792 u107 107),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u120 Z2857 120),Z6734,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨(R (R (R Z4136 u20 20) u84 84) u93 93),(R Z7418 u104 104),(R (R (R Z4136 u20 20) u84 84) u93 93),(R (R (R Z4136 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4915 u20 20) u84 84),(R Z7695 u28 28),(R u76 Z178 76)⟩,⟨(R u120 Z1212 120),(R (R Z5354 u90 90) u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2210,Z6100,Z2210,Z2210⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6874 u104 104),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z470 76),Z5016,Z7822,(R u76 Z470 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5494,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2484,Z6328,Z2484,Z2484⟩,⟨Z3589,Z7033,Z3589,Z3589⟩⟩,⟨⟨Z689,(R (R Z5115 u20 20) u84 84),Z689,Z689⟩,⟨Z1762,Z5627,Z1762,Z1762⟩,⟨Z2658,(R Z6560 u28 28),Z2658,Z2658⟩,⟨Z3806,Z7262,Z3806,Z3806⟩⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5230 u93 93),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R u102 Z1955 102),(R Z5838 u48 48),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u121 Z2949 121),(R Z6759 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4182 u20 20) u84 84),(R Z7479 u104 104),(R (R Z4182 u20 20) u84 84),(R (R Z4182 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4322,(R Z7547 u104 104),(R u65 Z21 65)⟩,⟨Z1072,(R Z5270 u48 48),Z1072,Z1072⟩,⟨(R (R (R (R Z2055 u8 8) u39 39) u48 48) u56 56),Z5982,(R (R (R (R Z2055 u8 8) u39 39) u48 48) u56 56),(R (R (R (R Z2055 u8 8) u39 39) u48 48) u56 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6793,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4942 u90 90),(R Z7744 u28 28),(R u102 Z293 102)⟩,⟨Z1341,(R (R Z5398 u48 48) u90 90),Z1341,Z1341⟩,⟨(R u76 Z2288 76),Z6182,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3359,Z6897,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5058 u20 20) u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1649,(R Z5543 u93 93),Z1649,Z1649⟩,⟨(R u121 Z2547 121),Z6402,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3645,Z7082,Z3645,Z3645⟩⟩,⟨⟨(R u15 (R u7 Z725 7) 15),(R (R Z5151 u20 20) u84 84),(R u15 (R u7 Z725 7) 15),(R u15 (R u7 Z725 7) 15)⟩,⟨Z1821,(R Z5678 u107 107),Z1821,Z1821⟩,⟨(R u120 Z2703 120),(R Z6634 u104 104),(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3868,Z7307,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4474,(R Z7595 u28 28),(R u1 Z37 1)⟩,⟨Z1104,Z5308,Z1104,Z1104⟩,⟨Z2141,Z6014,Z2141,Z2141⟩,⟨(R u121 Z3059 121),(R Z6834 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4966 u93 93),(R Z7763 u28 28),(R u71 Z366 71)⟩,⟨Z1387,(R Z5434 u107 107),Z1387,Z1387⟩,⟨Z2345,Z6232,Z2345,Z2345⟩,⟨Z3495,Z6933,Z3495,Z3495⟩⟩,⟨⟨(R u76 Z597 76),(R (R (R Z5078 u20 20) u84 84) u90 90),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u65 Z1698 65),(R (R Z5570 u48 48) u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2589,Z6468,Z2589,Z2589⟩,⟨Z3713,(R Z7165 u104 104),Z3713,Z3713⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5174 u20 20) u48 48) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1837,(R Z5757 u107 107),Z1837,Z1837⟩,⟨(R Z2769 u118 118),Z6702,(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z4056,(R Z7359 u28 28),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4668 u48 48),(R Z7643 u28 28),(R u65 Z69 65)⟩,⟨(R u71 Z1165 71),(R (R (R Z5333 u48 48) u90 90) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2185,Z6050,Z2185,Z2185⟩,⟨(R u62 Z3189 62),Z6854,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4989,Z7791,(R u65 Z431 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5469,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2393 126),Z6278,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3550,(R Z6994 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z659,(R (R Z5098 u20 20) u84 84),Z659,Z659⟩,⟨(R u102 Z1743 102),(R Z5610 u48 48),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2637,Z6532,Z2637,Z2637⟩,⟨Z3776,(R Z7222 u104 104),Z3776,Z3776⟩⟩,⟨⟨Z884,Z5210,Z884,Z884⟩,⟨(R Z1870 u104 104),(R (R Z5800 u48 48) u107 107),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R Z6743 u104 104),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩,⟨(R (R Z4144 u20 20) u84 84),(R Z7446 u28 28),(R (R Z4144 u20 20) u84 84),(R (R Z4144 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4921 u90 90),(R Z7713 u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 Z1224 120),(R (R Z5373 u90 90) u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2244,Z6116,Z2244,Z2244⟩,⟨Z3318,Z6879,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z481 76),(R Z5023 u107 107),Z7827,(R u76 Z481 76)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5511 u93 93),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R Z2503 u128 128),Z6342,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3595,Z7054,Z3595,Z3595⟩⟩,⟨⟨Z696,(R (R (R Z5120 u20 20) u48 48) u84 84),Z696,Z696⟩,⟨(R (R Z1787 u3 3) u39 39),(R Z5634 u48 48),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨Z2662,(R Z6568 u28 28),Z2662,Z2662⟩,⟨Z3830,Z7274,Z3830,Z3830⟩⟩,⟨⟨Z958,Z5237,Z958,Z958⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z5845 u48 48),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u121 Z2954 121),Z6766,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4200 u93 93),Z7492,(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4356,Z7562,(R u65 Z25 65)⟩,⟨Z1076,Z5275,Z1076,Z1076⟩,⟨(R u57 Z2089 57),(R Z5990 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6806,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4947 u90 90),(R Z7748 u28 28),(R u71 Z321 71)⟩,⟨(R Z1364 u28 28),(R Z5413 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2308,(R Z6194 u28 28),Z2308,Z2308⟩,⟨Z3380,Z6901,Z3380,Z3380⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z5063 u20 20) u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1657 u128 128),(R Z5547 u93 93),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2560,Z6422,Z2560,Z2560⟩,⟨Z3661,(R Z7130 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u76 Z796 76),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1825,Z5685,Z1825,Z1825⟩,⟨(R Z2716 u84 84),Z6646,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3876,Z7311,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4488 u48 48),Z7601,(R u1 Z41 1)⟩,⟨Z1113,(R Z5317 u90 90),Z1113,Z1113⟩,⟨Z2151,Z6022,Z2151,Z2151⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6841 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4972 u48 48) u93 93),(R Z7767 u28 28),(R u1 Z389 1)⟩,⟨Z1391,Z5438,Z1391,Z1391⟩,⟨(R u62 Z2354 62),Z6244,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3505,Z6939,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z615 15),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u65 Z1704 65),(R Z5579 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2607 u118 118),Z6492,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3719,(R Z7178 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5181 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1848,(R Z5769 u48 48),Z1848,Z1848⟩,⟨(R u62 Z2781 62),Z6715,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨(R Z4094 u48 48),Z7367,(R Z4094 u48 48),(R Z4094 u48 48)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4906 u20 20) u84 84),(R Z7651 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5342 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2191,(R Z6062 u28 28),Z2191,Z2191⟩,⟨(R u126 Z3199 126),Z6859,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z447,(R Z4995 u48 48),Z7800,Z447⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5477 u107 107),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6294,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3566,(R Z7000 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R Z676 u30 30),(R (R (R Z5105 u20 20) u84 84) u93 93),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u102 Z1750 102),Z5615,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2646,(R Z6542 u28 28),Z2646,Z2646⟩,⟨Z3783,(R Z7250 u28 28),Z3783,Z3783⟩⟩,⟨⟨Z909,Z5216,Z909,Z909⟩,⟨(R (R Z1897 u5 5) u39 39),(R Z5809 u107 107),(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),Z6749,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩,⟨(R (R Z4160 u20 20) u84 84),(R Z7456 u104 104),(R (R Z4160 u20 20) u84 84),(R (R Z4160 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z247,Z4925,Z7728,Z247⟩,⟨(R u57 Z1239 57),(R Z5377 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z6132 u28 28),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3325,Z6885,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z512 15),(R Z5029 u48 48),Z7838,(R u15 Z512 15)⟩,⟨Z1614,(R Z5515 u93 93),Z1614,Z1614⟩,⟨Z2507,Z6356,Z2507,Z2507⟩,⟨Z3615,Z7059,Z3615,Z3615⟩⟩,⟨⟨Z702,(R (R Z5125 u20 20) u84 84),Z702,Z702⟩,⟨Z1792,Z5643,Z1792,Z1792⟩,⟨Z2666,(R Z6582 u104 104),Z2666,Z2666⟩,⟨Z3839,(R Z7283 u104 104),Z3839,Z3839⟩⟩,⟨⟨(R Z967 u84 84),Z5241,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R u102 Z1975 102) u118 118),Z5956,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u121 Z2958 121),Z6775,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4224,Z7513,Z4224,Z4224⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4396 u48 48) u93 93),Z7574,(R u65 Z29 65)⟩,⟨Z1083,Z5286,Z1083,Z1083⟩,⟨(R u121 Z2115 121),Z5998,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6811,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z328 71),Z4956,(R Z7752 u28 28),(R u71 Z328 71)⟩,⟨Z1372,(R Z5423 u93 93),Z1372,Z1372⟩,⟨(R Z2320 u61 61),Z6202,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3420,Z6920,Z3420,Z3420⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z5067 u20 20) u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u1 Z1666 1),(R (R Z5555 u93 93) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2573,Z6434,Z2573,Z2573⟩,⟨Z3689,Z7145,Z3689,Z3689⟩⟩,⟨⟨Z800,(R (R (R Z5161 u20 20) u84 84) u107 107),Z800,Z800⟩,⟨Z1829,(R Z5691 u48 48),Z1829,Z1829⟩,⟨Z2735,(R Z6656 u104 104),Z2735,Z2735⟩,⟨Z3880,Z7332,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4594 u48 48) u107 107),Z7612,(R u1 Z45 1)⟩,⟨(R Z1124 u118 118),(R Z5321 u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2160,Z6032,Z2160,Z2160⟩,⟨Z3107,(R Z6845 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z415 65),Z4979,Z7772,(R u65 Z415 65)⟩,⟨Z1427,(R Z5447 u48 48),Z1427,Z1427⟩,⟨(R u126 Z2377 126),(R Z6254 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3521,Z6950,Z3521,Z3521⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R (R (R Z5088 u20 20) u84 84) u93 93),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z1720,Z5590,Z1720,Z1720⟩,⟨Z2613,Z6508,Z2613,Z2613⟩,⟨Z3733,Z7195,Z3733,Z3733⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5194 u90 90) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1858,Z5779,Z1858,Z1858⟩,⟨(R (R (R Z2848 u23 23) u39 39) u56 56),Z6727,(R (R (R Z2848 u23 23) u39 39) u56 56),(R (R (R Z2848 u23 23) u39 39) u56 56)⟩,⟨(R (R (R Z4126 u20 20) u84 84) u90 90),(R Z7406 u104 104),(R (R (R Z4126 u20 20) u84 84) u90 90),(R (R (R Z4126 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R (R Z4911 u20 20) u84 84),Z7684,(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R Z5346 u90 90),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨Z2198,Z6078,Z2198,Z2198⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z6865,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨Z460,Z5000,(R Z7810 u104 104),Z460⟩,⟨(R u15 Z1559 15),(R Z5488 u48 48),(R u15 Z1559 15),(R u15 Z1559 15)⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),(R Z6312 u28 28),(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,⟨Z3572,Z7018,Z3572,Z3572⟩⟩,⟨⟨Z682,(R (R (R Z5109 u20 20) u84 84) u93 93),Z682,Z682⟩,⟨(R u102 Z1755 102),(R Z5621 u107 107),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2652,(R (R Z6550 u28 28) u104 104),Z2652,Z2652⟩,⟨Z3792,(R Z7255 u28 28),Z3792,Z3792⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5223 u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u102 Z1903 102),(R Z5819 u48 48),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u57 Z2945 57),(R Z6754 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4168 u20 20) u84 84),Z7464,(R (R Z4168 u20 20) u84 84),(R (R Z4168 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z4930 u48 48),(R (R Z7736 u28 28) u104 104),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u121 Z1276 121),(R (R Z5384 u90 90) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2280,(R Z6150 u104 104),Z2280,Z2280⟩,⟨Z3337,Z6889,Z3337,Z3337⟩⟩,⟨⟨(R u76 Z573 76),Z5034,(R Z7846 u104 104),(R u76 Z573 76)⟩,⟨Z1633,(R Z5522 u93 93),Z1633,Z1633⟩,⟨(R u57 Z2518 57),Z6370,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3627,Z7068,Z3627,Z3627⟩⟩,⟨⟨(R u15 (R u7 Z710 7) 15),(R (R (R Z5131 u20 20) u48 48) u84 84),(R u15 (R u7 Z710 7) 15),(R u15 (R u7 Z710 7) 15)⟩,⟨(R Z1813 u107 107),Z5664,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2680,Z6592,Z2680,Z2680⟩,⟨Z3858,Z7293,Z3858,Z3858⟩⟩,⟨⟨Z1032,Z5248,Z1032,Z1032⟩,⟨(R u71 Z2019 71),Z5966,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),Z6785,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4240,(R Z7524 u28 28),Z4240,Z4240⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z4288 u48 48) u90 90),Z7535,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1053,Z5256,Z1053,Z1053⟩,⟨(R (R (R (R Z2052 u8 8) u38 38) u39 39) u48 48),Z5976,(R (R (R (R Z2052 u8 8) u38 38) u39 39) u48 48),(R (R (R (R Z2052 u8 8) u38 38) u39 39) u48 48)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6790,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z290,(R (R Z4938 u90 90) u93 93),(R Z7741 u28 28),Z290⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5392 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2285,Z6174,Z2285,Z2285⟩,⟨Z3353,Z6894,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z578 76),Z5043,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1643,(R Z5528 u93 93),Z1643,Z1643⟩,⟨(R u121 Z2541 121),Z6390,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3641,Z7075,Z3641,Z3641⟩⟩,⟨⟨(R u15 (R u7 Z720 7) 15),(R (R (R Z5148 u20 20) u84 84) u107 107),(R u15 (R u7 Z720 7) 15),(R u15 (R u7 Z720 7) 15)⟩,⟨Z1818,(R (R Z5673 u48 48) u107 107),Z1818,Z1818⟩,⟨(R u120 Z2697 120),Z6622,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3863,Z7300,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4448,(R (R Z7592 u28 28) u104 104),(R u65 Z34 65)⟩,⟨(R Z1098 u30 30),(R Z5296 u48 48),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2131 u107 107),Z6008,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3034 57),Z6822,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4961,(R (R Z7760 u28 28) u104 104),(R u71 Z362 71)⟩,⟨Z1379,(R Z5429 u93 93),Z1379,Z1379⟩,⟨Z2339,Z6218,Z2339,Z2339⟩,⟨Z3488,(R Z6927 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u76 Z594 76),(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u65 Z1692 65),(R (R Z5566 u48 48) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2584,Z6452,Z2584,Z2584⟩,⟨Z3707,Z7156,Z3707,Z3707⟩⟩,⟨⟨(R Z808 u79 79),(R (R Z5170 u20 20) u84 84),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1834,(R (R Z5754 u48 48) u107 107),Z1834,Z1834⟩,⟨Z2761,(R Z6688 u104 104),Z2761,Z2761⟩,⟨Z3886,(R Z7355 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4636,Z7627,(R u65 Z66 65)⟩,⟨(R u71 Z1158 71),(R (R Z5330 u90 90) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2173,Z6044,Z2173,Z2173⟩,⟨(R Z3123 u128 128),Z6850,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4985,Z7780,(R u65 Z427 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5466 u48 48),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6268,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3545,Z6983,Z3545,Z3545⟩⟩,⟨⟨Z654,(R (R (R Z5095 u20 20) u48 48) u84 84),Z654,Z654⟩,⟨(R u102 Z1739 102),Z5596,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2632,Z6522,Z2632,Z2632⟩,⟨Z3756,Z7211,Z3756,Z3756⟩⟩,⟨⟨Z864,(R Z5202 u90 90),Z864,Z864⟩,⟨(R Z1866 u104 104),(R (R Z5796 u48 48) u107 107),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u120 Z2858 120),(R Z6738 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨(R (R Z4138 u20 20) u84 84),Z7427,(R (R Z4138 u20 20) u84 84),(R (R Z4138 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4916 u20 20) u84 84),Z7701,(R u76 Z182 76)⟩,⟨(R u120 Z1217 120),(R Z5355 u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2213,Z6102,Z2213,Z2213⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6875 u104 104),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z473,Z5019,(R Z7823 u104 104),Z473⟩,⟨Z1584,Z5495,Z1584,Z1584⟩,⟨Z2487,(R Z6330 u104 104),Z2487,Z2487⟩,⟨Z3591,Z7037,Z3591,Z3591⟩⟩,⟨⟨Z692,(R (R Z5117 u20 20) u84 84),Z692,Z692⟩,⟨Z1765,Z5628,Z1765,Z1765⟩,⟨Z2659,(R Z6562 u28 28),Z2659,Z2659⟩,⟨Z3818,Z7265,Z3818,Z3818⟩⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z5231 u93 93),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R u102 Z1957 102),(R Z5839 u48 48),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2951 121),Z6760,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4184 u20 20) u84 84),(R Z7481 u104 104),(R (R Z4184 u20 20) u84 84),(R (R Z4184 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4340,Z7548,(R u65 Z22 65)⟩,⟨(R Z1073 u93 93),Z5271,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R (R (R (R Z2056 u8 8) u38 38) u48 48) u56 56),Z5984,(R (R (R (R Z2056 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2056 u8 8) u38 38) u48 48) u56 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6799,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z294,(R (R Z4943 u90 90) u107 107),(R Z7745 u28 28),Z294⟩,⟨Z1355,(R (R Z5401 u48 48) u90 90),Z1355,Z1355⟩,⟨(R Z2289 u107 107),Z6188,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3372,Z6898,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z582 76),(R (R (R Z5059 u20 20) u84 84) u93 93),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1654 u128 128),(R (R Z5544 u48 48) u93 93),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 Z2548 121),(R Z6410 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3647,Z7088,Z3647,Z3647⟩⟩,⟨⟨Z758,(R (R Z5152 u20 20) u84 84),Z758,Z758⟩,⟨Z1822,(R Z5680 u48 48),Z1822,Z1822⟩,⟨(R u120 Z2704 120),Z6638,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3873,Z7308,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4478 u107 107),(R Z7596 u28 28),(R u1 Z38 1)⟩,⟨Z1105,(R (R Z5313 u90 90) u93 93),Z1105,Z1105⟩,⟨Z2143,Z6016,Z2143,Z2143⟩,⟨(R (R Z3069 u107 107) u127 127),Z6835,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4967 u93 93),(R Z7764 u28 28),(R u71 Z368 71)⟩,⟨Z1388,Z5435,Z1388,Z1388⟩,⟨Z2346,Z6234,Z2346,Z2346⟩,⟨Z3498,Z6934,Z3498,Z3498⟩⟩,⟨⟨(R u76 Z598 76),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u65 Z1700 65),(R Z5573 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2590,(R Z6474 u104 104),Z2590,Z2590⟩,⟨Z3715,Z7173,Z3715,Z3715⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5176 u20 20) u48 48) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1838,(R Z5759 u107 107),Z1838,Z1838⟩,⟨(R Z2770 u118 118),Z6708,(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z4064,(R Z7360 u28 28),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4696,(R (R Z7647 u28 28) u104 104),(R u65 Z70 65)⟩,⟨(R u71 Z1167 71),(R (R Z5334 u90 90) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2186,Z6054,Z2186,Z2186⟩,⟨(R u62 Z3191 62),Z6855,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z436,Z4992,Z7792,Z436⟩,⟨(R u126 Z1541 126),Z5471,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6284,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3551,(R (R Z6996 u28 28) u104 104),Z3551,Z3551⟩⟩,⟨⟨Z663,(R (R Z5100 u20 20) u84 84),Z663,Z663⟩,⟨(R u102 Z1744 102),Z5611,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2642,(R Z6534 u28 28),Z2642,Z2642⟩,⟨Z3778,(R Z7233 u104 104),Z3778,Z3778⟩⟩,⟨⟨(R Z887 u20 20),Z5212,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1871,(R Z5802 u107 107),Z1871,Z1871⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z6744,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨(R (R Z4150 u20 20) u84 84),(R (R Z7448 u28 28) u104 104),(R (R Z4150 u20 20) u84 84),(R (R Z4150 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4922,Z7714,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u120 Z1228 120),(R Z5374 u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2245,Z6118,Z2245,Z2245⟩,⟨Z3319,Z6880,Z3319,Z3319⟩⟩,⟨⟨Z484,(R Z5024 u107 107),Z7828,Z484⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z5512 u93 93) u107 107),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6348,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3596,Z7055,Z3596,Z3596⟩⟩,⟨⟨Z699,(R (R Z5121 u20 20) u84 84),Z699,Z699⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z5636 u48 48),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨Z2663,Z6574,Z2663,Z2663⟩,⟨Z3833,Z7275,Z3833,Z3833⟩⟩,⟨⟨Z961,(R Z5238 u107 107),Z961,Z961⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5848 u48 48),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u121 Z2955 121),(R Z6769 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4206,Z7503,Z4206,Z4206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4364,Z7563,(R u65 Z26 65)⟩,⟨Z1077,(R (R Z5278 u48 48) u107 107),Z1077,Z1077⟩,⟨(R u57 Z2095 57),(R Z5992 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3020 57),(R Z6808 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4950 u90 90),(R (R Z7749 u28 28) u104 104),(R u71 Z322 71)⟩,⟨(R Z1365 u28 28),(R Z5419 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2310,(R Z6196 u28 28),Z2310,Z2310⟩,⟨Z3413,(R Z6912 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1658 u128 128),(R Z5549 u93 93),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2564,Z6424,Z2564,Z2564⟩,⟨Z3663,(R (R Z7132 u28 28) u104 104),Z3663,Z3663⟩⟩,⟨⟨(R u76 Z797 76),(R (R (R (R Z5158 u20 20) u48 48) u84 84) u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1826,(R Z5687 u48 48),Z1826,Z1826⟩,⟨Z2719,Z6650,Z2719,Z2719⟩,⟨Z3877,Z7320,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4506,Z7605,(R u1 Z42 1)⟩,⟨Z1114,(R (R Z5318 u90 90) u107 107),Z1114,Z1114⟩,⟨Z2154,Z6024,Z2154,Z2154⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6842 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4973 u93 93),(R Z7768 u28 28),(R u1 Z392 1)⟩,⟨Z1392,Z5439,Z1392,Z1392⟩,⟨(R u62 Z2358 62),Z6245,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3506,(R Z6941 u104 104),Z3506,Z3506⟩⟩,⟨⟨Z632,(R (R (R Z5083 u20 20) u84 84) u90 90),Z632,Z632⟩,⟨Z1706,(R Z5582 u93 93),Z1706,Z1706⟩,⟨(R Z2608 u118 118),(R Z6494 u28 28),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3722,Z7179,Z3722,Z3722⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5185 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1852,(R Z5772 u48 48),Z1852,Z1852⟩,⟨(R u62 Z2790 62),Z6716,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨(R Z4096 u48 48),Z7394,(R Z4096 u48 48),(R Z4096 u48 48)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4907 u20 20) u84 84) u93 93),Z7656,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5343 u90 90) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2193,Z6068,Z2193,Z2193⟩,⟨(R u126 Z3205 126),Z6860,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z450,Z4996,Z7801,Z450⟩,⟨Z1553,(R Z5479 u107 107),Z1553,Z1553⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6298,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3568,Z7007,Z3568,Z3568⟩⟩,⟨⟨Z679,(R (R (R (R Z5106 u20 20) u84 84) u93 93) u107 107),Z679,Z679⟩,⟨(R u102 Z1751 102),(R Z5617 u107 107),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2647,(R Z6544 u28 28),Z2647,Z2647⟩,⟨Z3784,(R (R Z7252 u28 28) u104 104),Z3784,Z3784⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5218,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u102 Z1899 102),(R Z5812 u107 107),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z2939 57),Z6750,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R (R Z4162 u20 20) u48 48) u84 84),Z7457,(R (R (R Z4162 u20 20) u48 48) u84 84),(R (R (R Z4162 u20 20) u48 48) u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z4927,Z7729,(R (R Z268 u5 5) u8 8)⟩,⟨(R u57 Z1242 57),(R Z5380 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2267 u12 12) u48 48),Z6136,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3326,Z6886,Z3326,Z3326⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),Z5030,(R Z7843 u104 104),(R (R Z517 u3 3) u12 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5516 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),Z6358,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3616,Z7061,Z3616,Z3616⟩⟩,⟨⟨Z703,(R (R Z5128 u20 20) u84 84),Z703,Z703⟩,⟨Z1794,Z5645,Z1794,Z1794⟩,⟨Z2668,(R Z6584 u104 104),Z2668,Z2668⟩,⟨Z3840,(R Z7285 u104 104),Z3840,Z3840⟩⟩,⟨⟨(R Z968 u84 84),Z5242,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z5958,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u121 Z2959 121),Z6779,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4226 u48 48),Z7518,(R Z4226 u48 48),(R Z4226 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4404 u93 93),(R Z7588 u28 28),(R u65 Z30 65)⟩,⟨Z1086,Z5288,Z1086,Z1086⟩,⟨(R u121 Z2117 121),Z6000,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6812,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4957 u107 107),(R Z7753 u28 28),(R u71 Z329 71)⟩,⟨Z1373,(R (R Z5424 u48 48) u93 93),Z1373,Z1373⟩,⟨Z2325,Z6206,Z2325,Z2325⟩,⟨Z3422,Z6921,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z5068 u20 20) u84 84),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u1 Z1672 1),(R (R Z5557 u93 93) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2576,Z6440,Z2576,Z2576⟩,⟨Z3690,(R Z7147 u104 104),Z3690,Z3690⟩⟩,⟨⟨(R u76 Z801 76),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1830,Z5696,Z1830,Z1830⟩,⟨(R Z2740 u61 61),(R Z6674 u104 104),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3881,(R Z7333 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4596 u48 48) u107 107),(R Z7613 u104 104),(R u65 Z62 65)⟩,⟨(R Z1125 u118 118),(R Z5322 u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2161,Z6034,Z2161,Z2161⟩,⟨Z3117,(R Z6846 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u65 Z418 65),Z4981,Z7773,(R u65 Z418 65)⟩,⟨(R u76 Z1430 76),Z5449,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2380 126),(R Z6256 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3525,Z6955,Z3525,Z3525⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z5089 u20 20) u84 84),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1726,(R Z5591 u48 48),Z1726,Z1726⟩,⟨Z2619,Z6510,Z2619,Z2619⟩,⟨Z3735,(R Z7197 u104 104),Z3735,Z3735⟩⟩,⟨⟨(R u65 Z853 65),(R Z5195 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1859,Z5784,Z1859,Z1859⟩,⟨(R u120 Z2852 120),Z6731,(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨(R (R (R Z4128 u20 20) u84 84) u90 90),Z7407,(R (R (R Z4128 u20 20) u84 84) u90 90),(R (R (R Z4128 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z4912 u20 20) u84 84) u107 107),(R Z7688 u28 28),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56),(R Z5347 u90 90),(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56),(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56)⟩,⟨Z2202,(R Z6082 u104 104),Z2202,Z2202⟩,⟨(R u63 Z3231 63),Z6866,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z462 u12 12),(R Z5012 u107 107),Z7812,(R Z462 u12 12)⟩,⟨(R u63 Z1560 63),(R Z5489 u48 48),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6314,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3574,(R Z7027 u104 104),Z3574,Z3574⟩⟩,⟨⟨Z683,(R (R (R Z5110 u20 20) u84 84) u93 93),Z683,Z683⟩,⟨(R u102 Z1756 102),(R Z5623 u107 107),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2655,(R (R Z6552 u28 28) u104 104),Z2655,Z2655⟩,⟨Z3795,(R Z7256 u28 28),Z3795,Z3795⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5225 u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u102 Z1905 102),(R Z5821 u48 48),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u57 Z2946 57),Z6756,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4170 u20 20) u84 84),(R Z7469 u104 104),(R (R Z4170 u20 20) u84 84),(R (R Z4170 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u102 Z286 102),Z4931,(R Z7737 u28 28),(R u102 Z286 102)⟩,⟨(R u121 Z1277 121),(R (R Z5385 u90 90) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2281 76),Z6154,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3339,Z6890,Z3339,Z3339⟩⟩,⟨⟨(R u76 Z574 76),(R Z5036 u48 48),Z7849,(R u76 Z574 76)⟩,⟨Z1635,(R (R Z5523 u93 93) u107 107),Z1635,Z1635⟩,⟨(R u57 Z2521 57),Z6374,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3632,Z7069,Z3632,Z3632⟩⟩,⟨⟨(R u15 (R u7 Z713 7) 15),(R (R Z5132 u20 20) u84 84),(R u15 (R u7 Z713 7) 15),(R u15 (R u7 Z713 7) 15)⟩,⟨Z1814,(R Z5665 u48 48),Z1814,Z1814⟩,⟨(R (R Z2689 u20 20) u56 56),Z6600,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3859,Z7294,Z3859,Z3859⟩⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R Z5249 u107 107),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R u71 Z2021 71),Z5968,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2963 121),Z6786,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4248,(R (R Z7526 u28 28) u104 104),Z4248,Z4248⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35959 ok35959)
