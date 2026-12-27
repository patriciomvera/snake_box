import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s18471 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 139653278580836) (lf 548883) (lf 548883)) (node (lf 1564735) (lf 13154844740) (lf 1564735) (lf 1564735)) (lf 123710025195727) (lf 3195205)) (node (node (lf 10403111059) (lf 16443015204) (lf 10403111059) (lf 10403111059)) (lf 117111747289221) (lf 131407143526599) (lf 8264916049926136627228)) (node (node (lf 12819095703) (lf 1130525563669954602) (lf 12819095703) (lf 12819095703)) (lf 114912724033677) (lf 2007267) (lf 123156845821996)) (node (node (lf 8707709976289488486564) (lf 11811553288) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14832804037) (lf 140203773386943) (lf 116561118134336))) (node (node (node (lf 10000375941) (lf 138001997414408) (lf 10000375941) (lf 10000375941)) (node (lf 1581121) (lf 8781442902787499622436) (lf 1581121) (lf 1581121)) (lf 193520556818524) (lf 3375445)) (node (node (lf 116558702747780) (lf 16846028880) (lf 116558702747780) (lf 116558702747780)) (lf 15503777987) (lf 7047274569) (lf 123155772080156)) (node (node (lf 368677) (lf 1130534360165761072) (lf 368677) (lf 368677)) (lf 6375989319) (lf 2007253) (lf 8043735279319965663286)) (node (node (lf 4362477613) (lf 101166881308680) (lf 4362477613) (lf 4362477613)) (lf 1745097) (lf 3350935) (lf 8486529204579442917448))) (node (node (node (lf 112710479126669) (lf 1103486371706159116) (lf 112710479126669) (lf 112710479126669)) (node (lf 1597507) (lf 936853188446388286) (lf 1597507) (lf 1597507)) (lf 1876069) (lf 3457381)) (node (node (lf 120407060603027) (lf 1130512369127571492) (lf 120407060603027) (lf 120407060603027)) (lf 14027399367) (lf 1941613) (lf 8043735265026314502172)) (node (node (lf 15436529831) (lf 1130525565012131902) (lf 15436529831) (lf 15436529831)) (lf 101553310987325458780586000) (lf 2039929) (lf 119860189937736)) (node (node (lf 20669825044) (lf 12349177868) (lf 20669825044) (lf 20669825044)) (lf 9224371956933029675210) (lf 3408153) (lf 123158993305676))) (node (node (node (lf 1140957193) (lf 16845553686) (lf 1140957193) (lf 1140957193)) (node (lf 46734412161093) (lf 8781695123058330501190) (lf 46734412161093) (lf 46734412161093)) (lf 9003074085041039229092) (lf 3506553)) (node (node (lf 846763051944411276) (lf 1130512369261789222) (lf 846763051944411276) (lf 846763051944411276)) (lf 981897982156300482) (lf 13503584176538181550126) (lf 136349911810076)) (node (node (lf 1400994) (lf 1130525565549002822) (lf 1400994) (lf 1400994)) (lf 1745107) (lf 2105589) (lf 126458467762266)) (node (node (lf 7010591510958326464662) (lf 8560036929110215540756) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15101305051) (lf 3391797) (lf 136353669906516)))) (node (node (node (node (lf 1597573) (lf 134700106678280) (lf 1597573) (lf 1597573)) (node (lf 11732417495893667069982) (lf 15570763880) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 17114603743) (lf 3227975)) (node (node (lf 7748434236364146507923) (lf 16845717546) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7822338331541218279556) (lf 9076870068535266394310) (lf 9371720694350722990108)) (node (node (lf 11208532131) (lf 1103486374122078256) (lf 11208532131) (lf 11208532131)) (lf 8707800064226900869260) (lf 2023651) (lf 139649520484396)) (node (node (lf 8707709976289488437388) (lf 15570108424) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1827027) (lf 9445881521099197104318) (lf 125357211287616))) (node (node (node (lf 13221666949) (lf 134705744510984) (lf 13221666949) (lf 13221666949)) (node (lf 106115691421873) (lf 828759099599880230) (lf 106115691421873) (lf 106115691421873)) (lf 15101305041) (lf 3539285)) (node (node (lf 12282224791) (lf 16443621486) (lf 12282224791) (lf 12282224791)) (lf 44535120453701) (lf 8121032777) (lf 136349911810076)) (node (node (lf 125905692565637) (lf 138002266783818) (lf 125905692565637) (lf 125905692565637)) (lf 14027448519) (lf 8121147447) (lf 9150593966940080570422)) (node (node (lf 12886352044) (lf 107764488110088) (lf 12886352044) (lf 12886352044)) (lf 2040009) (lf 3195149) (lf 136352864600136))) (node (node (node (lf 112711552966797) (lf 1130517865075179532) (lf 112711552966797) (lf 112711552966797)) (node (lf 5033746499) (lf 936857586492899398) (lf 5033746499) (lf 5033746499)) (lf 13134568224772871192612) (lf 3391851)) (node (node (lf 119857371906203) (lf 1130525563267301412) (lf 119857371906203) (lf 119857371906203)) (lf 15638012101) (lf 7315693645) (lf 9371900838335818137628)) (node (node (lf 3288653833) (lf 1130512371275055172) (lf 3288653833) (lf 3288653833)) (lf 123709085573325) (lf 25233924200) (lf 139651399532616)) (node (node (lf 11437512784544503578646) (lf 8560081960708442816524) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 9224371956382669815962) (lf 3277083) (lf 126457528238156))) (node (node (node (lf 5435957257) (lf 1103489670912180246) (lf 5435957257) (lf 5435957257)) (lf 97926090784102505085681668) (lf 1892455) (lf 3375485)) (node (node (lf 8117414155484147122316) (lf 1130525563401519142) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 119860593516738) (lf 16040902862) (lf 1409068)) (node (node (lf 24741897609229) (lf 1130517869235929162) (lf 24741897609229) (lf 24741897609229)) (lf 1794259) (lf 2007277) (lf 1835104)) (node (node (lf 9076653869361651826838) (lf 1044936278552674324) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15101305045) (lf 3522869) (lf 9371954915616207143002)))) (node (node (node (node (lf 106663500726404) (lf 134701314785288) (lf 106663500726404) (lf 106663500726404)) (node (lf 106115691372703) (lf 127557308317776) (lf 106115691372703) (lf 106115691372703)) (lf 14967070927) (lf 3162443)) (node (node (lf 5704491029) (lf 16443228222) (lf 5704491029) (lf 5704491029)) (lf 8412670172896167501956) (lf 9076870068535266164902) (lf 8043600157037493141532)) (node (node (lf 11476983971) (lf 1103490772168654896) (lf 11476983971) (lf 11476983971)) (lf 1695823) (lf 2056403) (lf 1490998)) (node (node (lf 7449485359) (lf 1044925280483049480) (lf 7449485359) (lf 7449485359)) (lf 2023647) (lf 17249018049) (lf 8043735289215570313288))) (node (node (node (lf 598025) (lf 16845471756) (lf 598025) (lf 598025)) (node (lf 106115557171377) (lf 8781695105466144456742) (lf 106115557171377) (lf 106115557171377)) (lf 827491) (lf 3277151)) (node (node (lf 18790645768) (lf 1130496975964553252) (lf 18790645768) (lf 18790645768)) (lf 44535120453641) (lf 136355080093924) (lf 105563585773596)) (node (node (lf 1026915284114751620) (lf 134705745166440) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 14966972619) (lf 17114800375) (lf 9371981917422762115126)) (node (node (lf 450611) (lf 891820483057057800) (lf 450611) (lf 450611)) (lf 51133398278219) (lf 3211535) (lf 8412670172889455689804))) (node (node (node (lf 918828892453732493) (lf 1103464382010146836) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 14161584323) (lf 1044957171689521246) (lf 14161584323) (lf 14161584323)) (lf 128108474425509) (lf 3482023)) (node (node (lf 15944730714125) (lf 1130496976098770982) (lf 15944730714125) (lf 15944730714125)) (lf 50032947060803) (lf 15906676909) (lf 9371927859933582409756)) (node (node (lf 7046832165) (lf 1103503967650562116) (lf 7046832165) (lf 7046832165)) (lf 8265082710607389065360) (lf 2089211) (lf 1671244)) (node (node (lf 105015777091735) (lf 96766955749396) (lf 105015777091735) (lf 105015777091735)) (lf 6241869901) (lf 3522845) (lf 119860995244116))) (node (node (node (lf 14027202705) (lf 1103509462121775126) (lf 14027202705) (lf 14027202705)) (lf 117111747289283) (lf 61029808136231) (lf 3473789)) (node (node (lf 4228112411) (lf 1103478677137915946) (lf 4228112411) (lf 4228112411)) (lf 51132727140421) (lf 974947) (lf 8043699245025388494892)) (node (node (lf 95119232770189) (lf 1103512764549021776) (lf 95119232770189) (lf 95119232770189)) (lf 14698569875) (lf 1941693) (lf 136354743648356)) (node (node (lf 136352328261814) (lf 127553416003606) (lf 136352328261814) (lf 136352328261814)) (lf 14832803997) (lf 3309887) (lf 139652607492186)))) (node (node (node (node (lf 4630585349) (lf 16845832200) (lf 4630585349) (lf 4630585349)) (node (lf 105565935550622) (lf 8781397866791225835556) (lf 105565935550622) (lf 105565935550622)) (lf 17114587295) (lf 3211601)) (node (node (lf 117108525670533) (lf 16443293766) (lf 117108525670533) (lf 117108525670533)) (lf 1468229558448218178) (lf 57731273498697) (lf 109961632350236)) (node (node (lf 15235113123) (lf 1103496269726875696) (lf 15235113123) (lf 15235113123)) (lf 7449747535) (lf 1728691) (lf 9371846809433940754486)) (node (node (lf 4228243495) (lf 936839987327189000) (lf 4228243495) (lf 4228243495)) (lf 2023575) (lf 3252619) (lf 119860189937736))) (node (node (node (lf 9887797112474236461060) (lf 1130496974353940492) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1153027620231151800) (lf 1044936280431722544) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15369789603) (lf 3490145)) (node (node (lf 1270031589472165906) (lf 138001058660388) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 57729259970569) (lf 7449976875) (lf 8043699236229295472668)) (node (node (lf 127005875298467) (lf 1130512370872401982) (lf 127005875298467) (lf 127005875298467)) (lf 16040845519) (lf 17114783927) (lf 123158187999296)) (node (node (lf 100067571941522) (lf 1044943972181000200) (lf 100067571941522) (lf 100067571941522)) (lf 122610379350171) (lf 3326223) (lf 8265123241897275113548))) (node (node (node (lf 1695889) (lf 138001058529300) (lf 1695889) (lf 1695889)) (node (lf 15235342531) (lf 8560226106682844512324) (lf 15235342531) (lf 15235342531)) (lf 130307766132901) (lf 3408249)) (node (node (lf 86322065875085) (lf 1130507971215212582) (lf 86322065875085) (lf 86322065875085)) (lf 12175256455500821782594) (lf 8523735143) (lf 125354795368476)) (node (node (lf 1342097980676988962) (lf 1130534361507938372) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 1008921229187940496) (lf 2105595) (lf 1736788)) (node (node (lf 105015642841239) (lf 127553281785876) (lf 105015642841239) (lf 105015642841239)) (lf 6510321693) (lf 3195179) (lf 125358553464916))) (node (node (node (lf 10134659219) (lf 1130496975293464602) (lf 10134659219) (lf 10134659219)) (lf 125908377215173) (lf 131407277777095) (lf 3383707)) (node (node (lf 6375858207) (lf 1130511270018580522) (lf 6375858207) (lf 6375858207)) (lf 114912724082885) (lf 811059) (lf 8412670155297269645356)) (node (node (lf 130304007577741) (lf 9932275720) (lf 130304007577741) (lf 130304007577741)) (lf 1531274456545656852) (lf 1720444884563640414) (lf 2080894)) (node (node (lf 12953559213) (lf 114359544709146) (lf 12953559213) (lf 12953559213)) (lf 69825498701855) (lf 3506497) (lf 126458870415456))))) (node (node (node (node (node (lf 1161964990027153412) (lf 136354877866086) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 69823350956087) (lf 13289062470) (lf 69823350956087) (lf 69823350956087)) (lf 140202833862875) (lf 3227973)) (node (node (lf 12013723795) (lf 16845668388) (lf 12013723795) (lf 12013723795)) (lf 125907840311429) (lf 127008828350631) (lf 8412490002516081475612)) (node (node (lf 14966579351) (lf 1130534359763107882) (lf 14966579351) (lf 14966579351)) (lf 130306155323533) (lf 2007251) (lf 125355869110316)) (node (node (lf 8707655931444491223180) (lf 1507336) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14832803989) (lf 9445881521099734106334) (lf 119859653066816))) (node (node (node (lf 11074117765) (lf 138002265882632) (lf 11074117765) (lf 11074117765)) (node (lf 21475369022) (lf 1044936279626416164) (lf 21475369022) (lf 21475369022)) (lf 193520556818512) (lf 3391829)) (node (node (lf 1237015) (lf 16443490398) (lf 1237015) (lf 1237015)) (lf 15503843527) (lf 66527500738633) (lf 125354795368476)) (node (node (lf 827429) (lf 134702926594110) (lf 827429) (lf 827429)) (lf 7449731143) (lf 2023543) (lf 116560447045686)) (node (node (lf 11215908654132681342992) (lf 1044931877552914440) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 2040021) (lf 3449251) (lf 125357748158536))) (node (node (node (lf 112711552868493) (lf 1130507969470382092) (lf 112711552868493) (lf 112711552868493)) (node (lf 4765294659) (lf 891820490707484740) (lf 4765294659) (lf 4765294659)) (lf 57731139018789) (lf 3506533)) (node (node (lf 120407194820755) (lf 1103492970386636836) (lf 120407194820755) (lf 120407194820755)) (lf 128107132035271) (lf 893029) (lf 8265096193911231774748)) (node (node (lf 3288653861) (lf 1103509464806129726) (lf 3288653861) (lf 3288653861)) (lf 12396576851988690042896) (lf 206716307161192) (lf 123158724870216)) (node (node (lf 1499191) (lf 114358605185036) (lf 1499191) (lf 1499191)) (lf 9224371956933029675162) (lf 3490073) (lf 9371954907919625748556))) (node (node (node (lf 3288473613) (lf 1103472078725873686) (lf 3288473613) (lf 3288473613)) (lf 55530505183301) (lf 9003056068993060733092) (lf 3539321)) (node (node (lf 990878240020267148) (lf 1130514568285077542) (lf 990878240020267148) (lf 990878240020267148)) (lf 113263389532354) (lf 140203773452495) (lf 8412535047308448284716)) (node (node (lf 1417261) (lf 1103509465343000646) (lf 1417261) (lf 1417261)) (lf 14698586323) (lf 2105581) (lf 1785946)) (node (node (lf 9076653869361651925158) (lf 828759098391920660) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14832853205) (lf 3424565) (lf 139652204838996)))) (node (node (node (node (lf 1335443) (lf 2007048) (lf 1335443) (lf 1335443)) (node (lf 11732696719620923834398) (lf 127556503011396) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 15101321375) (lf 3260743)) (node (node (lf 1220629) (lf 16845766704) (lf 1220629) (lf 1220629)) (lf 8412634141899923931268) (lf 9076870068535266394278) (lf 100066027552796)) (node (node (lf 11476967587) (lf 1130507971886301232) (lf 11476967587) (lf 11476967587)) (lf 8707854109071898132620) (lf 2023635) (lf 105565330604086)) (node (node (lf 3288719403) (lf 747687700647411720) (lf 3288719403) (lf 3288719403)) (lf 1728711) (lf 17249067257) (lf 136352327729216))) (node (node (node (lf 13221798021) (lf 138004279394312) (lf 13221798021) (lf 13221798021)) (node (lf 106115691389105) (lf 8560081975002093977638) (lf 106115691389105) (lf 106115691389105)) (lf 17248821457) (lf 3359067)) (node (node (lf 100066162565266) (lf 16846274670) (lf 100066162565266) (lf 100066162565266)) (lf 57729259987013) (lf 136904835916005) (lf 139648446742556)) (node (node (lf 94569074278532) (lf 134704134553680) (lf 94569074278532) (lf 94569074278532)) (lf 14966989007) (lf 8523800679) (lf 125356540198966)) (node (node (lf 11879678096) (lf 108863999754248) (lf 11879678096) (lf 11879678096)) (lf 16711950549) (lf 3244301) (lf 139651399532616))) (node (node (node (lf 774704907479523460) (lf 1103509461450686476) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 5570617411) (lf 1044943977549987910) (lf 5570617411) (lf 5570617411)) (lf 13134568226422339960868) (lf 3457387)) (node (node (lf 119857237680274) (lf 1103509463061299236) (lf 119857237680274) (lf 119857237680274)) (lf 15638077641) (lf 7315693613) (lf 8265123215508996046876)) (node (node (lf 7046832167) (lf 1103492972534120516) (lf 7046832167) (lf 7046832167)) (lf 123709085573321) (lf 141303956300009) (lf 119860458373196)) (node (node (lf 105015777091763) (lf 1044936278015803404) (lf 105015777091763) (lf 105015777091763)) (lf 1810525) (lf 3391773) (lf 136353133035596))) (node (node (node (lf 5436219409) (lf 1103490770423824406) (lf 5436219409) (lf 5436219409)) (lf 97926681079912863791333380) (lf 61029942616135) (lf 3391869)) (node (node (lf 990895282651824268) (lf 1103509463195516966) (lf 990895282651824268) (lf 990895282651824268)) (lf 1679437) (lf 17047609550) (lf 139649520484396)) (node (node (lf 26941055082509) (lf 1130525565817438282) (lf 26941055082509) (lf 26941055082509)) (lf 1728707) (lf 2007261) (lf 136354475212896)) (node (node (lf 9076653868811560468630) (lf 8560226080294565445652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101305037) (lf 3359031) (lf 126458467762266)))) (node (node (node (node (lf 1089541) (lf 134701583253512) (lf 1089541) (lf 1089541)) (node (lf 140200686117047) (lf 6494001601647080685604) (lf 140200686117047) (lf 140200686117047)) (lf 17114587355) (lf 3195211)) (node (node (lf 696341) (lf 16845881406) (lf 696341) (lf 696341)) (lf 1630279) (lf 9076870067985174806694) (lf 8264961085922410414108)) (node (node (lf 12013854883) (lf 1130512369932877872) (lf 12013854883) (lf 12013854883)) (lf 5436465227) (lf 2056371) (lf 136351656640566)) (node (node (lf 3154468903) (lf 1071946878649925640) (lf 3154468903) (lf 3154468903)) (lf 1826967) (lf 17248821441) (lf 116561655005256))) (node (node (node (lf 1155085) (lf 1130493675819008012) (lf 1155085) (lf 1155085)) (node (lf 141300197695665) (lf 8560081977201117233194) (lf 141300197695665) (lf 141300197695665)) (lf 843875) (lf 3318163)) (node (node (lf 1269787) (lf 1103478676735262756) (lf 1269787) (lf 1269787)) (lf 57729259986953) (lf 1117020816129425608) (lf 9150449837458353291292)) (node (node (lf 125355869642884) (lf 134706147819630) (lf 125355869642884) (lf 125355869642884)) (lf 16040714443) (lf 16712130791) (lf 139650191573046)) (node (node (lf 417811) (lf 936856480001851400) (lf 417811) (lf 417811)) (lf 52232909840411) (lf 3244303) (lf 116561923440716))) (node (node (node (lf 918828892453707908) (lf 16845537300) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15235326147) (lf 7674737355146901635140) (lf 15235326147) (lf 15235326147)) (lf 130307497681093) (lf 3391859)) (node (node (lf 1279072873654468628) (lf 1103478676869480486) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 6107537483) (lf 15906480301) (lf 123155772080156)) (node (node (lf 7046733833) (lf 1130525565414785092) (lf 7046733833) (lf 7046733833)) (lf 941365585509941392) (lf 2056411) (lf 139651667968076)) (node (node (lf 135802505339063) (lf 12349243412) (lf 135802505339063) (lf 135802505339063)) (lf 6241869853) (lf 3227943) (lf 9150566961834990714964))) (node (node (node (lf 1204243) (lf 16845586458) (lf 1204243) (lf 1204243)) (lf 125907840311491) (lf 108203214782563847118798886) (lf 3506557)) (node (node (lf 6375596059) (lf 1130500274902138922) (lf 6375596059) (lf 6375596059)) (lf 44535388872717) (lf 974931) (lf 112161729380396)) (node (node (lf 103915728511141) (lf 1130534362313244752) (lf 103915728511141) (lf 103915728511141)) (lf 1531274456545771588) (lf 1810621) (lf 1884262)) (node (node (lf 16644513974) (lf 1044936278686892054) (lf 16644513974) (lf 16644513974)) (lf 14832738461) (lf 3350935) (lf 125359358771296)))) (node (node (node (node (lf 2483134469) (lf 134703328296968) (lf 2483134469) (lf 2483134469)) (node (lf 139650863194294) (lf 8560054952304818077732) (lf 139650863194294) (lf 139650863194294)) (lf 9371954918371161129118) (lf 3244369)) (node (node (lf 85771907383428) (lf 16845946950) (lf 85771907383428) (lf 85771907383428)) (lf 1468229558850879559) (lf 7047274597) (lf 112160655638556)) (node (node (lf 8338730055520019054755) (lf 1130517867491098672) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 5302214727) (lf 9224480056518695862450) (lf 8043699250522946633782)) (node (node (lf 7449468967) (lf 1044926379994693640) (lf 7449468967) (lf 7449468967)) (lf 14966907031) (lf 3260675) (lf 9150566955237920948296))) (node (node (node (lf 9887797121270329483268) (lf 1103478675124649996) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1153027620231151792) (lf 8781695110963702595632) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 15504007363) (lf 3514795)) (node (node (lf 1270064574955225115) (lf 1103486373316771876) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 57729796874249) (lf 7449698347) (lf 8265060165114212745244)) (node (node (lf 12215181474) (lf 1130514569895690302) (lf 12215181474) (lf 12215181474)) (lf 8781650092566125297862) (lf 2023655) (lf 1572928)) (node (node (lf 20669939748) (lf 1044946171204288520) (lf 20669939748) (lf 20669939748)) (lf 122610245066907) (lf 3162391) (lf 8412697194487219961932))) (node (node (node (lf 1695903) (lf 1103509461987557396) (lf 1695903) (lf 1695903)) (node (lf 15235375299) (lf 8781695121958818873412) (lf 15235375299) (lf 15235375299)) (lf 128108474179749) (lf 3424633)) (node (node (lf 103914386186389) (lf 1103489671985922086) (lf 103914386186389) (lf 103914386186389)) (lf 120410416455883) (lf 7449927759) (lf 9371972895929856196636)) (node (node (lf 11544125602) (lf 1130514570432561222) (lf 11544125602) (lf 11544125602)) (lf 1728595) (lf 2056429) (lf 136353669906516)) (node (node (lf 100617327796375) (lf 6125057704176870785044) (lf 100617327796375) (lf 100617327796375)) (lf 6241820749) (lf 3309867) (lf 9150611997831264501844))) (node (node (node (lf 10403094675) (lf 1130511268944838682) (lf 10403094675) (lf 10403094675)) (lf 117111478853765) (lf 131407277777063) (lf 7527046286976412385308)) (node (node (lf 10671579287) (lf 1130512369530224682) (lf 10671579287) (lf 10671579287)) (lf 114912724082829) (lf 679987) (lf 116559775957036)) (node (node (lf 103915460010125) (lf 738671705165299720) (lf 103915460010125) (lf 103915460010125)) (lf 14295916741) (lf 1720444884563640382) (lf 139654620758136)) (node (node (lf 12953559197) (lf 1044936278955327514) (lf 12953559197) (lf 12953559197)) (lf 69825364451407) (lf 3522881) (lf 136354475212896))))) (node (node (node (node (node (lf 1204357) (lf 139654620758136) (lf 1204357) (lf 1204357)) (node (lf 69823350956079) (lf 13557497930) (lf 69823350956079) (lf 69823350956079)) (lf 123710025195679) (lf 3162439)) (node (node (lf 12013756563) (lf 16443031590) (lf 12013756563) (lf 12013756563)) (lf 125908377182341) (lf 131407143297191) (lf 8486276978811053899804)) (node (node (lf 1335331) (lf 134702523875376) (lf 1335331) (lf 1335331)) (lf 8707854109071898132676) (lf 2007219) (lf 9150611975841031946284)) (node (node (lf 8707709976289488486540) (lf 13288128520) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14295802005) (lf 9445881521099734106302) (lf 123158187999296))) (node (node (node (lf 13221601413) (lf 134704133701640) (lf 13221601413) (lf 13221601413)) (node (lf 21475369008) (lf 8560226089090658467876) (lf 21475369008) (lf 21475369008)) (lf 193520556802128) (lf 3424597)) (node (node (lf 1252030385236402194) (lf 16846143582) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 1035941177416278210) (lf 8121032805) (lf 126454307012636)) (node (node (lf 6778363941) (lf 134703329247300) (lf 6778363941) (lf 6778363941)) (lf 7449862223) (lf 8523817079) (lf 8265123229802647207990)) (node (node (lf 106114751766673) (lf 1071953475719790600) (lf 106114751766673) (lf 106114751766673)) (lf 1843401) (lf 3514795) (lf 9150611991234194735176))) (node (node (node (lf 95118293049477) (lf 1103490769752735756) (lf 95118293049477) (lf 95118293049477)) (node (lf 5033730115) (lf 936856486981271620) (lf 5033730115) (lf 5033730115)) (lf 13134568226422340206660) (lf 3539301)) (node (node (lf 86871888846994) (lf 1130514568150859812) (lf 86871888846994) (lf 86871888846994)) (lf 15638012103) (lf 893005) (lf 8412670146501176623132)) (node (node (lf 2617548809) (lf 1130534361105285182) (lf 2617548809) (lf 2617548809)) (lf 12396644407632502292496) (lf 206716307161192) (lf 1638472)) (node (node (lf 34638307581975) (lf 8560027917512914272268) (lf 34638307581975) (lf 34638307581975)) (lf 9224371956933029609626) (lf 3522841) (lf 125358016593996))) (node (node (node (lf 5435957261) (lf 1130496975025029142) (lf 5435957261) (lf 5435957261)) (lf 55531042054213) (lf 9003074083391570215076) (lf 3187075)) (node (node (lf 990895282651873428) (lf 1103496269055787046) (lf 990895282651873428) (lf 990895282651873428)) (lf 119860593524939) (lf 139654017630414) (lf 100067101294636)) (node (node (lf 26941055131685) (lf 1103512763877933126) (lf 26941055131685) (lf 26941055131685)) (lf 14295916739) (lf 2105565) (lf 136354072559706)) (node (node (lf 9076653869361651925142) (lf 8560081965106489327636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14832853197) (lf 3473717) (lf 123159932829786)))) (node (node (node (node (lf 1597587) (lf 2056200) (lf 1597587) (lf 1597587)) (node (lf 96114251527134608588390430) (lf 114362497499206) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 140202833862863) (lf 3293511)) (node (node (lf 1946329107) (lf 2007224) (lf 1946329107) (lf 1946329107)) (lf 8412670170696942895236) (lf 8781695141208057757862) (lf 7527091322972686172188)) (node (node (lf 12013838499) (lf 1103489672657010736) (lf 12013838499) (lf 12013838499)) (lf 8707854107422429315212) (lf 2023603) (lf 116560447045686)) (node (node (lf 3288719399) (lf 792723697592205320) (lf 3288719399) (lf 3288719399)) (lf 1728663) (lf 17249067233) (lf 112163608428616))) (node (node (node (lf 139273) (lf 134706147213320) (lf 139273) (lf 139273)) (node (lf 141300197744825) (lf 1044936279760633894) (lf 141300197744825) (lf 141300197744825)) (lf 1153045214564942032) (lf 3391835)) (node (node (lf 1543675913) (lf 1103473179177041956) (lf 1543675913) (lf 1543675913)) (lf 40136939708425) (lf 128108608659657) (lf 7822284264148849655836)) (node (node (lf 125355869642914) (lf 138002669437008) (lf 125355869642914) (lf 125355869642914)) (lf 16040730831) (lf 8523800631) (lf 9371972910223507357750)) (node (node (lf 12886352016) (lf 114361557975048) (lf 12886352016) (lf 12886352016)) (lf 136354475966664) (lf 3326221) (lf 8043735291414593568844))) (node (node (node (lf 918820095555379332) (lf 1103512759985618956) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 13356277955) (lf 1044946176573243466) (lf 13356277955) (lf 13356277955)) (lf 130307766132963) (lf 3285391)) (node (node (lf 119857371898002) (lf 1103512761596231716) (lf 119857371898002) (lf 119857371898002)) (lf 1044949476249747652) (lf 7315497005) (lf 119857237147676)) (node (node (lf 7046750217) (lf 1103496271069052996) (lf 7046750217) (lf 7046750217)) (lf 123709085556881) (lf 17249018041) (lf 123158993305676)) (node (node (lf 101717107957911) (lf 828744804740546580) (lf 101717107957911) (lf 101717107957911)) (lf 6510321755) (lf 3473693) (lf 8265123246295321624660))) (node (node (node (lf 11879456909) (lf 1130512368188047382) (lf 11879456909) (lf 11879456909)) (lf 117111478853827) (lf 61029942616103) (lf 3416479)) (node (node (lf 1302559) (lf 1103512761730449446) (lf 1302559) (lf 1302559)) (lf 44535388921869) (lf 139654017630414) (lf 109962706092076)) (node (node (lf 97318390292645) (lf 1130534361910591562) (lf 97318390292645) (lf 97318390292645)) (lf 1728659) (lf 2007229) (lf 139653010145376)) (node (node (lf 136902151184567) (lf 96767089967126) (lf 136902151184567) (lf 136902151184567)) (lf 15101304989) (lf 3244351) (lf 9371981937213971415130)))) (node (node (node (node (lf 872488965) (lf 134701985955848) (lf 872488965) (lf 872488965)) (node (lf 140200686117023) (lf 828753601907441700) (lf 140200686117023) (lf 140200686117023)) (lf 14967070879) (lf 3457357)) (node (node (lf 5704491029) (lf 16443277380) (lf 5704491029) (lf 5704491029)) (lf 1468216364308684866) (lf 1908841) (lf 100066027552796)) (node (node (lf 15235080355) (lf 1103492971191943216) (lf 15235080355) (lf 15235080355)) (lf 5436465223) (lf 1859795) (lf 139650191573046)) (node (node (lf 4228243499) (lf 792724797103849480) (lf 4228243499) (lf 4228243499)) (lf 2023623) (lf 1157564758855778496) (lf 9150539933640156676168))) (node (node (node (lf 42334217805837) (lf 1103473177566429196) (lf 42334217805837) (lf 42334217805837)) (node (lf 869299194305118384) (lf 8560172049193664806954) (lf 869299194305118384) (lf 869299194305118384)) (lf 15504023779) (lf 3408225)) (node (node (lf 50029859676187) (lf 1130500274499485732) (lf 50029859676187) (lf 50029859676187)) (lf 57729796874309) (lf 136355080093896) (lf 9371846795140289593372)) (node (node (lf 6912663591) (lf 1103489673596534846) (lf 6912663591) (lf 6912663591)) (lf 14966972615) (lf 17114783975) (lf 109964048269376)) (node (node (lf 12282388643) (lf 1044942872669356040) (lf 12282388643) (lf 12282388643)) (lf 12765570287955625001034) (lf 3260687) (lf 9150539935839179931724))) (node (node (node (lf 1216014783430770704) (lf 1103478675661520916) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 13624729795) (lf 8560181070686570725444) (lf 13624729795) (lf 13624729795)) (lf 125909316706469) (lf 3252619)) (node (node (lf 10478164980977407000588) (lf 1130500274633703462) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 6107553867) (lf 130307430383788) (lf 9150593952646429409308)) (node (node (lf 7046832137) (lf 1103509465208782916) (lf 7046832137) (lf 7046832137)) (lf 1008921229322190992) (lf 893021) (lf 119860995244116)) (node (node (lf 101717107859607) (lf 104463537258516) (lf 101717107859607) (lf 101717107859607)) (lf 6510321749) (lf 3260711) (lf 123159530176596))) (node (node (node (lf 5570207763) (lf 1130493676758532122) (lf 5570207763) (lf 5570207763)) (lf 125908377182403) (lf 128108608643271) (lf 3539325)) (node (node (lf 4228112407) (lf 138001058709546) (lf 4228112407) (lf 4228112407)) (lf 59928820162573) (lf 974899) (lf 9371864818334892130348)) (node (node (lf 97318390243469) (lf 1130534363252768862) (lf 97318390243469) (lf 97318390243469)) (lf 1531274456545771540) (lf 9445858999802391134396) (lf 139653412798566)) (node (node (lf 136352328261814) (lf 8560226081394077073430) (lf 136352328261814) (lf 136352328261814)) (lf 1826911) (lf 3408193) (lf 9150612004428334268512)))) (node (node (node (node (lf 4630618117) (lf 138001863180296) (lf 4630618117) (lf 4630618117)) (node (lf 139650863194270) (lf 828759099465662500) (lf 139650863194270) (lf 139650863194270)) (lf 1843297) (lf 3342673)) (node (node (lf 116558702747794) (lf 16845979722) (lf 116558702747794) (lf 116558702747794)) (lf 1468229558850871362) (lf 66527500755017) (lf 116558702215196)) (node (node (lf 1351717) (lf 1103509463866605616) (lf 1351717) (lf 1351717)) (lf 6375989323) (lf 2040053) (lf 8265060179407863906358)) (node (node (lf 7449600047) (lf 1071947978161569800) (lf 7449600047) (lf 7449600047)) (lf 1108007568218308758) (lf 3293443) (lf 123158724870216))) (node (node (node (lf 86321394720901) (lf 1130500272888872972) (lf 86321394720901) (lf 86321394720901)) (node (lf 1153027620231119024) (lf 882809992917844030) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 15504007331) (lf 3539297)) (node (node (lf 1270064574955216914) (lf 1103489671851704356) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 114912455614661) (lf 1630363545496207434) (lf 112160655638556)) (node (node (lf 15436406946) (lf 1103496270666399806) (lf 15436406946) (lf 15436406946)) (lf 1712209) (lf 16577781943) (lf 136352327729216)) (node (node (lf 20669939732) (lf 1044949469739221000) (lf 20669939732) (lf 20669939732)) (lf 122610245001371) (lf 3227927) (lf 119860458373196))) (node (node (node (lf 13825720464) (lf 1130531059751780372) (lf 13825720464) (lf 13825720464)) (node (lf 8338874188302428700867) (lf 8560199086184591867974) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 130307497435301) (lf 3449251)) (node (node (lf 121506572230797) (lf 1130511269750145062) (lf 121506572230797) (lf 121506572230797)) (lf 120410282221763) (lf 8523735119) (lf 126454307012636)) (node (node (lf 1409195) (lf 1103496271203270726) (lf 1409195) (lf 1409195)) (lf 6107603027) (lf 2056413) (lf 139652204838996)) (node (node (lf 105015642742935) (lf 7231862348601457147924) (lf 105015642742935) (lf 105015642742935)) (lf 6241820701) (lf 3244337) (lf 126458065109076))) (node (node (node (lf 12013707411) (lf 1130512368456482842) (lf 12013707411) (lf 12013707411)) (lf 125907571875973) (lf 135805324288199) (lf 7822194192156302082076)) (node (node (lf 12819095707) (lf 1130514568553513002) (lf 12819095707) (lf 12819095707)) (lf 112713566560397) (lf 1666396739890462770) (lf 119858310889516)) (node (node (lf 130303739076749) (lf 747678904554258440) (lf 130303739076749) (lf 130303739076749)) (lf 121510330785989) (lf 1720444884563509310) (lf 112163071557696)) (node (node (lf 12684992669) (lf 12349374500) (lf 12684992669) (lf 12684992669)) (lf 12913288357382577569822) (lf 3547567) (lf 126459138850916))))) (node (node (node (node (node (lf 1335429) (lf 134699569741832) (lf 1335429) (lf 1335429)) (node (lf 69823350956063) (lf 13960151120) (lf 69823350956063) (lf 69823350956063)) (lf 15101321423) (lf 3211591)) (node (node (lf 14161240211) (lf 16845684774) (lf 14161240211) (lf 14161240211)) (lf 8412670172896167502018) (lf 135805189808295) (lf 94568469331996)) (node (node (lf 2886000675) (lf 138001058758704) (lf 2886000675) (lf 2886000675)) (lf 8117504253868195217548) (lf 2056439) (lf 136350985551916)) (node (node (lf 8707709974640019669132) (lf 13959299080) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 9003002017000365523092) (lf 9445881521099733975230) (lf 9150593972437638709312))) (node (node (node (lf 11074183301) (lf 138002668584968) (lf 11074183301) (lf 11074183301)) (node (lf 106115691421881) (lf 8781695104366632828964) (lf 106115691421881) (lf 106115691421881)) (lf 15101321425) (lf 3490133)) (node (node (lf 12282159251) (lf 16443572328) (lf 12282159251) (lf 12282159251)) (lf 1646665) (lf 7047258185) (lf 1277980)) (node (node (lf 125905692565667) (lf 134703463465030) (lf 125905692565667) (lf 125905692565667)) (lf 14027448523) (lf 8121147495) (lf 123157516910646)) (node (node (lf 105564995944592) (lf 104465953177608) (lf 105564995944592) (lf 105564995944592)) (lf 2040033) (lf 3178765) (lf 126457259802696))) (node (node (node (lf 112711552835717) (lf 1130512367516958732) (lf 112711552835717) (lf 112711552835717)) (node (lf 5570601027) (lf 1044942878038360132) (lf 5570601027) (lf 5570601027)) (lf 13134568226422340206628) (lf 3457383)) (node (node (lf 981871590655615122) (lf 1103496268921569316) (lf 981871590655615122) (lf 981871590655615122)) (lf 14027399365) (lf 892973) (lf 116558702215196)) (node (node (lf 7046750245) (lf 1103490773510832196) (lf 7046750245) (lf 7046750245)) (lf 12396644407632502259728) (lf 25233924214) (lf 136352864600136)) (node (node (lf 65425170161687) (lf 8560054939110678544396) (lf 65425170161687) (lf 65425170161687)) (lf 9224362949183415074970) (lf 3195163) (lf 9150611993433217990732))) (node (node (node (lf 3288473609) (lf 1103478675795738646) (lf 3288473609) (lf 3288473609)) (lf 55531042086981) (lf 9003074085041038983332) (lf 3219847)) (node (node (lf 990895282651873420) (lf 1130517866820010022) (lf 990895282651873420) (lf 990895282651873420)) (lf 119860459299010) (lf 17047609574) (lf 125355869110316)) (node (node (lf 26941055131661) (lf 1130534361642156102) (lf 26941055131661) (lf 26941055131661)) (lf 14295916691) (lf 2105533) (lf 125359358771296)) (node (node (lf 9076626847213796245654) (lf 855785094202769428) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14832853149) (lf 3506485) (lf 9150593986731289870426)))) (node (node (node (node (lf 1597603) (lf 134701180551176) (lf 1597603) (lf 1597603)) (node (lf 11732696719070564040734) (lf 127556637229126) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 140202833862815) (lf 3342663)) (node (node (lf 237589) (lf 2056376) (lf 237589) (lf 237589)) (lf 8412670172895966150788) (lf 9076843046387410583718) (lf 7822239228152575868956)) (node (node (lf 15235063971) (lf 1130511270421233712) (lf 15235063971) (lf 15235063971)) (lf 8707854109071898083468) (lf 2056419) (lf 123157516910646)) (node (node (lf 4228259887) (lf 101166075904008) (lf 4228259887) (lf 4228259887)) (lf 1827015) (lf 17249067201) (lf 9150503904843137646664))) (node (node (node (lf 4899086345) (lf 1103464381473275916) (lf 4899086345) (lf 4899086345)) (node (lf 141300197744817) (lf 8560226090190170095654) (lf 141300197744817) (lf 141300197744817)) (lf 1859683) (lf 3440987)) (node (node (lf 18790662164) (lf 1130494776941264932) (lf 18790662164) (lf 18790662164)) (lf 57729796874311) (lf 1117020816129425608) (lf 8043645193033766928412)) (node (node (lf 125355399856260) (lf 134705074077790) (lf 125355399856260) (lf 125355399856260)) (lf 13893198023) (lf 7986798647) (lf 126456051843126)) (node (node (lf 1466419) (lf 127555697704968) (lf 1466419) (lf 1466419)) (lf 1794139) (lf 3162383) (lf 8265096220299510841420))) (node (node (node (lf 918828891648401540) (lf 1130534357749841932) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 13624713411) (lf 1044949475108126800) (lf 13624713411) (lf 13624713411)) (lf 128108474425541) (lf 3309935)) (node (node (lf 1286173) (lf 1130534359360454692) (lf 1286173) (lf 1286173)) (lf 1663051) (lf 15906676941) (lf 9150566931048665137180)) (node (node (lf 3288637449) (lf 1130517868833275972) (lf 3288637449) (lf 3288637449)) (lf 1008921229322191048) (lf 16712016057) (lf 126457528238156)) (node (node (lf 105015777091751) (lf 90169885884436) (lf 105015777091751) (lf 105015777091751)) (lf 6241869909) (lf 3490077) (lf 8412697198885266473044))) (node (node (node (lf 14026940557) (lf 1103496267982045206) (lf 14026940557) (lf 14026940557)) (lf 125907571876035) (lf 57731273252903) (lf 3441021)) (node (node (lf 2080595991) (lf 1130534359494672422) (lf 2080595991) (lf 2080595991)) (lf 42336231399437) (lf 139654017630414) (lf 7822338316140471222316)) (node (node (lf 97318390292621) (lf 1103509466014089296) (lf 97318390292621) (lf 97318390292621)) (lf 14698569923) (lf 1941725) (lf 1867876)) (node (node (lf 12886417590) (lf 12349259798) (lf 12886417590) (lf 12886417590)) (lf 14832804045) (lf 3277119) (lf 136354072559706)))) (node (node (node (node (lf 2483101701) (lf 16443179016) (lf 2483101701) (lf 2483101701)) (node (lf 140200551833759) (lf 8560036937906308562980) (lf 140200551833759) (lf 140200551833759)) (lf 17114587343) (lf 3178833)) (node (node (lf 117108525670547) (lf 16845930564) (lf 117108525670547) (lf 117108525670547)) (lf 12027736546106405347394) (lf 66527500755045) (lf 105563585773596)) (node (node (lf 12013887651) (lf 1130514568956166192) (lf 12013887651) (lf 12013887651)) (lf 6376005711) (lf 1859763) (lf 109963377180726)) (node (node (lf 7449468971) (lf 101166210138120) (lf 7449468971) (lf 7449468971)) (lf 1630359) (lf 3195139) (lf 8412697192288196706376))) (node (node (node (lf 9887652997286160605188) (lf 1130494775330652172) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 9445602264933595545776) (lf 8560181056392919564330) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 15369789635) (lf 3440993)) (node (node (lf 50029725442067) (lf 134702523777060) (lf 50029725442067) (lf 50029725442067)) (lf 44535120437257) (lf 136355080077512) (lf 7822338307344378200092)) (node (node (lf 10847144912193109418018) (lf 1103490773108179006) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 16040714439) (lf 2089207) (lf 116561118134336)) (node (node (lf 12282388627) (lf 936857579513495560) (lf 12282388627) (lf 12282388627)) (lf 12765561280206010400794) (lf 3293455) (lf 9371900864724097204300))) (node (node (node (lf 1302673) (lf 134702523645972) (lf 1302673) (lf 1302673)) (node (lf 14161600707) (lf 8560199085085080240196) (lf 14161600707) (lf 14161600707)) (lf 130307766132933) (lf 3375481)) (node (node (lf 1279072873654419468) (lf 138001058676774) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 6107521091) (lf 1957999) (lf 9371954881531346681884)) (node (node (lf 1400875) (lf 1103512763743715396) (lf 1400875) (lf 1400875)) (lf 1008921229322158224) (lf 25502253148) (lf 123159530176596)) (node (node (lf 105015642841255) (lf 114359142055956) (lf 105015642841255) (lf 105015642841255)) (lf 6510321741) (lf 3309863) (lf 9371954912317672259668))) (node (node (node (lf 1812127763) (lf 1130494776270176282) (lf 1812127763) (lf 1812127763)) (lf 125907840344261) (lf 128108608643239) (lf 3359103)) (node (node (lf 6375596055) (lf 1130507971483648042) (lf 6375596055) (lf 6375596055)) (lf 100344827939109294114897932) (lf 811091) (lf 8043735273822407524396)) (node (node (lf 130304007577765) (lf 1103512766159634536) (lf 130304007577765) (lf 130304007577765)) (lf 12544200348022960848916) (lf 69826438225983) (lf 2031736)) (node (node (lf 16644571321) (lf 12349292570) (lf 16644571321) (lf 16644571321)) (lf 69825498701915) (lf 3440961) (lf 9371972933313251541088)))) (node (node (node (node (lf 4630814725) (lf 134703462531080) (lf 4630814725) (lf 4630814725)) (node (lf 139650796011678) (lf 8560081973902582349860) (lf 139650796011678) (lf 139650796011678)) (lf 1585320401457348688) (lf 3277139)) (node (node (lf 116558232961156) (lf 16443375696) (lf 116558232961156) (lf 116558232961156)) (lf 15503794375) (lf 8121032807) (lf 119857237147676)) (node (node (lf 6778298403) (lf 1103512762401538096) (lf 6778298403) (lf 6778298403)) (lf 7449731147) (lf 2007269) (lf 112162400469046)) (node (node (lf 1450033) (lf 1044928579017981960) (lf 1450033) (lf 1450033)) (lf 1843413) (lf 3318163) (lf 9371954905720602493000))) (node (node (node (lf 95118293082253) (lf 134702523580428) (lf 95118293082253) (lf 95118293082253)) (node (lf 1153027620096901296) (lf 891817192172601406) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 1035953273856082082) (lf 3391845)) (node (node (lf 120407194837147) (lf 1103490771363348516) (lf 120407194837147) (lf 120407194837147)) (lf 13490512069) (lf 1630362445313294378) (lf 9371864809538799108124)) (node (node (lf 126456052375714) (lf 1130517868430622782) (lf 126456052375714) (lf 126456052375714)) (lf 53331750395977) (lf 2023607) (lf 139650862661696)) (node (node (lf 169328146415636) (lf 1071984262045827080) (lf 169328146415636) (lf 169328146415636)) (lf 120410684874907) (lf 3293463) (lf 9150566957436944203852))) (node (node (node (lf 1187857) (lf 16442900502) (lf 1187857) (lf 1187857)) (node (lf 1613893) (lf 8560226107782356140102) (lf 1613893) (lf 1613893)) (lf 9003074085041039229124) (lf 3473785)) (node (node (lf 121506572181645) (lf 1103490771497566246) (lf 121506572181645) (lf 121506572181645)) (lf 120410416439491) (lf 69826438291535) (lf 9371981903129110954012)) (node (node (lf 11544125602) (lf 1130517868967493702) (lf 11544125602) (lf 11544125602)) (lf 12470404363979179180050) (lf 2056381) (lf 123159932829786)) (node (node (lf 135802505322647) (lf 8560027921910960783380) (lf 135802505322647) (lf 135802505322647)) (lf 6241755165) (lf 3309873) (lf 9371981933915436531796))) (node (node (node (lf 14161191059) (lf 1130514567479771162) (lf 14161191059) (lf 14161191059)) (lf 125908377247941) (lf 128108608413863) (lf 8043555121041219354652)) (node (node (lf 14966579355) (lf 1130517867088445482) (lf 14966579355) (lf 14966579355)) (lf 130306155323589) (lf 2023669) (lf 8412724198492798189612)) (node (node (lf 6936768500368374268044) (lf 1044916484389896200) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 117112149942421) (lf 140204310388927) (lf 8412670166292385923136)) (node (node (lf 105565801250972) (lf 12349390886) (lf 105565801250972) (lf 105565801250972)) (lf 15101321435) (lf 3178821) (lf 136354743648356))))))
set_option maxRecDepth 524288 in
private def p18471 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9041278297055a225a2dcc10101da01542da864d0bde083c0e18ab50abe15442ad8a9d110606040b286ea89bf16e44b3831b12d90ff62d780548317183c49d41038316063c47b410180b6154427584df0202040c099c1330336067446c413391de06644a24103915617b40818553026623a41fe831f06462ae44b543fd87fa2404076805b0aa601542d986550c1212ec4b58a8705d22584120824f08e22bfc4a943fd82c2042c0a288c8826704cc43088870292051445a4133864a17b409980ed00b6154c1fe88770c6221e443f805509762a1c17485b3158621f4120824f0caa21ec3048afe8c6304cc0b6814510e90ff619285ed09be040407680550b6616d432a864d0c1218c44308653112622742bb83b307f9194e02d8553059e0ba40078241049e058447c88d10ca62b4a430c3250bda03b402a85b30caa182402d8553120e2a1c1748241049e221c44d88970ca711c457f45ed80ce018403488ab111620c44508af30c1e2ada26fc4df10c1040e26f810310c1137e28985070146221c5508653040207ac26f44e58aa60c7c19188b089bf05140a481c5033203b402d8551111629e457081070e2a08242f685ef0caa19342e984df026e139445546539126221c02b8149111e2bd444544fd8cda194c27e4aa18442221c02b8149035a222a4bac0270135214e02d8ad689b70e3c49c413389b6221c02d8551160a2a8455a888901fa04cc076855312ea2bbc4498adb10a6065400a807b00aa032c2d780cf0cca169c575803692eb01844ba418b832a062c4854adb90622b6c429497580b6154403488a11062183c4ba889c95d7058c0b4888302122bac0954b0581fe2292581c48509dd2a8619284eb15412c060ce890292eb12ec4ba4aff855a0a5a57ec2210359136e26d8149111523ce1928aa089b7015c26d81ac916322742eaca871135136e0a28a790baa03fc076805b0aa20884479819909b62bfc45888c902c204142758afd119e08362bb820c95ff03fc0b6890102da03b402d855109d6240c192857700aa08342da8ae98c9a17ba570c88902da220a53cc05700c2220c570883089b706642ea80ff01da016c2a884db0c9a17bc10688a50aee25d627588aa91e703f444945d595d203f40e2889289b7064c08385510b6a175402a813708d2136c2778aa112e9176e31985da916b22d453c88f295fb15442f685f10caa18cc2e985b7026e0154234832509da2a820b6c10b02d9180e32a860295f7042c0c24af980f22a9a57bc23b03ed2bd611581ac95e705bc0ae4abd957a01520b8c02302e2042c0954af195c608920b6c16d02bd2bbe05688609173042445c4aed83420892575c55f0aba154c0028027004603ac0654ae98266218233cca9700f604cc33c886095cf03f410e4ae580ae06b2571c65b0bed2b860ba81aa8a8b151456fc5570cb219b4335465d8a4a1512316c66d0c59196e32e865a8c4719b431144e588d2139256ec0fd043d04ce07d813295b7154c03d80d9019519e605688528cef0cb4275457d8cf219dc2be487f90f212ec43f4ad98aa203de19c84ea80e7240403980f701492b5e2a884ea954f04045534ad580b613aa563cac710c1137e2da85d500aa137c09b4ad38aa623f454388fa95a319542e94acf80ee177a0e8c5510202074410f4acd9046221a565c05b043d2b262a98a8705ca211c17d895e958f03bc4394ac591c611c44ad45a98cce16a2561c55310ee21fc2388a8710f92af62d786650b4d183e1938abc8b730c7c191895a8b43183c02a85a10b7116662cc85b300a92b0602a82970b662afe32a8608957711c455d4abd8aa62aa255dc24905392ae6543896080e701cc03b8aab10f12ade444890789762272411c823021222e444745df80aa16cc2cc85bd0149167e2cf85de8b7719942dd48239046220c09d81cf120d22e60e7813a90472ad44558553001e22e402d82e91112220c41184bb122d172632685c89047053c25d88229173154410f81cf1172241e483814f10312ad608881609567154411581cf04352abe0c2818914f3042c0b0495985d6154c2a88a8705fa0bec4b3895912e60c5412182a9155e25d4198841b083a29e2558c6650c092abe18a80f300aa16cc556c5990c120a52555c0fd152d2aa617d82e48baf167c2eb46498cda1922553c1d101552a9603681aa8267154c551412d825a001c0994aa381020332550c55306420c744b38a8712d92a7e02b821e953b042409d4a9b821204f254cc009001e04aa54bc55301992a5608981150a352a4e1ec84208afb14942be4a918cb2178633685e08bd7043c00845e38cf217aa2d1c5e30446168c2fb4a7f837a18962ab8a7f0bc5170e32e86248b4b16942e14a8f8cba178a546c1fb0ae918de1f784cf04fe0c1220fc41f06b3196c32e8636869f0d3c02c8358951700140068288951301f404d4a87865e09541744a858aa2163c541c1f90ae92a06152847d88ea11f428d4a7f8cba19ba087c10d021e146a53ec33105d129ee1f5830e94f30a541a086050cca185a53bc24f05f20c9c1704a7587e607f42ba466987a20b4c262862b876a155c31586790cd1056e088815a94e715142238a718cb218fe336863e94df144428184d307d615d21dbc3d105a60eda536c07f010e0392535c65714d319e433b4a6789521522532c5290a8d298e1b283670021) (ReplayFast.packedGroup 6 0x2f40c582d5000102f62a9855101da0c4420d831b062a02e2000c037005a000405e84bb03170e3c4ad40bd800200b405e8ad7071e259a05ec3350672259a000c037032a03c402a85b30caa18242d88667005a0fd407685530aa202f425d818b083607140008294838b0ac405cc42712d100062e38001049602e41e984b90c55062e01b819501e2015405e84bb0b66195430485af0cca185c01683f5065625a41588101052e0d0c125866882db01640d54157958a1dca05ec02d0aa202f407b896c817b00dc0ca80f100aa16cc32a86090b62199c2e3802d017a01cc07685530aa2040c20d829d08d213bc213897282070cac19c8972806f03c40168553006e0cc4174800f020605841678ad306461bac48141038aa60cc4174800f02c2154c19882e904820b3c569816d0c1219542d980550dd616e201bc02d15b200dc1c784de806f055c0ce80f1005a01542d986550c1200dc55a88fd02060e3c47d4103956a0924081816d81da154c2a8841b052a0ac40994103865623fc039c2b1052900de0ab819d01e200b4081803700e600b4082c105071e2382082c38f0ee901ce0ce80f100e602de4718149122d01ce03980b711a903ce21388e6816f0584085814f115d01ce12480550b66195430480f2806f0154016816d15e605740b08163020a00dc1c7895b0b62199c2cb85af0cca169c4608847002e02da01bc0550b62199c2cb85af0cca169c0398017028a238c41b8249006d01ce2d886670b2e16bc33285a7118a20cc1248015006f01cc01b4103833a03c402a85b30caa182447e88d1157623ec1cd810282af00b456c88aa8207040c4324133884e23fa081c077038a177a080c55109b21de2016c02d114903ce238829c816f220c01b82d100e702dc001402d908603b441c8073026600b4079806100d2062c1a2882281e701cc4218839026600b4455819711e603cc2a980550b5e16cc33286550b4e185c30481571046242c0818101127e16640c54157908623cc0798073107204cc01688ab032e01542d986550c1216bc332861701da14440ab8553150e040444d4157927e2acc49641018aa60ac41a182eb052a0904173402d81e600b40ca8157041621ec479819500aa16cc32a86090b5e199430b85a70aa62a1c2a889671242174c08087788ba7154c32989730b33059c19385d91105082e47980550b6a19342f785990aee083c10581c30442157c2ad81ad00da2a740c381a88b3303b428888f300aa16d432685ef0b66195430485af0cca185c2a98a8712ce25cc080820f0386166423481408b3301542d986550c122182099c83901da04cc0338069107a0d1628888a0826701cc42181331156065c2a98839150e23cc07980550b6619542e98345109e214c2cc8a77064e0ba412085bd10ed214e47980f31156065c02a85b30caa1824429847110c1214e56688d8909f23843bac14912250d1642188f301e601cc09988ab032e01542d986550ba6154c41c8a8701da14441a287748b7b11c4443434581e6065c02a85bd06891dd62cc895e8b7b16f444d434581da154446c8345043916f62d986550c1211c44294599832e03b42a888e7127e041c238821f038604da099c843107201cc079855110fa04cc03080690ca504ce47781950a0e154c543850f092623cc02a85af0b6616d433286550c9a185c30485ef111e154c543896711e603b4099810112e6144619381d180e20172080c2b1020104ce2a88775026a083a080c55307ee0a541a0824105d60b9a039c55310722a1c07685070aa214444278073156a23dc10f81dd073901ce0398843115620e407685510202074409981910336087446a83458456235a0e8c55302c2003c17382eb05d20c9c2838a870a1e124c47980f300aa16bc332861710f20fdc3b9834511ce11c44af4073909e20e442188f301e6240c46888f7033604042cc85bd01da154410f81c300e621940e888f4907b20f4307891a911f23bc0a48920909f20e44218101109e2ad443d8902820303b402f806700c201a4080805d064e246c5798848909f210c1008133107223cc079855100aa16bc33285a710fa213a441c0150075213e0768553120605740b08163001e042c17388cf05d6256400b803b109d16de02a85b70c66193c270487f80b206b243ec5770ef121ee2bb88798aa21de2189c31304920ac414b483d80ce018441e48778c120a5c15688dd0292243a43ac6170685218618b885385620a6a421c8a50dd620e61d9889c8dd70ccc56b4653909e183c4b9418b928224fc42183b303150406480883911fe0ecc30788fc81db03b4030883100d22284307889d02022ad4444885305af12ec4554209956623d2076c2d701da154c104889b150e18c648388aa85af03b4080805b05ae226a081c5531272250454383b3127503b6076810302022acc44740ed81da224a2ecc2eb05c91396012804a8413040455a888881db040455a888910a6040455a84e501da16e402a85b10cce1764104815902c618c2104c85302022ad427280ed0b7201542da864d0bde040c02b8105156a16e409d81c315fa0822318c1030bdb015c0d545b9832a2c02272c853064622aa16bc551160502f600082d70179040e445805b0aa213ac455810110462ad4081889301da222425d84e500aa16cc32a86090b72139402d855309b2227454382e91136)) (q (ReplayFast.packedGroup 6 0x10d428d467586d208f2339c62b06e519c62b9823e8cdf044409e466d804a013a08bc1170232146a335c4a30f4d19a624e84970f4515f62be86568ccf29c42a1466595be299232ac337059d194e1d982d88ca3009c04f464f88c60e1a1e4c08501990bde2c682ce852310ec29e851a81ab0cbc148403587be00d417b83c901a919361cf83a50511192e0bc864780da013a320c3f30c77012407546398b2215d2050c07b01890276050800501390a4612a82a4850f0a1c00482908c6701bc0274631804a0bf4317c24f051118ae23083868c4f0fdc1e684208c3f0d8c0e8461d84fe074230cc53f0739185e29f81e484a3145416b821d00560944144461584fe0822309c4390021184631785c306e9183e292854687830d0c13583c10c31182632c85468bfb17f40de460581320742300c439086e00422fec4f50a8d17ee1b182348be70da414945f195c6088a2e6cadf0a8d12fe21884be87930f242e645ef800a04aa2f4c3e504791766013812e8b7716ec2d345d58a3e04ba2e9c3ed01d5174619684e88b9f0da411a45cb81f6020406245c789a60c322e2c05909d516fe1b483e107fe08d2032c065003a0bcc01d45bd818a032404382348b7301c40d54259887e146a12bc25904ae146a2dac253051116ce19482a48b6301c40d644ef89de16be005809a846308c42ba459d8a6e1634204829c8b370f341a045998b1e0b422cbc3ef0ae90a56121829483bf077c0ec851a86a3043c097417d86520d420bdc17d02f615d2116c22d03ed16261168574849b09341444587801e0a2a1fec3fd10e90a5e1218296830714dc167417f830615c40bf4585801604c22c1c24d0519155e1cd85118972088a129c25304a2146a0f4c58d0a6e102416741e180f225d2052c1e10a1a07a203bc0770149041607c810480bf0c6c02f44ef804e04aa1afc66d06bd137e33685ca87fb19941fe44db8cca184225cc5fd0bf511c62fe85e888cf17f42e844658bfa1712231c63b0c71118631d862688bf18ec2e7441d8ca2192a1fdc6510c8d0f263288614878f194432043c58be618721e1c6330c9d0cd632683348783199c300439b8cea155a1c3c6730aad0d7e3358556868b19c42ab43418cde155a19ac61f06bd000e2ce80028627166c0014311804e2a2216bc51f08c10b562a8858885a315442c242cf8aa2160a14ec5510b0d0a4e2a983c28497154c1e2423d8aa60f1a11ac5530781087628f845e841f147c233420b8a3e118a104c51f08c907462908386838b154c1e440018002209a0cdc00110410656000881c82af000441541338b1a15d2071c4cf0ae90386071857301c104162ef80a507f616fc10786330be1040e2b28573046d040611e8567046903ce006828e81db000440c40bd824629ca05cc109025d01562da8054816f2af401d40b5901a000605a800110e502d6076867880e70cdc1ce405f8b420c4a01bc06f0095000600085530ec500b630386670c250056012804c800303b4016800100be01a4450832b00b9000600080150aa600b42a880ed006e106c213838f12bd00060008037005a15440768015016a2b5c4558319156a01cc10f81c303ba02dc1c788fb10da065c56740b5802a00b40768073020a15442898507043a087c115839303cd01ce00a802d0002136a00ac02d0aa6154407680370836000400a807301722b5c41180b4817300544458149110d02d6213893e80e7154c016855101da00dc20d841d062a0ac456b88ab068e186c32a860902020a6a00ac553005a154407680370836005405e807315ae22ac05a84bb017102de0598551158e224c0ee821e816b2ad42a985510266106a039c0ed0aa600b42a88037083602f40ab889c802b03b405b8015068a227200ac03715ae22ac19180ed016e065401680f30c1219542d98055016a181433285a7059e040c039801505a600e2079c3230526154c2a880ed083603cc120824903362b140e2829a8337154c17441958336074447340f38646154c2a880ed08360a7423880f2816f00dc56b88ab0b7a00dc01685530aa203b420d841d15ae22ac1588323016e0a6a0abc2b1006e2b5c45583230aa600b42a880ed083610741248295016f18143328617068d00de000802d06720cac01b893f016e246c411814911cd02de0768551000200b41958037127e0874115892c806f0004016833911560cc401b8157016e208c25d893a816f00b419c8157115600dc19884bb016d062e124829482af00040168037066203b42a8815712760874115892882af00b419c82d6806f00b419c8001006e055c55a882311ed055e016833911560cd42878507092604043b94037800200dc55a820911ed00de016833911560cc419a832b0a1e141c249815700e615742ad803305da0c2c2a8875309b21d3a000c00100c201a44188067111601cc01b81030c1e228201bc02d066200da081cad70c6101ce4448af3106100de000806900c2019c016832b020625a448d884915e612ec47f4001800200dc2a985d4806f00dc0168001064622ac1988ad6806f154c016855101da0004198841b083a0ba4127824105ca0bac5438037032a03c402a85af0b66199432a85a70c2e18240398949003202f4489818b1592059c01d418b856e0d0205ec55305d2093c172855b0a2201740368a7a80e701cc14a82ad084e253a000c02d0002) (ReplayFast.packedGroup 6 0x39c010809e85cb0cc41724b3986d6146a59bc33f0f252cd601280e896670cfc2154b3184fa082a3e0c7d507b61f02597c33105c52cb61eb87b29657024c40c4b29836229fa57fc435041523ee1fa829c8f5f2bfc3d7441f883e151a377c4c5098e1bba1dbc35d076d1f36003800f05111ebe3d783d7079a1eb23d7c7af07a21f32339c8fb163513ce27986728cf3147c33c4b27873611c40dd84f50b992c9658e89409647131c37d479d89521e72398c5250a52149c3984ab9950e0b9455c839c8e370f5c1e6871a95872b0c1864b218a4a209a37ac4c5098e1bd258fc4c70e112c7626284c70de52c6e26287bc9633131c372435b86b613ec58c4a77899e29da58ccab303a11c9639283d10e392c5e087812a962b04845714aef849e0b9a2c5c58b15dd228627a88a0892312442a44b1387b2034a587c121161d168e04785a28a570fdc29547e78a7a10f428d46cf8d9e1f9c1e986d48d9f0f341ec86ce962300c40584b0f8a4a2b12586c029051525862e6834109ea2582585c547023a1242584c1b114851f0e58487c307be1b5a584c3d707b21afa583c3e306c62c16015802703a11b0e58283cd07a61b0a582c7cd07b21b02333c4c30cce214a581c3dd16051eee1e783db0f752c062388b0096070f3c1ea86ca8a57136429585788c1306c427e8608960313d40dd4aff879e0f6c1ea87b895fb024c5394af587ba2b7a3a9c75306f1184e10782d70506184a33cc53f0cf123264648a6495e700cc06b4af18c5211940584aef8a620b3a575c12515c706c40dd48e791ce0e6a20ec345083a10cc26c84bc95c3142c1494adf812a29ca56dcadb15be1adc1eb86c295bf0f641ef87ae95b70f6c1ea83dd0d75190e321864508e2118456d81be94e71dd453945a38406168a56dc4fb06ed2b6612d843e95af02cc2f94ad3864e0b8a315c62b06f12b3e12a832f05c523260d888c8959b10d4564c53b0a352af62a88abc958f0c9c1ab4ac58922151a548ca910a912b0e1748327061d2af629b851a8c0b0fbc14086048c7307e431c45f1840617c255dc8d5041d2ae602d80aa94f3016c53c4ab7801a002404f4ab3811606f2556c1b1037d2a9e04981bc95432bc42a344bf898612fa2bdc52d040615ea547c25b05d12a262c782ce950714ec2494a7b88c2190a08cc11902160b5a53cc161001e0ba253bc2771065031e07d8081018d29ce2a38a558cb225262f086231291294e27d8374948723242a445a38b462082474c4ab11d1283e055839c8923124432c49ef86da146a4d1c36d014e18624cdc0a706da02221fec06b07f902f625280bc92eb002409746398a3a18e22bec57d0a8d1446288862892e711c40de496d8c5211c441045f18be229924b5c28312d304a410449678dc202543f04961951e06f24afc35f0cb219724adc09512b30de44a9c74f0381253e26187d892930dd427d81bc928b14942e6494195be152248dc5cb073921de1f68876806b133401a405f80d2017a46ec33d123521b615988dc8cd714844364497892e19aa16cc3f305b1220e2c78882877703fc1dd493f85ca0b8c1b1824f03a1220e10988828b3314dc2cc493b821204fa14cc517091d04de121829880a301bc0284107820e04da49cc4130be524b62c6829c92430f3c4904929898a130c3e2492187ba0f6c35c491b856223e23d0c53d086a1222334c7a50cd21e821ddc0870775245e1b18292922703fc050490f8a36094c485c43d0021241e0408aa68d070484091868292072a5409e490184860c540328aad0b5523fe1f781d086e70f3c1ae837291f70f3c1ae88fa91fb15e453585468c9f08c40fb442b8c9e1092214c429085523ee311837291df0fc447748f991f20adc15c8a5e91f3294c15d8a5491ef0ae44a3442b885615d247ac51503a123ce1f788ef86c2074246ec2af11b923a621a821c846308cc11848e788e20702471c5190a1a0e72470c543152206f240cc3cf1031237615589b291b310c4261844691af10d416b489b9136266a46ac4b7096a10d410444918bc20702246c4910a121232468c2ad1489111622285488c3b0d841f7861c919f14942bc42d989a60124187424984920b62464c6590bc206ea225c1250996112a462c8b1135523061ea8420916b0ac450748b185620adc52148af89a22a12455c4d10ae922960498378914317940dd489d9306274c05689ee9137050c4d1464183fa190244bc5e10379224e0aa897a911f0f9c2ba488b8062260a444c149028a2872443c435091d220e29c82d087770eec06640ef952a04ea03bc0ef00ed064e1b5825b0a3504de0c9813690fb0364050487b850a009c10448798be2152206dc0db014121de0fe80e70ba601ec0664875869a10b2439c33304b60b8a362c08f01261b12222c6590c7e1112436c36110cb14fc28d48618b262a0a429c43108891dd627984f50ee9213e1f6842c8dd714e410986ea90930da411a80d5073920ce21a88328c5f0b5c10e802b0c5d211e0fe84d300920612421c26f04fa0042079c00501e520f6101822280a700940294839886a0a7c247483787b21732419c4ad043920c6327842090570fcc1854827837a11c433185468bcb0f1c2f248238362023c0de4821836206f240ec431088d20661ae8374901b0f5c1a0477586ea1d4e0de874f88e218a20e4c0a303911bae2c7829c8cf3))) (q (q (ReplayFast.packedGroup 6 0x3fc0664a1f86c614940e8825f0ccd286e0d88b929057134410446258c4a2c52334c4d3105505ae04e889c82d307ec11d416782ce28cc0b48a1e82cf05ac0b38a1a892f15945ba439981fa03821a9c669092e1ea214bc353169e0d5c2698860839b0c541548296815702ac1c6839903992d3e1a983eb06ad28b617482e307ca0a4a243c483090e146a14ac2a905290a6e191829a87170e541c5851a942b2ccc3bd4a13811e024c33e48ed87ce2da2237cbc313a502e628f80b888db009428f8521049e2f5a235c46b08da11bc4b2446b91da11ac46f49978a3a07dc40b498f931e288c5168145135d263e4cb814d028e263a4cbca1502a6265a4cacb4f16bd26360a3814d132518461ae86110769262e04280c48a9b15344ca8a13131615344ca8a13131926562a6815102a6051c4ca498b8296262a4dac2b1055226d25f7c007001e0a32564c36115910af615e821c92370f6c2e64375812a246a048c35d01220dd25f6c08f12c12fae109859c94eb134c53a455787b2155a47cc495056623e24e7c08f139d284e0a6815502a6284a14cc50d0531184e267861297d3003c00681b897cf133c10e48f587de09fc47a861492e713141ef835e8c8b214c333864509ea25ca5dacbb50d420f5434e4bb587b20f743ab45e9801a0dbc2f48bb504692d9e2528b668fd31fa41e983cf0d391fa634f83dd0ea904ce2a881328ebf1fa43af83d90d3d1fa61e983cd0d411b4636883d90fd10b6e16d840104692f961eb83df0d4125a6268828512d12f8e0c3804d80da01325f0c439024e18520c1c413030502360d9808d03792f7e1ec835e97bb20a45ee896e8b070ac415b858312c52f76158896280e701cc167406780d2019c48c46ff8246048437f4bdb89f206ea5ecc51f0a3a12da558c2fb00de0c9c1a9458392aa00ac2c145ff956217fa5ebc2fd051d160e28f85210b052f5614f8bd38a3e147424d452f8a7a07aa239c52f08e5246e1ee8a7e838b246c0e24bd1922608d22c3c0070b0d2d9e09184f09457134454c4a1789a20b5a4c8cb670021226e29b8419053915362a6889b132115362a68149028a287a2a6ca17029e28aa116c54d0459176608485d897872f0c4e04bcf899e083a5e6c07b00fe0a4a5e5c3f103a12f2627384e906720a725e3c58f17220a725e2c3dd06bd2f0e06889f689372f0c24d46e3824604843714bc3893e12943fe449b8ffe126c4014bc1894e1ffa5dfc3d10d9901f603e809a977b07ec0734bbb822e057a5dcc05700b60d4a5dbc0c5176700145d94bb581fe0312098c02b002209d40984bb3801a0a2a5adc00f001a2d6a5d8c43509560b5a088c111027525f60a9897c975f093c59748a187c2100c149481d87c624e2278c81d09e22282098c02b02612eb61ec883084b71454149823d04b62cba170c33105c12eae1e9835e96e300ac5b84b5588262d520c5c31b0315245e1f1891691f723ec2104ba9842607ca5d3c20111f52e9613c84d110652e8e1ea8a728847198c25c866108c6108c0358224974302544104a59855a29625cfc3f115192e7605689889737145c28481e69733134447a820896ff045c0b045c78092171a25ec4c309792c0e2c9884e8d872c0c361496b89a625aa429c4c310a51856267861496f30f845bc40c187ce0302184c4d116fd0c1e184856f060d2e5e0d2805c972b0f441a04b8f8b1a0f845c745d18ba20b525c9c08f104d2e4610a805c971f100c2164b8d898a1f2a5c5c161030d2e2606a85b306092e1e05381e696cf2d845b34b85886e09d410e4289841e0b5c21b828883cb145c28481e4970707ec2e946738cb219cc3774b818a7a123a1b3c36306ce03325bfc439024e0b5a08cc11902c12df607580e700f619425bdcb6d00212ce629f8b3896f30ffc2f94b7784ea0d940e8474b8e961d7c1e8874c8e970f341eb874a93df14ec4f74b758ace03aa5a8c55316c22192060c0c116a121961b48864810303ec04080aa96e703f406645ef801617ba5b8c24f00212db61f3837101822db45b7cb2f04792db61f3829316d703040084b69817e0a4a5acc53d16c2146a599cb590e7928a61eb8b32911328a44c78889142926ae15782bb13552d9e29f89ee8e631cc42e64b61836a2d9a0e6c1cd0a352d561b48b5494532d845144b67836e004247ec52511f92d960fb80ec96c70f5c19f842496c3053c0a1899696bf26bc51c814914592d7629f836d036e146a415c049105528a6514888913412d6e0dc8252813f00a404f4b5984061c4a5abc0a90c3101f603e807f0a352d3e5a78a29029a26822e3c3f30b8d2d561f3823484bb0dac12e4b2d83621c3a3e0c7c107aa2cb25a9c03f01cd21de01f887696a30dc41494b4f829605544cb4b4d86de0b8a5a5c53b09151c662518718897b10c425e44998932200a5a4c53d09152d1e3e883d10f652ae61338ab88fa70f3c37e47bf8f7e0f3c1e887b48f7f1f4c1ed87be957309943c7434d869a0d2402e472d8cca251439642e585ca2ae2450c8a1088d2d1629d851b121710ec4854b4384e207422bec5250af929c61b5843b1591169e035834289b7136c2d346098a52182240ec54314e220723c6c26704ca1e32553c1b1154d2d0605980e48b0b009c2c24b3f8126294e1a08a7f0b86294a59ec4c709861c0a1adc35b09f918f6232863c88e704d42394b3b81ca) (ReplayFast.packedGroup 6 0xc1c1b4839d0ae608d41978356807716ec01d430783f215cc2b88306881b15b42af8c12860f0c3c0d68b7102fd030e1b48573046a07f42e5839d159e07e40fe85cb03ca030c1d0809d1821030e0fe8369060e030c2b982350b960e7412a832f03ca15b42af840d150206e42f981f903fa0be40f280d50bd117ce5f083ac881b15cc0fe85cb109207e417c8369060e030c11a839d04aa079406a8571081a17a62f487710ece17cc39645e985f217a43b5876d165a15cc4a28525104e022c3a184a3143e2ed22f4c2f90bd20f6435485f387b21a2c35583d90be21a5a2f4c39b068212e432d852d128a152433287188a5b1c4c3bd883d0e791036309843506122dc410e430783f207f40f281f10142265217cc5730ace104c49c853705f107961d381e485f30a74296839083cb07f406a83a3060e07940fe857307462ed406a838708c60e6c2338757138e0be20f2c3a303c90c1e3508b3f0d390be65498ad7162507965da89c714a5071e4ec8b9d13e105ce28b844681ab07941d480d502e613140fe873481ab07f42b981e5038e14fc1b481f90ada157c2b8861905f212c413b80d50412145c600840c81ab079413b855f0ada15cc0fe85e901aa10442b3857102f60b2c18342f98ada07e40fe81c701aa10540f286190ae60da42af85710c5e17cc33a82f9181e087460085170a7e10360fb840c8be714fc0fb85f28c5f079460785730ada157c2b3857104ee2f0c0bd830e8c3329dc60745f38b96262c22341e5981e03541ff817303ca0eb2206c679088d07962b981fd180205cc1b48571013a103400684370bd208f40f2862e881b07f40b9809d01aa15cc60081c70a7e13141b4856d0abe159c2b8840d16c22d443008679088e02242a783bd0be605ec22a830d0ea117ce0fe89c7013a1a9c4e789d902a625e2206c57303fa300406a81c70a7e0da42b6855f0ae20014094823d1762103428b8447165e153c1418bce881b07f40b9809d0ae630042b882d703cb153c44e40d5838e14fc1b4857303fa157c2b885f3046a172c30c8255181e03541d488490cf21ce45d840d5981e1c341b48573046a071c0fe85f30b96186412a853f03ca03540f58517081a2b3a0f2c3690ae608d40fe85f30b96186412a855f0ae2079433c88d70e7304a45b041e586d215cc11a81fd0be6172c30c832f04aa14fc0fc8571054a302c0fb81e48e6b15544e387b314e61f2a386c1c703fa15cc2f9852d03f22b9a296c3690ae615b42b38413030624e460482350666172c60a8618838f07e42b98567038e104c49d8938838f05cc0fe81f90ae630040e3873f0e1614b439b8697012a06c404e8b9310421cf42f383a9074e1cd439c870d13ab274c3a4c54f13b1071e2aa81c7043602744e389d303e20ea42a789d50e2a1db43a4882113b21c342f349d5938e275410187108e1b15542d2846301620aec21241c784360e9c0f881c70e1a1c4c4e6c9c714e5071e04e81b1138e27344f381c70406209c3bd4ad787ea2b5a60ac48109d1304e24381e682e705cc607c4c30edd26562e5889c927714dc14e839181fa194a188c3a3096d05ce0b9857303fa0e8c600838503f207dc44e417386d207f42b981d102e614241c88c0e82e715cc1d081fd07460da40e88c0102e60c440fe856d0abe25a403e4311886a12d20b9c1fd03f20da42b6855f0ae2083c10e81730622142421a81f7088e24ec4ca4c1183e22272607c969179a026a56fcadf0d4d3036439823498170e7416282bf043930261b48413127214dc14e8abd180f03f44c54c05980221225dccbb90189300e1ff842c98030e4c5ffc5cb0be52db61b48413103a14dc2fd85cb159e0e7232ac4170ca92b2628685130a322dfa11ecb690479083607c820c81230f3c0484611879e18424dac2af136921962908ac88bd30b742f445a78632169a18dc00b10c9092618d8248968701c45f84295862a0a520d3c071034d2a8e1f78b4285b70f8416d45b787d616da167c58d059d17ee1f185fa81f703ec55145078aa2141c28784e7091e0cdc27549018552240243ac1f9171521960028b6c8fcf154c43245eb836a1f9a2dbc59310e90bf601385ea845f009412782fd051508360ce820c845308a411785748aef03e42bb85b6918b23145244bfd888212c254ec13d153610e416b45338a66221c54e88d681ef10d407b848897f704e408d4bf987d604ca5a0c08b16812fde21a86149157147c4554bf589b2200a5f9c3e5099e0b74139830c97e30cb41ab48ed882a23b25edc43d02c1020e04181b896bf0e145af4bd797d2095a223c90303cd0f1e294854486870c541a14345868a0e6c1e3847117b6111a59fc3d5167d1e363c6879304c61eca2c0c58101ed2f464e381c0881b147c4b58b50859f14d420684e3059d2f0e13b8bce96eb163c11c4b69818a032c07f823496bf00a455b828c92b70f744ad4307861e0f941748306946314d414e465384320a7218ec31d0ca52866073802101c903a6013802301d112665e8867486a70d4c25484990ffd267620288ec931b180410548ff91fe28c45138145137d23fe4c6899d02a62862140c28111fd2cc621a84ad16612aa60fe80e493930034004809a938f024c04786c6938b024c04786c081ab0b1423f80d482cf0c9c554416582ce27244e28165138d2d3e04786e0846f158c2b882369467)) (q (ReplayFast.packedGroup 6 0x14845cf457b97920b42251c41309450ece20b805c805b0ecc016457996e60334207892c8ae705a45d4823e8aaf2dcc44d80cc8a5b2dcc0b44523819a2ef2288c8210116190227acb5b051511160fe84448733125c32983990539139604080e489c3213c02e806f0ba5137620188a1169a092a251c537180908661b4859d133a086224ec5bd049512462698a8488cf104c37544658a6a0b3c5e3446389a618e2222c4d30092061a213c28510f60742211c79515721e9217bc40305ed10860e78110882b04e45a4440d8e9e2ab2134c24304d10ff62c981fb047d050e0a1881087eb0f8c30f43b587fe212201dc1b100750dd60fe804909a606221a3c385013d0cbe0148b3486472e445ba431f863e26f452c8a5e863f23744da89b88633206408e8952862f10e408482d681a3270c06889d685f30be4183c4a509521e8a17ccbc10f510bd610c8a89043d0b0e18c819109c10af60d087068493298c0e84223848607ba101cb39132107be1918ac083cb131435e41bd86320d1a0d9c023025d063e1c2809c8317109c1a740c397ca030a0b5c33305c5041602b805b06ad03c6290859681a72994535857a816f296c51a84bb14ad023618c83fc80c7038407583e716e501565fa8804805b0924016818a805f0c2c2728304802f006c3bb81f903fa015401783a3016e018c04681630d86023c04e89d303de070c3ac8b3f165618a4311846508ce11c431a801717a102360fe83a30d8e07f4031808d00622cac0498af0811b0ea434c406380aa07f436683a300aa1f4402a81fd00c602541d1809d07521d040468760816f00bc3b440af8e9e2062046c4a113a9021e06580c9018e021c006805b054a0e7203bc0ff0191018e00d877700ee02dc01781fd03f21cec03183a3138d018e3b483a30eb20f4c40c86290c4612e4232846708e218d41118225015e035c04688211526063c0318104816f01dc017805503fa1f9404783a907b202dc09181c10bce16945888798816f02dc1d485710f2e2ec447483a3023a097c4ac8790816f00c405b407780aa07f403b86cc816f0e8c04e89c512f101de01781fd0da607f400d86e103fa159c0fc86b10a7601dc1d186c680ef01dc05b863480ef01dc05bc623165501de1e688c107ee080c355403b8a52238200dc02f00361da200bc0b1015e034c06b842500d2005c03b82f50075006e0fc873b00aa07f401781b30ace006c34f875f02d6080405b8827037a148c29285e703ca1aaa05bc4f50362151c34586610a7e118c210862707ea0a74355401b80aa07f4017875f0366006c1128aa10bea13d444b401b82d608042b3801b02a22b140e085230a4a179c2318a9307ea0a743bc401b82d6063c4b081630a92124432c866109be118c06980d715261094078801b00c60c5c17a80b6840f12b446b4205898a1eca101c6350bea088c5d3842083cb118c47d41b383fa023c35340d5811e1ac205dc4c50ea1021616182bc805f01540fe83a7073e02ec06a8085074e0e7c1d2805503fa023c0f285a30fd20814103802f0eb61d54292854716422a8432c86570cc213ec0d984df0c5a29a42d280d7015e018c08285df119e0c7c1da402f840e08142d1808f14e61dd43a38765103218843148a6908ca11c405880af011a00bc08285df0af20c7c30841e5811e07940b582230eca17d4311881881ab02141cf83a70ace035410183dd012a29cc3bd853708120a74100809507ba29cc02a8765012a144440c420383ca08042ce875c83cb023c3ad816b844617d42fb85e10cb617f206ac3a703fa0e7c02a80bb8d3a1a7c1e789cd0d5102161cf83a700aa07f40fc80850d5e1ab435983cf15f902161cf808515ea1cda042c3a70e7901560fe81e500aa0e7c5bc81f903ee02744ca405583f207f40f280d500aa148c29d853f010a02ec0b582f9060e20dc34586a5040621e424e83a10d310c1e17c81f903fa03540f280550a7e02ec385869707b2199217cc16b03f207f402a853f0f0a1a842d1870e82d707e40fe82f90d56015429f81f903fa0be406a81e50a4602ec50d871481770be43bd80bb0daa1e1c2d1872881772ccc39e85570d51021602a853f0a7607940fc81fd01aa021417c80bb0d521a741ea873081770be41ec835f0bea1cc4296408580aa14fc0fe80d5165a1a841ba875680ab01542b98369010a0a4c1fa81f903fa0be406a86ab175a1db202ac05503ca1dda02ac05503f21cea02ac57306d2021414983f503ca07e41d7816b0ed20f6430788fd0afa108c0ce84dd040e01542e480bb03ee27da0b5c0d512890216183816b010a03540fe8913128a07f42b9840d07b20f7c2928369176a1d341d081d10c3a1d0c12f832f0ecd103635083d70a4a0da45da869b0742074430e869904be1a8c197c4a30ccd0c1e0b5856d0abe0da40fe8085082a262c28d842f122607e417c80d50ae60c1c3e1832f0dae0f5436483a103a2187435a825f0db6128c222432f8f860da41ec83dd0fae0e840e8861d0f3e097c3fb808f09461912183c16b03fa07e417c80d517da1aaa0b5c1fd010a0fd40f280d50ed62eb4354408583fa172c04283a103f207940fb816a81871d341ec869a810b15cc0fe85cb1092030c1b4839d03ca07e404281f7081902161b481fd0b960e742b98235159e030c2b6855f109217ac12a898b010a2d845648057008e) (q (ReplayFast.packedGroup 6 0x19642f080d4800715040fa813106b60cd409885290a86196431f83a107622cf405e83c711b2000c1ea86fe8763199c26f894f16cd0cd6098854103ea0cd41adc745096e00c44d74335874200bc333877e8627026404b8600817b04c429485430cc612e457686e680eb17840d8835a805f14a421884c30179007e09885290a8619642f08313003e0f1c03a83cb176a1a5c0f486bf099e0164196802e862704c418985290a8619642f0839f1042022c30e80c2862714a42a186590bc21514123c4c5032f2084045861d011e1af206ac0d51041056629481310ed21d64299811f898e1ba2069c5f10fc501d655387e301a61f7200fcaa71645000e09883c70a52150c32c86490bc218fc42988d915d6007c2188821023e1824123807500060c4c2ed8335076212f425f819702b10ece20c83b28d5f0ab44d746a3898a1c7a350c6af0d71195635086dc880b0f84202441f8a12107a0edc50d03b5184e0fc8b52837b01ac0de4499854e12622fec5070c250dfe28685fc860f12b4183407f86fe01fa2c1c5370ca90c6e006831a881f16342074507886e141a1b2c3651545157e2af855b171514ce1ea8544811b064404644ab895614ca24cc2bb0b050cc6004804700522b0a050c49905c6016c05083308d2304c43d789408bfb146435188a089c7016c2fe432389c60c8a345c5530d1519d636883cd07a61b5a323c64707ba0f3c34846478e420f4c3474619826225022b3c599082e2e422a3c3ed170601ec5de44df8cea1f62252c0570c310d562b1856703010d2e1e7834a826304c41d0835481a71364069449f88061634427435586aa129433386c886ab006c098849506aa29dc36087c10d66173400d85290e2105d60ba864686ab0d54333849e833f151c5508659033e137c5798188894b12943ec46b394ee1acc58e46cd87a61eb2357c3cd0d751a5e34b86ae893f006c24f46c98036129439546c386560cb417a46c1874a04c235fc4e903d11ad60d886aa893f127c39746b3861204ec18346b183621c42357c7b307be1b1a356c2bf07391a4e3dd87b107a21f3a017c333005d183e30783690182283a346c68d07b20f7c38e45778aee1b241ed86be8aef0f741ef87b6864b0c942bb468d8d1a0f5c34943078a7620e2098c307026119861f086608d570f7404a87528cc3142433046a989a603c2352c6a5177e1af2352c3df07a61ef2351c403180e24b2350c52914351a7e58e875107ae199234dc8f910da26c415a89b6895326ac4d682b314910c1e183869f092a12a400d8435142e047434d46538a3e133c5fc45798af202fc20186528d3f12a4376801b0e2e0484464469d804a2e0a34dc8c90e2d1a661ed87508d2f0f741ed86bc8d170da45a24675836214a457a88270db2022c32087c51252246a333c5290362024c413437b8a3e11541bd46618a2a100c60682f68ba707f4455450784e62f9a1aac49f0fb90b7e5cb81f904750216011802701d5006e00d83a100360e94283801b010a14e42a882df0a3e125421a8a77053e0e945ae88870272210c57f8833059a04742e984c10ade2b4c2e783548c8b13143e445eb812e02644c645898b9e21cc0c1401b8262021429c855105be147c21a8b5d00360d842f58589025709d40954589886a125457f821d145616222fac27f17cd006e04282df0bea024c5d18a730f3a0f6c2c68beb081e006c3a845f589521e4a00dc4090b1a147c2678bf9069a006c42781fe8b9f104c2e745df8a3e1f9c21c8b7a81ef0fb42c98a8c810b02141cf80f686970f6c3de40f781ee127c3b940f785be0d2c26884a9010a0b7c07b87930f561bb40498b0e86970b7c24a8435095202142ef80f7892a0a7c07b87a1069613aa2efc7930f56024c2928b0b05ad01fe03f809e810b021409883a1010a141a2e9c00d00122a6426886448a0f127c3ee85d30ff104c6254849f0f4d021616f8085026203de29e8495053e221c09c82cd108603dc4d1413182620b7c20a851f092a10d450b812909a22e141b080b516b104c616f84350a7a147c24a85f50bde2a6420a83610b121174015813116b20c5c28345898a3e125410e855b0ade177a113c2270b1117d616f8435092a0b5c57f855b082a09d443281b5025510562a083ac86ab1ebc593412b886a0a142fa408585be10d42a08495082a04ac268866114ee02141aa85c50f41198624a843509a208741a7827f075904ae24a82df082a04ac53b83550b8a0a7c3d0441586520cb43d0412b892a0d3c26788d7086a2f9c015812b082a17145f84405880a10b2322c4951086180410e4639814e07aa1bdc37b0a3518d65b0866a8c5f145c2848a9d03cd080e5b080b50405103e29c8217081e0a7220ec4c505a61072313c11703011886002804e8c3f0d841ce4331922e0cc424c461983f60f9c05f86119432013c5de460f86d223b22fec3f5176e245a24cc36307c612622fbc5210aa60d8c28d45f58a42298c5ac41db8a32076c1ce45f3802e061a0c2c18103660612241c973172a1b0220fc51509060e721fbc525079a0fdc20f45e987b62bf22efc2fd03a1141e283841485bf129416f44018dd60ce444142df8a820be41d285de85b7100411a82db16060b7c56945df8fe6150417c85d307421f622e9c3d515f91726108805c86d70dac5a245bb83fa168e02483f301cd165e2c981688afb) (ReplayFast.packedGroup 6 0x2fac5458541096a0b5c12882890012089402987cd04be04c40af819702ca1c22112c3e10d3d065e292865d0cb2188c0cb41e3845208c40f1421f96f22ee460140dd81ba1a8c098821f044a09e44a04225844a183c18a422582620374351821f04490d6613c835e860b163c2be42258e3e1c9c39983d712bd087e1cf80dd0e4617a438f41c987e220ac1898b9881bb03743b4875107ae0f1a06fcb1d0e02203437940dd873e0c54001821f09a2147c1db81310a52150c32b85e3016a03dc32c862303620894542858f060a097c41585150a2e142421c843510ea037406f8533011207242bd43058cca1a42112c1310a52150c32c84d103620c1412f882b085e10d411284fc860b04c429485430cb2188c1ac8304844b04c429485430cbe0fec112835d0fc60fdc3d942258fe208943f54305860a1ef21acc1310a52150c32c86230c5a197c1fd83f706e61f9411287eb040e0d643cc43f7826214a42a1865f07f61f543e8822507ee1f741038b368ccb08141b98b1a8c5b1fc41b987e28a67134421c8601008a21d21dbc21f076e1f041e3c0bb0cc90ede18a83e70aa6134428f88610005087e10f83b70a5219fa1dbc21f062a0edc001421f82621ae410f8b1d0a5204c437d85330e01087e2a0831500060f1c001859303f615040f9821e876f0fb40fd85290262150c35c86590c4618b437986fb076e1bf21e3cb8f0b7207cc1fe43b7876e2d0440c435b8eea29542a14315862a0d6c18a869702621aec10283c68d7714a409886bb0a8619642f08ba103c91aee18a86970cc91a3637d8ba10d0d0c561cf81310d761a3418a46bb8a521aec061c0c3128108062568afe839308040e440a19392028235dc6a3098a06c45c986bc8d73048458446b782c21822359cbff0bb5065e0cb84c70dde0dcc26286f0841712d410546af863e16c61668744877f16c41df866886f70dec1fa45838b060c7a08dc51b0236298a34fc25b047a031402d82e285ab0cb419582d4857b0af43c5469b84e602f212cc10f04b1183e29b8b550826183a0bac02302e919fe58e81310f5e151233ec22b0af5071629b83690826060c274858306660712124c08b01a7034c124467b842a0312333c05b0189198e26187fe8847292c3578a4684c7098c2114073876601ca307cacf0c1d094e2c38253087d195606480fd01fe0a72182c3730f65012e4e88981015a27b201bcac3004200dc025830500b22a3a0cbc5450a86248432c865b032d170e56d89408123257c1a085450b86149c3f687df01221b7a1e9c65507ba0f4c37b44a387c60e8425146558cfa0f3c33f43d58ed20f543ac42d38f1e0b4c3cd4649933a0172186cac70619138e5778baf09c624fa2fdc9830bf6280231fc553111d18f63ff84c90f9518265f1818084c7098c3ed826104ca1f1a131c26304ca1ed22fdc2ad14050f661ec87b8897312e44c145f1883e0cea2edc2c5073917465bf817e892f12dc24b4511896e144224bc2f902ad11d61c78acf0bf50b96172800d05cd0e2e23a838a86d722d450841e983d20cb435f433b93de0dac00842a385460cea146c00d0519018e24b80630475173e5c885d08b9b0d3c15a44df89be1d122bcc02b0515144615a874489ef0d3c18f44bf80520a32030c061138112e625f8a06885310a41a684d4863f1a6c18f419b9376267c25d89be832b298452e84bb146d000600081950552066a15ac4b909ee0aec15a89a889ef26bc15b8a46895312a427b44df918a137c46889ac81e3133c07844f7935e293c1588a4a89bb0f8426e44e5867e1f2a26fc8b1055226a225fc2b7140112f609e81e68973293c4d682b91489120e31e80b0843f08fc11c85ed043d11ce2a983e711550d2e1a58b468883180431a43df850a02641fa4249849223d2174c3d707a20f7c365424984fe0fbc2678b771586008c1248be10096016403782e90c6d065e0cb86cd0d6d10ce21983df07a219fa219c67b07a61bc217bc40f0a720f8420182f7093a0ccc17184dd08630034062441987a60f4435d43c196fe11121d8c5cf12720b745b5435996c60d64533435b8d2a2bd439143158d46250213cc71b0e49091e27b8376844b10cc26c8472832f131424141598b1a15e206ac5410969034e13f83f4817b133c46a8bce80eb0d8c5b78916803f048c57140198cc612e457640038e22034c09885290a8619642f080d5073e02f400c80d3000604c42a081f5141201d41d684ad003d04ce21a886480eb14a42a186590bc201d205ec0d3026202f200cc0d3000604c429485430cb2178400c839f01ab271c41040198a8207d429485430cb2178400c83ad00eb091c0994019941214a42a186590bc20354220866309720a9c03a82c905960b142628a01140e260c50182250032090c0358315078104ce29485430cb2178429488230b9a1b4c1eb819680eb14a42a186590bc220844e38ba504f2195421985290b9a0f2c03a40d386b604c429485430cb217840698aa7162a1bea069c73b02b20d6c001851f07da07f42688133026214a42a186590bc22a9c069415986b604c429485430cb2178455381590a2208143e085cc86b70e7c00181310a52150c2a081f50cb217845718821023a022c47a835b0d3e1da21adc3f103fa139444e402f859612da001c003005e199c3ec4003873e000a19ac09d138e274a05ec5290a86))))) (q (q (q (ReplayFast.packedGroup 6 0x12b40a789ae81ab00242a08063026210d406e851f035207dc592834b01be2bfc3e087e707fe035444440df8262018c06e8b250a3e10d41a584150fce16fc1ff80df159e076c14c40df8b7e0ffc567824f05c603541998a8281ab11fc0ed40ab87b609840f1406380c604640fe84d1001202ac415843902c2061c01fc181007e06b2055c00901ba037c13e851f0a8202ac06a86008157037c055811881ab142406a411981be0e8408c415f8242287208cc19f0262046206fc063001203742a081e501be057c0e482850a72147c25a8a1701aa18020afc0df09a2150455d806301be15043e681fd09a209e45c540df8a8212d406f819f00c62c7406e81e50a7204c41b9828504ea2d8410f831b0c0217da06fc0df033e2c742a081e51576082c2b1856f0b121a4206fc0090352150425a819f00c61f340af825f03ca04c42a482050cb6037c0b2863116a9087e3a58940840b1524339869083cb067c03180090a8216540f28205033e04c4592874b0262018c06e81e506360f7c30085530a9219642f0866b002a08460d78ab307e908161f884d103fa12d418a41e58a82067c004813100c6165408c81fd08e61ebc2a486590c4613444a0866504be2aea0cfc39f074a018c0988541033e134455d84d103fa0fb4545809f04f203aa0cfc759163a1a644a040c38ea20f443b1402180421ada031c13100c6067c1cf80c2833f15542608009163a191426280170a4e07943be808f033d035605381f701a9078e1af865909e6150a031c13100a6018a04ac53f07c2300410f40538aaa0252004c0090742014a0b9c51506262f2a029c17309a204c402982890f8202ec4a04173801204c41d281198f822c9206ac5150a1e05ca029c00907420354098805315b62bf410240d5874a0022055c82b0592285a04ac20506b602540f24015850a09d42204009802a07ec00480dd0262150410883f10156134455d828504ea04640b78b6103c6029c06a80b50265035628f84b502ae08c406a41e38a66004450b825109690466268818703c612d408c40ab8a82005410880090156037211cc3f1013203aa055c0ab047201b4336804f013223ba11cc5ed044b0fc40fd8bbd01d6077e04b80cc81570f7c11282751576192c252822506c609d418d83df0c020fc423a825d041614f455d85630aa605740fd851f01562ef41de823903be0e72112c3df16c2177a055c31b07be18041b1855307e2147c1188bbd076a082c29e825116b202ac23a8225077a09721b3c621012108462a08211002a0d741d6435b86b608121aec4d10513147c11bc0b501ed084658e813104221f044a04211801200542dc8b0307fe102c552809082370fb40fd8610802b002406e8211086a046c0d2882b002a08dc0f1c4d103f2061c21a882b0a7a147c4b4827516c221d455a80b5022e0df40f14237823613440fc8211086a20ac00481a5002a065c0c3411b963a04c4061839f023508460048541046e13440fc81a5157612d400a8210846f08dc098835c846f0e7c2a0811b09a207e413c84b5042304640c3411b963a018e09880538d2e2502004c0dd001210d402981fb00c613440c08189105601140cb827516c202d4335406380a607ec2a0811b00c62aec2b1823e80c70374004812b00c5046e02980dd0012018c2a0812b1576156c2b1815d07e207ec29e84350a3e08ec0e58211039e046a095c435016a04ac0ae82508237046c33c83671431018e029854101ba00240318abb075a15bc2ad81fb086a147c1fe85970396084433c8a6d16761f9c066406380a6147c06e80090a7a105454581fb07da0ff42cb8b3b0396027c5558063004a16d2029c0dd001210d402984d103f206040c4882b004a065c13a8b61016a21920cbc7cd02c1014e098805306b9028605083f480a70e7c02940a5816a15d2029c0dd0012014c0cb821311061bac11b88d708f60e4c0524197963a04c42e180530b26065c12dc571047d014e06e854100a62fac1d64053963a014c56d861880a703740048593032e156c2b7857100a62bfc11d81cb039e037433c85930a7a10d428f825b0cee0e2c249425b871210b2128c1b517f5089619d80110a320a841ce4053813a04c43e6805308ae057c0b28a1313be27940a7897e832f164c0048435163a04c4104825f151608940cb85770c3100262a0825b03f6002426882508013096c2a080dd00120a2458e81310a9212d432c835f06e60a141da82d70c020c6c3a543b58ab609d414284530c690a260fd83f10b260ff42cb81cb03a6073c0ae84b5062a0a241b9c20b0a2a17ac5e542898ab6147c14284530235096e2a0825b02620a241aecb1d01850c5628f82d70a1e15d2144c39f001109e625a8abb004a0a2212dc4d103f209460c084b50612058206ac62f05ad002620a8541001212d406e83fd0b2e073c2a6409187da151c2914051814e087a004c54101ba002406a809d04a2082c284851f0ab6134428a8bbb096a15bc260859302622fac0488051085a0e4c0e340918262059404842518a820024105850901aa15bc12d85cb043d02462198090843f0f841da40d580120354107400981ba147c545800903f60fb41fe85971676072c0e9809f15561a742da40098f9a002426881f902c20602004c05315161f342c98131001215bc22b821f02be05942198b24844b0f8410f400981ba) (ReplayFast.packedGroup 6 0x5ac05f8187046a03141938b8e818b02fc0f180c4817f05ac20186eb160602fc119824b172e0ff4126853103e509362018369160605ac05f823303f21634375824b09c22e5c1fe887d049a07ca134cbe905c509362c683e10aa614741d5834a84970f8416d86c283c70f841498490818b0f84201858d02d6061c11a82e3001a031402b81e308ca173a0c3c50b06e219ec14e416b83f2100c2c683e11142092c0c3836f14de05aa119c58d0b2e0b545cb420f8c2a00220cfc19f0b79081e0f981cb15ed08065c8859c8353009c27741a187a61ae432341838a3e2b320b6c5f504fe05ca08dc2f502360466285811882bf04d44ff413f91d22ec4255802b0499044e47482bf0955035609680d50e0607dc08940d5827e03540918b3d09e104fe09880d4822706a40d0815e81ab06a415e812d081607dc50e407f80fe0c1c103855b1662147c21a83a90a76080413780d50a320cec09c836d071a0d1c077c1f3113903565ac80ee80ff09a45e180090752035403f83a10f7d035628f855306d2035408984e711fe050429f890282270da42a985370826044c0d48233060a2a22089c9030a99035626b80550306158c16b8295087204f42a6407f84d22f0c00483a900fe135c02a8113035203542cc411387522f0c004807f00aa14dc26b82690a9a044c1688141039e084c15e89a11472054c50e411387522f0c00480550ac6163c107831703ee04fa03fc26907522f0c004851f02da15341768141027a139c29f84e9000e002c0078439062e044c2a88305067226342208abd0ac615bc2b882bd053a155c0e7807f1676259c4f1416d978600241d48269035205b427488ff0282220c1b942ed85da0c244df814f144d0c260aa815113250c162c7814104262f22176ca3b134a054c51040d58352220c11580d4852b06a454e85990456263a134c3a9178600241848017142e13442848435027a09a414a818100da263c11984d700aa065c0fb4233931e23fc18284e7046619f214ac16f0a9909a62688309002e2e2a12dc1ab04b504fe1c4813e832f159c0cb408981fe0224008401d852a00741798268805b0bb4016403180621d121b5c5c101610c7642e885b0ae9038e28f80e284e7064c1db89c704e50c1647f83f70a990a264ef897f028a2782139c4d111ae064c1db809d04e61d14250877284e7134446b89df12fe051454e89e08327147c0c981c9816a29d20c9c64103fa168c03d81c900920a2418285590c8207f42d1807b0092147c18e812704e62fcc2e3819314f20f2218ec64103fa168c03d81c906ea0c741ba81fd0b460c142ac81c90a3e0efc5bf43058ab219040fe85a300f6147c285850d0a1225ac18285fd1056152c13b8b4509690c7657280cc860b0c1432081fd0b4601ec024812704e62fcc2e38a7901990c1632081fd0b4601ec0e4804905131114423812715ca2fcc06641c983920c7422d82d90b8e0c9c28f804903fa19042d1807b024e2fcc14480cd00ae02d414b41c9839207f4024830507390c7628381fd0716190403d85a2848f06fc32185e708921184123417b816a05ec09642ef8d8a09d44b3429388060fac2c6850309fe0a4c14e82e181fa0d345c74245877a0b8201cc24505de0c7426d80388113145428b80888577001c2d742af86d60aec15982af130d0aee50682bb1309106609688cb0817048c20544158bda08ea205c1210e0910162a0869b00110ffe0fd851f0aa2163c07143fb823a290a1cdc39b160215121fbc87f09d106860d0878887e70b3c207805c83e3072c0f841278252049c008436b86d626221efc51b01070434041426b85e6090e15485ab0c062afc12181cd04d611a45fe43d982421be21ebc02b004a2e2a1a1c2a906850f460c98ad2851b001414643c7895e0d4c50443b784fe2f3a031c8f500c50ed62b286708343068438143898712210a1cec37d0739034606889f8873b13445c5438b8612004409485fc871304f4199428589a204a41428aba86fb134421c812704110cce29f8332839309fc0e44377836e266a1b9c803100a1fbc20e87ca86cf0d8c2a98521160e2c5a1adc44f02e5038e1f980e2869705ec2e8430d861a0d3a199c1b7170d0cbe4e4836485cf064c173425b8ac6096a192c3f101320cbc5e5431b8ff60f5c3e542e98ff613943d44211822e18220f2c2e9042207941ec42698bfe09a218acbdb156a2e0211cc40f069901160228238860b01240fe83f30c820c1407342db8a160b6a039c53706c201ca189c1f3047d0c1603d809e85fb09f417e428985920b2c16c427d801e25d20bdc17b16f909e657c890701c9046e08d8367019909d62618b66804300845c5425184ce0dda10fc01b1281084617486a080eb0f8c03a420b8aa20c12102c43d04a107961e6841883c7164c20241db833a0c920cfc43115a5065e29b8a88830f2b845444165801205944948b6682cb00243b7412b82421c0a08cc3ed05b6192206ec5e5089503560a0898e807f07ec31f40098a820374004806301aa00fc21a8969105609d45b08b65026500fe031843501aa20ac26882070012005c3e68b8b004a065c01f860881ab03540988b1d023204ac03180d50262152432c85e101ba10d429e82110bed04ae03180d50256037208cc39f043d037e0988b2481ab018c06a84ad0012150409881a903ee288c51c854103ee)) (q (ReplayFast.packedGroup 6 0x16c23e854c80b712bc2a6405984ae2a54243843e801f0d8429f802907460004260855b09a619ac1cf852104ae11d4010800f087a045c15d82a502fe016402d82250359003e0088097001d008604c800f82ca0794174842b0ff500060008017002a0e8c014853f06c214841c280210cd6003c0508a95087e11dc243838305f202fc30b81610c9e060205fc1cf01cd0286000853f005207ac010866b1736005c2908383045a15d2007c029004219ac00080170a42003c21d83830aea02845cd853f005205aa050c021005219ac21d800f0279008600a83a3092d00061c280150746021c00083970a1e03b40ab81d517020d4a000c001014e14fc00b83610a4200841f78c010196026a010c0a1004102a61a780be8003021c1cf8397072602a400085c701a1039e211874481a30d3c3574001872e00a429f852101a201240b382e700021d12068c3f1002e03ec07340a981320fc405480a7002a00a429f83610a42154c2fb868b046a245c56c887d022e17ca065c3ef0661021e1888015816a0e8404384d10196029c00a80d08197005c01480b50cd6032c21c8361030614fc0758381115605ae09e8127845a07aa075c3a1010e1344068c3a31575021e01480b50cd611541d0843706c2060c07580d107ea049c29f808706ed03ae22a817281a3032c1d181f7005202d41b0818309a214fc29081e10706089c54d81ea81970e84290853f00520d8405a8183088e029c3358439086e0e8c1428010819310fc12c80a1800e0842014c3a30742145c01480eb09a208744b480c9073e06dc289834f096a02840fb84410542137a050c0eb0052145c2688209043a125408e80c9073e06bc1b080a11796022c0658b8d063629fa065c5490cb217840df40a181d600a428b84d104120e8410e8969092a0474064839f036e06bc00b83610142026c06581d101a2159410383b481a30134521834f01a103ae1d183a101d6032601481b7036a063c06440eb81d60e7c0b5404b85f2012a0e3c4b70b99063e02388f30022026c12a85c6819300a40db81b50a2e0d8402388f30022026c12e85bb05ba0322014c1b7036a144c0148011002a09c4136839f074609f40b2816b869e12dc17482f9142103ce3a287f514521f1a075c1af01e500a60db81b50a2e005c1b08969073e011c014802b04f600941eb856f074607c407584e302ca2da4068c2e901a21b82023c01706c2134c0238281004e2e2a080c4b7056902fe17c80be81ff04042ca40f380360fec0b240c9836e28cc5ab80cc817f0ba452740b3863e1d12025c16505d20d3c51289bd028a28ba005c3a10746002c29080bf03ee09342fd874480170034002800b002e1484064820307462f6c05f4035831e0ddc07f807f08360ee402581b7014e185c29f81eb031e0e8c05a866b0a4200d4118845302d500d6025818f06ee2ad405a81b70cd60e8c05980a70a7e03cc1b3803504fe05ae17c81c6806b097c0b282e9006903ce0028017019209fc0b584530c1103260058bb309a6061203fc18f06ee03fc20880c880ef12a43a2404b8592094403f853f06da029c35683a105920b1c128818f04be03cc03b8377077a10441dc83a5075203fc02e80a704c20f54025830b098218644b3862b0fc1012e03681c70096006c4b3840b11250986005801709a6010c5c540778a7e0db405386ad031e01dc1bb4251800a002c097800d000a002c28f8455040502fe05381b7001614fc05f424d86da06dc19980ed090d092e57e8b22848f006c2a4401d8126007211ec1af037508e6200858f05bd08ce42b88590ae908661358064836704240d94147828e25f206ec0dd15d5023e04780930d1d08061ed81230992099c12341f185fe0d3a0f1c2e3047900de197803683b30abc3a240f183f202d407841d7823a022c47a8008834f0edc5fb83a1096902be0578820803b0aa400e404583fa01120cfc3db04a1061e0fe8b5282d7154c1bd408780ee021a0acc3e507610466130874481b7147c45740c181261034452405780ae0464201858d14620da417088a080af046416784030b1a1374518853501820bdc02b839081830464201858d146214d402b83e10182127c06d8519046a22844ce8159069a076456788e281b7036c08c8535093e015c20185bf02d608e417d839882d716fc08c849f01b6100c2c68a31059e14d42a984dd07a203f42b684e081b716fc08c816b0a3e0f8420183a70b1a28c4167853500ae154c0c3849f0ba6069c0cf8239081e13741e88acf01b607c40eb82990aea1164444419f833e061e08c816b086a14d41bf85f7013905ae0b581e3013a0d8c0c341e382d6067e02b8218830f0464201858d146214d402b8391114105ae2078b8f069a05ac55b8ad30b7d05ae2018119081e2e3c1a682cf09ba036c1f9806f02d60f845e685350aa614841b1842905fa17420b5c071171d046e16b80d4823307a45c740c59052258c1568954817f07dc25e4057818a2e3c05f840307c2046402b85b7033e137201ac7070f961b845a78034823302fc10040c5971e100c0628597125a01c408c40c5971e02fc20186eb172201c41fe80c50b1607ca062c5bf03f602fc2c68403042a13845c885b70cc21bac2bf80c504d217da062cb8f156e2b4a05fc0bf08061bac2c683e100b2016c5c7832706920b54196811b093902fe201858d07c2) (ReplayFast.packedGroup 6 0x400783f1155100061c283a1016a0e8c00380010a42004410d8a9f1596008414b84d1004500461c2839f07420e8c00080110042134c268834f00471d140f98100804302d400783f10c260e141cf801707420d841928097074600042908021069e00944858865004606e4118837d0a2100961d0839f07e20e14007861300420d3c1d18001096a1d140f982b48047000400b83610a4214ec43281b9021a189a010c049061a0b62008c385073e0e841f8800f06c202d41d18007000214840fa8003142a28f44d38745056e0ab45208a3f030e05f41948395071e2f5c51685c6801f0e8c00780d9012e02641d0800106c2148400880210a76242c07688650372043408b83c10be613443a284f500460402010c02100460e84012874480470e7c008800f01b2025c1f880070742000400b8105069e008c54b86a915ba03fa012c3a1004212d400882b4804701c41a784d3061900861c2800e802300040f9400f800202041d1800101dd001e1d185510002005c00380030b1e1aa40078b6d00020d8429b8551002e001c001858f0d52003c172816502620e7c1d08011025207cc5ba8655042a0d3c11f81a5009a2e5c0cb832307660cdc25a8a511496293c52684a9139600b44fd40118002001c0018551002e163c35481650a4214dc1b0810f025e0e843a280070aa2005c00080030b1e1aa40b2839f005607cc0e3400f8aa2005c00080070006163c35481650002001c001858f0aa2005c354860f041605dc00740078a6e154400083610a42001c008860f0c0a0f0408781588023001c008839f074204141a7864103be16ea008c00700220e7c1d0800100420ba40fa8a06804319041c282d88023001c1f8839f0742000429080db09220d3c17482f90021003e2c783f1002e05a411f8279001d004625b81f3149d003e29083f10922036c2c785370aa20e84000836102d2011427a8bcb012e14b430980731721001e00081f30aa2005c003858f0d520e7c1d08020800f0e7c1d0800103ea008400081f50046001c29b855107420d8429083ef09a60cbc007809b00222da430e88f3021e045c11785f2801f07d403d800e800f0e7c1d08007008e0082011c00103ea20740118025073e0e8401084d301950096011839f000207d41d0836105020082011c5370aa21484011851700fa00040fa800e804714841b08abd103a00040fa85370742008c012832f078e0fbc269839f0a6e0e84069860104fe01e45618b890c3e010c53e841706ae18da012c1f505ca281444582d280470e842a881330e8a0e7c00081f50cc600842698023067a003c5af84b8804715442908a7102660e7c40e86cf03ea281c011830116be11bc21586d480470fbc367838708be2b0c4798033011610ac06b86d480430d3c1748a06801f2d3c4e9400b95f60622000c3a10a420d8429f8029002a000400583a3001e0d4c2598156801f09f412c400b800200541d180290a7e005c1b08521016a19ac005802100260e7c0158027160e2c14011828117960b9c2b7800f069e12dc3a282b5063e0e5c0f5822b155d003e0fb8b9b0726031c23784b705f2003c523402186c2148405a80150a7e0d44000400b86c200a429080b50522000400a800b07de15e41b0853f002a02d401485210cd611dc00583ef07d20164068400f935e272c5288a4d13f6018401c400b816a148429f800106c2043c00a8b05025d00061d08015074600a41b08001073e003c043800b11e607442ae866b02ca02a40b2804b03aa0be417480208017021c0078001073e00541d18029004a002c0b284970cd60be41748021069e07545274021883e062c4f589bd015a27d2005c00f004a04e4043800b002e00a4000839f002a0e8c1b0852107de134c140836509220044053805b0042073c02480b5006a17c202dc4d307de00a400b852101da185c354822902c20d52012c00f010e002c00a83a3005200041cf853f06c2148402583ef050200940768333121d0096269853f092e089c31c890e8043062424b82308017021c00a83a300020e7c1b0800b0ade07440f881f705f227a44d780ad13e60e5c03b400b810e00541d18001073e002c47981650c7a03cc0fb8a011412110c4fe400b8702005c0078029002a0e8c29f83610a4200840c4802500b61564005890e80b72d942ba4021802e148401080a5001e05bc1028015045e009403680870052000429f83610a4215643358291121e0a2c05383010092028403f805b0112017202dc0290ab219ac20f805a80ff01fc15140a189020762010c361010e003c1cf80150a7e14842f9802116fd016e29f848d072e049c5cd40218be6143c2a9855f156a0c545a58587150e2d0c185400f802a0e8c2598745001e134c00b83610a4214fc010800106ca0054014866b087e045c0c0811507de0e8c02d83970c9e2e6a02dc05b004300541d1802080b7003c269800111e60d9400b836107de00a400a83a30a7e1484335843f022e17cc0c083010c9e12a2010c35302ad003e1cf801507460d4c1a781570e8a000400a80290a7e005c1b085210cd6094c5e581d1063e15bc12b80c88003003c00084d30ab6005401483610a4200841488b0d073e0d3c04380b28043005400083a309a6003c2578745073e2d7c27b400f8a420d8429f8029002a00042ad866b00b20e8c26084d3073e11d4010800f0c96))) (q (q (ReplayFast.packedGroup 6 0x2432026c047001611a400d8815123a11fc488847b123e2464019883b004222cc28f851d08160594175804d121a11b448a815b097623c2026c069039a2afc30d83428067011c48e8919004222cc15887450ad6147c2b6851d0ad200cc0c4840b02ca0b241874021808e147c28e8049017206cc096890d002620ec0b182188037002c023856b0a3e15b42b48021123201340848049036604b4486830f1076006c0c2404d808e008440a81531165012e2368914809300ac05c402182aa002c41280470ad6147c2b6856902a2203c08480b9036604b4015830f100e061440d801b82220bcc00d80488017008428f851d05f2002c023856d0ad20b04026805500c60cb40258189030201bc02e850316ae0442025c063065a13ac005851f0a3a148400b804a80c70b0401084950a3e140427f851d00c501561608021092a147c28084ff0a3a0154031c4890935013601084950a3e140427f851d009901562c0832b0ac2015444d8ad480ab1474023856d0ac208ec0108495001614042b4805d00de062408d40218016011c01082cb10522474029c14f1195008628f851d096e229a005c00b004100be023814d02962052010c055092a00bc28f850109fe014c038802100c6123c2ec806110a1018e5e98054804300bc02a805300e2125428f850109fe0084031880880e31254023851f0a0213fc2b0851d0a42126c177848f117205a40fb40638bb2123c5e940218a3a07cc0518521015a018c010809c80c7011c0aa88548043006c24a856b0a3e140427f85050a3a14842ec86510042123c0f5807b030e200c235832d09da085c02e405380aa2f54029405580aa229a030c0470a3e15b42b4810903aa044402cc1850259015616580538e8a2f640298bd9008e147c19480551052247413e82a5072e21c402c848500b7052447540598ad6140427f856d0ac215a42458027015a0c7202ac51f0a3a0be2005c02b008e147c2b685210ad204b413e85d5051e0c04005402f8a3e147440b8055005e24c202ac04702aa2412029c0c500a623dc40f405385560acc40d4027804e02e2026c48f0935012628e87ca808f011c234851f0a3a014c0268049101601541cb8393096e0a9c16482cb110a226444888a3113e22540cc80f9064201a42d0813680af2404420405580a613fc02680470a020e5c2474049809208ac446404d80a60134024804709fe14140f3822b0a5d014e024804708d2014c23d847f00aa2234115880b113222a442f8891033a03d45ec82a705920b2c44a889f00d2088a02ac0530a3e147425b804d03ba01240ea804700a611fc493847b1266248c0e1822108d20a9c14d860b15d208341c9892e80a7229c28e804d00361dda026c51d03e62232025c40b1101012628e81f71119011e28f851d0962147c28e849b009a24c411580490ac2011c44d804a808f01340248053126208ac27f8561172e011c02540538a3e147420c404d8a3e147424d81f71261012e28e84e700aa25da024c521002e04c427389770092147c13a87fc8093148400b851f09b209d4400403b826a057c2a789e080732c240eb803a803312d40b64017806a005c1ea82470cb2008c3ac4017874a00d43a2801700320a9c2a883ed0b1a174c01c81fd051a0a1c04f863a80730a9c2a8801707da163400c85d30a82015c207887707e612bc35f81e90b05006601a824700ae003c01c8049009600643c1404b848e0f3c00c878080931f4c37d40398092005c207858d081200e2024c01b164900e61a6884e802f003c00b8541007207fc32980d48073015c35280df002f015c01a82470cb6196400d858d0aa2005c0248165023a012c45583cb0071012e494835f09e21a4a024c409081e16341f5834d085900e60298340806b000c007c0350262047401c800e806b01240258035008a163c00483ff01e208ac19a404b8a8200e42c7803503f20c4a024c039008a00d406d8541009207cc0814049806a069429b858f07660a7201cc58f006a084c44d8238806b011401a804907fe00e45f5803707aa04c41258940807300d4022804907fe00e401bc0d3035200da01cc131034204c42a486590bc200e44a04037899e2fdc10783ef00c609fc01b400f9522003a024c049073e01240258215008a00d4004858f0812013458e803502621fa44a0404d83f60fb404880850c66213a025c59d009300d402481e501bd012601a8045001215440fd8a990bde01243758a3300960fc407484408097011400485410ca2010c0ba80e0809300d40228009023a2c7409885490cb217840dd81b106b1011e14e833905a1011613a876e808707ec2c78572806b09d401a876e8073131c3468b18806b010c01c80350a3e015c2a0858f075a119c2098369008e30242b78044808f163c21a81c4808b011429b851f0aa2087428d80830d59011629b851f0aa211441ef85da8073002401a80570a8200e413b83ac807300241f284cf006a15041ff8bcf041214542848057075a104c3594035806a00241ff8bf7094500d62c7855100720fd422e857d006900e601c804387fe119c3074039960e0f8c06d84ee80230f8c1b18a990bde00443338074806b09fc5b6402987aa0494014402d84ce048c264820109f213ec2248a7b033d00a62658344804b0e9c1ea402381262522010c5850ca1004654c85ef03c5003e35881ba8003) (ReplayFast.packedGroup 6 0x5e412d4003806a0be421a8002802f005c02c4037855a1d1201ac4a10e8900ae2538744804f0ae43a2401b875e033200cc3e70ec5005e1b48762802b03f420a401192f605344ed400f867e1d12001c003100500260018966800f1ddc001c007000600ac022800f086a083c01380150a7a091c32c813106ce1da43b183cd0012006a007c02b00b61d8c01380450056003c001854100220e8400c4011848e1da432d80bb0b35003e013802b008a0054015800f00aa0112007c00f000e000c33a8035004e004437a821e802300d401580370089003e0088027048e19642f0802b00060114098800f023a1da400b80bb04920702008c763004e091c32b8a690006001c01a8011048e196c263859b0ed100d6013802b002a0112013c02700571d6400183d515f9006e58f835e80231a24340852b0d09000e00180070ef1000e00d81310006002608f895e8007000c00d81310cba19642f08045001200443b1802b07ba1ba409081c104921d62008c5550262197432c8bab0d4d00262aa8131008a002434b801100120474352839a8037000c00d855515be0e7c3ac401b808a000c00d80350eb1006e098865d0cb22f14353400380060e943a281310a4a02ec3a880ab0a8a1d6402d80c280070114067819300561d8c1cf84cf0006047c00d87588007002c001402b808a154c098865d0cb21784267802b0006015c3438b150d2900ae1d280450a8200ac20280bd05060124227804a8093011426782d711ae142402885fc8057011426785530a82017402b81f70bde047402284cf0aa604c432e86590bc20da429f85bf00922dc40158451047a013202ec369008a04742a981310cba19642f08095047a19e202dc045006a0156013853f06ce003a01ac015004d005e32e8bdf0cb1003e2a081a702c9001e0038017073e1da2003c017000e003c2a080d500ba00d4123865b0a72005c02a8009163a0d9c02d4055802e0fc42a88541074205b40d384cf06b612d454c8361084e015202ec035048e196c29c801700ba1d8c2cd8b3d006e2c7202ec017001e15041b38165034e035202dc59b0ec500fe01f876280b308d43b1401b879e087a000c35d074a00041d3801b03f60fb42c9805902ca0a1c17c84b704c6282a005c00b046d0166005817a807f002c01f4057801603da02ac00b16b1014e0058a74809b002c3f3404b80162d42024c00b021d011e00585748073002c28d403391ce2ca4371402f82460f62015c745043a0ad42118437086a16ca013c711026200e4022401d87ca1d8a00dc00b0b260722009c2650e89002e009801d0036002c013802b005e2094408881710260634035851f025a058c234851d132e07cc11081c3020e2b442ee81a2805f0524442402b8026011c28f801b003a002c28e891911e2234c482802f123a12dc01582c9121900ae23480470a3a0a7c48881cd0c1a175c0f981c3020d004e00d800b008e147c28e8033025a042c0b881630baa004c015804912322054469883b121a00bc03282f3056e24741218745058a2442024c0330216175401580130a3e04b40b181710036002c28e804902aa0524472883511b623ac03282f3096e090c16288de8093002c01981710216175401580130a3e04b40b1801d003614744128811100e206c017806505e620a42d68243096e0f1440f82a70b4e11e441640338036009e0138033101e05244564033829e050a013c047102a22cc0a288d2803b006c023851f0a3a12c424d882900b6247200dc0470a3e147400d84b1093619bc414891d00a6011c28f856d0ad2042402c401b8a3e009c00e812d0036203c010c1230255006e00d80270096007401080490065012e005851f0a3a0a9c25b8bdc8093147c096804908f6014a024c7450a0213fc16484888067147428f8027003a0354110812d0042006c234800b009211ec25b8033054e01344ae404997ba16c2019c0470016019c234851f0a0213fc28e8489096e0a9c0258191029e22fc45e81cd0446183455f859f0786186c0d182c30b4e06f42668032804f008400d800b0a3e11fc242882912de25dc0a789311196126402481b3117201844aa884b1286009c438401d8042006c234800b0a3e147400e882908f612dc41682c9104a0644153881f00d6206c0e682230c1a2afc1e1861b0586169c0de84c500670bc41fc8830803b008400d800b0a3e147400e895d12c611ec25b8965054e053c49388bf009206cc45c8061128e211449b886b004f0bcc07a808c803b008400d800b003a11ec5ee8745059a0124029401d82c60084234800b0a3e140427f851d091212dc1538033009a00744ab81cd0c0e16a4032814f109a06cc466401d808e002c033802108d215ac28f856d0ac215a40a78055116e24940d98027107e0074119405582c614740f9851f039e075402a886310d206cc013882f003a214202ac51f00aa22ec49a81b300ad01560c880f503b602340f7822300be25441758241165e252a026c04700ce14744b8894d0322088c49581f3039e075449e80f510dd00ce023856d0ad201240c4818108da00cc0a788c6806700cc025c14f119900ce0888191029e230c45b805f0842075445d80f510c5008600d84690016011c2b68569123a246440a847f08f601a4488891f05620084019883b009a06040888905084207544848867033a03d4111805f0096)) (q (ReplayFast.packedGroup 5 0x43c0400789061092001c007075202744e3803112f1000600383a9001e001c00081f9000602d40028591138e004c455800d007e0c6400e400d800e0034009854f0002134400880050006271c04e81ed007a050400b811d12b6046438f87c9006a00ea009c011002a00640d886ab0232004c3e24019800e0014001800d138e07b40164015800e00440028003001a271c00080b503da118c00e80af0e5600ac00a401180061a9a000c007000600340f680050002003c00886870d2a048401280c08023001c00681ed0d56256c0d881210dc9003e0038005000600344e381ed0d8e1c8c41185e70b4a00c405840018062001400189c7000207042f385a5000a000c4e380b08003001c12f8001001a153c002811d02422f3c37d81190de50006010800f025a0014001809d0002271c013897a8003001c006812d000a000c04e854f13be000436280291425003e003800d025a0014001809d03da153c007801917de00444ef808f0d8a03745094011800e00340028003013a07b44e3813b002100660028003013a271c4ee400f800e000c00681ed0dc600bc35a86828007001c1d380050eb2001c00680b50006164400d81fb01c62cf40f6800507aa024c0194003800e00340f68711000618a42388005001e2a9c3ea400f800e000c3148471162a006400681ed000a003c55386fb09a200f40a08036801f001c00c8005003e0ea41a780310232003c14389b2803f000c3148471000a007c3ec40378fba04d41d4834f0062003c4cc40038032001c002875901260ea40014019800e00141ea81fb001a02d40f685910f661c7c04980411032229400c803709820ea43c687c5115618943794041800e00340f6871f000a1ecc049896c805f0014017403f800e00342a78bc304e500f6003800d03da001409f8007001a07b40894039800e0e9c3b4402d8e3e00b43954037800e164401f4023874e001a00dc0070b2202d40294017851200460a38010802b001c0678005013a1d22006c007075200c44c1400b8126008c1b540098752001a002c3a3000d000e1ed811906f100061cf8001074e0022000c08b000600042c983ed03f6039400a8b83085a01bc1d28ab10016015c181804f000a005a005c55b0015000e1d381fb0b26022c5c1801b00da08fc0f9800101160fb40fd80e50b262e0c00d806d02d208fc021815d016a015c020803d03a6072c1dd80390b8a00dc0068245074a0e3c3268002806f180426a401b81162e0c01b83a703f60fb42c980b5008e0112001c0030035011e0f984070b9100de000859303f606ac11d401b89aa11340ca819b006e02da00bc01b002d011611f804700da) (q (ReplayFast.packedGroup 1 0x24c3ac4001801200e4011800507aa00c400580b1000e000c2d2833d166e17e400087b303260032000c00115da1bea006c6410cd20b6412784be8003) (ReplayFast.packedGroup 0 0x50002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18471 : (runProg 6 (evenMask 217) (s18471,get4 s18471 0) p18471).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h16 h26 h28 h29 h30 h56 h64 h68 h76 h80 h84 h87 h90 h93 h107 h108 h117 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4409 u29 29) u56 56) u93 93) u120 120)
  have u67 := (R (R (R (R Z4410 u29 29) u56 56) u93 93) u120 120)
  have u5 := (R (R (R (R Z4411 u29 29) u56 56) u93 93) u120 120)
  have u69 := (R (R (R (R Z4412 u29 29) u56 56) u93 93) u120 120)
  have u12 := (R (R (R (R (R Z4823 u29 29) u56 56) u76 76) u93 93) u120 120)
  have u20 := (R (R (R (R (R Z5112 u29 29) u56 56) u84 84) u93 93) u120 120)
  have u53 := (R (R (R (R (R Z5581 u29 29) u56 56) u93 93) u117 117) u120 120)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s18471 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5861 u56 56) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1553,(R (R (R Z7445 u16 16) u28 28) u80 80),Z1553,Z1553⟩,Z2429,Z3633⟩,⟨⟨(R u65 Z424 65),(R (R Z6294 u16 16) u80 80),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1756,Z2651,Z4930⟩,⟨⟨(R u71 Z748 71),Z6484,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1963,(R u121 Z2951 121),(R (R Z5295 u56 56) u120 120)⟩,⟨⟨Z1124,(R (R (R Z6782 u16 16) u68 68) u80 80),Z1124,Z1124⟩,(R u108 Z2173 108),Z3257,(R (R Z5614 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6004 u68 68),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1606,Z7521,Z1606,Z1606⟩,(R (R (R Z2477 u16 16) u44 44) u64 64),Z3707⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z6332 u16 16) u80 80),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,(R u107 Z1805 107),(R u20 Z2676 20),(R (R Z4972 u29 29) u93 93)⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z6532,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,(R u7 Z1995 7),(R u126 (R u121 Z2997 121) 126),Z5465⟩,⟨⟨(R u20 Z1193 20),(R (R Z6829 u28 28) u68 68),(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R u108 (R u107 Z2270 107) 108),Z3328,Z5693⟩⟩,⟨⟨⟨Z288,Z6066,Z288,Z288⟩,⟨Z1659,(R Z7736 u28 28),Z1659,Z1659⟩,Z2560,Z3780⟩,⟨⟨Z632,Z6376,Z632,Z632⟩,(R u108 Z1849 108),Z2772,Z5013⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z6592,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,Z2052,Z3071,(R (R Z5524 u29 29) u93 93)⟩,⟨⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R Z6936 u16 16) u28 28) u80 80),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,Z2342,Z3433,(R (R Z5735 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z6176 u16 16) u80 80),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1723,Z7832,Z1723,Z1723⟩,Z2608,Z3863⟩,⟨⟨(R Z699 u80 80),Z6424,(R Z699 u80 80),(R Z699 u80 80)⟩,(R Z1919 u69 69),(R Z2850 u56 56),(R (R Z5054 u56 56) u120 120)⟩,⟨⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),Z6644,(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,(R u121 (R u107 Z2112 107) 121),(R u126 Z3200 126),(R (R Z5561 u29 29) u93 93)⟩,⟨⟨Z1388,Z7105,Z1388,Z1388⟩,(R u126 Z2377 126),Z3564,(R (R Z5786 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5958 u68 68),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1574 u29 29),(R (R (R Z7451 u16 16) u28 28) u80 80),(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R u107 Z2433 107),Z3645⟩,⟨⟨Z436,(R (R Z6304 u16 16) u80 80),Z436,Z436⟩,Z1760,Z2660,Z4936⟩,⟨⟨(R u65 Z840 65),Z6498,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1973,(R u121 Z2955 121),(R (R Z5311 u56 56) u120 120)⟩,⟨⟨Z1128,(R (R (R Z6791 u16 16) u68 68) u80 80),Z1128,Z1128⟩,(R u108 (R u107 Z2216 107) 108),Z3261,(R (R Z5640 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6022 u68 68),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1634,(R Z7578 u28 28),Z1634,Z1634⟩,(R u108 Z2491 108),Z3715⟩,⟨⟨(R u107 Z538 107),(R (R Z6346 u16 16) u80 80),(R u107 Z538 107),(R u107 Z538 107)⟩,Z1819,(R u20 Z2686 20),(R (R Z4977 u29 29) u93 93)⟩,⟨⟨Z909,(R Z6548 u28 28),Z909,Z909⟩,(R u71 Z2010 71),(R u57 Z3022 57),Z5492⟩,⟨⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R Z6840 u28 28) u68 68),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,(R u108 (R u107 Z2276 107) 108),Z3373,(R (R Z5705 u56 56) u120 120)⟩⟩,⟨⟨⟨Z293,Z6084,Z293,Z293⟩,⟨(R u1 Z1672 1),(R Z7749 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2585 u58 58),Z3803⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z6392,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,(R u108 Z1858 108),(R u62 Z2789 62),Z5020⟩,⟨⟨(R u20 Z976 20),Z6604,(R u20 Z976 20),(R u20 Z976 20)⟩,Z2058,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z5531 u29 29) u93 93)⟩,⟨⟨(R Z1364 u28 28),Z6990,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2347,Z3446,(R (R Z5744 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z6202,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1734,Z2613,Z3873⟩,⟨⟨Z703,Z6440,Z703,Z703⟩,(R (R Z1923 u69 69) u117 117),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R (R Z5232 u29 29) u56 56) u93 93) u120 120)⟩,⟨⟨Z1082,Z6656,Z1082,Z1082⟩,(R u121 (R u107 Z2121 107) 121),(R u126 Z3204 126),(R (R (R (R Z5569 u29 29) u56 56) u93 93) u120 120)⟩,⟨⟨Z1392,(R Z7135 u28 28),Z1392,Z1392⟩,(R u126 Z2386 126),Z3570,Z5822⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5978 u68 68),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1585,(R (R Z7481 u16 16) u80 80),Z1585,Z1585⟩,(R u107 Z2438 107),Z3661⟩,⟨⟨(R u12 Z453 12),(R (R Z6314 u16 16) u80 80),(R u12 Z453 12),(R u12 Z453 12)⟩,Z1764,Z2664,Z4958⟩,⟨⟨(R u65 Z849 65),Z6506,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1977,(R u121 Z2959 121),(R (R (R (R Z5428 u29 29) u56 56) u93 93) u120 120)⟩,⟨⟨(R u7 Z1139 7),(R Z6804 u68 68),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u108 (R u107 Z2221 107) 108),(R u126 Z3303 126),Z5664⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R (R Z6044 u16 16) u80 80),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1643,Z7632,Z1643,Z1643⟩,(R u57 (R u53 Z2512 53) 57),Z3754⟩,⟨⟨(R (R (R (R u12 Z572 12) u16 16) u28 28) u44 44),Z6356,(R (R (R (R u12 Z572 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z572 12) u16 16) u28 28) u44 44)⟩,Z1825,(R (R Z2714 u84 84) u120 120),(R (R Z4988 u56 56) u120 120)⟩,⟨⟨(R Z915 u90 90),(R Z6562 u28 28),(R Z915 u90 90),(R Z915 u90 90)⟩,(R u71 Z2018 71),(R u121 Z3045 121),Z5502⟩,⟨⟨(R u57 (R u26 Z1239 26) 57),(R Z6856 u68 68),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,Z2300,Z3384,Z5711⟩⟩,⟨⟨⟨(R Z297 u69 69),Z6102,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u65 Z1694 65),(R Z7766 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2590,Z3830⟩,⟨⟨Z657,Z6404,Z657,Z657⟩,Z1876,(R u126 Z2816 126),Z5035⟩,⟨⟨(R u20 Z983 20),Z6618,(R u20 Z983 20),(R u20 Z983 20)⟩,Z2078,(R u126 (R u121 Z3151 121) 126),(R (R (R (R Z5539 u29 29) u56 56) u93 93) u120 120)⟩,⟨⟨Z1373,(R (R Z7071 u16 16) u80 80),Z1373,Z1373⟩,(R u62 Z2356 62),Z3458,(R (R Z5765 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z370 71),Z6226,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1743,Z2632,Z3877⟩,⟨⟨(R u7 Z719 7),Z6450,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1935,(R u57 Z2939 57),Z5260⟩,⟨⟨Z1108,Z6686,Z1108,Z1108⟩,(R u121 Z2128 121),(R u126 Z3208 126),(R (R Z5575 u29 29) u93 93)⟩,⟨⟨(R (R Z1443 u76 76) u90 90),(R (R Z7200 u16 16) u80 80),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R u126 Z2393 126),Z3611,(R (R Z5836 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5992 u28 28) u68 68),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1600 u87 87) u93 93),Z7500,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,(R u107 Z2446 107),Z3690⟩,⟨⟨Z484,(R (R Z6322 u16 16) u80 80),Z484,Z484⟩,(R (R Z1789 u3 3) u43 43),Z2669,(R (R Z4967 u29 29) u93 93)⟩,⟨⟨(R u65 Z856 65),Z6514,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u7 Z1987 7),(R u121 Z2963 121),Z5453⟩,⟨⟨(R u7 Z1146 7),(R Z6813 u68 68),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u108 (R u107 Z2225 107) 108),Z3322,(R (R Z5684 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z6056,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R Z1655 u80 80),(R Z7695 u28 28),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u121 Z2542 121),Z3762⟩,⟨⟨(R (R Z620 u5 5) u29 29),(R Z6364 u28 28),(R (R Z620 u5 5) u29 29),(R (R Z620 u5 5) u29 29)⟩,Z1834,(R u53 Z2723 53),Z5004⟩,⟨⟨Z958,Z6576,Z958,Z958⟩,(R u71 Z2023 71),(R u121 Z3057 121),(R (R Z5514 u29 29) u93 93)⟩,⟨⟨(R (R Z1282 u90 90) u93 93),(R Z6867 u68 68),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,Z2325,Z3390,Z5725⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z6132 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u65 Z1701 65),Z7810,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2599,Z3859⟩,⟨⟨Z683,Z6416,Z683,Z683⟩,(R Z1893 u5 5),(R u53 Z2836 53),(R (R Z5044 u56 56) u120 120)⟩,⟨⟨(R (R Z1044 u5 5) u29 29),Z6628,(R (R Z1044 u5 5) u29 29),(R (R Z1044 u5 5) u29 29)⟩,(R Z2082 u120 120),(R u126 Z3195 126),(R (R (R (R Z5548 u29 29) u56 56) u93 93) u120 120)⟩,⟨⟨Z1379,(R (R Z7080 u16 16) u80 80),Z1379,Z1379⟩,(R u62 Z2364 62),Z3519,(R (R Z5776 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z415 65),Z6248,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1752,Z2645,Z3881⟩,⟨⟨(R u7 Z725 7),Z6464,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1951,(R u57 Z2946 57),Z5271⟩,⟨⟨Z1118,(R (R (R Z6733 u16 16) u68 68) u80 80),Z1118,Z1118⟩,(R (R Z2162 u44 44) u58 58),(R (R Z3232 u61 61) u64 64),(R (R (R (R Z5585 u29 29) u56 56) u93 93) u120 120)⟩,⟨⟨(R u126 Z1541 126),(R (R Z7302 u16 16) u80 80),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2411,Z3618,(R (R Z5844 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5866 u56 56) u120 120),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1560,(R (R (R Z7446 u16 16) u28 28) u80 80),Z1560,Z1560⟩,Z2430,Z3635⟩,⟨⟨(R u65 Z427 65),(R (R Z6296 u16 16) u80 80),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1757,Z2655,Z4931⟩,⟨⟨(R u71 Z749 71),Z6492,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1966,(R u121 Z2952 121),(R (R Z5300 u56 56) u120 120)⟩,⟨⟨Z1125,(R (R (R (R Z6783 u16 16) u28 28) u68 68) u80 80),Z1125,Z1125⟩,(R u108 Z2175 108),Z3258,(R (R Z5629 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6008 u68 68),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z7529 u28 28),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,(R (R (R Z2479 u16 16) u44 44) u64 64),Z3708⟩,⟨⟨Z493,(R (R Z6338 u16 16) u80 80),Z493,Z493⟩,(R u107 Z1808 107),Z2680,(R (R Z4973 u29 29) u93 93)⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z6534 u28 28),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,(R u7 Z1996 7),Z3018,(R (R Z5470 u56 56) u120 120)⟩,⟨⟨(R Z1206 u56 56),(R Z6837 u68 68),(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R u108 (R u107 Z2271 107) 108),Z3333,(R (R Z5695 u56 56) u120 120)⟩⟩,⟨⟨⟨Z289,Z6068,Z289,Z289⟩,⟨(R u1 Z1663 1),(R Z7741 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2576,Z3782⟩,⟨⟨Z638,Z6378,Z638,Z638⟩,Z1850,(R u62 (R u53 Z2777 53) 62),Z5014⟩,⟨⟨(R u20 Z971 20),Z6594,(R u20 Z971 20),(R u20 Z971 20)⟩,(R Z2053 u56 56),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z5525 u29 29) u93 93)⟩,⟨⟨Z1341,(R (R Z6941 u16 16) u80 80),Z1341,Z1341⟩,Z2344,Z3437,Z5737⟩⟩,⟨⟨⟨(R u7 Z337 7),Z6178,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1724,Z2610,Z3864⟩,⟨⟨(R Z700 u80 80),Z6428,(R Z700 u80 80),(R Z700 u80 80)⟩,(R (R Z1920 u69 69) u117 117),Z2868,Z5216⟩,⟨⟨Z1076,Z6646,Z1076,Z1076⟩,(R u121 Z2115 121),(R u126 Z3201 126),(R (R (R (R Z5563 u29 29) u56 56) u93 93) u120 120)⟩,⟨⟨Z1389,(R Z7118 u28 28),Z1389,Z1389⟩,(R u126 Z2380 126),Z3566,(R (R Z5787 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5970 u16 16) u68 68) u80 80),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1577 u29 29),(R (R Z7466 u16 16) u80 80),(R Z1577 u29 29),(R Z1577 u29 29)⟩,(R u107 Z2434 107),Z3647⟩,⟨⟨Z440,(R (R Z6308 u16 16) u80 80),Z440,Z440⟩,Z1761,Z2661,(R (R Z4952 u29 29) u93 93)⟩,⟨⟨(R u65 Z843 65),Z6500,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1974,(R u121 Z2956 121),(R (R Z5418 u29 29) u93 93)⟩,⟨⟨(R u7 Z1132 7),(R Z6793 u68 68),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u108 (R u107 Z2217 107) 108),(R u126 Z3291 126),(R (R Z5650 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6024 u68 68),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1637,Z7586,Z1637,Z1637⟩,(R u108 Z2497 108),Z3733⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z6348 u16 16) u80 80),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,Z1821,Z2694,(R (R Z4978 u29 29) u93 93)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6550 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u71 Z2012 71),(R u57 Z3029 57),(R (R Z5496 u56 56) u120 120)⟩,⟨⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z6841 u28 28) u68 68),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,(R u108 Z2280 108),Z3375,(R (R Z5706 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6094,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u1 Z1674 1),(R Z7752 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R Z2586 u58 58),Z3806⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z6394,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,(R u108 Z1861 108),(R u62 Z2790 62),Z5029⟩,⟨⟨(R u20 Z977 20),Z6606,(R u20 Z977 20),(R u20 Z977 20)⟩,Z2061,Z3102,(R (R Z5534 u29 29) u93 93)⟩,⟨⟨Z1368,(R Z6999 u28 28),Z1368,Z1368⟩,Z2348,Z3452,(R (R Z5750 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z6206,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1735,Z2619,Z3874⟩,⟨⟨(R Z704 u80 80),Z6442,(R Z704 u80 80),(R Z704 u80 80)⟩,Z1924,(R (R (R Z2875 u87 87) u117 117) u120 120),(R (R Z5234 u29 29) u93 93)⟩,⟨⟨Z1088,Z6664,Z1088,Z1088⟩,(R u121 (R u107 Z2123 107) 121),(R u126 Z3205 126),(R (R Z5570 u29 29) u93 93)⟩,⟨⟨Z1393,Z7165,Z1393,Z1393⟩,(R u126 Z2388 126),Z3572,(R (R Z5829 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5982 u68 68),Z35,Z35⟩,⟨Z1586,Z7490,Z1586,Z1586⟩,(R u107 Z2439 107),Z3663⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R (R Z6316 u16 16) u80 80),(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,Z1765,Z2665,Z4959⟩,⟨⟨(R u65 Z851 65),Z6508,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u7 Z1981 7),(R u121 Z2960 121),(R (R Z5429 u29 29) u93 93)⟩,⟨⟨(R u7 Z1141 7),(R Z6805 u68 68),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u108 (R u107 Z2222 107) 108),(R u126 Z3306 126),(R (R Z5669 u56 56) u120 120)⟩⟩,⟨⟨⟨Z247,Z6048,Z247,Z247⟩,⟨Z1650,Z7641,Z1650,Z1650⟩,(R u57 (R u53 Z2518 53) 57),Z3756⟩,⟨⟨Z599,Z6358,Z599,Z599⟩,Z1828,(R Z2716 u84 84),Z4989⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6566 u28 28),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u71 Z2019 71),(R u121 Z3046 121),(R (R Z5507 u56 56) u120 120)⟩,⟨⟨(R u57 (R u26 Z1245 26) 57),(R Z6858 u68 68),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,Z2310,Z3385,(R (R Z5714 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z6112 u16 16) u80 80),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u65 Z1695 65),Z7798,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2592,Z3835⟩,⟨⟨(R (R Z675 u16 16) u30 30),Z6406,(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,(R u53 Z1879 53),(R u126 Z2818 126),(R (R Z5039 u56 56) u120 120)⟩,⟨⟨(R u20 Z986 20),Z6620,(R u20 Z986 20),(R u20 Z986 20)⟩,(R Z2079 u120 120),(R u126 (R u121 Z3156 121) 126),(R (R Z5541 u29 29) u93 93)⟩,⟨⟨Z1374,(R (R (R Z7072 u16 16) u28 28) u80 80),Z1374,Z1374⟩,(R u62 Z2358 62),Z3501,Z5766⟩⟩,⟨⟨⟨Z387,(R (R Z6236 u16 16) u80 80),Z387,Z387⟩,Z1744,Z2635,Z3878⟩,⟨⟨(R u7 Z720 7),Z6452,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1937,(R u57 Z2940 57),(R (R Z5265 u56 56) u120 120)⟩,⟨⟨Z1113,Z6688,Z1113,Z1113⟩,(R (R Z2157 u44 44) u58 58),(R u126 Z3209 126),(R (R (R (R Z5578 u29 29) u56 56) u93 93) u120 120)⟩,⟨⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z7255 u28 28),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R u126 Z2394 126),Z3613,(R (R Z5840 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z5998 u68 68),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1601 u87 87) u93 93),Z7510,(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,Z2451,Z3691⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z6324 u16 16) u80 80),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R (R Z1790 u3 3) u43 43),(R u20 Z2670 20),(R (R Z4968 u29 29) u93 93)⟩,⟨⟨Z859,Z6516,Z859,Z859⟩,(R u7 Z1990 7),(R u121 Z2964 121),Z5456⟩,⟨⟨(R u7 Z1148 7),(R Z6816 u68 68),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u107 Z2233 107),Z3323,Z5685⟩⟩,⟨⟨⟨(R Z270 u5 5),Z6058,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R Z1656 u80 80),Z7732,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u121 Z2547 121),Z3763⟩,⟨⟨(R (R Z623 u5 5) u29 29),Z6366,(R (R Z623 u5 5) u29 29),(R (R Z623 u5 5) u29 29)⟩,Z1837,(R u53 Z2735 53),Z5005⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z6580,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,Z2024,(R u121 (R u107 Z3058 107) 121),(R (R (R (R Z5518 u29 29) u56 56) u93 93) u120 120)⟩,⟨⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z6872 u68 68),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,Z2334,Z3422,Z5726⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6162,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u65 Z1704 65),Z7817,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2602,Z3860⟩,⟨⟨Z684,Z6418,Z684,Z684⟩,Z1899,(R u53 Z2837 53),Z5046⟩,⟨⟨(R (R (R Z1070 u69 69) u87 87) u93 93),Z6632,(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,Z2083,(R u126 Z3197 126),(R (R Z5549 u29 29) u93 93)⟩,⟨⟨Z1381,Z7082,Z1381,Z1381⟩,(R u62 Z2365 62),Z3524,Z5777⟩⟩,⟨⟨⟨(R u65 Z418 65),Z6264,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1753,Z2646,Z4926⟩,⟨⟨(R u71 Z742 71),Z6468,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1954,(R u57 Z2947 57),(R (R Z5274 u56 56) u120 120)⟩,⟨⟨Z1119,(R Z6734 u68 68),Z1119,Z1119⟩,(R u108 Z2164 108),(R (R Z3233 u61 61) u64 64),(R (R Z5586 u29 29) u93 93)⟩,⟨⟨(R u126 Z1542 126),(R Z7360 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2415,Z3619,(R (R Z5850 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5872 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1562,(R (R (R Z7447 u16 16) u28 28) u80 80),Z1562,Z1562⟩,Z2431,Z3642⟩,⟨⟨(R u65 Z430 65),(R (R Z6298 u16 16) u80 80),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1758,Z2658,Z4932⟩,⟨⟨Z811,(R Z6494 u28 28),Z811,Z811⟩,Z1971,(R u121 Z2953 121),Z5301⟩,⟨⟨Z1126,(R (R (R Z6786 u16 16) u68 68) u80 80),Z1126,Z1126⟩,(R u108 Z2177 108),Z3259,(R (R Z5635 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6010 u68 68),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z7559,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,(R (R (R Z2480 u16 16) u44 44) u64 64),Z3710⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R (R Z6340 u16 16) u80 80),(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,(R Z1814 u67 67),(R u20 Z2681 20),(R (R Z4974 u29 29) u93 93)⟩,⟨⟨(R u26 Z882 26),(R Z6538 u28 28),(R u26 Z882 26),(R u26 Z882 26)⟩,(R u7 Z1997 7),(R u57 Z3019 57),Z5481⟩,⟨⟨Z1222,(R Z6838 u68 68),Z1222,Z1222⟩,(R u108 (R u107 Z2273 107) 108),Z3337,Z5696⟩⟩,⟨⟨⟨Z290,Z6074,Z290,Z290⟩,⟨(R u1 Z1666 1),(R Z7743 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2581 u58 58),Z3783⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z6380,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,(R u108 Z1852 108),(R u62 (R u53 Z2780 53) 62),Z5015⟩,⟨⟨(R u20 Z973 20),Z6600,(R u20 Z973 20),(R u20 Z973 20)⟩,(R Z2054 u56 56),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R (R Z5529 u29 29) u56 56) u93 93) u120 120)⟩,⟨⟨Z1358,Z6957,Z1358,Z1358⟩,Z2345,Z3439,(R (R Z5740 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z6188,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1726,Z2611,Z3866⟩,⟨⟨(R Z701 u80 80),Z6430,(R Z701 u80 80),(R Z701 u80 80)⟩,(R (R Z1921 u69 69) u117 117),(R (R Z2872 u117 117) u120 120),(R (R Z5219 u56 56) u120 120)⟩,⟨⟨Z1077,Z6650,Z1077,Z1077⟩,(R u121 Z2117 121),(R u126 Z3202 126),(R (R Z5564 u29 29) u93 93)⟩,⟨⟨Z1390,Z7126,Z1390,Z1390⟩,(R u126 Z2382 126),Z3568,(R (R Z5820 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5972 u16 16) u68 68) u80 80),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1578,(R (R Z7469 u16 16) u80 80),Z1578,Z1578⟩,Z2435,Z3649⟩,⟨⟨(R u26 Z446 26),(R (R (R Z6310 u16 16) u28 28) u80 80),(R u26 Z446 26),(R u26 Z446 26)⟩,Z1762,Z2662,Z4955⟩,⟨⟨(R u65 Z845 65),Z6502,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1975,(R u121 Z2957 121),(R (R Z5421 u29 29) u93 93)⟩,⟨⟨(R u7 Z1135 7),(R Z6795 u68 68),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u108 (R u107 Z2219 107) 108),(R u126 Z3293 126),(R (R Z5660 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R Z6026 u68 68),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1639,(R Z7595 u28 28),Z1639,Z1639⟩,(R Z2504 u80 80),Z3735⟩,⟨⟨(R u12 Z548 12),Z6350,(R u12 Z548 12),(R u12 Z548 12)⟩,Z1822,Z2695,Z4981⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6552 u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u71 Z2013 71),(R u57 Z3031 57),Z5498⟩,⟨⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R Z6843 u28 28) u68 68),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,(R u108 (R Z2294 u76 76) 108),Z3380,Z5709⟩⟩,⟨⟨⟨(R Z295 u69 69),Z6098,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u65 Z1689 65),(R Z7757 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2587,Z3823⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z6398,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,(R Z1867 u68 68),(R u62 Z2792 62),(R (R Z5033 u56 56) u120 120)⟩,⟨⟨(R u20 Z980 20),Z6610,(R u20 Z980 20),(R u20 Z980 20)⟩,Z2071,(R u108 Z3116 108),(R (R Z5535 u29 29) u93 93)⟩,⟨⟨Z1370,(R Z7043 u28 28),Z1370,Z1370⟩,(R u62 Z2351 62),Z3455,Z5761⟩⟩,⟨⟨⟨(R u71 Z363 71),Z6208,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1740,Z2620,Z3875⟩,⟨⟨Z705,Z6446,Z705,Z705⟩,Z1928,(R (R Z2876 u87 87) u120 120),(R (R Z5255 u56 56) u120 120)⟩,⟨⟨Z1103,Z6672,Z1103,Z1103⟩,(R u121 (R u107 Z2125 107) 121),(R u126 Z3206 126),(R (R Z5571 u29 29) u93 93)⟩,⟨⟨Z1427,(R (R Z7191 u16 16) u80 80),Z1427,Z1427⟩,(R u126 Z2390 126),Z3609,Z5831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5986 u68 68),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1589,(R Z7491 u28 28),Z1589,Z1589⟩,(R u107 Z2440 107),Z3675⟩,⟨⟨(R u26 Z459 26),(R (R Z6318 u16 16) u80 80),(R u26 Z459 26),(R u26 Z459 26)⟩,(R (R Z1787 u3 3) u43 43),Z2666,(R (R Z4963 u56 56) u120 120)⟩,⟨⟨(R u65 Z853 65),Z6510,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u7 Z1984 7),(R u121 Z2961 121),(R (R Z5430 u29 29) u93 93)⟩,⟨⟨(R u7 Z1143 7),(R Z6807 u68 68),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u108 (R u107 Z2223 107) 108),(R Z3315 u120 120),Z5670⟩⟩,⟨⟨⟨Z267,Z6050,Z267,Z267⟩,⟨(R Z1653 u80 80),Z7665,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u121 Z2535 121),Z3759⟩,⟨⟨Z603,Z6360,Z603,Z603⟩,Z1830,(R (R Z2717 u84 84) u120 120),Z5001⟩,⟨⟨(R u20 Z926 20),Z6570,(R u20 Z926 20),(R u20 Z926 20)⟩,(R u71 Z2021 71),(R u121 Z3055 121),(R (R Z5509 u29 29) u93 93)⟩,⟨⟨(R u121 Z1276 121),(R Z6861 u68 68),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2316 u61 61),Z3386,Z5715⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6126,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u65 Z1698 65),Z7801,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2596,Z3854⟩,⟨⟨(R Z677 u30 30),Z6408,(R Z677 u30 30),(R Z677 u30 30)⟩,(R u53 Z1885 53),(R (R Z2821 u117 117) u120 120),Z5040⟩,⟨⟨(R u20 Z989 20),Z6622,(R u20 Z989 20),(R u20 Z989 20)⟩,(R Z2080 u120 120),(R u62 Z3191 62),(R (R Z5543 u29 29) u93 93)⟩,⟨⟨Z1375,(R (R Z7073 u16 16) u80 80),Z1375,Z1375⟩,(R u62 Z2360 62),Z3503,(R (R Z5771 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z396 1),Z6240,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1746,Z2642,Z3879⟩,⟨⟨(R u7 Z722 7),(R Z6456 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1940,(R u57 Z2941 57),Z5267⟩,⟨⟨Z1114,Z6708,Z1114,Z1114⟩,(R (R Z2159 u44 44) u58 58),(R u126 Z3210 126),(R (R Z5580 u29 29) u93 93)⟩,⟨⟨(R (R Z1445 u76 76) u84 84),Z7285,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2401,Z3615,Z5841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z6000 u68 68),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1603 u87 87) u93 93),(R Z7512 u28 28),(R (R Z1603 u87 87) u93 93),(R (R Z1603 u87 87) u93 93)⟩,Z2454,Z3696⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z6328 u16 16) u80 80),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,(R (R Z1791 u3 3) u43 43),Z2674,(R (R Z4969 u29 29) u93 93)⟩,⟨⟨Z864,Z6526,Z864,Z864⟩,(R u7 Z1992 7),(R u126 (R u121 Z2992 121) 126),Z5457⟩,⟨⟨(R u7 Z1149 7),(R Z6817 u68 68),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u107 Z2241 107),Z3325,(R (R Z5690 u56 56) u120 120)⟩⟩,⟨⟨⟨Z284,Z6060,Z284,Z284⟩,⟨(R Z1657 u80 80),(R Z7733 u28 28),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u121 Z2548 121),Z3764⟩,⟨⟨(R (R Z625 u5 5) u29 29),Z6370,(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,Z1845,(R (R u53 Z2740 53) u61 61),(R (R Z5009 u56 56) u120 120)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z6582,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,Z2030,(R u121 Z3059 121),(R (R Z5519 u29 29) u93 93)⟩,⟨⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z6876 u68 68),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,Z2336,Z3425,(R (R Z5729 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),Z6164,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87)⟩,⟨Z1706,Z7821,Z1706,Z1706⟩,Z2605,Z3861⟩,⟨⟨Z687,Z6420,Z687,Z687⟩,Z1902,(R u53 Z2839 53),(R (R Z5048 u56 56) u120 120)⟩,⟨⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),Z6634,(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,(R u57 Z2089 57),(R u126 Z3198 126),(R (R Z5550 u29 29) u93 93)⟩,⟨⟨Z1384,Z7087,Z1384,Z1384⟩,(R u62 Z2367 62),Z3547,(R (R Z5780 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z421 65),Z6268,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1754,Z2647,Z4927⟩,⟨⟨(R u71 Z745 71),Z6472,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1957,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5289 u56 56) u120 120)⟩,⟨⟨Z1121,(R Z6735 u68 68),Z1121,Z1121⟩,Z2167,(R (R Z3234 u61 61) u64 64),(R (R Z5605 u56 56) u120 120)⟩,⟨⟨(R u126 Z1546 126),(R (R (R Z7401 u16 16) u28 28) u80 80),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R Z2427 u43 43),Z3620,(R (R Z5854 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z5954 u68 68),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1563,(R (R (R Z7448 u16 16) u28 28) u80 80),Z1563,Z1563⟩,(R u107 Z2432 107),Z3644⟩,⟨⟨(R u65 Z431 65),(R (R Z6300 u16 16) u80 80),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1759,Z2659,(R (R Z4934 u56 56) u120 120)⟩,⟨⟨(R u1 Z823 1),(R Z6496 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1972,(R u121 Z2954 121),(R (R Z5310 u56 56) u120 120)⟩,⟨⟨Z1127,(R (R (R Z6788 u16 16) u68 68) u80 80),Z1127,Z1127⟩,Z2187,Z3260,Z5636⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6012 u68 68),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1633,Z7566,Z1633,Z1633⟩,(R u108 Z2485 108),Z3713⟩,⟨⟨(R u107 Z535 107),(R (R Z6342 u16 16) u80 80),(R u107 Z535 107),(R u107 Z535 107)⟩,Z1818,(R u20 Z2682 20),(R (R (R (R Z4976 u29 29) u56 56) u93 93) u120 120)⟩,⟨⟨Z897,(R Z6542 u28 28),Z897,Z897⟩,(R u71 Z2007 71),(R u57 Z3020 57),(R (R Z5491 u56 56) u120 120)⟩,⟨⟨(R (R Z1229 u84 84) u87 87),(R (R Z6839 u28 28) u68 68),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,(R u108 (R u107 Z2274 107) 108),Z3372,(R (R Z5699 u56 56) u120 120)⟩⟩,⟨⟨⟨Z292,Z6076,Z292,Z292⟩,⟨(R u1 Z1668 1),(R Z7746 u28 28),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R Z2582 u58 58),Z3789⟩,⟨⟨(R Z647 u69 69),Z6382,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u108 Z1855 108),(R u62 (R u53 Z2781 53) 62),(R (R Z5018 u56 56) u120 120)⟩,⟨⟨(R u20 Z974 20),Z6602,(R u20 Z974 20),(R u20 Z974 20)⟩,(R Z2055 u56 56),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z5530 u29 29) u93 93)⟩,⟨⟨Z1360,Z6980,Z1360,Z1360⟩,Z2346,Z3443,Z5741⟩⟩,⟨⟨⟨(R u7 Z340 7),Z6190,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1729,Z2612,Z3868⟩,⟨⟨(R Z702 u80 80),Z6432,(R Z702 u80 80),(R Z702 u80 80)⟩,(R (R Z1922 u69 69) u117 117),(R (R (R Z2873 u87 87) u117 117) u120 120),(R (R Z5229 u29 29) u93 93)⟩,⟨⟨Z1079,Z6652,Z1079,Z1079⟩,(R u121 Z2119 121),(R u126 Z3203 126),(R (R Z5566 u29 29) u93 93)⟩,⟨⟨Z1391,(R Z7128 u28 28),Z1391,Z1391⟩,(R u126 Z2384 126),Z3569,Z5821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5974 u68 68),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1579 u29 29),(R (R Z7472 u16 16) u80 80),(R Z1579 u29 29),(R Z1579 u29 29)⟩,Z2437,Z3651⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R (R (R Z6312 u16 16) u28 28) u80 80),(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,Z1763,Z2663,Z4956⟩,⟨⟨(R u65 Z847 65),Z6504,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1976,(R u121 Z2958 121),(R (R Z5424 u29 29) u93 93)⟩,⟨⟨(R u7 Z1137 7),(R (R Z6796 u28 28) u68 68),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u108 (R u107 Z2220 107) 108),(R u126 Z3294 126),Z5661⟩⟩,⟨⟨⟨(R u12 Z159 12),Z6034,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1641,Z7625,Z1641,Z1641⟩,Z2507,Z3737⟩,⟨⟨(R (R (R (R u12 Z569 12) u16 16) u28 28) u44 44),Z6352,(R (R (R (R u12 Z569 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z569 12) u16 16) u28 28) u44 44)⟩,Z1824,(R Z2713 u120 120),Z4983⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6558 u28 28),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u71 Z2016 71),(R u57 Z3033 57),(R (R Z5500 u56 56) u120 120)⟩,⟨⟨Z1235,(R (R Z6846 u28 28) u68 68),Z1235,Z1235⟩,Z2295,Z3382,Z5710⟩⟩,⟨⟨⟨(R Z296 u69 69),Z6100,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u65 Z1692 65),(R Z7761 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2589,Z3824⟩,⟨⟨Z652,Z6400,Z652,Z652⟩,Z1871,(R u126 Z2815 126),Z5034⟩,⟨⟨(R u20 Z982 20),Z6612,(R u20 Z982 20),(R u20 Z982 20)⟩,(R Z2077 u120 120),(R u108 Z3117 108),(R (R Z5537 u29 29) u93 93)⟩,⟨⟨Z1372,(R (R Z7068 u16 16) u80 80),Z1372,Z1372⟩,(R u62 Z2354 62),Z3456,Z5762⟩⟩,⟨⟨⟨(R u71 Z364 71),Z6214,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1741,Z2623,Z3876⟩,⟨⟨(R u7 Z716 7),Z6448,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1931,(R (R Z2877 u87 87) u117 117),Z5258⟩,⟨⟨Z1105,Z6682,Z1105,Z1105⟩,(R u121 Z2126 121),(R u126 Z3207 126),(R (R (R (R Z5574 u29 29) u56 56) u93 93) u120 120)⟩,⟨⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z7192 u16 16) u28 28) u80 80),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R u126 Z2391 126),Z3610,(R (R Z5835 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5990 u28 28) u68 68),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1598,Z7499,Z1598,Z1598⟩,(R u107 Z2444 107),Z3689⟩,⟨⟨Z473,(R (R Z6320 u16 16) u80 80),Z473,Z473⟩,(R Z1788 u3 3),Z2668,(R (R Z4966 u29 29) u93 93)⟩,⟨⟨(R u65 Z854 65),Z6512,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u7 Z1986 7),(R u121 Z2962 121),(R (R Z5451 u56 56) u120 120)⟩,⟨⟨(R u7 Z1145 7),(R (R Z6808 u28 28) u68 68),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u108 (R u107 Z2224 107) 108),Z3319,Z5681⟩⟩,⟨⟨⟨(R Z268 u5 5),Z6052,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1654,Z7671,Z1654,Z1654⟩,(R u121 Z2541 121),Z3760⟩,⟨⟨Z606,(R Z6362 u28 28),Z606,Z606⟩,Z1831,(R (R Z2718 u84 84) u120 120),Z5002⟩,⟨⟨(R Z943 u3 3),Z6574,(R Z943 u3 3),(R Z943 u3 3)⟩,(R u71 Z2022 71),(R u121 (R u107 Z3056 107) 121),(R (R Z5511 u29 29) u93 93)⟩,⟨⟨(R u121 Z1277 121),(R Z6864 u68 68),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2320 u61 61),Z3388,Z5716⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z6130 u28 28),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u65 Z1700 65),Z7806,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2598,Z3858⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z6412 u28 28),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,(R u53 Z1888 53),Z2825,Z5041⟩,⟨⟨Z1023,Z6626,Z1023,Z1023⟩,(R Z2081 u120 120),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R Z5544 u29 29) u93 93)⟩,⟨⟨Z1378,(R (R Z7077 u16 16) u80 80),Z1378,Z1378⟩,(R u62 Z2362 62),Z3505,Z5773⟩⟩,⟨⟨⟨(R u1 Z398 1),Z6244,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1750,Z2643,Z3880⟩,⟨⟨(R u7 Z723 7),Z6460,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1950,(R u57 Z2945 57),Z5269⟩,⟨⟨Z1115,Z6710,Z1115,Z1115⟩,(R Z2161 u58 58),Z3231,(R (R (R (R Z5584 u29 29) u56 56) u93 93) u120 120)⟩,⟨⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z7297 u16 16) u28 28) u80 80),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2404,Z3616,Z5842⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z6002 u68 68),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1605 u87 87) u93 93),Z7520,(R (R Z1605 u87 87) u93 93),(R (R Z1605 u87 87) u93 93)⟩,(R (R Z2475 u44 44) u64 64),Z3703⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z6330 u16 16) u80 80),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,(R u107 Z1799 107),(R u20 Z2675 20),(R (R Z4971 u29 29) u93 93)⟩,⟨⟨(R u26 Z873 26),Z6530,(R u26 Z873 26),(R u26 Z873 26)⟩,(R u7 Z1993 7),(R u126 (R u121 Z2996 121) 126),(R (R Z5461 u56 56) u120 120)⟩,⟨⟨Z1182,(R Z6827 u68 68),Z1182,Z1182⟩,(R u108 (R u107 Z2269 107) 108),Z3326,Z5692⟩⟩,⟨⟨⟨Z287,(R Z6062 u28 28),Z287,Z287⟩,⟨(R Z1658 u80 80),(R Z7734 u28 28),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R Z2556 u117 117),Z3776⟩,⟨⟨Z629,Z6374,Z629,Z629⟩,(R u108 Z1846 108),(R (R u53 Z2744 53) u61 61),Z5011⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6584,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,Z2041,(R u121 (R u107 Z3060 107) 121),(R (R Z5520 u29 29) u93 93)⟩,⟨⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z6883 u68 68),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,Z2339,Z3428,Z5730⟩⟩,⟨⟨⟨Z334,(R (R Z6174 u16 16) u80 80),Z334,Z334⟩,⟨Z1712,Z7825,Z1712,Z1712⟩,Z2607,Z3862⟩,⟨⟨Z696,Z6422,Z696,Z696⟩,Z1908,Z2842,Z5050⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z6636,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,(R Z2105 u43 43),(R u126 Z3199 126),(R (R Z5559 u29 29) u93 93)⟩,⟨⟨Z1386,Z7093,Z1386,Z1386⟩,(R u62 Z2368 62),Z3550,Z5782⟩⟩,⟨⟨⟨(R u65 Z422 65),Z6272,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1755,Z2649,Z4929⟩,⟨⟨(R u71 Z746 71),Z6476,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1962,(R u121 Z2949 121),Z5292⟩,⟨⟨Z1123,(R Z6746 u68 68),Z1123,Z1123⟩,Z2171,Z3255,Z5611⟩,⟨⟨(R (R Z1547 u90 90) u93 93),(R (R (R Z7413 u16 16) u28 28) u80 80),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,(R u107 Z2428 107),Z3632,(R (R Z5860 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18471 ok18471)
