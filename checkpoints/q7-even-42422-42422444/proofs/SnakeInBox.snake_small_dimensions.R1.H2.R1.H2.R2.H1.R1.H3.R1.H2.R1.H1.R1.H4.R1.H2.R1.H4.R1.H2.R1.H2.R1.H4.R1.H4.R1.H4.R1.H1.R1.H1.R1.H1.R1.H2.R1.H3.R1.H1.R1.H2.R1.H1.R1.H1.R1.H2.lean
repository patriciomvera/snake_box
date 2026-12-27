import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s39055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539327) (lf 101164465651724) (lf 57349)) (node (lf 11476983971) (lf 868404) (lf 11476983971) (lf 11476983971)) (node (lf 113813212455107) (lf 1116994970223198266) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056419) (lf 101165808181280) (lf 2056419) (lf 2056419))) (node (node (lf 79790579942186610048679940) (lf 102263909990440) (lf 828753600967917590) (lf 79790579942186610048679940)) (node (lf 11068262641749675245580) (lf 136354877866086) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12544308438262509764628) (lf 8412724216084984234060) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3195139) (lf 1130534360165761072) (lf 3195139) (lf 3195139))) (node (node (lf 11879456909) (lf 1035937874786959432) (lf 828759099465662500) (lf 11879456909)) (node (lf 101167016493206) (lf 1144050653250650152) (lf 101167016493206) (lf 101167016493206)) (node (lf 12913288357932668928030) (lf 1103464381204840456) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3195179) (lf 6124985639985762959368) (lf 3195179) (lf 3195179))) (node (node (lf 12416393365) (lf 1008889885857579032) (lf 12348883024) (lf 12416393365)) (node (lf 55530505183301) (lf 1008916274136809524) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500755017) (lf 1103472078591655956) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490133) (lf 765686710423339016) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1335429) (lf 1116976279532273688) (lf 675621314945531924) (lf 1335429)) (node (lf 125905692565637) (lf 14227767360) (lf 125905692565637) (lf 125905692565637)) (node (lf 100344827939109294114947140) (lf 139646433181760) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8121147495) (lf 1103475378200330276) (lf 8121147495) (lf 8121147495))) (node (node (lf 1155211) (lf 1026915279751708683) (lf 999881587628425238) (lf 1155211)) (node (lf 846773498580074636) (lf 6040223784) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14966907031) (lf 1144030862041104468) (lf 14966907031) (lf 14966907031)) (node (lf 3293449) (lf 1130511271360757822) (lf 3293449) (lf 3293449))) (node (node (lf 7748434236364146507923) (lf 136348770959450) (lf 828759099599880230) (lf 7748434236364146507923)) (node (lf 105015911276699) (lf 94565114052652) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101321437) (lf 1130507969201946632) (lf 15101321437) (lf 15101321437)) (node (lf 3375413) (lf 7010438362724686807048) (lf 3375413) (lf 3375413))) (node (node (lf 837756402512576650) (lf 9371900836136794882072) (lf 108858631127110) (lf 837756402512576650)) (node (lf 125908377247941) (lf 116555346772020) (lf 125908377247941) (lf 125908377247941)) (node (lf 61030076604459) (lf 1130491477466808342) (lf 61030076604459) (lf 61030076604459)) (node (lf 3514795) (lf 882780299124572168) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483101701) (lf 1138752) (lf 6125057704176870785044) (lf 2483101701)) (node (lf 26940786663461) (lf 139651399532616) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731147) (lf 8486457146985404858440) (lf 7449731147) (lf 7449731147)) (node (lf 1007725) (lf 137999715991588) (lf 1007725) (lf 1007725))) (node (node (lf 385041) (lf 139647305891892) (lf 738678306798600224) (lf 385041)) (node (lf 35737416605737) (lf 1026930672914726952) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711950537) (lf 123152416637018) (lf 16711950537) (lf 16711950537)) (node (lf 3227925) (lf 1130525565549002822) (lf 3227925) (lf 3227925))) (node (node (lf 10256524826167014998022) (lf 136348770959466) (lf 8781559997477323096102) (lf 10256524826167014998022)) (node (lf 69823216705583) (lf 9371900847131911159852) (lf 69823216705583) (lf 69823216705583)) (node (lf 59930430971941) (lf 1130484879725854732) (lf 59930430971941) (lf 59930430971941)) (node (lf 3375425) (lf 7010483398720960593928) (lf 3375425) (lf 3375425))) (node (node (lf 10671579287) (lf 13422362664) (lf 10671579287) (lf 10671579287)) (node (lf 12027736546106405347334) (lf 1117019159478976564) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 69826438324271) (lf 1130514567211335702) (lf 69826438324271) (lf 69826438324271)) (node (lf 3211631) (lf 6272559594774731063308) (lf 3211631) (lf 3211631)))) (node (node (node (lf 13221666949) (lf 15301640199) (lf 891794097059708948) (lf 13221666949)) (node (lf 58827831894059) (lf 15033172058) (lf 58827831894059) (lf 58827831894059)) (node (lf 12396576851988690042896) (lf 9371981927318366765128) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 14093884496544902529086) (lf 138001058709546) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1695879) (lf 1144016569262653498) (lf 7305793446681575456800) (lf 1695879)) (node (lf 1387172460461703204) (lf 123151745499176) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6241869901) (lf 9150621011627589025888) (lf 6241869901) (lf 6241869901)) (node (lf 3178785) (lf 138004682096744) (lf 3178785) (lf 3178785))) (node (node (lf 18143619751945) (lf 136349643374616) (lf 891809490222497840) (lf 18143619751945)) (node (lf 5033730115) (lf 1144008871808679980) (lf 5033730115) (lf 5033730115)) (node (lf 57731273252903) (lf 1103490769752735756) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162443) (lf 6272640657369000624136) (lf 3162443) (lf 3162443))) (node (node (lf 87046201075363972919787536) (lf 11543461932) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 44535120437257) (lf 918836585679126586) (lf 44535120437257) (lf 44535120437257)) (node (lf 958515) (lf 1130507970409906202) (lf 958515) (lf 958515)) (node (lf 3506553) (lf 828750301761896460) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548869) (lf 10201653272) (lf 891789699013197836) (lf 548869)) (node (lf 15235113123) (lf 109963645616186) (lf 15235113123) (lf 15235113123)) (node (lf 112163810721930) (lf 1117002666804314176) (lf 112163810721930) (lf 112163810721930)) (node (lf 1859763) (lf 1103489671583268896) (lf 1859763) (lf 1859763))) (node (node (lf 79791760605869320014209030) (lf 112159514787880) (lf 101165136936982) (lf 79791760605869320014209030)) (node (lf 97318390292621) (lf 139654620758136) (lf 97318390292621) (lf 97318390292621)) (node (lf 14832803989) (lf 9371954907919625748556) (lf 14832803989) (lf 14832803989)) (node (lf 3260675) (lf 138001864130628) (lf 3260675) (lf 3260675))) (node (node (lf 792721505079361672) (lf 1008918476045942860) (lf 792723701350400036) (lf 792721505079361672)) (node (lf 16644513944) (lf 954857684640104492) (lf 16644513944) (lf 16644513944)) (node (lf 15101321375) (lf 1103469878763061256) (lf 15101321375) (lf 15101321375)) (node (lf 3326251) (lf 7010429355525432049672) (lf 3326251) (lf 3326251))) (node (node (lf 12416393353) (lf 837753099614896152) (lf 891817186803892286) (lf 12416393353)) (node (lf 97926681079912863791333380) (lf 1144024264971190324) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500738601) (lf 1103475377126588436) (lf 66527500738601) (lf 66527500738601)) (node (lf 3440987) (lf 792708308187611144) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1335431) (lf 1138728) (lf 7305604288900155785236) (lf 1335431)) (node (lf 1026915284114751620) (lf 15435874368) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120960038027460) (lf 1144040757645852736) (lf 120960038027460) (lf 120960038027460)) (node (lf 1693419988264583272) (lf 1103486373316771876) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1155085) (lf 94567328989228) (lf 720660609754202138) (lf 1155085)) (node (lf 7449485359) (lf 136347495333928) (lf 7449485359) (lf 7449485359)) (node (lf 2040021) (lf 9150593983432754987092) (lf 2040021) (lf 2040021)) (node (lf 3244301) (lf 1130525565012131902) (lf 3244301) (lf 3244301))) (node (node (lf 46732801155093) (lf 1026943867054456843) (lf 891813892429758502) (lf 46732801155093)) (node (lf 9224227824150620029082) (lf 900814490588217388) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1859683) (lf 1130512367248523272) (lf 1859683) (lf 1859683)) (node (lf 3506485) (lf 675614716265152520) (lf 3506485) (lf 3506485))) (node (node (lf 4228128799) (lf 9371954879332323426328) (lf 4228128799) (lf 4228128799)) (node (lf 8412670172896167502018) (lf 126450683035700) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 109412288176132714901618730) (lf 1130494776001740822) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3457381) (lf 891787499989942280) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630618117) (lf 13691347020) (lf 6494001592850987663380) (lf 4630618117)) (node (lf 57727649128487) (lf 125358016593996) (lf 57727649128487) (lf 57727649128487)) (node (lf 100949364644900102929465414) (lf 109958277054536) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056413) (lf 1130500274633703462) (lf 2056413) (lf 2056413))) (node (node (lf 385031) (lf 954865384912748602) (lf 747685506053357600) (lf 385031)) (node (lf 11879686289) (lf 954875276826345512) (lf 11879686289) (lf 11879686289)) (node (lf 1117015867118911640) (lf 125351439925338) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3277079) (lf 134703731048522) (lf 3277079) (lf 3277079))) (node (node (lf 87421443301523) (lf 94568200896536) (lf 7453277332776530870314) (lf 87421443301523)) (node (lf 11732696719070832476190) (lf 94565114265644) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 107598678076773038304280612) (lf 1103469879031496716) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506497) (lf 720650714149552136) (lf 3506497) (lf 3506497))) (node (node (lf 14966579351) (lf 15033172008) (lf 14966579351) (lf 14966579351)) (node (lf 15503794375) (lf 1144050653250650164) (lf 15503794375) (lf 15503794375)) (node (lf 17114718439) (lf 1130525562327777302) (lf 17114718439) (lf 17114718439)) (node (lf 3342703) (lf 7231790286609372577804) (lf 3342703) (lf 3342703)))) (node (node (node (lf 73735) (lf 15436177510) (lf 999880488116797460) (lf 73735)) (node (lf 90068884532267569981440010) (lf 16643981402) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728595) (lf 954875277229064268) (lf 1728595) (lf 1728595)) (node (lf 140203773386943) (lf 1130514568553513002) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1140957193) (lf 116557561364544) (lf 891800694129475616) (lf 1140957193)) (node (lf 12819308723) (lf 139646433181736) (lf 12819308723) (lf 12819308723)) (node (lf 15101305045) (lf 9150621013826612281444) (lf 15101305045) (lf 15101305045)) (node (lf 3178789) (lf 6051162634893771505672) (lf 3178789) (lf 3178789))) (node (node (lf 101715094462613) (lf 900803493189976088) (lf 104465953521726) (lf 101715094462613)) (node (lf 13356277955) (lf 1026922976333217844) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526599) (lf 134699570298892) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293515) (lf 7231871349203642138632) (lf 3293515) (lf 3293515))) (node (node (lf 123156108132496) (lf 11543593004) (lf 123156108132496) (lf 123156108132496)) (node (lf 110514274869385) (lf 954865382698156090) (lf 110514274869385) (lf 110514274869385)) (node (lf 974899) (lf 137999044706330) (lf 974899) (lf 974899)) (node (lf 3375485) (lf 738667310071709708) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 548875) (lf 83572212170776) (lf 1071933684510949388) (lf 548875)) (node (lf 55528894275619) (lf 123157785346106) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535388921869) (lf 1008922871206674496) (lf 44535388921869) (lf 44535388921869)) (node (lf 991349) (lf 137999447359520) (lf 991349) (lf 991349))) (node (node (lf 900799099506311300) (lf 126452897726504) (lf 7453367393773962166294) (lf 900799099506311300)) (node (lf 103915728511141) (lf 94564040146984) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728711) (lf 9371981929517390020684) (lf 1728711) (lf 1728711)) (node (lf 3416479) (lf 138002266783818) (lf 3416479) (lf 3416479))) (node (node (lf 1812127763) (lf 1117004867103031372) (lf 882795693897973796) (lf 1812127763)) (node (lf 32439015923739) (lf 1035922479140732972) (lf 32439015923739) (lf 32439015923739)) (node (lf 17114587295) (lf 1103473177297993736) (lf 17114587295) (lf 17114587295)) (node (lf 3457325) (lf 666607517010395144) (lf 3457325) (lf 3457325))) (node (node (lf 50031738707987) (lf 83569997774872) (lf 909834883848290372) (lf 50031738707987)) (node (lf 117111747289283) (lf 1026932871938015284) (lf 117111747289283) (lf 117111747289283)) (node (lf 13282128667113555558440) (lf 1130512368053829652) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3211615) (lf 101164197216264) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1597579) (lf 425991) (lf 6125039689778361270292) (lf 1597579)) (node (lf 56628003282983) (lf 112163608428616) (lf 56628003282983) (lf 56628003282983)) (node (lf 120960037978252) (lf 7822338331533634011208) (lf 120960037978252) (lf 120960037978252)) (node (lf 140754200461496) (lf 1130512369127571492) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 9887797121270329483274) (lf 109960223064116) (lf 7010528444612839030810) (lf 9887797121270329483274)) (node (lf 4228243495) (lf 1008908577555300392) (lf 4228243495) (lf 4228243495)) (node (lf 1843353) (lf 9371972926716181774420) (lf 1843353) (lf 1843353)) (node (lf 3162383) (lf 134703328395332) (lf 3162383) (lf 3162383))) (node (node (lf 83572884127876) (lf 1035953267949748324) (lf 101166210678822) (lf 83572884127876)) (node (lf 12685107373) (lf 918828889097732140) (lf 12685107373) (lf 12685107373)) (node (lf 15504023779) (lf 1103503963624030216) (lf 15504023779) (lf 15504023779)) (node (lf 3440955) (lf 6125012661583527231496) (lf 3440955) (lf 3440955))) (node (node (lf 6375596059) (lf 1035911484293300248) (lf 6375596059) (lf 6375596059)) (node (lf 8412670172895966150788) (lf 1035951066443415604) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693645) (lf 134702523662358) (lf 7315693645) (lf 7315693645)) (node (lf 3309929) (lf 74773770665992) (lf 3309929) (lf 3309929)))) (node (node (node (lf 9463472261) (lf 14228217940) (lf 765693307493105684) (lf 9463472261)) (node (lf 57727112224777) (lf 139651667968076) (lf 57727112224777) (lf 57727112224777)) (node (lf 14966972615) (lf 1008916274808094792) (lf 14966972615) (lf 14966972615)) (node (lf 2105533) (lf 1130512369261789222) (lf 2105533) (lf 2105533))) (node (node (lf 81605370723245044590002182) (lf 1008908580441292858) (lf 855785095008075808) (lf 81605370723245044590002182)) (node (lf 3557187619) (lf 1117004865827602472) (lf 3557187619) (lf 3557187619)) (node (lf 52232909840411) (lf 1117019159478976602) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490073) (lf 1130534361910591562) (lf 3490073) (lf 3490073))) (node (node (lf 10671562903) (lf 109961363914776) (lf 882798990822244394) (lf 10671562903)) (node (lf 17114325151) (lf 8486511174787770613804) (lf 17114325151) (lf 17114325151)) (node (lf 125909316706469) (lf 1103473177566429196) (lf 125909316706469) (lf 125909316706469)) (node (lf 3195205) (lf 828752500516749320) (lf 3195205) (lf 3195205))) (node (node (lf 53330676293663) (lf 16643981352) (lf 53330676293663) (lf 53330676293663)) (node (lf 1646665) (lf 7822320309438543102010) (lf 1646665) (lf 1646665)) (node (lf 17248936113) (lf 1130491477735243802) (lf 17248936113) (lf 17248936113)) (node (lf 3424627) (lf 8191020978444014092300) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1122439) (lf 16644104312) (lf 8191048005539336503318) (lf 1122439)) (node (lf 102266125508746) (lf 15033253984) (lf 102266125508746) (lf 102266125508746)) (node (lf 14295916739) (lf 9150539935839179931724) (lf 14295916739) (lf 14295916739)) (node (lf 1148555359906676926) (lf 134701583761450) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 2214731785) (lf 7114063883) (lf 6494001601647080685604) (lf 2214731785)) (node (lf 12819308695) (lf 1117015860944044072) (lf 12819308695) (lf 12819308695)) (node (lf 1826911) (lf 1144040757645885542) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 828739306377019400) (lf 3227943) (lf 3227943))) (node (node (lf 101715094462601) (lf 1143997876691861528) (lf 999906881764573252) (lf 101715094462601)) (node (lf 13624729795) (lf 6040322100) (lf 13624729795) (lf 13624729795)) (node (lf 130857387704518) (lf 134699570495500) (lf 130857387704518) (lf 130857387704518)) (node (lf 3211601) (lf 8191102041038283653128) (lf 3211601) (lf 3211601))) (node (node (lf 2617548835) (lf 524340) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 1035930175722438714) (lf 1663051) (lf 1663051)) (node (lf 811091) (lf 1103472079396962336) (lf 811091) (lf 811091)) (node (lf 3473789) (lf 747674510937079820) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 918817895927611416) (lf 828744804740546580) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 136351925076026) (lf 55528894341157) (lf 55528894341157)) (node (lf 59928551710733) (lf 125351037190208) (lf 59928551710733) (lf 59928551710733)) (node (lf 2040053) (lf 137999447556128) (lf 2040053) (lf 2040053))) (node (node (lf 106507) (lf 139646432772107) (lf 891795194960723990) (lf 106507)) (node (lf 846773498580123812) (lf 1144008871808172072) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1630359) (lf 1026937269984641108) (lf 1630359) (lf 1630359)) (node (lf 3178761) (lf 138003608961118) (lf 3178761) (lf 3178761))) (node (node (lf 14161191059) (lf 123154631229530) (lf 999889284209819684) (lf 14161191059)) (node (lf 11585104749883086422042) (lf 7527109346167288709164) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332689952801) (lf 1130500272620437512) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211569) (lf 5903633718300100444168) (lf 3211569) (lf 3211569))) (node (node (lf 85232590957989897410068490) (lf 9150485864056349065240) (lf 8781650085962545086532) (lf 85232590957989897410068490)) (node (lf 125907840344261) (lf 116554273030196) (lf 125907840344261) (lf 125907840344261)) (node (lf 61030211084363) (lf 134700107366420) (lf 61030211084363) (lf 61030211084363)) (node (lf 3342687) (lf 7305766411889671651336) (lf 3342687) (lf 3342687)))) (node (node (node (lf 7158066364012550996100) (lf 12482723847) (lf 7305631310497920057364) (lf 7158066364012550996100)) (node (lf 10847144907794660253702) (lf 125357748158536) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 6376005711) (lf 9150503904843137646664) (lf 6376005711) (lf 6376005711)) (node (lf 1007707) (lf 137999715794980) (lf 1007707) (lf 1007707))) (node (node (lf 774698310208405636) (lf 125353654517812) (lf 882790196339834906) (lf 774698310208405636)) (node (lf 1450033) (lf 7114063912) (lf 1450033) (lf 1450033)) (node (lf 15101239497) (lf 1144030862041235540) (lf 15101239497) (lf 15101239497)) (node (lf 3293455) (lf 1130534361507938372) (lf 3293455) (lf 3293455))) (node (node (lf 116558232961156) (lf 1144039659006836836) (lf 7453376409769309945894) (lf 116558232961156)) (node (lf 35738356244511) (lf 8412670155297269645356) (lf 35738356244511) (lf 35738356244511)) (node (lf 15504007331) (lf 1130534357481406472) (lf 15504007331) (lf 15504007331)) (node (lf 3211583) (lf 6051252706886319079432) (lf 3211583) (lf 3211583))) (node (node (lf 10805829787) (lf 11543085096) (lf 10805829787) (lf 10805829787)) (node (lf 56629748359235) (lf 125351439925300) (lf 56629748359235) (lf 56629748359235)) (node (lf 1957999) (lf 1103489670912180246) (lf 1957999) (lf 1957999)) (node (lf 3441003) (lf 5682263784414951669772) (lf 3441003) (lf 3441003)))) (node (node (node (lf 10000375941) (lf 15033171975) (lf 7453367392674450538516) (lf 10000375941)) (node (lf 10920940892388331913224) (lf 126458065109076) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 53331750412361) (lf 1026930673317609544) (lf 53331750412361) (lf 53331750412361)) (node (lf 1153058959936684220) (lf 137999850209318) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 1695889) (lf 102261695397895) (lf 101165807829024) (lf 1695889)) (node (lf 1466515) (lf 1035944469373550632) (lf 1466515) (lf 1466515)) (node (lf 104576584816600607743361050) (lf 1144050653250650202) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244315) (lf 138004682096720) (lf 3244315) (lf 3244315))) (node (node (lf 1253401) (lf 123155503644696) (lf 909820590197129258) (lf 1253401)) (node (lf 175926223028256) (lf 9150611975841031946284) (lf 175926223028256) (lf 175926223028256)) (node (lf 134155788124324) (lf 134702523580428) (lf 134155788124324) (lf 134155788124324)) (node (lf 3227975) (lf 738665111048454152) (lf 3227975) (lf 3227975))) (node (node (lf 53330676293649) (lf 11543248940) (lf 53330676293649) (lf 53330676293649)) (node (lf 57729796874311) (lf 900822187169611834) (lf 57729796874311) (lf 57729796874311)) (node (lf 17181819056) (lf 1130496975293464602) (lf 17181819056) (lf 17181819056)) (node (lf 3408249) (lf 7231799293808627335180) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1122313) (lf 17046683659) (lf 7305631311597431685142) (lf 1122313)) (node (lf 26941055131685) (lf 15301689444) (lf 26941055131685) (lf 26941055131685)) (node (lf 1744981) (lf 1035940071327088716) (lf 1744981) (lf 1744981)) (node (lf 2105593) (lf 1130512369932877872) (lf 2105593) (lf 2105593))) (node (node (lf 5436088337) (lf 954873081225707592) (lf 747687705076613156) (lf 5436088337)) (node (lf 12013854871) (lf 1144039658134208552) (lf 12013854871) (lf 12013854871)) (node (lf 69825498701855) (lf 1103458883646619656) (lf 69825498701855) (lf 69825498701855)) (node (lf 3408169) (lf 630578721601978376) (lf 3408169) (lf 3408169))) (node (node (lf 101715631349909) (lf 8486276976612030644248) (lf 108864000032838) (lf 101715631349909)) (node (lf 15235375299) (lf 136347495432244) (lf 15235375299) (lf 15235375299)) (node (lf 1071983720075411622) (lf 1130485979774369812) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3342673) (lf 828755799051681800) (lf 3342673) (lf 3342673))) (node (node (lf 11208532131) (lf 737332) (lf 11208532131) (lf 11208532131)) (node (lf 99739700883462732043010058) (lf 8412724206189379584058) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056437) (lf 1103475377931894816) (lf 2056437) (lf 2056437)) (node (lf 3383707) (lf 792710507210866700) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 90117) (lf 102263909990407) (lf 101164465848332) (lf 90117)) (node (lf 12013854883) (lf 16643981364) (lf 12013854883) (lf 12013854883)) (node (lf 927853687049044106) (lf 1144016568390074426) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056403) (lf 138001058627616) (lf 2056403) (lf 2056403))) (node (node (lf 79791760533807327459983364) (lf 9328656424) (lf 747680008495218710) (lf 79791760533807327459983364)) (node (lf 11068532859376786292772) (lf 139653412798566) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14295916741) (lf 8486511192379956658252) (lf 14295916741) (lf 14295916741)) (node (lf 3219847) (lf 134702926594110) (lf 3219847) (lf 3219847))) (node (node (lf 10805715081) (lf 109960491778120) (lf 7010555471708161441828) (lf 10805715081)) (node (lf 104465954029718) (lf 94562295382060) (lf 104465954029718) (lf 104465954029718)) (node (lf 12913288357382577569822) (lf 1130485978969063432) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244331) (lf 6272559592575707807752) (lf 3244331) (lf 3244331))) (node (node (lf 101715631349897) (lf 1026904284635496472) (lf 122058139566174) (lf 101715631349897)) (node (lf 55531042054213) (lf 1026930672914726964) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500754985) (lf 1130493676355878932) (lf 66527500754985) (lf 66527500754985)) (node (lf 3539285) (lf 828759097586614280) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597573) (lf 1143997877296545816) (lf 5903651739295679725588) (lf 1597573)) (node (lf 94569074278532) (lf 737344) (lf 94569074278532) (lf 94569074278532)) (node (lf 100344827939107644646129676) (lf 1117015860944044096) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523800679) (lf 1130496975964553252) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269899) (lf 1026915282369413164) (lf 1071939182069088278) (lf 1269899)) (node (lf 3288719403) (lf 123151745187880) (lf 3288719403) (lf 3288719403)) (node (lf 122059885166742) (lf 8412724220483030745172) (lf 122059885166742) (lf 122059885166742)) (node (lf 3326217) (lf 1130512370872401982) (lf 3326217) (lf 3326217))) (node (node (lf 1220629) (lf 139647037456474) (lf 792724800862027814) (lf 1220629)) (node (lf 105015911211163) (lf 7527172396562072010796) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321377) (lf 1103489669972656136) (lf 15101321377) (lf 15101321377)) (node (lf 3391797) (lf 7231799291609604079624) (lf 3391797) (lf 3391797))) (node (node (lf 1302559) (lf 83569997987864) (lf 999907975907491910) (lf 1302559)) (node (lf 117111747289221) (lf 1117009263874179124) (lf 117111747289221) (lf 117111747289221)) (node (lf 109412288176133265261609034) (lf 1103472078725873686) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3539297) (lf 882780300735184904) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4630585349) (lf 13422878792) (lf 6493992585651732906004) (lf 4630585349)) (node (lf 22542605918217) (lf 116561923440716) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989319) (lf 954873079279550536) (lf 6375989319) (lf 6375989319)) (node (lf 893021) (lf 1103512761596231716) (lf 893021) (lf 893021))) (node (node (lf 647185) (lf 102263910039610) (lf 6272640670563140157472) (lf 647185)) (node (lf 11215841098488869093392) (lf 1035937872303685672) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15101141145) (lf 1117015860944044122) (lf 15101141145) (lf 15101141145)) (node (lf 3162391) (lf 134703462809670) (lf 3162391) (lf 3162391))) (node (node (lf 1252013892092182534) (lf 139647305891946) (lf 91266445082662) (lf 1252013892092182534)) (node (lf 69823216705567) (lf 1008900880974168108) (lf 69823216705567) (lf 69823216705567)) (node (lf 57731139018789) (lf 1103464381473275916) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408193) (lf 7305631303900850290696) (lf 3408193) (lf 3408193))) (node (node (lf 12819095707) (lf 13690830888) (lf 12819095707) (lf 12819095707)) (node (lf 12027736546106338197510) (lf 1144040757645852724) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 69826438291503) (lf 134700241387542) (lf 69826438291503) (lf 69826438291503)) (node (lf 3260783) (lf 6493920523659648335884) (lf 3260783) (lf 3260783)))) (node (node (node (lf 13221798021) (lf 15301640203) (lf 909808493958610964) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 15301640282) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396644407632502292496) (lf 1117002666804592712) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 14093884496544902398014) (lf 1130507971483648042) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1695903) (lf 109960223064128) (lf 8191237162221244547104) (lf 1695903)) (node (lf 1387172460461703188) (lf 125351037190184) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6510321749) (lf 9371981940512506298464) (lf 6510321749) (lf 6510321749)) (node (lf 3211553) (lf 5460866824533992112136) (lf 3211553) (lf 3211553))) (node (node (lf 1261021641035644936) (lf 139648178307096) (lf 96764003221552) (lf 1261021641035644936)) (node (lf 5033746499) (lf 900822184887795764) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 1130512367516958732) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195211) (lf 6494001586253917896712) (lf 3195211) (lf 3195211))) (node (node (lf 88521290481808) (lf 123156845821996) (lf 88521290481808) (lf 88521290481808)) (node (lf 57729259970569) (lf 9150503897146556252218) (lf 57729259970569) (lf 57729259970569)) (node (lf 1007735) (lf 1130511268944838682) (lf 1007735) (lf 1007735)) (node (lf 3539321) (lf 720652911562194956) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 548871) (lf 10200743947) (lf 909804097522712588) (lf 548871)) (node (lf 8338730055520019054755) (lf 112162668904506) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113263322349706) (lf 1144024264971190336) (lf 113263322349706) (lf 113263322349706)) (node (lf 1728691) (lf 1130512368859136032) (lf 1728691) (lf 1728691))) (node (node (lf 110510650499205) (lf 116557561364520) (lf 7453340372176197894166) (lf 110510650499205)) (node (lf 103915460059301) (lf 94562295316520) (lf 103915460059301) (lf 103915460059301)) (node (lf 14295802005) (lf 1026932872340865100) (lf 14295802005) (lf 14295802005)) (node (lf 3285391) (lf 134703463465030) (lf 3285391) (lf 3285391))) (node (node (lf 1204243) (lf 1026932871938015243) (lf 101166076461092) (lf 1204243)) (node (lf 1531963) (lf 94564040212524) (lf 1531963) (lf 1531963)) (node (lf 140202833862863) (lf 1130491476527284232) (lf 140202833862863) (lf 140202833862863)) (node (lf 3375405) (lf 7231790284410349322248) (lf 3375405) (lf 3375405))) (node (node (lf 6789122479188201341064) (lf 837753100688637976) (lf 104460584615998) (lf 6789122479188201341064)) (node (lf 97926681115943860034904068) (lf 954875276826345524) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 57731139051561) (lf 1130496974890811412) (lf 57731139051561) (lf 57731139051561)) (node (lf 3473755) (lf 882806691161735176) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597575) (lf 11543085063) (lf 7453178241490100633620) (lf 1597575)) (node (lf 125355869642884) (lf 868416) (lf 125355869642884) (lf 125355869642884)) (node (lf 112713499443340) (lf 136347495776320) (lf 112713499443340) (lf 112713499443340)) (node (lf 206716307161204) (lf 1130507971080994852) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 9887652990688889487364) (lf 1116987274916986924) (lf 6493992588950267789338) (lf 9887652990688889487364)) (node (lf 3154468903) (lf 139646432870440) (lf 3154468903) (lf 3154468903)) (node (lf 1745049) (lf 9371954912317672259668) (lf 1745049) (lf 1745049)) (node (lf 3260685) (lf 138001460822078) (lf 3260685) (lf 3260685))) (node (node (lf 46732801122309) (lf 1035951068658057312) (lf 909828290939273254) (lf 46732801122309)) (node (lf 9224227824150619963546) (lf 7822338316140471222316) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6913040483) (lf 1130514566271811592) (lf 6913040483) (lf 6913040483)) (node (lf 3522869) (lf 8191029983444245594120) (lf 3522869) (lf 3522869))) (node (node (lf 6375612447) (lf 1026904285038542872) (lf 6375612447) (lf 6375612447)) (node (lf 7822338331541218279556) (lf 136347495645236) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315742821) (lf 1103475377260806166) (lf 7315742821) (lf 7315742821)) (node (lf 3506533) (lf 8781541966586139164680) (lf 3506533) (lf 3506533)))) (node (node (node (lf 2483200005) (lf 14227767303) (lf 828753600833699860) (lf 2483200005)) (node (lf 57727112241161) (lf 126457528238156) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893198023) (lf 1117002666804461640) (lf 13893198023) (lf 13893198023)) (node (lf 2056381) (lf 134702523793446) (lf 2056381) (lf 2056381))) (node (node (lf 385055) (lf 102263641817146) (lf 8781397864592202580000) (lf 385055)) (node (lf 11879678096) (lf 112156226453544) (lf 11879678096) (lf 11879678096)) (node (lf 52233044189211) (lf 1117018059967332442) (lf 52233044189211) (lf 52233044189211)) (node (lf 3293463) (lf 138002265931850) (lf 3293463) (lf 3293463))) (node (node (lf 10268893331) (lf 10200973336) (lf 792726999885283370) (lf 10268893331)) (node (lf 12819325087) (lf 1116987273641672748) (lf 12819325087) (lf 12819325087)) (node (lf 107598678058756990325784612) (lf 1130491476795719692) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3522881) (lf 6125057697579801018376) (lf 3522881) (lf 3522881))) (node (node (lf 14966841503) (lf 15301640232) (lf 14966841503) (lf 14966841503)) (node (lf 15503777987) (lf 900822184887844922) (lf 15503777987) (lf 15503777987)) (node (lf 16040911055) (lf 134700241584150) (lf 16040911055) (lf 16040911055)) (node (lf 3482023) (lf 7305577262904345001996) (lf 3482023) (lf 3482023)))) (node (node (node (lf 188423) (lf 868359) (lf 1071938082557460500) (lf 188423)) (node (lf 102815948431523) (lf 17046683738) (lf 102815948431523) (lf 102815948431523)) (node (lf 6107603027) (lf 8412670172889455689804) (lf 6107603027) (lf 6107603027)) (node (lf 1153061709118554334) (lf 138000118448170) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 2214731789) (lf 125353654517824) (lf 87967910199328) (lf 2214731789)) (node (lf 12416606375) (lf 1026943867054456872) (lf 12416606375) (lf 12416606375)) (node (lf 15101305037) (lf 1117018059967381604) (lf 15101305037) (lf 15101305037)) (node (lf 3195173) (lf 6124949611188743929864) (lf 3195173) (lf 3195173))) (node (node (lf 10268893333) (lf 1026904284635398168) (lf 891820490707484740) (lf 10268893333)) (node (lf 13624713411) (lf 1035930175722176564) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526567) (lf 137998105182220) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457357) (lf 7305658325498614562824) (lf 3457357) (lf 3457357))) (node (node (lf 1008894837821472912) (lf 136350985551916) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13490512009) (lf 9371900854828492554298) (lf 13490512009) (lf 13490512009)) (node (lf 1007715) (lf 1130525562596212762) (lf 1007715) (lf 1007715)) (node (lf 3391869) (lf 738667311682322444) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 286739) (lf 774702708119928856) (lf 5682272796012252938260) (lf 286739)) (node (lf 29140078370853) (lf 125356808634426) (lf 29140078370853) (lf 29140078370853)) (node (lf 51132458688581) (lf 1026937269984591936) (lf 51132458688581) (lf 51132458688581)) (node (lf 958565) (lf 1103503965234642976) (lf 958565) (lf 958565))) (node (node (lf 900803497552822404) (lf 126453166161960) (lf 882787995705966614) (lf 900803497552822404)) (node (lf 97318390243469) (lf 1008900880973791272) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728663) (lf 1117004865827848268) (lf 1728663) (lf 1728663)) (node (lf 3449251) (lf 16443179088) (lf 3449251) (lf 3449251))) (node (node (lf 10134659219) (lf 1144026464867303500) (lf 891802891542118436) (lf 10134659219)) (node (lf 11585104751532957909034) (lf 94565113954348) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1144037465621381278) (lf 1130494775062216712) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3522861) (lf 8191020976244990836744) (lf 3522861) (lf 3522861))) (node (node (lf 10404224882845061103626) (lf 8265042148516679974936) (lf 107759119499332) (lf 10404224882845061103626)) (node (lf 125907840311491) (lf 1035940071326974004) (lf 125907840311491) (lf 125907840311491)) (node (lf 13282196222757367775272) (lf 1130514567077117972) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3244383) (lf 999900281473581064) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1335443) (lf 1105972) (lf 6272613642368306118676) (lf 1335443)) (node (lf 10846892702916925472774) (lf 116561655005256) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1695823) (lf 918844281186779208) (lf 1695823) (lf 1695823)) (node (lf 2056315) (lf 1103492970386636836) (lf 2056315) (lf 2056315))) (node (node (lf 95117487743109) (lf 112159514787892) (lf 101165405372442) (lf 95117487743109)) (node (lf 7449468967) (lf 1026922976333217832) (lf 7449468967) (lf 7449468967)) (node (lf 2040009) (lf 9150621005030519259220) (lf 2040009) (lf 2040009)) (node (lf 3211535) (lf 138001863278660) (lf 3211535) (lf 3211535))) (node (node (lf 954846693886673028) (lf 125351439925259) (lf 1071957877524906022) (lf 954846693886673028)) (node (lf 12685099180) (lf 9150503889449974857772) (lf 12685099180) (lf 12685099180)) (node (lf 15369789635) (lf 1130525561388253192) (lf 15369789635) (lf 15369789635)) (node (lf 3506491) (lf 6272586614173472079880) (lf 3506491) (lf 3506491))) (node (node (lf 4228112407) (lf 9371981900930087698456) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172896167501956) (lf 1117015860944044084) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7315693613) (lf 138001058545686) (lf 7315693613) (lf 7315693613)) (node (lf 3342697) (lf 999873891047030792) (lf 3342697) (lf 3342697)))) (node (node (node (lf 10000343173) (lf 737287) (lf 891813891221798932) (lf 10000343173)) (node (lf 57727649128457) (lf 14227816532) (lf 57727649128457) (lf 57727649128457)) (node (lf 16040714439) (lf 9150593976835685220424) (lf 16040714439) (lf 16040714439)) (node (lf 2007261) (lf 1130514568285077542) (lf 2007261) (lf 2007261))) (node (node (lf 1187979) (lf 1026922976333217803) (lf 882806692772347936) (lf 1187979)) (node (lf 3557187603) (lf 116554273030184) (lf 3557187603) (lf 3557187603)) (node (lf 104576584825608357357961290) (lf 1144040757645852762) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3522841) (lf 138003608223824) (lf 3522841) (lf 3522841))) (node (node (lf 1253527) (lf 112160387203096) (lf 8191237167718802685994) (lf 1253527)) (node (lf 139650796044446) (lf 1008900881645305900) (lf 139650796044446) (lf 139650796044446)) (node (lf 134155788370116) (lf 1130494775330652172) (lf 134155788370116) (lf 134155788370116)) (node (lf 3342661) (lf 7010501413119470108680) (lf 3342661) (lf 3342661))) (node (node (lf 35736342700049) (lf 17046683688) (lf 35736342700049) (lf 35736342700049)) (node (lf 44535120453701) (lf 900822186095870010) (lf 44535120453701) (lf 44535120453701)) (node (lf 2097390) (lf 1103472078994309146) (lf 2097390) (lf 2097390)) (node (lf 3506547) (lf 666609717644263436) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1237127) (lf 16643981323) (lf 6125039690877872898070) (lf 1237127)) (node (lf 837764100167843978) (lf 136354475212896) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14295916691) (lf 9371900864724097204300) (lf 14295916691) (lf 14295916691)) (node (lf 17249067257) (lf 138000118644778) (lf 17249067257) (lf 17249067257))) (node (node (lf 3288473609) (lf 136348770959424) (lf 828753601907441700) (lf 3288473609)) (node (lf 12416508055) (lf 1144037459110920232) (lf 12416508055) (lf 12416508055)) (node (lf 53332690034767) (lf 1144050653250650218) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260711) (lf 7010393326728413020168) (lf 3260711) (lf 3260711))) (node (node (lf 10268893321) (lf 774702702281457688) (lf 107764488405060) (lf 10268893321)) (node (lf 14161600707) (lf 125351036977204) (lf 14161600707) (lf 14161600707)) (node (lf 130857387704486) (lf 137998105378828) (lf 130857387704486) (lf 130857387704486)) (node (lf 3244369) (lf 747672311913824264) (lf 3244369) (lf 3244369))) (node (node (lf 2885984291) (lf 13422362676) (lf 2885984291) (lf 2885984291)) (node (lf 58829979623499) (lf 102261695660090) (lf 58829979623499) (lf 58829979623499)) (node (lf 811059) (lf 1130493677161185312) (lf 811059) (lf 811059)) (node (lf 3506557) (lf 828755799320117260) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1106053) (lf 1026904286984699928) (lf 7010438369321756573716) (lf 1106053)) (node (lf 55528894275589) (lf 139650460008506) (lf 55528894275589) (lf 55528894275589)) (node (lf 51132727140421) (lf 126450683035712) (lf 51132727140421) (lf 51132727140421)) (node (lf 2007269) (lf 1130534359092019232) (lf 2007269) (lf 2007269))) (node (node (lf 221195) (lf 139647305891880) (lf 891795196571336726) (lf 221195)) (node (lf 792728653582860428) (lf 4295393320) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14967005383) (lf 1035944469373599828) (lf 14967005383) (lf 14967005383)) (node (lf 3211529) (lf 16443179112) (lf 3211529) (lf 3211529))) (node (node (lf 10403111059) (lf 125351037190155) (lf 1071946878650482724) (lf 10403111059)) (node (lf 105016045559987) (lf 837764095804915756) (lf 105016045559987) (lf 105016045559987)) (node (lf 1585320401457348688) (lf 134702523547656) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244337) (lf 6124994647185017716744) (lf 3244337) (lf 3244337))) (node (node (lf 86871821664394) (lf 9371846792941266337816) (lf 1071964470836527172) (lf 86871821664394)) (node (lf 112713432342661) (lf 1008922871206674484) (lf 112713432342661) (lf 112713432342661)) (node (lf 61030211084331) (lf 1103466581167652886) (lf 61030211084331) (lf 61030211084331)) (node (lf 3408225) (lf 855758701360300040) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1089541) (lf 12482723851) (lf 7453205263087864905748) (lf 1089541)) (node (lf 10847144907794593103878) (lf 126457259802696) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449747535) (lf 9371864833728054919240) (lf 7449747535) (lf 7449747535)) (node (lf 1007675) (lf 1103503965503078436) (lf 1007675) (lf 1007675))) (node (node (lf 918813498284261508) (lf 126453166161972) (lf 891797393983979546) (lf 918813498284261508)) (node (lf 26941189365801) (lf 139646432968744) (lf 26941189365801) (lf 26941189365801)) (node (lf 15101239449) (lf 9372062998708729348180) (lf 15101239449) (lf 15101239449)) (node (lf 3326223) (lf 1130514570432561222) (lf 3326223) (lf 3326223))) (node (node (lf 116558434312324) (lf 126453166194790) (lf 891803991053746214) (lf 116558434312324)) (node (lf 69823350956091) (lf 8486457131592242069548) (lf 69823350956091) (lf 69823350956091)) (node (lf 1035953273856082082) (lf 666609718516678668) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3277119) (lf 6125039683181291503624) (lf 3277119) (lf 3277119))) (node (node (lf 10805829783) (lf 426024) (lf 10805829783) (lf 10805829783)) (node (lf 12027628456416746422278) (lf 1117018059967332404) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 69826438324327) (lf 1130511268676403222) (lf 69826438324327) (lf 69826438324327)) (node (lf 3457387) (lf 5903624713299868942348) (lf 3457387) (lf 3457387)))) (node (node (node (lf 11074117765) (lf 15033491552) (lf 882786896194338836) (lf 11074117765)) (node (lf 1400875) (lf 14227947604) (lf 1400875) (lf 1400875)) (node (lf 53331750395977) (lf 9150611991234194735176) (lf 53331750395977) (lf 53331750395977)) (node (lf 2089087) (lf 1130534359494672422) (lf 2089087) (lf 2089087))) (node (node (lf 1302667) (lf 102261695397899) (lf 999900283084193824) (lf 1302667)) (node (lf 12550824099) (lf 116555346772008) (lf 12550824099) (lf 12550824099)) (node (lf 1810525) (lf 9150612004428334268512) (lf 1810525) (lf 1810525)) (node (lf 3277083) (lf 134705073422430) (lf 3277083) (lf 3277083))) (node (node (lf 18143619768341) (lf 125354526933016) (lf 93465468338218) (lf 18143619768341)) (node (lf 175926222913568) (lf 9371972904725949218860) (lf 175926222913568) (lf 175926222913568)) (node (lf 1892455) (lf 1103486371706159116) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 8191093033839028895752) (lf 3260743) (lf 3260743))) (node (node (lf 10625612834976808763408) (lf 109962706092076) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 44535120453641) (lf 9150485882748046737466) (lf 44535120453641) (lf 44535120453641)) (node (lf 2097328) (lf 1130500273828397082) (lf 2097328) (lf 2097328)) (node (lf 3424633) (lf 7453160222693544607756) (lf 3424633) (lf 3424633)))) (node (node (node (lf 22541666230281) (lf 17046790270) (lf 720658410730946582) (lf 22541666230281)) (node (lf 26941055131661) (lf 136354743648356) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544308438262509879364) (lf 112157300310092) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2105569) (lf 1130514568956166192) (lf 2105569) (lf 2105569))) (node (node (lf 5436219409) (lf 109957203165191) (lf 8781397866791225835556) (lf 5436219409)) (node (lf 12819161239) (lf 1117019159478976552) (lf 12819161239) (lf 12819161239)) (node (lf 69825364451407) (lf 1130480481410842632) (lf 69825364451407) (lf 69825364451407)) (node (lf 3457321) (lf 5534689829625983565832) (lf 3457321) (lf 3457321))) (node (node (lf 10805780629) (lf 774702705905336344) (lf 1071965575314260038) (lf 10805780629)) (node (lf 1613893) (lf 139646432968756) (lf 1613893) (lf 1613893)) (node (lf 66527500755045) (lf 1130488178797658132) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391829) (lf 7010528434717234380808) (lf 3391829) (lf 3391829))) (node (node (lf 11476967587) (lf 15033172020) (lf 11476967587) (lf 11476967587)) (node (lf 99740291179273090748661770) (lf 9371954898024021098554) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007267) (lf 1130496975696117792) (lf 2007267) (lf 2007267)) (node (lf 3408255) (lf 882806691430170636) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 155653) (lf 123154362793995) (lf 882782498147827724) (lf 155653)) (node (lf 15235080355) (lf 17046683700) (lf 15235080355) (lf 15235080355)) (node (lf 927853687049044106) (lf 9372062984415078187066) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056371) (lf 1103486373048336416) (lf 2056371) (lf 2056371))) (node (node (lf 79791760605864921497911300) (lf 109960223064104) (lf 765694405394120726) (lf 79791760605864921497911300)) (node (lf 11068532859376786243596) (lf 16643981418) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 117112149942421) (lf 1008918473831350348) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227907) (lf 138001461477438) (lf 3227907) (lf 3227907))) (node (node (lf 11879456905) (lf 1117002668079775816) (lf 7305703376888051138596) (lf 11879456905)) (node (lf 104465551376534) (lf 900814488306352172) (lf 104465551376534) (lf 104465551376534)) (node (lf 15101321423) (lf 1103466580228128776) (lf 15101321423) (lf 15101321423)) (node (lf 3260715) (lf 6493920521460625080328) (lf 3260715) (lf 3260715))) (node (node (lf 10805780617) (lf 83569997676568) (lf 130854232637544) (lf 10805780617)) (node (lf 55531042086981) (lf 1035937872303685684) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273269289) (lf 1103473178103300116) (lf 57731273269289) (lf 57731273269289)) (node (lf 3359067) (lf 7010555456314998652936) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1138823) (lf 327687) (lf 6125012668180596998164) (lf 1138823)) (node (lf 125355869642914) (lf 15033172032) (lf 125355869642914) (lf 125355869642914)) (node (lf 112713566560397) (lf 1117018059967332416) (lf 112713566560397) (lf 112713566560397)) (node (lf 2039929) (lf 1130500274499485732) (lf 2039929) (lf 2039929))) (node (node (lf 1400971) (lf 1035922481624170540) (lf 6125039693076896153626) (lf 1400971)) (node (lf 3288719399) (lf 125351036878888) (lf 3288719399) (lf 3288719399)) (node (lf 1843413) (lf 8486511196778003169364) (lf 1843413) (lf 1843413)) (node (lf 3178765) (lf 1130514569895690302) (lf 3178765) (lf 3178765))) (node (node (lf 29138736029715) (lf 139646433181707) (lf 855785095410728998) (lf 29138736029715)) (node (lf 102816351084699) (lf 7822320301741961707564) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101304993) (lf 1130511267736879112) (lf 15101304993) (lf 15101304993)) (node (lf 3424565) (lf 7305586267904576503816) (lf 3424565) (lf 3424565))) (node (node (lf 2214846491) (lf 1143997876692271128) (lf 1071967769371410506) (lf 2214846491)) (node (lf 125907840311429) (lf 123151745499188) (lf 125907840311429) (lf 125907840311429)) (node (lf 109412288176133265261609002) (lf 1130493676490096662) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3391845) (lf 891787498379329544) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1409392645) (lf 13422911560) (lf 738671709728833556) (lf 1409392645)) (node (lf 57727112241189) (lf 13690945612) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449731143) (lf 9371900862525073948744) (lf 7449731143) (lf 7449731143)) (node (lf 1711434936395595868) (lf 1130534359360454692) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 253963) (lf 900822189384204346) (lf 828753601639006240) (lf 253963)) (node (lf 11215908654132681342992) (lf 1117002666804314152) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16711950489) (lf 1144037459110920282) (lf 16711950489) (lf 16711950489)) (node (lf 3211543) (lf 138001997692998) (lf 3211543) (lf 3211543))) (node (node (lf 1252017190694215686) (lf 1144050654123114616) (lf 999890383721447462) (lf 1252017190694215686)) (node (lf 11732417495893935505438) (lf 1026915279752085548) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 59930162274341) (lf 1130485979237498892) (lf 59930162274341) (lf 59930162274341)) (node (lf 3440961) (lf 720650712538939400) (lf 3440961) (lf 3440961))) (node (node (lf 14966579355) (lf 14227767336) (lf 14966579355) (lf 14966579355)) (node (lf 13893181639) (lf 136347495776308) (lf 13893181639) (lf 13893181639)) (node (lf 13503516619794991923246) (lf 137998776270870) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3285391) (lf 828743704692031500) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7231862348606289805445) (lf 15301959780) (lf 909808495569223700) (lf 7231862348606289805445)) (node (lf 90068884478223274941366282) (lf 15435874394) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396644407632502259728) (lf 1144024264971468872) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 14093884496544365527102) (lf 1130511270018580522) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 927828394321723526) (lf 109960491499584) (lf 8781532972581023940640) (lf 927828394321723526)) (node (lf 11363716796102272647188) (lf 126450683035688) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510321741) (lf 1144037459111002208) (lf 6510321741) (lf 6510321741)) (node (lf 3244321) (lf 5534653800828964536328) (lf 3244321) (lf 3244321))) (node (node (lf 1261025489527685128) (lf 774702701744554008) (lf 882809992917844030) (lf 1261025489527685128)) (node (lf 5570650179) (lf 954865381221548084) (lf 5570650179) (lf 5570650179)) (node (lf 108203214782563847118798886) (lf 1103492968776024076) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244363) (lf 828753600028393480) (lf 3244363) (lf 3244363))) (node (node (lf 1008894837821472912) (lf 125355869110316) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 57729796874249) (lf 954865381624414266) (lf 57729796874249) (lf 57729796874249)) (node (lf 974947) (lf 1130512368456482842) (lf 974947) (lf 974947)) (node (lf 3187075) (lf 6125057699778824273932) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 155659) (lf 10201686040) (lf 76972793921548) (lf 155659)) (node (lf 1351717) (lf 116560715481146) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 1117004865827602496) (lf 1679437) (lf 1679437)) (node (lf 1126034062429536434) (lf 1130514567882424352) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 684626317392527492) (lf 9328869416) (lf 8191210135125922136086) (lf 684626317392527492)) (node (lf 95119232770189) (lf 918828887084204072) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002017000365523092) (lf 9150611993433217990732) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3318163) (lf 138001998348358) (lf 3318163) (lf 3318163))) (node (node (lf 1543675923) (lf 1035940073810214988) (lf 7305793448880598712356) (lf 1543675923)) (node (lf 34638576115755) (lf 1008900880973856812) (lf 34638576115755) (lf 34638576115755)) (node (lf 140202833862815) (lf 1103472077786349576) (lf 140202833862815) (lf 140202833862815)) (node (lf 3391789) (lf 7305577260705321746440) (lf 3391789) (lf 3391789))) (node (node (lf 1269787) (lf 9371783742546483036184) (lf 891820483728162884) (lf 1269787)) (node (lf 112713432342723) (lf 112156226453556) (lf 112713432342723) (lf 112713432342723)) (node (lf 66527500509225) (lf 134702523645972) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490139) (lf 891813890416492552) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1204363) (lf 11543085067) (lf 693635711844433940) (lf 1204363)) (node (lf 1368103) (lf 16643981376) (lf 1368103) (lf 1368103)) (node (lf 120960038027404) (lf 139646433312832) (lf 120960038027404) (lf 120960038027404)) (node (lf 206716307144808) (lf 1103489671851704356) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 9887797105876965343236) (lf 102263909990452) (lf 828753601236353050) (lf 9887797105876965343236)) (node (lf 4228243499) (lf 102258876825640) (lf 4228243499) (lf 4228243499)) (node (lf 1843401) (lf 1026937270387376212) (lf 1843401) (lf 1843401)) (node (lf 3293453) (lf 1130534361105285182) (lf 3293453) (lf 3293453))) (node (node (lf 10182836929063844724740) (lf 1117015861950873696) (lf 101166210482214) (lf 10182836929063844724740)) (node (lf 9224218816401005428890) (lf 8412634126500250615852) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 7181475939) (lf 134699301863432) (lf 7181475939) (lf 7181475939)) (node (lf 3359035) (lf 675614717875765256) (lf 3359035) (lf 3359035))) (node (node (lf 2080595991) (lf 9150611964845915668504) (lf 2080595991) (lf 2080595991)) (node (lf 8412634141899923931268) (lf 139646433181748) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315742797) (lf 1130496975025029142) (lf 7315742797) (lf 7315742797)) (node (lf 3539301) (lf 909801896888844296) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4630683653) (lf 14228185172) (lf 7010510426915794632724) (lf 4630683653)) (node (lf 26940786647049) (lf 13691076684) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972619) (lf 1144024264971337800) (lf 14966972619) (lf 14966972619)) (node (lf 2105589) (lf 138001058676774) (lf 2105589) (lf 2105589))) (node (node (lf 647199) (lf 102263910252602) (lf 7231889376796291186720) (lf 647199)) (node (lf 1466419) (lf 1026932871938015272) (lf 1466419) (lf 1466419)) (node (lf 51133398212635) (lf 1144039658134208602) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326231) (lf 1130525565817438282) (lf 3326231) (lf 3326231))) (node (node (lf 10268893331) (lf 102264782405656) (lf 101166479114282) (lf 10268893331)) (node (lf 17114325179) (lf 1144008871808548908) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076771388835266596) (lf 1103472078054785036) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3547567) (lf 6272631650169745866760) (lf 3547567) (lf 3547567))) (node (node (lf 8191210140627843104918) (lf 15435874344) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15503843527) (lf 1026922976333267002) (lf 15503843527) (lf 15503843527)) (node (lf 17114718415) (lf 137998776467478) (lf 17114718415) (lf 17114718415)) (node (lf 3359091) (lf 7453151215494289850380) (lf 3359091) (lf 3359091)))) (node (node (node (lf 319495) (lf 868363) (lf 5903651740395191353366) (lf 319495)) (node (lf 837764100167843978) (lf 125359358771296) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6107586579) (lf 8486457149184428113996) (lf 6107586579) (lf 6107586579)) (node (lf 1153061709118554302) (lf 1103503965905731626) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 3288473613) (lf 126452897726528) (lf 999887085186564128) (lf 3288473613)) (node (lf 12416606359) (lf 1035951066443415592) (lf 12416606359) (lf 12416606359)) (node (lf 14832804045) (lf 1144039658134257764) (lf 14832804045) (lf 14832804045)) (node (lf 3162407) (lf 6272523563778688778248) (lf 3162407) (lf 3162407))) (node (node (lf 88520954929289) (lf 1035911484024356888) (lf 909834889216999492) (lf 88520954929289)) (node (lf 14161584323) (lf 102261695397940) (lf 14161584323) (lf 14161584323)) (node (lf 127008828350631) (lf 1103503963892465676) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359055) (lf 7453232278088559411208) (lf 3359055) (lf 3359055))) (node (node (lf 123156108083344) (lf 139649520484396) (lf 123156108083344) (lf 123156108083344)) (node (lf 13490495625) (lf 1008908577555562554) (lf 13490495625) (lf 13490495625)) (node (lf 1007699) (lf 137999044902938) (lf 1007699) (lf 1007699)) (node (lf 3416479) (lf 828753600296828940) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548883) (lf 837753102903230488) (lf 6124994653782087483412) (lf 548883)) (node (lf 55528357437477) (lf 126456320278586) (lf 55528357437477) (lf 55528357437477)) (node (lf 42336231399437) (lf 1117009263874179136) (lf 42336231399437) (lf 42336231399437)) (node (lf 958549) (lf 1130525562998865952) (lf 958549) (lf 958549))) (node (node (lf 900803498022609030) (lf 9329000488) (lf 8191237156723686408214) (lf 900803498022609030)) (node (lf 103915728511117) (lf 94565113888808) (lf 103915728511117) (lf 103915728511117)) (node (lf 1827015) (lf 9372062994310682837068) (lf 1827015) (lf 1827015)) (node (lf 3514795) (lf 16845832272) (lf 3514795) (lf 3514795))) (node (node (lf 10403094675) (lf 1026937269984591883) (lf 891802893152731172) (lf 10403094675)) (node (lf 11585104751532957909018) (lf 1116987273641361452) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1843297) (lf 1103475376321282056) (lf 1843297) (lf 1843297)) (node (lf 3522863) (lf 666607518621007880) (lf 3522863) (lf 3522863))) (node (node (lf 10404368998033136959498) (lf 8412616101106624823320) (lf 1071964470836330564) (lf 10404368998033136959498)) (node (lf 125908377182403) (lf 112157300195380) (lf 125908377182403) (lf 125908377182403)) (node (lf 13282196222757233557544) (lf 137998642053140) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3277151) (lf 101164197412872) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597587) (lf 425995) (lf 828750302298767380) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 13422510152) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465227) (lf 8412634141893413404744) (lf 5436465227) (lf 5436465227)) (node (lf 1040507) (lf 1130514568150859812) (lf 1040507) (lf 1040507))) (node (node (lf 112711552868493) (lf 6040223755) (lf 7453340374375221149722) (lf 112711552868493)) (node (lf 7449600047) (lf 102261695397928) (lf 7449600047) (lf 7449600047)) (node (lf 1646745) (lf 9371981933915436531796) (lf 1646745) (lf 1646745)) (node (lf 3244303) (lf 1130525565414785092) (lf 3244303) (lf 3244303))) (node (node (lf 116558434312338) (lf 1117018061242564708) (lf 7453340380972290916390) (lf 116558434312338)) (node (lf 1564735) (lf 954857685043019820) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 134699302060040) (lf 15369789603) (lf 15369789603)) (node (lf 3522875) (lf 7305604282303086018568) (lf 3522875) (lf 3522875))) (node (node (lf 6375596055) (lf 1116976278525526040) (lf 6375596055) (lf 6375596055)) (node (lf 1630279) (lf 1144037459110920244) (lf 1630279) (lf 1630279)) (node (lf 7315497005) (lf 1103486372377247766) (lf 7315497005) (lf 7315497005)) (node (lf 3359083) (lf 1071931485487693832) (lf 3359083) (lf 3359083)))) (node (node (node (lf 11074084997) (lf 737291) (lf 101165002719252) (lf 11074084997)) (node (lf 10920688686960707141640) (lf 123159530176596) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 16040845519) (lf 9371954905720602493000) (lf 16040845519) (lf 16040845519)) (node (lf 2007229) (lf 137999850012710) (lf 2007229) (lf 2007229))) (node (node (lf 1187975) (lf 1026922978950807610) (lf 891813892027105312) (lf 1187975)) (node (lf 1532083) (lf 1008922871206674472) (lf 1532083) (lf 1532083)) (node (lf 104576584825608357357961242) (lf 136347495776346) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162395) (lf 16442523728) (lf 3162395) (lf 3162395))) (node (node (lf 1237139) (lf 116558433779736) (lf 882798992432857130) (lf 1237139)) (node (lf 35738356162593) (lf 9150593961442522431532) (lf 35738356162593) (lf 35738356162593)) (node (lf 134155788370084) (lf 1130496974353940492) (lf 134155788370084) (lf 134155788370084)) (node (lf 3162439) (lf 7231862342004387381256) (lf 3162439) (lf 3162439))) (node (node (lf 53328528744465) (lf 11543150636) (lf 53328528744465) (lf 53328528744465)) (node (lf 57729259987013) (lf 8265042167208377647162) (lf 57729259987013) (lf 57729259987013)) (node (lf 17181819056) (lf 1130493676758532122) (lf 17181819056) (lf 17181819056)) (node (lf 3252619) (lf 8781316788803793485836) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1368199) (lf 16644137080) (lf 828750302432985110) (lf 1368199)) (node (lf 102266058326154) (lf 139653010145376) (lf 102266058326154) (lf 102266058326154)) (node (lf 1728707) (lf 1008918473160212556) (lf 1728707) (lf 1728707)) (node (lf 2105599) (lf 1130534359763107882) (lf 2105599) (lf 2105599))) (node (node (lf 5435957257) (lf 139646432968715) (lf 747687703466000420) (lf 5435957257)) (node (lf 12819259559) (lf 1035953265466703912) (lf 12819259559) (lf 12819259559)) (node (lf 69825498701915) (lf 137998776573974) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309863) (lf 7231754255613330292744) (lf 3309863) (lf 3309863))) (node (node (lf 12416393367) (lf 8264916047727113371672) (lf 1071964475802632260) (lf 12416393367)) (node (lf 15235342531) (lf 126450682822708) (lf 15235342531) (lf 15235342531)) (node (lf 127008761233574) (lf 1103512759985618956) (lf 127008761233574) (lf 127008761233574)) (node (lf 3260753) (lf 8781397851398063046664) (lf 3260753) (lf 3260753))) (node (node (lf 6644080675) (lf 13690830900) (lf 6644080675) (lf 6644080675)) (node (lf 50033081278531) (lf 1116994970223067194) (lf 50033081278531) (lf 50033081278531)) (node (lf 679987) (lf 1103473178908606496) (lf 679987) (lf 679987)) (node (lf 3539325) (lf 765688907835981836) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1138821) (lf 1035911486239457304) (lf 7305586274501646270484) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 13422362688) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 59928820162629) (lf 7114276928) (lf 59928820162629) (lf 59928820162629)) (node (lf 2007253) (lf 1103473179177041956) (lf 2007253) (lf 2007253))) (node (node (lf 352267) (lf 900814492802809900) (lf 909809593470238742) (lf 352267)) (node (lf 846773498580123788) (lf 109955995041832) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14967005335) (lf 116555346821204) (lf 14967005335) (lf 14967005335)) (node (lf 3227913) (lf 16845832296) (lf 3227913) (lf 3227913))) (node (node (lf 12013756563) (lf 126453166162010) (lf 828755801064947750) (lf 12013756563)) (node (lf 105016045559979) (lf 9371783753541599313964) (lf 105016045559979) (lf 105016045559979)) (node (lf 1585320401457348640) (lf 138001058430984) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3309873) (lf 6272568599774962565128) (lf 3309873) (lf 3309873))) (node (node (lf 102265185853578) (lf 8412634115505134338072) (lf 909835983359918150) (lf 102265185853578)) (node (lf 125908377215173) (lf 1026937269984591924) (lf 125908377215173) (lf 125908377215173)) (node (lf 59930565173291) (lf 1130488178931875862) (lf 59930565173291) (lf 59930565173291)) (node (lf 3440993) (lf 855758702970912776) (lf 3440993) (lf 3440993)))) (node (node (node (lf 872488965) (lf 12483387450) (lf 8191075026037589147668) (lf 872488965)) (node (lf 15503515811) (lf 13422641224) (lf 15503515811) (lf 15503515811)) (node (lf 5302214727) (lf 954873078205808712) (lf 5302214727) (lf 5302214727)) (node (lf 2089211) (lf 1130525563267301412) (lf 2089211) (lf 2089211))) (node (node (lf 7527046280383705464964) (lf 9329000500) (lf 6125057710773940551712) (lf 7527046280383705464964)) (node (lf 35737416622125) (lf 918844280247222312) (lf 35737416622125) (lf 35737416622125)) (node (lf 16711852233) (lf 1026943867054456922) (lf 16711852233) (lf 16711852233)) (node (lf 3178773) (lf 134703462613062) (lf 3178773) (lf 3178773))) (node (node (lf 1237015) (lf 1117019160754192486) (lf 891803992664358950) (lf 1237015)) (node (lf 69823350956079) (lf 954857686116761644) (lf 69823350956079) (lf 69823350956079)) (node (lf 1876069) (lf 1103463281961631756) (lf 1876069) (lf 1876069)) (node (lf 3309887) (lf 6272613635771236352008) (lf 3309887) (lf 3309887))) (node (node (lf 12819112095) (lf 12482723880) (lf 12819112095) (lf 12819112095)) (node (lf 98531217785703672605851654) (lf 1144039658134208564) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076833871) (lf 1130512368188047382) (lf 61030076833871) (lf 61030076833871)) (node (lf 3244397) (lf 6051198665889813790732) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13221601413) (lf 15033171979) (lf 882786897804951572) (lf 13221601413)) (node (lf 58827831877675) (lf 136353669906516) (lf 58827831877675) (lf 58827831877675)) (node (lf 53331750363153) (lf 9371972920119112007752) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826438225983) (lf 1130500274902138922) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1695883) (lf 102263910383674) (lf 101165808025632) (lf 1695883)) (node (lf 12550824083) (lf 1117009263874179112) (lf 12550824083) (lf 12550824083)) (node (lf 6510321755) (lf 9371972933313251541088) (lf 6510321755) (lf 6510321755)) (node (lf 3293467) (lf 138003608305758) (lf 3293467) (lf 3293467))) (node (node (lf 13745439023113) (lf 126454038577176) (lf 101166881767472) (lf 13745439023113)) (node (lf 1597507) (lf 9150620983040286703660) (lf 1597507) (lf 1597507)) (node (lf 61029942616135) (lf 1130507969470382092) (lf 61029942616135) (lf 61029942616135)) (node (lf 3293511) (lf 738665112659066888) (lf 3293511) (lf 3293511))) (node (node (lf 10625756950164884619280) (lf 112161729380396) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 57729259986953) (lf 918836584605384762) (lf 57729259986953) (lf 57729259986953)) (node (lf 958563) (lf 134702523695130) (lf 958563) (lf 958563)) (node (lf 3449251) (lf 675616915288408076) (lf 3449251) (lf 3449251)))) (node (node (node (lf 40134926016521) (lf 94567328481320) (lf 6272631657866327261206) (lf 40134926016521)) (node (lf 24741897609229) (lf 139653278580836) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544308438262509879316) (lf 1117004865827717196) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3162371) (lf 138000521101360) (lf 3162371) (lf 3162371))) (node (node (lf 9731940489) (lf 1008916276754251848) (lf 6494019616045590200356) (lf 9731940489)) (node (lf 104465954128038) (lf 1144040757645852712) (lf 104465954128038) (lf 104465954128038)) (node (lf 12913153249393756454942) (lf 1103463281693196296) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522857) (lf 5682263782215928414216) (lf 3522857) (lf 3522857))) (node (node (lf 101715094446217) (lf 9371720692151699734552) (lf 111063023091786) (lf 101715094446217)) (node (lf 46734143692867) (lf 954873077803057204) (lf 46734143692867) (lf 46734143692867)) (node (lf 57731273498697) (lf 1103469879568367636) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424597) (lf 7453250292487068925960) (lf 3424597) (lf 3424597))) (node (node (lf 12013838499) (lf 15301640244) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385855918090) (lf 1026922976736215098) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007251) (lf 1130500274231050272) (lf 2007251) (lf 2007251)) (node (lf 3441023) (lf 891813890684928012) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 286725) (lf 10200743943) (lf 891789697402585100) (lf 286725)) (node (lf 12013887651) (lf 12482773050) (lf 12013887651) (lf 12013887651)) (node (lf 113263389532298) (lf 109957203165248) (lf 113263389532298) (lf 113263389532298)) (node (lf 1859795) (lf 1130507970812559392) (lf 1859795) (lf 1859795))) (node (node (lf 79791760605869319544422404) (lf 109960491499560) (lf 8191120063133374562326) (lf 79791760605869319544422404)) (node (lf 97318390292645) (lf 17046683754) (lf 97318390292645) (lf 97318390292645)) (node (lf 14832804037) (lf 9150593979034708475980) (lf 14832804037) (lf 14832804037)) (node (lf 3252619) (lf 134703329247300) (lf 3252619) (lf 3252619))) (node (node (lf 11879587985) (lf 112159514902604) (lf 7453277329477995986980) (lf 11879587985)) (node (lf 16711622809) (lf 918828887084269612) (lf 16711622809) (lf 16711622809)) (node (lf 17114603743) (lf 1130488177992351752) (lf 17114603743) (lf 17114603743)) (node (lf 3309867) (lf 828743704423596040) (lf 3309867) (lf 3309867))) (node (node (lf 12416458905) (lf 1143997876691959832) (lf 891817185193279550) (lf 12416458905)) (node (lf 97926090784102505085681668) (lf 1117002666804314164) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500738633) (lf 1130494775867523092) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391835) (lf 792708306576998408) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1204359) (lf 327691) (lf 7010456383720266088468) (lf 1204359)) (node (lf 125355399856260) (lf 15301640256) (lf 125355399856260) (lf 125355399856260)) (node (lf 121509793800333) (lf 1144039658134208576) (lf 121509793800333) (lf 121509793800333)) (node (lf 1693419988264583272) (lf 134702523777060) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1663115) (lf 94565113888779) (lf 828750302701420570) (lf 1663115)) (node (lf 4228259887) (lf 126450682724392) (lf 4228259887) (lf 4228259887)) (node (lf 1745097) (lf 1008922871877861460) (lf 1745097) (lf 1745097)) (node (lf 3195149) (lf 138001460625470) (lf 3195149) (lf 3195149))) (node (node (lf 46732801122323) (lf 139647305891930) (lf 882806693175001126) (lf 46732801122323)) (node (lf 9224227824150620029098) (lf 8412616112101741101100) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214564941984) (lf 1103490769484300296) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3473717) (lf 7453160220494521352200) (lf 3473717) (lf 3473717))) (node (node (lf 2214846487) (lf 1008889886529028120) (lf 122052770775120) (lf 2214846487)) (node (lf 125908377182341) (lf 125351037190196) (lf 125908377182341) (lf 125908377182341)) (node (lf 109412288167125515646877738) (lf 1103473178237517846) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3424613) (lf 8191246156226359771144) (lf 3424613) (lf 3424613)))) (node (node (node (lf 2483134469) (lf 13690830859) (lf 6272640663966070390804) (lf 2483134469)) (node (lf 26940786663433) (lf 123158993305676) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449862223) (lf 1008916274136957000) (lf 7449862223) (lf 7449862223)) (node (lf 2105595) (lf 1130496976098770982) (lf 2105595) (lf 2105595))) (node (node (lf 385035) (lf 918836587893719098) (lf 8191102054232423186464) (lf 385035)) (node (lf 11215908654132681310224) (lf 1144024264971190312) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16711753881) (lf 1035953265466703962) (lf 16711753881) (lf 16711753881)) (node (lf 3227927) (lf 1130534361642156102) (lf 3227927) (lf 3227927))) (node (node (lf 1252017190627065862) (lf 10200875032) (lf 1071947978162110502) (lf 1252017190627065862)) (node (lf 11732696719620923834398) (lf 1035922479141044268) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 107598678076773038304280644) (lf 1130488178260787212) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473729) (lf 8191075019440519381000) (lf 3473729) (lf 3473729))) (node (node (lf 12819095703) (lf 737320) (lf 12819095703) (lf 12819095703)) (node (lf 127007486189767) (lf 139646433312820) (lf 127007486189767) (lf 127007486189767)) (node (lf 13503584176538181550126) (lf 1103503964563554326) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3309935) (lf 7010429357724455305228) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1105927) (lf 15435874315) (lf 81370840432660) (lf 1105927)) (node (lf 90068884532267570048622602) (lf 868442) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12396644407632368042000) (lf 9372062992111659581512) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 141304358887647) (lf 1130512369530224682) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1187857) (lf 112159514787904) (lf 891800692518862880) (lf 1187857)) (node (lf 1387172460461588500) (lf 7114276904) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6241820749) (lf 9372063005305799114848) (lf 6241820749) (lf 6241820749)) (node (lf 3277089) (lf 5903588682303826657288) (lf 3277089) (lf 3277089))) (node (node (lf 1261025489527668744) (lf 83566373699608) (lf 909831590682116158) (lf 1261025489527668744)) (node (lf 6644392003) (lf 102260621656116) (lf 6644392003) (lf 6644392003)) (node (lf 108203214755541699262988326) (lf 1130514566540247052) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3260747) (lf 7010510420318724866056) (lf 3260747) (lf 3260747))) (node (node (lf 123156108132504) (lf 126455380754476) (lf 123156108132504) (lf 123156108132504)) (node (lf 13490512069) (lf 8412670162993851039802) (lf 13490512069) (lf 13490512069)) (node (lf 974931) (lf 1130514567479771162) (lf 974931) (lf 974931)) (node (lf 3219847) (lf 6493992581253686394892) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 286731) (lf 83571943735320) (lf 999876090070286348) (lf 286731)) (node (lf 29139809902627) (lf 12482986042) (lf 29139809902627) (lf 29139809902627)) (node (lf 44535388921925) (lf 116554273030208) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007157) (lf 134700912476192) (lf 2007157) (lf 2007157))) (node (node (lf 7379382255801213173892) (lf 125353654517800) (lf 7305793441184017317910) (lf 7379382255801213173892)) (node (lf 103915460059277) (lf 954857684640038952) (lf 103915460059277) (lf 103915460059277)) (node (lf 1827027) (lf 9371972922318135263308) (lf 1827027) (lf 1827027)) (node (lf 3350935) (lf 134703731900490) (lf 3350935) (lf 3350935))) (node (node (lf 1812111379) (lf 112159515033676) (lf 882795692287361060) (lf 1812111379)) (node (lf 34638576050203) (lf 1026915279751774252) (lf 34638576050203) (lf 34638576050203)) (node (lf 17114587343) (lf 1130493675550572552) (lf 17114587343) (lf 17114587343)) (node (lf 3440941) (lf 7453151213295266594824) (lf 3440941) (lf 3440941))) (node (node (lf 50031738740763) (lf 1026904284635594776) (lf 891820485338775620) (lf 50031738740763)) (node (lf 125907571876035) (lf 1008918473160097844) (lf 125907571876035) (lf 125907571876035)) (node (lf 13282196222757368004680) (lf 1130507970007253012) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3162463) (lf 909828288926007304) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1335435) (lf 11543863340) (lf 693635713455046676) (lf 1335435)) (node (lf 25841275035683) (lf 17046683712) (lf 25841275035683) (lf 25841275035683)) (node (lf 990904631520952460) (lf 1144050653250650176) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17249018041) (lf 1103490771363348516) (lf 17249018041) (lf 17249018041))) (node (node (lf 81000834017446539126980612) (lf 9328656436) (lf 7453232287984164061210) (lf 81000834017446539126980612)) (node (lf 7449468971) (lf 102260621656104) (lf 7449468971) (lf 7449468971)) (node (lf 2040033) (lf 9150611997831264501844) (lf 2040033) (lf 2040033)) (node (lf 3326221) (lf 1130512371275055172) (lf 3326221) (lf 3326221))) (node (node (lf 10182981044251920580612) (lf 1117015862219309152) (lf 999900283486847014) (lf 10182981044251920580612)) (node (lf 9224227823600260169882) (lf 8486421102795223040044) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7181492323) (lf 137997836746760) (lf 7181492323) (lf 7181492323)) (node (lf 3391803) (lf 6051225685288554807304) (lf 3391803) (lf 3391803))) (node (node (lf 4228112411) (lf 9371972893730832941080) (lf 4228112411) (lf 4228112411)) (node (lf 8412670170696942895236) (lf 1026943867054456884) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742765) (lf 1130500273559961622) (lf 7315742765) (lf 7315742765)) (node (lf 3457383) (lf 909801898499457032) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4630814725) (lf 14227767307) (lf 747678908983590932) (lf 4630814725)) (node (lf 57727649128485) (lf 136353133035596) (lf 57727649128485) (lf 57727649128485)) (node (lf 16040714443) (lf 8412724213885960978504) (lf 16040714443) (lf 16040714443)) (node (lf 2105565) (lf 1130507971215212582) (lf 2105565) (lf 2105565))) (node (node (lf 647215) (lf 1008908577555300359) (lf 765699904562872352) (lf 647215)) (node (lf 3959857203) (lf 1035940071326973992) (lf 3959857203) (lf 3959857203)) (node (lf 52232909905947) (lf 126450951569498) (lf 52232909905947) (lf 52232909905947)) (node (lf 3408153) (lf 138002266128458) (lf 3408153) (lf 3408153))) (node (node (lf 10671562903) (lf 10201071640) (lf 7453340383171314171946) (lf 10671562903)) (node (lf 140200551866527) (lf 8412724198492798189612) (lf 140200551866527) (lf 140200551866527)) (node (lf 107598678076773038304034852) (lf 1130493675819008012) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3178821) (lf 6493992579054663139336) (lf 3178821) (lf 3178821))) (node (node (lf 1318945) (lf 868392) (lf 1318945) (lf 1318945)) (node (lf 8486430125394151096454) (lf 102261695447098) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139654017630414) (lf 1130534358420930582) (lf 139654017630414) (lf 139654017630414)) (node (lf 3391859) (lf 666609716033650700) (lf 3391859) (lf 3391859)))) (node (node (node (lf 581639) (lf 1138794) (lf 7010456384819777716246) (lf 581639)) (node (lf 94569476931722) (lf 126458870415456) (lf 94569476931722) (lf 94569476931722)) (node (lf 1745107) (lf 954875278302806092) (lf 1745107) (lf 1745107)) (node (lf 1153061709118423230) (lf 1130525563669954602) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 5435957261) (lf 126453166161984) (lf 1071944679627227168) (lf 5435957261)) (node (lf 12819308711) (lf 123152416636968) (lf 12819308711) (lf 12819308711)) (node (lf 123160135106764) (lf 9372063007504822370404) (lf 123160135106764) (lf 123160135106764)) (node (lf 3211559) (lf 6493884492663606050824) (lf 3211559) (lf 3211559))) (node (node (lf 10805780631) (lf 1116976278524985368) (lf 107764488208452) (lf 10805780631)) (node (lf 15235326147) (lf 109955995140148) (lf 15235326147) (lf 15235326147)) (node (lf 131407143297191) (lf 1130525561656688652) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178833) (lf 747672310303211528) (lf 3178833) (lf 3178833))) (node (node (lf 1335331) (lf 12482723892) (lf 1335331) (lf 1335331)) (node (lf 110514207752328) (lf 1026922976333479994) (lf 110514207752328) (lf 110514207752328)) (node (lf 1007667) (lf 1130534358689366042) (lf 1007667) (lf 1007667)) (node (lf 3441021) (lf 747674509326467084) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 548899) (lf 900803497418096664) (lf 6272568606372032331796) (lf 548899)) (node (lf 55528894308389) (lf 12483117114) (lf 55528894308389) (lf 55528894308389)) (node (lf 51132458688525) (lf 1144030862041055296) (lf 51132458688525) (lf 51132458688525)) (node (lf 958517) (lf 134700912672800) (lf 958517) (lf 958517))) (node (node (lf 1138699) (lf 136348770959400) (lf 882787997316579350) (lf 1138699)) (node (lf 103915460010125) (lf 1116987273641295912) (lf 103915460010125) (lf 103915460010125)) (node (lf 1826967) (lf 1008922871206723668) (lf 1826967) (lf 1826967)) (node (lf 3383707) (lf 134705074077790) (lf 3383707) (lf 3383707))) (node (node (lf 12013707411) (lf 116555346771979) (lf 90166933454884) (lf 12013707411)) (node (lf 11585104751532957843482) (lf 1144008871808237612) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332690051105) (lf 1130496974085505032) (lf 53332690051105) (lf 53332690051105)) (node (lf 3178801) (lf 5682272789415183171592) (lf 3178801) (lf 3178801))) (node (node (lf 10404369013426501148682) (lf 8486403077401597247512) (lf 999906876395864132) (lf 10404369013426501148682)) (node (lf 117111747322053) (lf 1117004865827602484) (lf 117111747322053) (lf 117111747322053)) (node (lf 61030211084387) (lf 1103503964429336596) (lf 61030211084387) (lf 61030211084387)) (node (lf 3318163) (lf 1071957875511640072) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597603) (lf 1138740) (lf 7010483405318030360596) (lf 1597603)) (node (lf 10847144904496058220550) (lf 123158724870216) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5436465223) (lf 918844282260521032) (lf 5436465223) (lf 5436465223)) (node (lf 1007723) (lf 134701180911652) (lf 1007723) (lf 1007723))) (node (node (lf 112711552835717) (lf 125351036878859) (lf 8191210137324945391642) (lf 112711552835717)) (node (lf 91277957943850287122169894) (lf 125351036977192) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 2039961) (lf 1117009263874359380) (lf 2039961) (lf 2039961)) (node (lf 3260687) (lf 134703328591940) (lf 3260687) (lf 3260687))) (node (node (lf 954846693886673028) (lf 1144039658134208523) (lf 882796793409601574) (lf 954846693886673028)) (node (lf 35738356244527) (lf 8265096202707324796972) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504007363) (lf 137997836943368) (lf 15504007363) (lf 15504007363)) (node (lf 3162431) (lf 693629116385280008) (lf 3162431) (lf 3162431))) (node (node (lf 6375858207) (lf 1143997876692402200) (lf 6375858207) (lf 6375858207)) (node (lf 43435608825923) (lf 1035953265466703924) (lf 43435608825923) (lf 43435608825923)) (node (lf 13429720636300764741676) (lf 1130507970141470742) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3391851) (lf 5534689831825006821388) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13221568645) (lf 1138778) (lf 7305793440084505690132) (lf 13221568645)) (node (lf 10920940892388331929636) (lf 125358553464916) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1071978770998051014) (lf 8486529204579442917448) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1810621) (lf 1130525563401519142) (lf 1810621) (lf 1810621))) (node (node (lf 1302673) (lf 1035930178205564986) (lf 909828290536620064) (lf 1302673)) (node (lf 1466531) (lf 1026937269984591912) (lf 1466531) (lf 1466531)) (node (lf 104576584825608357357895706) (lf 139646433312858) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195163) (lf 16845176912) (lf 3195163) (lf 3195163))) (node (node (lf 1302679) (lf 10201284632) (lf 891806190077001770) (lf 1302679)) (node (lf 175926223028272) (lf 1026915280154820652) (lf 175926223028272) (lf 175926223028272)) (node (lf 1099004218327990436) (lf 1130500272888872972) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3211591) (lf 7305649318299359805448) (lf 3211591) (lf 3211591))) (node (node (lf 53330676293657) (lf 102266124582956) (lf 53330676293657) (lf 53330676293657)) (node (lf 40136939708425) (lf 8412616119798322495546) (lf 40136939708425) (lf 40136939708425)) (node (lf 1949872) (lf 1130494776270176282) (lf 1949872) (lf 1949872)) (node (lf 3375481) (lf 6124994649384040972300) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1630343) (lf 17046757502) (lf 7231844335302459260950) (lf 1630343)) (node (lf 1417261) (lf 126459138850916) (lf 1417261) (lf 1417261)) (node (lf 1728659) (lf 1026932871938129996) (lf 1728659) (lf 1728659)) (node (lf 17249067233) (lf 1130507971886301232) (lf 17249067233) (lf 17249067233))) (node (node (lf 3288604689) (lf 918844284475113544) (lf 8191102056431446442020) (lf 3288604689)) (node (lf 12819259543) (lf 1117018059967332392) (lf 12819259543) (lf 12819259543)) (node (lf 69825498701903) (lf 137999716098084) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326247) (lf 630578719991365640) (lf 3326247) (lf 3326247))) (node (node (lf 88520954912905) (lf 8412490000317058220056) (lf 108863999836230) (lf 88520954912905)) (node (lf 14161633475) (lf 7114063924) (lf 14161633475) (lf 14161633475)) (node (lf 130857387475110) (lf 1130534357749841932) (lf 130857387475110) (lf 130857387475110)) (node (lf 3293521) (lf 6494019600652427411464) (lf 3293521) (lf 3293521))) (node (node (lf 2886000675) (lf 14227767348) (lf 2886000675) (lf 2886000675)) (node (lf 58829979607107) (lf 1144016568389943354) (lf 58829979607107) (lf 58829979607107)) (node (lf 111830139851395718072385586) (lf 1130494776672829472) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3359103) (lf 765688909446594572) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1204357) (lf 83571944275992) (lf 8191029990041315360788) (lf 1204357)) (node (lf 125905692565667) (lf 13690830912) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388872717) (lf 136347495645248) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523817079) (lf 1130494776941264932) (lf 8523817079) (lf 8523817079))) (node (node (lf 614411) (lf 918828891312324652) (lf 82470352060438) (lf 614411)) (node (lf 846771849111306380) (lf 116553870114856) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14161600663) (lf 1117009263874228308) (lf 14161600663) (lf 14161600663)) (node (lf 3260681) (lf 134706147819630) (lf 3260681) (lf 3260681))) (node (node (lf 14161240211) (lf 7114276875) (lf 7453250308979743342630) (lf 14161240211)) (node (lf 105015911276715) (lf 1026915279751872556) (lf 105015911276715) (lf 105015911276715)) (node (lf 1585320401323032608) (lf 1103486371437723656) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3326257) (lf 828744803935240200) (lf 3326257) (lf 3326257))) (node (node (lf 102264984453258) (lf 9371864807339775852568) (lf 8781560015069509140550) (lf 102264984453258)) (node (lf 125907571875973) (lf 1035944469373550644) (lf 125907571875973) (lf 125907571875973)) (node (lf 59930564976683) (lf 1103469879702585366) (lf 59930564976683) (lf 59930564976683)) (node (lf 3490145) (lf 7305793433487435923464) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1409359877) (lf 524299) (lf 720657311219318804) (lf 1409359877)) (node (lf 126455045701766) (lf 136352864600136) (lf 126455045701766) (lf 126455045701766)) (node (lf 6375989323) (lf 8412670170690432434248) (lf 6375989323) (lf 6375989323)) (node (lf 2056379) (lf 134701181108260) (lf 2056379) (lf 2056379))) (node (node (lf 253969) (lf 136348770959412) (lf 828752502127362080) (lf 253969)) (node (lf 35737416622121) (lf 954873077803057192) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711852185) (lf 1035951066443415642) (lf 16711852185) (lf 16711852185)) (node (lf 3195157) (lf 138001997496390) (lf 3195157) (lf 3195157))) (node (node (lf 10256524826167014998022) (lf 1144040758518464614) (lf 909818391173873702) (lf 10256524826167014998022)) (node (lf 69823350956063) (lf 9150539918246993887276) (lf 69823350956063) (lf 69823350956063)) (node (lf 59930430971973) (lf 666609718919331852) (lf 59930430971973) (lf 59930430971973)) (node (lf 3350935) (lf 828750301493461000) (lf 3350935) (lf 3350935))) (node (node (lf 14966595743) (lf 524328) (lf 14966595743) (lf 14966595743)) (node (lf 12027736542807803314182) (lf 126450951569460) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 69826438324303) (lf 1103492969447112726) (lf 69826438324303) (lf 69826438324303)) (node (lf 3342701) (lf 6124985642184786214924) (lf 3342701) (lf 3342701)))) (node (node (node (lf 11074183301) (lf 15033524320) (lf 891794095449096212) (lf 11074183301)) (node (lf 32438747488291) (lf 139652204838996) (lf 32438747488291) (lf 32438747488291)) (node (lf 101553310987325458780586000) (lf 9150620998433449492552) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 14093884496544902529118) (lf 134702523826218) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1302663) (lf 1116994971498381370) (lf 1071957877122252832) (lf 1302663)) (node (lf 29140480991253) (lf 1144030862041055272) (lf 29140480991253) (lf 29140480991253)) (node (lf 6241869909) (lf 1035951066711900256) (lf 6241869909) (lf 6241869909)) (node (lf 3326235) (lf 1130534363252768862) (lf 3326235) (lf 3326235))) (node (node (lf 18143619768329) (lf 10201415704) (lf 891809488611885104) (lf 18143619768329)) (node (lf 4765294659) (lf 1116987273641803820) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616103) (lf 1103489670241091596) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342663) (lf 8781388844198808289288) (lf 3342663) (lf 3342663))) (node (node (lf 10625756967207516225552) (lf 116559775957036) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 57729796874309) (lf 8265060181606887161914) (lf 57729796874309) (lf 57729796874309)) (node (lf 958547) (lf 138001058578458) (lf 958547) (lf 958547)) (node (lf 3473785) (lf 675616916899020812) (lf 3473785) (lf 3473785)))) (node (node (node (lf 40134926082057) (lf 9328558120) (lf 6493992586751244533782) (lf 40134926082057)) (node (lf 26941055082509) (lf 15435907174) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974726246480931749908) (lf 1144026463994593356) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3187075) (lf 138000521297968) (lf 3187075) (lf 3187075))) (node (node (lf 10805715085) (lf 1008916277022687304) (lf 765702103586127908) (lf 10805715085)) (node (lf 104465954128022) (lf 136347495776296) (lf 104465954128022) (lf 104465954128022)) (node (lf 105785658228184424664121374) (lf 1130484879457419272) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162411) (lf 5903624711100845686792) (lf 3162411) (lf 3162411))) (node (node (lf 10268876937) (lf 900803493190074392) (lf 111063023288394) (lf 10268876937)) (node (lf 46734412161093) (lf 109957203165236) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273498665) (lf 1130491477332590612) (lf 57731273498665) (lf 57731273498665)) (node (lf 3473749) (lf 8191120055436793167880) (lf 3473749) (lf 3473749))) (node (node (lf 15235063971) (lf 15435874356) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385788735498) (lf 9371981919621785370682) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007219) (lf 134702523744288) (lf 2007219) (lf 2007219)) (node (lf 3506559) (lf 909828289194442764) (lf 3506559) (lf 3506559)))))))
set_option maxRecDepth 524288 in
private def p39055 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c9c9aac7cb0df54d4e301816f09454d4600f819ea69f1f1435b52c381ae037c961522f8c2211ac26f922e8d2b1a543c05201a40214729a6c61f0c511e1e3f68786a697083410b855519d9269e31e89b7134613d425789a6a693099409f92c10e054d1e15c85b90ba94d163ee87daa6871ae406853419bc208ac6db533f8fda1dea99ec617059e0b8a99dc40b1d494ce613a8e62964318f431f8b1b16c20cec59053378c0a0c123a0c3150e5b0d5c3a0872ca66b0b3c17053339d4a11047565331814618fc13846918d221912997c1b924c14cb62bd91be84570704115532b814618fc08a819e8fef1fe43fb92288d7f1afc3f3869aa65337642d08de6a64f035c9485325820605b404651c5a38a341a991c2a3054a391a990c4550a254c7e1b18018a603110c21f9300a63b15bc251531b822a49f298cc1f90445486630b9218a62f0ae498ac6470bb548661679218a5eb4bd46ce81a51b414c4e09f8111021a35ea988c265261f034434187008dff1f9437f52c585724b12986c0fd01194c2e73491f51ccd4c263ea86f0a60f05c4046469d8faa1a72982cd2b23ea34a2979c06d048e4bca981c06b02814c0672991f51ca14af603592bca5fb042c08892fca4330b8490c8314a5ff1fe439652fda4fa375a97dd1f51d7d4be607b80f31a154bde30b82e1244e18a297ac1a7035a374238cc7010e320b0a979c03f01014bc639182e0a5df394c2b18eba8d4f1f9c3535259a4b20b0a976cdd71bce158c8fa8de48d2f184434b9228a5d73afc2508ed28ddf1bbc974c7e70e014b9e03692d6a5cb1ac43f286a4a5c7017405e46ed93ce27fc10c8a768d1f11042228eba8d1b1d7c068868f0d7519fe37686f50cfe1a3434c875d25754b8635a80d08d0f034435886b50cfe1a1c34c875925774aec04252df81a20ef435a92dd8faa1d6296dc06d00de394296cc1ef04e94b5e0fb8234a5ab158c969c36307854b462b183bca59f00cc13a52cd8882111473d91f51cf108ae051822aa59747d476052c99bca47d46f352c78102001409f52c58c8e176238cc7e70e314b0e029808ca57f4afc06852c18faa1b1a95fc6c70faa1ad295ec0d10d6a1a1c36381468e3b1a3438e52bb80120ef295cc5a11b814ade04d809d1bb149560509254a56b1f94361528780d64a1a959c06b008203c40af92b18102495e06892570d314abe3e286daa55b18fc1008274a557156c1e15271a4e21bb2954c1ad027d4a9e33f86c302814a963f286eca54701c4046476789a21d9a950c7e70dad4a7e08884d103294a76150929b83f609d294cc7e50ea94a5e21b806f03624a5606886b50d0e1d641dd4767832a0344345c6d70d071f9c359400b832a1b5c36d86830d161acc3b380d100160fe2949c6e103b94a4631f928f8c7a0d4a946d2570dc14a2e31f863d251306f41a9528782224a1606892838d6a4a06343927f8d8e050293ec1c3247949ee02d80b8a4f31b2493bc7c50de549d609f808124e71b0c938c7e50d3149be3f386bea4db18fc935c0a504e1477e05391dea4d31a3437a5267a3ea128a932c0510119498e3fd87b78fda1eda92dc6f501a21a3435c422b8c7e496a112c225004208aa930c63f24bf028c0ce525d83ee08ca92dc11b03414966068871724af1f94358525580b202e2929c443087e494676391f51da1492e038924aa49f01c4049524d891604da925c63f0c7a0244924c0d706a5491e30085f900aa015c2ab52458c3e19848da8626a487008c920c037044548fe33086978fee1a5c3f4c7e90c8948f631f923b8146068291cc6470ba548de31f863d0b9e48d60718352a46719d42e4866ca4334864396523184060814306522f88fa1e0431586958d2a1f82916c153060148ae31085810c4d48a630f921ca423484439652278fb248963f687228d271f6c349874506ad488e8f080388e831a5c3a0522183ae0d6290fc77b0fda1e6a90ec6350cc5486e39283590d261d1290cc7f90e41485e17191e38c8a478c39252158c2218aa3e8c7d10bed1df63ee877c8da31a5436847858ff21e12909c78524231fe43eb520f820e0b2a906d2090c19482e3ee8724a41300cc01a853aa40f0824137520589da0e8421452038a3648063ed87dd0f3947fe3398630a3fb007c01a83aaa3f707f40fd91eea3f347bc145c0a503f609ba136c1fb051609b28fbc071020a0232201c371080547d6053844b06e2102a8f9c1310066089a8f8c2c30dda1f9438b432d8c7e0cc419651ef8c7e0cb239bc7e50e6d47b60a091eb8eb647a63e286c89193029419688c8a3cf03740708038a3cb19143d391e38fba1fba8f0c1fd03fe18328efc44d0815477608181bb23b705b40f151d98ba6115407251d789d610b28eac43508c5474e08181bb02da07928e8c10300e2060c04651cf820601c40c283ed011d47360bd84c88f1f1f943c741ed89d610c20f3c1ed01ae079a8e5c071020a02428e4c755238f1f943b74403814e112c20151c59a56134469951a98c8a0d5c3f587ed0e851a463f786930e4a1fac34887d92351470e270863907e616b426991c18c8a1e143fc87e8a37f18443148549237b1f643d2c7ed0f4946ee2758658a37318e427083f309b146de26e84d4a36b1f5c8d9c7f90fed46c608f819aa35f18442c6862ca35b11c42398038a35718448d4c62b0bd20b82313c6110c4d) (ReplayFast.packedGroup 6 0x373c2b78dcd1b7a37141ee938f8a3211929c6c65d0b8d4e261159388a717102c01a819ea71309446e652d981b618fc92e823325b237ea93ac0690d421e5c37a82330026001c93a52c7a5b239ba350c0690d421b2c9635387888e494a9c2c22b038618141168304a70738348fa8e0aa70301a40af8144a6ff39049becbd91ce54dee3e2873aa6cb068c06d80690c7e057c9b2813ea6f3092c755528d81a24a340f0537781a21ac43f28717058d4dd69a68d44a6df10fc2218dc123ea36f2186c30d04e94db615581f7013a18f435b86f301a208ec2ad85bd0b9e494c76f536983261c8c96086d88d07006406886830d014d8e3cb87069c4b18fc7128e5d2537029494d4bd983f62f629a8c73f0ebd4d36050863f051209c29a5c40d01754b9697280d0a693016c146931383f6088a978c30f0d1703443458192a38f034423291c70d611afe01f806901e2020c35f812ca4fb03c49978df6a43318fc989813f01464d926c1c0a5255935fe9b5835a99ef04041654bd98c7e029414382728cc705743314b2182be26d23edc17906111dee18781928e5b01a407480ab01061c9634e86a88e47044409f462b861e098a2f0c63f03860d4a186c033033d095e04e826283b71814049822b03b60c140e1936283b7273c0ed872501260c346bf932f0e5a01e42f0936919ee2f1411385f90c02154c30f8611045a095c2c6862b0fb21f6c3f687dd0e461dec3a28b2106ae0dec31f833b17e62db45ec82e1073a17d49a58be884af23c412b93550fbd33de3088253048e39644788e1905de1f6475587ed06aa1c8c590c63f179e4cd45bb48f18c224d3237dc5cb24710c36049932f03b633dc049822b1b4a0c3439280a3139e01a432586050bc21cb46f981590c3e03c40d39291060a08b4956829926560ae46c1803f021a18ac09f87df0d861f2c3f286fb0d32095c2c68082861b1c940ed8093139e486447892912662388c67b863f1c562c840ce8e2504a60b049a68bcf16ee1f6418687ed25e10676051863f0596035c0ce521981262f141118d7f8456181401981f924fa0c12616c2c106b52f16051863f26a11c96392809283b7024c0ed8725a65e1c920edc8f10c22273c128824d0c7e4d343ed87dd0e8a2f140ed8b6d16ee300e19d8356978b4cbc04948f181264cbc396472f8c9618fc13a829e8e5b024c03c85e10e5a4da41838bc48e5b1c942f0809300f24da418389cf0c6618fc6158c0106761cb20edc9cf042e083431f81db059e23c45fe41db939e094430b85e10e4a4d343ed87dd0e8a1f643f6872f0e46085c109820f049a08340ac80690bf2180431f82e3180603c40ed8357067615545fe48f18c0217e42aa41db8c6618fc4788bcf06320c54156826503521c043f386e303b5300e049822b0c6618fc6d0835b021a23c45e78319062a35fc15693488e4b1784049807926d20c1c4e7863d0c7e300c6168bc719e6185c16792190e4a0b84126825106b61d2c316874d0fc51c9690c89cf012601e42f093690c7a30b45e3830719e6185c39587250e9a1f743f1874506b6094c31652198c66273c04980790bc24da431e863f180630b45e3830719e61cb4115860525220c1411682cf0c2e335c2fc860106aa4864170872b0e4e1d343e587830df6095c2c6858918ca33b42a9837b073a32e4235934b89be11ea90cc9cf0c7a2f1c2fc860126951cb61679219062a0934396529183864a429b4c22b0c0a062c98d82fea63b4c742e753658216067a9b1d261012535fe0da81b324520c543fd8d7b8fda1cba4dac06901e2069c0ed813f134f4b0437249918f8a1c12331c1611b41178604989cf1af64d8c4c885e106ae09349b289848bc318fc4c5863d136e18cc3a187450e961fb43ee874d0e5e1f6c40083150bc217a433189a70c5626d26bdc22b1af605840af932b1af135ee1158da102ba05ae9958d7e81274c540498d7b02d601c4029810502fe02320b5cd07139e05ac9b482f31bbd05ae4e7936d02d601ec0ac8de100d2367499b815f1ba2041c165827726de078a9b9c77926e31cfc357536f9b3a06cc30180db037e4ab46f58dd9256e0ab425191f51bce10fc06886b30d6a1f9c3ea87010d8e09940098146a6db4db4034863d0c7e4a2c6e8835326c203c40d181c71b3a057c04186990fca1b0c0a2536d812635ec4e7863d0c7e01fc0b58353039637ac6ef8181134e0c220b5c0931af618146f09363030205ac17f53638c7a18fc9b146ad8e0e1e5c3565361807a01046a38741a4f63752049c0931bbe061c9b086330c7a18fc5008a2b150e285c167833b0e814d866e88ddf139e18cc31f8a011456285c1aa92191bc209041778dd6a4f70284080829324f5024e6ef93611baa18f431f80931a0e01c402a808d01ae28ac5438a1706a60cec6f0536ba68a1d12049c0930c7a18fc5b68bc716ee261419d815d1bc20bc46ce40939bbe0c249b580931a0d4dae9b089cf26ca05746ce82f326d3375c9b3c24b1bd94d96319863d0c7e26dc4c58991067648629b0c9cf0c7a18fc9b08ddf0612024c68382431bae0bbc1798de11b3a05749b1c9b713160cec4c84093824619242fc860300e24d6c24684bd00ae024a9b0c9cf0c7a18fc5b68bc716ee377c19d8de105de375c1228deca6bf093c6f6535d94024d6e4af812914b518a631493598c8a1f643f687eaa6af)) (q (ReplayFast.packedGroup 6 0x5e40e381bb088e068c034809b01a21acc3f386d70ec61adc3e2873b1b76102c1ae91f50d6a1f543ac8bfb1bee384470583db25a12fee9bf81790376191c324852701b6038c0e38447034601a404d80d10d661f9c36b87630d6e1f1439d8dbb080e10348fa86b10fca1dbc31e863f24b619741878bff17f6146497d936f8ac6395292dcea71d4614641ed845e9b77026c22381a324b63a9426885a11b75496e32e8daf861e0d226d2c5a117e51bd60bc81bb272905e69bf85bd02d6068c06d80690c7e36746d48dc901364ddc9b781791b5a09d40fd8da504861bd46e782b324b61ae407980e926ea36ba92dc55f1b991bd62de816b1b3a4dfc6e480db01c618fc0bc8dad04ea00dc2058dc109a236a40fd8da504864dbc9bb809b034601a4324863d0c8e173c2ad938b0d720ac46db928b1b423714293851915c11ae692d823482f316f49bf8dc926de36a49bb816b1b3a026c0d180e300d218f415581791b9e173c2ad9385046a1bd43cb86b901a24e2e07a8dc482f316f46d482ab26fe37249b7816b1b3a026c0d180690c7a05e46e084d10b42335c32e8db72516368407880d10d661f9c36b87631b770ffc6bcc015032905e69bb816b1b3a026c0d180e301b601a48fa8407081636f4206803500460d741b585631b76010c1eb83bd0eaa1d5c3ac87e50fce1f543a786810d6a0e1c00c80d108f2043c0788d791b4236cc0bc8132a70b092c6e6537f8392072c99b537781b618fc0f781f704ea36b297ec441088a4e0a96cc2b300d203cc9bb49b584ea37ea2dec5bd02d64bf456589b51bc24a2c6e84acb837e072c70349b5a5fa26d42de8acb04963aac9458e18959704f42de92fd26fe18145658304a4ef0f3c1e880849bfb1fb43e785f6959704444da85bd00d2192494592771c1a134496c82a5055637f46fd934d1a963844216841115954b66034811103464b6437a87970d96051a93bc1a301c6036c31f840b006e09d40a38dfb0d920aac93b925ca6ff3aa49458e14a5fb04f4302833506093a061258edc964307dc187827704c526d62de813d0c0a37dc94583048b7b3a044da85bd25fa2c829b4c05f030204c29b3c0690486010404049b59d02057c0b59367136a37829b3c1a326ce3a040af80f1056249d412589b502d637b29b3c16b1d02057c6eb89b5822226d26abcd5704e14d96088809b26d14ce60b58de10222057c07881a3254f01a404192a70d314c8e06d863f03de07dc99c531d892a3a8a940d2810db13a060af80f1027a05ac0d180690b7a375c04d87230d861b243f287c50d4a1a6435b866301a23a0470f80410102094472c52cd8156354a740c0f101ae036c0348e81010200ec01e8d5324f602e4724828d26453a060b58dd7013603c406b82bf1c9249ec1658d531aaf09dc3a0c03d0155198e30293011cae072c18245bd82be03c40b581a30e8216f46ed86631baa2f646ec82ab26ce49d2331c15f01e205ac0d180e300d218f412181f124ea1a8415987971bde1bd496645bd83461d04331815f01e201a404d87230d861b243f287c50d321adc37985bd1aae3a0401e824301011d060af80f1048e0a9493a45bd80d2057c0d187230d921f1437986c30fca1a6407880e30c7a16f43a0927501020acc00380410e0a4b3611b92bb8ab6173a3a0c24304964dfa382ce7517b239122dec06902be068c39186c90f8a1c1437986b7013603c407180d70c7a07dc15580d10476156c16585cf04ee0994131936d0b7a0c3c0e58eac8cc7057c07881a300d2198c04d87230d861b243f287c50d321adc3798741048e090c1258e8124f63902740c1a301c618f471281f70556034411d92cd0ab6173c740474182be03c40d180e300d218f493a8081054a0aac15980070082389411b934d0ab6173c73a466382be03c40b581a30cc649d415282ab1bb64d346ec466382d6091c121830d8e82376a0b5c0db0c7e07149c2816b061a395a0b5c1c50456038c31e8d832716198c0b584470872110c92985cf0ade3afa331c603013a027c9338e6882d7360c0dc81c5038608ac0d1806902d6398c6fd80f12576198c06852bb9b06038c31e8603056a4c7473a4663a57606e46c193651bf505ae95d81b904564e6c331815f02d54e6e9cd92bb0386068c07180df01b601a431f819f006600d4085840b027e1b243e286b70eb6034415682af047e3a94756855b0ade4b4c751539d855a0a8c73b539b83724e529c5cd83257606e40e281c3034601a47548e151cde03c404e82ad271603449b2c6b50faa1b1c9b2538b838a038c06d863f24fa4e2c766527d81c618f421e84411d823b7c6c3c56f0b9d0c366c3830d1c8d361e9c28d8726024aec0dc8df702be070c727927d034601a404e82ad01a21ac43f286991cb2020c1f28e549b0f00fc9958d86a73301a402183e301054e5e15a8e74a72b03c49c9c0f51c214e461aa82c6a7130f5c1de52bb845607146e4936f038636dc9c28da91b0636b415681b91b4203c40d18069013a034435c87970f8e1ad43ea87590d621f9434c818d03b6038c06f80db27124aec6e785a11b82102c01b938d0ab608fa95dc0e300d218f42e7856f0ab636f46e683dd25754e2611581c51b924dbc0e18db7270a36a46c18dad055a06e46d080f1034601a404e80d10d721e5c3e386b10fca1dbc06f93891b4a07e411f855b271a) (q (ReplayFast.packedGroup 6 0x48e41da931502f2360c0b580e301b601e432485f90c0218fc6d98443087a10dc7698e6b1bd23b5c76581cb07ba101c2058ea706d60c3c1f785531d6610c45eb854324f638e26d9c0e30c7a173c2ad817902d6360c95b81a301b601a46d992cb1ce63b5c15683db01a24b2435a84610faa10343ac8407077a0d8c76752cb9b66038c31e85cf0ab605ac0bc8d8300d20f7496583c1256e068c3ac875b0faa1f1435a86c901a20ab46fd8dd9037636b40888146a59701a407181a302f2360c0b592b70c7a173c2ad8db307ba4b2c96c87590eb61f543e286b50d9203441568dd91cde4bb60e487231b594b6603483c0a597073c03480db01c6068c0bc8d8302d64adc31e85cf0ab636cc1ee92c9066a13c40e6938f05e63a52964c7730ef21f5439f87590d760ef4068835d06c60ab492dc40b1cd147b695b8dd91bd20ab46e6c519238d36ce0bc816b1b6637841778dde9b67038c31e85cf0ab6068c6d98eab1dae06f40e383db1c32496c6e64db381c618f42e7855b034601a41ee8db323da381c75381bb1b6e04441e087550eb61f943e2876f0d9211940a08515258f05640f351ed82f20bbc0de8e0295972b2c75481bd1c2936ce1ee80e30c7a173c2ad81a300d236cc27881cb11ea057c08892c723da0ef2963c009267136ce0bc8db31d520bbc74c4db387ba038c31e85cf0ab6068c03492c7038e36cc92dc11124b54b1e07180db1d4e146423287730faa1d641de835d06c64cea6d9c1cf02f205ac0e682ef1b6549de34e8772a4b701a40af814123d60f026c3c63d1b0d0fde156830f002a005c0cc83f704d1494e0af93649dc30ed430181bb037e128a343c0690d0d3a0634683c09c93110497e84471c9139fe08881929c9311140df8e24936b47d4766472382be1c8a347c68f1d8e10f476848f59d5207246db47678d6203422ded39d054e398a0bcc179037616f46fb80f102d6375c04d88f5034601a49bf8e572602034435887e50ede396472a86e98a320f9423245bd91ea038c31e86e90b9e156c0bc81bb26fe05ac03485bd1bd6385404d80f1136a1d9c071863d0b9e18042ba8ed323ea10d476649b58b7a4dfc74047678346034435a87d50de2036c31f86b925ae4b1a2dec8f501c618f437485cf0ab605e40dd816b0346036c034863f0b7a1d9c6e880f1136a391413a803703de102c35c809f1bcd391695b8dd903ee1ae24dac43f08864b223b3c5bd11ea038c31e86e90b9e156c0bc81bb034601a404d8767136a4e4c35c843f08864e0a4dac0db0c7e07bc0fb89b48ecf026c2de88f501c618f437485cf0ab6068c06d80690c0218fc0788575076a47d472281ef002607dc13a930b087e1d9a722c6b908722ffe21f8eca8b7b16f4374817903764dfc0b582470486092c70c8ded17fe39fa70fc3db08c92ffe071863d0b9e192430086470c7e15d472085271dae47d45ec85191d9e39cc2688bfb861e2fb22dec8f501c618f437485cf0ab605e40dd81c726fe16f40d180692682381c9918ea9013603c45fd93790d712fee21f84431d4a47d475148f582f206ec0e3937f0c92191c5fd82b11c0e3aa475585271d4e092c47a4bfb82f206ec0e3937f0c92191c6fb8e4f1cae0ab41538e471c922f6472c8e1f0a4e395412888f58a322722374c179038e1ba437ac6f505660ad472746f59cb60ac475646e98dea05e40e3937f02d6068c06d80690c7e23d472d8def1d5a3b7c929809b01a21ac43f286990dd22fec73a827504e207bc0fd82771c8a090c02086b9010a08742be8ee097f705ac6f7809b034601a492980d10d661f9c36b80e301b60c3c0c98197002a134476891f508163b1c1b58eb907ae4a5c76c48f58dea05e40e3937f02d623d472b8ea91bd62fec737830f17fe11042228e25a5963b325ffcbfb1cde07dc0b58deb0136068c07180db00d2034435986b50fce1f54380875904d2168476691f508163b041ae836b0ac64e2475a4bfb82d637ac04d81a301c6037c06d80690c7e09d401b81ef03f6102c71e8ecd0486010422086b901a2156c2b186b11d821f9493b48f58dea05e40dd81c7034601a431e844724b62fec47a809b01a21ad43ea875917fe38946fb8e4f1ca6392432e92ec9c4b4dd496c8247048638929bac1c70376036c31e863f03de07c499182751c4a19746fd8e6925db0d54610c4d118414b6622381a300d2026c968c0d10d6a1f54378823291eb05e40e381bb088e05ac0d1863d1bae37846e88ddb0cba091c1aa88f525b12fee0bc81c70376496c223816b034602745fd8dd71bc237446ed824706aa4b6292dc4470dea05ac0d180e301b601a492d81db1bae4b4495b8dd9265203442d091f508161ad49768de506ba0dac3ea8de30eb24e22968c16b0346038c06f80db00d218fc13a934d17b200dc0f78d471baa026401e824301a21ae4358855b0ac61f946f292778d3249da92dc4470dea068c034809b01a21ad43ea875917f62ffc35b87c50f2a1ac43f286a502f2071c06d863f25a2197492d84d11cd209c49a682770e82359a968c09b01b618fc7318271269a09dc3a08d5ca4b7068c2814dbb8cba13442814bff81c6036c034863f07e2102c01b835d06d609d47328e4717fe4c2a5fdc4470dea068c034809b01a21adc3e2873b0d661f9c3b186d702f2071c3008dbb23ea15e45fd4bff8ac64e225fdc0db01c6) (ReplayFast.packedGroup 6 0x18f42e7855b086a03d404d8069055a034435986b50fce1f5436b87010eb21bc41fb8ee11d82361c72b92d71db93b860348e3d87b60ef2012c68b004a18fc05292ad04ea395c0fd8ee11c791ba63458ecd1da61ba47548ead8c7e4a3a391cecd086a03d404d80690eb21d6c3ea87c50d6a1b2406882ab1cae4a2c17d8e150e464c8a374c68b08a63b041ed80d901ba10d407a8025013601a40d786e91cde0ab406886b10d661f943f3876f0e02118420683f3081e10441338eb51ade09dc97146e980d218fc95682751cae07ec15886e91c7905e60bc80d09b4b1f943b784608d1705ac3248647252e1a2c0538da48d1718f434584d102d63ab294bc68b09a2180c229844f252e128a770c24313791a2e0b586490c8e1a2c053844f1b4b101c205802b25711a2e6d282ad25fa13440d88025013601a49918ecb022203d421c868a9b4b13440d8809b1dc23694053844f0056102a97ec073004a05ac32486471b4a0ab497e80a7089e101c20592b981ca0dac95c8430a5fb13440d8809b00d218f476580f50872034435a87d50eb21bc497e85cf0ab64ccc75d8d871ca63b3c96bc24b25ad4cce21c931f80d20f6c1e052fd8136134476580f5036201a421c80d10d6a1f543ac86b30fce1b5c2298ebb07b6064c965c0150775369626881b101363b849408da526153b8631f8ecb1cd210e405292ad04ea1cec0f781fb1dc100960c78191004a05ac31e863f25fa496e1a98ea8804b0094053844f080e1924205836b086200ac9654025804a13440b5863d1d5b18fc1a98ea4804b134431f830f1d5a00a4012802b01c209d492d52fd813618fc1878e6f014a4ab494082751cae3b340f781fb056238f412180411da601a431e80f5086a1ae4068855b0d66173c3f384530d024c7c760528f82d64a3a965c16b0c8e039495cc1010bb54a5e75282f11d213ab6268818f013618fc1878ead26ea0294956827503de07ec77092818c7e494e0528275006e113c2054ee180d218f475d8ecb1ca638d422980f508720ac412185cf0ab61ae2756c30f031e36966d2844309a2026c0b586490e76029c227840708160dac2188e7f81fe039239dc0690c7e39a476580a5255a03d439d4db38aea173a6d2c44309a2026c0b586490c7e3694053844f080e102c01b835d06d610c46d98e7f04ea39aa73fc09b01ea0f6c94b4db38c7e0a9c0728275020239726d2c0690c7e38347348ecb01e20294956873b84ea0f6c72981fb056238d4374c0d1048601040bcc6b50d3a02120b5c16b0dd203d46f486e901ea05e4071863f0e7606f40df8db325f639fc7248ead1dc23aa47668edf061e3692770cead1cfe1ba407a8db325f61cec0de863d0c7e3b845f98bf724a619749b2525382f2038c37480f51b66392476c4ee18e7606f437480f51d5a0c3c7534ead82f21ba407a8d831cd539fe6d986e901ea4bec765873b09a21ba407a81bf1da539266c38ebe9b673b8439dd3950dd305e40b580e31b661ba46f291f51b0e4bf2374cdb302d605e46c192b70346038c034873b0dd206ec0de81bf1d664e0c06886b30fce1b5c0ca92b926751dee6e78ead02220c3c0cc46e98e7636cc0b581791b064adc0d180e300d218f431f86e9039607247598e490ef647d473f92b90dae1f9c35980d125024ccc1878bf717e6494c2df8e1aa57306540cb8111061e36da73fc0e302f236cc0e58eb302d6360c95b81a300d24e4c96580d09c93038c0bc86e91b0e1dea374c6e9247123d635b87c50f2a398c6fd8e6f1cea197427f85191cd51ba60bc8db3270605ac6c192b70346038c03486e927161de40e3873f1d661aee35d80d08e7736cc0b581791b064adc0d180e300d223d40dd81bd037e4de4759937527060c3c06886b30d6e1f9c3e286d70e76392495c91f51cfe4c8e6e484d11b814ae66c19375061e3b1c1a48ec09c9305ac0bc8d83256e038c6d988f5037a3acc0d18069037e4e0c06886b10fca1dbc06d8d871d8a3b0475f83e509a211849918eba91eb36cc0bc81a301c64e240e581c91d6623d495c877b23ea361c999830f2502494c72452819b9e11046e0525380d2494a3bdc1c9039636cc0b581791b064adc0d180691c1636f43bd811102be4a0295ccd831cce361c9c94eb39d660ab41578ea31b0e3ab2759cd831cc6399c6c38eb291eb4e240e481cb1b6605ac0bc8d83256e068c071806901a21acc3f386d70e021dec8fa8d87259623d40c98013022209a495c8dce91eb4e2496586b50faa1b1c0e584f10346064418788f51c0d4b2e35a87d50d8e05e46c192cb1bf51dee6de8e671d4604443bd4e499c92386a9c9d30b088239d299cceb326714e269c49239271705e40b581cd05de36cc0718d871d194e260bc8db32706360c9ba816b256e068c03481c726f20c3c15680d10d661f9c36b87010326004c1318277262a4e1606b82caa707038c9bf93871d8249f44da537f9b0e3b0421c8ebe8dd336cc0bc80e31b0e3b047058ec50dd23afa9bccea31d5247d42688ea4a6eb4c2c2688e6ea6cb1684752533b822236b299cce63055e3ab247ad30111e94ca632e8502869319741a45323881a101a0a0c15d02814c06034815f0281359e07180d701b6101c05d8d6709a235ba97ec1791b0605ac0ed92eda65237ba96cc5a107fd4b2e0b581791b0637640d1806925d93ace15693969b67)))) (q (q (ReplayFast.packedGroup 6 0x6bc012809b1af138c6012863d0c7e3b047288ec70cba2fdc1878e6717b238c41218ae89c3706bc21980dd013618fc22784531d76394415880d10d621acc3f287e70d4a1b5c380876316420fe400483f71ac7399c9a682711ac609dc0574b218562036406e809b081a103c2088eaf1ac64d3402e8e67164202f26a9c1af013601a400483f7010a399c1218bd91c611cee04d8069076a10dc1ed873b1b661bd470d8ea90362354a70dc3b50e7636cc37a83db086e026c03481af1aa7034435a87d50eb21d7a5fdc6470c92149c012863f1dbe386c382851917f51d7e1da83bb07820d741b1939725de3b4239dc73b1d52393c0d89239086e009404d8069089e3a941b1875f1c7a1584755475f8eae1d643f387d50ec61ad41fc80d108220aac6ae934d1cc51cee21b809b00d206bc39d86f501a21ad43ea87590d661f9c36b81af07b610dc012809b00d235e41dd473b889e06bc06e83db086e026c034863f0e46034415682b10e76391c1b1934d04e20eec6a982770ebe10449b8868a98eb104463a472380d21acc35a87e70faa1b5c3ac83bb00fb06bc012809b002a0d8c0cc830f0e75009603e872300fa4bac8e48025272748e40b5863d0c7e361c1a98ea2804b48e401292eb0e81472603e9393273647229cfc18d034a4bd417d8e06a73705ac012863d25d6144c28a806907b648e49cac4370c7a173c2ad9394a6df4a2c75352cd888a0ed4034936f06ba0d8c9cb92ef259a0f029cbc0a708154dbe222806926de0f0a9cad38b07814e4e1da92eb1b6648e29c5c7550fca1dbc232537987b601a41b183baa5d700946a7c455247109a601e8363082202b435487d50eb2353a03ec02502d609a407380e901ea35ac050807d26ca4bf419a84f10c0a4bac182536588a23afa03ec02504d203c407a816b0c7a01f428985231c214bf603a80e480fb0094226807ca5f735ac9a68e6a9b67180431e8db280fb09a407a80e901e6030c01280691cf23b2c73e8d6b06c64d34735830f0b424ab43f38757077618fc03e8ab4a55b1b5c38092ac84d3009431e816b04d2113428986471c3e176a762c3e108bd387e053840b06d600ac20380e5020207b2134c02504d24de4762802504d24de421a84951d7d1d06300863d25f909a63a082ad035e009404d806901a21acc3f386d70e02387c13492ad1d8b125475d42699c3e1d04156809b035e01a406886b10fca1dbc012925b1d8a4b8c13492d51d7612846e052e38c7a05ac28985151cf53b1624a8ec69cf739246c3846507ca3b12134c0250c7a05ac92d85130a2a1d04156809b035e01a406886b30fce1c0435887e50ede0c3c2788e7b03ee09a41f992d523aa4b5e9758dc4a5ab06bc04d92e2a52f01a431e85cf0ab64a5c76b525b88a211547634e1f8e820ab404d81af00d2034435a87d50eb21acc3f387010dae0c3c70f92ad259a496c1dd52cd87b63b2a92dc6d70136496a956c30f055a06bc04d85a125ad496e00a81929c3f1d04156809b035e01a406886b10fca1dbc012816b0c7a496c76884550a263b2c28a8e1ea4b71d04156809b035e01a406886b50faa1d6435987e70e021b5c01283f71a9e01a431e8e790786156c2e78ed89cf3115476c4d4f80d2353a3a0c0250e820fc473c925b25024ab4928843b25f54ab622284371db1496e1f8930b086e39aa73cc44d014e102c01b863f04ea18f40b5844d0a261454053840b06d60d74203840d07e24c2c7328e7907ae1d543f2876f08be39aa3a0d2ad0e8210ec2208eca8e834ab415a81af004a026c03480d10d6a1f543ac87411b0639a492d84951ccd496e6c183631cf301a47358d4f87b60eea3a0d2ad056a06bc01292bb0e82353c01281af013639e473dc4951ca139e615a806901a2029431f827104ee125435887e50e2e0ad473c82470585353e15a809b035e01a406886b50faa1bc43ac83b51a9e394c9778e7b048e08d400b83c29a9f026c03480d10d6a1f543ac83631a9e0eec1ed8e549a9f0d8c03480d10d6a1f543ac925a8e83029404d806901a2009431f8bd9269a09c413a827703de1d0424a86b10fca1a9404d8e311ac601040554741813601a406886b10fca1a943a08041259a01a42b182430d711d0635887e50d4a026c3a08d4ea5770ad404d81af00d2034435a87d50eb239a472392bb1cce12849b252bb80d24b52956c02525763b4495684351db14ab673a80a5255a0cd437a81af013601a406886b50faa1d649c58ec709424b8c6e7538b86c64e2c1ed8ed8a71701a41dd47058d6a1f543788e75014a4ab472d83350dea01a4382824303e208ca95dc1af013605ac31e84550a26145499d8d831b0e399c9c492bb1ce61d541ee87e50ede11947355389a6f23aec9c1c4351d7d4de621e84371d954d969718daca57718f422a80690e760d8c95d83c2a67718f422a860125fb173c24a8574a5c7044495e52d784d24ae60098192a4b7158c1e151c99d4e3ad61778e948e4703c407a8ea725163842374c40d08c11a2e01e80ae804b48e43458025014e47d4227840708163b04206835d06d63ad41eb8ed3086e03d431e85cf0ab611848e48ee0804b1a2c769816b0c7a18fc37480251cde1c8c0d7925a8e4718f42e7855b0d163b3421a80f5013601a49478ea90e4638f47608d871cae3b7415581f7252f092c35c4e3d886a01a41b18e3ca51f) (q (ReplayFast.packedGroup 6 0x6bc9b7939e8e47392491c43418c7a18fc187865d17ed065e03e83f71d6a065a134c4551da5065e03e83f71b060094034809b1d4e065c735407d87ee01d404d816b0e4601f40d781ad273e4a2c0838bff1b6e039425080a1014e3a8c6ae82691d4901f639183f700fa0cd41a0939297f7146448c434180fa0fdc391834124720bbc2058e98868301f41da83f705f6180c27884a280fb1c8c1fb809b00d201f475980d10d621f943b783412472361c9718ec08683026c034872307ee01f475980d10d621f943b792390e460fdc6c18075004a05ac31f8d871cf63a8c7338519061e382c4668bfa80fb1c8c03e923907b60ed41fb8d8308160d04754440b87b605ac034863d0a2614549ca4341804a01e431f8e6f251e0c3c2058ecc80fb48e41ed872307ee360c03a8025013605ac034864900fa0d04703810701ca02840538d5d085a3a946a9c411120d0d0627887051b9901f61fb87230c7a173c2ad8d8300ea009404d816b00d218fc6a9810701ca029c466892700fa0d040684d5389e20f6c1da8025013601a403c86490c8e18fc2938d530ebe37ec068830f00fa102e4668bd3080e102c1c683ee9aa714649c7891925911c8e1fb872305de354c91c84531d19354e91c86030e460fdc17d83b508aa128a391d23907ee360c012809b00d211542298bff0e463a8c7338197861e0ab406886b30fce1b5c0cb4bff835e06c47544723813601a439180d117fe354c1568e849aa70fdc6c18bff1cc11c163248647039e146429387048e472ffc22783db0e463a125ffc45308aa0fdc4dac60305e6128a3afce07055a37ea382c63d0c7e2fb46628cc104c20d04731407d8d6a1f543ac86b30fce1b5c71e8ee100fa3a921fbc16b0c7a18fc1a983f68deb0aac92e43f787ee3a9c1fb802502d6181437a84330e0a1d043af8ebf09420c123afc4451db11c162198705270e3b7c2228441136a35ca382c4331b6647d45ff8ed28deb1c141fb875f035e026c03487410dea034435a87d50eb23b6496684f125aa4b5a3afc0250c0218f431f845108aa39e49b28e550af2158c5f88cd30676306a382c1af013601a41fb875f1aa61bd406886b70f8a1e543828ed3035e00949944d5382d636cc03b91c91caa39ac15881f7252d1d7e0d783f7004a026c034863d0c7e03743af86f501a21ac43f286a51da63b6432e8bf7061e39ac6ab92fa8e0b06bc04d806901a21acc3f386d7004a1c146a7c30f032d1d7e0d783f7013601a422784531d96395475f83630562034435a87d50eb20f0c343c5611dad0fde1fb8d530d0e0fdc0b5863d1a9e144c3a08515263a0f6c9c5875e9adf1f9c3b1468787ee1a1c6a9c433086e10ec21a874124a11a1e1fb86870e821bd424a8d529ac702940724d538e82026c0d7806901a21ad43ea87590ebe4b5424b8dbc9643029c203475f80d20f6c3af473b861e2332343c1af07ee026c034845108aa113437a80d10d6a1f543ac86871ca24de47294687813606bc03480d10d661f9c3b187010d621f94352844d08a20374012863f0d0e0f6c92d8ebb16420ff41fc85a10012358a343c09b035e01a406886b30fce1d8c38086d70d621f9434c845508a2113401286871d762c846a983f88d0f026c0d7806901a21ad43ea87590d661f9c36b80250d0e0c3c96581988d0f026c0d7806901a21ad43ea87590e0a4aec2b18bd90d0e38f41218e3487ef026c39d8d770ef60fdc7548e4f1d4606c403b91f5247205ac31e85cf2392156c7558e6307ca0aac720477b887210d471243f7835e35dc39d8025013605ac034863d07ee1bd406886b70f8a1e546b980770ef6395c72d865d124e13fc28c8df717f7041c072477ba3ea026c0d7806901a21acc3f38763004a18f431f8bfb1ade35e41878bf71c6206bc04d80250d661f9c36b84990ef535e635b87c50f2a1acc3f38763035e009404d8e1b0e0935be1e88077013606bc03480d10d6a1f54378835d002e0f3c2ad823a97f747d435987e70ec61b5c35887e50d3206bc012809b00d218f431f8d791ade0c3c5fb8199000a020c0ac8bfb1c634b647184bfb82d639645fd4d6fa3ea01dc35987e70ec6009404d816b0c7a1c146b7865d189a472498583f907ce103c7324e59820e078a6b9c63d0c7e3b04763865d17ee248c18791c91ccd0fde012816b0c7a18fc6d985cf00ee47d42ad91c907ee35cc72c8e4707ca0c3c1e48bd29ae706bc012809b02d601a431f82b101a21acc3f387631c820f947678e7307f210441878d73119a04040724e4180d2034435887e50ede118475c824b04863b3c720841124f635ca75cc06901a21ac43f28699010a001c35c43f7835e026c034800907ee395c72c83e51c8e3ae415680d0a39318fc05282711da30b240724eb982d601a435887e50d321dbc0418465271e056428a8df71d5f041c0f243f7802e06bc04d80690562034435c86b30496090c3f38ecf1c821b5c38083f726f935de39d8d771d46114c91c4e318cba3b3270dc6490c7a35bc32e84ff08b60fe463f930b269a10b26b7cecd1cde0fe49a684111add35de39d8069004a386c219809b035e1bd40688d771c621adc3e28795035e10cc96a9329093237226bbc6b30fce1c0436b81af0136494438283f70d661f9c3b1843301b20374012809b24a20fe4206840f08223ae46bb805d017535e635987e70dae) (ReplayFast.packedGroup 6 0x98c3f386b30eae1e44068826909fa14548e9426989a2114c96d8433004a34bc694836311ea13f2131c4d108a610cc039876304c605b43a08ea71d460d8c1fc84110ef63572131c6d709a200946a78d2083ab01cc2de80250c92191c0ea80931bce341c6f48dd1020a03e41318db301ca1284050830d0a4e37ac21683f30a3224220eac1d5093236ca0eac07b0b7a4adc219845508a6098c465898903aa385407c826893133b2c07c8e0c83ab0c3c34392db0c8e1924293863f09a21d045f687e70eae05cc4c481d51c1638441b188f588ba0eea465cea701f2381a3a0c6d709a2353a343c0251a1603e4697407b80e616f495b80251a2e39a4723806d0d0e39d422088f502da01ec46580d080f739a473a84411c8e01b435a86b70faa1f143ac87950e8201ec73747419cd239d422087411bb1232e4658e6a91eb39a43438e750882391c0368dd90b7a4adc6fd8bfb1cea1104723806d0d6a1f543ac88f500f71284733836300f60f0a47ace75088239bc26888f497f7034407c8e6a8e8336ec7314687804a345c08280730c7a1a1c0b687411b66173c072801d12270f2404747419cd239ac21a8e4700da009468b85bd256e1154229874101a2232e0778d550ef7014498647419cd2399c1b18dd91cde134421a80251a2e4adc35987e70ec60fe420784111cca355402b930c8d0f39ac0128d17020a376473480730b7a19243238dfb01f2098c99d80e50a4e39bc2688bfa8b7b16f415682ab1c9d16f64658e6284c7114c96d845508664adc06882630b79101e1ec938e84c710cc22992db01a21ad43ea86f104c6375c6f281f7080e08ea131c43308a64b6c06886b50faa1bc435987e70e021b5c22992db08aa0364165827704c60c3c7278ea31d5607dc2b0823a84c7098c00981f70332394c2688e568b7b1adc3e28795086639a46ec8e6b1cde37ec268851909f9102e22a8db2804b3ab4012434380d20d0c06843f7886610f46c38ea2868701a494141418282373a012c0252629076e9ce85bd1cb905ae22984a2804b009491c41418b4236b203dce750ac6391a012c02502d60d0c012816b1b2a01ec0ed8025061a05042058db307ee12543bd440b804a05ac6c392fd1bca0b240ce43f78c7a01ec2e7855b1b4a00940b580690c0a36cc03b849523921c8c182822b1bae37b4158824b1c8905066d283b5086e0f6c6d9840b02810c3632480a30142029c6a3842d1aa6379a0a0c0250e46360c6d2816b00d24bf408382c9033a37ac8f68dd080f70094301845508a60c3403d81411bd10c3601284550e46114c21980dd1b4a05ac034863f1aae379404e82ad045606840688dbd0216045435a8d910faa057493f407b804a1154229844f0c0601ec6f381418456128a03dc6871b06009422a87230866038406e8da502d601a431f830d04560684019810b022a08fc2ad8e3d00f61d6c15687c51b5a362c3648140861b027c3438d8307b6009422a87230866369415c80691bb20ab41fb80d108221ac46a387e50d3237b49b0830d04a20212343c02508aa1c8c227843301ba36940b5863f0d0e394c6b98de7056202746bc4687804a1154391843301ba05ac31f8687034200cc13a8741055a232e1588e468e830d8c04f83db1b4a01a494a4687804a115439184331b4a375c158807b080f15846f641db804a05ac0ed8343a4c237820edc02502d636546d28d93004a05ac20381db1b0e49846f241db8c7a36946c985cf0ab61a1c156825b004a076c03486490c7e36cc8fa8741014602846eb8de71bda10b421a83f30496231c48983431c891d066d28d931b6647d403b84070c7a173c2ad8687055a0274012816b00d21d0407287230ef6041c06886b10fca1dbc4658e531d9e0f9472048cb9b4a00940ed83f323aa11841f28edd0a323862203c63d1b4a364c2e7855b0d0e0ab404e802500d210dc1ed840b0e46034446586b10d6a1f943ea876f0eb24ccc2308deb1d9a103405184069b4b00940b580f51b2b49846f44d93804a11543918453089e10cc06e8687055a02740b580690c7e034435a87d50d8e36946c98de9045606846e2810b022a05046ca4da5804a05ac034863f1bca08ac0d08dbd021604540a08d909b2700940b580690c7e232c6f3822b0342370408581150282364a6bcc22b0342370408592bc8d0f00940b586871b0649846ec4d77a5321a62343cd79004a05ac31e86871b66173c03b83b523ea156c8e4930b1cd6391c739809f086a0ac41f284950e463902343cd79004a0374227845508a635dc6ab8d730e460ac43434d7981d203d497d4687813e10cc03480d10d6a1f543ac88cb0d0e4b4a6abc02502d618fc6f28d571ccd35de012816b0c7e375c6ab8e469ae700940b5863f1bce39a46abd2cf0341232e01281db07e60fda391c1b3036e37241158dea87ef027c1ed806900fb03446d286b080f701a404f868d1c790096756816b004a01f407980e901ea01ec31f8e7d1d4e3b6497d830f06822fcc76985a11d9611346ab407b80fa03d407480f301ce00940b5863f1cfa3a9c6b592fb061e028446580e508aa114c557807d01ea03c470880250c7e01ec9a98988832f0184926407da62a05ac1fb807d0866065c3918197086610f42218d578c7a3b4c7658e1f0a25065e219863d086e10ec21a877b24a2144c6c38e1f1d7501f61fb807d032e))) (q (ReplayFast.packedGroup 6 0x1ec115933687ef085c8df434180aa0c360c491f684cf01ac0368da883ab027c03680250c7e34bc343843501a21ad43ea86f103aa08ec0f781f704ea345a0eac0250c7a156c2e784531a6e1584694407b80f6360c1338de703aa2fec6f2806f087a0d8c18683411bb637846ef80251a0e040c6c18dd9055a4adc03a81830e8202346ea803b00a2015c13c82f31a8e378c6ce80ed082a06cc20543419b064adc6f08dd103522fec6f2806f1bb20ab46ed80f701a21ad43ea875906aa01d41a081f9255608fa1a0cddb1b0637643258dd5053209e49af8a8a861b099c6f3807b1b0607545fd8de506c610f46f08dd9055a009468392b700ea04146f48ded07b20c346e886fb00a202340c18dde861b01bc31e81a901f2034435886b50fca1f543b78759077a156c2e78455271e37aa133c2671d0a099c03d830d07ee39dc0128d210206360c7318ea500ea192c32481830e820234715829900a2015c13c8d5d06823a821fbc0251a42040c6c180750c961c14907829f00a202340c18e8484cf099c98a4341885e10544ee426780f601d418685f91b064ce440182670c961c14907829f00a2041c4da4267861e06bc6c192b7004a34ac69c8341255a12543f38d290d661f041b183f7004a34bc0778cfb0c7e34e42d088dd0882041c03a82cb04ee099c2e287070ab61e5c11f876900424d2c1fd4803861a041c03d8d8300ea009468b88cb00a2200a465c07b061a00946c18d170e0a041c32588d88e0b1d0438245f9861a041c03d8075004a17e469586fb00a223d404645f980f60c340838075119617e437d8051136b02340c2830c8df7041c6c1864b0df61d0446cc29f05951bee08380750c0a2364010801d047e0bfc37d89898376039246cc10700ea061404648cf806e0ec2382c0750c0a015499282fe8bf30c3c5fd8705004a34a4467836317f600946948d2f1a6e0f64037830f055a041c6c192b70bf2180431e863f059649ec13b8d0f0aaa07cc31587030faa1d641de855b0b9e11548e28aaf0afe2fba467c0251a5e041c324863f19f610b420888c717ba47140df845525f9232e03d830d1b0600943248d171cd6232c02a8051248e015c711842d1aaa39942088e730a862922465c0251b06345c0838075100702340c18e608eab07e411346d782960482347c6490c7e014402b842f141e285c1f98a0a861b4c54186923887ef18fc34780d100de23642d08ec6861b0c3403d8075004a18f422a8bfb0b9e156c36b8d211d4a0fdc75388cb1d463aac082806f06c60f641de87550fca1dbc230840f119e3a8236bc07b0c7a0c3422a85cf0ab62fec6c192b7035e1b5c7348ecb13123aec76782ad00de10dc1ec8e808daf06bc03d863d061a11542e7855b17f6360c95b84fd020a1c141658277136a0ab418788030dae2ffc7088e0b1c3203bc1b183d91a960ef493d87571be61f9c0f987010c552ffe156827717f61c14082863d0b9e156c03a80f901d61d7c7248bff00a20d8c0f980910c560f44384935107791b5e13b86d697ff38e41498d6a90072fec22a863f00d601bc4018dbd03924bf236bc30f055a1c140d780d10d661f9c36b8701257218aa4dac7051b0601d46fd8e6b1ce6399c07c83d900de0d8c1de87550fca1dbc230840f1cca233e02b83ed01211e563af8e1101de352a3afc0f901d635aa382c43d270513f60128d170d0e34bc6948d37055a10d40378363080f0f6496f430d80f6360c95b8bff061a3a9475484d124723aa421f8e071b062fec75388cb1d461c1428c806f01a21adc3e2879509f90c3603d8d83061a39a41878ecd1c1a1924323863f0a4e3b2c28c8a10861b48e45ff807b1b064adc186810517f6233c6a7875f059609dc4da8e95080e03e4701440781a21acc3f387010dae1ac43f2876f1d3213446a98dfb1cce101c7394d53861e18ac00981988ebf0ab43af8e6f1cd613443824d4f886610f49bf4c7583124992467c6470c92149c31f806f1cce3b0475f8e0b061e14644674bfb88a6361a186c0251a2e0c3c1864341804a345c8e283411a6509c6052864b0c7e4a74138491389fe03449a7879491eb060c748477b8d6e034203dc07b26291d0602a91d08e7710446f4472381a21ad43ea86f1047509a602880d701be036c324826880171044005407b8c0a01ec182426984d202ea2dec3c901210c3632386490a4e009431f91c51a6634bc685851917d901ee0ab807a84c7191c32485271cd637ec6aa93751cde146463a407ba47218fc03d80a504ea0094301830d01b2115422982630b7a341a131c07b061a114c22a80d90c7e029413a80250c06098c69085bd8e46128a186c63f014a09d401491c884c7026c186807b014a18fc138827704ea4d345ec92db1b664e2406c85bd0e46098a2dec0250b7a34aa391c60505fa00a401093068b7b00946898d2f1a1e33ec1588047082203bc205d2e5015d01ee03d9239061b102c6f081b30e460c346ce440b835e06b45ff8db7061b1284205426988520fa4048407b8c0a01ec18242638c06102c25141d5a5da024a03dd23900f601cc012863d03aa041c1318db30b9e0394250801d061a09a4683430d820e01cc0b6891284d3009431f91c50e763482131c1d5004a098c8ee8d0684c711540ea802504d2098c8ee8d3284d300948ee8d2a84c7114c96d843303aa01ec2de92b709a2) (q (ReplayFast.packedGroup 6 0xefe03783be877b01bc1de40ab813202aa1fdc09f07f50eee03783ba878701bc1e143c180de0f0211bc06d046d08ee036823a846b01b411a423980da08e20a3c06b028d050e0358142828b01ac0a243f9813e0fe21fec09f07f902b604c80ac8163026405842e58c2e0b92171c61705c50b9e30b82e689031854240447f8c2a11fa23ec61508f90b8630b82e087ff027c1ff465f8c6a197a189c63b0625136631c84d889ab18e426a478d8c7246da18cc63b06310c5e31d8316862b18ec18a462d8c2218b223dc61508f5198631a86608ccb18d4332454f8c26153a2a3c6130a8d152630985488f031f743e847678fba1e9a380c7ed0e011c363f6870c8d0b1f5434246c18faa1b023b0c7e50ecd19f63f2867c8e9b1f943b042b78e9a0ada3a5c74d0e951cd63a687348e571d3439547138e9a1c4a37ec74d0df91b4e3a686d28ef31e843cf476d8f421e323b5c7a10f011da63e587ba8ec71f2c3d7475f8f961daa3acc7cb0f511bc63fc86f088931fe4224473f8ff21ed22dbc73f0b6d1d4e39f87c88ea31cfc3d9473d8e7e1e6239dc73f0ef11c8e39f87528e2b1e5c3e347118f2e1ec2373c7c50dcd1a063f386808e0f1f9c3a846eb8fce1baa322c7f50c891c163f986448e031fac32246fb8fe2191237ac7ef0c8917de3e985f68de31f342fb45b78f7e16da344c7bd0b6d11263b68448856f1c5415b40198d120062342c68500311a0634080188cfb19f400c46db80da1bd236ac11100d64aa2131c1a504c51b2607e805125451b1e30b93348d8718f491946b7814a481a35ac61923fd09b6052826c817b028405e45558c361552202c0a7080910260538408847f01d411f4275814a09d2137c0a504dd09ce05282728ce318f4338466d8c7a19b2194c63f065119ae31e866a8cdf18f433743cf80ee0f3a047c071011d025603880948177028405d40b9814202e22a9c61b0aa5156630d85588aaf186c2ab448d8c3a1232048c071012118c630c8630865f18fc197432b8c7e0caa193c63f064d1ace05191b08337028c0cd419f8146067a005c3f100151a3e05286b48d0f0094982466380aa472a319c057239d17e60128d2a8b7b009469244fd804a346220cc0251a2d105e0128d12871b00946874367804a340a1b2c02519fd0d060128d068623009469b42698cee1962133c2770445098e04d810f0325098639387cb0e2108ae07992f283b706ec0f141d58ede118a0cec9910db505063cb873c801701ec948807b0c7e18f4302800b0602024e0e38352811b01548fb400b80f64a2c04f83350c6618f431f82f106a64bd406d80df01ae072c0a0800b012607545ec934d24da1ad413b8021033a02340ed830714ce2a1c5428a4d09a213346b384190d2d075631f807b0c7a0d4c06b80df01b60bc432486050c02180c0ea822b00a2499493d809102fa082c090803901760e34214422b8c7e01ec31e835301ae0b2c3258341053d0756005807b0c7e18f41a981cb004a4714533400b828201ec31f863d06a6072c06b80df01b64a2c17892f504ce027c19a800b17b24d3493686b504ee00840ce81db011a05640be92190d861b1c3f287d50d4a1b640ea8dd1253e2b2a0eac277013e08ac6a3873b03a908ae04f8111032a359c1f981d581d602c20cec0251a0e342c8e28d0f19f6044402380eb0156065435280d18fca1b52005c07b0c7e18f41a980e301ae037c06d928b05e24bd40ce800b01a2098491c868f0b9e16f46d940d180f618fc31e83530396038c94586491bb248e46d983b5045610b4131400b8c7e01ec31e835301ae4a2c17892f501b6067416581410396038c06f809f066a075491c8db304561e540688dd1159638446a58111087e1344005422b8c7e01ec31e826906a5034607192f504ce192c14f875f00aa47dc0ac817d24321b243e286b726da198c06841d5813e37646fd8e6f087e31d4325829f1aaa01548fb80eb02b24a1a0cec0251a26345c15585a103aa34e20a0c07b0c7e18f41a981cb01c6035c94582f125ea099c15c809f066a18cc6d48d9d1b4233d49bb8dc9264610fc1658277033a36b40a082ab183a099466b8bf30e061c1c18883570faa1e5c3a186f10ed21fb411d83ff0f9e188c1b283670bed067603d82f10c7e18f41a981cb1b3a4c8c67a82b9066a18cc9a68d4503b6288c5228419082e46a20a0c09f0c7a36b40a082ab0b9e37142ad80f90e4501ee03d819d0c0a08ac17f41db8c9210b20cec07b265e067403d818d004a17e46c181db0d0e4d046908ea51c0e39dc03581a709fa027c07b8d8f021a056c38081c50e0a4a12343c07b004a1acc0ce85f91b06076c03d86870df51c1621f927c8e03498403d46fb813e08ac0128d1925f2340c685806b03664cac67f810d02b649840e28d33087e4a12359cd2b0d0f06245e28071011a035c93044fd822a05f4961923c827f04340ad813e833b01ec99785f900f6067474280251a422f1427e419d80f608ac30282ff033a01ec5e285f909fb01d408281890119068601a83b0833b17e403d80251a56068469c80251b06345c2d08441055a08ac681806b1a1606a404f8d2f0d0e034435987e70e021d8c0ce827704ca005c0f983fb1a1e104493d8cfa8343009468581a9013e360c03a80a30c7a18fc5fd84fd0ab6173c11f80e30066068235ac63f04e91ac60128d1c8bf3) (ReplayFast.packedGroup 6 0x478a947cf65224e0f5c894528ba23a44ac2d09132a50b14c41e485749abb357404252838c6e237293fc3350cd93f762be85469fb349fc7ee840f1fb149fe2088415212549f61558760a4e33a6428e524789d6491a2fbc5f724db1dac23d523d8b6a48f2932c7d9244a4cf2930c2e324bb1cac3f19214915316b4454525b81420074052802f044e0a7a92ac589237d494605080a5053949363ac8726a3c7478c36348b98fb24894363488f9172084c10c888e917321fc10a88b8a48f029c050842ca48b14b42a44e1b89c6184438286f50ed6386a91ec5af121d48ce235847ca433203441b812910a1481e23e91ff85c647ce3958782a3e300748f6c02f044547766d2829ea3a31bec3ac8546a39f1da42d251cb8a6218328e4c29f238b007401782269c0f381c2d251b788d613d48e144d589ea1352392c03d01061c943454e239c461bd272bce5708f546c630886270fb21e9438085eb0a9142de100823ea11b4e6456bd27326052b2656b8ac907022afa838c20704121832837c1f9047d407e03681f10cf940762b183c09dc3094c8984edf83860c8c91d4edd8c46198276cc107037a039276bc107037e0392769c2871d9f07ec13947f182061fc2766d003008a4152765c3591d8f1d0c3a29225268a46aa762c055011d1fde3fb87d69d8346f43134ebf8a5a153275dcd6301ca028c8f74eb58822103c7e44d959b2a0eea759c4530cd53ab607f8fce9b6f36dc1e04eab8b421c62754c03d082202b2753c4d107f11ab613d86ac9d4b017c09b4ea383ee1ab605586ad04ad3a8693b84609d331de43824e95821a04447dc4e9180d64a12746c06300713a160f9827d04ad3a060818185011d39fe29b860c9cfb02d414e4e7b888a15741de4e638896398a73cd01f092a407273bc1a7257e051273ac32304e539ce25284ad075502f608080bc9cdf482c3a24e6b85aa0c9a2dfc4fb0b7e197a734c52b0a91399e2c486269ccb13a432c413b8cf218c209ac13b003e04d2731c371079d0ece3b387b887530ea401183b29cc319e432c4e5d80ba109472dc36b0755395e3b587049cab13d426e851c9be716ac6f94e53a67e1e942a385f108f5394619d83169c9f0e842464e4982a6128a723c6fb0ed2169a1b6c6070aaa154c031836d07551c2e39f870a9c8b0e842ab4e4182a60bfa71cc335065138d629a80389c6319442e94e2b89ea135a712c09b013e377c23587891c471df423e4e1f8c3e485270dd34508fa179c90a4e1983ae147a708ce1105c5385629a8533007138462f492149c1b0cc432c4ddf89be377a705d36b06b1381e3b486fa9c0719142f192149bf71fa416792ff063137de16783189be7027c04e8de09bdb4d143dc4deba6b248526f4c7891bc74d1490a4de18a5a169a6efc46b09b1376e036875d25ba49a4970800f0469375604f84410ec137460508e7e9b9f007c1114dc980ba02ea6e2cb21272e0dac0f64dc180be089a6decdc1035a36f26e0cdc120de06d485b4dc1836606bc0db90709b7b06c40d7908c9b770ef46dbcd7701091e9e03587a723d6051a6d6c04500d603ac055813f1b534ad43524345854e0d541a24da58c36089a6d0c04301e6094c1f180849b3b010c1eb83bd1b2b35dc0414d9380a202ea6c8c0270335363e2ae85c48dc702ac37181dc9b1706cc9814d8781de012420f80ae8e3309e438c4d798ad218326b9c53b0c190dce1ba83730c1935ae9a883ba9acf027415692f09abb49c411a4d5786de0eaa6aac5cd0cd5354e0f893671a9f49c41194d4b87d6023a6a3c4390ec1351608092549a7301cc0e380e49a6f19dc283866e9a6700f41f0841f010634be39280ac9a5704140be4d2984ee0b2a0bec05302f9349615581f7013a01b49684d2189ba1bd24c4c0731311347615792e09a3313b432c4d1785aa47ba00cc1dd0dce0062689c35f0775343e03183aa9a17077405686e38d4e1b8a683c36f075d340e11a801707790bde17b860c8d831b043544cff859e0c4a67dc7d3010133d620f80ac98eb0fb49274bff8e860d5a5fdd1e1044d2f6614b86588fa71f4c34c4bc586d20eaa565c037075926d600483ba934f19442ed4991934e4c0a47ac2a50abe47c411a48d98ec24a4a0bec17d2545232e35680aa91930c2c0c94803a4e21b6a3fcc69d01091fd622987f386d20f3a3f8c05525451fbe2b087ed86be0ef23f5c45301c91f9e02280aa8fcb47942a647dd8db649e436a47d5822206943e747d3a56a1e623e8c369075d1f3e35492c126051c6615181f30e3209923e6c6450e960d621b7c36f06da18323e5c1b10ec11f2604092730da91f1e33b85070cd51f1602992a28de71bcc8f481468f7f057c36a4739a5d21ce23dec111028d1eee223938c8817026420546b980da1ae233fc06f0cfd1ed60d392b28c57027431547b381ea3b123d8c439271d1ebe15393908f530ac496a47a7887e4b4a35fc10f0d7d1a5e31a86968e5b026439647a1814623223cfc05f23e504fe0d3813e8f33069c9804797886e3b82345c0990d151e5631a9244810b01a4042408180d20202043c069010d020e0348082811301a404445a98c6e16a22d3c6370b4d169631b85a48b4718dc2d144d78c72135a269c63909a5152e309854a8a9b184c2a641938136064a119c06d046502be04c80ae84cb02741324195813606520ccc09b0331))))) (q (q (q (ReplayFast.packedGroup 6 0x464c7d2851500e201dc0398f25034e04340ad930325821b9407c81dca32701c403b80731e4a159c7c6905f1e86069c086815b26064b043728fa501f2077422ec51908b9438602280eb0159417e0c380df01aa078a360c04501d61b02785c607091939e62d78dea903713b4237848c8acf206c2b3807700e239e48708f8c9cf3159c40d8e791e15415e03b807120ae3e7c7d283df1f51415e7d08fa307a63ec27d0c3d91f413c2e0388f0b1e21206e82b83e320be159c03b881b00ee39e4830516b84fe02ba82bc0770ace417c8b58e7920ad417e2b380771036159c1eb83dd20be060482e505f8ace0f5c1ee934f20b9159e2b380270036464c82f533580ea01c47b780f91e754c963a58356a0bf4cd482f932500e23c4299ad05f00e20f6c1ec8f14a0bf01dc99a905ea6db103423153658d761cec2315335a66a159a34ac6950c59414e30384a2903b1cac173456780ee01c42b3848b103a3c1a2b3c07120a6159c7c883dd2301159e829807107b6159c783505380ee159c82952278c4e489c171536381e6091c15287611d221a640028080a6c307dc35c52e785564b9a6a9c2431aa54d7e3fb88f0a5e7090497953378056006c30e861b075d17e600585f8a467137c919525da4ba4cf299ac48b03024cda8c9c48b030204ca870cf9507aa3e2a847c5e905c5417e0388f0d20be0f9483050798fa64d9a81cc6270de21f5a804c75b25ba47a4970800d26053e861ea8fa09f574b741e14f6b8a5a16ac2a44f1f8a62155247ec8fd1ee539e60c0934e9c9f0ac493a4d9187ae464a411d22505cd20860d38fb6903b414c1ee90549037206c1f183d722f1206e8b583dd22e5205e1eb916e8acf009c00d813888bb01dc0388f1f08ba3e341f2917888bb36441f08f1f07a2205c03b807308ba05642b3933526be423c0af90e09033186c32c456788ba05646c88f1f01be0354039881903ca159a40cc16102be39e22b3c07700e641e40ae903888bb364478f845b08ba3dac2b383e500ee01d4039801b005244f484d9061030e043487487990d8a47a4353869f26ce08ac88a9161044609dc149868b2011159e1f083e51e3e116c1e8881700ee208440c862d0fb21f7c3eb87a50ec646cc2b3881d1035207e23784ed1c9d20768c783a10991159e2b3881d103e16e42e488231f4f187c32f45678c4214ac2b3854b0486203a40fc07700ea15e429485470b56207a7b5c18110113cde1588e769b233c7c03880771f4e364422c845d1e6e05640c081871e1a3d0c038807700e63c940d3810d00ea3dac07080df1d220acc1588fab1f323cd633485129b2301c403b809b1b223cd279bc0771e3e01c406f80d51e6e07947a14f3787a2205c03b8f1f00e213240398f2508b63ea41ef8f9f26be3c340ad88211032161c1d0881a9e3f0f6c1ec845908ba038406f807500e23c7c98e8f730a2619d42e98d910cd23cdc3d48f9ca6bf060424584c8a6a70cec914534f804e006c098534d86c60fe2943c1ad250d364606f8d90a6971f649a1d22505c14d0610b86c6a677499431646c1815a1b040975339a0323e32999c07700e23e341ec8f94a65f138c28e4dbb802e001c6dd531d80ee01cc0388f2d07b23c92980c07700e23d241ec8f42a57310341d851a387121c1c34d4f0b80ee3c2c1ed83e120ad3c2e03b80711e1a0f4c785501987b60f848b54f898d324a641dd4f1f80ee01c478f91a307ca3e9a78fc3db07b23eca780c129090136761af8d9c9257493417048ed82b63c7a442c88502be058480c4885a06a057483a48179f1205642599335095201dc03a8073102e22140b0815d20f241ec9999072910b3e2425984a902b24cd499b881700e622149978842910b01dc81c903f263a221240bc159266e4cd403b807500e200ac00d92b91dfe3c547808f0d0ac2205c1ea8f0b075e4c0447681d712551bce379823aa66f009c00d8136910b0f74442533581be03540f5533387ba092c4424f89896e2022400c3570e96200247ec2411f11205e47e881703ae238a997c15f02c240841ee8e78a6530f7484f532587ba419a863c2491e9d3d1e8638f47049643b2991d2b910114c7603a8071207e40c41258efea61b47cc99e530b80ea01c4985930d21eb43d41258f58a61b01d4038824504a23dba985c07500e23ec48a18243222d4c1e123824322014c161218fb0a60301dc03a92fb8a6215d28eec65523b94be634f875b07b60eec0048082868b06a41a252f5a4e60512979c2a50d7119fe33f8234a5e309d413792ef85aa4bb61988328a5d707c41598234a5cb117c3fcc7f90ee54b8e02880fd011d31d602b8c74a5bf479c1e752db88a60f3a6aac6751aa91ab61b584048d570c3c13d86ab0326001400986ac8d571b7495793630d5618ac00380aaa5b313440cc4349836e0ad41a446ad85461ab23dec1ad0f794b5e03581b526854b5607f80b8a5a711d41bc860ca5a30aac11d52cf8366051a966c0fd01211c2613287090ea61712705ce0b0c594b2e227837908094b2637d87690b454b0e3b4878aa57f37148eb52bb93fa256c0948a56a57320cc094884ca56f172433552b38c42189a956c46f0c194aae1c192a98a5a151a903c5e70bd2481a94fc1bd1ac5394e1c18e52a53b14c42a94e5b8aaa154c0318e5aa52f137427a84d2a5270e3c1cf80388343007c0d052918c2e) (ReplayFast.packedGroup 6 0x13d49af5267814e4e5c015926727824f2476853cb8b72174a9e4c34b25e14f1e737835aa78b173c2e952f184d64bc2263c4c725454f069cb836b06f2154c13593970046089c9e053c3869e4eda9e0d1f5272e00ac1bb926706620a8405380b501ca4f040dd84a2a7834f041a581cc996f32e465b8c9d194e32b456d84f50b124d7a9e0c26b038e4bc29dfc6172706289a9dec6790bb50fde2c483f69cc3186473053bb8046089a933d397006a066c0e0837724cd4ee633d8526a427484c31353b78cea19ba3c0c78127691fde3fb9214a76b14bc2dd85a8a76707ec2ab53b18442155a9d7d34511e14eb690582e28f031e043dc53ab8c2218545d153a9806609d29d3c1b901c939de0358e76a74b04a44ac4e478c6e391a9d1c6350e021f6447848b1803622c29d0cded25654e7e30f91bea73b1854500938313f94e6e1f6818a9087006c421539589024e4e8f982e691f3006c47c4ba1973a2e849bac61327054b960eb894a96f32dbc5b98b7926ea161c9725391a0e209d29c7c20104e94e3608a8138a71306e40f4537d8c6e4df452b5387973a2e845b6861326f94e0e31b937d8b564df29bfc47d0bea0b8a6fdc63b1bf54df62968e46a6f318d49bbc61f1bd54d669ac862ca6eb2ddc2d58b7296db18ec31b8b6ca653070425152f98c6a18dc5e352e596f22ddc5b98b7b11e214b46f685a6a5b303d497246ab854e1aaa371c0eb0dc5359e0d78d6683c303ac0f052d181ea4be2956c0fb058d1e9e0da87a69b5f0ab46d74d8f888a363a47ac24911e94aae30492d0a2c316ac8b0516b808e45aa7d0c3dd1f414a060d892d8a0af16ac955501d8c3a4ab27d6c445203933d60778cf49c5713747154ebf8cf6176a699c0ef1a6518ae156862a8f6303e43d847af81ee1eba35fc1610d7d1cb601e872c9c4b10d482b4def838a3eb26f3c1c5033537962d58ebe9bb3137c712413f80d604fa345c0e90d15375e04d809f1bce47d46f2809d1bb2360c6eb92811bde180499453718c7e067c01a925f01c64e5c0e1807a915316d445452838c764a0a95bc675256d4b3602892cca6df0dac24653358ac619fa999c5f109b11fe63fc87b09bef026c04e8df6a653158c2bc8866924b18d431c8924a63b048c173530b85aa0bf2980c57f042a16cc73452f38066007c11352d186520cbc19886b6a3f300441dd4dbb9bda485211bcdbb046d471e3048574a32703cc33f518fa4e6020a33fcdbb0cfd3cd622a81cb1e6946360fb92d0a2c7017c09c515f89be457a8b0c3851d7d457e2738a44a2af0f6c3ea513d8a6215c289dd1ef050e47e255ec38507062af26c9c0fd1b2541e6306836f20bf14e401c505786c2103c1fc501f840209ba7f7c04f07be150c1c44fe98cd60d4a7d6c44d0a253ca67948fad13aa085c4f24fad842608544fe4f299372272c10c89ba9a17008c098492d854e03ec8e3480980ba02e2402d2dd077508ae2d885468037006c115807300e24c74794422b8456006c03983db26511b96276848c8acf11a423d445d89be11ac23d401b8036417c184801b09524c8c2b343b98cbe099e8da921483c30114685406783e24bca00dc22b0ace417c133801b0772061c03a807100ce4cd479d845d00e201d40c38f3b034e05644044067896208ac2b3905f04ce006c1dc83d9086e061c0ac810d00ce12dc98081a701f211749818805125a4b0479b8e910dca0a940f08e998d2618b23e7ce990a3d0ee60c38159021a01d40388fad1ede3d1421e8363034e4c0c3669351078615847d8401b87720f44015801b0f9e12ac1d547cf8772099c82f818702b2159c0868071081a10947f48fef1e8a069c3e74fef8ace0114133905f030e05640779301034e11746854fe984ce08ac0388ef707b23be23e7c7cf21c109b618e826c99f7069c89d49918446155a404c1dd034e04344c843b9a0ae099e11583dd07b6159c82f818702b201d480f826722860ee407883db007e04349858cfa877320241ed83dd22c60a4c8c9426787b60f741dc900d01e200fc00d802926de1b14353826701550ee61ee83db007e043403a8fe922860ee488b4fe981e20f6c03a8fef20f23fa280fc3db07ba43aa1dcc1f10486026407493670d324ad4952901f26060ee40658234a27703dc74850bb8cea196284dc7790e91417e038905f26663e4284cc4bb03c5417e11583dd07b64602803c10d26053c960d581dc9d4706d4981422b9e4a01dc115917907ca45da115d05f04551f563ea83e107c646823ead18d07ca463a115cf25045601dc87483e521cd08ae792807700e61f5411581a721320f9484d422b9e4a159c0b0807700ea01cc115913b2132457c404c10d26e908ae792856702c203c403b807507ca11740ee86e50d3a2024115913c901301dc8b0445d8a2a11723eacf250ace01dc7518809217601cc03b909902c200fc9bb807300ee426403a913b01e203549b3911305960a4c13b90070faa02aa404cf250ace05844044ea39e4a159c0b08ea3101320249b84ea3804e037c91d830b00ee01d489d8ea305620aac8c38edf22ad3a8e0398077213201d489d816101e200fc00d802926ee4d9c889822304ee0a4c14390071d46455a9bbc10d0fa54dd63e9822a901312c4404537188ba216a9b7c10d0f314d3e03b801b00523694717519381aa0b2a792c07700e2159c7c6905f1e86)) (q (ReplayFast.packedGroup 6 0x2a45d2422b8c3e32242968de9171a0e1411585891541322630f8de9174d108e50284230f022c0626f84e31989108e31b861507e22c84219842319de336464a91bd09be1bd43b38b0122c1108e198830b084633746448cc509ce02a623580a88847138c64784231bc304a49034c8f84ee16ac27186370c2a4dd437a92c924164d1415792b30b8e1f04974825703e646aa211c4e30c6e333464789af08d616b472b837f096a3172054c5ab070a11ec3bf87590ebe1da48b084231bc20834054825b053d519ea21946716414e0e12d9382a8d32644a259396a8cf13ac9dc944325ab4e5c96a8dc4a8cb18dc30a8cdb16b2332c2d793d8a8bb18dc30a945ca82b0b548f79415033551063289440a5ab008c96a5383831a0b348f74e858c1215c2465c5b90bad1706388875c84370e1427386370c2a4b2437d93830b821d643af91610846108410d8e8501de232a54cc21715311c2e1f8946514ae16bc29682190b460ecc385546596722cfc59d85ab0a5a4acc6f6cded0b454cb6310932ca8c719d433554618b5616bc5875409a44a1edca0482e29c6b15642aa83a51c694fce3a585a30b724fcc2ec54598e962d5e5ab835a9cf3185c31a8e78a5f316e4a2c4ad58b122b525dac1d70f9d159e5da8bc909c6159a5e3c74b18592f0e2c2903e8acf4be430d86150c7e2c5c5e38b890b5e1c1437a876b268a0b549158bc30a62154c306837b0acd395e30a8e568e1714b42d58de506f610c42e985db015216e415c85a30e160a12a2fc7830da6059aa2ec5ab0dea482c9a2877d05ce0b8c2fa85e908fe150c3134b7b8c2a161c9d14b7596ea2deaa2dc58b154d39e630f8e78a8b30ae42eb54578c4237aaa2ac3772841207640e8644a8a716bca28c6fb0ed25122a27c6790ba551361068f1ea8870364a21537f8e0a1dac322872b26fd51162d59444932300dc0118990a8970364a2054498a5e16ec2d154478b5e16b45834c8b839e4ee25abc2b90bb52cc65ab85b30b622cc25abcb570b6a322aa22c5af0b5a2cb2a21c67928830b2ca14499186f20dac4c8543fa87a290c2728a54a87b139c2718a46a877016c05d54398aa6089aa1bc5ad27c71884a114b01842e2c02959c57b2565481e90393e296eb16ec5ba4c818b5a16ac64051bd8b5a16ac646422b845646f447854358b5a16ac5244e1b8b56386aa19c4a305f615daa18c5bb259150be33a9266a85b029c94985530ab20de41108038a8574fb420251e78a6215542a9822106d6479c2025429889e1762933c34d0cdd2ee65c88bb924ce2edaa13c635284b187ca11c6171bd5499e2d69266a84318fc16a8e7ea83f16ec76e541d889e173aa0dd27b0ab150660cd8d16a82f16ac380541585aa4ca61a583268f035054071939706ee1e048fa9329038e128a994c33101c64e5c1bb91f526520caaa0ac3310f02345c8fa93d30335504e0e1819aa82318dc29685ab281f47942a452c98c6e14b42d592c89cfb3b4473e80e4a81b4e5ca05c44f0ba5383631f8e0ca75308243c053878c7a183257ac58d0b022bd2104d3ff2752500c01584ed08de12ac9b7820704124e1c323901ca5e34bc490a54098be6169aa03c6111c8e14a42a954058c6a1f3a9ffc26b014e00aca0191ad27fd4dbe053803902624dba9ffc4ed04d6500c9fec02b23ea12ac9ff93fca80713b41d19401816e10c29fec13127f94ffe8fa93d2a7fb029c246836b27a600e29fdc4ab02614fe60cd80e3272d1cc6398861f1bc54fde308861317754fd6339866e91c7006c4714ebb866218fc0158d550cde4e5c18f834f06ee0de41b5860d1d76194c05a8430a073048c17140e18c2e40e2015c02b01c14fce15c835aa7e335fc90a4de18b563782961c617270633ba81cd38319952de61848e2681c303849cb478196f21e049614fe98c6e14bc31090388f03185c12d83f1273a4fc49c18a57273a3fa49f883f104b6185c9c18a6324a64e3c8fa846b14fa284c16787810aee29da3c0c6370a5e188c3c053f1a73a3fa4929938f23ea096c9f88a79150a2a1c50b93f30af615dc53f53f39456484619d88f1242233fa9f8c679270f494c2e953338ed61eaa7f4d2530cea19c413a8037272e038c7f452c396f24e749c345dda66617742ef85a725861362999c7e91c8e1e14999539da73a09d29f7d39727db0de41b58552a73b08240fd8554a70f096c1f8939d270d4fae30f8de99bd2484a9d7d3af0ff94fa61cc929ca7cf0bfc9f2c1c10236066a9f1d2150fb2489499f937ea6974d2c31653e18fb218b29efc7010dea1f64905908f0c4d4f7622792d3272d4f6e25b8134a7b3470490953d786960bfa9dfc12912c54df630c863f05aa4b4a933c52f1c8d2de6933844f16f24c9632785d2a5e3208c3ec521388d64a5a65bc46b252e187c9094ba188ee18325bcc44f0802038c06c80e11aaa2de49dc84b103c52de62eb91f527a60a24218837b057218fc1988e6104d647d412d80a707e200e40cd83a507362de430b85d30c9a2e84978831f26fa4efc19a8cb70aee15c417d9052996f14ec992860c974328ac9788335196e0d5c3a1933f08f611ac5334b79857218fc1988e6104b62e845bc92f1066a13240a984a3264b11a423d93250f054f565168a2f27a228a29e9c47702aa128a9e8c5bb0f294f3e094894ea79b181c0aa8120a793055423b8120a783) (q (ReplayFast.packedGroup 6 0x26b25d2ca6d09ca29225c7c3f713912b8653a84e514a11ff64fd84e513e91e26031805f0919099e27a87890ffa38ac914818d1c7102a60548a5b15c2099ca218c7e96830b048d44ae19682099c33c861915c238325aec5bb2892498c76e4b4184ce4df42044b3b9942138463947c18b5a16ac635470b8c3218fc16a860c8d273224137426784ce19d46438cef04ce02a45c78ba50cea4adc5c783f128c616e4349870a8f031f0452946938c2e136c9648a5686571a4c31342678656099c33d8b5c84cf02a4677832b15aa0fc459c8267193e32ec6548cb309ba13d43c08cbd0b5e2cfa59cd1f50a6244f42a9844f07264e5a133c6171672187c05483f104ce190c59d84dd166e329259dc6430c3e326c59bcdbb2891099e05487811cf2187c59b8b3b166a13d4133865e967318dc05491f5194232ac26e878113222d049cb85af089e44f4a2b8cb495ab4fb420445678b5a32f2195c0a9144202a452e8ad50a5a16ac195867b07e2159c27593b9039e2ce430f92150fb21f8c3db93f2967302a452f4ad58152295a195c0a919de2ce41958c17182a304430f8ad4981f480c4784ad58152303c26e85ab0c2e18dc6f5432b8a5a16ac30b863723ea0fc41958c9f197632a427a84dd197a391c96487051966096c2dc876d1c564a5c0c6846928661f0e16a832e8657294c1f88c6906561f0626e8a54865714b42d586170c6e391c96486f504b60abc9a2832b19562b54478432b8c2e1c143b685b906161f0427a8e2b0d2e063419a8e3106551f0630b87050eda1c043a186f52416156c6f585e70f82134c27985c68f831f0c9bd87c12542179c2f484d309b20b8c1a4826306b131b62d58ec1255131a62d586170c6e31a464b8cb5194a187c26e942298d332846658c9a967302a46778c690c6e32646588caf19461374a1285af0f022ce2634c3f11642102422783771a2e174c2d5864d18d2327c65d8ca909ea32f4a108cb298d31934a1085ab0c2e18dc6348c97196a31b4652861f09ca37aa64bc5ab0c6e18842bd86270fb21edc380944909ba32aa634cc69192e328464d84e52861345e31b8c99196232bc6518c6b0c3e13742d6942299df02a44fb4ccb8b5651242bd93a0997b5124931865e991f16cc3804c87a8d22e945c747ab8706415c93687aa98ff4df49cb4a8b8432085c5454ba58cea00ac05383311aaa4f0c75d8e7c815350bc0544b8f9aaa2c825aad1e525511b7626f84e7171902a605486dd16aa519a054c6dd0152323c63f8b8f0f022e9263fc0a907e22d545438635191e18545388a6713d229e490985b323812d5636e86790c3231fa36ecc870dba2d5223ec12908f91b760548c8714ce137c36e4c898a6a4eca211c72b0845321e05483f1190e3222647c4df09c63302644c0a9150d321e5388a6727d62a12640c38308f502a664080a8971f26445c79396990319e430c85d3089e173ca2a939698ff38345708ba596422e3e227944e95c3136c3c040a9815219ec5708b5da8d2186c33d83311c1a13ac590840901c650a401a837906d65064143855695c302a45708b558cf6159c27593b928164b525a8c67b0ba52d2e26f84e718fd2b86054867b07e22b842b385d30b721e0432184df14c629a4296861f0b461ee49a28e67138d2d0e03183ae95c32b8426f8a6a95c302a436ec7810acf19ec36e40a981522e3c8fa8991272e113c89e83f1289619442b38b430c86137c2718cbf198651243dc934511e2160c5704b4387e218dc30a8b4316962d445aa945319c12d4631b8615242613d43b687ff0cbe2d742d78704969718dc5a5945319a12d0e1f88ba50c2a32045a18e790c3e2d4464387d911e2160c5494c878a5e11ac31b86150f0e1edc6fe8ddf27064ed25a1c6371686514c65f4c81a7d639e430f8b470a5e16ec90a87d90fae1edc8d985a90cc231f612d83351cd52e9630a822b174a31f490984f527d61db45e087ff0cbd31f631b8b0d28a62ec25d2c6371616514c5d4456793224e5ca2586510c9e47d42278409227a159c5448b0107e22e9463e86370c2a508c38287e90bca1db439f85a71902377a63ec5af13d92e9631b8b4d19a616bc9f145678ace0e64218855924f6175a5c7cb8f0151197e2dd86230cbd2e3e5c78c7d17492e3e01584e30f022e3a63bc46b1cad2e963c0802b171f102401b803506f250b472d46dda8162c82054c0a907e21b745c78c7709be18dc30a8ba528ca16ac3f48785242629ca5d2c4df27d62e9473c8b4e98ef321c32184e319862d0c65e861f043214b463b4c8794d22e9473c8b44971f08ac5c794610c6e185464393d91765321e9f589fa971f08aca3086370c2a4ddc5d546dd87e228145c78a8908d62c0431b8615061629f42d592c926ea517437a87e9055e049c9a2878509a6377c22381b103261b7438a92b30b8d32060c6825b1a2d2e3e58086370c2a33646668b4d0b561a4610c8690884717a4170421b89be138c53040a9884602a410d8b8f0f0231f626f8a6098ef49545704b8f89c61e0210dc27706160fc4a1e8b8f237a31dc66d821b190d31de8de82770c6e185463b93d9043631f263bc615199646dc6464b8fa87a2e3c6409426971f187c6f48b8f174b16aca134b8f98ee16b4a1340a9884602a43c0822b89be138c5d240a986620fc4a1e822b17762e5c0548baa84570cc41158baf171e) (ReplayFast.packedGroup 6 0x1e326f4c1530609378e23591b89b77008401b83aa99db179c72b4cb58c36472a59cc63716712b6665a872b05c217bc2f48dea89ab11ac26a4abf95b216042c18abe988311ec3c1876b0e561f848d54ad99882163456c4cc389c6137c6614ce585820d5a64fc4dd193d33563089358972b16d45ca42dd88de4e1a16dc2db05ba00e2665c617242d32f631c863719a932d63f18e0299370c9c35b860c98ef186c85d4b6188d217d45b048019002198260ac21305c12e3e29a853125bd2d8681c848c967318d431c8cd68d270b541a683288d230b541a68326897f18e463b43f786d6102218dcb390bc617bc93040e1a37e1f642f99342815317a4495402b815200ac1fb80e1015210241bc8bb28413139426e8c7a81c3038450080a909da187431f82090cea196433a863f1aaa0c6a104c0e1015212fc54280a90d22500c5c780e10d260fc45b0820919362a1c19884ed091a048c30f8c1525e231a610b89ce96c3038453846918c2e1a4c07080a9097e31a46798cd719ca33b465a8b610c7213743484c69950a29c463484dd14cd305616a861f1992378c1334693815213b41d086930662500c5c78c151bd12e3e01580a7171e09ac8d64cb596c216cc6764ca5a49a39a2634d427178329e42d989e8976718fc6524bb1a1a22a4e86f865d21b512fe015861d09da2a4c9cb8037006a008c1bb84bf26dd2a4e33c8e0d2885038605484a901c112ee10c821715250386054802b01c20fde27484bb18d2102401b803500460ddc9b740e197622c846aa8bb108120ddc1fb80a90c3a0fc40708bab172e2ecc5e485ad09ea32f4a108bc081c32ec45908cb50662185c204803501c60fdc1f88c912832096c7239375237a03849618c8d19b636ec27a8cca9c8f2ec4590844f196a038c2048035066250641b5837906ee008c01b80a90aae0a1c2ec864f27f932d65d88cb49a2f13d432f4bb187ee2ec45014cb38a7218325d8c0a909da0fdc5d88d1706624ffc5c78cb29a2f324430b83f125924dd42dc825b1a2e11c4239939701b2038ca0c86510596176268bc3f119224dd412d8617259216e42d586370dea1d9c68b837b1bca351610c8217152d345e276848d1a2e19442188d450bb12ec60548bb127fe2e3c19884ed196737a464dc3a11965324653984dd14d130569ff80a8976302a41fb869314f50fde6488b211aaa0fda59bc589154d0fde6488b21015230541fb8c911c8e2cdc29685ab0662102401a8b2101c618441f88c891b752cde8fa83f719222c842278409006a391c59b833101c650645d88bb98b5a27d25d8c40906d600d401b8bb123ce27f25d8c25b0c220fc45dc825b07e2501a59bc3f10c862b8464d861f227a2cdc5d84e47996a3246a178e47006600dc9cb80e319220cc413594189ccf407c1934bb1976213745d44e478152029c0158c91280646b4276833107ee4ffc723853d196637a2723c9fd09da029c0159403235a0cc41d08de9891a345e16a9415022a47ba677c26f23dd326e5d384dd175d324605483f718d218dc349946113fa322430886f5268a37ac316861f0b0e129c5c44c8993f613744fc4b398c2232221fbc3f71642355459c4c7d8c2237aa59cc3f7164202a460a83f71671146e22d851a967310241b58377006a00dc590844f01c600ac8fa863701520fc465a83312832096c59c8c9106620fc42d6943514a244f4a168a4b146231f49154c91a64a33ba59cc4db15c2187c6f443f7815218742768c69167216ac29683f70cea4adc7068c911a2e13744f08c9b14c9345e4f18a6f1937086499643f787ee2ce2376c21915210fde2d5853d015231a427686370dda0fdc9ff8cb319de2e3e30584731a2e504c19646ed815231a41fb86370b56184437a9345241614f437643f78a5a16ac64d861f07ee2e3c71cc4dd138d326e53a84dd14d52ce60548c6909da184431b861d167219d495b8e0d28d231cc5318a6d14ee1374a2b4c6989da187464d4b399c7202a401580a707e2399c634833128064ffc59c861f1c8e298c70f934505aa099a723c4ed074210c4a0d8299041a087c8d6848d02464bc259cd40309da00ac0538a7d07422ce42188a8313a6506c31085830532189c106821f1c8d31a671c80a90c2218dc3498c730dea482c9a28c689ccf02a4276802b014e29b453a83a10d262ce49d484310662500c537941b13920a642c1820d043e23c4723d1ad0fb21234912931c944b288c26e8a249c73190c1f88e3909ba298c5358b390c3e2cdc5324e3987e229b453a8b390c3e2cdc5374de98c861234091921528121f626ddd41904b6391a314c6110c51326e33d8e0d1935324630883f119224b2268bc60b08e211cc9fc832e99df184437a920b091a048c8479422982b038c2748c14999717c48e14cb5881200dc590826f006a038c06c9441283132ce198836b084a4e5c14f80e325e6506218dd3970cde0c6c9694ca585aa407264dc4ed27724b540718c148d2713b4a3483a113221944218939701b2038c34980b9003e506264bc58913a5321e30f8c86992316e4a314c89a8461bd42f493ac990f18845414c7d8b761f643eb87b723664ed463e8edc98ff187c3108c9095d7084c5754c738b5616bc4f246eda566509c8d582190dda4adc4f64c69a84e508c8d58a7d0c424adc3764c1581b242649dc4c11949e139453949ad8956)))) (q (q (ReplayFast.packedGroup 6 0x154459754cb82b63f12391c7230d5d50e602a9438a99329bc4ae81d71451531e5208a3709ea28d2a62c053026d530e6ed83bd2983004400b86b8a88b28bc53a81d712c525f62d785c492f30dac73540e192fa1b0c4bc40a981c2179405440e181c2189a596c6c716312a365968a8ca63310d42304b2f80c608a2596d4451666160c2c4858d165e2cb459183c90a624a7498c8f1ea88b2a3425484b328894c661cf93190ae9511659185850b162cbca228b2ca81f14dc1e58574a363184c8d885e50bc6503aa2cd4590f0552fea2f8480a74729bc78f8a6ca4e3018c9d1508f8e0249c43a184f1211e0d628e7c613239d52f62b1855f22f1464e1529192992733ac2d88c9282f301a40bc54bb8056494aa5cc0a501420a6c43e54b7881e3fbaa5ac1b5200d52ce21e8363077552c608781a5032952be0da8146a95b43847efcda9027d3f5e7ef8ee504963f5a3afc75f0a3952ae19a875ea95303cc04254a789c6481aa52c4e50e01528e07d835aa9430b3c18a5201a40248aaa4fc15d02b63d22a4ec6090601526e31d82cf0de12d86912863b059e1bc438084db16c152661ce929ca92f19442e882a0a68715bc11f52d1886e4b42956c2a9255936be0d78daea42716ac9a14c778b56484a1cbc4ed072d1e0631e8c768437086c3c052a98b564aa28b5c0ed22d51f9e07587e6a8cb18d4a3253f78c2e4fdaa4ad1f500f51eee15a87ba9e6f01b479b500980d640226cac3e10086020a3ccc15f25a20f6c8f48799002a00146ca528781364a1aa49c05524454f1e9e3933c991f184c64754918cee141c293548f89c21bd2a46c053011d522e2e680e4a913142c6aa548780ae493a217c0a1014e10baa42ce630851520e0aa8300a9034ff45d0547f8c160bfaa3ec30f09a22332a3dc3cd28f3172c2b854778a660e542a954758ab2155429983aa897f137c25f54738c120bfaa38c1cb06a551be13a829ca8db46b4a04546ba49e1ac2916c535043e1552783c5350aa92e6616a922c971709d414f48ed84ba0a0a36ec6dd173213845c54885910a3cfc4768f06a6b316349ac5469859e5172a33c3a10861519631c863b17ed2fb61ca847109192f7ea328bed09c22f7a5f0c5b50b5e2f82a32c4dd09ca2f72a31c27919fd505612d8cfea2eb028c05291eea2e30ceca0a5165a2ca45c432e9174913b3fa42eb4813902621f403f889ca747029c9d1432983960ca22eac6510ba9517619d8314a62f4c5c27e545789c6147aa2ac0d30595514e17e8de9061135fe6bf8e1e95fb16342c08afca8972644202544784ba0c4aa22d29d1d823c7aa21cfe90ba951060318552a87b3fa4165543381b20b2a67ac04919e9472e30481fd2395373e0198dcea7470dac01c4ce78c224e8a65dc4090a660dac2ab4c95997632546734cf3a60633660068760992b33cc6338c9508423362a18d39700f550be1bb840496bb16b45ae521ba4360b82a16cd7b1bfa133c18a53ab8c2e4eaaa14c23f2459509622883cea8370cec1ac541599ca39bc3635413a5b6175aa08cac515e2116c5685409a7fa1832983cc610b062b1a5dac4e5176909061208f51260e43ca650c2130d8d2c066508b00a80f0f641f28f8ca7fb0b5c9fe540385da18329ffc4930c193fa606c85ce9f0718447f4424184823e0a9fec2d9007148de91b807aa36b187c8da43b98c3e0ee29b1c06d26c54fe618486b0a7e7075c5bbc4e508b6147a5bacb7516ed10862d68420848309341208f64a7d73e548ae824722614f869498edd88ee0b643064ce1954e2a762c08a9c99a3199476e8cd109ea33829ecc2cf26954f0e30582fca76739242644dfb8c2e37ea9d7c33b06253e0e89093071f054eb603081368233045c08c860ca753036407181eaa743115422993d2a6f34de4890824b1f054e0e45c88f0a6ff14249bec15709454de612482531ec92d2e9d78fa696772d2c59d4401a3ae371420091dea6ef0e0c5aa536f86120c029a1c52d0b454cce1a686c2a65b0d3469b4cb98c6a18dc65c53258a0e4ada6f2cde508b9322e2788c8a990b1384642531d8246332a054c0a90a914bc6306905f8a6e417a1cbc39708514b561c8848ca58703e403e47f78c3e1fda2a6c76724160b9c17081230be615342464b5f8b6616ac5af529789c6184c56c8701097e150c9f0526d81f61182733c6751ccd1d363a686a4a4c719d43364e678b92174a6f2d3331bc932ae16a8e6726152c065808caa9533086454c46ed842e1bb2650c4e309ba328254cca99162d495633c9245860e18c2920c12926fd485e2718129103915361bd854ca42714b42d24b558c6e2d524b3c21512cd480e1c1845c925724ac92251ff8c7218dc66451cf8df614b48e747eb80ee1faa598d445166147963099410a2c318dc30a91e522c1479e02c8136a397154c0318222993718fc64d51b5a42a46d433051c387e210a28e0c61126f12f1e0eb8bc70c8946de2268b20a35711d430650df87e20dec21450d183ae49c284cc6390c6e31ea847c33527e9415e09491ff24652ed622d8bb4a0734a4c2a94ec180c63aee92083aa9cfb0bbc1934e798c6a18dc6794e6b889a1012723c1292465380e2e685d28eff14c42ab475f89e219ba210c46b07e60dfc22d847b08421d7c3bf4b95a4064852595cb2b0b6a16b459e4b2b98de16bc5954b13a88e2e545894deb88d6) (q (ReplayFast.packedGroup 6 0x156c94e837b090e48643d08881112e3ee48159027205a40a4809843d06c606cc1568406912f22041878896910302948198881202d225e81b901b1103057c40647a18f424e54456468d9052034c165825104a601a405380a1012e0074052802f0146088c4409101220e42ac8828fe721fa08fc17982ef087a0d8c1ee80e90ab641fc88183bd035a0ab4346488f905219443188307101a01fc25988449103034c00e802f0596088c3c8c24b04a6094487847478d524b74a5946f985aa45d22eac0dd014a028c16a83f90b9e17548f74137826e21d4259879287ff235c44085850966231212ac0a501460b541964229841a478a09bc2291e3e083489e85310aea1e4415c83ff045a02940518137112e22fc47982550df24d5491287470d8e0d5c46f83350f8504de89e85d1253a14c42ba855b01ba029c0508097006200b400e80a5014618c418382ef05d650c465a8483026e48647848ee31e063c347878efd1e2206bc156843d06c6101a3c8c3ff01b6028401680a501464a7478f85c923e21e4414e83530ca2192c43a863126d20c1c17580ed196a120c90c8f091e0a3b8c7818f971df91e4605080a50f21220e05080a51eee220c77482791ddd220e13d827d1e9d1e4e41488690b0a2112114c3ff04511e46198829c8e7302840528fc11f7a09e47e144c79f7a150c7e443ff90ea034c00e84c701210fe605280a307fd08a605280a304520fe41ffc34d0f850fe611483ff2a2a1e44a89855d0ac2196c050801d014a00bc05186b5047e089c7a58f611e623bac7ba81f304fa0fe47b38daf0e7218aa1fcc65b05e219a478d83f91ee11e4600e80a5005e028c49888d711de08fc44982271176085c3638f2f1e9a3d2c912830f04922ffa114c3ff01b608a43c8893f11ae0d4c477833b003a00bc11f8893044e3d9c1228f528f2308a41ff95150ac21e442bf80db005e0d4c11f889b1102220c7b3479181b600bc49c88d506a623ac19d823f1ecd08a61ff9515003a029401780a305aa0cb411487910ac21e4c451888f047e3d2a3c9d5150ac20074017822907fe15fc017823f10fe21f410c8f4a8f23007401780a501460b54196822901a624c445d88a5043208fc44982cb0a07431c7a544c181ba173a1fcc0a31e6206b40538f6d06c610f4018801d09a2140c3c9879125ba35bc1dd83f907a20f5420683ad1ed10ffe45783ff027a414c2ba84c105de04ec7c388af126a251449088970b1624145df892f09ea3e4a1ffc3ff115f3e1ca8a80dd01b600c400e8513115e129425683af1f4224121ffc4c1014e029405183ff1e663df478e8f7f09a223421ffc3ff0982230c05382f11f1d230e260951511862346178813b1241230e1b1843d0ab6028c1e1875d24d20bec8c68f3109a23dc21ffd51507fe3caa3b2c48b075d0ffe0538f2706c6028c78b844309a2156c3b283ff07f2103446195108ecb110c7d587649187029c79380a11dca00c400e840d082a3c8c1d684bd076113067c384c12a31101e03780ef080d22be06e80db095e144a260c13b014602943e180db01a600740178307044e3bcc470888311aa220440a88ad1186162c10b88c5098223440f581d71e71220e00e802f044e0294051833b11d622bc790888291c300740178227014a028c49c88e111362304790c2172a2d3bce00e802f044e20a40528f7b01423bcc7a9827d01b600b400e8245049e3d9c7c282f31cb23c847a08dad02623c22a8cc0a3014a1f0c46f8935003a00bc44b88bf044e085c7a995179e5e0c3c7a64f879f0e1b0a7cbc1af0d553e1ea8b86b51282029c0528f791f1e17242d08f9681db02840768eef01f63bda076c0ed01de3e1aa8bc5c905de15da7bbceed1e9a09fc7bb5515803a00bc1138f57106e219410b8828aa2724d42bf8896aa2324441f98920977f00c400e9247177e0fbaa87c6570ca20e6421885591e1749ec2ed4e4589da0e847858e44aa1b28442718a0caa17190ca70c58929c1542650784df141909a631e8268990b283c26e8a10841308246428cc0a7630e9c9d85507853e040405d4b4f9a6a2d3c76a54fd87c60f941ee8eb129fa3af25a7c3db1d852c362d880a8828704340a14aeb884a3722551caa3175e085458644bb89762bac5a75505842e2722a81c21713a154062f982e0a9ff186c7944d779aee52caa74c5b329d153f603194f4a9f710941d854f981ea3652a7bc1fb24e12d562d58b54a9eb186c30e87d0a9e729740948a02a9e3186451f54ef8946129c96d5383842e4e0aa76c63b23514cee091933aa9d741c4137527f8b7249faa74c21901512b2e0108acaa9cf0bbca72c4950aed538e2e483c90ae1538610b80a8a903520401c512388aa3b5a87cc5110cdd0ca60e2832891fb43e447e8f5ca1f343e41238243221143e687c824d22452efe1d884b9075918be317830896232c445b5825d177d077e28c81dea9bf0a8c3bd4dc183f237027d3c4f51f4d537630b8a02a66b50c41b5807aa3471584a61519f888a4cd28cec04306c210548d1914181d2021289fc1a901f21aea89cd139227e46742b191a4a273467c89c855d2281467e2b0855f233d2a5e57b8aa904322a5a5ddc213042a2eeaa6dc253011153660208082a9af48c411f54d5a0e209caa69d06707b64182946c2a7251953461b1843d0779533e01e8082a99b404c0af8efc965f) (ReplayFast.packedGroup 6 0x7c3f381591a621ec428c87750ff31b9c79247e7a546226a307c61b25e6183c02088a28c1f03d430d92f3003e187430782770ff2230c34c869b0d461bfc35386eb0e76230476d8e131c761f9c1288d6d051202ec736840d03e61184233821d019e10d440892c904c9230e04188bd02c2385a460c439006a007c30d861d0f62118420680bb0762352420f8e08917b1864041808502b209445bc47f981ea36646c08d7d1b2e09443fc48af804e00b42ff864d0bfa47640e481c50241130e2ff85fd098606ec0dc8120915b4dcc23044c383c6130c0f448a3807e3602446c2c907a2222c451888d1daa3ac475e83dd045234b2452c61b0caa187414f88971685224e85b906f053d22364528025111a228c44583d10ca6186c32a864d0c3a0b242e98d2d1d6253f41d4888f053e224c21648a591163b52451c88b11460f8c76a48a391162234696489b8c320c2468d4897806e008c8ee48959b520512446c3d111160d94749488b87a2222c1ef83e11a6a0d9474d488b87a2222c966888d111e3adc1f28d22911f0174a7a488d969e0f641f28d26911719342e983d10ca6186c2ff86550c3a0b2444683a9111610b414f933706d6113c6b1888f075d224e2ff865500ee114ca7a80e5111f008413a8329005522361e88eb707ca348c1b28e869117194c30d861d0752018c216836b075d22267489009002a0eea443c883221644c41218f949107220c12582451ea1220e87982511ec90cb619681c3064d22064ae8a59025227fa43fd37927d521f69df8a0490df472c1124865848a092c7af47918f22251a424c813105f42f41258f38902709441228f3a9023138c4e247919392075c4df45bf823a48ea281c8fd0b7e1e4428147d5847e0c122eaca9b15162ada2dfc8fd049e09441228f628b4716c459144cd82be03c401e84cd1a5202aa266c6a925821b521cbc3db07a63e8a1b2c10503120252174c1050453015c048402581a6168c11482770596009417485d511ad0ba6114881104ee04ce00e802f05d1009611482771022168c00e802f004a0ba4477402581a608a413b82cb004a20442d188570c220d942c682c1072e1334481893b01da399c0998943067653b2266c639014e02942d7825d0c8a452438983f311da513420343658616036c05380a50146225444985af04ba399c44d83530676453c85884cd09a21a5a114c82904520d9412a883c86cb0074017822306c908a6012858d0b462044114886f0b5a204c203c90101da2432114c81110ae00942c683970b4618e4308840712763c7c11488bc880f168c2df8e6711de009442b858d072e168c40886390c22029c052802f014608fc452890101da22ec48691e3080e0fcc122911f061e42ba2dfc30b10ae00942c683970b46204431c861101b60d4c2df893f1e3e08348f188c08b7f215c012858d072e18e430887e925fe1e1438087fb0b46204430f85bf105e210401287d502b2215c2c68397032218e430887010ff61d0c0538097067653b4a0d922904920afc67d84d12116459c1799134905f20bc42488ef11ca52644744849814e028c19d8e510cc2168485a482f9bc6377c417833b1ca2168433045a3804a160c408889510ae160444380ed11120fcc2d6852f072e18e430887e90e7e168ca2485b9113619d42e9481589c221221cbc3971029211630891a8905f239c47793e911c9204e42293e910911f5641b87d510260e5e0538857105e13841cb8848905f214427384e31092491c42f48139026211240ac4e109ba23dc92388fe902700942c688288fab1f540128811085e215c43788490c7216b43088ad927c6083478f886890230094432858910511f560129219240e2142217c4ed074210ba3d0c8cd118e0fcc46e47398e72242426e89068e731384272891887ff0b3c82b4365804a21f42c4858311463c7c45242e984463c7a099d23d11522a32076c0a701420e64215402590ea0094018802d003a00bc07684b325bd03b625b84a902761e8400e802d0266486443f888101a6023c06d81e9004a03b416582550932125495b835305d20d941ff46ab855a3a421ffc0a7014640dc81e902328fa40ea1b2c0db06a6034c0f480a3288a0d94813884107fe0cec40a4365912e20f2174c0a70142028c7878efd1dfe3b8c77d8f131e1210fc075806b0222359a076c7a1003a00b4099921910fe2204069808f06ca0094050802f01461ce411384990922125465a82cd05d20bac4088dbd0faa3bf478280ed1e121aac77147d58496094c8244739803a034c04780a1014a0a6c41788130faa1ce243fc0db01a607a40529033101a21040eb885e905f0294050829b110620ba408c87f1022222c82b888c91030f2401247d584fa09ec82147a1895e21d23c9c61325911a3601e859522821d4435144078c76185c05080a529da478c15c820d05350ffe03c83ff02ba058483643ffa99a408a09bc3dd0fa9009609b802501b60284016801d014a00bc43a88290496094444786f90d1a494433c8e61053e18c411383071cb204c420392fb07fe1e843c99219208e40c4187880d209a057c17890148f2720a4447868d24a219e43188307004a036c72c801d04a2398401780a501420a7c113840725f612f43c947a18146429481281611019101e00e802d0262136c37c8025014e028404b802f014608fc17582f305de))) (q (ReplayFast.packedGroup 6 0x5362131c61d029202ac8f38dff11160584307802882d302ac01481490c3218746ff80f102d2479c445816109920f4474994d904c61a8c95a873b0fb61ec474b47db892e04fc6d8426380821dbc34c80f10c32187426483d101061ec40af8e97092e36c20b4c02904c605a2396c2af013a09dc37f876104ca068c0d585a102f63a5c2268e8e8d5f186c30e94d91b2a0f441d48e8682d305646ff80f1005202ac1448e5f03e60104164827701021a6c35186eb0e760874357840d02d23a1c2338e8f1d2610d423083d107b6223c74546af9b923a1c0b4c5431d3503464468086815700a4020888d01a203d405580830d324ad43968d5911a205a469e818702ea352409f8d4282d3186446881690fb6350c3578d488e5b223405588c08d5f069c0a240ab81a203d444680290082186413b81590612234405586a90d3a0214131c2511d35034630c88e5111a09dc3968d688053223445280f504c6231414388970c36471406886af11a2056446680291abe3654351873b08c210cc21c84371ada4d3c76b40298d5e19342e98263118a186c031822703f2354445286530c3a0a1c44b83b1085a00a4468815901ea471406882c9089e35c44c4817b1db2092c6a181a31c9e356a466c61b0c3a1034466806307612336206815901ea357c2078d951aca1a6446688cf889e1012466d2991aea100c21d8d131ac11abe4528263118a0a1c44b861b238a03440a482c904ee239c357841f0e4a056439647258c322332357c0f50c321874392868b02b21abc1848ea5119d239e07a861b0c32187403183b1081a1c9434581590d5e0c249d688cf91161cec0ae84611b6210cc4c448a584c6231414388970c36187413b88e7119e229403183d1076210346b480e90e49233e44682631ad2239c13b80e9119e1c92473c61911cb05641848e92919f098c4678d6891a318641848d58919f103413188c5050e225c2048ec9082a3ac2466c3091d0d23161318d4d111a22f40ac88c184ee1cb245ec61916f1098e14988c1119e098c1e883e1111e38b2131c8cf00ee230413182930512388404e80a101a201a40a4861d11aa360401f88cd004202dc02e8e2d118a114c89193431c7e374471d8e1d117a068c21c82ab24ad23167108e43080610ec71983611189233614982c9017638fc46780771182098c14980a101a2052432688cd0ba610e48918e3a919f2304131829300f205241648e2f07b638fc46783ef0c3653c451c85891381233e1ed8437052601746e488cd8c3a103423081390ee6360434e803f11790fee1fd846088cf017430d861d08cd231620788e10b420fee3b88d6f07f5230e015845691830a4c71b4263852603d471b40d181a203c40748df124f63522068c88d01a2052430d861d04ee098c71b8eb11c1e49ec1438063118a35a444b92b90e49098e068814904ee098c46188c11c1223346af48c1850e225c329861b0c32187413b80630762103421688cf1a92230439248cf8c36018c30e8287112e0ec4206814904ee23148b187251a7a00fc04186a30e761ec48ef8d6c91873534467872c8fa7018409c426381a2186c30e82931c5a0174131846786d653ea131c0d1052638b402e8df1119e052430e8e3304c6020c01f81391b01098e21a86990d464a6439d87b108c238ec20684950fa638bc71e8e3f0ab6158411f8e1c81a309dc02188c311a20a4c71b83e1119e020c34e86a30ee603444708e3281a30a4c46780830d32034471b82891c42052430e873b0f6238ec2268b21081a02dc23384610272379c28a843b1b02374c72182631e6a0c3c71448cf8c32233a46ac0590271234613b88c300860dec0a48653086223446b48d4d07c20a1c462889701061a8c39d87b11ada235422a88e1080a3592470c40f263123566ba843b1cd611842078d6491a3052413b888d008618644668e371b0e1aa434e8083119f05645bc48cd8e5a231630e815902c23a9444548c3808618646f88e0f24f60f846a48d870d521a7404188c182b20c246ff48af8cba30ea3e9c61b0c3a008446744c38566092c75c417b8c3619541648ed11ac602848e441498c3205240bd8181061105ee261817b01ea3a4a0bdc149022636c4261861b25e6389c0bd8dff02be042c3e988c082f705ec30e8134829b056409a4149829a18640a483090c364bcc713888b0c1f186c30e92bb129605ae10b8946829b130c30c81490612222c164815d02c236c40ed8dfe8293130c30d92f3021617fc2fe8159029a068c0a48121037205ac6c08da31be200fc98180f123d21a7c44688c282d7130c0208033029a17fc2fe81490242070c30c84c303720c140e281a302b2042c329864d0c3a228c293860f27660f440b5808315ae370a307d3430ba505ae0a685ff0bfa052409084c30372071432682c907a24f2c307414d829a17f4013802d1da2193416488af02d6174a460c88d29b1228e07a80f11c1e061c749488b8c320c246c644c38592007c3f384c3003e204625a8090898734b430e861b1116007c01a83af10220b243f3817b0985222e40882c9003e1f9c0a58d0100d6186c9798d0d02b2042c013802d0066193413b8d23009e34d42e98543224634c40da93030d8a1a9c3758d8719f20a2468a809d03e61a0410e835f048a349c9a18d109023222c1648811003e1f9c0c08d1a90230b244578d0901f2) (q (ReplayFast.packedGroup 6 0x6f472c4711803e3a022c7c35f118a10dc1dd8543009e0d7c3ab8707296e3fbc7e6840d0b1d1646128824f1dc623447e1458fa6a21a8c3ae8711118a2354771858f11a2113c7e188a50b21235607a8084914b15847df807526a21a8c96e8025086e01bc07d8da1114a3b8c08180e5034606f497082a71f8d17062e083bc91a318cc7e48185011a3ef4027858f00e20094891835f118a10dc0378e59037206ec7dc8fb7013604441dd87570e0e1a04a5b81f31f9a52ec7e0458f8c663f241af8185118a3f54162855d1cf63f0c3ae808d0e22131c2c7862506123f12466c0fb08c923161ed83d31dc623063198fc8914b027c7e682c51faa113c59048a385e63f1244bc4450781224e2ae8fc9098e0f5473d85c18b821642384c2af0e11223e1778fc4911b02749b0488b84923f4a408c2c51fa51c6638c87728fcf06247e247dd81f60acc12383db233d1f6e0df8fd08eab03dc0d5826c8e7f00947e945938b263f0497386f70ea617142d0872da3ea3f322c9c451039601c46b181031f76069c2c946b988763f3a136c55f049209b404e809b001e3f047dc88f5064609dc935426d854a01b435c806724b207bc0fb8fbd04ee3f041368e7504e60c7c67744c38abe130c001800f1ab91a5e04f84351d71164e2508fb6858b0aa407d843700de0f643968593255a094c124824f1dc63f147df8fbd0e820bbc7dd8fc703520b1473d835d00220d8c496807d1f9a14642068e6b1fa10b163968593255a093c7de82531dc63f143a08fbb04923efc1778fc7035203ec15482c504ee10dc03792dd25c2027480f8fc08b27164c1298249049e3b8c7e28fbf1f7a1d041778fbb06aa3f1a2c9c72d0aba0f6415480fb086e01bc69d8d3f05861a5c1de875d25ba1c4438a87730b22164c6c785c712fa49b423284e5191e1fa43fd873f1be64b8419f84f924511a5e15480fb0e5a0b0c2ae83d9086e01bc00883c10eba4b7438887150ee64b842c985c712fa49b4232833f09f2139434b472d8aba0f6421b871b0e334b741e046eb886e3f3a0b8c09502e23f120b6c63702d91986330861f19a11abe23794ee8d57304c19d8be68c1f1244306432d896a0c22131c3310659076e43e89a082fb4ff417f417b9292277c09489d482ef19d487c416d8c7218ec5f941699d6a416a0a4c14920c610547e74149883e103c7e6405181ee1c62014c02900a2052444d8d09030e00a468d814982d2052402886530c3618746ff8d8d02da389c0c286330d9223443928e9b1d2610c42a1841f18d626740948b9082db17fc0468055043a05b4180414980a2052430e82c902fa53140bb8dfe81a34b0409f4051839e00a413b80d100ea076c028889b1a5a34040ac80f9034e098c0c58cfd05de36b4086813f1a3e33e4362828905264ba468a8d0d03e605bc3158433087234140bd81c51a61119e25a83ce84c717fc0ed802900a2226c0c082ff01a2052432a8467112608f4131805f1b49098e0688655112608f403a864d0d550146068826302d2076c03a80290bfe195432682c905fe183c0108051047e1aae14f85d30b9609d41a5817a8c1f20443f3426380aa08720edc02903b6098a2fdc3c728f1119e30e88d4843b186c3aa40d18052034468881691c950346068821d0052098e0a9889a843b03440edc1cf0ca619340b9849702d21b2463a87251d2e149c6ac8e930862107c28c8a4682d318640ed40d182d200a430c827701a20c2410e8d0119f236b40c08cfc843b186406881db83120c220b4c5ff02d20c042ff85fb05260a24105864d060a174c014829303b61864184815900ee0a240a4845302f6070c10e8d011a2a34d468282450fb9087603b80a10ca6014496683e900720dc42148d9283b734341f592cc82d32234149828900521864068830902b205a40ed8245031234320edc1891a0234546968d27034e0aac07c8437234505a669a8e711b963b547618d2b013a0aac0d380f9086e02ac6cc40d18bfe0c02055c10d1d2100a606880f102d2186410e82f105de0c240ac80ab051200a40a4888d29b21a6495a92a503b6354c06582430db605146d541db8c3a369c09f88d51b0903460b48619043a0bbc0ed830902b202ac1448029008237e46fa82430db64a9434c80d0843b076c30c816906120564014804102ea060410e8e051afa367c0d9810d260647a434f888d1c2e0944043421d84c605a430c830902ea183c6da82ad035203c401481f3013a17fc182807502b202ac0208277111a372ca6c82510d321a6c0bc86ff0dd610cc315821d02f6366c2a181c51b72371c233843f1b7d183e07880290c3205a41848159034e223497a94d884c718640b4830902ea06040ed815901560a2401480411b5636246fc813f01e247a434f888d0105076e30c8169030e0c220b7c09d0d5505a6055802902921874164816911aa05bc44581db1b62079c0ae8e9301ea098a0b7c16902de18740a480ab02d223541448e5f00520b246c68db103e602740ac806904ee3a4c451826303d24e240d181bf037a377474b8e8308720ab4987862a84c714542918e970872098c34c876f26da1aba131ce97036a4ad480341698156052430e816911aa36320b4c26300f2048c0c5807302d2194c131815901560a2401480690c9a397c6ff81f301e23a4c29381c902f610cc22a84511d3e3a2c39683db0d32) (ReplayFast.packedGroup 6 0x3b8c7dc8fc701ea1ea21dfc15901290d2615880df9f8e0d2406f927301110d260de81c71f76057c7db434784960acc26140f381ee03cc101cfbb03063b8a06fc1a3038e070c3f38fb68183228c06f83491faa030406b8fd3068e3f2c2ae85c104050d1e1a488e5047e0c342b68fc31f8a3f5415481831f7603040d18d411a7a0bbc1758fc70c1a0d543d787170e6e0d1c32e849b1fa1080e7e981831f760d247ea8fb704060c347e180f70d4208e64478fc684070d247ea80c101ae00840fc92a30312163c7e740df86923f547db8ee30472037c10143499f6e030406b8349047e0efc9a1855b1f961704771815f1f7606e40df81bd1f723a547e88fc70c5652ba2e0cfd302b24a8c04a805500ae0f447e484c706be3f3c21b85c08693035c01083491dc61eec7dd87b50fb51eee06f8fb68f6b07e47de804104023f0404e80c103463eec0de8fc7055a3f4c7e783e501ea10e40bc462b8d8a1b3497493510f6a07bc0fc82011f7a3f04315827704f2483c7e147b5847e4d0c2ad8fcb1fa6110c1ee83c084073eec0de8fc7037e3f440dc8fb90182080c11f83bf0ab63f5436a86cb0e2a1eea101cfbb037a3f1c0dc8fb90182080c10087b51f81037e77180c101e2057c3e48fd5077e07e47de804101021a6495a80df0346224a3f3ce9526051f26771815f01e2068c35c87c9000600140208e911f7a0aa415780df1f8626747e047c982be030407881a30f9202040068ad68f9308e403480c1034603c43e492b11f720ad40e18fc68f6b0cbc18789bc8183240c3f38ee3018208e40af807f1faa3eec44c81b9037e07e48378e951fa24d0c2ad8fcb295e110c3da4893a606070c74a47e78fce035c11e813d1fa60c347e1824f1f8a3ef402a88928fcf035c11f802106931f9c95140c19fa63b8c6a08d3d151a09441298fd11f7a3f147e182f305de0bac7db8fc701823eec0dc920f1f723a5414386d51f821b14365830f2542050494083491f9a4f747ea43bf847e3f4c9a18fcb0ab6068c06b83bf12023b8c1ee8a8d1fa2110c4518fb711820f02546c1c9039606fc7db80c11f7524067e992a318ea01543bf84c712d50efe0a78fb71fa608fc2ad81a3028a1b348f493510d3e1f9c77183dd010e00241df48999f7a09447e947b58d9a4d441e042399fa63f1435c82391f7e1ed448042398abe092c15981a304723edc0dd8fbb01e2130c1ee87bf89323f2a11cc2b302be3eec0df81bd1fa23f1c11c86f70ea61eea3dac15f1f7601ac3da80f51f9d1ed60de8fc7056a06fc7e8865d088e06e47dc809b03461dec35d937b0ea6171c2ad90b71b5e3f02350c1a3056a11148048e77013a0d0e0088fc10786156c85b40df9fa6030677180f101823f5406f82511f7a41bc54d855b1f960f745468fd1038a3ee43df86cd23d24d4434f808300121e5c7e740df9dc603c40d180df1f7a0104498808081bf03047ea8ee301e22a6c7e583dd151a02247e88699038a4ad43df8fb881833b8c07883431f7207147e884470182068c06f80db00d2350469e86a104a23ef47e281f9151a41bc1758fcb0ada183408f89051f924e648468cd90d311a867e38fd10cba111c2dc80f103461a8438a87bb0ab619c483788990f6a3ef254dc56f20dd2a3607884430f323f3a1a1c0c11dc61ae4088809b03460d0a060c0e301ae037c77180c1055e0ad41548fc11f8e3f0c94f81c703863eec7db8fb902be26747de804104a21f224cec34b1da525f603b802501c923fe159824b0866114422585c71fa23f3c7e683e501ea1a5c27c84648e8303d40bc416f80f201bc21b80f502de1a6434e9299254a23fc0ba8fb7046e3efc17790b71f8e1d047e0423787ba092c2b0823682df0f6c07a815929b60224a6c8fc304963ef47df81f905e605bc7db48ff886e3b8c2ad931e82df03d41ec802500ea056421b82ef05d608fc7e3855b036636747e4816f1f7a536434c9299256a1e5c468c015260505be0d98d411a7a2414031822302160a1c0b78fc08e8306cc484430d9f6e060c7dd8939020a08fc2ad8741254602440ac83d1061a4e6c1f58fc91f9e3f2c1af8437077a23063ad91e90289224e0c492a28e833f4c011803b00aa015c2638fc503123f247e98fcf07be041404a83eb1f9610dc1af88ff0eae1c1c1c4840d081205222c8c1071311163e0c182c51f8604142c7805704524e6c951458f9f920d7c44941838b1e3f140c18fcb1fa61d047de85911f9d060e0818fc503060fac04a47f19f7e23047e18fd30492163e7e98103030a02543f88fcf07d63ef42c78fca91833f4c0818185012a3f3c1f588d11f95163e2c788c092870dcc1e7423b87a20f8c1e783691f91004e0d9806b0de64b8495e9309002608ea379c00d001e1bca49fc23b24f21ef249dc4951fa124e60d381a9126b3edc17d8fc6926349cc9c0492f88723732496c7730ede4b04679491980e204140724909813a0ab497049079f8a0bcc7df490586de3a32481cfc512030bcc7db48ff877a156c2b08fbf047e008495148fd81f60f4c3b988e091eb0d947e248ef87a63f2402b83d10fce493a475c3bd11d315847e948e7840207e414d8fcf086e01bc7e988d11f7608040fc829b005e041497e8fcf004202441e88fc1013a01d414f8651066247647018fd106a61ec47e3873b055a44fa472cd3d1a820814101860e914b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5547db80c7133a069c7dd81830fe108e60618fcb02a23efc2b1873d02aa3edc063888b133a069c7dd81831dc61f747e7415182aa3edc063810b0e7a05447ea8a8d257a06cc11c41519f9e030c7e581551f6e042c1868ee307b605442ad83c10eb647a49678238861b030c7e5815500663f4c18682c51f850d0e3798fbf068605547db81b512023ee4063810b0e7a4af404e8fc106464e3a1a1cfc701863f2c08581551f6e52bc366935125821bcc7df81b500d6031c39e92bd12120d0a379c0c31f9624c47ea856302aa3edc0da80c702161cf437992bc92632a344984ab79cb23eea546c035013e2a347e649318e7a05547db81b51261130e261924e953723a44ce4a8d889e4e5a4cecddb29820f0a498c10b018e4af2480c0c31f961bac0aa873d1f6e06b404d806b018e1dec8f487bc91ff1254477cfcf08723f4239fc3231f81051e0af8fba818705547db80c70216030c219845108963f447e68fcf036a027c10192bc81873f3c49d8203006a030c1e7855b08ee05547db80c70216350469e81b508724af404d86f31f723efc08e86de8187051c8f4869f07d63b8c0618fbf0e7e3f0c1f388c191263f2239fc03311821cfa061c3eb1dc6051c8f4869f0d9649a41e880c70e5a23bc7e180c30e7d23be1e880c7046223ae47580848e5b091c39688eb800e08ca0a3c1551f6e051c472c1b51275051e0aa8fb70216051a39fc1551f6e031c0858027005a004c072891901ce041c7e78ee31f76057c0d393031d2247a4001869f0e7d230635c93431fa9226677188939b423f4a3f8c8c5233e3b8a3f7c7a71fa51f9e7e382f11f891f6e24b8fd08f4f004c124824b1f862464771473d84063f3a36fc56d0c190546019823e818f031c0a88fd5056a08e227fc14723d652ca18ec3db11de3b8a16dc7a71f6d0546063803302a209d47e082ad047105460168027018e00d400f80331a8234f416d8477047e032e2b5860c81934bb480f832e818f009c016803300263efc15282ab1f863f040638ed104dd031e7df82b11f8e004c065835305663f542278fcd08a63f2c1b184551fa2009c7e782ab1f820a947e182b11f8e033c06480c7021600d400f802d06160b6c191831d1f724a0436c92dd22763ef40f8868500823b8c47788ea81970acc7ea844f1f9a114c7e5836308aa3f447e782ab1f820a947e182b11f8e033c06580c9018e042c019865b04de09d4143830b06463ef47dc81f109a24a0436c86df0d0a1cf402084ff1dc614640a847c9836e0bc47e347bb835624ba3dac55f0566092c11a86f70e761d4c47f47978b423f0239bc1b302be1cdc49882030e7f071c0414737836601ac10180030012001402093031f7a1b34960906f26a2156c3cb8fcb0ade3f5421d82b525c11cb612394a88d433f2c350855d1fa51a867e5835f086e0f44315c3bd0b1f4b743b987b0877f029c1df449b82b207aa1dfc44d002624641f7434988a60d1e009873f1231068e15280f703e208d493484951fa210e496b809f0e5905c680483ba8183004c154806792323f0a009c1a3068e3b8c03383d11f9e035c0098159011e015c7e483df1fa5004e1a38ee300ce0f4406b801302e23eda009cfcf08720d1c77181831f76019c1e88203077e3f2c0608fbf0692070c7e382b10026156c7318fcd013e39da1a4c3471dc6019c1e880c11f7e0d2415288f51f850d267dc8fcf0872080c943434780ce3f3c0e3c3e51fa5019e7e780670872068e7e883bf01bf12547e540679f9e080c0d180df068e3eec1a48ee309363f1c0e381c303963edc74a8fd100ce4c0c36681c18e761ec2033c1c11f9e080c1df8fcb01823efc0d180d702b2532c1f58ec506ca3ef40338fc289373f3c10180df03820d1c7dd80c11f7e01b40d182b100263edc0e4892f1fa1004e0608fbf1f9e080c158801283833f3c10180c11f7e026c0638fb90382070c7db80131f8d0d261a38fbb1f9e080c1a4809b000600347dc81c103863edc7e3815f231e362a1a4cfcf0406037c0608fbf03463f4c12583491d710d1e7e7820301be03047df81a30fe206e40de8ee31f723f1c04d82b11d7208c61258fd2840703d407c820282a3060c7dd40df8ab60efc7e580df1dc60fac0c18fbb077e3f2c7e780c11f7e038c06b83cf1cc6008c1b48fcd0856023c04f8eb502b205447db8f371f8e070c0e58fb91fa2134461940df8ab60efc7e58fcf01823efc03681a301c6037c1a383cf1cc60da47e6809f1d6a01f206fc0c11f7e0ac411880de868f156c1df8fcb01823efc0d180e307ce3f4c7e4824b068e010c7ea817901363ee40e181770b9d0efe0608fbf077e3edc0e38fc70562068c0e08fb901363f3c0dd8fbb01f207247e8806d09363b8c1ed892e89370efc7db858f02e6126a2e0c3d31a25163e7e783bf1f6e07047dc809b034603047df806d03763eec07c81c71f8e0ac40e48fd107a224ba261c3d107da3f4c3f78fc88937035c04a43bf9f9e126c7dd80f9086e03047df806d0346035c3cc8ee309863f1c0e18fb90136163c2e0928725c24b741e083d1077d17062c78fcf09363eec2618fc703963f4428c843701f203047df82a51f8617041e8938b078117067e7849b1f7610dc07c879911ea3b8a2c7c0c111d23efa261cfcf09363eec21b80f901823efc15888e90025126e7e7843701823efc3f881b9037a) (ReplayFast.packedGroup 6 0xf8c1018fcb1b3a05641a18ab684073f247e38fd508a2112c1e38fd10ce210ac0a488ae830703047ea80250026060c7df822901c9060e0c180c1004a004c97e83cd1f963a147e780671dc60f7401280271a8234f410182351f7a07e44828fc90de6010c9a886a311a9060e01280671dc6060c7df830d20de3ef439e823509863f2a11ac0671dc60f7402084331b6d060e0608fd500ce3b8c00982b30452358c7e0873d25ce4a9434c82351f9611140c1423580ce3b8c11d80671dc602140218fc906d20f9c1e742298566019c77184330e7a060c7e5845108963f3c7e88fcd07ca1a5c3da81b1036e07dc7dc8fc71f820c8c76981f11f79060e1ee867e8183009400980c101c903360338ee3049609447df906f1f79030600980251f9e019c771844f1f9a114c7e58e3d26a21a8c3ae926908aa3f4421983e5040603047df80cd1146020c7db8159028f39640a340cd80ce3b8c0138d411a7a001402180411f923ef40fc890505f20b6a060c067046e3b8a033c01300e23f4c01280671faa033406085cb01c90306066855b01823f2c0338fd51fa6009403880271a8234f40828fc31f9e10dc1ec82291f7e060c1278fbd1f8a01540fc82eb0072032c482835d06ee3f241de8fcd25ba23f20c1c0cd1fa604147e18fcf01823f2c1ec84370ab6060c7db87150469060e7e981051f863f3c0608fcb07b210dc066855b030608d638c88cc830703340338fd51f9e04147e180e70ab603047e58fd303063eec28a85191fa208d41538f351f8d08d60d383d9086e01bc11a92990ec200441de4235834e0f6421b8717058e075c80483c0845303047e58fd31f9e0f6421b81051f86039c06c80cd0ab600940c18fbb0f4e0a9411a8796819b03047e58fd3004a060c7dd80cd1f7e158411480d901ce04143d38fc31f9e1e5c152843707b208d638a8821298508a60608fcb1fa603347df856100ce3f5401281831f7601c400982291f861cdc7e780e51f9a10dc1ec845506c618ac7e842299f7e03047e9802500e2004c12480e5063a3f3a0d1c057254503360608fcb1fa600940c18fbb00e2004c85b823f20de24e47e080211f7a0334072809107a2239c0c18fbb00ce3f547e784551fa2080c04e80c11f9601bc49782a328663f0a066c09d01823f2c0378fd301ce04147e18fcf054609e4127843724b1030606080cd09863efa066cfd300ce3f541a48fc303463ef412780cd0ee64c2415281f10465068e0608fd300ce3f541a48fc31f9e03cc0c18fbb00aa41bc7df806d054a092406687770e3a1fb47db81a707d6398c9278fcd02b210d449640cd81823f4c0338fd506923f0c7e780f308a603341f583ce81833f4c0338fd506923f0c7e780f3004a01c4013855b0ade3efc152824901821c6c38f93090e7608d40f781f11f7a015401c80cd86d20dc47e48fcd07be2382060c0c11f82019c7ea83491f863f4c2b78fbf04920a942ad8fcf01e6060c7dd87ed05863edc13b80cd03463ef2066c055262503060338fd506923f0c7e9856f1f7e0924152855b01e6060c7dd92e726121c6c3f68fb7034e23fc44640679fa6019c2ae8fcb0abe3efc2ad84c280cf3f3c0338fcb1fa60b147e188f500ce3f2c7e982c51f860f6410181831f760fb47e486f30d424b747e88773077e23847e640679fa6019c06c844b1f9e3f3497c8fc301820f1c33182291f9210ac75a877f098e0f7c61a40c18b72019c7e781831f7611447e8851916a229ba033cfd3004a01c40138067068e3f0c124824f1f7e3ef402a81f900720da41ba943880cf3f4c012801300ce3efc97c8fc3020a4bf2033cfd3004a03040c18fbb019a3f440d580671f8e09b47e180f30fe21eba136c0cd1fa2019c7e3865d088e3f4c01280c100e2004c0828d631f824b9c37b87530b8d019e2238fd3004a060c7dd80130eaa019a066cfd3004a03040c18fbb04da03340d485931f8d09b67e980250182060c7dd83471f8603cc3f887af1f8e1ae413647f180da3f4c0128071004e1c6c38b93091baa08d49758fcd03de3ef41b8805500710d161a2923a8fdb060c7dd87af0fcd1e5e152843707b21584466877325ba4c246814737889e246238ac1831f7614643ed46f3886e0f4c3f6431d9f963efc152806f040610cc4088fd5089e11547e68fd1013e0d8c18e929503563eec0c18ee329661d749a892690d4623aa366c1ab1f7517167e180f308a6112c7ea8fcd047e07e41008fbd1f82093c7554563836a06dc49a44c39a8234f424894d6861b004c18692fc868b0c2c1a2434382be240a186c1071f7608e67e781519f8a0bcc1778fb70e6e3f1a063c4932805030e94c94b2804f030c7e586eb1f9e009c0638fba804f030c7e581511f7e2314016802704723f541a18fd122463f0c18681831dc623a48c9430d84723f540a88fbf06863f44013802d018e3eec0c191231dc6091c7e140c784723f54546873d02a23efc0618fcb02aa3edc03580c70216007c0d387991d224b84771815925ba130a11cc3431fa21cf40618fcb02aa3edc063810b003e00b400982391f863f3c1868fbb034e1e647718919020a11349518fcd02b2027c748430d861a0d0c7e8802704723f0c7e781511f7e031c0618fcb0ac600b40c18ed7118a3b8c22694331f5a090c7e6875d1f7a1c5414387970b890c367e780c31f9605447df85630e7a)) (q (ReplayFast.packedGroup 6 0x430488c8519222d093e12782530486432428c914484a73d2428c8fb2849f4c148a1414f829e0b549eb424987461b9211dc5eb237d08e63278430846f050411b86211cce32fa0a0c23702821f1a11bc1410c3e2d446624229a49a152a101c537079615c20a0c61f0282331430f8bad0b72188466985cb19ae080c78f929d00c60834298861b124e248c2f485e515d208a42568c4d0b1a0b843938769046a4beca0793fd046e00e410f8b4d0b5e169412e8bf70c7e183a11bc15517420c149258310846b0bac11e82ef266a08da114c61f15d208a42c684ad189908a630f862119a6335c1018f1f253a018c298861b124e248c74e8229047a15bc11a82379742241211ac60b05aa0b6417a937f17ee09d491d8231a2d2453418790b28453187c493862119a6248c97d940f27fa0802101c61f175a333430f8ae90b5617a42c482171255080624c8300838f0a6c15086570662494c216416f886210b40a8c36b272d051e2f18cd4828318842e48a64821314449be40f3806a342a06fc12913f5035652980cf825227e2066d35b130900260048ff91fd609e47fb40c580ea0332061c3352369021604685da8103330c64f8ca880ef182417e4067887206dc3b0402782b204d4442400f822a066a006c0531a950026004914b04fa4422004c27f04f643fa003c0f91a8d0016002800f1f7d00160048fb700ce3b8c0068fbb02be001407380271f7a4d9c351873b000e0ac47e382b31faa3f3c0678fd307ca1ec42328fd10a2a3cd2013c007054a3f0c1558fc100270a1c145400f801a3eec03382391dc5003600281071f86001c1538fc7054a223c7df4007800e3f3c3758fcb087224ea003c0071f7e223c0064007800e3ef40f880771a9e001c7de80671dc6010403b80091f6e00140738081010a057c7dd81c71d59001e03b80091f6e001406a80671dc6009c009815f1f763ab4007869903063f2400386f724d24d44061809d013e3f04a7b8fcc8187019c771800500123edc0af8fbb1d5a039c96b8fd1092a3f2c1ed89b50181001e03b800500123edc0338ee30026057c7dd8ead001e1a640c18fc900c608cc0338ee303063f2400280d501a6009c0f78007007203041b48fca801f00340338ee300123edc03b800501ce01a401392a5001e1d840d686db1f723b7c7e0400f801e08ca009c0c31f8601dc00680091f6e00140338ee30026031407981ad036a069c7dc8fd11f763ab406f8699254a04247e587dd1faa19a41a986db0e7d042600488e51f6d037e00280091f6e069c7dd8ead036a3f4407380671dc6022446280de81e7030c7e180091f6e019c9b18ee2818b00247db800501ce019c77180c524e9030e03b80091f6e001407380671dc6041c7dd81a724e901de00280d901a61fba006cfc700ee3efc07981091f923f3c013809d1f82080404f8fcd000a03549388fbd001a000c0048fb701863f0c0a08699256a4b3a0a0c0671dc6093400280e7038e0212084c0f3001a000c0048fb70366001407380671dc604247e181071f9e3eec1f0815f254d0426079809b1f7200340048fb7036600140338ee3004e004c0848ead1f76057c98186cb02820d12084c2b900123edc00280671dc60f840848147256a4c0c0ac81510d461cec466851503cd05460338898828f019c7718699112503ce0048fb70366001407380671dc601a43b086991f9e030c07988c11f8503ce0048fb70366019c771800501ce035406980271a8234f40618fc31f8a0bac0668fbd008209340e38178819b07e448240c3800a019c7718107018501de00280091f6e08b47e380e7004e004c3d483051f720b5491d40738a321402004c90700ce3b8c11880050012041c7dd8fcf0932125c7e58fd1086e06ac03b82b10fcd00263df80090d323f0c4518fbf054a23a424b80731fa100267e188a31f7e1f6c15280671dc6091c002844300ee06ac7dd8ead118a030439680091ad61bda03bc00501ce2a6a039c4432532001407380671dc601a41e083c307b6004475686cd0ec100160a38fcb000a01cc22880cd1fa101ce0a38fcb002605ba002c2031f8202940a38fcb00ee004c0728073000a3efc15280f300ce3b8c0348151028e3f2c2258fcd013e091c92c827704063f046a08d3d092253aa101c15100e600147df80671dc6091c0798d248307010c1f088d482df25f47e9415191de037c0a3cfcf00e600147df82a500ce3b8c12380f307b610dc474867e800b00147e740cd819a3f12002c07500e60ae40338ee300263f4c012825307ca03940a385c51f960b147ea8455089e3f447e68563120613fca59800526a21a8c06041479fa601cc15c81471f9615bc2eb41478ab610cc0338ee307ca01cc0798013058a3f5422a844f1fa23f3471e92dd26a21dcc35188cd0f62536c28a849b1f7501ce7e180731fa503363e481b51f6d030e0a88fba81830f6c46a407380ce3b8c01280730ab603340608fbf061a41bc39e8fbd0082130c7e5855d07ba3f54042844f0d32030c7e640c180e60094009855f0ac23f543f58fca80e7019c77180c100ea3efc125889100ce3b8c06080751f7e092c0b780731f6e019c7718013028e203a0b7c07700ea471c03983011f96019c771816f1f9d030601280671dc6009c0098d411a7a03040c1824b04a203347df8fbd1f8a4bf40fc82ef08660bac39e89051f92) (q (ReplayFast.packedGroup 6 0xa5c53683a717da0e849fe8a47196a1384a6493e30b5a29c214bc01904ae28dc16785872a0a4d2a147c65708de12341bd885f10b6194438e8a75051e0cd433790f90cda125c92f85c914de160491587d90f4a0a5c53692a914e10a5e32b846f091a19541d38bed27fa4e1c0908e14851f3b2c705820d0b0e16049d1425780320cc450883310032321450382570956129c5048651129a075c507828f0a3a48043ce87a3142a4d143a58e1f2442286c19a85c90cd90a3e27884f5143619bc95b8335142a16047054257866227bc198892d141e11ac00c8a11190a095c504828f06f611ec3b587e1242a387c3108930851f18e4198828f14160a5c50985b10f510a5e94e8a15286e285a147c3312a1e284c3d485ab142d095e198892d137a283c235883910760064508812b024e22bc0a981590cae281c64291af0b1a1f6499f847b0fe20dec1bf837d14264a745058a15142e3e0c16882df0d0a1a0438186c5028610c413b828f052e0a5483f907d057e095a498ca1b1cce2852496c3311419249e2c18a9c92470d649b588f0917322e42a9487d90fa297a483c6092799240e50e8587144d22e670a82210ab1201e9169038803312c400c459da3fa1f4a220c4412579074e20884350815064652080cf8b0e29f2066c95508d6137c31c8d7b0f0e1c0418984d30b3e033200cc515066209dc25784ad094a4eac48380cf0cb6248c2ce861f242a074c3ec87e312ae25544a6880b100e25444818d7b267e1d2c495845d02560b3c19d85470e3a300c0c8837d01ee00622ceca69120229744958a1883a7187c90a87d9244a0f0c0e99509117228320e9c61f242a1f8c3a587d91af64894167833b267a1cc438e888d18060c4c8da812901aa063c0e984fb09960aa40f9884b0f92509c2ce86a0924727e450189f713de27cc30f871d111a48540e784f10fb24cfc22e837f0de627d218ac3590e861d1491293451c21033e48384a5095a12bc32b8651019e27e45028a0313ee27cc283866f062a48bc31092b713fd0c5649383351259033e25784ad120e129419886570ca2033c52f8a0d14ba141c3378335062a248c90a892d8fc61d2c1ac81cf0a4d248e3108922862b497431092b714b1033e28a831514d2255c5078237019e497218ac4df062a22e450c431592560c54480492ba61a48ca18ac2cf09be145490393bf025604a409385070cde202c4038951066a249c3ec87e3244a4cfc3a582e108ba0d641ab837d01ee35ec00cc3150626063c0f98018924f48ac491d2b71101241e25284af1446288451689f1129e137c6f0490392c6252c398894c920353cc4b048ff866a0bfa0edc1db206923f607580ae91eb46648728519232923be4a58a0513f627c419d922091db40fca4f907a91d7182432e48e98b360992473cca30b56329a472ca850b5629ea470ca7d0e631cc4a3448d58caa192c36f8304918b2acc2d58ab49183075c50848b9a40e22be506812912990ac615882ad2239228e184865c8e471c8c538489992a2224e50e81d7146d0b968f982e4912316b4542488f8b5a2802446c33b0fed222e14885da90cb16b453c48218bfe2082417c50f1d652086302860b2721204e08e819e8acb188c2b2481183ae1c72407c1a727011fc62718c80872f0f641cb47ef8b5e23b23f6c5892705091e1238ee08fd710f49a6473787ca1cda2e0c4370b81050628a8140801b05fc00647e789da4b520ffc1ff165d1f7607494ce8fb700f48a0407580ea358a3e4c63b28591efe03894928bef18542fb45dd8c7217723dac5ab12551ebe30b8ad88f5318e494b47a78b6245823ccc533171d108626f84208f2f19d470144d589be13523bbc2d719651d962c38af48ebb03fc6e447558c22185c5d5475380be488a39fc4251b251cf602e836b084a0eb239bc04104a22352396d33922ed1c8e4af81d714551c7e56d858919591c76a0d936b1c3d1c6e11f906f1e0d1c6685b83268e2f075c997420b847a082a38ac4eb04d11bee34982d5069a4f9a143c61d050d1bce33d84eb0a4d1bae1d0929c8dcb02d420045658a5e16ec2b246cd8c26185461f46cb8a7209d235cc3990aa51a8604e93108d2f01843b2467f8ce64912338c48b02691976a6b83008c574314840815f1ec917ae30a8e228b8f085c2c945c5886e11822d2c049070e1c8c05645938c2e1bec32287590e5654042a4456380d601a40b245178676470470f87f70fc6145c3a5941a8a97185c90b45479172387a280c4e32845131e271861724810dde1ef8376898703ac0748f3c893710dc3cc44458ba21962221c60905b20b5c81c43c38d8e0b9c0948a0c877f16ac9bb43bd88b213dc60743a3873215621bcc57b0c424bda0a8c44d02a10dd67ec909086e30dc41ba8acc86ef107c2a18c3486eb2b241b8837f15810dc655e8ac886934e5c215434797aa075c5e54345887e3a9a1a1c6f50bd6151a18ec5870c59045608a81b903350c3e59c8a87061e129c520430f89522a2430884ed14a216b426d935913a508a610b822905cd0c3602a924e85b70de420442c7842e0b3c97b42c589da3982161c67b23750a1e33d8e6484fb16c42d58c7a84f316ac8e7426d8c2e46a2129c253228e446c1218fb484a721947ba825121f5093e1278253105e09b428c90f484db43dc1258f5a84a7204c12882451ee214647b7424f849e) (ReplayFast.packedGroup 6 0xfd414b412d82b2006402583b71912095c32b865108d627c441a89f313f620c44dd81c7235e163450287d90fc60c5c14b933f0f0e043c0c781d908ba0dec026837d06fe04b44fa86bd0cfa08bc8e184d2845f13c4279866f0cd61d8419a85b9057e097c11782b6862f012c1db80191912095c31d865107ea335431687d91af61e1c6ef8deb09e219bc19a83170b3e28021face67124e2e142c68aa6876f04941db84b526450ede02589f9009612d44a5804b0032049425a83f51912095c4f881d7038e28141db829687eb2e6c06f8980876f012c4dd81f50b060c7609589fe862708fc6f441f59cce07d42bd8583154907d659b8bb6824b192c32b83310032048c12b804b024a129c237848d06f6322430881f514022dbc5c08b7f17062d540e3857b1712399c5c242df9026497c9f280e3038a4df40e188d5079d07d62378657091a0dec6448a0113fa18442c38b54824b129c458846f091a2fb41d38837051d012e09183310cae192c02581f5024a11bc24684a717da0e9c42088e3051f11bc9fe901d196a3854483925f01c607141e7937c824b012c510804b144611ac00c81f5144a095c167863b024a08342ac8f1f0aaa0dec51485290c4217da092c04b144611ac00c81f50a7a289412b82cf0c761b1c94885470e421ca43958a2f0f0a4bfc3b587e308ba48541bd8621024a28a20fac04b04ae289c4df8589042e4f620cac6210b06189a084c33b1245012e02584b50212006402584a70436095c0fa8195274907d631d86110ca229544aa81d703a60a5c91287010d8e08342a08a570746296c2d68a4283a71e6c3a181d7051e48820cac1090096095c167847909c604a425a8957101a4c8c4a381951102074c3ec862d0b1204ac4ad41d388d60b3c31d8611244a35ec99f87870e021b1c22e821706f604920cac46b0b060b7a092d29d08b1042612b82cf0c76184400c82770212049442c8a750676187c38e888d1c3e46d427d85470e6206943ec87e3099635ec38087c90e960c4c0fa859718060a8c07b86a0824b006412b81090096071c43b887b024a18b490a8621150604ac64b8a7c82571954325922d253a14c49f0412584ae006408481c7009619443f1874b16ae006425a944482130b3c429885514c229ac19d871d111a387c27b873103a207643ec87e3021e04ac0ca404b84ae0b3c0e9804b024e0424092833b0e3a223470f84f70e62071c0e881d90fb21f8c04d819510a604ae6bd874b255e0c4ca6f8c02824b2904535846b024a29f4095858d13a504ae235862d26961f64106933f08ba0dec2ab8531150e3e0c54141258b0e1a543f841098032048c09284ab0436095c167863b025628d418e934b19aa083473381090673298c10b89c68213299c532885710860cc432a864b1f0616b42348a450f2e15641c983a5079e4ff4084860d24be241c70a412b8096210c09581270032048c09284ab0436095c167863b08d60ce4316934b19aa1f641068d7b267e1e1c6fb845d06f615141db837d06fe11241fa877f08b329e436192b7066a13c4189859f09a51126316820d0fb2184413b86211f0637f429481f50aae2184342868887eb0cc432b886914ee292c2ab86070a6614d4a428431021202dc92f890700710ede51c8557147a14c47c18a3a86730c7473383379476160c4e0431d8b02163473389cc8097074c09284ab04ae294c51981c714be012c2c08e6714b1071e27a888c8097074c31687e30e961f843bc87d91af6095c167934b009608343eb8019024a12ac10d863b19aa213c519884b14a623e40ac8277052e07440ec81c7066a52841898357021e07cc151812f0d7a1bfc33e876111d20fd42798459076e11220e3c8510032086c328866f21f219b4278850f0a363b44a458a43016a071a14bc62d0fc21de43288e0b051f52ac28e424d8ef21d7a0e9c1250956006452a8019024a12ac51b821b04ae0b3c31d8a6108d605ac3168cd50fb24cfc22e934b06f608342a28a6d0aae29c42988f8314dd05ae2c689c882cb03bc0e9412584ae18ec308865704ee0a3c0b5881103ae0494126829709ba05941ac8ecb1c161f343a287490a824d143bc8a3914fa147491584f1256e29da0b2c811066a059431692150c420c742c38a410d8628ea18eca7d0d8629da0b2c339066e075c3ec87e10fc648946bd86d10ef21d2c3638df70ac6147c28e816506b50a5e09180d5146a298c18e846f091a161c3ec837b0f4a4aa4533424d82d6049414781d704ae048c00c8277052e188490a93f10fb21f8c9128d7b0e961b1c6fb9221066e0ce4126821b09ba139440f8a44849b075c31092150fc21b442b187790a3e14740b2c0fb0872496495e824d02c90a5e0eb884304ae18ec09186250c22006432b864b099211bc2468bed103e0e9c3818531052e407442b93fc8e0728ec5258bb50b5a29fa14bc65708de12341d38bed108600640f383310caa192c2988309290e40744428813092e429c86d84d121ae029ca04416b90860a3c12b82cf0c76048c32b864b12ae254426e816b12b60a5c4aa8703110214c44a391af0b1a1f649a5933f041a11741bd85568e0711ac2c082df9f06257a14bc80d08de12345f6881f074e254c9fe8cb512ba50dc4af416b92a2161c0b5934a851f00649d2885b04ae18ec09183310cae192c52a885f14c228dc237848d051e)))) (q (q (ReplayFast.packedGroup 6 0x4ac00d8c9114e6286431d82cf045e2974126828f057e075c2558960857f048c9e382b9134d0a3e47284a708de1234438887517da0e9c147424d94e6185c3828779049a29ec2538a3f1996048c255881f12c24fcc527424d8c2e1bd43b38a81263a14ac23784a7091a28fc1bd8fdc845f006c198804b143218ec00c80cd15023244092822f049a29ec4e8857f0b8d0936117801b0662012c50c863b00323244092824d041a4a42126c1250c2e006c02580190662286431d8c91045e1bd43be82be845f006c0258a6908d604941988a19059e18ec0668a810c2e195c32a864b0ca208bc1068bd90d8e1c84542852f0b5a1bc4527862315121e5c06f422f8036012c1268a7b045e1dac15fc04b003629a422e829b86f61562126c22f0ed6006c0258a6908d6006453985b10fe2293c1268a3e845f006c02588e50e921ffc3948733024a006c198804b14320b3c170820d045e097e4488a4e845f097c091801b009621c443a83310cae543c117829b0aae241c21880b71c290a6e00d804b003229cc092812b08f2097c4808a6910e221d41988a19019a0e941c993fd062a2a243cb829b1bd248b411f429b866a0d4467f80e51da2096c05a829a84bf006c02583311432049412f87292679097e025801b14d21dac919424d8036012ca8788e4831f188c27a921c82d725441ff8a08803712dc0c7816b0032194419880cd0952086c095812503ce097c12683d10036296450689550b0a075c03f82bf244a4cf41e1820d042e4aec2ac94871e910afe0eb874303a60afa00dc12502560cc4254816b031e097c09a824d00360f4416f894d101a0b3c18b87830e560b841068217045e256c2aa8533120e257c71a842112a50c5e1988125025612a40b5818f04be04d412682df101a11ac00d83d108ba1fc41bd895b0662154c45c822f120d0b7e0eb807f1c8e04a4a2f425f937a251c1ff89c4849b093412f9057059e12cc504425f896628ca126c4b312a1063e095816b00320334254812514ca271c25b818f096628d20c7ca5303ce04d44ab81d702522f0a0b5c0190662049453084a91422194452a892b248a4e92095ca23009604ac0b58a2c8257012c5168331024a281c25b93cf1255049600c89fb024a12cc4f98651095227dc4fc846b106620dc09589f1031a322425b81351296075ca2c87f108f627f41bd8553120e22e2095c125019a0064198812b13e212dc4a584b309e2047c4fd81d703ce12a409a9023110227cc8548585137504ae0928019025627ec25b894b03ae27c2095c12500320cc4095411f833e497c9f2811f006a038c1e784a2825732244fd8a0102da27e4095879b0a3905be3098b54825735ec3c38deb0f1a135c2ef85f50e02167c18c84a916c904960258a0281bf195c0b740d5838a497a066c0cd009629a406a84b712ad035606689c7009629a42598a351446006453089f90662283c167815903ae01fc0f380d514c6085c2c587b514cd03560ac84b31e3e12a409a830d01aa3bfa066c04b00320cc432880cd142227ec53984b3248a28dc4ac89c9024a29b478f929d095208341bd821b14aa037c9ca4125859e085c2c587b514e1033632883310032012c0c7824d09ba18e406684b3143221d4438812b14f60494a819290824b16ac54240cd8ca20cc400c804b031e093430b825f024a4914254894d1cce25541678963125613d419d80cd0e861fec18a41258ca20cc40258019031e093412f8843143221d44b08a3f0956297423582df0e861fec18a812515110c5632884f50676300c9a3866485bf489499f86c70fe2083478f8a7a84bf075c12f8b56857f2834a0d8a5e84bf13743a18749267e1de47238e550a3a13c495b8a890952297a126ca0313de49144a581d71cce2814477909b1ca9063e50389f1145a0b3c4f89245129e415c0b5c4a91441012e025818f049a097c0b589bf24ca46ba14bc369105e0f3a0b5c18f0096093499e872b0fc6097c00c816b043646bc90389c482d7063c025824d267a1cac3f1825f00320a5c0b5862c852f11bc0c7804b049a4cf439587e3244a097c00d86511c3e18b49158587052e0afc54184ab03a6257215fc025057e399c53e42bf8caa192ca3b8f1f0a620884a04429789ba29ac7338a6484bf063c126804b0032194412f8297057e129c99e92250e8628d426e82df244212ac4a842dfa67a1ca43bc83350676290433784f10a3a12ac44c42bf8096063c00c821b240e0934167863b19964cf439587e310a2213451982b714ae04ac52c819513890ade2d58a5a852f0064512818f00960a5c2538a1c852f481c510425f831e012c00c8a37094e086c9038a5484af18449ef424d80320cc45088331003232140c7804b049a0cc49038a0c849b0cc450383310032063c0258651141e321412688c109562532126c315066a095c93082e30c3e1ca41268a1a84af17a490a87e10ef2147472a84f10cde286a0fac6211751063e4fc801913f60cc44f789f11912012c31281c7140a07d40f3894b0612075c12b818e83eb0cc44f789f1003227ec4fc89bb038e2814419883704be1f648d7862d032a27cc18e81f484bf012c4fc933f246612ac4fb4257a06a04b62538134824b19442e492b70f2e17642888ed08097012c41b8125003218941db812d099108be0cf811f006a0b7a096c04b024a27e409689f6831f) (q (ReplayFast.packedGroup 6 0x73c0c5812305c622c450088b91c3627f2483c9070e3a5432483d1c10e3a23142c48a12911300a49c2428f86e218942648153256e240c1478305066a175c15c83570e8a4d1470f81908e4b543446291c08d575184500437189622d442e585b9264a19ec012837109e214241dc80e5115e22242ed810108010dc6258862506122d442dc89310ade0dc4251947f0186241a1b8cb510962189418489310b9619ec012815709260be407283710bb6041c37943718c4a0c241d486ab06e21c9474480ca926316e4483892da36a0cd418182fd0932471a483d3250321241619a91b5032123e63428a5291df181c2b684a291cb15dc14782008f831f0438f46ab8b1216344ca8c35187e1aac5c148e182aa04c23dac7b514712226470888891c7187c26e84f517291aae2738de08b0f1aac2c38bd091c3222c59d8de091ab181c24f85748ea71d4c24648c196c6161c5b448b99702161c5d748b196fa161c5ce48af9712161c5de489199ba161c62a488b988a161c6584889935e161c4cd487b89be298a43bc6c71cde300a438c4e31bc121a676383569097044c18047a3906216fa23ac47510950c763d1831d1861111e22392588efb0b540e481c501920c12372d3e50609168e2d98bc682d705ac2548449947e168c372844906621df42d186e508920cc459385af18b1112633a816b0c7a11243da867502d618f42248c350b5a31622d1c67502d618f451c86e510d221c42d148698c7a19d42d8886914611b9643b8a388a17142c372487793e653844e0487186661122434c019089121862c18c5690bf097463b485b946e1394518485981b2038c0f1485190a22164208840f1ff521668b6841f1ffd2146800917d082a45ba3e4c70103a51d7e418830089ff06d408684fe82d728cc0b5875f14721d9c33a92450f911b463f885da890b1b4424245638da2158a2dfc6d10b7d1d4e368875286331b4418c42bf8da20afa403c6d1100d110e3688442846b1b4411a484d8da2417a425c6d125e12126368890490871b44938417d8da205f2420c6d1281120ee3688e1490731b44a4548338da2448a418c6d127f9204e3688e3490231b4483c480d8da24a4a404c6d11dad1ffe3688ed88fe31b4476847cb8da237423cec6d123b1039636880e480731b4401c46cd8da246b20b5ca3f02d61d7c3668a390f3a1d9c37f86f5268a4acc9998a3a8ebf12bc25889510ebe28fc6f089f28f931bfc4f98a37098e25422d1c5b30b451ed62d885ab186d1e8e2738a308f3b138c51b478d83ae26523a4ce570bce31f20b5ca330e9228d433a89f3248a05aa372c6d1248e19d42868ed10bb21b94a45477fa682493498042e589be11ac09482e508f91d263a48a328efb16cc4ed4749947228d43a487678b5628f23a4c4df0e911d7e26f8a348e9311ac4f986ff147e1ebc66a85431cad1cce2c4857b158505c61f981708e5f11ac1c284e71cad1c0e8cb919109a242e237fc63714791bc6191925e8ae708f42b946d18da212cc42146d786be0e1a368c843094e12b425a885b10e24c8c42684e3240e20ca35ec84921823d2412190c88d4310dc1dd469594021a262d686288d0b18e4a4740bf817e020a33ec67b0bb119ae259832c864b183419294d48ccb19943358ce90b16317a335c5850afe316a332cac515ee15f457d4397872e3ec46c891a0872f455c1cb8fa8890b187408c84850ea5194629a81f90aa913ee1a88176839b10443454171a552053e1d9921280e3062424a856f0bae01c408283cd01220074072814f02a608f4966814b0bee12dc2b681710efe4adc25584b1030a19440e6818d059638c414f85d304b6193c218943f09f627f44fa8a030cca281227dd43f0cd6293c50c84fb14f519aea1f866b14262384513466b8cd616c45058a510fda270a335cdfb1412286c5bd8a0c8ccb16c48e0465185ea183c39782ca897712ec55145f78c9a174a2b1c0a3274d1516875900d1b5a419a10ed0a121da403c6d6906882e3015c1f481710312493a0b8c49900ae0fa4048836907d2015ca7a807101a603649fe83cf05fe08f42b68170829701c402a81f9043a165c048830d01a6036483785450ada158c1b493fd0072052c11a85bf264e05f22a2c07100aa07e410e85970122034c83785450ad6198c98a82270ac6194411192cd0cca355c16a85f68ccb01c402a81f9043a165c04880d320de15142b58663262a089c2b18393290119461ca946c8bef0334a37454580aa15148374171a64e16fa008c889002205c22f4c331064d177e21a841108be4dcc05745bfa35652022cbc3ed03f241bc2b1c055044e14c4a1c43759fb20dd47ed841f213915160fc913d044d14ae21d84648a3f109c6e4451d80b6089a28dc4e51391144631a863b180913ee2d88dfa89e70604338426583ee0aac132432f83360cba22cc09b0f950c860e183210b7d112630e8d18884310844e8857b139910862bf858915010fd60d581b520f50f0e035806d21050ede54c8aab042a085c58b431d89ce28ca18cc66d224619ba18bc09d05464b8218ad35704b10b7e33d84eb0bb610b4080824c857f22e49169292851f18242b9424d885a2024214422f845e32342da8b58845f16cc2d88b3282572d7c5ac85af19d5049610b93410afe3292066c65111163c7a00dc2d90dad006619886570c96006402580cd024a) (ReplayFast.packedGroup 6 0x160c013864d0d62079ca3b861b004a485423787e10fc61de43a5850d0906055438f91e1007208843664483a8ee00943928483110a12142a9450d8b1a1604286879116ee2b3a101c2030ade0cda399d43b05391cbe418901c8bef160c2fb84810252249c44045ff8c1217fa392c6090b0d1c7e01285590aaa0e9c41d44838c3615642aa84830e33180447545918c1216422fec0250bf91b3644c8a1d13b630b44e046558c36009441d88490aa5193618694870ab1160e32685830b1a265a326c9690b0225b22ffd06f060917f601c883b0bf70e4c2a945f7946616344e245e78692502c215459d804a165e2ac8393102516468e585548b0f1c6c180456f8b1a16044e6450d8b1a1604576440595fa4c1a11ac0d901c607a2101c625004e4a7478f80630a62186c012947b0a1a080c264947708de2ecc20288410c8e4cd492485db011e0d4c2fc85d303964df411e9342840712ac0a98625004e1434298947b253a3c7c031861b004a36ec1d5836d281e080c1e594212536052c11a93b30b3a088c0c5804b037e1f2c419829c8a1b4a741d0850d09910316298861b004a32d476e80c511aa4dba286c025253a3c7c03183931062186c298947b0a1a15bc2b8c63f0c8e19249cb83530bb610b414993848adf14c430d80251dba183c06292fa8a1b054c720823506090d461a8850d0cdd15b670f87e30e961f646bd833b0a8e518c601454189ce292a28ec5ad07e6514227fc5b924c511169048edc884f4c842e944218b625292193c2d5064d0f1e01286d0864f1c646f442f98b5e2f1a013c02705f2272c2c18a7685f3189421042f588de128a147c7650e661d944308ac083b7125c18241918dda2a82038c0d701b2144a013c027094e01c2070c5f9262d033e30e86cd1081022e2cb83ee804f01c425a8071064e022c06785cb078e175c2b88e67092e03649d4844d09e218941849473066a1fdc0c880e12546009a070cb01066a18941848b39057213fc09a9445108a40d4a1a935c819f147411e808b09e20c9c038855b004a0f240ed86050bfe0b5416c82f905d60bd474282750d8616e4a3283b9019e20cc07080d7270a00642228541044e4a8c5c583ef051e109c4db89a1134a26bc4cf85ab0e5d150601191df09fe13ba070c02512321fc4147898701c226a44c689a1135e2a642d984e32521033e27885b90772033c99081bf044a511479490be83b701c41e4808b064e076c2b884970c4a0c2479a82fe83b7022c012851d0ad6175c24b84f1064e189418482ff066a1fdc73381cb12322024013c135004e51140ed451d811601c431283c9238e0dc624b936e836f0d2c072408b80e200941e493d3011617ec2e584570bae14dc42694330ba6193c204839b2801022e03883c906e206dc04544ff873610ac36483ee836f182c17c84a281170dc403883270a3a022c2dc862506120f2495b83d1036e17f4301849327ba0bfc19a9289236a13fa29fc019053d13fe09a944521b6435483a90d709fe40d20dbc23d04ea4adc012937d09460d4c07280e70a7e164448c86b101963a0c74b8e8b1d26397c6ff81b700de0274156892e8a7f4c54065835b8c9a176a067c019019d022e1b8823d00e20c9c28e83c927a64adc3088025040615c401c860726fa5194072808b0bae0fbc15c87f106f60e6c598943f18fa1c048e085e70e86511472b835b182d0dc6038832707924f4c95b91c706e114761e4851d0b96230a28ec2d50c7e0f249e992b70c4a00941848371047a14742dc856b0a7e0cd417d834b236a128c07285fd0b7e022c0f3802712c514fe16a863f05fe124c065864d0caa176c0148caa8a3b0f2401285710c0e23bc9be82fb1c62175c3f88caa86e3189418480250aee15d417e83010b72213419a8d39236a022c1f7806311062bcc5558adf10e225c2193c4ad00e10a3e1f793ad1109064655d8589184d033e14c851d053901c6038846f0c3a189406785b90b92172c0c883b9236a13c419a84ab06120a3c2b784a305f2032ca1886b10046493a147c071019e16e42e481910c4a12ac184892c819f01c425583271c3e1f8c3a58071094a0a3c74284950c4a0c2448181e7019e2a4c1ac428f8c4a0c2414784f10fee125c47f428f80e2080c25288e50cb611bc14784a305f6079c0678bb0851f18741e6856d0c1e2ecca1886b124920252038c07109e20a3c2dc85c907720642147c28f064f399c0c8428f80e20a3c24a8e84851f240c70f87d90f0e01c427887f7066a223430f865b0c6a0a3c1018371004a14fc3be80c9031a15041d785130436036463e85d71c6250cc193879d0512193c21887c1286a29c426a8a668a8303243be801f033514fe50985890e4914063f885d6851f539403840cf92061e442c4858d0f1a313a038d2b7032218d41b88071019e16e416682d51206187c70f91b50fb20cec2c3922511820b841478501156216245fc428f918a15042fb40cf80e216e495b83710c4a0a3c2b793b308d2033c70f87d723661f6499f83b91672184410d87010a7e1c7c47385ab1f4e326229fc47b0a7e531c2c689ca819f2244457888b019e31346328c5d0b561ea22fbc58d17ad0a3e03885b9256e0dc4312828f120a0c12147c153099101c695b83710c4a13240a9828f11de15c424880710bee48e436f82cd05aa0bac0c88e1f0fb2489431a8903120e))) (q (ReplayFast.packedGroup 6 0xa7e05280a1053d1ea69668f648f4f16b447c47a38b5a2c623c6c4e514c11df64fa84e113f11dde8ef802a8ecb0b2441082988ea718dc66a47499516175410a8b028e6748249c345ed8b5e17b2062c5b509ce0dfc06247258b5a277238fcbe1163514362868a448ccb0d2c3be452b8c2e526a147c28f0cc903ee07d852a8de30abc474423b8bc608ea039c43900e5077e07c81de893703c424d45738a7215ca35cc1c30de10d4633b83508bf714cc2fd468f863e2082238c4710fcd1956325868f053d17fe30b8b608103020464a45f78c6e381a1a1c6130685162630894dc858f162416345ed89c618a213cc63704f108ee320823a800f06ac0034073835601ca0efc1ab03bd167631d92908b1b139c3d345878e4616ac2c1ca2712b6075c5364581a5ca27ea2b8c67b1c1915be05b80610861150603d91f502a2128a28dc4dd14c50a4e53384e1149902f614980bc8a1b137452344938a822962242ca5b09ce29321cec39d0ab1120e1f384a2869f0e8c1cc86b90bb649ec299834882ef0d3c0bb447b8cf6176ca1e8b5088d3016c2c644058a36270a1e3ca5709ce292219bcc7317810cb631b8a86863b10144e2431389c2139465f42f781fe0a7211ec23d164616b4594423d8b5e16d461b422b8ef22dda101c2930bad04de09b8fa11f3e0f7c7d240cda80e3e441ee9176818b1d24061c5ed08f5022e399829880970d341974027804e030c31e804b08de186c312802528ee080c8f0808b0c360e9c2a887a28117012c25380270aa61824294861b018618f4312804b040619d43cb94770ae2022c500863708de478406284a50c2212ac286815506261954066834d05e2088426d8b130ba6120c2dc86211622381a101c63d018a11bc30d85550e3e18240aa84ab0a190316237861b004a1ddc062404b890a012c06180270c4a00942218203073e160419685868407009c061804b090a19d401284fb0bb61e5c07281050c7a1894101404b818618f4013861b047a160c025822b0aa2124c17b422b809605542c18025004e030c11e834d090a022c5b683350f2e19d42a98533107615c41108b13063a176c15c884513e1012e2c180c3047a0d342428025004e2afc045863d0c36189419b837b0aa2018c5008b6d078e18346ab85bf08d2012c916822b1cae16bc2b78b04878f0b5c1e343378f2e154c30386090a6614d41e783368b0708f40618485004e022c31285590aaa14d411f858302a60bc4a43888719c1160e33a85550a6a18243038559052e0cde25185070bed08f606184850cea18f4013861b0cde08f418983c705ae07e48f0849d06090c4e06186750cde009c2a984970bfd08f624280270c4a155430485350d9a0c4c184408b81160cdc061863d004e1894012867509f61e5c22180e50bb60414101839f0b02161c11e83088b03186c01281551076124c9c3423d896a0cda101c55307de181c25a84990405022e19b80c30c7a009c30d80250a620f2476e92fb047a20340454337890a030c31e80270c361894012858308de12aca3b8337074e20c480e883b02aa143219bc027090a160c255846f0186186c31285530c1214340aa83368a1b18f44514337818618f4013861b0b0611bc242855923c219d43cb94770ae208340128039019a088426d83370f5e16042864583818612140138abf0b3a34dc1a684b10096160a2cec485018619d43928297004e18942ce8dbb06da4ecc1e385550c1217da1e3c0c30f2e13ec33a8063078e088a2cec485018619d4392829706f62afc3cb84fb004a0394013863d0c3618941d283931062176c2e9871b0202167410685510c1a4f74234842d09b631022cec6750ba616749e984c90cd237a2392c0270186121433a87970ab2154c2998571157e1c9425885838b060c746f04725804e121406187970aa614cc1e785350c12181c31293b30bef132433a823f1bd219a42e945718bb649ec1a440c5a53a0e54062404b8c361c540258332890b399c061440589ce270a067c037019d0f162a885be85bf055440640cf806a008c1e2408b8116155a062c531074e033a061c0c5095a031425280c2819b51dc30d80250aa6181c30087528187009c06282df019a1214061837b080a0c742588e1f0fb24cfc2fb40c385be009c062867b018608842e980cd090a00942a985cf274220ea061c0c50cf6009c2e982df0bb60b240668485080a48b42ac855523fa37249e280e30b72012c5c5819b01864aaa242c02706da19ec29884850bb6009c94e8369227a172c012937f0fe1033633d861b16a2176c066941d23ae48dc14a82c2819b2d4430d929d1e3e172c0668393058615c4a18431d8ade0c7216fc027018a19ec16f85db287a174a16fcf1f24863c7c33d85db24f614c4a3d84851b8a0b7a1e2c025101a20ec2a94203804a110c30d88a2818b1c940628625004e080c3d48765004a110c1e283090b0e055424982bf2866490c2ed86470f191d9601380250886186c31285550eca181c300815511451ea606287250c4a009c101802508860c242c381550932124c15f876524861e3432393c48f1b186c01291e10f7e20341f74765804a1564783880c8d9b14d411f8076818b1c940138203253a3c7c36680250886189418486b101891c9625a82028d9b0fa40a592fa8b1b02e493d889c8a1b279c2da8a4a890b154c68785548907) (q (ReplayFast.packedGroup 6 0x8de27084e50b62009c33b81410cda0a4c11b86270b7214b42098dec85bb051c0db86250b62009c1a183810892129c39783850dba114c0a3834d0b62009c1a18a010c6e18a431086c30625051e2298027028e139427082dd0efa0c7411bc293046e31b218ec02729d213941c0831d1092187426d8570863b278c25c89da85bb0b7418e4147804e16c40a344538b621bec38c874509c22114424802702820a4c3138c6d0a5a114a3a2c5b1004e05b466a47198e321cbe27084e714a51c6637d8385804e16c4a708343070a271237dcb6d0efa16c447c46618c7633521a1c611068617942f191d08bff223c5c845df99ce21f412b45398b6616c4583425784ae178c2f792268a1b2124286450b89d6142a105c5390415147631b851c864b4cc4192454f81f21eea242d4d70609114e3ec87d706f617fa1bfd43514f10d66a70831d19cd0c4e5c98385173d0b7e1c2854e85bb542c36e42bf99ce29f211ec153094612c403842098e5a2302061c4e706fe030a0dbcf1f00ed063e0aa865c818b03bc2ef40938dca240c37d407780ee024c25280270956031484c850d19a90316308862d0f1a079c31282090e4633541848e0080ef024c1ce80930956009c31687e10ef212940628077012629342d7862513ba15641d3861b003208f446282dd17662082062c5ad0e4629c45bb8a3c80ef024c1ce80270c36189425285550a6a12ac0f3818f288a06dc184823f00ee380465d93e5092e0cd43d190d7214e436c0628c20831f024c25585550a6a009c11f88f10fae46cc2528625061201dc19a8313031e339a11ec0190c02186c1d388c5014a0e542558155036f0c2438c40c38c22030c3ec86270bc633b2061d33f018503161ac89230e8a4d14313862118fe16b46784093818a00640db87810cc206dc78380c5047e1894184809305aa09541808155057e13220dbc6250cc2031400c83091e0e06dc27d87c70df609d45c588c5014220e20dbc0c51e0e198411f86250612009c242823d01260b5412a81b706020b7c2ac40938032186c5c580a11b261ac404985570e5e254a049c23f0e32024c03b41b78c36006433d802705aa09542b886e5066a3a6415c82a111d617646c9851f036e16e422982410e5a1e54563497d869a0c9a330c0c5003212c4330878189de1e0241cc0b310711986258943f004e051c01380c509623c1c4be83350cc125f600c823f1bd20c9c3048765171637242ab46618c5a1f5c8d98625031f063c2d68a51149616ec330418f94e22a1c53f818f14cd25c65dc8a0092a7186c2ab805d0b7d1cbe3b28dc8847b287c2d68a2a818b03143978027287e08f45958b1312e237844a94971962616b42da8de112f5031601384ad018a0306308862d018208f2397c4b5004e12c4062943f047b335431c863714cd0316595823d0c5a1f64392933f0b5e031452644859672321c2424147828e18a4196cce706591c663038718872b0e9c1ca872e84170b5c105431384122b849e883128e4b1c944f4496d8ea628024b1c10505411e369a286850fb218dc3c6870092bf1bfc42d8cd48187030c38045018b9e1402372c6e525d9240e85b8e7c8f472b84481471f8e3e2f843d1495d826e0fbc0b54959840a08fa004c0a5004a028400447a7a7861e9c182494f98ea253a4aacbe307e62fd213cc5b904f1002600485032971253e32b86c9086124ee013862c8ddf0c1424b866e84cb1b6c3778264927318f485d426384c6066a49acc0d18560fcc60f4931a3c235ca05ec05b017924be8de8c92925b29a42708a4e869f19d43cb834e8a37146c5364927804202e2483c0d3011d1f9630987e48bbb0fcc2ee473388ee1cca482c63b0c6e30021b7cacb06de14ea3d3c49d05e219ba0e1d25f038607143374493890a188424944858c2218a431380c1890a457c9a287a68083010406049038c22339c314862118fe26cc6148c61176a338a47fc1d713c523e60138cd491ef277c26f89e091db28b40eb8a7291d73fa433e48e9a9a63c52473c26f265122be6318c3907e6312a44cc8af11323c52472c6630bb50f5e79f83d721a523567ce918b07b64622462d507053122a646288d5195d21ee43d8a5c913f48f4454889e91ab0dfc1c18c8c918b0e041c18c70915722ac12e88de87af0f5c86a486190c23cfa461cf9521ba057c844449f893e0c02460c0a70142214447b48b987ae444a458d0eb07b643a2457c8ed02c2057c810488391063cb223ac58513a105a65d08475007105260a4816920b1228e1e68456875f00d41d7489d964246dc6aa4899a93e3cb2448c5350aad220e84f83e1212d1d064418f64875b018c1d6455f8e8205e407490008abb15742af856122f51576894855d2265222e8c09173083e400a441d12907b644b2440c49b225921c607480f11fc1218643090d8872f3d5c7ac83d31ea9053e0a78f6a826f04dc1cb48179f5e3e042d08fb4819b0334440472d8e5a21c440b8f9091033e548c083db22f121ee26f8a6890e340641e98f8a90c30f8486943bf8c260efa42bd17b226615848c2484d847e0c02397c83b0e5d142e28593b886270c4c63c84dd1905205640a8856909313942708a608f4f1e9c521484594161384507484193f2137c4fb4813938e137c4e247e78f4a1edc95490df24251f0643d8a568687189c3ec93450f4a0d0a3dfc5f108fd) (ReplayFast.packedGroup 6 0x3ee206841f119e0dac8934067a25a10e41ec80e701b2019c3b9845f081a104420f912b00e71ab4893406780f2073c1ec912d25ba1a743ee81590c56058482581130b82065c8934041a26601048908107218a01bc1ec912d00ce1ec43b9876f01f61e3c2e1807281f70f6496e889680cf431404c912d07b2153a020c09900de44b421c83d901ce03647258e4d05720aa407d854f0ee61dc43b790c50d3a1a9c3b0806708b2040c02081b5224a42b47b28491210200f4895811b0e1a103420f9127285e47844214183800644a48978183225e44ac1b180ff218a06ac080912100de44b421c83d901ce0f7c88e8805062d0f7e895810101fa44b41ef934900833d94120804121e50f7e1b1912d08720f647c4418382024484896843907b2039c0c186990d464a6439d83df08be03ec1ae840d119e44ca0c1d12d08720f64073818308c90f7e1ec912d08720eea0c1c0ff218a01bc896843907b21dcc3b792dd030647e4003418381b22c8408091210546447407e8f65225a02d4212828b224e09040c14003a25e000c1ef91f522550f7e896843907b20f7c3b987710d3a35bc35386b92242040408381051fda3d944ca87dc8d730f648968e4b1c9a0a9c15482a3224a44cc88e87371fda10448b590f303f61ae48938063048e3d9408188cd0d82431235cce2509a21ae485648cd81b2034c1b483e900720f3c2b48118848f091c3ed4737a23a44b407e8f6522621cdc9a490f287bf0f6489680e708be10447f68101119a4482001d12d225e10e41ef8fed01fa03fc4108f65218a44b41ec80e70006265624c862a800701a43b9876f0d3a001c001808290430f6489680e708c90f7e896912f08720f6407380990932420403581b507bd12467b2803d00d2448404c912d08720f640738411018a117c96c827704f61dbc120911d08b2019c76790ad064644921efc7610ede100c22f43d987a244b406c8e4b1c9a0f6489883e507be3d94893810501fa040c1b4849522423fb486283cf093212448978519035642040358995054e0aa41519125226644746bc831f1041265689684390132039c9b28403881a1044201912a90430a8c410911c87b344b489483d92261263689383e32261261e145911c8e1b02bc13d8edf22391b06870904a850b084c8b841e18582084c32187d90fc61c3491281e105090b4e01394e883c3305417382d305821d2c37e8ce5185a09640b081a90d82138c0f0464ba08a3c54121904e84e318042fd85550aa60e64785864b130e0ba4138829c930f50344c2c07b1163038417786b08e13061c0f344f789ee1c223dfc76b0f7d1d3601e80451e290d161b08415068a1d3405641218c0e182409046ed8c261bb22c0c581211d15ee04e8d1c88fb22c423e83dd07b23d1223ed0e707ca3d0a223ca97088e2eec6a28b14888f2bdc5dd8b588847475c038432b8c8a108c31441d389c604a40e982e3a44a4cfc17185f508f90b1e160826081ef0cec163857b02124844a74879526be0cac07b81ab055e111a3f7c027273d098610987ef04c23282483c01d120d26066338c0906762f6a4b9c221043e00e2458c8b11e91259e0668a3e890b182424246bfa0aa42cc06690dd0d7e3e524b2c67b0ba6257e965855306d6233a4a9c0f10111248e62f8c670b76318a1f7c40307dd175633c93c487370e6c2ea8b7304262c7a481c06300ba2e2a475c5cb0af1239e01391b0918b009c30f862891834b6c2e9451d89c21472455c20d0b39207630b881c893b12748f047b3886a103c3d945c587a61712447c09d24f906f60de81bf27e921961f283d91f310ebe00f83ae90971b244b180949093239c0cd8cee907301a40378f8c81e703cc098883110950dde85f8fe121a60ddc86c47bb85b2483203bce4500ed1e8e27485268f1b22ac4a0426b84d6082a3a4c7491019019603285568f0320c401c85bf26e21cba3afc61b0c0e1804299818e8ea748b401c82210b2d063e418818f00711d2611f84ca8a8b151484f42f785ee022a3a2ce55243e48ca397c2d92791152e30b87050ed6152c780820d0535185630a861716f91c662a9855500c616fa37dc05502e61d7a032c06510750e4e1c983a510611bb630a861717391b2e19886928843184c21046778c6a18ec58e4661842e479210aca01042e19820c8c1910dda085458546619402086454a44138826259410b897289970b64a4144b9a5a61022229d10d221e0f6c1cb4449a0e22312209c21912cd0f1e2659352873714f43a443858d964e3c2ba437f89f61e5c33a86d086b302dc1cd81ec86874794500431d869a4c2a189c60b0b7d0b7601b93ba852738e44e4425793c213744f142378182083458640c1836e030452480c3818608dc25280c1036e2e94013875314f1030e1498027018206dc1e382dd0626095c06192ba8627009c4b642dd818206dc1bf4293804e03040db83c7046e27f412b84b1257508de06081b710c9030e06081b7004e295c06184b512bd051e00c83328183051c0608293046e5384202802721323352149c147052508de0a389f4818312940a38027018250fc52686370b563352060c027046e190c060423785ba051c11b932d14a108de0a38027149a16ac11b42dd828e009c16e864306b21b7216ecce7052716ac52642378cc2282a0a3c453028e0d342d882dd09ca08dc3fe94e11391))))) (q (q (q (ReplayFast.packedGroup 6 0x3d92033c0030002392c72684b7291a04647b285512262221c1ee8968801b01840038e4b1c9a1f441b483ab081a003485687d30066042c08b81132102019c2988ba080cf06b41b480031cc60f3ca1287f5225610cc89786d509a21b149508d6f03320ff418582752515003600380612719001e253912d001a12a42558006801b12ac896848b224e003423c80030002264ca468f65008653e434c869b256a1c1c36b8387071644a400a853d02d612544cd8499225e13e49819080801b00041e983e1225200347b240078916449c09180030836107c20e8fed25c63d941f0897f06362662001d12d02b2000400190c500ce078c00381590d92000c86281bb210205647b2815d209601ce252813480cf000c96390c4800f01cc0339081000e449c7b2815d2096122c0a64073800e449c0ac80010345019e00190c50376056400081e2808303bc45680ac800f0564000800707a20f8404a8f64800f3fb400190c502b2001c02080db1cb1010600190c500ce107c07784610ee21a9c67a4007800e3d948908fed00e6107c354868b22d609dc0204073a242091c7b240079fda01cc02a90f32262150c00380b107d644a2003c159000d02c620f804906be0e2408d874e80e7056403940798d9e059a033c43b087244cc419912e8007056400080031eca019c840815b0f8a412a039c0012545019e898815900063d94896849918ea125c8949127225e0f542c785c080231b247f6400780020252001c1cf00f218ac24c8079039e0584825862b022603c40ac9129026a11e42459127251e0d7c09880591fda169420f912c8003034c03390c500023fb407e8f65000605640b0904b00b203ca001c0011fda03f47b28101224200448978067218a44b41ec8007223a000c146824112a60704351400780d20274151854e800700047f680fd1eca01a40809121002244bc03390c5035644b428c84390006182430580e71c96081c1398325063e42b4892809b06aa4a32000c011225e019c86281ab225a146421c83d901ce0264039845f0ee21dbc3ba86a70dce077c0ee80ad02b20004023803d000e43cc7b2808d22420af40584073a25a107c893912d01b2103420886ad2255019e008912f0006036406b87cb020e3fb489081152096019c36c807304ee09ec062911d215a06c41038273021e2322039c0670d52035c06c87cb1fda040c7b2803d225a039c6c381cd015e449c895840d0d59019e08a904b01ae03643e58fed02063d94008912f07b24b7434e87dd02ba420424c912900ce52cc03941158206041c008912f022a42b40d8887f0006035c06c87cb1fda02640818f65007a041c890912d002244bc21c83d90abe0a9c15191250d1e447207fc499210101ce039912a818b000c304860b1c9609dc13d80fe802344b40089127032e03147b294f90d324a642e08178832f065c062c1790022449c07e8fed009244b420f85c10eae1a9c0624197892e0044893912d092a44a406c80d70c561f2c7f6841f08b100468968011086e05e624a912881ff0c9488e4011800644b407f8495092e44a4840819700223d9496891e902f100460cb912900060f6407380d7020a040c89090c5034e004415482a322664474334831f06a5065e0ac8c7502b2000c7b2815d2096045c0cb41798daa0c8485640ffa24a034c06c827f218a202489082a701fe3fb40818f65007a01a404c800307b2039c24a8497225242040d980110d7605e40ae93510482412ca5981fd022e210c895427fa24a0f6407381a904fe3d940829121054e125424b9129210200440ac8c7484ff060c89640ff81fe44b20c1c495030644a207dc4352255031607e8fed01ce02b2001c003018a44a413f8fed01f60c5c89381050bae01bc8968437083e0f7c89283d901ce3cd428a84038806117a1efc103218a0414890809907b244b407382a7035201f218bc27f1fda44b40018317081a104415d431781f60414890827f1fda44b40629129086e0f64073831721e622b48b5431781f6000c1ec80d901ae392c72683ed00ae123c306855102d6341c252851281f709fc7f6912d018a44a421b800301b2034c7b28317218a202489083df01f5116689680e70b8a100e3b992dd0b81091e34e824687bf1034001827f1fda44b4208912b083e25e489343179eca060c89642bb92f244aa13fd12d000603fe062912901fa3d9407f90c50307125c24d908082374a642e040c5892a000e89680d901ae44bc21c80030a32431408187cb020e3d947f69121018a03ee1ec912d01ce3a8412340c58006019c89480d701b244b48978519218a1f2c2018fec80cf035c06c912d225e146486287cb1fda03ec895806701ae03648968519218a1f2c7f681072242031406b80d9225a146486287cb1fda040c7b2843907b2039c456868a81f744b428c90c5020e448406b80d90f963fb40818f6507b203143a381cc818b09dc13f804184f6261c8794003a25a44bc21c83d9000644a40c18fed0082431408181071eca448401e80732256104424880c505764b62039c1031eca00f40839121225a10e41ec80e700ce117c96c877104821a9c345827704f6261a033d12d01b2103420f807280830264037912d07b2153c020912d08720f640338f65020a4484151911d10421dcc3b892dd0d4e03eca59912a81f744b407380fb22d643cc14582770161) (q (ReplayFast.packedGroup 6 0x3a9493d90dd20aa46048018ecd02c2153c0629183111612743a4406f8086004422183008023010c000800707a2028c05280970142029c01290031f2a45348bf90b301d20aac033887f002201bc8449185035a0444220406790061f6a008c3d1000e010c9428067000221fc0378499002101be053802522fe02948a680a12006037400e802f000e1ac40219285002a08342e785d101da0fe48c082230822006440c890f1166231c26d859f0b39019e053802522fe0284801840708224602021c00707a2010c2ad83c91072019c05180a50142029c01290031f2a45348bf9179216603a4a68843d0eb64b748f487bd21120bec8b481af1211019e30d80430a6200540fc80070d623b74406929c808741bc00ac0070aaa3c7c00a866b12b2221a020c0a5014200944a0891112420fe429f83f30f1a456200ac559073e12cc1d181b7073a2b7457f838f1ce62bc456884e70b5a18dc554854b096a25ba003c00707da1562003c14b00aa4a1400a800701a6037407692a30b9e47b431e86750032206425884a709dd001e003805510760fb42a94015800e015400a883b100e175c08282ca802b015406984b525450046a5e8856801b466c80884152349001e0a5866b0995000e06d81c5024200e2000d12d002203fc00180151eca44c41f28007209600fc07a80830d324ad4008800d218a000480386d5036a42b489784510ac50056008800d218a00040444011802a44a400690c5002244ac003904b000644b402091d31eca1d0401f80f500cd010600690c5002a06ec000851523b644b4008912b225210f47b28741001a4314008912b000e412c001803f01ea01cc04191270d461cec22f840d08221d747f64015808200548408011225644a402194b300de1b146b787eb016244bc26890ad001a43140dc83d10e22066a05fc4550cd2173a058c00d218a06fc000852303d10256191827480df4204003904b0006050a021c0072096000c3ad91e9028501068409129002244ac003904b00063d9401f874129661d6c9a891e90d4602fc8034015a25a1034008912b001a4314208840f1fda1d74893400d800200347f68043224e00542068dc8802b01bc8408015093201040068fed225202543a0817325c50256008912b06c64b74350912c802b0054896851901f20044895877323a901be003904b002a44b428c80f9002244ac21f846301a21dca021c041001a3fb400a912d0a320044895800300e61ea2020c015225a1464008912b000601048948043224e01cc1f58f6480870104894800d1fda005489685190002010c6e4404187a200347f68015225a146407c8011225600041b1806f224e1a8496e804080df00448958363002a44b428c80f9087e103c22f877325ba1a82020c77301ae372200ad12f092a010400a800d0e824b347f64015a25e125489480112256001c00a904a8083125489480112256001c82583d1002b125ca5980f321010046008800d1fd90046058912d0022431400a912f0a3210e407c840d0082075200ac17900224314058912d081a005489380fd215a026c0d2806f01f60254053800101ca072c89282b1054e4484144892704dd01be1e9843700de4b0a07ec0fb012a029c00081c501c903ee058912d002a449c1e984370022431407c840d225e14642014095a25a004486280f9000611348978095035614640ee40f3a3d604fa058d12d002a449c0018d931eca53e40208698812b01043704011a25a0054893800300821a64a7c8f65030a0042020c015224e4a6495a85c1008244a2008c00d0021005600680151fd9019e6bb808280831254033912e801b44b407780072096011404a80b122520104893863318ea0034862817322564204208813f1b5202b2020c437008102c607780072096011400183eb092a1264897908100ce043436286a724de33d4056812f224e103423c80571789010620f83d3008102568968007209601140018f651a66449c04a80c5082200348954095a25a000c7b28d33224e03bc3a080f3092a44ac8978ea90d524b04033c0072096000c24c8094802b0004575400d86d6029c001800101620f441f383ed22523d94896913101ea1f7421b80670d321dcc94c83bb078200542ae80fd089e420424b912f001a262486240b181e644b407d8f65016212ac63a40fb81de03ec003904b008a000c041869b0d4e02b420683f6801b146400640fd80064b448f484371d4644bc3748e6a816339747f680fb06d644a421b800100ae023c1d5840d000e412c001863302e6431484090e1034e02c435240fb86d6001c82583d10e82015c39f863318ea12ac1d58fed218a05cc20690e11fbe4202079c36b08964e5a04ad4b5210102261f58185012901cea7c92770f65010e00183d107d23d9489880f501ae1dcc34e808900864de2003c007096201ca06bc40d084a03ec22f400d81d2000c3ee800d0d3e1fe489740c58fba03a469740b1a5324ad446883ba801b03e4001803d0fba1a6c35380ad1d52103415d4007801a12d400340679eca000c34e87dd01123fb443f8043a4f6221a003c00702690036006800727b500360069127000e13248e6817f218a3d940218007099205fc7b2800d1319010e02180f10006020c351873b225a060c3d8912e801b003400387d2801b044c8408007075e00348948067099247340bf90c51102) (ReplayFast.packedGroup 6 0x414406b825d068d002627d81db014600bc052801d005a00c405080a701a60094020840d085e002413b809103d204e40349219207e001478a9065205e41440788723034a1d342d0806d0b9241aa036d2df047e413c830806d087a0aac205406981420fe40048019005e2e2c1068675248a21d41fc80250c5a1f6491288370d8e20f2004c0d3003a00bc0ed809123e20b2c78f823f0011010603486750bb6174c2e480410c7a12a4a2a801909de2062034c6750c7a227c00c881900d212a42774069913e02841fc8019005e2e2c10686750c7a20640ed92830062174c2e492db03f213bc00c92510572034c00e8091004a00b405184fb095607a40e083090262437435f8121019a01a482a41078a62538a020c3f9250607e439c80a7020e22fc4558040820f1ce49418025036e08343148621020d07e639c83f9004a235c46f88dd118e188434441e3804a029c05280a304621e848bf41df86121d7a0eec6750bb5076e25984b50612001a089c1fd03f6098c8fd410f821e044c774824b1fc9044e128811283ab138c1df41cf82524e4a0e6c7ff063102a632180a883874cf450841c183ce047e08f89c083771e6c70c41b9905e250a077c94911fe2762074c0e901ea03bc77340e99e8a03a47f141b38c8a1f94395950083631b1c50841af9402009c7b541ad8952086a0d5c79709f603920d1c59904cd066629e8217044a44520cbc21705ce08a43df8728830b185c136859d0c8a0ae41068735282a0a620c1c2ef292905e62d588c482e716c427285c682cf271409489ba823f1e4423e404580da223a01fc03f0089045e08b916281ab035408f41658c7e14c430d922d02320b540b441618c220caa0aec0131471056e323827082a318dca0b414d869a0b5464d86b30d25050e0308558827f217c93f94468267220c0ae906707c24172006d06b202243bc851800d295904be2fd875282430c54363411581e602a2086c30910990116022804d1de9030e20680c281f719cc933834d05aa076a06bc6730e160d3416a87a6817b13ac70640b98c86124a046cc63187222bc5ae8c6680d305844a84013895e02e40098069017219ec2e9895f096203ec06b80130a4e13a44808135095a045451f906520c60f947874069950a29a41f98a4e802712c408a80d7017206dc013808d04ee0c247ca8069021a25948b4917f230603ec86e81ab017219ec29385db230213a400980bd026a45348018ecd055a0592086c4b101f6009c184810d01ae19ec19a85270ba613a42dc81350f2a21f482a410d811a48b408a80b90962035c07d867b0a2a4c94a44823f2856196c013830924ce3e5486e9183000245fc0e1939d00d206ac078843f013e42cc8a684d10556244a046c10d01ae19ec99280b9036e12c408a84ad01f6176c05e924306122304066808c821b02e40db84ad08f6043494e411b90a228c208cd4410aa9045625680d7017203ec33d88e50aaa156429980570f460eaa046c1b7004e004c04691811f2a453486e9003230603e43d88069013a10e40d587730ede1d8434e888f055a1f74000916905f6230a089c2451dd5043e7f58ff104863be207fc2d50dc9035e282850701ae03fc33d93c5253a3c7c05c84ad021b129476040ff8a0a142433d86d081af02e48db861b0cf6007406984ad0122035c00c89850a42196206bc0b9095e141c40a801d167200bc0518133044606dc49e89451222250445f88f30c2e03fa068c5bb150902e607d84eb292203ec37984eb0c3619ec0868f1f0172196430082710aae054406b40b981f61bcc0868f1f0cf613ac00c80d7021e034422680b900464e5a087c0fb08021bca086c0fb0de619ec785840081f703ec30d867b0a4a176c086920f0522383432c82692512259403d410d8cf6176c29280fb241e0a441388818820f247445d890d11ae13842ce40fd92aa300207dc67b01f6176c083944f098a3c7c07e4103950a16ec54440fb896203ea044cb97179202245d540ff8b7614bc31185ad0a3a48fc2fb83350676096c3e18bf481f70c2407d40fd90b2078c1a885ce81f73afc45285551e3e1b32079c20d018103b61db8af916b6084c5de403d882600f206bc42d049a03460809442819f038c06c80dd0f39031646a8865230e0f747cd40b183b2528ca2b40898a3a2802043c34d05aa0cba041c6070aa21232037c30d1095019e2cd8043867646d201ec9771306084c4b5401789d60302008c5930685001e0219285002a001c259861b07a2132c3588001002200f400b8027019e2a042b0808301122aa40378ff31de23ff436d8067254a00e434c803b00be021c253800502522b72044c017008600042599285004e2a042b08011000e092c7c684430401020e02184cb002a004400b80cf12e60a2a037c043000e005c01380010a7a0f440378f790db61bdc3a8859480df005c013853d07a21a32033c1fd093e478200bc03d0086000400383d11f2a01bc00b900300ce453201ec0070d62010c00a80110996186c02d883b100e490c41893ff0601005e03780071f2a010c94280150022000429e83d103f64d243a4900322e600f43ed8013233a1a6434d915d22fe4a9438382a50466005c1c4840d07dd01be0218015000e21fc009806f02a6010c003887f1f2a1ac494280150022000403684cb0c360f448a6809d0556110c17e84a7114a))) (q (ReplayFast.packedGroup 6 0xc442468057011d013e00080bb003211bc30e901d06de013c1b980d6809f02ec80e8001003211bc30e8137011e008c06b404b86e648c436f853a801f003c000805900c21294254848908620292007c00f00320a7c047848b009e02cc081848908de02ec30e901d000248c429d86df11de13c425284a91cce0c240f3817d066a51c4025813700da1ddc01390d7085222ba08dcf811ee6205c1324111a32e469c1f08fb28207003c05d804f203a527400c861d091218bc32c40b38176013c80e800f00321874244865901660386317949c8167013c05d901d0a6e00dc11f404f801e0064047848b094a0e342de8367009e01ac059835d2656375c1a087bd02221b1434081f103e6105c6c1841881671ac4323846f016603848ef807b05de02fc2fc85d881c31ac423784a30d5e47d403d92c505de17e427e40b386ce1ac42ad80b3094647d403d82ef2636105c2fc834103e213f4152893e8167180424a91df00f60bbc79a8578801f19c400740778d620bc403d406588a60e5c1f088b8801f12940ab8019000212a400788e10042016402993f717160a8497786cb1d5e0cd41788b3900ca0304497850d00d21f344308c0880cb13b42b74001895600042548308803b03543974001800e02ec070901d0a6614d42378cb50952006430e865d2852055408184e909da0b6c00e818f072a25cc11f806f00ca01640004065803202ec070901d0a6a11bc65a9429095214cc30e865d02aa040c27484ed003a063c0378973072a055c03b849900ca02cc0f28a3f00d20f5a00ec01d120e0a7c3cc85510411040e30e80bb08de038465a865d02aa407400c8103091a020c14f83948207038430e80bb08de32d432e8155203a14d4a14813100be050a070c6012762129c255946b0956129c30093b1020601ec177924f01c1040e0ad8ad481af14ec4988021089102ee30480bb0aa6035a077cc0d185630bc49a856681af12a425380d701760b6416b82d50205035e25580bb094a03bc16a82cd0a1a05b4096820d061a046c013830901ae33542c38860823704b4255830d01761294077811b147d04b625582d5017612940608a3f01de0b5c00c8b8b25c6046e184810d80d2218206bc7b502d628e44a888e701ad040e08184ab0262206a05dc10d05ae0b6408d80a1007218141ca82dd07220b5400c87650175048651c8c2519b632345da89ac82370b5c08682d50032122c5c5811b103e11c48e28830823718743028019090e043425584a905ae0b545c586590cea089c16c82d50c0a0e5406d830906a6078a086c2d705aa00644814103803211bc05b824900be2e2a077c4a50956079a06bcc0913022e1c62981d72435029606081e700d20c241bb90dc811f4b8c4b1808e80931cb44428950807f012401f8004800303040f3830900d2000486990bf1e7e435c7f08243082a2b42048c4a70952007c255924f05b211bc30e80410612132c35880cb0bad00b6018872f0a0a143c228845501b213c4052937108ee0b6400f802d006608d406b84ab096e47f41d7802f196a024416c8033047e37a419a80fb0a060ae407740fb93a2009c9af89d281df094c0778103150103be013935f1d3228ba06bd44f003e029404781550612259c013804a814b129c018847702aa120c052850f096612b41f384b507da13c416c830903ce0bfc0258335004e01b4053c901206902960aa802d00621cbc23b8483038a039425684b5014a129c0d084b302aa00c439784770906029c06b8e670081035e6f78422814f12b40aa80310e5e11dc24181c50202175c2ed86670a25029600a8035806200d400f802d0066186c2a887808083055416c8033021900c60208031025901b6a2287f700d323b44b0404ba3023e5484490dd093645e2020c0350d2e00c400f924f08ee0b6430d84f309961ac465a94d6806313cc16c8033005a00d423b801f096a1a5c0bf861b0d6232d40c7402f8c360e4c1e24025836227ea004c00909f61e5c33a86d1001213ec0ed8025005e00c473385550c1214d435b804109520e9c25581de808319d431e91fd09de20640258332806313ec3cb863d0c36018c2a881dd1dba1fc41ca8eba805f15640048e67006200bc01284fb0f2e076c020806903ba1fc4437945280d319d42ed863d0cea0d340a3881903b60024012802f1cce00c402081ab09f61e5c48c87f10202512c27784ab06121cb408d40419cce18f430d944f095201042a9836d090a02fc25140418cea04ec17882ed0ddd00c611f906f112100be73387970cea076c14b83cf0a66154a012c0090356399c3cb867503b60dfc2fd81dd0ba60f3c15c81010e360d241c98025248a37a419a834d017e4f4c2cb820d005e00c40208e9913d6280c54282611431010650389f113b20984515403193a226fc43489ba805f009c5408475147d00962fd800909f61e5c0d581dd02020d241d0837f0cea073448c8e6703b60f3c0e08025004e00bc50e81db12a21bfc30a821b008200c45c389fb14022c142d7858080831bfc10d8a5518860be459240318cea074c51b402f8b0a532423e4025801213ec3cb81dd1cce076c2fd83cf123207040d5810106920e8409a8393074a1c6c33a81cd05720dfc31e861b004a4d740bd84c901f60354397883b27fe22644a58261129900960e0864b207e4154474828b03fe1c8c077830912a2) (q (ReplayFast.packedGroup 6 0x2b9204fc65b012229945308a6714a615f40ea409da912142c02a9247037a039204dc4af000218f400c84ef1cc1024653580910135026604c8a00813728d42598a688133330460e8c9d03a6268a04bcad3166a32741308be481230264048809716fe05ac5e98c33036e004c1068c4709ca16742d68c48812f025c04d8b8d174e2db4733801317521ff431080270d29026e04b809b17de2f74009810717be2fc4310802702da1a245f9409b81e60b3c013934a812f009c04b8b67046e2f7204bc0270c76025c13e8114812f2e342d8809702821df43144097971a16c43fe86291cce07d2048c099013a19d40138091174e2db47338ba90c424acc3ec8a010b5618a426d93cb0fcd0246013809b17de399c5f886210122025a04dc2cf14c6271c733821706f2299204cc0990136103404f8027069a1b0c0528191265a012458580a929d247945a440a5974e2d1460c8cc7199247fc57186210b5e06540f08628813f026c04ec34f1469026e04c808f044a030204cc62506621a4416a834d1cce42dca2940978c4e1f6491286c7141d024610b8aae811b0cd4116945280eb04a4171405b802624ba02ac0b5257d013e184813503ce01a4053404b82ea0c22017c86d00aa00bc025802701e6013a02ac02f0096009c02a805b1be50156017804b00aa012445380750096009c31687d90f0e026c04f8ddf123d015602a87d9011901563c38d7b09d600bc02580270136027c500805529d2229c48f85711bbe187448b40758002245a017c86d0096009c017805b8f724d14316402f809601d404888670136027c04e802f00b624dc4858e1f0b5a1f642d387870be246e448d405b8096009c04f8099013a186c78f805b0c7e0b5425c91592692402a02dc04b004e027c04e929b15aa4562017c04b00ea0244433809b013e00bc29485e50be217cc90a87d9244a35ec3c3805b0dd6004c78f821b041a136417088b480b720fc04d809f013a24dc9d788d31236377c5d98914805f012c03a809110ce027c04e85a70b5216bc2dc802f126e228402d87d91c3d016e02d883f0136027c04e8d7b0f0e394446983311236377c7158915050e24a2017c0970a623c7c94e805b023215cc0174091813e02749da887880eb01d4047c013001101d67338867011a1f643db8d7b013e027449980750a5e0d3427f85a8811b24ec0254075916e37dc469406d93221dda02aca011bee236a027cf6b076637ca025c04f10e6026404e882d00aa213c41a806d104e084c140870f2416012c173406d907e013c41682c1104d01562548872809f21cc2548835009e21cc42a884f00aa19fc405404f80da2174027878b0ed221b46f9801310c5013e43988550136027c6ef804e80db249404d809f10f2215426e8e2b0eda20d430b870510da215404d809f1c561e2c3b484dd10e6186402d8097013a4dd49da85ad10c6219c42385311dba04ba025c1290095016e9b88dd680ab04a46ec404f8952213a025c4b71015012616980270b6632244b6402d838627ea007c019050d000625380008007023454040018956187423780bb0002000c00784a9005a0a3c1868310805b0b74498400f8956000c1068001095202ec237800f203a00b402484a500c6017c02a87890492136c29494530612079c19a949d0932125c95b804b16720f5c3da93f711f201b2025c0690b06161c3f79444809311bc30e800f00022fec001402d88de02ec30e800f1cfe000c000802d09da0eb42378001000612ac00780bb0c3a39fc80e802d09da1e7c20480cb00964784113803b00b6399c27484ab03ce12a4184800302960c3c02482f505f64f948b2804f004e043451f404f9f2a400c8c1917f216621c41a24049892e0122016c00f0c3a000c23791e100021e24113400f8956000c000846f0c021924007804f11d600b46e0848c809f000c255846f0c92000418686b1009e370417793350919013e00786011b6615e2016c60101b23b1435888eb05de0bcc2a0400f8956000c1e583cd23ea50c418688b0800712ac25380010952003c9fb84a50006206c0f380c1125e32f403481210612434c86e8543217d000e2438019053e013c05d84a908de187400182a125c60174016864701222042016d3f90cb1000e00c829f0002187403a92e30e7a000c32c86b10bf20bbc03d4003809e0a2410580010e7a017408092e30176003c25284a908de1874323901d1cfe20440aa808f005a0294001849525fa15da052c0bb0c8e407447780a4805b00b4451408f8ad215ac059407588de003c00c804f01760004254861d0a7e023c80e8e7f0cb24e443bb9497014a1b7c1848c75059203344a880d705fe055c24b845700e9035e17d88a5110902962bb849901c1023e29f863f0caa0e1456591f5085901b63e68705184630241158c0c80af055439780950609013e00784a5000212a405d801908de1874027824908e2023c02b901d088a14ec838820500da05ac05280b38612221c0e040a5879e1264071830528320d4a036c04f00ae003c23880010176407429d8205095201b424c83092939015e00780010952015a036c04f001e00642378249011e12a418480cc809f003c2528001095211bc052848d0c92013c0b5806d147102960078001095202ec0528057851e015a052c61d06de4072036c0c110b6318c45789230f25015e00c846f0c92) (ReplayFast.packedGroup 6 0x14cc33c84b311824f4a01dc533245a25cc01c89030ab1002600986250012005400980030c220004015401584be000c0008a031432000c4828013043600540048a888057086ca32893b036e1f6410692250e0225c400dc6c7142e16b45054015945a003619d80190309001e9168007001a038c0e481cb27de01ec2478cb50fa900360478013001a14c4a3d8512801b023c0018007245a08fc24b83530609001e00c808f0026001c06d80dd0a25001e3048555041a04642a982cd09e2000c0098007096e0034221800110620e4c17593ab178a4fb494d92fb0222022c15c801b0b9e005200dd3ab09e2115400ac0f7150203bc0409139011221dc07e400d800e182408c85530aaa1814001801305b204bc1ca813902a64a6c0069471060500360a5818b046a202417b4007801a0c2400380130135003630481190cf218c441882eb281e033a001c2d50662023c00686f902ca0ca42808455289e003491683310df2059411f8371011e003400a800306621be49168165047d00560df801300e207a2001c00303122e62001c4b7001a023c9168015092a125c24784b509564bec015818104aa0b546f48335017e000c2818253057200ec00d812f036e034200dc2d5003637a201dc02701c2248a001c61b245a0b5431f82550e3214cc3bb800d017e0cd404784f1002615444b9872f00e2041c09b85d70c9e0ae493d842d0006009c3fb8e99181500ae198888710fe062c1108117271a44ea00ac00d092a4bec04784b7001a13c41988327066a03ea006c63f245a004c30d82770056095416a87190c0e14cc298823f002a08842a88973031e042c9e981550076056425b84b5030e0604086941311824b6c1e7805724f610cc11c800d138200fc01389d0807f046c2a280971105003601f8045001a08741e1805d0a8a0abc1fa806101f202aa02ed15522b645640398f80808b009c0708c52807f0174022803f219e430c1258f3c807f01ac01f90870a32421201fc03f034e051436286a7013236b40a488fc81333fdc8468eec80d703e42618ff4808b00fc030804500d603e407580f11ded01ae0d38145258201ac053857b055600348468f74808b3f5c1ba80eb149e02bc01386a5210642841fa804480c33d1c0748061013241cc83d824b1e31018615582af2195017647a805d055e018483b90e301d202660da80a480c3018482d90051b5a424a030c0f90a32029c84a405da2a2433428c91528077010431784b31181005691683310c360b5431f82550e3214c411f85330c0e004c000821b011e09dc00a855906f6045415c82c9019a03fc01d805d074a01840db80cb024239249be84a3276607ac09e813b05e2026406286bd021e093c0d489fb0dc604a4780864b0f061b4c0b1824b04a24102062c0cd0026047a04cc015002604940628098824b251c3c88167206d048600a88c10cf2514c19a80d081ff005419882550c3648b416a863f0e32045415c85590a6208fc2998607011e20ec0c793d3118203fc01886790c5e0cd400d802701a104562ac85310a660a84a09805d27a620ea088c2c91fd2080c14e410d83121bea083c1c50f39040e2dd804281ef086c05d80f712761f646bd922505c228040818b750b76166c9d78b6a812b4b4c3bb401b866a0cc400d809505320ae40688e9927aa28aa068ca811512188c0688a89100228b2081c027169627ec27a8b7100862d9a07bc93b0fb2489450286c71435036631c8d20819f19e406785d48197032c11081b701b1032e06580d994ba0cc431f8e61002613ba065c25501ee20ec29985350c0e032c16a8a210c4a24ec3f1874b047e040c020875f28a60cd41ab82b901b2060439740d986620c8c04580d908ce08f2081c34d01fd03de16a82550c7e186c91685be8197032c1108f1e819718fc16a80cb0a62095430d81688123086404840f58c2e1f22079cccb0bea17aa070c0270b0a2a0206bd3850bb5033633182e90ab1032e10f826a817724ec3ec80270c220cb438040b382c2178c2f792f6805f00bc07b40ab805e2362054c02f0d05029e0178e76814b00bc748407d805e01f204fc02f0d750276017877a81370004264409992a2079c44986bc812f00bc1f283e101ea044489b919b026641740da82b30155002e2ad83b50c7e1a1c0c194310016105c17884fd06ce0a942f08341127e07bc0fb8275083102462d9859280cb14f404d8225014e064404b8ae50136025c54885b30132196ca2a938528660244052809d05720f4431e853d0c3239a43d687130e56246414182e10d8e096c1668aaf0176021c03283af08e61eea04bc0990cb6026c04880a5013a025c35a83d1013e066204bc0990136196c04880a5013a0ae41e88673052e02ec254911105aa0e0c04b409d81320ae404d865b012219cc5d48b0b0afa16cc73487ad0dfa2a8412c807f248a252a04cc09b0cb6024429e80a90afa02645b88b0b044a06440598aa08133026c0c8865b012202a42be80a7013a1eb439582e10bea19cc32d8091095212bc25b821b01321eac52940bb8ce618f430c81b88153029c5d480a9013614f460d8b470432089457280b385824422054c65b01220294053c6b5256e1b0c2e494e6813f445c1b283db1eb902767b58ccf16924c04573409b81360274733863d13f22994533809f0b560b141988a0f024a271a052c58b0afa)))) (q (q (ReplayFast.packedGroup 6 0x16cc5968538807b00f449d87d90092184402a815113d1015601e804904ad00f629e8047094a009c01e853d017201542d989df129237844ea40b9804e015405d403d896200f4255804913bd02ce36e8700807b00f449d87d9267e019490184ad00ad00f623c8049015a086c49d87e30e961f843bc87d9267e009c23c801b0a7a27644f680b119ce31cc0329203196e117401e88e2815f16c416f40ad8092278a055d5031405029e0238333013d025601080b7171500a60148094814b00a40a640a180521c6204fc0291271026e0148168813300a42b8409780521c52049c02905850226014860c810b184c2d140739436197c50a40718052181c189406d8c222e442ff868480cb01940368a6880df0e0c02b406580de006c535863500e2298c0328a670b5605e4a70881280cb0194039806f10822dc400d8a6b00ca24ec05d87d70fc616cc2d891b30e962c2c5c6867b09d601ec5b3941b19164d4a028c7e30e961f646bd941b180601449d7407380262e9a038c01300c901be252806480db12bc032c9f900da06b4036800514c6271c10b806514d618d40378085103901be5308a2300e6255c0eb806d138e0014531806514d618d40f38071097a015c2c5807f012205cc7a489e1148a253c03740818966015a032c06500d901ce92a806d9446298453480810eaa24ec3ec8073141e000c036808f167202243808a670b5e2782045c00300da4812044c21b240a1432039c081141e27e402380890c8601ca044cb3912761f643aa870114c602162d58a66810327e4040820d0109020604080858d8e1cac3f1893b14d1020653480c301820ce429e807d07463c7c013821b0036015c49d8a6b077a1f8c19d81090a2e15b48da874b10a629941ab81d103b216ec15485b7013d01f6013933b1c8901ee01480bc80e7298ca70829280e304a4529406580ca0014531406b87464fa41cc85fb08d208e42f340478052006c1a693b705aa1b0c33287331766000435b8086807b10d4207836107f500a61ad88890c3600a4a198cf7044a483c16594551232039c01e815902a612c425a805700d633e46868d091a0234b402384bb034e116c44a80ac80d700a490794552866246401e815300d6186c11282b90c3218740388df1088e0e6c00d8d7f01d901c625a80570c36089467b861d29fe38dc6a68da307c2203c71686c503020ea43538d81081a4382035c61b044a3ca4713403d8c36089432986190612226c45e8dff073600f40af81d71b6212ec24b93b880af01ac257805680d701ac254805680d701c452a805713f601ac51c821b0dfe49544a8812918a216ac079407180d628e40b580570dfe01c45c48c4524aa31944a885ab098d01c6035821b00e230f427a8a391442185402b86ff24aa310c4a885ab21a101c60358a390436015c37f807100f623ec6039255138231244a882170b5601ca03dc07100ae49544a8812911261d12038c06b1472185410d8b7f16de1bfc03884f500ae1c043cd871724aa2542039c1d70c261c043e687cf21a216343a1879b067e0cf421c80b100f901c62d58a0080d7001402bca3f00ae01ac0ae86110dfe24ec3ec87670e0101ae4f98a3f00e201ac51c40718026015e039821b000201c451c8073043628fc49d87d9244a27cc42d89db103e048c02b82e680e728fc03986110dfe24ec3ec8701147a16bc4ed407380e228e40018a3d00e601de255809a80e727cc51f801b12761f649128a4114121b1c1068f1f143a040c51d4071947e184437f893b268a01c43b386f480e301c451f402f8c3e24ec3eb91b30fb2489401386c726a64844021802f042213da038c9f300d7542c4e04061894a006a02bc2131381006e00d8061043601ac31b805718d22802035c01b00c214f449d87d9244a399c10d86110e0216ac19b8a01139e085c9a082e1142e0b341a6833101250186047893b0fae1f64733801b0436184452b8a7914ee29b44fe86370a5e1884a538701257631cc4fe8a6308d614ac509833112f90176308870100af190431b87af1401015647b884129d21f0200dc01b008b0d44a4484eb29221f2c95f403f90822db4380401b807e2104060820d0036009c49d87d9265a2c4c022403fa65a03041068055007e1cac3f1893a80ab0304106801b0026009c59880b2808b184438080b316d900fe36e86c71089006e009801b24b60fe40a3401ba9120d443f880e50cfa015469b85c9002624ec3ec80270c220d340b680b90e020304106893b0fb21e9400d81af0bfd006e060820d12761f64912801a807716bc60a8a00806b19bc22a866c804b12ec0124023942e16bc4eb400b940216bc4ea40058cf2001404780d7001619e400984268017001404793bd0cf250cca2a924502761644259864d004600d49e2861b0a6215d4005860e806b186c179871b0ca20bbc47794310e31008e011924328ee17eca3a4005800619e42ed82c9000a18049ce80350ab2006429f851f103100d625980050cf2001c2ed8291289e14c401a84c1007500d633c80050a6614c446080070c62181c9fa82f10945001600c801302760c1c0f384a90aaa04d42a98679010a000c08c922d0c3600d401f85fd033e056c09780a101a6494490c80c7000a408481f8f15099a40ba01fc5550aa619e404281190c3612cc1b68e5b178a18c400384a300ee031a01dc03b0a62) (q (ReplayFast.packedGroup 6 0x2342d5833100ca18e4004801105320ae49d5821b066a016a008c06d0c7e00441448009063e00a4216864f0016000c046804904b609e42e9406d800601cc00882b90016002419a80478c6e4fdc023805ba352008a008c00b04b60024001808d27ee16ac29680490131002675f834b0592095407280650cf601ec0368013011a0024009867b0ba6172c256828e801318e4004805b0021026646585f680130024055408d801229ea027c009009d0056004801480b7002402d408b80122582034c00900d1020e0048a8080fb0024223407780125042039c009125d01b6004892c80d7002443d4067801204aa030c00911510176004851080ab0024117405180122402026c0091cf101260048c90808f00246084043801221d201fc009166500f60048b96807700244e8402f8012293a016c00914e500ae00489ea804f00245d1402580122cfa011c0091459007e0048a18803b0024544401b8012280a00bc00915b9003e0048a5c80172a14004c00f0016002450289ef003600244fd89f1038e0192004c00f002e006c016800b003a18940118025001e005c00d802d0016002400e802302b648b449d87d72366009c5088a1b107a285c097801f05b200ac298809a805701cc27a8064804f005c007893b0fb24894363820d0ab20dec99f802714be11740324027801e005c016800b12761f6491286c7041a007401185550c1214a478f820f04ee1f7c3b187d7004e189430f852b005628ac51493d5011a1592015c93b0fb2489499e871d111a1cc40219211099e52c40ce86f0804724ec3ec92250046328436389e9041a3c7c4ec89ed0206279a004c93b0fb2489430880090e3e2c4c024802a801700b400d8017001e0074001802f00161c942d785b51499002e001864312761f8c3a587e10ef21f5c8d987d9267e4894013806b00ae019422e923306f601341be929d0016049c01e85af007628ac4358a8714e20b440588ce5077a0cf419f80a8807b27a44f689e31a2e279a017c017000600b4017808b13be16bc52d402f85aa005c001863f005a24ec3ec9225036e2c4c595820d05ce048c80e8dcf0a6a020c32b8848805b006c00b802d036e0834286893b00ba1f62016c00f0176005c00d893b0fb248949a286110436207c0458123005a03640324025894e01da00dc013002f00bc00b800f14fa009c19b8ce70036129428d401b804e003c017801b057e00bc3e0401b802e00bc4f285af14f1005e0078017005e29f200bc017005e29e200bc01b002e00bc509867b005e00fc5134017803619ec01388f1268a00bc04c807b09b6005c032820d00da50d43d7401b805e29b401388f10fae46cc9a2802f00360094509833105aa01940d18fa6804b00bc513833b2782019200dc027005e146c673400f811e006c31e8047004a13a41a8803d0182003c112403da912027c92380df066602d40724025811e011c01e893b0fb2489400d8001004900f600d800112764d14308806501b2023c00d8b3109da029a00ec051011e274c028803d0006007201ec06500c200f427a84dd00aa014400e830b1c3e238c3fb83b90fb21f8421d82b50f0e1de472a80f90352019c1f884d309ae11b40c992af104a0272033d2051389018601e861f0c6a009c4e785ed1371015601e8515080a26e44e185b52381007601789cb1376007449d87d9244a26f4024c6c7041a012200ec055137600f428a821b137a018430f8547238249741068123036e20a44e785af13723c7c00e812e80c3006c4e94055937626f4013862d0fb24894363820d074606da01ec03d00a300bc4e5404980fa06da01ec013139100be0288049004e24ec3ec87a5007a08347b5802f18de009c11d893b0fb200bc30885b1161a02ca024c03d004e24ec3ec87a5041a02bc7b5802f149900f6060802f8c22009c49d87d9267e012402b802f00a2006c0329203056e394c65c8700805f00bc000802f007a136c04c821a807b014449d87d9244a00f402a86c7042e4cfc024805700ca480c00d8adf12761f6401e8055244a0184363821702da05e44e74061807a24ec3ec922500aa1b1c10b805110250156017800112761f6499f804900ae0194901816d00362fa45f585ab2a122312028c001005d012625a84a7007a24ec3ec87a5004e00bc312805109d60d6404c830900aa4aa475f837b23ee0124358809280ab48949ae8823267a085c55a4051894e189400d821b007a009c18485df03ce04d429e85ab0b0e4d7481a403f92761f8c3a58c03268e010a01ec03f140216ac49d9345007a019201fca010b5600bc2758099007d01260f682951d7d00fe49d87d90c22000401f403d8c2203644fd402f80c2145402489d500c2014449d87d9015a18ec2108055007a0ccc276809f0a2a012401389d9105627b4908802f00ce145a056c03d00c2145402489d680a3018428a8049007a275c03085150092006c4f680610a2a012401e893b0fb2184400d867704361c042d589d512761f6491280610a2a012416786c70fda01444ec4061815a018429e833680c300f449d87d723661f6405c80bd0432018430886770e0235ec03289d7059e27644f683c728b902f601e893b0fb21844252803e817324ec3ec92250f4a009c7b585490be60b845004055804e0304106823b12761f6491287a5007a01542a485f305c22c1c3be8c8e80ab) (ReplayFast.packedGroup 5 0x2d042d7800a804b00940028025004e1294255808b0052014c02c81e700d201040188037061201dc0238f3e80830094013802900be0e72018c06903ce00c2014c029004900c618490d8804f00940138029903e129425584a7000200cc0348011005200ac017802d003a16d42c49404805300bc02d802c804f009400093fb0062009c2988dcf0aad009e9fd84ab00810096254802509da000402a808d003600ac017821900ca18e426d8027009d0096254801b00024fdc01580110066023423785b3043215340124027894e00a2012c04d0de9005e01380250426005a027c6130365012e25a804e80930f9402b404780fe015a022c58b00ad00fe1f18056807b088404a40398c0601c201bc4ed28cd00d627085dc802b0054039403380d6129402440298702015a010c6c7003d004633a85db011e01940108e67002219d401a8037006618c418380290072295c01e8045025200fc4958a10808b25344a38977058e263a01fd05703a60b3c5e6403d97fa0ffc4d54039843618e401c8215007a2a544a38aef157216cc07a403d843618e401e803f16362f3c042898a807f0b3c36387270eb200fc59e905712f500fe2d99301007e26c201eca1119be1dfc5a94039843600e410b804514222954167803d05ca25d2022c5ab0c7200fc948894c807f18e407a8a21039e391a01cc5ab043618e44a38039059e00f482b8a8e8073284407a8aac805319d40088631060e1bb410d80650c72399c4fd86ab1402252c01c8029010100e65528b0f178e2dca014c639007211ac014857d28b500e65108b09010a2a7a019c033006f0b2400c925b035500d600084a9006702347338011001601f4024803323c9008601080450cea174c2e685db02ee1fc2019c08300720232010c675011e499c33280a50cae269c01f80330042407c043402187f219d41a6803524ce19940728101006e1ddc2168021020a0b5418e83050942257456583b1097a012a01fc675069a499c332808f1cce18f413787c303361acc08e803e808b023c198925a807f4824044403d84321b1c39387210ed24bfc167813e807315fc01d402989be1eaa008c045095e00bc257806500160fcc257800b0026023425693250f8e015c00880830b7215f40a740118016015c29e87c7264a129403285b9010615f4008804500c205c401e8219007d004602b9325010615f403284a50a0e34dc29e80190012025c06a889d00c20ea4381400980020cc4008803905320ae40148009066a002c0018073008d016e22d805680730834014800b00060234017858d001d00a601483310006496c97982dd02261ddc01c80b700c610aa014c00b0006))) (q (ReplayFast.packedGroup 4 0x2c009802504360114500816f00de27da007c045001d000600080130e11000600b86790001005e3188000802b12dc0004013895e0002002c0050001003e0378196801b000400289fc801712cc0004007809206ea001c12900ea01e2000c0250046000400d802b0022007400b800e80030044000805d003600cc001801f001a0072001c007000616d40154003800600ba003c0150007000c04685ab0015000e009804b0016009c91685fb0032006c0088003007a001c01487fb244a0084106829f1e3e165c2ac823f10624f4c3f9923528a500a60138003003e009c0088003245a17ec00c803d02b60074011833b008620c401c8cb5283e020a013c0170036004400e80230056003e00f8285007500060008064801301142e340018002007400780090066000c046800b0b56009c0c6863f0662024c309804d0fd21e1426a802c8013002416a85e904b6009c0c68003011a002c01785ab0069009e00492ee802f006c0138029006600440268017001616bc01540178c2e00943828ccb103a1dac2fa820d002e0a6c23f4029806601f40148067103900a6008804c804f006c01980250056014401d8011003a18d4013808d012212d4022402785aa006c01580230076004400e8027066a514c31f80c90146194411f85310141009e31a86170066) (q (ReplayFast.packedGroup 2 0x86c0008017001a295c95d895b026a160c001903f007e001a004c013004a0044006821b001e296c65c85ab00122712007c00d001e273c03785ab097e0192007c025043601140078661002a4d6a00bc025001a288451389bf042e002c0378a2b1bca0192006c00d1375001e0eb8481297e4cfc003400d801a) (ReplayFast.packedGroup 0 0x58005002a0094004801314da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39055 : (runProg 6 (evenMask 217) (s39055,get4 s39055 0) p39055).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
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
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h28 h30 h64 h78 h84 h87 h90 h91 h96 h104 h107 h108 h109 h116 h117 h118 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s39055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3886,(R (R Z6996 u28 28) u104 104),(R u1 Z3 1)⟩,⟨(R u65 Z849 65),(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1898,(R Z5582 u117 117),Z1898,Z1898⟩,⟨(R u121 Z2958 121),(R Z6311 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z162,(R Z4136 u84 84),(R Z7217 u28 28),Z162⟩,⟨(R Z1097 u30 30),(R (R Z5049 u14 14) u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2162 u44 44),Z5732,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3319,Z6532,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z363 71),Z4496,(R Z7512 u28 28),(R u71 Z363 71)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z5192 u84 84),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R Z2426 u43 43),Z5962,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3519,Z6735,Z3519,Z3519⟩⟩,⟨⟨(R u108 Z588 108),(R Z4792 u90 90),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u108 Z588 108)⟩,⟨Z1724,(R Z5356 u90 90),Z1724,Z1724⟩,⟨Z2674,Z6114,Z2674,Z2674⟩,⟨Z3713,(R Z6827 u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4042,(R Z7051 u116 116),(R u65 Z22 65)⟩,⟨Z909,(R (R (R Z4981 u14 14) u78 78) u96 96),Z909,Z909⟩,⟨Z1945,(R (R Z5631 u96 96) u109 109),Z1945,Z1945⟩,⟨(R u57 Z3020 57),Z6354,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4231,(R Z7290 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1128 u118 118),(R (R (R Z5080 u84 84) u90 90) u109 109),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u107 Z2233 107),(R Z5767 u109 109),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3357,Z6572,Z3357,Z3357⟩⟩,⟨⟨Z436,(R Z4644 u109 109),(R Z7578 u28 28),Z436⟩,⟨Z1485,(R (R Z5243 u96 96) u117 117),Z1485,Z1485⟩,⟨(R u108 Z2481 108),Z5996,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3563,Z6755,Z3563,Z3563⟩⟩,⟨⟨(R Z651 u109 109),Z4867,(R (R Z7825 u104 104) u116 116),(R Z651 u109 109)⟩,⟨Z1755,(R (R Z5378 u90 90) u117 117),Z1755,Z1755⟩,⟨Z2735,Z6176,Z2735,Z2735⟩,⟨Z3763,(R Z6858 u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4072 u14 14) u78 78) u96 96),Z7082,(R u1 Z38 1)⟩,⟨Z971,(R (R Z5001 u14 14) u78 78),Z971,Z971⟩,⟨(R u7 Z1993 7),Z5667,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z3181 62),(R Z6396 u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4312 u90 90),(R Z7409 u116 116),(R u7 Z305 7)⟩,⟨Z1193,(R Z5132 u84 84),Z1193,Z1193⟩,⟨(R u108 Z2285 108),(R (R Z5819 u109 109) u117 117),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3415,Z6644,Z3415,Z3415⟩⟩,⟨⟨(R Z515 u43 43),(R Z4716 u117 117),Z7622,(R Z515 u43 43)⟩,⟨Z1568,Z5276,Z1568,Z1568⟩,⟨Z2573,Z6032,Z2573,Z2573⟩,⟨Z3614,Z6784,Z3614,Z3614⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4909 u14 14) u78 78) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1790 u43 43),(R Z5410 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2840,Z6212,Z2840,Z2840⟩,⟨Z3820,Z6889,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4097 u14 14) u78 78),(R Z7156 u116 116),(R u65 Z70 65)⟩,⟨Z1038,(R (R (R Z5029 u14 14) u78 78) u109 109),Z1038,Z1038⟩,⟨(R Z2053 u56 56),Z5701,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R Z3233 u64 64),(R Z6456 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4420,Z7461,(R u71 Z329 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5165 u84 84) u109 109),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2356 62),Z5845,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3469,(R Z6712 u116 116),Z3469,Z3469⟩⟩,⟨⟨Z557,(R (R Z4749 u14 14) u78 78),(R Z7716 u116 116),Z557⟩,⟨(R u1 Z1666 1),(R Z5309 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2623,Z6074,Z2623,Z2623⟩,⟨Z3661,Z6806,Z3661,Z3661⟩⟩,⟨⟨Z783,(R (R (R Z4929 u14 14) u78 78) u109 109),Z783,Z783⟩,⟨Z1831,(R Z5538 u117 117),Z1831,Z1831⟩,⟨(R u57 Z2937 57),Z6260,(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨Z3863,(R Z6936 u28 28),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3974 u14 14) u78 78),(R Z7020 u116 116),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R (R Z4967 u14 14) u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5596 u96 96),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2962 121),Z6318,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z166,(R Z4148 u84 84),(R (R Z7255 u28 28) u116 116),Z166⟩,⟨Z1105,(R (R Z5056 u14 14) u78 78),Z1105,Z1105⟩,⟨(R u108 Z2175 108),Z5737,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3323,(R Z6540 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z386 u104 104),Z4528,(R Z7520 u116 116),(R Z386 u104 104)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5198 u90 90),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u107 Z2434 107),Z5970,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3525,Z6739,Z3525,Z3525⟩⟩,⟨⟨(R u108 Z592 108),(R Z4818 u109 109),(R Z7780 u116 116),(R u108 Z592 108)⟩,⟨Z1735,(R Z5362 u90 90),Z1735,Z1735⟩,⟨Z2681,Z6122,Z2681,Z2681⟩,⟨Z3737,(R Z6837 u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4052 u14 14) u78 78) u84 84),Z7061,(R u65 Z26 65)⟩,⟨(R Z915 u90 90),(R (R (R Z4986 u14 14) u78 78) u96 96),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5646 u96 96),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6366,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z247,(R Z4240 u117 117),(R Z7305 u116 116),Z247⟩,⟨(R u7 Z1139 7),(R (R Z5086 u84 84) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5772,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3375,Z6592,Z3375,Z3375⟩⟩,⟨⟨Z456,Z4651,(R Z7590 u28 28),Z456⟩,⟨Z1496,(R Z5254 u117 117),Z1496,Z1496⟩,⟨Z2507,Z6004,Z2507,Z2507⟩,⟨Z3569,(R Z6759 u104 104),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z713 7),Z4888,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1759,(R (R Z5392 u90 90) u109 109),Z1759,Z1759⟩,⟨Z2745,Z6184,Z2745,Z2745⟩,⟨Z3780,(R Z6867 u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4080 u14 14) u78 78),Z7096,(R u1 Z42 1)⟩,⟨Z977,(R (R Z5006 u14 14) u78 78),Z977,Z977⟩,⟨Z1998,(R (R Z5683 u109 109) u117 117),Z1998,Z1998⟩,⟨(R u126 Z3198 126),Z6408,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z312 7),Z4384,(R Z7421 u116 116),(R u7 Z312 7)⟩,⟨(R u120 Z1224 120),(R Z5138 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 Z2294 108),(R (R Z5824 u109 109) u117 117),(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3427,(R Z6654 u104 104),Z3427,Z3427⟩⟩,⟨⟨Z520,(R (R Z4734 u14 14) u78 78),Z7637,Z520⟩,⟨(R Z1579 u27 27),(R (R Z5288 u109 109) u117 117),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2582,Z6042,Z2582,Z2582⟩,⟨Z3618,(R Z6791 u116 116),Z3618,Z3618⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4914 u14 14) u78 78) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u107 Z1799 107),(R Z5417 u90 90),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u120 Z2856 120),Z6224,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3825,Z6893,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4104 u14 14) u78 78),(R Z7170 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,(R (R (R Z5034 u14 14) u78 78) u109 109),Z1049,Z1049⟩,⟨Z2083,(R Z5709 u109 109),Z2083,Z2083⟩,⟨Z3257,Z6472,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z335 7),(R Z4432 u96 96),(R Z7472 u116 116),(R u7 Z335 7)⟩,⟨(R u91 Z1368 91),(R (R Z5171 u84 84) u109 109),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u126 Z2386 126),Z5855,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3488,Z6717,Z3488,Z3488⟩⟩,⟨⟨Z575,(R Z4756 u84 84),(R (R Z7739 u28 28) u116 116),Z575⟩,⟨(R u65 Z1689 65),(R Z5334 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2651,(R Z6082 u104 104),Z2651,Z2651⟩,⟨Z3668,Z6810,Z3668,Z3668⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R (R Z4933 u14 14) u78 78) u117 117),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1848,(R Z5547 u117 117),Z1848,Z1848⟩,⟨(R u57 Z2941 57),(R Z6276 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3873,(R Z6954 u104 104),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3980 u84 84),(R Z7036 u116 116),(R u1 Z14 1)⟩,⟨Z873,(R (R Z4972 u14 14) u78 78),Z873,Z873⟩,⟨Z1928,(R Z5610 u96 96),Z1928,Z1928⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6332 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4170 u84 84),Z7266,(R Z190 u84 84)⟩,⟨Z1113,(R (R Z5065 u84 84) u109 109),Z1113,Z1113⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5746,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3331,(R Z6548 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R u1 Z398 1),Z4548,(R Z7544 u116 116),(R u1 Z398 1)⟩,⟨Z1464,(R Z5203 u90 90),Z1464,Z1464⟩,⟨(R u107 Z2446 107),Z5978,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3531,(R Z6743 u104 104),Z3531,Z3531⟩⟩,⟨⟨Z618,(R (R Z4834 u96 96) u117 117),(R Z7806 u116 116),Z618⟩,⟨Z1743,(R Z5367 u90 90),Z1743,Z1743⟩,⟨(R Z2689 u56 56),Z6144,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3752,(R (R Z6843 u28 28) u104 104),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4057 u14 14) u78 78) u90 90),Z7069,(R u65 Z30 65)⟩,⟨Z924,(R (R Z4991 u14 14) u78 78),Z924,Z924⟩,⟨(R (R Z1976 u104 104) u118 118),Z5653,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R (R Z3119 u116 116) u123 123),Z6376,(R (R Z3119 u116 116) u123 123),(R (R Z3119 u116 116) u123 123)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4266 u90 90),Z7334,(R Z271 u14 14)⟩,⟨(R u7 Z1146 7),(R Z5108 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z5778,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3382,(R Z6610 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4676,(R (R Z7595 u28 28) u116 116),(R (R Z487 u78 78) u90 90)⟩,⟨(R u126 Z1535 126),(R Z5264 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2535 121),Z6018,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3593,Z6766,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z720 7),(R Z4894 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1763,(R Z5398 u90 90),Z1763,Z1763⟩,⟨(R u62 Z2789 62),(R Z6194 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3799,(R (R Z6876 u104 104) u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4084 u14 14) u78 78),(R Z7116 u116 116),(R u65 Z62 65)⟩,⟨Z986,(R (R Z5011 u14 14) u78 78),Z986,Z986⟩,⟨(R u71 Z2021 71),(R Z5689 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3203 126),Z6424,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4396,(R Z7444 u28 28),(R u7 Z317 7)⟩,⟨(R u57 Z1244 57),(R Z5146 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2310,(R Z5830 u109 109),Z2310,Z2310⟩,⟨Z3437,Z6672,Z3437,Z3437⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z4739 u14 14) u78 78),(R Z7662 u104 104),(R u107 Z526 107)⟩,⟨(R u91 Z1598 91),Z5293,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2596,Z6050,Z2596,Z2596⟩,⟨Z3633,(R Z6796 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z768,(R (R (R Z4919 u14 14) u78 78) u84 84),Z768,Z768⟩,⟨Z1818,Z5522,Z1818,Z1818⟩,⟨(R u120 Z2913 120),Z6236,(R u120 Z2913 120),(R u120 Z2913 120)⟩,⟨Z3837,Z6898,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4114 u14 14) u78 78),Z7185,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1073 u87 87) u117 117),(R (R (R Z5038 u14 14) u78 78) u117 117),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u121 Z2117 121),Z5715,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3263 u123 123),(R Z6486 u116 116),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4455 u96 96) u117 117),Z7490,(R u7 Z339 7)⟩,⟨(R u91 Z1373 91),(R Z5176 u84 84),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2401,(R Z5865 u117 117),Z2401,Z2401⟩,⟨Z3501,(R Z6721 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z580,(R Z4767 u84 84),(R Z7745 u28 28),Z580⟩,⟨(R u65 Z1698 65),(R (R (R Z5344 u90 90) u96 96) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z6094 u116 116),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,⟨Z3690,Z6815,Z3690,Z3690⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z4939 u14 14) u78 78) u90 90) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,(R Z5561 u109 109),Z1871,Z1871⟩,⟨(R u57 Z2945 57),Z6294,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3877,(R Z6969 u116 116),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4006,(R Z7043 u28 28),(R u1 Z18 1)⟩,⟨Z882,(R (R Z4977 u14 14) u78 78),Z882,Z882⟩,⟨Z1934,(R (R Z5626 u96 96) u109 109),Z1934,Z1934⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6344 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4187 u84 84),(R Z7273 u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1124 u118 118),(R Z5072 u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z5762 u109 109),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3351,(R Z6560 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z422 65),(R Z4624 u109 109),(R Z7564 u116 116),(R u65 Z422 65)⟩,⟨(R Z1472 u30 30),Z5224,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2463,Z5988,Z2463,Z2463⟩,⟨Z3546,Z6749,Z3546,Z3546⟩⟩,⟨⟨Z625,Z4847,Z7816,Z625⟩,⟨Z1750,(R (R Z5374 u90 90) u109 109),Z1750,Z1750⟩,⟨Z2722,(R Z6162 u116 116),Z2722,Z2722⟩,⟨Z3757,Z6849,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4065 u14 14) u78 78),Z7075,(R u65 Z34 65)⟩,⟨(R Z942 u27 27),(R (R Z4996 u14 14) u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u7 Z1986 7),Z5661,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6384 u104 104),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4292 u90 90),(R Z7375 u116 116),(R Z294 u78 78)⟩,⟨Z1182,(R (R (R Z5123 u84 84) u96 96) u117 117),Z1182,Z1182⟩,⟨(R u108 Z2279 108),(R Z5785 u117 117),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3388,Z6628,Z3388,Z3388⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4692,Z7612,(R (R Z491 u78 78) u90 90)⟩,⟨Z1556,Z5271,Z1556,Z1556⟩,⟨(R u121 Z2548 121),Z6028,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3608,Z6779,Z3608,Z3608⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4904 u14 14) u78 78) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1768,(R (R Z5404 u90 90) u117 117),Z1768,Z1768⟩,⟨Z2825,Z6202,Z2825,Z2825⟩,⟨Z3805,Z6885,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4093 u14 14) u78 78),Z7146,(R u65 Z66 65)⟩,⟨(R Z996 u28 28),(R (R Z5016 u14 14) u78 78),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2035,(R Z5694 u117 117),Z2035,Z2035⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z6444 u116 116),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4405 u117 117),(R (R Z7448 u28 28) u104 104),(R u71 Z322 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5152 u84 84),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2320,(R Z5837 u109 109),Z2320,Z2320⟩,⟨Z3445,(R Z6688 u104 104),Z3445,Z3445⟩⟩,⟨⟨Z546,(R (R Z4744 u14 14) u78 78),(R Z7676 u116 116),Z546⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5301,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6062 u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3645,(R Z6801 u104 104),Z3645,Z3645⟩⟩,⟨⟨Z778,(R (R (R Z4924 u14 14) u78 78) u96 96),Z778,Z778⟩,⟨Z1824,(R Z5528 u117 117),Z1824,Z1824⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),Z6248,(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩,⟨Z3859,Z6909,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4119 u14 14) u78 78),Z7195,Z141⟩,⟨Z1077,(R (R (R Z5043 u14 14) u78 78) u117 117),Z1077,Z1077⟩,⟨Z2136,(R Z5727 u109 109),Z2136,Z2136⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6508,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4474,(R Z7499 u116 116),(R u7 Z343 7)⟩,⟨(R u91 Z1381 91),(R Z5182 u84 84),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2411,Z5954,Z2411,Z2411⟩,⟨Z3509,(R Z6729 u116 116),Z3509,Z3509⟩⟩,⟨⟨Z584,Z4779,(R (R Z7752 u28 28) u116 116),Z584⟩,⟨(R u65 Z1704 65),(R (R Z5350 u90 90) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2665 u123 123),Z6104,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3696,(R Z6819 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z4944 u14 14) u78 78) u90 90) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1893,Z5566,Z1893,Z1893⟩,⟨(R u121 Z2950 121),Z6302,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3881,(R Z6990 u116 116),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3918,(R (R Z6999 u28 28) u116 116),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4950 u14 14) u78 78) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1919 u109 109),(R Z5583 u117 117),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2959 121),(R Z6312 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z163,(R (R Z4140 u84 84) u96 96),(R Z7225 u116 116),Z163⟩,⟨(R Z1098 u30 30),(R (R Z5050 u14 14) u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u108 Z2164 108),Z5733,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3320,(R Z6534 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z365 71),(R Z4500 u117 117),Z7513,(R u71 Z365 71)⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R Z5195 u90 90) u96 96),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R Z2427 u43 43),Z5964,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3521,Z6736,Z3521,Z3521⟩⟩,⟨⟨Z589,(R Z4793 u90 90),(R (R Z7766 u28 28) u116 116),Z589⟩,⟨Z1726,(R Z5357 u90 90),Z1726,Z1726⟩,⟨Z2675,Z6116,Z2675,Z2675⟩,⟨Z3715,(R Z6829 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4046,Z7053,(R u65 Z23 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R (R Z4983 u14 14) u78 78) u96 96) u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1949,(R Z5636 u96 96),Z1949,Z1949⟩,⟨(R u57 Z3029 57),Z6356,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4232,(R Z7292 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5081 u84 84) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R u107 Z2241 107) u123 123),Z5768,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3359,Z6576,Z3359,Z3359⟩⟩,⟨⟨Z440,(R Z4646 u109 109),(R Z7586 u116 116),Z440⟩,⟨Z1487,Z5247,Z1487,Z1487⟩,⟨(R u108 Z2487 108),Z5998,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3564,Z6756,Z3564,Z3564⟩⟩,⟨⟨Z705,(R (R Z4879 u109 109) u117 117),(R Z7830 u116 116),Z705⟩,⟨Z1756,(R Z5380 u90 90),Z1756,Z1756⟩,⟨Z2740,Z6178,Z2740,Z2740⟩,⟨Z3764,(R Z6861 u116 116),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4074 u14 14) u78 78),Z7084,(R u1 Z39 1)⟩,⟨Z973,(R (R Z5002 u14 14) u78 78),Z973,Z973⟩,⟨(R u7 Z1995 7),(R Z5668 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z3191 62),Z6398,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4372 u96 96),Z7411,(R u7 Z306 7)⟩,⟨(R Z1205 u56 56),(R Z5133 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u108 Z2286 108),(R Z5821 u109 109),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3422,(R Z6646 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R Z4720 u117 117),(R (R Z7625 u104 104) u116 116),(R (R Z517 u27 27) u43 43)⟩,⟨Z1569,(R Z5285 u109 109),Z1569,Z1569⟩,⟨Z2576,Z6034,Z2576,Z2576⟩,⟨Z3615,Z6786,Z3615,Z3615⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4910 u14 14) u78 78) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1791 u43 43),(R Z5411 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2843,(R Z6214 u104 104),Z2843,Z2843⟩,⟨Z3822,Z6890,Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4099 u14 14) u78 78),(R Z7158 u104 104),(R u65 Z71 65)⟩,⟨Z1044,(R (R (R Z5030 u14 14) u78 78) u109 109),Z1044,Z1044⟩,⟨(R Z2054 u56 56),(R Z5703 u117 117),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R Z3234 u64 64),Z6460,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4422 u96 96),Z7465,(R u71 Z331 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5166 u84 84) u109 109),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2360 62),Z5846,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3470,Z6713,Z3470,Z3470⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4750 u14 14) u78 78),(R (R Z7725 u104 104) u116 116),(R (R Z570 u28 28) u44 44)⟩,⟨(R u1 Z1672 1),(R Z5328 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,Z6076,Z2632,Z2632⟩,⟨Z3663,Z6807,Z3663,Z3663⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4930 u14 14) u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1834,Z5540,Z1834,Z1834⟩,⟨(R u57 Z2938 57),Z6264,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3864,(R Z6941 u104 104),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3975 u14 14) u78 78),(R Z7025 u116 116),(R u1 Z11 1)⟩,⟨Z859,(R (R Z4968 u14 14) u78 78),Z859,Z859⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5597 u96 96),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2963 121),Z6324,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z180,(R Z4152 u84 84),Z7259,Z180⟩,⟨Z1107,(R (R Z5060 u84 84) u96 96),Z1107,Z1107⟩,⟨(R u108 Z2177 108),(R Z5739 u117 117),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3324,(R Z6542 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z387,Z4531,(R (R Z7529 u28 28) u116 116),Z387⟩,⟨Z1447,(R (R Z5200 u90 90) u109 109),Z1447,Z1447⟩,⟨Z2435,Z5972,Z2435,Z2435⟩,⟨Z3527,Z6740,Z3527,Z3527⟩⟩,⟨⟨Z593,(R Z4822 u117 117),(R (R Z7789 u104 104) u116 116),Z593⟩,⟨Z1738,(R Z5363 u90 90),Z1738,Z1738⟩,⟨Z2682,Z6124,Z2682,Z2682⟩,⟨Z3738,(R Z6840 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4053 u14 14) u78 78),Z7062,(R u65 Z27 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R (R Z4987 u14 14) u78 78) u96 96) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z5648 u96 96) u117 117),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6368,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z268 u14 14),Z4248,Z7309,(R Z268 u14 14)⟩,⟨(R u7 Z1141 7),(R (R Z5087 u84 84) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z5773,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3376,(R Z6596 u116 116),Z3376,Z3376⟩⟩,⟨⟨Z460,Z4654,(R Z7591 u28 28),Z460⟩,⟨Z1497,Z5258,Z1497,Z1497⟩,⟨(R u57 Z2509 57),Z6008,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3570,Z6761,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z714 7),(R Z4890 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1760,(R (R Z5395 u90 90) u109 109),Z1760,Z1760⟩,⟨(R u62 Z2777 62),Z6186,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3782,Z6868,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4081 u14 14) u78 78),(R Z7097 u28 28),(R u1 Z43 1)⟩,⟨Z980,(R (R Z5007 u14 14) u78 78),Z980,Z980⟩,⟨(R u71 Z2016 71),(R Z5685 u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3199 126),(R Z6410 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4390 u109 109),Z7422,(R u7 Z314 7)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R Z5140 u84 84) u109 109),(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨Z2299,(R Z5826 u109 109),Z2299,Z2299⟩,⟨Z3428,(R Z6656 u104 104),Z3428,Z3428⟩⟩,⟨⟨(R u91 Z522 91),(R (R (R Z4735 u14 14) u78 78) u90 90),(R Z7641 u116 116),(R u91 Z522 91)⟩,⟨(R u91 Z1591 91),(R Z5290 u109 109),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2584,Z6044,Z2584,Z2584⟩,⟨Z3619,Z6793,Z3619,Z3619⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4915 u14 14) u78 78) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u107 Z1805 107),(R Z5509 u96 96),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u120 Z2857 120),(R Z6226 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3830,Z6894,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4105 u14 14) u78 78) u117 117),(R Z7172 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1054,(R (R (R Z5035 u14 14) u78 78) u109 109),Z1054,Z1054⟩,⟨(R u57 Z2089 57),Z5711,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3258 u123 123),(R Z6476 u104 104),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4448 u96 96),(R (R Z7481 u104 104) u116 116),(R u7 Z336 7)⟩,⟨(R u91 Z1369 91),(R Z5172 u84 84),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u126 Z2388 126),(R Z5858 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3489,Z6718,Z3489,Z3489⟩⟩,⟨⟨(R u108 Z576 108),(R Z4762 u84 84),(R Z7741 u28 28),(R u108 Z576 108)⟩,⟨(R u65 Z1692 65),(R Z5335 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2652,(R Z6084 u104 104),Z2652,Z2652⟩,⟨Z3675,Z6811,Z3675,Z3675⟩⟩,⟨⟨(R Z809 u96 96),(R (R Z4935 u14 14) u78 78),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u108 Z1853 108),Z5550,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z2942 57),Z6284,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3874,(R Z6957 u116 116),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3984,Z7037,(R u1 Z15 1)⟩,⟨Z875,(R (R Z4973 u14 14) u78 78),Z875,Z875⟩,⟨Z1929,(R Z5611 u96 96),Z1929,Z1929⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6338,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4172 u84 84),(R Z7267 u104 104),(R Z191 u84 84)⟩,⟨Z1114,(R Z5066 u84 84),Z1114,Z1114⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z5748 u117 117),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3333,(R (R Z6550 u28 28) u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z415 65),Z4552,(R Z7547 u104 104),(R u65 Z415 65)⟩,⟨(R Z1469 u30 30),(R (R Z5204 u90 90) u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2451 u109 109),Z5980,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3534,Z6745,Z3534,Z3534⟩⟩,⟨⟨(R Z620 u14 14),Z4842,(R (R Z7810 u104 104) u116 116),(R Z620 u14 14)⟩,⟨Z1744,(R Z5368 u90 90),Z1744,Z1744⟩,⟨(R Z2691 u56 56),Z6148,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3753,(R Z6845 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4058 u14 14) u78 78) u90 90),Z7070,(R u65 Z31 65)⟩,⟨(R Z938 u27 27),(R (R Z4992 u14 14) u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1977,(R Z5655 u109 109),Z1977,Z1977⟩,⟨Z3124,Z6378,Z3124,Z3124⟩⟩,⟨⟨Z285,(R Z4272 u90 90),(R (R Z7360 u28 28) u116 116),Z285⟩,⟨(R u7 Z1148 7),(R Z5109 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z5781,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3384,(R Z6612 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R Z488 u78 78),(R Z4679 u117 117),(R Z7596 u28 28),(R Z488 u78 78)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z5266,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u121 Z2541 121),Z6020,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3595,Z6767,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z722 7),Z4897,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1764,(R Z5401 u90 90),Z1764,Z1764⟩,⟨(R u62 Z2790 62),(R Z6196 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3800,(R Z6881 u116 116),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4089 u14 14) u78 78) u109 109),(R Z7130 u28 28),(R u65 Z63 65)⟩,⟨Z989,(R (R (R Z5013 u14 14) u78 78) u109 109),Z989,Z989⟩,⟨(R u71 Z2022 71),Z5691,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3205 126),Z6428,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4399,(R Z7445 u28 28),(R u71 Z318 71)⟩,⟨(R u57 Z1245 57),(R (R Z5149 u84 84) u109 109),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2316,(R Z5831 u109 109),Z2316,Z2316⟩,⟨Z3439,(R Z6680 u104 104),Z3439,Z3439⟩⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R (R Z4740 u14 14) u78 78),Z7664,(R u107 (R u91 Z529 91) 107)⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z5294 u117 117),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6052,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3641,Z6797,Z3641,Z3641⟩⟩,⟨⟨Z775,(R (R (R Z4920 u14 14) u78 78) u84 84),Z775,Z775⟩,⟨Z1819,(R Z5524 u109 109),Z1819,Z1819⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),Z6238,(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩,⟨Z3840,(R Z6899 u116 116),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4115 u14 14) u78 78),Z7189,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1074 u117 117),(R (R Z5040 u14 14) u78 78),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u121 Z2119 121),Z5716,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3291 126),(R Z6488 u116 116),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4464 u96 96),(R Z7491 u28 28),(R u7 Z340 7)⟩,⟨(R u91 Z1375 91),(R Z5177 u84 84),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2403,(R Z5871 u117 117),Z2403,Z2403⟩,⟨Z3503,Z6722,Z3503,Z3503⟩⟩,⟨⟨(R u108 Z581 108),(R Z4768 u90 90),(R (R Z7746 u28 28) u116 116),(R u108 Z581 108)⟩,⟨(R u65 Z1700 65),(R (R Z5346 u90 90) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z6096 u116 116),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,⟨Z3691,(R Z6816 u116 116),Z3691,Z3691⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4940 u14 14) u78 78) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1879,(R (R Z5562 u109 109) u117 117),Z1879,Z1879⟩,⟨(R u57 Z2946 57),Z6296,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3878,(R Z6972 u28 28),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4026,Z7044,(R u65 Z19 65)⟩,⟨Z884,(R (R Z4978 u14 14) u78 78),Z884,Z884⟩,⟨Z1935,(R (R Z5627 u96 96) u109 109),Z1935,Z1935⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6348,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4188 u84 84),(R Z7276 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1125 u118 118),(R (R (R Z5075 u84 84) u90 90) u96 96),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u107 Z2226 107),(R Z5763 u109 109),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3352,(R (R Z6562 u28 28) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z424 65),(R Z4627 u109 109),(R Z7566 u116 116),(R u65 Z424 65)⟩,⟨Z1474,(R Z5231 u117 117),Z1474,Z1474⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z5990 u28 28),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3547,Z6751,Z3547,Z3547⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4848,(R Z7817 u116 116),(R (R Z647 u78 78) u109 109)⟩,⟨Z1751,(R Z5375 u90 90),Z1751,Z1751⟩,⟨Z2723,Z6170,Z2723,Z2723⟩,⟨Z3759,(R Z6851 u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4067 u14 14) u78 78),Z7076,Z35⟩,⟨(R Z943 u27 27),(R (R Z4997 u14 14) u78 78),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u7 Z1987 7),Z5662,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6390,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4296 u90 90),(R Z7378 u104 104),(R Z295 u78 78)⟩,⟨Z1183,(R (R Z5126 u84 84) u96 96),Z1183,Z1183⟩,⟨(R u108 Z2281 108),Z5788,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3390,Z6632,Z3390,Z3390⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4696 u117 117),(R Z7613 u104 104),(R (R Z492 u78 78) u90 90)⟩,⟨Z1557,Z5272,Z1557,Z1557⟩,⟨(R Z2556 u117 117),Z6029,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3610,Z6780,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1787 u43 43),(R Z5406 u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2836,Z6204,Z2836,Z2836⟩,⟨Z3806,Z6886,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4094 u14 14) u78 78),(R Z7147 u104 104),(R u65 Z67 65)⟩,⟨Z1023,(R (R (R Z5017 u14 14) u78 78) u117 117),Z1023,Z1023⟩,⟨Z2041,Z5696,Z2041,Z2041⟩,⟨Z3211,Z6448,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z324 71),(R Z4407 u117 117),(R Z7450 u28 28),(R u71 Z324 71)⟩,⟨(R u121 Z1279 121),(R (R Z5153 u84 84) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2348,Z5841,Z2348,Z2348⟩,⟨Z3446,(R Z6702 u116 116),Z3446,Z3446⟩⟩,⟨⟨Z547,(R (R Z4745 u14 14) u78 78),(R (R Z7680 u104 104) u116 116),Z547⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5302,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2613,Z6066,Z2613,Z2613⟩,⟨Z3647,Z6803,Z3647,Z3647⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z4925 u14 14) u78 78),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1825,Z5530,Z1825,Z1825⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),Z6252,(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩,⟨Z3860,Z6911,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4120 u14 14) u78 78),(R Z7200 u116 116),Z158⟩,⟨Z1079,(R (R Z5045 u14 14) u78 78),Z1079,Z1079⟩,⟨(R Z2157 u44 44),(R (R Z5728 u109 109) u117 117),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6512,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4481 u109 109),Z7500,(R u7 Z344 7)⟩,⟨(R u91 Z1384 91),(R Z5185 u84 84),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2415,Z5956,Z2415,Z2415⟩,⟨Z3512,Z6731,Z3512,Z3512⟩⟩,⟨⟨(R u108 Z585 108),(R Z4780 u117 117),(R Z7753 u28 28),(R u108 Z585 108)⟩,⟨Z1712,(R (R Z5351 u90 90) u96 96),Z1712,Z1712⟩,⟨Z2668,Z6108,Z2668,Z2668⟩,⟨Z3708,Z6820,Z3708,Z3708⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4945 u14 14) u78 78) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1894,Z5571,Z1894,Z1894⟩,⟨(R u121 Z2951 121),Z6304,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3882,(R Z6993 u28 28),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3947,(R Z7011 u104 104),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R (R (R Z4951 u14 14) u78 78) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1920 u117 117),Z5586,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2960 121),Z6314,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z164,(R Z4142 u84 84),(R Z7233 u104 104),Z164⟩,⟨(R Z1102 u30 30),(R (R (R Z5052 u14 14) u78 78) u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2171,(R Z5734 u117 117),Z2171,Z2171⟩,⟨Z3321,(R Z6536 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z366 71),Z4508,Z7515,(R u71 Z366 71)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z5196 u90 90),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u107 Z2432 107),Z5966,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3522,Z6737,Z3522,Z3522⟩⟩,⟨⟨(R u108 Z590 108),(R (R Z4795 u90 90) u117 117),(R (R Z7768 u28 28) u116 116),(R u108 Z590 108)⟩,⟨Z1729,(R Z5358 u90 90),Z1729,Z1729⟩,⟨Z2676,Z6118,Z2676,Z2676⟩,⟨Z3733,Z6830,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z4049 u14 14) u78 78) u84 84),Z7055,(R u65 Z24 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z4984 u14 14) u78 78) u96 96),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1957,(R Z5641 u96 96),Z1957,Z1957⟩,⟨Z3071,Z6360,Z3071,Z3071⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4236,Z7294,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5082 u84 84) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5769,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3372,Z6580,Z3372,Z3372⟩⟩,⟨⟨Z443,(R Z4647 u109 109),(R Z7588 u28 28),Z443⟩,⟨Z1490,Z5248,Z1490,Z1490⟩,⟨(R u108 Z2493 108),Z6000,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3566,Z6757,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z707 7),(R Z4882 u109 109),(R Z7842 u116 116),(R u7 Z707 7)⟩,⟨Z1757,(R (R Z5390 u90 90) u109 109),Z1757,Z1757⟩,⟨Z2741,Z6180,Z2741,Z2741⟩,⟨Z3776,(R Z6864 u104 104),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4076 u14 14) u78 78),(R Z7093 u116 116),(R u1 Z40 1)⟩,⟨Z974,(R (R (R Z5004 u14 14) u78 78) u109 109),Z974,Z974⟩,⟨(R u7 Z1996 7),Z5671,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6400,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),Z4376,(R Z7413 u28 28),(R u7 Z308 7)⟩,⟨(R Z1206 u56 56),(R Z5136 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u108 Z2287 108),(R Z5822 u109 109),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3424,(R Z6648 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z4732,(R Z7630 u116 116),(R (R Z518 u27 27) u43 43)⟩,⟨(R Z1574 u27 27),(R Z5286 u109 109),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2579,Z6036,Z2579,Z2579⟩,⟨Z3616,(R Z6788 u104 104),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4911 u14 14) u78 78) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u107 Z1796 107),(R (R Z5413 u90 90) u117 117),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2848 u56 56),(R Z6216 u104 104),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3823,(R Z6891 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4100 u14 14) u78 78),(R Z7161 u116 116),Z87⟩,⟨Z1046,(R (R (R Z5031 u14 14) u78 78) u109 109),Z1046,Z1046⟩,⟨(R Z2055 u56 56),(R Z5704 u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R Z3235 u64 64),Z6464,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4424 u96 96),Z7467,(R (R u71 Z333 71) u87 87)⟩,⟨(R Z1312 u28 28),(R (R Z5167 u84 84) u109 109),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2362 62),(R Z5849 u117 117),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3471,Z6714,Z3471,Z3471⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4751 u84 84),(R Z7733 u28 28),(R (R Z571 u28 28) u44 44)⟩,⟨(R u1 Z1677 1),(R Z5330 u90 90),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2635,Z6078,Z2635,Z2635⟩,⟨Z3665,(R Z6808 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R Z806 u78 78),(R (R Z4931 u14 14) u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1837,(R Z5543 u109 109),Z1837,Z1837⟩,⟨(R u57 Z2939 57),Z6268,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3866,Z6946,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3976 u14 14) u78 78),(R (R Z7029 u104 104) u116 116),(R u1 Z12 1)⟩,⟨Z864,(R (R Z4969 u14 14) u78 78),Z864,Z864⟩,⟨Z1924,(R Z5606 u96 96),Z1924,Z1924⟩,⟨(R (R u121 Z2964 121) u123 123),Z6328,(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4160 u84 84) u109 109),Z7262,(R Z188 u84 84)⟩,⟨Z1108,(R Z5062 u84 84),Z1108,Z1108⟩,⟨Z2187,Z5741,Z2187,Z2187⟩,⟨Z3326,(R Z6544 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z389 1),Z4536,Z7539,(R u1 Z389 1)⟩,⟨Z1458,(R Z5201 u90 90),Z1458,Z1458⟩,⟨Z2437,Z5974,Z2437,Z2437⟩,⟨Z3528,Z6741,Z3528,Z3528⟩⟩,⟨⟨Z599,Z4825,(R Z7798 u104 104),Z599⟩,⟨Z1739,(R (R Z5365 u90 90) u109 109),Z1739,Z1739⟩,⟨Z2686,(R Z6130 u28 28),Z2686,Z2686⟩,⟨Z3739,(R Z6841 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4055 u14 14) u78 78),(R Z7063 u104 104),(R u65 Z28 65)⟩,⟨Z917,(R (R (R Z4989 u14 14) u78 78) u96 96),Z917,Z917⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z5649 u96 96) u117 117),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6370,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4260 u90 90),(R Z7322 u28 28),(R Z269 u14 14)⟩,⟨(R u7 Z1143 7),(R (R Z5102 u84 84) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z5775 u117 117),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3378,Z6600,Z3378,Z3378⟩⟩,⟨⟨(R Z461 u14 14),Z4666,(R (R Z7592 u28 28) u104 104),(R Z461 u14 14)⟩,⟨Z1498,Z5262,Z1498,Z1498⟩,⟨(R u57 Z2512 57),(R Z6010 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3589,(R Z6762 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z716 7),Z4892,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1761,(R (R Z5396 u90 90) u109 109),Z1761,Z1761⟩,⟨(R u62 Z2780 62),Z6188,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3783,(R Z6869 u104 104),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4082 u14 14) u78 78),Z7098,(R u1 Z44 1)⟩,⟨Z982,(R (R (R Z5008 u14 14) u78 78) u117 117),Z982,Z982⟩,⟨(R u71 Z2018 71),(R Z5686 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3200 126),(R Z6412 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4392 u109 109),Z7426,(R u7 Z315 7)⟩,⟨Z1235,(R Z5142 u84 84),Z1235,Z1235⟩,⟨Z2304,(R Z5827 u109 109),Z2304,Z2304⟩,⟨Z3430,Z6664,Z3430,Z3430⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4737 u14 14) u78 78),(R (R Z7650 u28 28) u116 116),(R u107 Z523 107)⟩,⟨(R u91 Z1592 91),(R Z5291 u109 109),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2585,Z6046,Z2585,Z2585⟩,⟨Z3620,Z6794,Z3620,Z3620⟩⟩,⟨⟨Z754,(R (R (R Z4916 u14 14) u78 78) u84 84),Z754,Z754⟩,⟨(R u107 Z1808 107),(R Z5515 u96 96),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u120 Z2859 120),(R Z6228 u116 116),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3833,Z6895,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4107 u14 14) u78 78) u117 117),Z7173,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1070 u87 87),(R (R Z5036 u14 14) u78 78),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u57 Z2102 57),Z5712,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3259 u123 123),Z6482,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4450 u96 96),(R Z7486 u116 116),(R u7 Z337 7)⟩,⟨(R u91 Z1370 91),(R Z5173 u84 84),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u126 Z2391 126),(R Z5859 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3498,Z6719,Z3498,Z3498⟩⟩,⟨⟨Z577,(R Z4763 u84 84),(R Z7742 u28 28),Z577⟩,⟨(R u65 Z1694 65),(R (R Z5336 u90 90) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2655,Z6090,Z2655,Z2655⟩,⟨Z3680,Z6812,Z3680,Z3680⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z4936 u14 14) u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u108 Z1859 108),(R Z5559 u109 109),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z2943 57),(R Z6288 u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3875,(R Z6961 u28 28),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3996,Z7040,(R u1 Z16 1)⟩,⟨Z877,(R (R Z4974 u14 14) u78 78),Z877,Z877⟩,⟨Z1931,(R Z5615 u96 96),Z1931,Z1931⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6340,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4176 u84 84) u117 117),Z7269,(R Z192 u84 84)⟩,⟨Z1116,(R (R Z5069 u84 84) u117 117),Z1116,Z1116⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5752,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3337,(R (R Z6552 u28 28) u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z418 65),Z4567,(R Z7550 u116 116),(R u65 Z418 65)⟩,⟨(R Z1470 u30 30),(R Z5206 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2454,Z5982,Z2454,Z2454⟩,⟨Z3543,(R Z6746 u116 116),Z3543,Z3543⟩⟩,⟨⟨(R Z621 u14 14),Z4843,(R Z7811 u104 104),(R Z621 u14 14)⟩,⟨Z1746,(R (R Z5369 u90 90) u117 117),Z1746,Z1746⟩,⟨(R Z2692 u56 56),(R Z6152 u104 104),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3754,(R (R Z6846 u28 28) u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4059 u14 14) u78 78) u90 90),(R Z7072 u28 28),(R u65 Z32 65)⟩,⟨Z940,(R (R (R Z4994 u14 14) u78 78) u109 109),Z940,Z940⟩,⟨(R u7 Z1981 7),Z5657,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6380,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z289,(R (R Z4283 u90 90) u109 109),Z7364,Z289⟩,⟨(R u7 Z1149 7),(R (R Z5111 u84 84) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z5782,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3385,Z6620,Z3385,Z3385⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4688,Z7599,(R (R Z489 u78 78) u90 90)⟩,⟨Z1553,(R Z5269 u109 109),Z1553,Z1553⟩,⟨(R u121 Z2542 121),(R Z6022 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3596,Z6772,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z723 7),(R Z4899 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1765,(R Z5402 u90 90),Z1765,Z1765⟩,⟨(R u62 Z2792 62),Z6198,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3801,(R Z6883 u116 116),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4091 u14 14) u78 78) u109 109),(R (R Z7135 u28 28) u116 116),(R u65 Z64 65)⟩,⟨(R Z991 u28 28),(R (R Z5014 u14 14) u78 78),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R u71 Z2023 71),Z5692,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3206 126),(R Z6432 u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4400,(R Z7446 u28 28),(R u71 Z319 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5150 u84 84),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2318,(R (R Z5833 u109 109) u117 117),Z2318,Z2318⟩,⟨Z3441,(R (R Z6682 u104 104) u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R (R Z4741 u14 14) u78 78),(R Z7665 u116 116),(R u107 (R u91 Z535 91) 107)⟩,⟨Z1614,Z5296,Z1614,Z1614⟩,⟨(R (R Z2608 u116 116) u118 118),Z6056,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3642,Z6798,Z3642,Z3642⟩⟩,⟨⟨Z776,(R (R (R Z4921 u14 14) u78 78) u90 90),Z776,Z776⟩,⟨Z1821,Z5525,Z1821,Z1821⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6240,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,⟨Z3854,Z6900,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4116 u14 14) u78 78),(R Z7192 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1075 u87 87) u117 117),(R (R Z5041 u14 14) u78 78),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5725 u109 109),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6492,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4467 u96 96),(R Z7496 u104 104),(R u7 Z341 7)⟩,⟨(R u91 Z1378 91),(R Z5178 u84 84),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2404,Z5886,Z2404,Z2404⟩,⟨Z3505,Z6723,Z3505,Z3505⟩⟩,⟨⟨(R u108 Z582 108),Z4777,(R Z7747 u28 28),(R u108 Z582 108)⟩,⟨(R u65 Z1701 65),(R (R Z5347 u90 90) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2663 u116 116) u123 123),Z6098,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,⟨Z3692,Z6817,Z3692,Z3692⟩⟩,⟨⟨(R u1 Z821 1),(R (R (R Z4941 u14 14) u78 78) u90 90),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1882,(R Z5564 u109 109),Z1882,Z1882⟩,⟨(R u57 Z2947 57),Z6298,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3879,(R Z6977 u104 104),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4030,Z7046,(R u65 Z20 65)⟩,⟨Z887,(R (R (R Z4979 u14 14) u78 78) u96 96),Z887,Z887⟩,⟨Z1936,(R (R (R Z5628 u96 96) u109 109) u117 117),Z1936,Z1936⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6350,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4208,(R Z7278 u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1126 u118 118),(R (R Z5076 u84 84) u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u107 Z2228 107),(R (R Z5764 u109 109) u117 117),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3353,(R (R Z6564 u28 28) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z430 65),(R Z4632 u109 109),(R Z7568 u28 28),(R u65 Z430 65)⟩,⟨Z1475,Z5234,Z1475,Z1475⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z5992 u28 28),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3550,Z6752,Z3550,Z3550⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4853,(R Z7821 u116 116),(R (R Z649 u78 78) u109 109)⟩,⟨Z1752,(R Z5376 u90 90),Z1752,Z1752⟩,⟨Z2726,Z6172,Z2726,Z2726⟩,⟨Z3760,(R Z6854 u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4068 u14 14) u78 78),Z7079,(R u1 Z36 1)⟩,⟨(R u91 Z958 91),(R (R (R Z4998 u14 14) u78 78) u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u7 Z1990 7),(R Z5664 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6392,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z296,(R (R Z4300 u90 90) u117 117),Z7398,Z296⟩,⟨Z1184,(R Z5127 u84 84),Z1184,Z1184⟩,⟨(R u108 Z2282 108),(R Z5817 u109 109),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3412,(R Z6634 u104 104),Z3412,Z3412⟩⟩,⟨⟨Z493,Z4704,(R Z7616 u116 116),Z493⟩,⟨Z1562,(R Z5273 u117 117),Z1562,Z1562⟩,⟨Z2560,Z6030,Z2560,Z2560⟩,⟨Z3611,Z6781,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4907 u14 14) u78 78) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1788,(R Z5407 u90 90),Z1788,Z1788⟩,⟨Z2837,Z6208,Z2837,Z2837⟩,⟨Z3813,Z6887,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4095 u14 14) u78 78),(R Z7150 u116 116),(R u65 Z68 65)⟩,⟨Z1032,(R (R Z5019 u14 14) u78 78),Z1032,Z1032⟩,⟨Z2048,Z5697,Z2048,Z2048⟩,⟨Z3231,Z6452,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z326 71),(R Z4408 u117 117),(R (R Z7451 u28 28) u116 116),(R u71 Z326 71)⟩,⟨(R u121 Z1280 121),(R Z5155 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 Z2351 62),Z5842,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3447,(R Z6704 u116 116),Z3447,Z3447⟩⟩,⟨⟨Z548,(R (R Z4746 u14 14) u78 78),(R (R Z7695 u28 28) u116 116),Z548⟩,⟨Z1659,Z5305,Z1659,Z1659⟩,⟨Z2619,Z6068,Z2619,Z2619⟩,⟨Z3649,(R Z6804 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4926 u14 14) u78 78),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1828,(R Z5534 u109 109),Z1828,Z1828⟩,⟨(R u57 Z2935 57),(R Z6254 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3861,(R Z6912 u104 104),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z160,(R Z4124 u84 84),Z7203,Z160⟩,⟨Z1082,(R (R Z5046 u14 14) u78 78),Z1082,Z1082⟩,⟨(R Z2159 u44 44),(R Z5730 u109 109),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3317,(R Z6516 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z361 71),Z4486,Z7501,(R u71 Z361 71)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5186 u84 84),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R Z2423 u43 43),Z5958,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3515,Z6732,Z3515,Z3515⟩⟩,⟨⟨Z586,Z4783,(R (R Z7754 u28 28) u104 104),Z586⟩,⟨Z1714,(R Z5353 u90 90),Z1714,Z1714⟩,⟨Z2669,Z6110,Z2669,Z2669⟩,⟨Z3710,Z6823,Z3710,Z3710⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4946 u14 14) u78 78) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1895,(R Z5573 u117 117),Z1895,Z1895⟩,⟨(R u121 Z2952 121),Z6308,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3883,(R Z6994 u28 28),Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3973 u14 14) u78 78),(R Z7017 u104 104),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R (R (R Z4966 u14 14) u78 78) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5590 u96 96) u109 109),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z2961 121),Z6316,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z165,(R Z4144 u84 84),Z7235,Z165⟩,⟨Z1103,(R (R (R Z5053 u14 14) u78 78) u117 117),Z1103,Z1103⟩,⟨(R u108 Z2173 108),Z5736,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3322,(R Z6538 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z368 71),(R Z4524 u109 109),Z7516,(R u71 Z368 71)⟩,⟨(R u91 Z1430 91),(R Z5197 u90 90),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u107 Z2433 107),Z5968,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3524,(R Z6738 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u108 Z591 108),(R Z4798 u90 90),(R Z7777 u104 104),(R u108 Z591 108)⟩,⟨Z1734,(R Z5361 u90 90),Z1734,Z1734⟩,⟨Z2680,Z6120,Z2680,Z2680⟩,⟨Z3735,(R Z6834 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4051 u14 14) u78 78) u84 84),Z7059,(R u65 Z25 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z4985 u14 14) u78 78) u96 96),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1968,(R Z5642 u96 96),Z1968,Z1968⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6362 u28 28),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4239 u117 117),(R Z7297 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5083 u84 84) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z5770 u117 117),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3373,(R Z6584 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z450,(R Z4648 u109 109),(R Z7589 u28 28),Z450⟩,⟨Z1495,Z5252,Z1495,Z1495⟩,⟨(R Z2504 u104 104),Z6002,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3568,Z6758,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z710 7),(R Z4885 u117 117),(R (R Z7846 u104 104) u116 116),(R u7 Z710 7)⟩,⟨Z1758,(R (R Z5391 u90 90) u109 109),Z1758,Z1758⟩,⟨Z2744,Z6182,Z2744,Z2744⟩,⟨Z3778,Z6866,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4079 u14 14) u78 78),Z7095,(R u1 Z41 1)⟩,⟨Z976,(R (R Z5005 u14 14) u78 78),Z976,Z976⟩,⟨(R u7 Z1997 7),(R Z5680 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3195 126),Z6404,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4380,Z7420,(R u7 Z309 7)⟩,⟨(R Z1207 u56 56),(R Z5137 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u108 Z2288 108),(R Z5823 u109 109),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3425,Z6652,Z3425,Z3425⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R (R (R Z4733 u14 14) u78 78) u84 84),(R Z7632 u116 116),(R (R Z519 u27 27) u43 43)⟩,⟨(R Z1578 u27 27),(R Z5287 u109 109),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2581,Z6040,Z2581,Z2581⟩,⟨Z3617,Z6790,Z3617,Z3617⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R (R Z4913 u14 14) u78 78) u84 84) u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1797,(R (R Z5414 u90 90) u117 117),Z1797,Z1797⟩,⟨(R Z2850 u56 56),Z6222,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3824,Z6892,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4103 u14 14) u78 78),(R (R Z7165 u104 104) u116 116),Z88⟩,⟨Z1047,(R (R (R (R Z5032 u14 14) u78 78) u109 109) u117 117),Z1047,Z1047⟩,⟨(R Z2056 u56 56),Z5707,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3245,Z6468,Z3245,Z3245⟩⟩,⟨⟨Z334,(R Z4428 u96 96),(R Z7469 u104 104),Z334⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5168 u84 84) u109 109) u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2365 62),Z5852,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3472,Z6716,Z3472,Z3472⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4752 u84 84) u90 90),(R Z7735 u28 28),(R (R Z572 u28 28) u44 44)⟩,⟨(R u1 Z1678 1),(R (R Z5332 u90 90) u109 109),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2637,Z6080,Z2637,Z2637⟩,⟨Z3666,Z6809,Z3666,Z3666⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R Z4932 u14 14) u78 78),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u108 Z1846 108),Z5545,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u57 Z2940 57),Z6272,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3868,Z6948,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3978 u84 84),(R Z7034 u116 116),(R u1 Z13 1)⟩,⟨Z866,(R (R (R Z4971 u14 14) u78 78) u109 109),Z866,Z866⟩,⟨Z1925,(R (R Z5609 u96 96) u109 109),Z1925,Z1925⟩,⟨Z2965,(R Z6330 u104 104),Z2965,Z2965⟩⟩,⟨⟨Z189,(R Z4168 u84 84),Z7265,Z189⟩,⟨Z1110,(R Z5063 u84 84),Z1110,Z1110⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5742,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3328,(R Z6546 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z392 1),(R Z4540 u117 117),(R Z7541 u104 104),(R u1 Z392 1)⟩,⟨Z1461,(R Z5202 u90 90),Z1461,Z1461⟩,⟨(R u107 Z2444 107),Z5976,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3530,Z6742,Z3530,Z3530⟩⟩,⟨⟨Z615,(R Z4832 u96 96),(R Z7801 u116 116),Z615⟩,⟨Z1741,(R Z5366 u90 90),Z1741,Z1741⟩,⟨(R Z2687 u56 56),Z6136,(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3750,(R Z6842 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4056 u14 14) u78 78),(R Z7066 u116 116),(R u65 Z29 65)⟩,⟨Z918,(R (R (R Z4990 u14 14) u78 78) u96 96),Z918,Z918⟩,⟨(R Z1975 u118 118),(R Z5652 u96 96),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u108 Z3116 108),Z6374,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z270,(R (R Z4264 u90 90) u96 96),Z7326,Z270⟩,⟨(R u7 Z1145 7),(R (R Z5107 u84 84) u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5777,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3380,Z6604,Z3380,Z3380⟩⟩,⟨⟨(R Z462 u14 14),Z4668,(R Z7594 u28 28),(R Z462 u14 14)⟩,⟨Z1499,Z5263,Z1499,Z1499⟩,⟨(R u57 Z2518 57),(R Z6012 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3591,Z6765,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z719 7),Z4893,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1762,(R Z5397 u90 90),Z1762,Z1762⟩,⟨(R u62 Z2781 62),Z6192,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3789,(R Z6872 u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4083 u14 14) u78 78),(R Z7105 u116 116),(R u1 Z45 1)⟩,⟨Z983,(R (R Z5010 u14 14) u78 78),Z983,Z983⟩,⟨(R u71 Z2019 71),Z5687,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3202 126),Z6416,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4393,(R Z7432 u116 116),(R u7 Z316 7)⟩,⟨(R u57 Z1242 57),(R Z5143 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2308,(R (R Z5828 u109 109) u117 117),Z2308,Z2308⟩,⟨Z3433,(R Z6668 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u91 Z525 91),(R (R (R Z4738 u14 14) u78 78) u96 96),Z7654,(R u91 Z525 91)⟩,⟨Z1595,Z5292,Z1595,Z1595⟩,⟨Z2586,Z6048,Z2586,Z2586⟩,⟨Z3632,Z6795,Z3632,Z3632⟩⟩,⟨⟨Z758,(R (R (R (R Z4917 u14 14) u78 78) u84 84) u117 117),Z758,Z758⟩,⟨Z1814,(R (R Z5517 u96 96) u117 117),Z1814,Z1814⟩,⟨(R (R Z2877 u87 87) u117 117),Z6232,(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩,⟨Z3835,(R Z6896 u104 104),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4108 u14 14) u78 78) u117 117),Z7179,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z5037 u14 14) u78 78),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5713 u117 117),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R Z3260 u123 123),Z6484,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4452 u96 96),(R Z7488 u116 116),(R u7 Z338 7)⟩,⟨(R u91 Z1372 91),(R (R Z5174 u84 84) u117 117),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2396 u78 78) u109 109),Z5862,(R (R Z2396 u78 78) u109 109),(R (R Z2396 u78 78) u109 109)⟩,⟨Z3500,Z6720,Z3500,Z3500⟩⟩,⟨⟨(R u108 Z579 108),(R Z4766 u84 84),(R (R Z7743 u28 28) u104 104),(R u108 Z579 108)⟩,⟨(R u65 Z1695 65),(R (R Z5340 u90 90) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2658,Z6092,Z2658,Z2658⟩,⟨Z3689,(R Z6813 u104 104),Z3689,Z3689⟩⟩,⟨⟨Z811,(R (R (R Z4938 u14 14) u78 78) u90 90),Z811,Z811⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5560 u109 109),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u57 Z2944 57),Z6292,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3876,(R Z6966 u104 104),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4002,Z7041,(R u1 Z17 1)⟩,⟨Z879,(R (R (R Z4975 u14 14) u78 78) u117 117),Z879,Z879⟩,⟨Z1933,(R Z5616 u96 96),Z1933,Z1933⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6342 u116 116),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z194,(R Z4184 u84 84),(R Z7270 u116 116),Z194⟩,⟨Z1119,(R Z5071 u84 84),Z1119,Z1119⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z5761 u109 109),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3341,(R Z6558 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z421 65),(R Z4575 u117 117),(R (R Z7559 u104 104) u116 116),(R u65 Z421 65)⟩,⟨(R Z1471 u30 30),(R Z5207 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2458,Z5984,Z2458,Z2458⟩,⟨Z3545,Z6748,Z3545,Z3545⟩⟩,⟨⟨(R Z623 u14 14),Z4844,(R Z7815 u116 116),(R Z623 u14 14)⟩,⟨Z1749,(R Z5371 u90 90),Z1749,Z1749⟩,⟨Z2720,Z6158,Z2720,Z2720⟩,⟨Z3756,(R Z6847 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4060 u14 14) u78 78) u90 90),Z7073,(R u65 Z33 65)⟩,⟨(R Z941 u27 27),(R (R Z4995 u14 14) u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u7 Z1984 7),(R Z5659 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6382 u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z292,(R Z4291 u90 90),Z7367,Z292⟩,⟨Z1151,(R (R Z5121 u84 84) u96 96),Z1151,Z1151⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z5784 u117 117),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3386,(R Z6622 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R Z490 u90 90),Z4691,(R Z7610 u116 116),(R Z490 u90 90)⟩,⟨Z1555,Z5270,Z1555,Z1555⟩,⟨(R u121 Z2547 121),(R Z6024 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3606,(R Z6777 u116 116),Z3606,Z3606⟩⟩,⟨⟨(R u7 Z725 7),(R Z4900 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1766,(R Z5403 u90 90),Z1766,Z1766⟩,⟨(R Z2795 u56 56),Z6200,(R Z2795 u56 56),(R Z2795 u56 56)⟩,⟨Z3803,Z6884,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4092 u14 14) u78 78) u109 109),Z7145,(R u65 Z65 65)⟩,⟨(R Z992 u28 28),(R (R Z5015 u14 14) u78 78),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z2024 u104 104),Z5693,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z3209 126),Z6440,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4404,(R Z7447 u28 28),(R u71 Z320 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5151 u84 84),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2319,(R (R Z5834 u109 109) u117 117),Z2319,Z2319⟩,⟨Z3443,(R (R Z6684 u104 104) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R (R (R Z4743 u14 14) u78 78) u109 109),(R Z7668 u104 104),(R u107 (R u91 Z538 91) 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5299 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2611 u118 118),Z6060,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3644,Z6799,Z3644,Z3644⟩⟩,⟨⟨Z777,(R (R Z4923 u14 14) u78 78),Z777,Z777⟩,⟨Z1822,Z5526,Z1822,Z1822⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),Z6244,(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩,⟨Z3858,Z6904,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4118 u14 14) u78 78),Z7194,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1076,(R (R Z5042 u14 14) u78 78),Z1076,Z1076⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5726 u109 109),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3293 126),Z6500,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4472,Z7498,(R u7 Z342 7)⟩,⟨(R u91 Z1379 91),(R Z5181 u84 84),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2409,Z5898,Z2409,Z2409⟩,⟨Z3506,(R Z6726 u104 104),Z3506,Z3506⟩⟩,⟨⟨Z583,Z4778,(R (R Z7749 u28 28) u104 104),Z583⟩,⟨(R u65 Z1703 65),(R (R (R Z5348 u90 90) u96 96) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2664 u116 116) u123 123),Z6100,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,⟨Z3694,Z6818,Z3694,Z3694⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4942 u14 14) u78 78) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1888,(R Z5565 u109 109),Z1888,Z1888⟩,⟨(R u57 Z2948 57),Z6300,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3880,(R Z6980 u116 116),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4034 u117 117),Z7050,(R u65 Z21 65)⟩,⟨Z897,(R (R (R Z4980 u14 14) u78 78) u96 96),Z897,Z897⟩,⟨Z1937,(R (R Z5630 u96 96) u109 109),Z1937,Z1937⟩,⟨(R u57 Z3019 57),Z6352,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4212,(R (R Z7285 u104 104) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1127 u118 118),(R (R Z5078 u84 84) u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u107 Z2230 107),(R Z5766 u109 109),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3355,(R Z6566 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4635 u109 109) u117 117),Z7572,(R u65 Z431 65)⟩,⟨Z1484,(R Z5241 u96 96),Z1484,Z1484⟩,⟨(R (R Z2480 u44 44) u64 64),Z5994,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3551,(R Z6754 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4858,Z7822,(R (R Z650 u78 78) u109 109)⟩,⟨Z1754,(R Z5377 u90 90),Z1754,Z1754⟩,⟨Z2729,Z6174,Z2729,Z2729⟩,⟨Z3762,Z6856,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4071 u14 14) u78 78) u96 96),(R Z7080 u116 116),(R u1 Z37 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5000 u14 14) u78 78),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u7 Z1992 7),Z5666,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6394 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4308 u90 90),(R Z7401 u28 28),(R u7 Z304 7)⟩,⟨Z1187,(R Z5128 u84 84),Z1187,Z1187⟩,⟨(R u108 Z2284 108),(R Z5818 u109 109),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3413,(R Z6636 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R Z514 u27 27),Z4708,(R Z7621 u116 116),(R Z514 u27 27)⟩,⟨Z1563,Z5275,Z1563,Z1563⟩,⟨Z2572,Z6031,Z2572,Z2572⟩,⟨Z3613,(R Z6783 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R (R Z4908 u14 14) u78 78) u84 84) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1789 u43 43),(R (R Z5408 u90 90) u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2839,Z6210,Z2839,Z2839⟩,⟨Z3817,Z6888,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4096 u14 14) u78 78),(R Z7153 u104 104),(R u65 Z69 65)⟩,⟨Z1034,(R (R Z5020 u14 14) u78 78),Z1034,Z1034⟩,⟨Z2052,Z5700,Z2052,Z2052⟩,⟨(R Z3232 u64 64),(R Z6454 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4416,(R Z7452 u28 28),(R u71 Z327 71)⟩,⟨Z1296,(R Z5156 u84 84),Z1296,Z1296⟩,⟨(R u62 Z2354 62),(R Z5843 u117 117),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3449,Z6708,Z3449,Z3449⟩⟩,⟨⟨Z551,(R (R (R Z4747 u14 14) u78 78) u117 117),(R Z7713 u104 104),Z551⟩,⟨(R u1 Z1663 1),(R Z5308 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2620,Z6070,Z2620,Z2620⟩,⟨Z3651,Z6805,Z3651,Z3651⟩⟩,⟨⟨(R Z782 u14 14),(R (R Z4927 u14 14) u78 78),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1830,Z5535,Z1830,Z1830⟩,⟨(R u57 Z2936 57),(R Z6256 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3862,(R Z6915 u116 116),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4128 u84 84) u90 90),Z7204,Z161⟩,⟨Z1088,(R (R (R Z5047 u14 14) u78 78) u117 117),Z1088,Z1088⟩,⟨Z2161,(R Z5731 u109 109),Z2161,Z2161⟩,⟨Z3318,(R Z6528 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z362 71),Z4488,(R Z7510 u116 116),(R u71 Z362 71)⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R Z5188 u84 84) u117 117),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2425,Z5960,Z2425,Z2425⟩,⟨Z3517,Z6733,Z3517,Z3517⟩⟩,⟨⟨(R u108 Z587 108),(R Z4787 u90 90),(R (R Z7757 u28 28) u116 116),(R u108 Z587 108)⟩,⟨Z1723,(R (R Z5355 u90 90) u109 109),Z1723,Z1723⟩,⟨Z2670,Z6112,Z2670,Z2670⟩,⟨Z3712,Z6826,Z3712,Z3712⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4947 u14 14) u78 78) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1897,Z5580,Z1897,Z1897⟩,⟨(R u121 Z2953 121),(R Z6310 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3885,(R Z6995 u28 28),Z3885,Z3885⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39055 ok39055)
