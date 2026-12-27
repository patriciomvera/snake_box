import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s36959 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864774700399067160) (lf 8191102041038283653128) (lf 57349)) (node (lf 783720904639398026) (lf 900803495471939608) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972619) (lf 125351037190196) (lf 14966972619) (lf 14966972619)) (node (lf 1728691) (lf 1130480481410842632) (lf 1728691) (lf 1728691))) (node (node (lf 9740205143286557491204) (lf 112159246352436) (lf 747678908983590932) (lf 9740205143286557491204)) (node (lf 1387172460461703204) (lf 126456051843126) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 66526426865737) (lf 1008906379203444790) (lf 66526426865737) (lf 66526426865737)) (node (lf 17249018049) (lf 134702523645972) (lf 17249018049) (lf 17249018049))) (node (node (lf 117108257235091) (lf 109960223211592) (lf 891813892429758502) (lf 117108257235091)) (node (lf 21475369008) (lf 15435907174) (lf 21475369008) (lf 21475369008)) (node (lf 193520556818524) (lf 9150485886046581620800) (lf 193520556818524) (lf 193520556818524)) (node (lf 3309867) (lf 1130525563267301412) (lf 3309867) (lf 3309867))) (node (node (lf 1302681) (lf 105563317338136) (lf 891820485338775620) (lf 1302681)) (node (lf 127007486189767) (lf 9150539918246993887276) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500755017) (lf 1117004865827717196) (lf 66527500755017) (lf 66527500755017)) (node (lf 3244383) (lf 1130514569895690302) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1335429) (lf 11543085063) (lf 7305793433487435923464) (lf 1335429)) (node (lf 103915728511141) (lf 1026904284635807768) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107603027) (lf 900819985864540214) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 1130511267736879112) (lf 7986798647) (lf 7986798647))) (node (node (lf 9887652990688889487364) (lf 864791188308672523) (lf 8191246162823429537812) (lf 9887652990688889487364)) (node (lf 105015642841255) (lf 112163071557696) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885001) (lf 1035933474257109050) (lf 16711885001) (lf 16711885001)) (node (lf 3547567) (lf 138000520839190) (lf 3547567) (lf 3547567))) (node (node (lf 48929945329673) (lf 112159515033676) (lf 882806693443436586) (lf 48929945329673)) (node (lf 5033730115) (lf 94566456131628) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 1026926274868363328) (lf 7181475939) (lf 7181475939)) (node (lf 3424567) (lf 1130522264866586662) (lf 3424567) (lf 3424567))) (node (node (lf 6644129827) (lf 8264916047727113371672) (lf 6644129827) (lf 6644129827)) (node (lf 13490512069) (lf 9150620983040286703660) (lf 13490512069) (lf 13490512069)) (node (lf 7315742821) (lf 1026937269984641108) (lf 7315742821) (lf 7315742821)) (node (lf 3359083) (lf 1130534361507938372) (lf 3359083) (lf 3359083)))) (node (node (node (lf 2483101701) (lf 14228185172) (lf 7305577262904345001996) (lf 2483101701)) (node (lf 4228243495) (lf 105564659515436) (lf 4228243495) (lf 4228243495)) (node (lf 102762974726248130400632852) (lf 8486367065097252634678) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153058410315284664) (lf 1130488178260787212) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 81605370723245044590002182) (lf 116553870163979) (lf 108863999754262) (lf 81605370723245044590002182)) (node (lf 136352328261784) (lf 136352864600136) (lf 136352328261784) (lf 136352328261784)) (node (lf 52232909905947) (lf 112157300195386) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260687) (lf 1130494776270176282) (lf 3260687) (lf 3260687))) (node (node (lf 10404368998033136959498) (lf 123154631229530) (lf 7969885249331675054128) (lf 10404368998033136959498)) (node (lf 55531042086981) (lf 94565114003500) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678058756990325784612) (lf 918844281186779208) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3547567) (lf 138000118644778) (lf 3547567) (lf 3547567))) (node (node (lf 10773348923200854310916) (lf 83571339853848) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99740291179273090748661770) (lf 6040272948) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407076245678) (lf 123152416637018) (lf 131407076245678) (lf 131407076245678)) (node (lf 3375481) (lf 138003608305758) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221666949) (lf 1138814) (lf 891813890684928012) (lf 13221666949)) (node (lf 11215908654132681342992) (lf 14227767348) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14967054547) (lf 9150503894947532996662) (lf 14967054547) (lf 14967054547)) (node (lf 2056381) (lf 1130514566540247052) (lf 2056381) (lf 2056381))) (node (node (lf 1812111379) (lf 9329164346) (lf 101165405372442) (lf 1812111379)) (node (lf 69823216705591) (lf 14228111444) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843421) (lf 1035951066443415610) (lf 1843421) (lf 1843421)) (node (lf 3244315) (lf 1130496975964553252) (lf 3244315) (lf 3244315))) (node (node (lf 12684796045) (lf 123154363039840) (lf 972886383511928902) (lf 12684796045)) (node (lf 125907840311429) (lf 8265042159511796252716) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029808136231) (lf 1008916276150272072) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490125) (lf 134703329247300) (lf 3490125) (lf 3490125))) (node (node (lf 127005875364007) (lf 1008889885857628184) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713566560397) (lf 1117002666804314164) (lf 112713566560397) (lf 112713566560397)) (node (lf 679987) (lf 1035951068054077536) (lf 679987) (lf 679987)) (node (lf 3359103) (lf 7453151213295266594824) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 548869) (lf 918817896196046872) (lf 7305703361494888349704) (lf 548869)) (node (lf 1417261) (lf 8265060162915189489688) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 8456454196) (lf 16040845519) (lf 16040845519)) (node (lf 958565) (lf 137997836271624) (lf 958565) (lf 958565))) (node (node (lf 109960357789828) (lf 123154631229492) (lf 792714905257377812) (lf 109960357789828)) (node (lf 1499191) (lf 12885426234) (lf 1499191) (lf 1499191)) (node (lf 53332287234073) (lf 9150611981338590085174) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195139) (lf 1103489670777962516) (lf 3195139) (lf 3195139))) (node (node (lf 14295408773) (lf 1035937874518523976) (lf 101166210678822) (lf 14295408773)) (node (lf 141300197744825) (lf 1032298) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101321433) (lf 8265060184905422045248) (lf 15101321433) (lf 15101321433)) (node (lf 3178801) (lf 1130496976098770982) (lf 3178801) (lf 3178801))) (node (node (lf 15100797081) (lf 10201284632) (lf 909835983359918150) (lf 15100797081)) (node (lf 8486430125394151096454) (lf 94565114265644) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030211084363) (lf 1008918473831350348) (lf 61030211084363) (lf 61030211084363)) (node (lf 3408225) (lf 134702925938750) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1335431) (lf 1105972) (lf 8191246156226359771144) (lf 1335431)) (node (lf 792728653582860428) (lf 1008889886529028120) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916691) (lf 1008906378532044854) (lf 14295916691) (lf 14295916691)) (node (lf 2023655) (lf 1130514566271811592) (lf 2023655) (lf 2023655))) (node (node (lf 11610988677) (lf 954863185889493046) (lf 999880488116797460) (lf 11610988677)) (node (lf 1107986675685277862) (lf 125357211287616) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 136904298930389) (lf 954873077803057210) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227913) (lf 134703328296982) (lf 3227913) (lf 3227913))) (node (node (lf 14563877013) (lf 116554273030155) (lf 101166479114282) (lf 14563877013)) (node (lf 13624713411) (lf 8264961094718503436332) (lf 13624713411) (lf 13624713411)) (node (lf 15504023779) (lf 8412724209487914467392) (lf 15504023779) (lf 15504023779)) (node (lf 3440955) (lf 1130534359494672422) (lf 3440955) (lf 3440955))) (node (node (lf 15235063971) (lf 9150359763266782461976) (lf 15235063971) (lf 15235063971)) (node (lf 13490512009) (lf 1116987274044571692) (lf 13490512009) (lf 13490512009)) (node (lf 7315693613) (lf 8412724220483030745172) (lf 7315693613) (lf 7315693613)) (node (lf 3506539) (lf 134703462809670) (lf 3506539) (lf 3506539)))) (node (node (node (lf 4630618117) (lf 15033491552) (lf 666609717644263436) (lf 4630618117)) (node (lf 11879702695) (lf 11543461932) (lf 11879702695) (lf 11879702695)) (node (lf 119311307530389) (lf 7822320307239519846454) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056315) (lf 1103475376589717516) (lf 2056315) (lf 2056315))) (node (node (lf 1302663) (lf 9328869434) (lf 130854232637462) (lf 1302663)) (node (lf 11585104751532957909034) (lf 123158993305676) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584825608357357961242) (lf 1008922871206674490) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195157) (lf 138001058578458) (lf 3195157) (lf 3195157))) (node (node (lf 86871821664394) (lf 9329000538) (lf 891817192172601406) (lf 86871821664394)) (node (lf 117111478853827) (lf 7527136367765052981292) (lf 117111478853827) (lf 117111478853827)) (node (lf 134155788370084) (lf 918844283602698312) (lf 134155788370084) (lf 134155788370084)) (node (lf 3162439) (lf 1130507971886301232) (lf 3162439) (lf 3162439))) (node (node (lf 125355869642914) (lf 7527091320773662916632) (lf 125355869642914) (lf 125355869642914)) (node (lf 113263389532298) (lf 8456192052) (lf 113263389532298) (lf 113263389532298)) (node (lf 2105521) (lf 1117018059967332442) (lf 2105521) (lf 2105521)) (node (lf 3473785) (lf 6051162634893771505672) (lf 3473785) (lf 3473785)))) (node (node (node (lf 73735) (lf 94567328596012) (lf 891789699013197836) (lf 73735)) (node (lf 12953460911) (lf 15435874356) (lf 12953460911) (lf 12953460911)) (node (lf 16577667271) (lf 8486457137089800208438) (lf 16577667271) (lf 16577667271)) (node (lf 2007261) (lf 134699570495500) (lf 2007261) (lf 2007261))) (node (node (lf 12013707411) (lf 954868679756480523) (lf 828755800930730020) (lf 12013707411)) (node (lf 96114251522628260181950494) (lf 868442) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1826911) (lf 125351439925306) (lf 1826911) (lf 1826911)) (node (lf 3260709) (lf 101166076616740) (lf 3260709) (lf 3260709))) (node (node (lf 2080595991) (lf 1117019160485757030) (lf 972888582535184458) (lf 2080595991)) (node (lf 8412634141899923931268) (lf 900814491930394668) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 127008828350631) (lf 1035937873914544200) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424597) (lf 138002266783818) (lf 3424597) (lf 3424597))) (node (node (lf 1035927981531652230) (lf 7822284261949826400280) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1695823) (lf 1008918473160097844) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 1035953267077333092) (lf 2007267) (lf 2007267)) (node (lf 3506559) (lf 855758700152012808) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 548875) (lf 83568923705355) (lf 891813890416492552) (lf 548875)) (node (lf 24741897609229) (lf 954846689926742040) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695945) (lf 1117018059967332404) (lf 1695945) (lf 1695945)) (node (lf 2007269) (lf 1130494775062216712) (lf 2007269) (lf 2007269))) (node (node (lf 221195) (lf 136347495333899) (lf 101165002719252) (lf 221195)) (node (lf 65425170161703) (lf 737338) (lf 65425170161703) (lf 65425170161703)) (node (lf 12691900403601361141784) (lf 100064014712886) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3260675) (lf 1103500665894404116) (lf 3260675) (lf 3260675))) (node (node (lf 10256524826167014998022) (lf 1117002668079775816) (lf 882796793409601574) (lf 10256524826167014998022)) (node (lf 12953559225) (lf 900814488306352172) (lf 12953559225) (lf 12953559225)) (node (lf 15101305049) (lf 9150503900445091135552) (lf 15101305049) (lf 15101305049)) (node (lf 3375413) (lf 101166210834470) (lf 3375413) (lf 3375413))) (node (node (lf 1843393) (lf 10201415704) (lf 8781650087062056714310) (lf 1843393)) (node (lf 40136939708425) (lf 8486511174787770613804) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076801067) (lf 9150611993433217990732) (lf 61030076801067) (lf 61030076801067)) (node (lf 3391845) (lf 1130512371275055172) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597579) (lf 1105978) (lf 5682263784414951669772) (lf 1597579)) (node (lf 1433647) (lf 1026904285038542872) (lf 1433647) (lf 1433647)) (node (lf 48933972369429) (lf 1116992771199549494) (lf 48933972369429) (lf 48933972369429)) (node (lf 66528440295513) (lf 134699302060040) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 253969) (lf 1035927978913873974) (lf 765702099425329174) (lf 253969)) (node (lf 136902151184567) (lf 12885934144) (lf 136902151184567) (lf 136902151184567)) (node (lf 136904298930377) (lf 109958276907066) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178765) (lf 134704670638102) (lf 3178765) (lf 3178765))) (node (node (lf 12416393353) (lf 1035944471588290644) (lf 909820590197129258) (lf 12416393353)) (node (lf 14161600707) (lf 864785690750566444) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 1026926275271098432) (lf 15504007331) (lf 15504007331)) (node (lf 3244351) (lf 138001058709546) (lf 3244351) (lf 3244351))) (node (node (lf 12013887651) (lf 900803493190074392) (lf 12013887651) (lf 12013887651)) (node (lf 14564270217) (lf 1008906378532012084) (lf 14564270217) (lf 14564270217)) (node (lf 61030076833871) (lf 1008922873220038740) (lf 61030076833871) (lf 61030076833871)) (node (lf 3285391) (lf 1103500669518282826) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9463472261) (lf 15436144742) (lf 792710503452557324) (lf 9463472261)) (node (lf 12819226795) (lf 11543593004) (lf 12819226795) (lf 12819226795)) (node (lf 121510599237781) (lf 9150485880549023481910) (lf 121510599237781) (lf 121510599237781)) (node (lf 1007675) (lf 134702523580428) (lf 1007675) (lf 1007675))) (node (node (lf 1695903) (lf 9060565050) (lf 972886377069330454) (lf 1695903)) (node (lf 12953559213) (lf 136353133035596) (lf 12953559213) (lf 12953559213)) (node (lf 6510321755) (lf 116556688949306) (lf 6510321755) (lf 6510321755)) (node (lf 3211543) (lf 1130514567479771162) (lf 3211543) (lf 3211543))) (node (node (lf 1810587) (lf 9060728922) (lf 1071961177267748926) (lf 1810587)) (node (lf 125908377182403) (lf 8412580083304722071596) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273482279) (lf 9150539933640156676168) (lf 57731273482279) (lf 57731273482279)) (node (lf 3293511) (lf 1103500667773452336) (lf 3293511) (lf 3293511))) (node (node (lf 125355869642884) (lf 8412535036313332006936) (lf 125355869642884) (lf 125355869642884)) (node (lf 51132458688581) (lf 105559156588596) (lf 51132458688581) (lf 51132458688581)) (node (lf 974947) (lf 8456585306) (lf 974947) (lf 974947)) (node (lf 3219847) (lf 7305541231908302716936) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122439) (lf 94565113888779) (lf 891794094777614356) (lf 1122439)) (node (lf 3691421747) (lf 12214288438) (lf 3691421747) (lf 3691421747)) (node (lf 135254830153938) (lf 1008906378532306998) (lf 135254830153938) (lf 135254830153938)) (node (lf 69826975227967) (lf 137998641578004) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 945853788618653843) (lf 1035933476472012864) (lf 792723701350400036) (lf 945853788618653843)) (node (lf 105565935550638) (lf 126458870415456) (lf 105565935550638) (lf 105565935550638)) (node (lf 12913153249393756454942) (lf 126452293746746) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227943) (lf 1103489671851704356) (lf 3227943) (lf 3227943))) (node (node (lf 6375596055) (lf 8456585227) (lf 999917876880851032) (lf 6375596055)) (node (lf 1630279) (lf 8412634126500250615852) (lf 1630279) (lf 1630279)) (node (lf 1108016365720846534) (lf 8265096220299510841420) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3277145) (lf 138003608961118) (lf 3277145) (lf 3277145))) (node (node (lf 58826892337187) (lf 864774698452910104) (lf 58826892337187) (lf 58826892337187)) (node (lf 6375989319) (lf 1117004865827602484) (lf 6375989319) (lf 6375989319)) (node (lf 2023651) (lf 1117019159479009382) (lf 2023651) (lf 2023651)) (node (lf 10201686040) (lf 74773770190856) (lf 10201686040) (lf 10201686040))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026904286984699928) (lf 101164197412872) (lf 77978150488493595035746308)) (node (lf 11068532859376786292772) (lf 954846691000483864) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1843405) (lf 136347495776308) (lf 1843405) (lf 1843405)) (node (lf 8121147495) (lf 134702523547656) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269899) (lf 100059450884103) (lf 7305793440084505690132) (lf 1269899)) (node (lf 11437512780695877238806) (lf 868410) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14564368537) (lf 954868679756480570) (lf 14564368537) (lf 14564368537)) (node (lf 3350935) (lf 1130534358286712852) (lf 3350935) (lf 3350935))) (node (node (lf 1253401) (lf 112159514902604) (lf 999890383721447462) (lf 1253401)) (node (lf 17248559281) (lf 1008900880973856812) (lf 17248559281) (lf 17248559281)) (node (lf 17248821465) (lf 954868681233039424) (lf 17248821465) (lf 17248821465)) (node (lf 3506485) (lf 1103490771497566246) (lf 3506485) (lf 3506485))) (node (node (lf 2885984291) (lf 774702702684110872) (lf 2885984291) (lf 2885984291)) (node (lf 57730333745221) (lf 1026915280154820652) (lf 57730333745221) (lf 57730333745221)) (node (lf 109412288176133265261609002) (lf 1117004865827848268) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3539301) (lf 1130525565414785092) (lf 3539301) (lf 3539301)))) (node (node (node (lf 7158066364012550996100) (lf 12886040640) (lf 6493920523659648335884) (lf 7158066364012550996100)) (node (lf 7449485359) (lf 1116976278928293912) (lf 7449485359) (lf 7449485359)) (node (lf 51133264076869) (lf 7822284278442500816950) (lf 51133264076869) (lf 51133264076869)) (node (lf 1693419988130267224) (lf 1103463281961631756) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 253959) (lf 100064618856502) (lf 792726996127137814) (lf 253959)) (node (lf 136352328261814) (lf 123158724870216) (lf 136352328261814) (lf 136352328261814)) (node (lf 51133398278219) (lf 112156226453562) (lf 51133398278219) (lf 51133398278219)) (node (lf 3293453) (lf 16845176854) (lf 3293453) (lf 3293453))) (node (node (lf 972878684850651272) (lf 1117009265149542484) (lf 999900284157935664) (lf 972878684850651272)) (node (lf 1613893) (lf 94564040261676) (lf 1613893) (lf 1613893)) (node (lf 55531981545509) (lf 1035933475868033088) (lf 55531981545509) (lf 55531981545509)) (node (lf 3375425) (lf 1130514568553513002) (lf 3375425) (lf 3375425))) (node (node (lf 29140078338083) (lf 1008889885857579032) (lf 29140078338083) (lf 29140078338083)) (node (lf 58829979623499) (lf 105557411708980) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503584176538181550126) (lf 1035944470984310868) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3359091) (lf 1130534361910591562) (lf 3359091) (lf 3359091)))) (node (node (node (lf 10000375941) (lf 1138794) (lf 828755799320117260) (lf 10000375941)) (node (lf 16040583343) (lf 475188) (lf 16040583343) (lf 16040583343)) (node (lf 9003002018649834406036) (lf 8265060179407863906358) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 893021) (lf 1103489670241091596) (lf 893021) (lf 893021))) (node (node (lf 3288473613) (lf 136347495383051) (lf 122052770775062) (lf 3288473613)) (node (lf 35738356244535) (lf 125358553464916) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321741) (lf 7114276922) (lf 6510321741) (lf 6510321741)) (node (lf 3326231) (lf 1130534358689366042) (lf 3326231) (lf 3326231))) (node (node (lf 1548437) (lf 123154631311456) (lf 999906881764573252) (lf 1548437)) (node (lf 117111478853765) (lf 864785694911365164) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731273252903) (lf 109958277054536) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375437) (lf 138000521297968) (lf 3375437) (lf 3375437))) (node (node (lf 10847144912193109417990) (lf 864774695634288664) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 100344827939107644646129676) (lf 954873077803057204) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1007699) (lf 9150612004428334268512) (lf 1007699) (lf 1007699)) (node (lf 3441021) (lf 828743704423596040) (lf 3441021) (lf 3441021)))) (node (node (node (lf 40133852274697) (lf 100064618266676) (lf 828753600833699860) (lf 40133852274697)) (node (lf 3959873587) (lf 116560447045686) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 1116992771199811638) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902398014) (lf 1130494775867523092) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10182836929063844724740) (lf 105562176995392) (lf 828755801064947750) (lf 10182836929063844724740)) (node (lf 105015575691422) (lf 126459138850916) (lf 105015575691422) (lf 105015575691422)) (node (lf 1843297) (lf 7822320312737077985344) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 1103492970386636836) (lf 3162411) (lf 3162411))) (node (node (lf 1826975) (lf 94568200896536) (lf 130854232637544) (lf 1826975)) (node (lf 12027736542807803314182) (lf 918828890439909420) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1108016365720617126) (lf 954875279644983372) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3440987) (lf 138004682702958) (lf 3440987) (lf 3440987))) (node (node (lf 90067113590792198824411146) (lf 900803494398197784) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695943) (lf 1026937269984591924) (lf 1695943) (lf 1695943)) (node (lf 2056403) (lf 138000521404464) (lf 2056403) (lf 2056403)) (node (lf 819738704125280280) (lf 6493992579054663139336) (lf 819738704125280280) (lf 819738704125280280)))))) (node (node (node (node (node (lf 90117) (lf 864774695634010123) (lf 6494019600652427411464) (lf 90117)) (node (lf 95669055742090) (lf 9150485864056349065240) (lf 95669055742090) (lf 95669055742090)) (node (lf 16040714443) (lf 126450683035700) (lf 16040714443) (lf 16040714443)) (node (lf 9224480056518695862450) (lf 1103463281693196296) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 9740205143287027277830) (lf 116553870114827) (lf 6494019607249497178132) (lf 9740205143287027277830)) (node (lf 1387172460461703188) (lf 12214681654) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 48933972287513) (lf 9150593966940080570422) (lf 48933972287513) (lf 48933972287513)) (node (lf 2105569) (lf 138001058529300) (lf 2105569) (lf 2105569))) (node (node (lf 14295408787) (lf 1008916276754251848) (lf 909828290939273254) (lf 14295408787)) (node (lf 12953575613) (lf 136354877866086) (lf 12953575613) (lf 12953575613)) (node (lf 193520556818520) (lf 900825487046672448) (lf 193520556818520) (lf 193520556818520)) (node (lf 3326251) (lf 134701181108260) (lf 3326251) (lf 3326251))) (node (node (lf 1581215) (lf 109961363914776) (lf 972885278631592004) (lf 1581215)) (node (lf 15503794375) (lf 954857687458938924) (lf 15503794375) (lf 15503794375)) (node (lf 66527500738633) (lf 112158642487372) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277151) (lf 1103500668712976446) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597573) (lf 11543830572) (lf 7969876220142187741192) (lf 1597573)) (node (lf 97318390243469) (lf 1116976278525394968) (lf 97318390243469) (lf 97318390243469)) (node (lf 12470404363979179180050) (lf 918834384642457654) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 16712130791) (lf 1103490769484300296) (lf 16712130791) (lf 16712130791))) (node (node (lf 9887797105876965343236) (lf 900819990092513334) (lf 891794097059708948) (lf 9887797105876965343236)) (node (lf 855785096552530086) (lf 116561118134336) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14564270233) (lf 105560230330426) (lf 14564270233) (lf 14564270233)) (node (lf 3383707) (lf 16443179030) (lf 3383707) (lf 3383707))) (node (node (lf 1261056275853246472) (lf 1117004867103031372) (lf 909828291207708714) (lf 1261056275853246472)) (node (lf 5570601027) (lf 7527091331768779194412) (lf 5570601027) (lf 5570601027)) (node (lf 7181492323) (lf 105560230543424) (lf 7181492323) (lf 7181492323)) (node (lf 3522871) (lf 1130525563401519142) (lf 3522871) (lf 3522871))) (node (node (lf 11208532131) (lf 8412490000317058220056) (lf 11208532131) (lf 11208532131)) (node (lf 119310502125765) (lf 1035922480751755308) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315742797) (lf 1035944469373599828) (lf 7315742797) (lf 7315742797)) (node (lf 3391851) (lf 1130514570432561222) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4630585349) (lf 14228217940) (lf 7453151215494289850380) (lf 4630585349)) (node (lf 7449468967) (lf 109962706092076) (lf 7449468967) (lf 7449468967)) (node (lf 102762974708232082422267924) (lf 864791191127326774) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9445854497302812229816) (lf 1103472078054785036) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1302667) (lf 116557561364538) (lf 111063023042582) (lf 1302667)) (node (lf 34638576115739) (lf 13422805064) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909840411) (lf 1117004865827602490) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293455) (lf 1130496975293464602) (lf 3293455) (lf 3293455))) (node (node (lf 10404369013426501148682) (lf 126452897726554) (lf 891809490222497840) (lf 10404369013426501148682)) (node (lf 97926090784102505085681668) (lf 1116987273641410604) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076771388835266596) (lf 8265060189303468556360) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178821) (lf 1130534359763107882) (lf 3178821) (lf 3178821))) (node (node (lf 125905692565667) (lf 819738698957897752) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291233317385788735498) (lf 123151745237044) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2105583) (lf 1117015860944044122) (lf 2105583) (lf 2105583)) (node (lf 3408249) (lf 1130534363252768862) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13221798021) (lf 94567328546860) (lf 972878683977744396) (lf 13221798021)) (node (lf 1369121227842879504) (lf 737332) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14564352199) (lf 918834387998048310) (lf 14564352199) (lf 14564352199)) (node (lf 2105589) (lf 1103500665357533196) (lf 2105589) (lf 2105589))) (node (node (lf 5570207763) (lf 900825487650652224) (lf 1071957876719599642) (lf 5570207763)) (node (lf 96111964126363120197550110) (lf 15033172058) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832804045) (lf 123152416636986) (lf 14832804045) (lf 14832804045)) (node (lf 3277083) (lf 1103478676735262756) (lf 3277083) (lf 3277083))) (node (node (lf 14832279693) (lf 1117018059967332363) (lf 999907981276201030) (lf 14832279693)) (node (lf 125908377182341) (lf 8486403088396713525292) (lf 125908377182341) (lf 125908377182341)) (node (lf 108203214782563847118798918) (lf 1026930673317609544) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277139) (lf 138001864130628) (lf 3277139) (lf 3277139))) (node (node (lf 819750800901554310) (lf 1026904284635545624) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14832738501) (lf 109959619084340) (lf 14832738501) (lf 14832738501)) (node (lf 111830139851395718072385586) (lf 1117015860944126048) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3383707) (lf 8191020976244990836744) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286727) (lf 954846692946640920) (lf 7969786148149640167432) (lf 286727)) (node (lf 26941055131685) (lf 8412634115505134338072) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101190349) (lf 1026943867054456884) (lf 15101190349) (lf 15101190349)) (node (lf 958549) (lf 1130488177992351752) (lf 958549) (lf 958549))) (node (node (lf 900803497552822404) (lf 125351036878859) (lf 855785094202769428) (lf 900803497552822404)) (node (lf 34638307680295) (lf 13422362682) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526963769369) (lf 1026920779055136822) (lf 66526963769369) (lf 66526963769369)) (node (lf 3219847) (lf 1103490770289606676) (lf 3219847) (lf 3219847))) (node (node (lf 954846693886673028) (lf 109960223342664) (lf 1071957877524906022) (lf 954846693886673028)) (node (lf 12953575601) (lf 16644030584) (lf 12953575601) (lf 12953575601)) (node (lf 1843423) (lf 8412634137495366893632) (lf 1843423) (lf 1843423)) (node (lf 3211569) (lf 1130500274633703462) (lf 3211569) (lf 3211569))) (node (node (lf 15101075615) (lf 123155503644696) (lf 8191327255104513048646) (lf 15101075615)) (node (lf 1646665) (lf 1116987273641672748) (lf 1646665) (lf 1646665)) (node (lf 61030211084331) (lf 9150593979034708475980) (lf 61030211084331) (lf 61030211084331)) (node (lf 3440993) (lf 138001460822078) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1597575) (lf 425995) (lf 972852293282758664) (lf 1597575)) (node (lf 846773498580123788) (lf 9150593950447406153752) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1728707) (lf 1026920777309962294) (lf 1728707) (lf 1728707)) (node (lf 16577781943) (lf 1103500665089097736) (lf 16577781943) (lf 16577781943))) (node (node (lf 13758472325) (lf 100064886997046) (lf 1071938082557460500) (lf 13758472325)) (node (lf 1107989974287311014) (lf 126456722931776) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 123709622493337) (lf 109957203165242) (lf 123709622493337) (lf 123709622493337)) (node (lf 3260681) (lf 138001863180310) (lf 3260681) (lf 3260681))) (node (node (lf 101715094446217) (lf 116557561413716) (lf 1071957877793341482) (lf 101715094446217)) (node (lf 14161584323) (lf 8412535047308448284716) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 8486511185782886891584) (lf 15369789635) (lf 15369789635)) (node (lf 3473723) (lf 1103478677137915946) (lf 3473723) (lf 3473723))) (node (node (lf 11476983971) (lf 774702707247513624) (lf 11476983971) (lf 11476983971)) (node (lf 14564270277) (lf 900819985864507444) (lf 14564270277) (lf 14564270277)) (node (lf 7315497005) (lf 8486511196778003169364) (lf 7315497005) (lf 7315497005)) (node (lf 3539307) (lf 138001997692998) (lf 3539307) (lf 3539307)))) (node (node (node (lf 2483200005) (lf 15033524320) (lf 8781316788803793485836) (lf 2483200005)) (node (lf 12819243183) (lf 123156845821996) (lf 12819243183) (lf 12819243183)) (node (lf 121510330785989) (lf 900819987072614454) (lf 121510330785989) (lf 121510330785989)) (node (lf 1040507) (lf 1130496974353940492) (lf 1040507) (lf 1040507))) (node (node (lf 1433735) (lf 123154631229498) (lf 972881979022753814) (lf 1433735)) (node (lf 11585104751532957909018) (lf 125358016593996) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825608357357895706) (lf 1026937269984591930) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3277077) (lf 1130507970409906202) (lf 3277077) (lf 3277077))) (node (node (lf 1269909) (lf 136347495645195) (lf 909831590682116158) (lf 1269909)) (node (lf 125907571876035) (lf 7822284272944942678060) (lf 125907571876035) (lf 125907571876035)) (node (lf 1099004218327990436) (lf 8265096218100487585864) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3211591) (lf 1130511270421233712) (lf 3211591) (lf 3211591))) (node (node (lf 1026915284114751620) (lf 7822239225953552613400) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112163810721930) (lf 900825483422728244) (lf 112163810721930) (lf 112163810721930)) (node (lf 17181819056) (lf 126450951569498) (lf 17181819056) (lf 17181819056)) (node (lf 3506553) (lf 6272523563778688778248) (lf 3506553) (lf 3506553)))) (node (node (node (lf 188423) (lf 900814492534374444) (lf 972854492306014220) (lf 188423)) (node (lf 12953460909) (lf 868404) (lf 12953460909) (lf 12953460909)) (node (lf 14967005383) (lf 954863183674900534) (lf 14967005383) (lf 14967005383)) (node (lf 2007229) (lf 1103512759985618956) (lf 2007229) (lf 2007229))) (node (node (lf 14161191059) (lf 1008911876090232843) (lf 7453250307880231714852) (lf 14161191059)) (node (lf 106115691372719) (lf 16643981402) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825498701915) (lf 125352782102586) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309861) (lf 138001058660388) (lf 3309861) (lf 3309861))) (node (node (lf 4228112411) (lf 126453166358630) (lf 999910180299456586) (lf 4228112411)) (node (lf 8412670170696942895236) (lf 7822338316140471222316) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 135805726941383) (lf 109959619362888) (lf 135805726941383) (lf 135805726941383)) (node (lf 3473749) (lf 134704671424600) (lf 3473749) (lf 3473749))) (node (node (lf 8486322024707295297670) (lf 864774697379168280) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302214727) (lf 1026932871938015284) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 1117018059967381604) (lf 2007251) (lf 2007251)) (node (lf 3539327) (lf 891787497707847688) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 286739) (lf 83572212580376) (lf 909828288926007304) (lf 286739)) (node (lf 59926403964965) (lf 8265096191712208519192) (lf 59926403964965) (lf 59926403964965)) (node (lf 1843407) (lf 125352782102580) (lf 1843407) (lf 1843407)) (node (lf 2007253) (lf 1103475376321282056) (lf 2007253) (lf 2007253))) (node (node (lf 352267) (lf 136348770959412) (lf 7305766418486741418004) (lf 352267)) (node (lf 65425170161687) (lf 15033172026) (lf 65425170161687) (lf 65425170161687)) (node (lf 15101272277) (lf 1116992771602710582) (lf 15101272277) (lf 15101272277)) (node (lf 3285391) (lf 1130525562193559572) (lf 3285391) (lf 3285391))) (node (node (lf 10256632912558071889926) (lf 109960223506504) (lf 7969885243834116915238) (lf 10256632912558071889926)) (node (lf 12953526449) (lf 918828887084269612) (lf 12953526449) (lf 12953526449)) (node (lf 1843421) (lf 954868680159297600) (lf 1843421) (lf 1843421)) (node (lf 3391797) (lf 138001058676774) (lf 3391797) (lf 3391797))) (node (node (lf 123158188507288) (lf 136349643374616) (lf 1071978764487688286) (lf 123158188507288)) (node (lf 57730333745223) (lf 1008900881645305900) (lf 57730333745223) (lf 57730333745223)) (node (lf 61030076604459) (lf 1026932873683042380) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424613) (lf 1130514570298343492) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1335443) (lf 475147) (lf 6051198665889813790732) (lf 1335443)) (node (lf 3288719403) (lf 1026904286380720152) (lf 3288719403) (lf 3288719403)) (node (lf 51132995625029) (lf 100064014319670) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872496543863466164312) (lf 137997836943368) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 385041) (lf 100064887128118) (lf 792723697592205334) (lf 385041)) (node (lf 136901614297241) (lf 112163608428616) (lf 136901614297241) (lf 136901614297241)) (node (lf 9150593986187708924056) (lf 1117002666804314170) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3195149) (lf 138003205521430) (lf 3195149) (lf 3195149))) (node (node (lf 14563877001) (lf 116555346771979) (lf 972870984980430890) (lf 14563877001)) (node (lf 15235342531) (lf 900814488306401324) (lf 15235342531) (lf 15235342531)) (node (lf 1035953273856082082) (lf 9150611986836148224064) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3277119) (lf 1130507971483648042) (lf 3277119) (lf 3277119))) (node (node (lf 15235113123) (lf 918817891967991832) (lf 15235113123) (lf 15235113123)) (node (lf 972888033719779464) (lf 1026920777309929524) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 69826438324303) (lf 1026937270387376212) (lf 69826438324303) (lf 69826438324303)) (node (lf 3309935) (lf 1130522267282505802) (lf 3309935) (lf 3309935)))) (node (node (node (lf 10000343173) (lf 15435874315) (lf 7453223273088327909388) (lf 10000343173)) (node (lf 16040452267) (lf 136350985551916) (lf 16040452267) (lf 16040452267)) (node (lf 119311307415701) (lf 900819989488533558) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007725) (lf 138001058463756) (lf 1007725) (lf 1007725))) (node (node (lf 1695919) (lf 7114014731) (lf 999907975236206614) (lf 1695919)) (node (lf 1581245) (lf 13691240524) (lf 1581245) (lf 1581245)) (node (lf 6241869909) (lf 123151745499194) (lf 6241869909) (lf 6241869909)) (node (lf 3227927) (lf 1130522264061280282) (lf 3227927) (lf 3227927))) (node (node (lf 10403094669) (lf 8456454155) (lf 891820490707484740) (lf 10403094669)) (node (lf 117111747322053) (lf 8486367059599694495788) (lf 117111747322053) (lf 117111747322053)) (node (lf 61029942616135) (lf 954873080621727816) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342663) (lf 1130522265537675312) (lf 3342663) (lf 3342663))) (node (node (lf 1368103) (lf 8486322012608304431128) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 1008911876090232884) (lf 42336231399437) (lf 42336231399437)) (node (lf 974931) (lf 136347898544218) (lf 974931) (lf 974931)) (node (lf 3375485) (lf 7969624018563054534664) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1368199) (lf 94567328989228) (lf 81370839957524) (lf 1368199)) (node (lf 3959857203) (lf 105565330604086) (lf 3959857203) (lf 3959857203)) (node (lf 135254427451590) (lf 1026920777310224438) (lf 135254427451590) (lf 135254427451590)) (node (lf 69826438225983) (lf 1103466581033435156) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1220629) (lf 105560230330379) (lf 855785095276511268) (lf 1220629)) (node (lf 105565935550622) (lf 15033253984) (lf 105565935550622) (lf 105565935550622)) (node (lf 12913288357382577569822) (lf 136347495776314) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3260711) (lf 1130511269615927332) (lf 3260711) (lf 3260711))) (node (node (lf 6375858207) (lf 136348502573176) (lf 118759604682840) (lf 6375858207)) (node (lf 56629748359235) (lf 8486421102795223040044) (lf 56629748359235) (lf 56629748359235)) (node (lf 1108016365720846502) (lf 8412670172889455689804) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342681) (lf 16443179112) (lf 3342681) (lf 3342681))) (node (node (lf 58827831877675) (lf 864774699795087384) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731143) (lf 112158642372660) (lf 7449731143) (lf 7449731143)) (node (lf 2023635) (lf 136347898544234) (lf 2023635) (lf 2023635)) (node (lf 774702708119928856) (lf 828747002958528520) (lf 774702708119928856) (lf 774702708119928856))))) (node (node (node (node (lf 1106053) (lf 1035911486239457304) (lf 1071957875511640072) (lf 1106053)) (node (lf 97318390292645) (lf 9150539907251877609496) (lf 97318390292645) (lf 97318390292645)) (node (lf 1843401) (lf 8456585268) (lf 1843401) (lf 1843401)) (node (lf 8121147447) (lf 138001058430984) (lf 8121147447) (lf 8121147447))) (node (node (lf 1400971) (lf 100064618299446) (lf 882786897804951572) (lf 1400971)) (node (lf 101717107957927) (lf 16643981370) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272265) (lf 105559156588602) (lf 15101272265) (lf 15101272265)) (node (lf 3416479) (lf 137999044263958) (lf 3416479) (lf 3416479))) (node (node (lf 13745439023113) (lf 1008918476045942860) (lf 8781650069469870669862) (lf 13745439023113)) (node (lf 9445602264933595545776) (lf 1026915279751774252) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 2105569) (lf 9150539929242110165056) (lf 2105569) (lf 2105569)) (node (lf 3522869) (lf 1130512369261789222) (lf 3522869) (lf 3522869))) (node (node (lf 3422855203) (lf 7084324427007554584600) (lf 3422855203) (lf 3422855203)) (node (lf 48933166948361) (lf 9150611975841031946284) (lf 48933166948361) (lf 48933166948361)) (node (lf 109412288176133265261412394) (lf 112158642618444) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3457383) (lf 134703328591940) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1089541) (lf 13422878792) (lf 828743704692031500) (lf 1089541)) (node (lf 3154468903) (lf 11543150636) (lf 3154468903) (lf 3154468903)) (node (lf 51133264076821) (lf 864791190053584950) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905775325369) (lf 1130484879725854732) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 385055) (lf 105562176487482) (lf 101166881308694) (lf 385055)) (node (lf 1116998273120780440) (lf 125357748158536) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 51133398278171) (lf 1008918473160097850) (lf 51133398278171) (lf 51133398278171)) (node (lf 3162383) (lf 138004682096662) (lf 3162383) (lf 3162383))) (node (node (lf 1269787) (lf 116557293273172) (lf 101166881767472) (lf 1269787)) (node (lf 46734412161093) (lf 1008900880973905964) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731139018789) (lf 1116998268758081600) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408193) (lf 1103500667370799146) (lf 3408193) (lf 3408193))) (node (node (lf 55528894275619) (lf 1026904284635496472) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829979639883) (lf 109955995090996) (lf 58829979639883) (lf 58829979639883)) (node (lf 110621361574202983892762670) (lf 1117009263874359380) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3391859) (lf 1130525566756962392) (lf 3391859) (lf 3391859)))) (node (node (node (lf 11074117765) (lf 16644104312) (lf 765688909446594572) (lf 11074117765)) (node (lf 8781505959783715651750) (lf 12885426228) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9002984002601856041108) (lf 8412634131997808754742) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1711434936395595868) (lf 1103490769752735756) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 3288473609) (lf 136348770959418) (lf 828753601236353050) (lf 3288473609)) (node (lf 69823350956091) (lf 126458065109076) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241820749) (lf 136347495645242) (lf 6241820749) (lf 6241820749)) (node (lf 3424537) (lf 1103473179177041956) (lf 3424537) (lf 3424537))) (node (node (lf 1810581) (lf 1117015861950873696) (lf 107764488405060) (lf 1810581)) (node (lf 125907571875973) (lf 7527172396562072010796) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029808365607) (lf 109959619231816) (lf 61029808365607) (lf 61029808365607)) (node (lf 3391821) (lf 1130534360165761072) (lf 3391821) (lf 3391821))) (node (node (lf 88859811120685952352403462) (lf 900803493190123544) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12249124504285601103884) (lf 109957203165236) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1007667) (lf 1026943868799320160) (lf 1007667) (lf 1007667)) (node (lf 3473789) (lf 7010429355525432049672) (lf 3473789) (lf 3473789)))) (node (node (node (lf 9739988966106397196292) (lf 100064886702132) (lf 7010510426915794632724) (lf 9739988966106397196292)) (node (lf 12282388643) (lf 12214550582) (lf 12282388643) (lf 12282388643)) (node (lf 53332287332425) (lf 100064014581814) (lf 53332287332425) (lf 53332287332425)) (node (lf 14093884496544365527102) (lf 1103475377126588436) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10182981044251920580612) (lf 105561572507659) (lf 828759099599880230) (lf 10182981044251920580612)) (node (lf 1581121) (lf 15301689444) (lf 1581121) (lf 1581121)) (node (lf 53332690051161) (lf 900825484630753344) (lf 53332690051161) (lf 53332690051161)) (node (lf 3195179) (lf 1130514568150859812) (lf 3195179) (lf 3195179))) (node (node (lf 12819095707) (lf 10200973336) (lf 891817186803892286) (lf 12819095707)) (node (lf 12027736546106405347334) (lf 8265096202707324796972) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 9076870067985174806694) (lf 1008918473160212556) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473755) (lf 1103489673596534846) (lf 3473755) (lf 3473755))) (node (node (lf 90068884478223274941366282) (lf 8265042148516679974936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1827023) (lf 1117009263874179124) (lf 1827023) (lf 1827023)) (node (lf 2056371) (lf 134703328747588) (lf 2056371) (lf 2056371)) (node (lf 819738704393715736) (lf 828752500516749320) (lf 819738704393715736) (lf 819738704393715736)))))) (node (node (node (node (node (lf 155653) (lf 900803497418096664) (lf 828755799051681800) (lf 155653)) (node (lf 94569476931722) (lf 900803496814116888) (lf 94569476931722) (lf 94569476931722)) (node (lf 14966972615) (lf 7114276916) (lf 14966972615) (lf 14966972615)) (node (lf 2007157) (lf 1130484879457419272) (lf 2007157) (lf 2007157))) (node (node (lf 83572078723204) (lf 6040223755) (lf 765693307493105684) (lf 83572078723204)) (node (lf 11363716796102272647188) (lf 136351656640566) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526426865689) (lf 1008906380545622070) (lf 66526426865689) (lf 66526426865689)) (node (lf 2105537) (lf 1103486372243030036) (lf 2105537) (lf 2105537))) (node (node (lf 14295441557) (lf 1008916277022687304) (lf 972878685722574886) (lf 14295441557)) (node (lf 106115691389105) (lf 15436071014) (lf 106115691389105) (lf 106115691389105)) (node (lf 193520556802136) (lf 7822338327135587500096) (lf 193520556802136) (lf 193520556802136)) (node (lf 3440941) (lf 1103512761596231716) (lf 3440941) (lf 3440941))) (node (node (lf 1843359) (lf 112160387203096) (lf 1071964470836527172) (lf 1843359)) (node (lf 15503777987) (lf 1008900880974168108) (lf 15503777987) (lf 15503777987)) (node (lf 1621353597059760200) (lf 8412724216084984234060) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3318163) (lf 1130522266477199422) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1138823) (lf 11543085067) (lf 7453376393276635529224) (lf 1138823)) (node (lf 103915460010125) (lf 8412724187497681911832) (lf 103915460010125) (lf 103915460010125)) (node (lf 1745107) (lf 954863182198292534) (lf 1745107) (lf 1745107)) (node (lf 2040055) (lf 1130512367248523272) (lf 2040055) (lf 2040055))) (node (node (lf 81000834017446539126980612) (lf 918834388602028086) (lf 8781541973183208931348) (lf 81000834017446539126980612)) (node (lf 9076653869361651925158) (lf 12885639232) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711884953) (lf 1116998268757737530) (lf 16711884953) (lf 16711884953)) (node (lf 3178761) (lf 16845832214) (lf 3178761) (lf 3178761))) (node (node (lf 10268876937) (lf 112158642372619) (lf 972878685991010346) (lf 10268876937)) (node (lf 5033746499) (lf 7822239236948668891180) (lf 5033746499) (lf 5033746499)) (node (lf 6913024067) (lf 1116998268757950528) (lf 6913024067) (lf 6913024067)) (node (lf 3359035) (lf 134701315325990) (lf 3359035) (lf 3359035))) (node (node (lf 11476967587) (lf 8486276976612030644248) (lf 11476967587) (lf 11476967587)) (node (lf 110514274869385) (lf 1116987273641803820) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742765) (lf 116555346821204) (lf 7315742765) (lf 7315742765)) (node (lf 3441003) (lf 1103500669249847366) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1409392645) (lf 1106010) (lf 7969660049559096819724) (lf 1409392645)) (node (lf 7449600047) (lf 112161729380396) (lf 7449600047) (lf 7449600047)) (node (lf 102762974726246480931749908) (lf 9150449851752004452406) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1121531563521802424) (lf 1130493675819008012) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1433739) (lf 9060433978) (lf 118759604551702) (lf 1433739)) (node (lf 34638576050203) (lf 116561923440716) (lf 34638576050203) (lf 34638576050203)) (node (lf 50033349713947) (lf 112158642372666) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326223) (lf 1130500273828397082) (lf 3326223) (lf 3326223))) (node (node (lf 85232590957989897410068490) (lf 126453166162010) (lf 972874283515314224) (lf 85232590957989897410068490)) (node (lf 97926681079912863791333380) (lf 94566456180780) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 125909316706469) (lf 8412634141893413404744) (lf 125909316706469) (lf 125909316706469)) (node (lf 3195205) (lf 134702523875376) (lf 3195205) (lf 3195205))) (node (node (lf 125905692565637) (lf 7084369463003828371480) (lf 125905692565637) (lf 125905692565637)) (node (lf 927853687049044106) (lf 125351036928052) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17248936113) (lf 123153758814298) (lf 17248936113) (lf 17248936113)) (node (lf 3424633) (lf 138004682096744) (lf 3424633) (lf 3424633)))) (node (node (node (lf 7231862348606289805445) (lf 819749699509993516) (lf 101164465848332) (lf 7231862348606289805445)) (node (lf 1369129474381430800) (lf 15033172020) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14967054535) (lf 8265096208204882935862) (lf 14967054535) (lf 14967054535)) (node (lf 2105565) (lf 1103503963892465676) (lf 2105565) (lf 2105565))) (node (node (lf 1812127763) (lf 918839886160166976) (lf 8191210137324945391642) (lf 1812127763)) (node (lf 96114251527134608856825886) (lf 15301640282) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1810645) (lf 1117015860944044090) (lf 1810645) (lf 1810645)) (node (lf 3293467) (lf 1130500274499485732) (lf 3293467) (lf 3293467))) (node (node (lf 990895282450497676) (lf 125352782102539) (lf 108864000032838) (lf 990895282450497676)) (node (lf 8412670172896167502018) (lf 900814490588217388) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 108203214782563847118798886) (lf 9150611991234194735176) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375445) (lf 134703463465030) (lf 3375445) (lf 3375445))) (node (node (lf 1035923583015338118) (lf 83571339903000) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758931085) (lf 954875276826345524) (lf 13758931085) (lf 13758931085)) (node (lf 2023669) (lf 123153758896224) (lf 2023669) (lf 2023669)) (node (lf 3408255) (lf 666607518621007880) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 155659) (lf 954846693215076376) (lf 855785093397463048) (lf 155659)) (node (lf 26941055131661) (lf 8486421091800106762264) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695949) (lf 1035951066443415604) (lf 1695949) (lf 1695949)) (node (lf 958517) (lf 1103472077786349576) (lf 958517) (lf 958517))) (node (node (lf 109961364447366) (lf 126453166161972) (lf 891813891221798932) (lf 109961364447366)) (node (lf 34638307680279) (lf 13690830906) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526426767385) (lf 1035927976967716918) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227907) (lf 1130512368053829652) (lf 3227907) (lf 3227907))) (node (node (lf 30238650343447) (lf 109958276907019) (lf 7305766428382346068006) (lf 30238650343447)) (node (lf 17248559295) (lf 94561892728876) (lf 17248559295) (lf 17248559295)) (node (lf 17248821471) (lf 8486421113790339317824) (lf 17248821471) (lf 17248821471)) (node (lf 3244337) (lf 101166210785318) (lf 3244337) (lf 3244337))) (node (node (lf 1581209) (lf 125354526933016) (lf 972886378143219782) (lf 1581209)) (node (lf 48933166964805) (lf 94566456442924) (lf 48933166964805) (lf 48933166964805)) (node (lf 59930564976683) (lf 1008918475173527628) (lf 59930564976683) (lf 59930564976683)) (node (lf 3490145) (lf 1130534361105285182) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1204363) (lf 1138740) (lf 999873891047030792) (lf 1204363)) (node (lf 846771849111306380) (lf 1008889887871205400) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1728659) (lf 1035927976698921014) (lf 1728659) (lf 1728659)) (node (lf 2023607) (lf 1130522262853320712) (lf 2023607) (lf 2023607))) (node (node (lf 13758734477) (lf 1008906381418037302) (lf 855768595756695574) (lf 13758734477)) (node (lf 1107989974220161190) (lf 12885770304) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 136903762026697) (lf 1008916274136809530) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293449) (lf 138001997414422) (lf 3293449) (lf 3293449))) (node (node (lf 119307280490633) (lf 1008922873824018516) (lf 7453340383171314171946) (lf 119307280490633)) (node (lf 15235326147) (lf 8486322023603420708908) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 1008911876761583680) (lf 15369789603) (lf 15369789603)) (node (lf 3522875) (lf 1130500274902138922) (lf 3522875) (lf 3522875))) (node (node (lf 12013854883) (lf 819738698689445912) (lf 12013854883) (lf 12013854883)) (node (lf 13490495625) (lf 954863182198259764) (lf 13490495625) (lf 13490495625)) (node (lf 1957999) (lf 1008922871877861460) (lf 1957999) (lf 1957999)) (node (lf 3162479) (lf 1103512763877933126) (lf 3162479) (lf 3162479)))) (node (node (node (lf 4630683653) (lf 15301640199) (lf 738667307118805004) (lf 4630683653)) (node (lf 16040468655) (lf 125355869110316) (lf 16040468655) (lf 16040468655)) (node (lf 117112149942421) (lf 8265042165009354391606) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007723) (lf 1103478675124649996) (lf 1007723) (lf 1007723))) (node (node (lf 1695879) (lf 125351036928011) (lf 999903577189629974) (lf 1695879)) (node (lf 11585104751532957843482) (lf 126457528238156) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584816600607743361050) (lf 116555346772026) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326229) (lf 1130511268944838682) (lf 3326229) (lf 3326229))) (node (node (lf 1269901) (lf 136348770959450) (lf 972881985465417790) (lf 1269901)) (node (lf 117111747289283) (lf 864785692495446060) (lf 117111747289283) (lf 117111747289283)) (node (lf 134155788124324) (lf 8412670170690432434248) (lf 134155788124324) (lf 134155788124324)) (node (lf 3227975) (lf 1130512369932877872) (lf 3227975) (lf 3227975))) (node (node (lf 125355399856260) (lf 819738701105381400) (lf 125355399856260) (lf 125355399856260)) (node (lf 113263322349706) (lf 918839882200645684) (lf 113263322349706) (lf 113263322349706)) (node (lf 958547) (lf 126452293746778) (lf 958547) (lf 958547)) (node (lf 3539321) (lf 6493884492663606050824) (lf 3539321) (lf 3539321)))) (node (node (node (lf 319495) (lf 954857688331354156) (lf 101165002047508) (lf 319495)) (node (lf 105564995961004) (lf 16643981364) (lf 105564995961004) (lf 105564995961004)) (node (lf 1108007568621060294) (lf 9150539923744552026166) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1810621) (lf 1130534357749841932) (lf 1810621) (lf 1810621))) (node (node (lf 12013756563) (lf 1026926277217255488) (lf 765702103586127908) (lf 12013756563)) (node (lf 106115691372703) (lf 1032282) (lf 106115691372703) (lf 106115691372703)) (node (lf 69825364451407) (lf 126450951569466) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162407) (lf 1103486373316771876) (lf 3162407) (lf 3162407))) (node (node (lf 6375596059) (lf 136347495776267) (lf 111063023288394) (lf 6375596059)) (node (lf 8412670172895966150788) (lf 918828888023990316) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143297191) (lf 1117002667207360584) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490133) (lf 118759604838488) (lf 3490133) (lf 3490133))) (node (node (lf 1400875) (lf 8265006119719660945432) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 1035940071326974004) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 125352782151780) (lf 2007219) (lf 2007219)) (node (lf 83571943604235) (lf 972852292208476168) (lf 83571943604235) (lf 83571943604235))))) (node (node (node (node (lf 548883) (lf 1008889888475185176) (lf 972878683709308936) (lf 548883)) (node (lf 26941055082509) (lf 8412670144302153367576) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101173961) (lf 1117019159478976564) (lf 15101173961) (lf 15101173961)) (node (lf 2023543) (lf 1130496974085505032) (lf 2023543) (lf 2023543))) (node (node (lf 614411) (lf 8456142859) (lf 7969849205141493235732) (lf 614411)) (node (lf 11437512784544503578662) (lf 15301640250) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564368585) (lf 900825483422728250) (lf 14564368585) (lf 14564368585)) (node (lf 3293443) (lf 134700107366420) (lf 3293443) (lf 3293443))) (node (node (lf 10256632915856673923078) (lf 109959619084299) (lf 8191246172719034187814) (lf 10256632915856673923078)) (node (lf 141300197695665) (lf 954857684640104492) (lf 141300197695665) (lf 141300197695665)) (node (lf 17248821465) (lf 8265096213702441074752) (lf 17248821465) (lf 17248821465)) (node (lf 3424565) (lf 1130507971215212582) (lf 3424565) (lf 3424565))) (node (node (lf 1335331) (lf 10201579544) (lf 1335331) (lf 1335331)) (node (lf 48933166964745) (lf 9150593961442522431532) (lf 48933166964745) (lf 48933166964745)) (node (lf 58830516477995) (lf 1035940071595622476) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457381) (lf 1103500669115629636) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597587) (lf 1138746) (lf 6124985642184786214924) (lf 1597587)) (node (lf 3288719399) (lf 9150620972045170425880) (lf 3288719399) (lf 3288719399)) (node (lf 51132995624981) (lf 7379562420672666271798) (lf 51132995624981) (lf 51132995624981)) (node (lf 1693419988264583272) (lf 1103512759717183496) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 647185) (lf 1116992772206690358) (lf 101166210138134) (lf 647185)) (node (lf 136902151184537) (lf 116561655005256) (lf 136902151184537) (lf 136902151184537)) (node (lf 52233044189259) (lf 109959619084346) (lf 52233044189259) (lf 52233044189259)) (node (lf 3244301) (lf 138003608223766) (lf 3244301) (lf 3244301))) (node (node (lf 14564139161) (lf 116557561544788) (lf 855785096081817648) (lf 14564139161)) (node (lf 15235375299) (lf 918828887084318764) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 1026926276613275712) (lf 1876069) (lf 1876069)) (node (lf 3309887) (lf 1103489672254357546) (lf 3309887) (lf 3309887))) (node (node (lf 8338730055520019054755) (lf 954846689523826712) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 1116992771199516724) (lf 1663051) (lf 1663051)) (node (lf 13503516619794991923246) (lf 9150611997831264501844) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3342703) (lf 1130525565817438282) (lf 3342703) (lf 3342703)))) (node (node (node (lf 11074084997) (lf 15436177510) (lf 738667311682322444) (lf 11074084997)) (node (lf 12819226791) (lf 11543756844) (lf 12819226791) (lf 12819226791)) (node (lf 121510330671253) (lf 7822338321638029361206) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007709) (lf 1103486371706159116) (lf 1007709) (lf 1007709))) (node (node (lf 927837191354269830) (lf 9329000506) (lf 108858631045142) (lf 927837191354269830)) (node (lf 1548461) (lf 14227816532) (lf 1548461) (lf 1548461)) (node (lf 6241869901) (lf 125351037190202) (lf 6241869901) (lf 6241869901)) (node (lf 3277079) (lf 1130525562596212762) (lf 3277079) (lf 3277079))) (node (node (lf 12684845205) (lf 9329164378) (lf 909834889216999492) (lf 12684845205)) (node (lf 125907840344261) (lf 864785693569187884) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029942616103) (lf 1026930672914874440) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195211) (lf 1130525564072607792) (lf 3195211) (lf 3195211))) (node (node (lf 10846928735012479320070) (lf 819738702179123224) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 59928551661581) (lf 1035933474257109044) (lf 59928551661581) (lf 59928551661581)) (node (lf 974899) (lf 8486529217773582450784) (lf 974899) (lf 974899)) (node (lf 3391869) (lf 5682263782215928414216) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1630343) (lf 1116987274916986924) (lf 6272631656766815633428) (lf 1630343)) (node (lf 3557187619) (lf 109963377180726) (lf 3557187619) (lf 3557187619)) (node (lf 135254830153926) (lf 1035927976699183158) (lf 135254830153926) (lf 135254830153926)) (node (lf 14093884496544902529118) (lf 1103472078591655956) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 46732801122323) (lf 1116998269764829248) (lf 101166076461092) (lf 46732801122323)) (node (lf 105565935485086) (lf 136354475212896) (lf 105565935485086) (lf 105565935485086)) (node (lf 15101321375) (lf 8456585274) (lf 15101321375) (lf 15101321375)) (node (lf 3309863) (lf 1103490771363348516) (lf 3309863) (lf 3309863))) (node (node (lf 1302683) (lf 136347898544139) (lf 1071975470918910040) (lf 1302683)) (node (lf 12027628456416746422278) (lf 918828889097732140) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1071983720075411622) (lf 954875278302806092) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3359067) (lf 16845832296) (lf 3359067) (lf 3359067))) (node (node (lf 58827831894059) (lf 7527172385566955733016) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449862223) (lf 116554273030196) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 137999045009434) (lf 2023603) (lf 2023603)) (node (lf 83571943833624) (lf 7305604282303086018568) (lf 83571943833624) (lf 83571943833624))))) (node (node (node (node (lf 1138821) (lf 1116976279532273688) (lf 7969849198544423469064) (lf 1138821)) (node (lf 97318390292621) (lf 954846692342661144) (lf 97318390292621) (lf 97318390292621)) (node (lf 123159128408264) (lf 136347898544180) (lf 123159128408264) (lf 123159128408264)) (node (lf 8523800679) (lf 1130507969201946632) (lf 8523800679) (lf 8523800679))) (node (node (lf 1663115) (lf 100064886734902) (lf 7453376399873705295892) (lf 1663115)) (node (lf 105015777091751) (lf 1032250) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711950553) (lf 1008911876090232890) (lf 16711950553) (lf 16711950553)) (node (lf 3449251) (lf 137999849668630) (lf 3449251) (lf 3449251))) (node (node (lf 48929945346069) (lf 1035940073810214988) (lf 792726999885283370) (lf 48929945346069)) (node (lf 1597507) (lf 94565113954348) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 954868682575216704) (lf 1859683) (lf 1859683)) (node (lf 3359031) (lf 1130514568285077542) (lf 3359031) (lf 3359031))) (node (node (lf 2886000675) (lf 7379472332187444281368) (lf 2886000675) (lf 2886000675)) (node (lf 57729259970569) (lf 1026915281496997932) (lf 57729259970569) (lf 57729259970569)) (node (lf 109412288167125515646877738) (lf 1117004866230616140) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3309929) (lf 138001863475268) (lf 3309929) (lf 3309929)))) (node (node (node (lf 872488965) (lf 13422911560) (lf 7010429357724455305228) (lf 872488965)) (node (lf 4228243499) (lf 100067101294636) (lf 4228243499) (lf 4228243499)) (node (lf 48933972254741) (lf 8265006136212335362102) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303956054201) (lf 137998104707084) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 647199) (lf 105557411708939) (lf 104465953177622) (lf 647199)) (node (lf 136351858475160) (lf 126457259802696) (lf 136351858475160) (lf 136351858475160)) (node (lf 51133398212635) (lf 1026932871938015290) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211535) (lf 1103472078994309146) (lf 3211535) (lf 3211535))) (node (node (lf 50031738740763) (lf 116556688949259) (lf 1071957878195994672) (lf 50031738740763)) (node (lf 55530505183301) (lf 1026915279751823404) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076773038304280644) (lf 105561572851776) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440961) (lf 1130522265135022122) (lf 3440961) (lf 3440961))) (node (node (lf 55528894341157) (lf 1035911484024455192) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979607107) (lf 112155286782004) (lf 58829979607107) (lf 58829979607107)) (node (lf 16040911055) (lf 116556689129556) (lf 16040911055) (lf 16040911055)) (node (lf 3424627) (lf 134704670769240) (lf 3424627) (lf 3424627)))) (node (node (node (lf 13221601413) (lf 16644137080) (lf 792710507210866700) (lf 13221601413)) (node (lf 1450033) (lf 13422362676) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 8486421108292781178934) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105595) (lf 1130512367516958732) (lf 2105595) (lf 2105595))) (node (node (lf 1204243) (lf 9060728890) (lf 891813891624452122) (lf 1204243)) (node (lf 69823350956087) (lf 14227947604) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305045) (lf 8456454202) (lf 15101305045) (lf 15101305045)) (node (lf 3490073) (lf 1130494776941264932) (lf 3490073) (lf 3490073))) (node (node (lf 1548429) (lf 1117015860944044043) (lf 1071964475802632260) (lf 1548429)) (node (lf 125908377247941) (lf 7822320301741961707564) (lf 125908377247941) (lf 125908377247941)) (node (lf 65428391780423) (lf 8412724213885960978504) (lf 65428391780423) (lf 65428391780423)) (node (lf 3440973) (lf 134702926594110) (lf 3440973) (lf 3440973))) (node (node (lf 100617059360931) (lf 918817891968040984) (lf 100617059360931) (lf 100617059360931)) (node (lf 13758980293) (lf 1008916274136809524) (lf 13758980293) (lf 13758980293)) (node (lf 811091) (lf 1035951066711900256) (lf 811091) (lf 811091)) (node (lf 3506557) (lf 7231790284410349322248) (lf 3506557) (lf 3506557)))) (node (node (node (lf 79791760533807327459983364) (lf 105557411659787) (lf 7305658332095684329492) (lf 79791760533807327459983364)) (node (lf 12282388627) (lf 123157516910646) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769429) (lf 8412724203990356328502) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105593) (lf 1130496974890811412) (lf 2105593) (lf 2105593))) (node (node (lf 83418980840614172431630340) (lf 918844284475113544) (lf 855785095410728998) (lf 83418980840614172431630340)) (node (lf 175926223028272) (lf 136354743648356) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457348696) (lf 8265042170506912530496) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3244331) (lf 1103500666968145956) (lf 3244331) (lf 3244331))) (node (node (lf 14966579355) (lf 100065759117336) (lf 909831585313407038) (lf 14966579355)) (node (lf 12027736546106338197510) (lf 8412670155297269645356) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500755045) (lf 1026932871938129996) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490139) (lf 1130511271360757822) (lf 3490139) (lf 3490139))) (node (node (lf 90068884532267570048622602) (lf 8412616101106624823320) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1958095) (lf 116556688949300) (lf 1958095) (lf 1958095)) (node (lf 1859795) (lf 138002266234954) (lf 1859795) (lf 1859795)) (node (lf 83566776221707) (lf 828753600028393480) (lf 83566776221707) (lf 83566776221707)))))) (node (node (node (node (node (lf 286725) (lf 918817895927611416) (lf 828759097586614280) (lf 286725)) (node (lf 95668988559498) (lf 7822338305145354944536) (lf 95668988559498) (lf 95668988559498)) (node (lf 16040714439) (lf 136347495645236) (lf 16040714439) (lf 16040714439)) (node (lf 991349) (lf 134699301388296) (lf 991349) (lf 991349))) (node (node (lf 900803497552822404) (lf 9328869428) (lf 7305703368091958116372) (lf 900803497552822404)) (node (lf 1387172460461588500) (lf 12214845494) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 66526963769417) (lf 1026920777712959542) (lf 66526963769417) (lf 66526963769417)) (node (lf 3187075) (lf 1130507970007253012) (lf 3187075) (lf 3187075))) (node (node (lf 117108257235077) (lf 1026930675263766600) (lf 999900283486847014) (lf 117108257235077)) (node (lf 12953575609) (lf 16643981418) (lf 12953575609) (lf 12953575609)) (node (lf 15101321433) (lf 918839883140268096) (lf 15101321433) (lf 15101321433)) (node (lf 3457325) (lf 1130534359360454692) (lf 3457325) (lf 3457325))) (node (node (lf 12953313433) (lf 116558433779736) (lf 7969903275824812474438) (lf 12953313433)) (node (lf 15503843527) (lf 1035922479141044268) (lf 15503843527) (lf 15503843527)) (node (lf 1621361843598295112) (lf 8486511192379956658252) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3375457) (lf 1130525565012131902) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1204359) (lf 11543863340) (lf 7969885227341442498568) (lf 1204359)) (node (lf 846773498580123812) (lf 8486511163792654336024) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14295916739) (lf 100061598400566) (lf 14295916739) (lf 14295916739)) (node (lf 16712130743) (lf 1103492968507588616) (lf 16712130743) (lf 16712130743))) (node (node (lf 9887797121270128132100) (lf 954863185621057590) (lf 909808495569223700) (lf 9887797121270128132100)) (node (lf 1107989974287311026) (lf 123158187999296) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 123709622493385) (lf 918844280247222330) (lf 123709622493385) (lf 123709622493385)) (node (lf 3211529) (lf 138001460477974) (lf 3211529) (lf 3211529))) (node (node (lf 12416393365) (lf 116557292978260) (lf 999900283755282474) (lf 12416393365)) (node (lf 13356277955) (lf 819749696221659180) (lf 13356277955) (lf 13356277955)) (node (lf 6913024035) (lf 105561572720704) (lf 6913024035) (lf 6913024035)) (node (lf 3391803) (lf 1103512761730449446) (lf 3391803) (lf 3391803))) (node (node (lf 12013838499) (lf 774702705905336344) (lf 12013838499) (lf 12013838499)) (node (lf 14564270279) (lf 94566456573996) (lf 14564270279) (lf 14564270279)) (node (lf 7315693645) (lf 116556688998484) (lf 7315693645) (lf 7315693645)) (node (lf 3457387) (lf 1130525565549002822) (lf 3457387) (lf 3457387)))) (node (node (node (lf 2483134469) (lf 1138778) (lf 8191020978444014092300) (lf 2483134469)) (node (lf 11879702699) (lf 116559775957036) (lf 11879702699) (lf 11879702699)) (node (lf 102762974726248130400518164) (lf 864791192469504054) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153058410180837560) (lf 1130494775330652172) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1695883) (lf 6040272907) (lf 12348882966) (lf 1695883)) (node (lf 32439015923739) (lf 13690945612) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357961290) (lf 116554273030202) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3178773) (lf 134702523695130) (lf 3178773) (lf 3178773))) (node (node (lf 10671579283) (lf 7114276875) (lf 882809992917844030) (lf 10671579283)) (node (lf 97926681115941660810297348) (lf 7379562415175108132908) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 134155788370116) (lf 918844282260521032) (lf 134155788370116) (lf 134155788370116)) (node (lf 3342661) (lf 138001058758704) (lf 3342661) (lf 3342661))) (node (node (lf 94569074278532) (lf 7379517368183718068248) (lf 94569074278532) (lf 94569074278532)) (node (lf 927853687049044106) (lf 136347495383092) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1958065) (lf 125351439925338) (lf 1958065) (lf 1958065)) (node (lf 3449251) (lf 5460866824533992112136) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1105927) (lf 94561892663303) (lf 7969885229540465754124) (lf 1105927)) (node (lf 11879702701) (lf 15301640244) (lf 11879702701) (lf 11879702701)) (node (lf 16577716441) (lf 8412670160794827784246) (lf 16577716441) (lf 16577716441)) (node (lf 2105533) (lf 1130525561656688652) (lf 2105533) (lf 2105533))) (node (node (lf 10403094675) (lf 954868683179196480) (lf 828753601907441700) (lf 10403094675)) (node (lf 96114251527134608588390430) (lf 15435874394) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1810637) (lf 123153758814266) (lf 1810637) (lf 1810637)) (node (lf 3195173) (lf 134702523777060) (lf 3195173) (lf 3195173))) (node (node (lf 1302559) (lf 126452897759334) (lf 1071965575314260038) (lf 1302559)) (node (lf 7822338331541218279556) (lf 9150485875051465343020) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407143526599) (lf 1026930674659786824) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391829) (lf 134703731900490) (lf 3391829) (lf 3391829))) (node (node (lf 1035927981061849222) (lf 7379562404179991855128) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 990904631520952460) (lf 112156226453556) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056437) (lf 1117015861346893920) (lf 2056437) (lf 2056437)) (node (lf 3441023) (lf 101164196741128) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 286731) (lf 83571944144920) (lf 882806691161735176) (lf 286731)) (node (lf 59926672416811) (lf 9150503878454858579992) (lf 59926672416811) (lf 59926672416811)) (node (lf 15101190345) (lf 1117015860944044084) (lf 15101190345) (lf 15101190345)) (node (lf 2040053) (lf 1130493675550572552) (lf 2040053) (lf 2040053))) (node (node (lf 106507) (lf 136348502523956) (lf 972878684514615316) (lf 106507)) (node (lf 34638307581975) (lf 14227767354) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691792317210304249880) (lf 1035927978309894198) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3252619) (lf 1130514567077117972) (lf 3252619) (lf 3252619))) (node (node (lf 84022336846697872777953286) (lf 1117002667811340360) (lf 855775195645329446) (lf 84022336846697872777953286)) (node (lf 106115557171377) (lf 864785690750517292) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101305049) (lf 918839884214009920) (lf 15101305049) (lf 15101305049)) (node (lf 3309873) (lf 134702523793446) (lf 3309873) (lf 3309873))) (node (node (lf 1843353) (lf 126454038577176) (lf 999907975907491910) (lf 1843353)) (node (lf 57729259987013) (lf 8412724198492798189612) (lf 57729259987013) (lf 57729259987013)) (node (lf 61030076801099) (lf 1026932872340865100) (lf 61030076801099) (lf 61030076801099)) (node (lf 3514795) (lf 1103490773510832196) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335435) (lf 12214951990) (lf 666609712141336588) (lf 1335435)) (node (lf 846773498580074636) (lf 8486529178191163850776) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1744981) (lf 100062672142390) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 1130525561388253192) (lf 2039929) (lf 2039929))) (node (node (lf 918828891447050372) (lf 1026920777309929483) (lf 999883785980035094) (lf 918828891447050372)) (node (lf 106115288719513) (lf 136352327729216) (lf 106115288719513) (lf 106115288719513)) (node (lf 119311307448473) (lf 1026930672914726970) (lf 119311307448473) (lf 119311307448473)) (node (lf 3326217) (lf 138002265882646) (lf 3326217) (lf 3326217))) (node (node (lf 119309428007061) (lf 1008922874092453972) (lf 855777394668585002) (lf 119309428007061)) (node (lf 13624729795) (lf 819749697295401004) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 9150593972437638709312) (lf 15504007363) (lf 15504007363)) (node (lf 3211583) (lf 134702523826218) (lf 3211583) (lf 3211583))) (node (node (lf 15235080355) (lf 83566776451096) (lf 15235080355) (lf 15235080355)) (node (lf 119310502109321) (lf 100061598367796) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826438324327) (lf 9150593983432754987092) (lf 69826438324327) (lf 69826438324327)) (node (lf 3244399) (lf 1130534361642156102) (lf 3244399) (lf 3244399)))) (node (node (node (lf 4630814725) (lf 15301959780) (lf 765688905285681164) (lf 4630814725)) (node (lf 11745452199) (lf 126455380754476) (lf 11745452199) (lf 11745452199)) (node (lf 121510599237829) (lf 900819988146356278) (lf 121510599237829) (lf 121510599237829)) (node (lf 1007707) (lf 1130500272888872972) (lf 1007707) (lf 1007707))) (node (node (lf 1433759) (lf 126453166161978) (lf 107759119400982) (lf 1433759)) (node (lf 11585104749883086422042) (lf 13691076684) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1810525) (lf 1117009263874179130) (lf 1810525) (lf 1810525)) (node (lf 3162391) (lf 1130512368456482842) (lf 3162391) (lf 3162391))) (node (node (lf 1548443) (lf 8456454151) (lf 104465953521726) (lf 1548443)) (node (lf 125907840311491) (lf 8265006130714777223212) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892455) (lf 954873079279550536) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 1130514568956166192) (lf 3260743) (lf 3260743))) (node (node (lf 1026915284114751620) (lf 8264961083723387158552) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 954868679756480564) (lf 1679437) (lf 1679437)) (node (lf 1007735) (lf 136347495776346) (lf 1007735) (lf 1007735)) (node (lf 3187075) (lf 828739306377019400) (lf 3187075) (lf 3187075)))) (node (node (node (lf 581639) (lf 1008900883859898412) (lf 855765297221779476) (lf 581639)) (node (lf 1466419) (lf 1032244) (lf 1466419) (lf 1466419)) (node (lf 122060287918278) (lf 954863185017077814) (lf 122060287918278) (lf 122060287918278)) (node (lf 1153058959936684220) (lf 134700106694676) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 14161240211) (lf 1026926274868150283) (lf 7453277329477995986980) (lf 14161240211)) (node (lf 864796144030826654) (lf 125359358771296) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 69825364451359) (lf 1117019159478976570) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211559) (lf 1130507971080994852) (lf 3211559) (lf 3211559))) (node (node (lf 4228112407) (lf 136348770959466) (lf 1071967774337515594) (lf 4228112407)) (node (lf 8412670172896167501956) (lf 8265060173910305767468) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 135805189808295) (lf 954875277229064268) (lf 135805189808295) (lf 135805189808295)) (node (lf 3539285) (lf 138003206307928) (lf 3539285) (lf 3539285))) (node (node (lf 58827026571307) (lf 8412580072309605793816) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449731147) (lf 112157300195380) (lf 7449731147) (lf 7449731147)) (node (lf 2056439) (lf 1117018060370149476) (lf 2056439) (lf 2056439)) (node (lf 10201653272) (lf 999873890375352328) (lf 10201653272) (lf 10201653272))))) (node (node (node (node (lf 548899) (lf 1008889885857349643) (lf 999900281473581064) (lf 548899)) (node (lf 59926672416805) (lf 8486457120597125791768) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679561) (lf 126452293746740) (lf 1679561) (lf 1679561)) (node (lf 8523817079) (lf 1130500272620437512) (lf 8523817079) (lf 8523817079))) (node (node (lf 1155211) (lf 9329164340) (lf 8191210134026410508308) (lf 1155211)) (node (lf 11437512784544503578646) (lf 15435874362) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711885013) (lf 918839882200645690) (lf 16711885013) (lf 16711885013)) (node (lf 3318163) (lf 137998642249748) (lf 3318163) (lf 3318163))) (node (node (lf 10256632915856606773254) (lf 954875280517398604) (lf 891803992664358950) (lf 10256632915856606773254)) (node (lf 17248559289) (lf 94564040212524) (lf 17248559289) (lf 17248559289)) (node (lf 1843417) (lf 8412670166292385923136) (lf 1843417) (lf 1843417)) (node (lf 3473717) (lf 1130511269750145062) (lf 3473717) (lf 3473717))) (node (node (lf 2617548835) (lf 774702702281457688) (lf 2617548835) (lf 2617548835)) (node (lf 57729259986953) (lf 1008900882987483180) (lf 57729259986953) (lf 57729259986953)) (node (lf 109412288176133265261609034) (lf 1035940072937799756) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3506533) (lf 1103503967650562116) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597603) (lf 12885426187) (lf 6272559594774731063308) (lf 1597603)) (node (lf 4228259887) (lf 1035911485635477528) (lf 4228259887) (lf 4228259887)) (node (lf 46734814781461) (lf 7527136373262611120182) (lf 46734814781461) (lf 46734814781461)) (node (lf 1693419988264583256) (lf 1130534357481406472) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 253963) (lf 1116992772475125814) (lf 999890383049900054) (lf 253963)) (node (lf 105565532897432) (lf 13422510152) (lf 105565532897432) (lf 105565532897432)) (node (lf 52233044189211) (lf 954875276826345530) (lf 52233044189211) (lf 52233044189211)) (node (lf 3260685) (lf 16442523670) (lf 3260685) (lf 3260685))) (node (node (lf 119309428007049) (lf 1117009264881107028) (lf 972878686393663536) (lf 119309428007049)) (node (lf 8338874188302428700867) (lf 954857684640153644) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 59930162520133) (lf 9150620994035402981440) (lf 59930162520133) (lf 59930162520133)) (node (lf 3350935) (lf 1130512369530224682) (lf 3350935) (lf 3350935))) (node (node (lf 1351717) (lf 83568923934744) (lf 1351717) (lf 1351717)) (node (lf 50033081294923) (lf 100064014286900) (lf 50033081294923) (lf 50033081294923)) (node (lf 13503584176538449985582) (lf 1026937271729553492) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3482023) (lf 138002266128458) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221568645) (lf 1106026) (lf 828753600296828940) (lf 13221568645)) (node (lf 16040452263) (lf 12214255668) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834406084) (lf 918834385582129206) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 958573) (lf 1130507969470382092) (lf 958573) (lf 958573))) (node (node (lf 1140957193) (lf 136348502523962) (lf 118754235842582) (lf 1140957193)) (node (lf 1564735) (lf 123159530176596) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 126450683035706) (lf 6510321749) (lf 6510321749)) (node (lf 3293463) (lf 137999044902938) (lf 3293463) (lf 3293463))) (node (node (lf 1220749) (lf 123152416636939) (lf 972885284000301124) (lf 1220749)) (node (lf 125908377215173) (lf 9150449846254446313516) (lf 125908377215173) (lf 125908377215173)) (node (lf 65427989127207) (lf 1035937872303833160) (lf 65427989127207) (lf 65427989127207)) (node (lf 3244363) (lf 134701986414640) (lf 3244363) (lf 3244363))) (node (node (lf 10847144907794593103878) (lf 819738703521300504) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12249124504285601153092) (lf 1116998268757737524) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1007715) (lf 1026943867457142880) (lf 1007715) (lf 1007715)) (node (lf 3416479) (lf 6124985639985762959368) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1122313) (lf 94566456066059) (lf 6493992585651732906004) (lf 1122313)) (node (lf 3557187603) (lf 112162400469046) (lf 3557187603) (lf 3557187603)) (node (lf 135254830104774) (lf 100062672404534) (lf 135254830104774) (lf 135254830104774)) (node (lf 14093884496544902529086) (lf 1103473178103300116) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 46732801155093) (lf 1116998270033264704) (lf 972867686445547556) (lf 46732801155093)) (node (lf 864796144030826654) (lf 15033417824) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123160269275294) (lf 136347898544186) (lf 123160269275294) (lf 123160269275294)) (node (lf 3326247) (lf 1130512369127571492) (lf 3326247) (lf 3326247))) (node (node (lf 1564831) (lf 136348771008632) (lf 1071978769453793374) (lf 1564831)) (node (lf 98531217785703672605851654) (lf 9150503889449974857772) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108012517094375590) (lf 9150539935839179931724) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3391835) (lf 134706147819630) (lf 3391835) (lf 3391835))) (node (node (lf 58827831861283) (lf 7822320290746845429784) (lf 58827831861283) (lf 58827831861283)) (node (lf 1695947) (lf 1008922871206674484) (lf 1695947) (lf 1695947)) (node (lf 2056419) (lf 138000118751274) (lf 2056419) (lf 2056419)) (node (lf 83572212269080) (lf 6272631650169745866760) (lf 83572212269080) (lf 83572212269080))))) (node (node (node (node (lf 1204357) (lf 83571944439832) (lf 8191210127429340741640) (lf 1204357)) (node (lf 95119232770189) (lf 1008889885857890328) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 864791188308705334) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 1103489669972656136) (lf 8523800631) (lf 8523800631))) (node (node (lf 1155085) (lf 864791193073483830) (lf 7969885233938512265236) (lf 1155085)) (node (lf 135802102669479) (lf 109964048269376) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272217) (lf 1026926274868150330) (lf 15101272217) (lf 15101272217)) (node (lf 3514795) (lf 138000118136854) (lf 3514795) (lf 3514795))) (node (node (lf 48929945346057) (lf 112157300195339) (lf 855785095679164458) (lf 48929945346057)) (node (lf 4765294659) (lf 1116987273641361452) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 1008911876090445888) (lf 6913040483) (lf 6913040483)) (node (lf 3408183) (lf 1103500667102363686) (lf 3408183) (lf 3408183))) (node (node (lf 3422904355) (lf 7822194189957278826520) (lf 3422904355) (lf 3422904355)) (node (lf 57730333745161) (lf 1035922479409578028) (lf 57730333745161) (lf 57730333745161)) (node (lf 109412288176132714901618730) (lf 1008922871206723668) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3342697) (lf 1103512763743715396) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1409359877) (lf 13691347020) (lf 7231790286609372577804) (lf 1409359877)) (node (lf 7449468971) (lf 11543199788) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726248130400632900) (lf 8412580088802280210486) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153058410315284696) (lf 1103466580496564236) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 647215) (lf 109960223064122) (lf 107764488110102) (lf 647215)) (node (lf 1116998273120780440) (lf 13422641224) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 52232909905995) (lf 1035940071326974010) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244303) (lf 1130493676758532122) (lf 3244303) (lf 3244303))) (node (node (lf 10404224882845061103626) (lf 123151745499147) (lf 882802290967740464) (lf 10404224882845061103626)) (node (lf 55531042054213) (lf 1035922479140782124) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076773038304280612) (lf 1116998269160849472) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522881) (lf 1130525563669954602) (lf 3522881) (lf 3522881))) (node (node (lf 55528894275589) (lf 1116976278525083672) (lf 55528894275589) (lf 55528894275589)) (node (lf 99739700883462732043010058) (lf 116553870164020) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911023) (lf 1117009264277127252) (lf 16040911023) (lf 16040911023)) (node (lf 3252619) (lf 1130534362850115672) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074183301) (lf 1032203) (lf 855785093665898508) (lf 11074183301)) (node (lf 35737416605713) (lf 13690830900) (lf 35737416605713) (lf 35737416605713)) (node (lf 9003002018649834291348) (lf 918834386655871030) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056413) (lf 1103492968776024076) (lf 2056413) (lf 2056413))) (node (node (lf 1543675923) (lf 8456192011) (lf 972878684917268506) (lf 1543675923)) (node (lf 69823350956063) (lf 136353669906516) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101305037) (lf 1026943867054456890) (lf 15101305037) (lf 15101305037)) (node (lf 3195163) (lf 1103475378200330276) (lf 3195163) (lf 3195163))) (node (node (lf 1810573) (lf 1117015862219309152) (lf 909835988728627270) (lf 1810573)) (node (lf 117111747289221) (lf 900814489514475564) (lf 117111747289221) (lf 117111747289221)) (node (lf 65428391780391) (lf 9150593976835685220424) (lf 65428391780391) (lf 65428391780391)) (node (lf 3457357) (lf 138001461477438) (lf 3457357) (lf 3457357))) (node (node (lf 127005875298467) (lf 954846689523875864) (lf 127005875298467) (lf 127005875298467)) (node (lf 13758980237) (lf 1026930672914726964) (lf 13758980237) (lf 13758980237)) (node (lf 811059) (lf 9150621011627589025888) (lf 811059) (lf 811059)) (node (lf 3539325) (lf 7305577260705321746440) (lf 3539325) (lf 3539325)))) (node (node (node (lf 9740205138888510980100) (lf 109960223064116) (lf 8191102047635353419796) (lf 9740205138888510980100)) (node (lf 29140480991253) (lf 125356540198966) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287332377) (lf 8486511180285328752694) (lf 53332287332377) (lf 53332287332377)) (node (lf 17249018081) (lf 1130500273425743892) (lf 17249018081) (lf 17249018081))) (node (node (lf 10268876947) (lf 954873081225707592) (lf 882806693175001126) (lf 10268876947)) (node (lf 21475369022) (lf 15301853284) (lf 21475369022) (lf 21475369022)) (node (lf 1585320401457348696) (lf 900825485704495168) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3260715) (lf 1103503965503078436) (lf 3260715) (lf 3260715))) (node (node (lf 14966841503) (lf 10201022488) (lf 7969885260326791331908) (lf 14966841503)) (node (lf 13893181639) (lf 954857686116761644) (lf 13893181639) (lf 13893181639)) (node (lf 57731273498697) (lf 112157300310092) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539291) (lf 1130512370872401982) (lf 3539291) (lf 3539291))) (node (node (lf 90068884532267569981440010) (lf 8486403077401597247512) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893198023) (lf 123151745499188) (lf 13893198023) (lf 13893198023)) (node (lf 1859763) (lf 138003608412254) (lf 1859763) (lf 1859763)) (node (lf 83572212318232) (lf 7969741112153366380552) (lf 83572212318232) (lf 83572212318232)))))))
set_option maxRecDepth 524288 in
private def p36959 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6ac10352bb8a9e0df295cc305053a0bc295bc28905f64aaa05bc0b725323d6a95ac24b0bf617bc959c2f905ea49ee18282a8816f49ec05b866104ba089c12892951ef14ac611a806d018249dc35f82fb0d1e0bc4378828903a949ee0bb927aa3db47b437652afa4ee49c40e452ad82d2043a953c255055149ee9578289254e02dc1118f5b255a38dc06d8069043e3d0c119927b05ea09540ab8f291d321a4c01f86ed0d0e1a9403d811b1d754abe93d82f0a55b4a9c02d91e11ef14aae130920103a94aa63e786eca54f02dc952d299253d4a8e3e886dea543130c0a0529f8cc208ac117809b04a24a6a94ec22f2537069410347498f9e1d2294cc17704964a5e18582f4816f02dc7bc526d8bf617bc03982a924d902de05b929582ee0c1c17a529381ca4a46060928f8d7e1a3c946c6d302214a260bd9258816f02dc18382f0816f07447a180b704963d6c1058f07041a39b412a8f29019e0a2475d805b038e00cc92c815725114a2e36a87b10de54a2676c80e502d201b474c91e11c6e046c01f80db250f043c03d92818d9e47b63e786a48d931f443644825875211b20e8c09b03a1208e1ef83c8904302748f642f38d2e1bd205bc5f90bde292405b817f02f63f0c76c84c31f7207de9028476816f294451f882703a23d0c0fa81f705e629342d085211042208c4128a4914aa02dc2fd85ef05ae49ec17882f5051209541258f2905523d6c0ea86f10d1e1afc94080c101b2036c7368e37250b04c4941c05101094a063249271077619ec2cb927f8fca1e8e3eb87a2a4f70c1c7bc52798dea030434b86c283a3094410141c9a39a3f0a05bc0b724f63b6205cc1c90042074205bc0b70162052c0a68e991cda011405086b30d161c2c0b380bb016202e417a82fb061609847ad4693833a075205cc167017602e406280d304aa094493c8f291e863f0c0ce84f703220bc414481d50de61a4c36a927b1db2052406e80e71d763a64089811d24fb14247df527b82d23aea93cc1711d7549de130927581821c24939c7cf0d7549c61f883ed24df3ebc9028fb8a4db032406582f885e71974179926b8496172a179c2f324d305dc17c52579e0e2d860d181e2811701c404542f38bee179c92b82f31c6e01c45b08089075e151a179c2f324ae19742fb85ef0bce15242a3864100c60acc75d81c7006625e408d8e9924cf114c0854b6580e609540d181e496c317dc2f3805500ae152a5adc6170cee1e1e8d0863285e7495c23c86490bee179c16b85490a8e294c17983ab238a2d7c5b48b651f72185c1dc867716b61f841ae84190d462d745b0878709a63f1627584fc85e7018c9338fc50bee17bc1cb8faf23a20bcc2b95267a39e38da932c02324c700dc0e3526180ae473a92fc61d24bb19dc92dc7e10d461f4e3e9865aa4b302640a4525785e617e42fb85ef0bce151c2b99255a3a211ca8d1c6172345494e2fc85ef0712101423842f3853a3de2178c2f3019e0bc2928c2590b82493e06882f4a49b18b4157827b054d1c8e309835309c6115a350c6a10e4548ae9158724a497184c24b8642a49306b40d786028d3f1a7c3e5469b8cb61a6c3ea52478c32160431952458c2e48ba921c4d109f9487690e8724a4831f0c389c7d70e251a763e2869d0e7a0bf2919c25d05f9140632d850124661f5291fc6270c1e1a0415886428d371a6c91ec78909f948ee316863f8c1e19f431f5239835200e291bc61f0cf11ce617f82970e721c763f1871ca46b13f43b392338fae1e22918c613084a1264272810508b148be32586788e2b1c5417f869d0e7948b63f0922b8fc61c42914c4e50cdd489e14191ef8cb647bc38a5225870a0cda911c6070c6d4886340921a8f7b1ef42f147698f8e1da236ec69f0db9487e3b287758fc61dd290ec7e30f81486e307863ea4331f1c38a521784d203528dcc5f70bd246e290ac2d30cdd484e27e92118f8a1f1c3c5520f8c22151a906c61f05ba0a52905c01f006a0d9a904c2510401481e0388084878b0cbc1e25205813a0ffc19783cc8003001c000823503ae480e13192018dda1f3c38451ff8c4a19128fec0750c520e228fdc071024a021a8fcc74f23ef1ec436a51f582f213da8f9c0c7019a00e28f8c65b0f2647be3e387d88353069c0d48602a3db10041e651eb8c4a18fa8f4c1350965479e03881330762021a8f2c40901a9478e2f885fd08e1478603891df826202128eec07102660ebc04351dba39a47528ecc1290965191e3078646a3af01c404443c5813a0ffc1e244758bde11c2237c4750be611ba28dc51b0a2619ba8eace29098638ba8e9c47108de18a48e851c5813a0ca48e251d187f201d41d083270711473e03883ad011147360bc850b23970fec27b51c980e20fe41d48388a38f01c41d68086a38b0f741fb83c4a387196c17e87d50fae1cea8e0c61b091618da8dfc5f90bd646f627382d50cdd46ee2fc85eb23730b4c8dbc4e70cdd46d626a864f0772168c8d9c4c70cb61dd48d8c7e30fa546be1298202a35b181c31a853f23571f0c3c8c7d70f211c1e10c865b0e0e1edc3ed51a989be19ba8d3c64f09aa0ee426651a589a21322207c40f01a9468e31a867723431f048cfc7e30fc146762fe85f30aee15c412b81e2a337181c30d8636a333109c2148038a32f181c31b85d505014656328827905b20b22319c6070c65) (ReplayFast.packedGroup 6 0x4e7e03480d7273d4e8608d8e82a73f028403e939d8d521ad29cdc0e5021d4e6616281f8a72f01cc9b8539582f64e4e12582f4a71f05d492c8027006602642fd85ef25324e3c1565391812607e29c7c24901aa4b440f253478c0e4d1a968c5bd25a14b3e2de92cea71b0b6c17e538b8cc208bc1169389848e081a9c3c5f70bce1522393c7d70e4d1bfe3d886fea70b1c0435cc7850d714e0e94c8ec4a7031f1439e537f8356093c103537d80b605929bdc3911d994de63c28694a6ef09240f153758c6a4dce32d87c30fae1f5234fc69f0ed94dc61248b60a6df15cc676536d860a0bc29a3c6170c69484694c9289029a00cc00f929f038d1dde3eb877690af4b5c37e472584ba19e62d685ca8c6f2a6431b8aad16120b6c17f93470e7518de31b86791d960c1c76446798c6e1c945748b0910ae216432481750292007c073818d03222644579808509d6134433c84ff023e0474702467989d61e243c687d70f1e1ddc3f491a50ba619e231bca9915d22c242fd85ef05ae0b8454182a7055e0ac44c88b070c0e185c0c88af309d6134424584ff242218da3e2c7c70f893ace36180c08e4b29ac54c82730c1a1c94752828301e60a040db86610cbe179c2fc8e9b029a38f4759899101ee2b7422c934506263a84117821514a14d1624b82c09d672a64584865f0bce17e409a818d031e3acc22c8aad15e62b7416d847d1d4e4d1458347259d4a2c2454c82730c921c443f1872505960b6c556935715061c6c3a087cd0c1a0ac41578b071322185c31b848b03222bca3b3c7d70ecd4d1e3eb8727268d4dae306827305054d1e54c8649268d4d9e1038f329a7b0bec69e936719e94da6036869303aa4bdc7614d3da6d20b641708d3ca6d3324416d8c42a6cf0b74617470b83fe1bf437d87bf0fa21bc438593658d260b74132536384e60a029b0cf8107de3e329aec09926b94d7e0bd82f8a6bb08141018033019e49629adc39d008601fa9acc57d23594d5e13c82e105954d1e165827314d51f863f187e124894afe12e85f70bde4d1c05b8e53257d4d5676185931da147568ea8e0aa68f05dc12c934724da209c9a944ef827a13bc76a535387fa03529a8c233046a3c229a7c40909ed4b960358f3f25ca05c408b532787e20fb4993534d8ada11da9a5c0e725114d260d181c6a68f4cc412c9294a68b0ad415982f0a68715ec9029306a663097498d4e45a6623914725468f9e72481479b468780da08e406086bf0d1e1bc435d86870e124d0a958c09b04a2080c1038209032a4ac29a1c69305120bc417d8264a683164c574533fa39a3ed299ec06d0d2607642b08f36a6771efc378533981ca4b3299bce9f1cfa385499ac11b021d4cce06d80d91c014afe2b992bea66308541068ee08d531efc354532f9c524814712531980da4c62996c28925994cae0358110a653164c78e53279e3a481478d52cd80d64b32992c7e30e494c8e28b8192a643036c06c88231c014c7e06882f89cbb027490283c907be397298ec60d0502490431a52e18df64b84131531b8cba172a722c20b1c8947ee02991faa63300fc03d53178bf617bc0bb929505520be298acf1d0ac23e8a989c7d10d6549d693a8262a6230a24349530f9d823b442b092051d9d46c62f1865b23621ee292dd25b0cf14c36303925b24891a8e35187e1245d1a2e04a806d0d7a1afc345868f0dbe1bc40eb801302814c2e3e886faa5a74b4c378530980da4bd2983cf1d1c524bd406d9202a60b1aec3e786b0a607036410a8262a603198432f805100a60592411c3f710454b0e1f783f31f451a663a980c10d321b1234bc6ed0dea1a1c34b86a50ea24b0a97fc6bf01814bf606086bb0d7e1a1c34786a50e9a4b0e961807ea5f71efc3a652f980da01bc78d52f7832a081a97ac19d03ad208e04b8822a5e70c941be52f18066081a977c251040d4bb61f783f325b33d3c9028f4c9de748147d34e539de64a7c0e892d91ca63cc2975c3f525d3473479f52e581ba03949448ec2a5bf3b3c9028ed09ca74b7c05b8ef325b24a7c12a817705ea0be414492e51ca54b9e03d8005021d4b96752820d047e024c03992e502d2039403580d9041a08fc04992e701aa0fa496652e7813a21cc2c98f68a5cb0bec7649259003e00cc0e38eeb01b2011c050826125c71acc970c7d10e154b7e96c8f46a5bb027496dc3f701a94b6612a92949de705dc77952d78f7e1b4a96ac6d325a71efc35f4ef384aa3bcc0d1809700e603540f292d18bee17bc967c3f90ae14b3606086bf0d1e1b4c08b52cb8d2e1c3a964d2c71daa05c474d52c782d205b475a52c380120dda005c23904c249dc384800b00d601bc3438e9f1d5a1be490281fb0b263aba95ec09101263b0a779c255012e4af403980b70cc217ec2fc82271de605dc17a82f905f60a7406a814d02ae03c49618f311d4a3d1c764823f02d202441f480970bf217dc035927701b6386c02883f707f202bc8f983e5066d4b1676181691d3d4b0e7a38eeb04163cc2949c7cf0d9d49ce0359292a4d301ec06092730d493bde3d886e29de7198412a8097257a089c03980b724d20a740ef92bf1de64b047984ef3a57e00dc01080970bee179c53580af082e10341f2808907122afc2a58ef3037a2bea779cef31c1e0e4477b52c183e62a742d78a96a57f294452a85af149d49a612a9268a57b)) (q (ReplayFast.packedGroup 6 0x48141e68ecf26f70c74194937b06e94d9e9f786730b5e05e406880c300d23ed490283cd1f4e0c741949366a7df0fd4a044293858a05d435c93a9257a059c03480c10d7a1afc36087d10f7e1ec436f874d0e660ba4144829327bb039409f52eb84162d12149c6b927ba3aba146c293051a46c275cd2bd02ce17bc2fc8ec325d605e40608f3f0d821ec43c18eb927dd4ce695e81670c6e34f4144940b25d64ce474f540b858a2a62a04c3f302f23bca9fed2051f694cb60ff8013027d4aee9d492bd02ce4a860bc8ecb1f0e4f2475380c101ca1af43e886df25424aea107c20f23614aee0b393c901821afc3df874d265a4aea961d2c31f5e0fac7dc53e58d7603029edc8231f014f469f682371e654f2e95e8ec3033a49e296fc3ed07e24b7a9e4c3ed07e23e049ded2051efd4da69b48243048a3c529b4cf2904823e32779cef31f694d9e9ed8f98a55f130c7a74eeb8d4a505a75cc673098613ca755c56125e938f62c98e3c85230a4414591b0988f164c66c46e5858a164c2618cd88d7305e435c817502ce033c0348e9b1d3a3ad404886e52792311c74f8eab1d76090c75c927901b6035c9e58ea09d73155475c4eab8d7205d474d81791d6a03440678e9d27921b94048816700d217042a78eeb24f208d47555279a4f2075a623c6b902f23ad49e48e9d0dca05d474d809102ce034406780690476311c75d85c10a9e075c37a87850d860304775c0db1d57171c7504c478d723a7411d81791d6a4f240ba8e9b019e311c75784c30b26374433993171d4d38f61e180150281311e37281751d3602440b380d1018601a490283cd1d5a0c7419485611d56010c1c883770e961d343e887bf0d121afc00c80c101c2035c73881571c791b9606780c3032a06741038e9e8d7317ec2f793e50dca4d9c16b82ad255e1ae260fc16728191ae61478eeb01ca09040b3806902f21ae4623819728291ae67b88f5506261ae460f52afa7ca1b949b3828f0bf617bc16b82ad1dd6090403480db26d24abc0bc8fc3012209049de8f3f058a29c29dec16701a2033c0618207040600dc10483cd24ee0fbc7da52af80d2090414780db26d23bac048817502ce033c06193fd255e19cc1fa93d0a55f4abc9dd820904054da606880cf0b82153c90081d89dd709040ba8167019e030ca0193690dda1bc43e787bf0e121cc417386731db2171c76280db04c9311e06793fd058a4ef477583132802311c275818518793bae79893a71dd54ff69fe8c26a6cf05d4a078ecb27ca033c0bc940b0dca504c0c193671f1a034406785c10bee17bca088576a6cf05d4765809126ce059c067806904860fd4a0493c72836075c37a87850d861d44060941901ae3e0472b84c32762348ca0ec5931e65506e2b08f7f282348147c084c315495026121806901b64f32900d20104c91b960ba80cf281205e437293171d951b96067940928164f94a0794130dca08d41219411278d505e1c4838b00fd1b969b380e500d2505c0eb86f50f0a1d44a0c8f8109861b92a0cc0d1018648141e68f7f063a0fc41be541781a2033c2a785c11f1a15547c546e58122059c37281408f771f5c3dd85e2a8274d9c072816700d2504ca0ad40d03a9504e11a82431e9250462e38f8ca81f033c98b540d8dea1e1436b8116a8174c5c7c35409a7ca17ec2f782d7051e0ab4a0346b98122090406780c300d20b1479f820704064ec40ca82091cce075406b803d01421ae437a5407950e501616d8a70a80705e476a53ff8f7e1bc40ea53fd81ca024427481670bde17e461984ed09d64b34614818908e2126c4e1807918414f960ba80cf0bf617bc2fc8ec1262e05e41568f151e464f949fe93d3a7a60b6416e8cdca7cb05e47919327019e4c5c78a85fb0bde0ab40ba8ec10122059c06880c300d24ffc7848207040600dc10483cd1e3a130ca00826b1e16036c9f254019876349c1708c9aa7ff05e479180cf262e3c540ba8ec10bde17e4162818319364ff626181f71e394fee034804100f54fe616282e2a7ef1aa438653f584124fd29b3c0cf018606540ce9366810701a404153f5807a02829f9cf43274e3c1a9f8c5c11eb54fbe0fb8f38a7db08f41198f48a7d7034406783eb07de3e9c7e193e98ada17029f3c5931f694f9611b9276a7c700f401f8e4702a639e29f0c06900860e7403e53df848a3d0a770d3a916c23b8295dc0d1019e03240618f81240a0f347bf8037063a4aec0f54b61819e03245b052578512033c0649256a7bb034406780c9018601a490283cd1d5a00dc18e832903d63aac2a793db87220dda9ecc6730b714f5e056822ca50f01a497387850dea07540098007250d4b9e03486ad0dae4b9a9eac3f524e14b4e96981d8a7a731ec16d8c26a7a3030417386c1279f1ec439953cd81821aec3e7870904c94f2e9d88e3ca7930fb41f88eaf240a3ab29e3cf49051e3a829e2c24b26bd4f0e072816901260b14147813f27364b5c37053c19a7a328a9dfc6c303f21c063c28700a77b3b94796929b81364a6a9ddd3bb1db14e9e0d293a6a7770b147a153b9879a3d3a9d7c16b01224eba9dbc0b9039a4ed60d2822aa767091c78447538e6e1d4a9d8c097043a080a9d7c2e3027e1cd43c286e4a60b4c1406053ad80b6087c0d281c6a7573cb41628f48a753026c9bf53a78136086c10253a584d608aa9d1c1270581) (q (ReplayFast.packedGroup 6 0xa4938528d812e3984115820d10d149c604d80d4834300541ba413d827a0684065825924e23e1a0d0c1a11f0e4a547b841a1858a49c479f8029004a081a09ec13d012201a40d0928d0462093412c825327b63ccc9e48f4901ae00f4106930501414a361fe800b251a4fae04e93b9879a00ac06a528d87fa17042a785c70342130c09e80911f023d3c7db80db262e4ea49f48f391f4608cc1f886988d73082c95f41a189860b1435c8029004a00ac06580cd040e0682938c00b058a3cfc6acc09b04a64d4a35cc4c300160b1435c93bb0136094c3c08fa319570fe406a47818136094c103803708060f3235cc2c5098604f4048800b00d20dc41f883fd08ea3ce49b3809d0792035c01e80d5079e028c118930489e708dc0fe447587fa17dc2f7809b26fe094c172c5770b81002e0ba800b01b6035c1728ec51c82208c2e3927085cb002c06b80db0d720344067817702f20b9472e8475255e13cc3c08f871f6a3f0c1628c468f0313cc23a800b01ae03441728e5d02ee1e0466c8cdd195619cc9dc4cab8f02059c0ba86b927524af423a817709e6033c068800b01b60b94957940b0dc21efc3698ebb01ca3ebc0bc80690bde17e42388111074e01e4655478182f217bc2fc847102ee033c06886b90016036c17292af09e60b147c680d71cba3e042c98e571efe11d41d385171ab210741f28f7d073a3e2a279c0cf01a21ae400580db05ca4abc9d48f4302ee3ccc0bc8f3f0ce63a7c0728f3708ea02d40b380690bde17e423884f3074e1e046ad87bf00f24a32957d3e90b8e3d3223ac1790bde17e423882e502f2034435c800b01b6035c957926f02ee4f7c72e84751f6a19cc7308fa327524eec16283a70a2e32d420e83e51f260e747db447585ca05e435c800b01b6035c957926f27524eec0bb93df058a17e426185931f4e11d4005817901ae399c06883a70a2e32c420e83e51f320e747e053dd9046399a9edcf871cae130c9ed53679e7e392c26188231e714abe2e38e4f1eaa208c95741fd8b8e3cb2005c6b902ea034406782e500163b3c90293e924e1002e172800b02ea1ae49d492bd02ce0344067806903fa05dc0bc93f127d6030435e87d10dbe05049ee9366a8173aec7c680e527cf0b140a253dd8282050c07282c51d4d0ef61de83c28d8b19cc9f342e78d8a03020fec2e5001605d435c93a9257a059c06880cf0192030c034817702f24f7c9f893bb27d60b1406086bd0d821f443d886df0e6607f4173920527ba502675a84c31d5d49be7e184c324dd0b9e9d493bb058a3ebc7d384c30ce63e8c17483cd05120b9a9f8d3f1047a08fc7bf93e91f194fc69d48f331e6e4fa47d053ef8d1e0fbc7a153399f424ce29f5c5c727aa3e9c9f593fca7bf3dfc7c3920509863e029ddc68f09863cfa9dcc5931f014d9e0728e9ea6733ccc11f8f8ca5fb19cc27952bb8ce60ba295cc3cf07914a8608d8110a4e31ae49d4817524af18dc9aa8ed88787164c1e14fa1847a4f7a770c4e91d730dc46fcc5ef0bf211da5b0c28903c507f62e3800a83430f3479c419fa5723dc2005c00b033e05dc7a4419f8d72002c06880cf033e4bb47ad93e91e9a0fc40bc8f54833f1ae49d4800b1e5a08f40ba8ec5058a37e495e816701a2033c034864901821af43e886df0df61d545b08f4d240a3d3c1de93e91eb6164c67a8cd903fe07f41e08671097a13140d0819f0b5646c21dec23d058a005400b8145077a07fa5b0c1750d724ea495e800b1e5a08f40b3806901821afc3df874d01a2030c7ac839716c20ddc18e832527712d8606880cf0a9e154c9f842e7806e078a172c371052717bc2fc817908ed002e0ba86b927524af40b380d1019e030c034800b0b82153c2b68293046e05e417280c10d7e1efc3a682e70d324bcc7db837d063a0f3234cc39705c50b9e0ba86b927524af411b816700d2030435e87d10dbe03447678fa71e6e3ab416280e5028a49d4261820d1cba3e8a172c6b9275205d406880c30cc20b947678fa71e6e3eac1f682c51f460f2472e8823238a105c106822b1f220e7459942e58d724ea40ba80d1018619841f883eb28063cfc7e08fb5058a0e5c1e48823082e399c115820d16650b8e03492fc852705e400586b901a2033c2e0856d0a9e05d49d492bd02ce01a40bb93d11f163dfc7c3839707e21a641bd400b82ea1ae49d492bd02ce01a472993d125420a4c35c93a91ca64f447d0800b07de4fba005c1790d72394c9d493d105263e840ba92bd02ce01a406086bb0d821f3c3d887090e66002c33994031e7e0b14171828916c23ae4780400b82ea1ae49d492bd1ca64f440b3806901821b043d8873305260b940058e9f058a3a6a005c1750d724ea495e8e5327a2059c03480c10d821ec4399829305ce0a2417286bb0f9e1c243528fa100163b845b0804104c201ec722811b02ae39f2005c1750d724ea495e8167058a18dc0f9800a9f4305d435c93a9257a059c0348f43277605e47e1927101821aec36087cf0f621c2439982e324ae3ae6105826085271ae49d48e5327a205d495e816701a2030c03492bb05263b649dd81791d763f0c072927101821af435f87d10f7e1b7c3a6814509863ee490283cd1f5e0c74194837507223e82149c06902ea1ae472993a927a24aec95e816701a2030c99c8eb90b264fbc06086bf0f7e1d349b382931da2) (ReplayFast.packedGroup 6 0x2440b58f00827b473409e41fd82d602440fe8eba8b230fec28384f689e71afc3df86f11e86026c9bf8f2905ae4da403493f3032e07541478eba841f05ac048806908123e349d4825727d23cdc10785910e9a1efc35f84f301813e36005840902d6171c7c98f8d041e11946ff8f091e7a3a7c7d5c11f1f3b0a3c943420f841e11d479b420f86e20fac1074f93846e09047854f8d801610240b580911bfe3c0678481fd1d3d37fe12993da8b23002c20484f700d21644192837d06ea153c1ca85c104a623462838f3c8b230dc4107c4751e7107f6072828f259904f609e81fd041e48147d3859111a2156c7c392c7033f3f0c0cf823f07e60244034819d19db158493c455b91a202440b5855a91a3035c9ee455b9f8608fc9028fa707e6027403480c10d761f3c358855b1eaa208c1fb8dfd1ccd156e902855b1f863e9c1f9823f00d2030435f87bf0e9a3e347e18fa707e601a4791856106f5164609e81fd1f86083c9028fa707e602740488f3f26fe3c8c12185610b22157c7c3816b11a116460fe8f3f041e036c2c882471ea923462ad920505c63e9a2add2051f4e0e448e28f98841f04f40fe8fc3001617dc2f78fb5041e036c06b8f551cce4a6404b8f8709de3cfc2c982c511a2156c12480d507f23e9c2b88fc10aa633b22adcfc31e46156c2aa8fc08ab717dc2f7936e89df091c9d8420f827a07f47e18fb507de156c7c3855f1e7e164c107819f9e46067c729420f827a07f47e1855f1e7e024409d820f1eaa2c2434384ef1531083e005824b041e0bd22afc00b00d2026c9bf825103a23c8c10382f905ea0824121819505120bec0ea86ed0f9e1c2413092991ea9156e09e81fd1f860fbc048806902d6091406086bd0fa21b7c37d855b27523cfc2c982c52659156e09e81fd1f860fbc048816b00d2091406086bd0fa21bec791855b1e7e164c162819d03fd156e0fe8f23027a3f0c1f7809102d601a412280c1097a13147c98f550136091406086bf0f7e1bc46ff864924ea08241028195034a49e40ea8f010abe156c145821723613e4e04d86bb0f9e1ac40fe8091048e4ec410193f51ccd37f61068dfc9f1b002c775c24911c137f695c828c91c30fdc9f541fd83fa48146fc4733816e3e32385c6d300160be414492e51d3d164604e800b01ae4d9c103802925b513061fb83cc851b00f405241fd898604f49ea816d01223ee40fe870b1e720a347c08255049620c47c9428d89861c2c79c81fd046204f47dc8dfd096e13049ea816d012201a432482c50ce633d42c5859111c209247a780db01821b043d8873305d20a34a0448e1827a130c7dc86730e163ce416281fd046205b478e819d11c20a3ca0448e180d20ba49ff87308e1704f49ea809102da07f411880690986091c7a780db018a4dfc78e8fb904a23e0433982910d8715547db429181821b0c3c287b30b7107f609e84c31f7212dc26093d502da0244005806903fa3ce411f870b11c23e0441880c10d7a1afc36087d10f7e1ec437d86f10e663e74148483181b620c2470cf39058a19cc47088dd01a91c2e09e84c31f7207f479c823f27aa05b404880690e16030406d8f4f25323e04162867307f23e8c9688fb70aa633c2385c13d09863ee40fe8f39047e002c35f87bf0de23bac7c082f905121c2c78e8f9da532394a775c6c30f0a1ecc7dc823f27aa19cc1fc8fa31f7216e42a98fb683fb04f42618fb927aa05b40488f9d03fa3baa7cec0db01ae3d3c9d88e609f273c743438f4e852308fc0058f1d05223e0417c82890e150a4678e819d047e37f40b680910c920b1433981f903fe0ba42d2859105213bae034809b26fe081c78e8029006e06540d282431df6030402086bb24f21f3c2a78eeb26291c2e034869283fb031c09e84c31f724f540b68091001601a49bf82071e3a065412180c10d7e1efc37881d505120be4a04828f1f0104f6048800b00d204f40fe870b013a48142018781079a3e9c79f83291f32010c1c888231cce035c7c88231049a095c7aa8f23041a06740fc807f0d521bf27c8c09d08064ee2385c1fd027a02440348fb51f2208c4126825704b2094c7aa8f231f0e3cfc06d819d02d63e4c7d38f9d07761c2c67a4f9d80d2030493c86bb0a9e1f3c8e886a51f324d6c7e04f9387d649e42ac8fc09f230ff40fe8fb5027a024400585c71eaa4f6c7e08f3f258e08cc06d85c10a9e01a437c8fa727d23c8c0ce92f524f21bc41dd87bf0dfa07fa37cc0db07d61a622abd2010d25083e1828f7083fb02440b681fd0462093412b8259041e4f7c7a48f150e1e3e2a107c1fd01a6031425b84c1098605b409e8091041e48141e483dd0832105ca0785571f220e747d54557872e0e447ce455181b6035c727420f84a6095c126823100d219246fe8f391e9e3c7406d819d0b7e3edc3878fa323a23e4c021839d00fe1a943e786ed0df24bd40ea81f90aae1544145820e8e1f036c1f885590d3107f6261816d0122002c03481fd07fa17042e3854f27b64fac7c08f391e9e0bd406d823305f60994386870f0f7e1e1437886c325ea030478e83f127d23e8aa07ccb509d632b2946d217060a49b2418d2991e9d07f6261813d00160ff42e0854f27b607f49f5800b07fa171c9ed928d10620352946cf4f0cc24a320fec4c302da0244347936703fa3d041f880d7046e1a629edc09b040e)))) (q (q (ReplayFast.packedGroup 6 0x1a4c97a82890ab209949e98f8a85cb0dc40d083fd08ea0b94799816b1f7e0e5c7a041a1833e04f400581a1077a3d6c2c88f4d25b23d1e1fc895526823cb24aac25127b516467298f0b1eb617dc2f783710ac215ec57343bd8342067c048800b00d20ff412c93db05f2170479682890a9e0ef49578f0b239a08ec7aa816d25a50ef6005825907fa170417c85f70bde0dc42bb829d1e8d06860cf813d012201a47a4816b1eb23d6c12280c10d7a1afc36087d10f7e1ec436f86fb0eaa1b4c3c181a11e9a4b642c893a9077a3cb22c8cf491eb605ac09e8f0b1f6e4bf47aa41a1833e3d240b5809100d23d647ad824501821afc3df874d0d7a1f443aa813d001648049d48f2d034225541ca855b0b223d4a900cf5b24020fec78b4f59833e3d240b583fd25564ea412b92af1e5a06841cb8f58a557067c1fe8f4902d604f4048800b00d23e4c06086bd0fa21b7c6ff93ab02853ede2328fb6a4030dc42f785f70af63d247858f5b1eaa19cc2b08dcc83430244034819f27da030435f87bf0e9a1af43e886df03da04f49d581a09f7f024403480c10d7e1efc37886bd0fa21b7c35d87cf0e121a9409e8f091e6601fc0028007028a075416c82649f673ce474f832525ca1b643a9837492ab3d247708f5a92934da49bf80b68d8b034c06382070406065410492aa833f04f4005825d0d8a01cc9d48249033e0fa47d992af1f7e1ccc06a89550b6625227dfd3d5027a47346234fb384920dc447085c72585067e0cf92991f1b4734959419fa532067c3628249275201cc12e813d0122002c0348faf255e4fc406086bf0f7e1b4c7df8f8d28263eca7dfc73311c23efc06a4fb39e863ccc339895501a93ebe1fd83fd09e623447758ee1188d3bae1fc8f7e9dc30b143398cdc91a30ff41fc8fae89e70fe479b419f8d8a4ea4005837109e623442e38ee127be067a468c4f30d8a4ea44688ee107f6067a468c3710bde17e49b044f38d8a09249d4813d0122002c03492f70b8e4ce406086bd0d7e1f443df87550e9a4ecc27993e70ab613dc77588d11f660c949de920089e7024403486c52752092497b85c726720304039813d001613cca09c2c51192035297bc6c52752024403492f707fa4ce4060941307f63e1aa09c6bd0fa21d541fe86c527520fec2ad52f78d8a09249d4813d0122002c03483fd2672030435e87d10eaa4bdc9d9cf330e6623849de8f809f7f4ecc7c04f8d84924ea4039813d0016311c7df8eeb1e7a0b1466c88c90b263e347d14f3d80d23cf2623cfa71e7e3f0c90282c5188e3ed29f3c6bf0f7e1d3435e87d10eaa1b7c36293a9027a024400580690ab63bac1ba88d1002a4f9a2adc13d01223f0c79f855b1f6a4ef619283c2833f067c79f5361881211da468c6bf0f7e1d349d488d11e714bde048806901821af43e886df027a5044279c6c10f621e0c09e92fd09e54ace0b5816d1f0d1b1600585fb0bde1b1412592b28abf157c79f52d3a5a603024a8c23b0d251b1609e800b0d8a25441f485c726c24bdc9de49518d8a25449fed1cd1f0d2546362813d0122002c034816d12a2171c9b4873301821af43e886df0eaa4bdc7bf8075240a3e049d980d5048e38f479953b3813650744a452f78e663c542fb85ef06e215842bd8943128a372c66b80d5048e3ccc13381f3170d25463628f15012201a41fb83f907fa3e047bf93690e660c942b080c10d7e1efc3a68377072e3e2a362c13d00161b148e683e90b8e4f547e183f307de4ff4a0d46c5a39a04f400592f70b8e1b147918f290ce633744a8895501aa0b149d946c582d6024403492f70b8e4da406086c10f621e0c09e9415240a504ca1182c519b21b1466e542380ea002ca0b816b027a4bf2a0ac13d001617dc2f7857b283650542b0894319ae373416294218ce6505e9388f3ea5ef0ff49b492f707f2503a97bc16b012201a406086c10f621e0c09e85f70bde0dc42bd941702d6024403480c10d7e1efc37880d3018e04f4a09856119ae373416282e10ce63cfc97b81daa82705ac048806901821af43e886df027a504aa0fc7d10ea90f2604e83c8834306840a2541b9f4e3ebc3398cdd12a20b1479b9271848e49c2a0cc06901821aec3e786a500fe001c93c54179e464bf479454158d7a1f4436f816b027a0244a09c4f328230b140a1540f827a3e9c7d793ff8ce62bb2723cf0909de391a9face5709de3cca9f9c37127e50b962fb85ef04620b929f9c5f70bde0b929efc4f727bb17bc2fc93c78a0e11ca9dcc24b11c13c5e1f98371001613dc0348f17063a0c949d893151f660dea9d8c09d079949b693680d49e2f0fcc00584f700d20dd41be83950ac23c5a9bfc23904863c2a9b7c5af197d4d9e1478593185d4cb6039824901a94b6e7a184ef1cd94b1e12b8f90a5731b4c3df86e1027d49f612b93e89f7f01a47d78ebb08ca0394088811f1f7d499e034854f24f13ece1ca85071f654806005806907f613dc1ba837d072a153c2e0927c9e7b3cdc74f80e508ca044408f8f3c91a34ea419283fb001601a427b8375072a2342790c0691e363a7407284650222047c7904fb780d24f1c7a98ea1023e045278bc5071e413b7604d86bd0fa21a2435d87cf0d4a02440348207004200cc0ca81a51dba010400c807b00fe038408c8395072239e479092671e2d3e3620280d499db01a46764f01848a) (ReplayFast.packedGroup 6 0x524156803301ba039c103894901ae16443858593029a39822c8c5ef0bee0dc42bd8f3f0d8a1642277c3e901a6031c09e86371db23b047689355012a13bc1038e41032a035c676494987d204f431b80691292024c06086bf0f7e1b4c66b85931e3a3abc3aa8e8e99af01a475d8e990eaa3ca24a4c3e901a6031c034807703423c2474f8095051e030496a9336928705bc75d8eaf1063164c74f4755851e4cd2385c14d1cd91b167a185611e1116467a18f091d3e19cc1478c8e8ab7090478445578ab23b5a1dec0990292098601380d4841f1d24352419f827a002c7658f330132067a0d0c13d00163b4479c819fa5e205220a1c16f02e63ad209ec00b027a050c06d819f0342154404b8823106207f405b85911e8e3d320fec25907fa4a5493641a1a532067e0d0813d0286035c0cf81fd1cae1ccc41193411f0107f609e86b1034304f40a180db033e06848e68f491eb64ffc7aa41a1827a050c06b819f25b647349fa81a127524ffc79f41a18286035c72391cd033e4b6c005813d034207f4a0d807527fe505a0fec5f70bde0dc42b0857b128650846e641a1827a067c2fb85ef07f215eca0785611b9a068433983971f8106862088d56833f050c06d813d00160ff42e381a10d623d220a1c13d0016067c0a183e9017e083c0fe80b71ca6155c1f989550ab64fba0fec20f02860fa40cf813d0016096417a82f905f60a240fe8f91077a02fc8e686c504c24c9c79146c59e9e0fb47aa41fd84b2002c0fe8f911e720fb4974420f8286083c9e493fc8d630b14548420f841e0b1409e8a908d33083459c468b855a157e9e99400841f050c10793d503920fcc1f791cd1de5155e9768f5a841f050c00581fd1e66155c34783b507da083c79f455787e24ba20fec3e91bfd06866ff8f2c8287067c09e81a1028607f405b8e531292155c2adc06900ee17dc2f78a9115da2ba42d781f30b264d0c5734557833e050c0fe8e53129202dc09e80910276002c03485f70bde155c4aa8f0915da2ba42d78ae70af60dc434792c50d1603022abc143033e07f47298949016e024403483fb0aae03040b6855e8aaf002c0a180d305f20a2417a82fb03420fe41fd819f03fa394c4a486bf0f7e1c2c1e18cd71e350f0e03486c483fb050c09e800b04b20ff40fe83bd80e6211c06a41fd8286096400581a103fa08cc1de82f505f6024403491cd1e4605b49e643bd834207f4119800b02860b9612c82f905120bd417d826180d2155a0fec00b0286096417c828900d20ff47c889551e8207f49f493df1e6e0e5c7d941fd8342002c0a1825907fa25542e0854f05f20a24048813b00d23c248e6935125924b4a0a1c1a1033e04f404880691f1a050c9d493d101821af43e886df0eaa07f417283bd04c21ccc7bf92051c7a3e02130cf8d04c10ef617281fd1f1a024403481a1033e050c9d493d101821af43e887550d761f3c358813d077a1ccc9de8f81013a208c1fb8dfd1cad0ef61728f8d012201a40d0819f02864ea49e88f5885cb07f47c6809100d206840cf814327524f4406086c10f621e0c35f87bf0da63ccc1728f43027a3cf497e8c4685cb050c9d48f3303fa3d0c7c6809100d206840cf93d101821b043d887830d7a1f443aa813d239a4bf42ad41fd9f1a024403481a1033e050c9d493d101821af43e886df04ae07f417283fd0b8249f42a78f7f0d323e2a172c13d04c30244a0841fd84ae4ea41fe85c124fa153c79b86991e81050e7c681a1027a024403482e526d2030435d86bd0d7e1f3c3e887bf0e121b7c37d87550de2050c0fe82611efe3c5439992051f024bd41e1854f064247447be4261827a07b47d793691f1a02441628cd9028a004c0fc820d1cba09849948f2884c33e34048813d058a337403492f51d56502a0fec1431f1a024403482e526d2030436087b10f061af43e887550d761f3c35281a1027a07f47bf8eeb1e2a3ccc9028f8104c247447be8043064201fc1df838b07360f3c7c2841d08ca13e42788f8684c3026c2a78fbe83fb050c7c6809100d20b949b480c10d821ec43c186bf0f7e1b4c09e81fd1e523c8476e41fd9f1a024403482e526d2030435d87cf0e12068409e83bd04c207f45768eab8b5e336416d8264877b0b947808f4284c3026c06086bb0f9e1c249699279051206549e98205041209820a1cf8d012201a4172936901821afc3df86f10d7a1f4436f83bd02860b1478a8eab0e65050e09e809102850ef617293691f1a06840488069077a3c547998733013615847dfd2791f6f06541028f17841249d21dec13d05ca3e34048806926d2030436087b10f061afc3df874d077a3ca47848cd71e2e3b7697e8f2299af034c1fb8edd064a3c721dec13d05ca17bc2fb83710af63e34048806926d2030435f87bf0de21aec3e7870903420ef404d927504ca08249e98205051206540ea43bd86e23d0c99e856119ae0b846e642e59f1a067c048806905ca0ef49f680c10d761f3c3528fb71efe3c540ce926723a23df49ad8f8a9f6f02440348f5981821af43e886df027a504223ac06901821afc3df86f10d761f3c3849364877b0ff400583bd1bfe3cca1decf8d034204f404880690bf617bc11b80c10d761f3c3848265055a4f4a172c2e5033e4fb40d0813d012201a406086bd0fa21b7c1de94111e290ef635f87bf0de21aec3e7870900d2)) (q (ReplayFast.packedGroup 6 0x17e420483bc8343039c0cf800b04aa01cc0348557013205249a580dd01aa0fa42d880c1012602540d045b181ce002c12a82f9053a0a2403486bf0f7e1b4c2d893a1021d16c6073800b04aa0be414e8ea48b2b4a64073455781ce067c277c00b04aa0be414e813d1d91067e07385fb0bde067c2608551272a49ec9e244c181b6039c09e9382833f039c0cf8231262d067e073800b033e02640a4803325de130408880e7027a18dc034807709de02dc25f83f307de16c42d9868f153a07cc98344ef89820fa40cf80990016052401380e704b20352260c0e7039209442608093012a3ce2260c13d0c6e0444073819f0392094412c84bf016e01a406086bb0f9e1a9427785930d0e3c720e4d31701cd067e088813d1d8a3b44760819f07da473476a419f827a3b4404a80e7001601a406092b10d7e13cc76187bf04b21bc498882f88223039c00592b481cf04f400581c91d9602640a48035098204f40e48ea71d960264005814901ce3a1c08d80dd004e00cc0cf85510c6e02540888f1527523ccc36185930e66095c367855700d2165406046cf87d20fac93e8f7e8b2b01a435f87bf0da62d84087411183923a9c088855782e24ff2088c19f039204f47538ecb0132002c0a480e71d0e046c2a893190d4a1f3c36780dd00d204420e4c19f00160724902855727521b0c96386d5240a027409e800b0bde17e437685951d9d1bb6902809d001617bc2fc8595027a01a476292bd1db2036c1f980c10d7e1efc3a683f726f64ec22abc1c9240a155c36ac143080233b22abc19f1f260724902809d076a04f4005855725b23b3c78d80db0292039c4684557833e0724902809d001617bc2fc85570b2b052401a83cd080211da2abcf9305160ed409e80691db23b14760930f07e6036c1fb93b106523b341c894190d2e003c0eb428ba40a04f4005806908061e049d88035065249647668ec51d9e3b0476180430722036c03f86a50f9e1bb42ab92f4839304f431b828b0e164ea44a1828b0e164ea427980990016052407380dd033e15447d0806903923abc7478f390236024c2ca80c127aa4cfa2cac069251d0726145870b275213cc04c800b0292039c06e819f0aa23e8403480950b2a07240604595827a18dc9d4858d00d21afc3df86d30daa164c2ca46d58d7e1efc36980690da91c2e385819f05164da441880990016052407385511c7a0a2c9b4819f1062335c3aa81c987da0fbc0e44755a6ba025404c800b0292039c06e855100d2030435f87bf0da61d5404a80691e2d1d560348ea11cfe1d547854cd78132002c0a480e701ba355c66b4831827a3b642798ec51da23b0404a83ef106237360b78e9a9063036c04d813d00d2030435f87bf0de23a6c1478fb703a91b569508e988b2b4a8473e458d90623aea25fcf4f1e5a164c7ad428b827a002c1fe86d5051601cc12b927d1d9e026406a428b8e160a2a23aca41147e0b6c52a428ba39a067c1fe86d50516026400585510292009c07384bf04a63e4c03484751e124f8c74e8e791e46024c08d932724d111d60cf83fd0daa0a2c04c800b0aa2052401380e7097e094c01a8f9308ea23442ca858d1bf923467568dcd1d1916562f785f907120e9c238458d833a024c034854f24ce4bd41f686f51d6a3a4c3c2828f02364b9a25fc00b01a911d673e8dcd1d3d0a2e7c9813d1d8a3b447678ec101b60a2c2328e9b1da605bc7d5428b827a002c6ff8ec3033a18dc2c68595012a3b1406d8df500d219240a18ed525be49e406084750d7e1efc37892750d2607cc310828b19ba12fc25a91b08dab0ff400586d50132052401388d104ae0352468c3fd06e21b54676819f0aa20264005814901ce3e4c9f9825311a238f678e8dfd9d5e3a3c6e6c28f02364a1a676c00b0bde17e40a193c709ed15460a6855091a30c941f580951f260264005814901ce037403480c10d761af435f87cf0fa21efc35286890da61bc427788d11d3a4a8473c48d18132002c0a480e701ba01a40ce8019007e39c4147869289df0264005814901ce39f474f84ef1e111b561fe819f027a3b147688237012a1b5412b85c10a9e3b5c37c870ba39a050a36ac19f027a3b148e6813d1d82025411b81431daa1c3c76b46c3a7da4f4479644ef82364c621dec40708ed067e09e86370016171c1de8ecb0e6602640a48035033e164c260c4c11f01067e1de819f048e3cca1dec5c7001613bc36193a904920ef438546c389de04f400588d10d86027490283cd1d9e00d40a446c391a2171c9b484ef027a18dc005806919da02640a483bd01ba039c1238cd71b9a164c78e8eaf1d1e0674147811b02261b543d886f30d86076a6e6cf391d3e05bc6ab4cd780d23aec7a18f2902de0a3c66b86d50f621bcc3494d578132002c0a480e701ba04f431b8069012a0fbc2c98f091cfa3a7c08d828f021e1b543d886c10182035c0a68e4a99db04f40058ecf09e601d493848d189de002c75c84f706e24f72279c13d24ad13be09e86370016034c27793a919da13cc4684ced81a603342e393a90e16031c0058149006607942fb85ef06e215c24a4c09325991c2e09e863700163b64470935489df04f41fd80d3018e18dc00584ef11a21c2c0a48033040e13ce279859311c20fe47d1470b87f23b3a277c0d30016238409e81430b8e4da406980c70c6e002c2fd85ef09de) (q (ReplayFast.packedGroup 6 0x7d616283cc833f131425e91b0827b07d4073800b027a38a47dc8fb50ce6067c25f8f68833f002c71481f907863da209ec13d0016067c1728e2f1ee212fe038809b02620f0c2608084833f039c0cf43b7801638548ea8ee11c5d04f60fa80e71f2605ac048800b0cc2197417d831b027a38a478e8f4f1f6a01c41e1806d27aa3bec27792851cc107e677d8f4f0cc23ce411382c525d504f632e80e70cc20c6c0fa800b027a12fc1db8e111e4601c42618673129e4a140fc43b7897e01b40fc8557001647549ff8e2e83f30fbc0fc809b1f2605ac0488661076e032c2768131078608bc1028021010913be10a80d924ed13b600591d51c5e4ccc06086c10f621e0c97e44bf83f20bec7c9816b0122002c71b8fc300e204c41e193d5097e4a0c73644bf9e0e036410a84be83f3026c0058e1702620f0c0fc84c1804201449c5820483f3002c9038e16827b19740738661063607d42fd85ef03f20ab42ab813c897f3ca40369276876f026c330929d04050b962fd85ef09dd07d617280e703ea026c1298207032a00847c985ef0bf203440bc85c10a9e0a4c0058e111c1201b40eb80e5051e307a172c1f504bf026c129820700524d4a0fcc0e703f212fc2ad41f98cc208ac2fd85ef055a002c70a8f2d1e123cfc74f84c3051e0b9459383c31c8907d60738f9302d6024400581f51c523c7479c806d033a0b140fc805123c23da20fccf391e9e19841158e61041a036459c81f9168a1bec3e886bd018213b499f41f581ce47340cfc5510ab612fc2c780510982156c16291cd1f2605ac048866109863c8c036819f0fa21af4377872f076e03040fa825f1ee21a4c1e182dd044e2d120fad1cd02d607d21dbc05123ce47347dd865f0bce17e41f583bb076e3e9c66083a907ca47ec7cc845d1d2610f4666419f8122067a2c7d1cd0016475435844bf858a039c7c9816b01221984115858f097e083406c8b3910ce2d0426183bb1e4603040ce93be8b1f002c8ea86991c01156e16291cd001619842fc8e171eaa01c426182e5119204c41e182271dca2ce41088e4f00a202bc0ab8087238e479c3918e7f1e963d4c21e8cc68aa3473479f84c30aa20b922abc05123c115460058e1526024782279c6c1018107d60fa93f889df130c34544c1a3c20b920cfc6df02ae067c74944bf8cc208ac7278e6709862ce472282e5078701548f042e58cc217ec2f7865d054a0c6c2af419f81c204fa073c00b0bde17e407380c3019e067c70585c724ae081c010940309d20a4e8f38470833f067c1728292833f039c06780c30bf617bc2e3819f1e3a0ab4757828f07863ee42fb85ef058a30cc61785af0ae630b20cfc0e702f2067a1e6c59327810a2e03693c2833f17ec2f782ad0b8e0a4c1b880e7019e030c2fb819f040e00dc09e8573239104f60058e111c1238dc8ea8e2f051e04f20cfc19f058a0a2c1e6419f9e863c2474f828f033d0f366178c270b2649ba1e1cf39040609aca038a72877b30bc61383b918450a4e14980e781ce026c1238207005232ac073809b048e081c0148df903430fec06a4111a60a0292073c0e71f1a373476540e7a57a171c92b81110342039c172c00b1c3a01d41d493010111072609893010109039e2fd85ef055a039c16281c91e3a3abc7dc806d033a03941478c33185e16bca0681da839317ec2f782ad058a07241de8f290b2634f41728f12877b0b14147858d1d4a34f4172c31319450a2e0fa8c470abe3b841898f7883eb130ca04828f1e4507261628899185e163407292b9022d06862f7800b0bf2068470e80711ebe4c04042813708e506862f785c70bee15ec08892570bf60ab416281a11e3a3abc7dc9315051e30b20d0c1110b8e495c16285fb0bde0ab46fc81a107f601c42f785f909ee11cc24f849b011906860058e111c124d9c71b41118b8e495c2fd85ef055a3ccc79c8f091d3e3d0c147811106e247340cfcf3f277604f63398c7a82233d0c6fb85f70bde192479b857b0d8a30b463a8c8f191a0b0c26284bd0ce2163c2c491b081cf039c11e823b1e29039e2ad8f32816f3da42618f708017039c05b93a9022216540a6929f00164afc9088e44801702dc07385951ca6002c088809904aa01cc06a8409033e3a840b88f548223039c27780b781ce002c0d0809d016e052401a83cd01a64c5a05bc1a1013a04440cf80b10176039c09e800b1d823b1405b8ec304a20bd417c820705f60a2401b83c3079902de088813d1d8a3b040d09205076a039c31b85f70bde072405b857b261e4b045278823253d07260cf80b10176039c00582e48343039c00581a10132052401992ef034202640058149003e00cc08880e7027a18dc0e484bf029a4a7c95f81c71c8907be3d886ca8393039c12c9316834304440cf80b10176039c09e800b00d23b0476281a101360744128820704120bd417c8195256d068609e819f016202ec073800b09e60b94761419f81ce002c0cf81c9034216549638e528393039c00584c1277215420d0c19f013a002c0d08149006a0f3406981c88343067c088920501ce04f403485f70bde3b047678ec5046a0a2c05b857b07e615849e588532561067e073819f09824a642a8419f81ce067c0058255275206840f780990b2a07f472941ef81ce002c17a813d0c6e13cc761823303ea07bc76283bd251a09ac43443bd8bde) (ReplayFast.packedGroup 6 0x1a5e03786968f43024c9cc41fd82ee07f23cfc3ed25e51e76325930c8f37023c9cf479580ea494a3c9c64b23451e3e30791ea8f1b183c8ff478580ea32aa146c08f05191e0e32893568efb002c8ea47738c962d6a3b8c64b246d01fe034807e80f701a403d408180d2020203ec06900f9167e326859e8b3719342cd459d8c9a16722ccc64d0b31165e32685968997193c26544c78c9e131a2a0c6090a81150e3048542827f024409f41d580da0752052c08f0149029e04780a683f7024c0fd4141812205020a2c09102890de6037837886ef01bc1bb40a1811e02821e0c09507810dd6037837486fb01bc1be437b80de0dea0edc06d03b5075e03681d683b301b40ec411780d6045a089c06b022504560358114821f01ac08743bf812a0efa051c08f01450a1630682848507183414142878c1a0a1a221c60b0885111e3058446888b182c22244418c161102140c60d050107fe04981fe8c6b181c31a46758c9619d2164c6510591133632784cc8993193c264476d8c9e4692167c651059d0b3632882cc8597194416546398c0e18e221fc60b087d19de32586768cf7192c33d453d8c1214f229fc6090a7d07d630781f48ec71f1c3de47218f8e1c8236dc7c70db51d863e387928da71f5c369475b8fae1d6a346c7bf0d191d7e3e793e48e831f3c3d6473f8e821cfa396c7410e591c6e3a0871a8eab1e3c3c6474d8f1e1df23a3c78f0ed91d163c787608e6f1edc3d347358f6e1e6a399c7b70ebd1cbe3db87948bc71f8c2f1470b8fc61e8237fc7370f691bee39b879e8deb1cdc3b946f18e6e1d1a377c7850f651bb63c2879c8dd71e1437544238f62108a373c7b10ee11a263e886888dc71f443a246df8fa21b9a32dc7df0cb51b563ee865a8da71f5432d46cf8fb6196a34ac7d90cb5178e3dc85e288471d8c21140198d2a0062348c69100311a3634680188d131a2400c46cb84a2081a362c06d12a11b0e072806b25591b0602892068d7f01cc9bb46bd8c1a4d8a35dc62524951ace04d9208815f025c05745498c2215220f1c07303c50f1e04e83c6879702741e541eb80e607aa0f3c07303cd079603981e483d301cc0f442078136081a100c09b0401080e04d8202840b026c10244598c2611621c4c07507110236038808c8a9b18442a6454b8c22152a22fc61308bd116e309845a88af184c22b445d8c261172320c60f0c81191630786448c87183c32146b1876a022234cc09b27111a4e005932e8d1f188c31f468b80ae4772343c00b1c6d19c60058e2e8c93002c71645e7801638a22d8c00b1c4916560058e208b23002c70b458f801638522c6c00b1c21157e0058e0e8ab7002c704454780163812278c00b1c0113be0058e0a898b002c70e43b7801638ca1c0c0db26310a4e168822683eb12848f541c982d601b4147939a82931bfc371413d8f0a1cd2088c6650cda0c6a060d103051e430a05bc055240d022694c808581823da404280c11ebd021605b85ef010a022404c81750292007c2fc91cd0525039e00c93790de9030604280b70132002c0ba8149004e007c8ef8e291c3a022604a814b029a002c70b8e0926663804702823700d605bc022808901421acc3e886bd01820fb48e68e2e8113002c104820d26ba3852042c08500e602dc04c8175029200cc9c79376810b02dc04c8175029200cc9c480b7013205d40a4801f004e17ec2f782ad001602140fa8e1c810b02640ba8149003e009c019814d027618dc32f85e70bee17bc0e481f9011202140c681110b8e47348e783a90a8e0f9c2b9813d039a039c9c58efb1f72398498a8211165904460888ea483f3002c70d41c9a3be002c7148e150b26171c71b408780e2197c2f385f9010e131408583b108ad04f62c88f3681cf157c2c683b901ce0a3c78485931e5104461478f1281cf07e461b40b781ce4ea405b8ed124ae04f4767806f07d607247628ecb1d92002c70593a91d8608f495e807302620f0c0428ebf0076014402b820b1c823b3474d80d907a605bc08841c9816e039c9d485c724ad02de05b8f5f016e039c0058e1d00e607220fac08502623d7a05bc0e700e60e040fa81c90bf617bc153855f239a02da0fac38101ce07d403986610cba072418d438189de0b14548800b23b507d607393a900e619842fd85ef0b8e13bc1db84f10ab608b4028808502620a9c7bc838103ea3da21c0c0e700e6171c9d483b70bf617bc33084f10ab608b4028808502620a9c12481e90112025c0c3932d0702163a2adc24900e617ec2f7826d0b2a0c4c2ad43b7a752002c71b91cd076d13c61e184f08b2b0c4c12480730bf617bc04282a7030e4ddc0f4802f25a24cb22c7c5ef0bf204cc239455b80420a9c9bb4551806e0db2278c0730bf617bc153937089df039c9d4800b1c2a4c0400593a91c2a01cc04281311e6113b61c18472897f030436087b10f0613c209ec40724f9039e8e6813d1da202540738ecb1d823e4c2768ec91d8a002c7058661078612fc75f8ec3044e082c23a44ed9d96050c762806d1daa4b7c0058e0b00e2198432e82fb06360f0c75f84ef250a3902260c09b235d04f6073813d1f0247347c384c309823d7a262c057238d13060058e1d078612fc7a48eef0cc23ccc113820b14910f3612985c085cb01c417243bd87520ec423942e580aa022209ed1cd027907e61de82db18c5))))) (q (q (q (ReplayFast.packedGroup 6 0x49a61388282a4cf03cc0b2525f8c5213b279bc4dd1e6d0a461f78290a3df486435e47ff8ffe48da497c60705c21e4a490d1ef0d79245e3e187130d79232e41681bd109d230e290853e90f70314061809d05f20212406c607101a22a44979373238120262d289208fff1a0415a82d3060e064443d882d013a0ad41698307010a064418986810c1e48a404b802d003a026c04c810b02ca133c273822b108e09c440487ff1186232c07b82832486496a404c9171012212a48bd36b108603dc3f848098c9e183438d925f101203dc48b926710d9202638d864f10121fcc933c5ab0cb5497e3f887190e8e210c92dc47f113b1084220487b913a1fec43d88ad04e6496c14187190e8e497c454847f09ae110421088aaa4bf0274042860f2451496e04b809901e603dc0b284e51151495e26c8694a4a71104925c28324871c6c3b75237831a0af2908c097013608b2904c01d005e071a901c03d00f54806730822c8e571cdc39551ff8d9e1cbc29e51ed8a52180a8f5c22d23cb007401781cca3bf025c04d93a4a3bb194436951db8ca2430a350c6a1052d472638d91c88d431a843e648b38b4a22ca8eac03d00fa4e7414647398c3609e416c87389dbb3b7434a51cf9e7e10fa321c625094a1a0432151c98f9a18d28e3c24f035607928d8c39d235f14ec55d51a5849242b28d1c05d015d439656c8ac5067a2ad2866c64b0b4a16bc92f50c38b4a07cc3e99325059106c60d881b30c0542be04982331d6542b60d181e49f870b540574fc1862609b27dfc3ef064a15841be4fbb812a0fb43af4fb9848205cc97f4fb78c3a19da7dac17701a93ece0bc80d49f5f015404547e18fc21f027d5d1ab0c693e9e29085429f47411408f902e9f4301d4237420f841e0dea7ccc0e1023604fa7c9c05f02153e462b681ea9f1b092c1364f8b8eaa1b5270ec0d7007a142c70e841c98c7013463145b78b2616da7c3c09b04a20352729c15f1ca53e1606f80e520611efe3df86a68fbf01ac948413f82d21f7c370813e9f03018c01c4f7d8a5e18ac3014f7987e6154c1bb4f4b87fe3d2a177c17b04a20bba7b8c49309360d9a7b4d2190e793d6e170919b234248ba7acc6810cdd3d5626e866e9ea7137422b4f4f8c4e3d3633e86409e93183c7a44f4b865e0e221b7c0ad045d0d961b2802306dd3d2633e866e9e8f01741f08f4386520d9a7a0c2710e360a0279fc7470da93cf627592429d4316847504f398ece1e4429e85dd087d0f6626d834107b13cde212849308b10b3616d82cc8b3716943e9870b0b353cce12b85c09e6318b423b4f2d86ae3ca6212845a9e470d5c22f4f2184e20b7414b4f1d8d9e1cdc2ce4f1b8bfa1524907806306560d9a78bc42508b13c561ae854a9e171ca4784d21926d53c1e341866e9e0318b415347598e161d6277dc33908ad3bce316849908e13bbe1ab920e9dd710942728456899713ac2654ee58e8e1f2c9114ee18122025474c84210ef23b763b484409daf16942ce4ed58c2e488a769c25105e93b363e192229d971a143374ec98f121e2c3b387c50882174c9114ec58212117275fc52d0a5600e275dc47d0a093ae613380d49d33134c74c4eb5a7020bfa0c2c18501a93abe08284589d5b0b5c17f4eab8cb6173c9114ea7a6e618ca752c273059d12b6256863e9d4302540498e9a9d3f4dcc9114e9d8ef21f149114e9b8a42167274cc42109993a4e128935e9d1f01b43a892fb05e64bfc00781d69d1b02541f7875e9d0f007c0e34e7f858a0ba273ec05f039939e673e81691cf139f673e90ad02e2439273ec16f02d605cc8574e7982da05ac8664e7186ee083e107807e9cdb05e40d04e6780d61e7c8fc81169cc318440e64e5d8086036c1ce807e9caf05bc147810e8fbb082c3ee4e5382ba19ba2b5c3b10119159e2b3856b0c05393e299860286670ccc19886029c9747b40eb41c9851e072494581d4818303048a54e47865a0d9a722c15f02ba382a720c3f9071138f6212845690af215c0ff4e37832e4fec8f681d49c6747bc1424e2f8a16064a187c30f0cdd38b69ce80a29c5317143374e25860a0bba710c4d10d2938761e780a29c3709b470bc0d30839385628d841c9c23138c3374e0f858a05ac09f4e0b8b9219ba704c24b02fe06826fac17f1be9381624a8723884a1c8a700c31f06e937fe16a822c9bfb1ccc1eb4df7846a15542da4df584b247923f1c03d01ae1f8a6e6c2730591355e1d7808a9a7b4cac8fb869099db0fe420e4225844a19ba184c3090581335e1938366995700dc1b44c7b846a155490181d698eb075c37b875306f1318e21e80fa8faf1f5c3634c4783de1a4261bc029038d308e14482ee858f0b1c8d84c1f8352073a5b0d1ed0d892d6e2f18710965b05a4072932a964f09644a8c40701a9253e1d482e49287096417b47db84661f6a468d1f10a8522661aa8869a372483a433c3e5015d20c6193836a8fc702849c281fa8fbf4b5c99547dd846606643edd2e103f51f6632d873f05fd0cb6196832b0c051f5e949932a8fab056c33747d1824a014c90347cf8eaa13f23a2c7450da91f1e210833b087d1efe98980a08f7b1bcc8fb81168f7318b415642aba5ae045a151c2a30bea0aaa3dbc03d01411ed607281168f670fd49ec47b180da49e23d6c06d25a51e9e325925a810f014c04346f9812a1be2387c2350e1d) (ReplayFast.packedGroup 6 0xe441cb839523054e7e0ce87b0a7374dfc7ca530984764c229bcc7e1268d137e26f83668a07140c9bc93998a163e829c7c56110354e2e2c08850a7134cec0eb5385884a3d4a9c1d1c924d14dfe015801b0c2618441b546b98d72163a9bdc0270036184c08545e78d62179a44ec4d311394de628b85029d933b249b5537788a6407a815c45320554dc62299369825e042a815c12f203d403e80c838f201d408e811838f205546361ce918c8a07140c424536789c638f29b2c5d505054d8e066841c9fc71f0c3b384468cff189424e867f243515e634f86328a0701c427c85790a0640047f1478b8e9e4bec8fb92ff001a4caa281c4f90a051b6e29085a10a7d140e2bc88b126ca01c4281878b0db6048c3f78127025240529abc5290a914cde2fe85f108e542a616982c09d970b4476550a58a3e14f2338c629212d15e62bc9357071619c406680c900ea42a49b1839f073a4cdc7d290a522fd4d7e7f7819307c63b2a99bc671116201d499b812f1f1e4d7a9b1c38b11624d8c9b2c48708f6122449b810510394d8e03a8fa90ce222c48c6812f26bf12cc228933ca15315e49ab838b0ce222c40668391072e0e5485491831f3604bc20e84b309c64cf699a8fef1d9542a61ca83970af24d5c1c586711162033406493371f7a429620e83e3024e3fbc76581928af315e41cb90012151427e9af866e9d171c4c1434579871619c445880cd00ea00ac00d8e8b214610741cf839d213e42641f18579214a170c337936310a24cf41b584991fdd4d8e2c0885a8af301d4851807320fa16b42aa88510aeb15e42f88574a6c3138c78b533581924cd29afc1351fdd4d5e03a935726bb4234848c39721214d5e9ae812926ad4d7603a935ba6b60e7c1ca9164a6af0e2c458807526ad4d6e8b0839722e54d5e259845326ab4d541ce839122c94d568a9839722b54d4601e934381461ad4354807aa6831844337533fa58218e299ec62925dd4ce630b8674a66f04bc22984b2a66b04d40c9532f85b64912994c325077d49ce0b49272a64f032401392588ce30334064807109ee19c298cc7c3262b1c4c14053118d0a4852987c0c90232064a738c017000e39c2986c67d10c94c1e1a286e30d4d4c1626887a6a4431a943a48374a327189c15888b6a32303dc223511b89ae10fa88cc625244143668008fa0a1a701d42394b5b96b60a0285bd26d050141fe9fb8262900b201484b907e900b2054402909708f6202a458c8b12143189431f509780ea1094239507fa0fe120c23f8902a0ff24b424488fea05b1a040fa48b1a00222c23dec7bd03b5407e013801b0215400606680c909ed22c624b88b09fdf03241698192916318947a684a1260a189403a84770bfa01cc2bb90010232032403a8071004e006c0c983070562042c80f9029205a3fbc458501f80ea407c08d90972152428414788b18ab222c280fc07521b2434c1cb883a9fdf01c47f7828f203d400608c807300e2009c00d9001216e046c085907ea22b464488c91150aa6446a8c8d193231e15548c851938ab215848c95305894a1fba980c0cb019201cc1518627116e0bd297ec2fd0fd31cfc3f547cf8fd213643e752f789ce0d9a97ad24326d54bce91a843ea5e3005c1be52ef80ea01cc976c5290aed48063359200a5d7481c01081e28d2f1a5c0eb52e9863e0e341ba52e7832e4b9612181d6a5c301440454d5780ae355a8f9d1f307114b7e2038388a5b70f8496cc329078d4b560708140a5a749240f152bb82e6091495d47b582d21ed2964c23b03b54b1e0b78116a58b1584381c593033a075c96286f683f707ec38192c58dfe16d2961ceb50c71274e4e9857d13a14b063e187910a794af62d583d6a57310943168602a55f169c95752b780a6022a95ac5210a794ac62e985d524a54abe19e85830a794ab60bb8f86a557185c31945dd8bba10dc2a152a18a52483a7a1c549241e018c7a144c789a213ac263529d85aa02b4115529186960d6c01c528f85ba0bfa891c60d124142ee7fe90ff07224402725d0f92206164c88549598a520e0c2bb4935a3be1fca46ac623116f1a0432048b3a4320a02454ce4b00fd218e85d90fb051e44d23f9c7f310691fee32688d48fe706443f987ff10f6027404d88a910ea1fec4a68863124624d44b7486389c6218a3fdc7f31152257c3fd893910ea25bc4bb88ad89ae182c455c27905c2476a454c7ff10df1a04432c6250c81203601781e28ff71fcc3ff88b7032222ac34086bb10ca22a416988ad0d02031c32186470ff6128440684e70839203630584d11166194404b809902ca03cc79f925a8fe71ffc43d87f3101a21b40c68191013a026c43784e7123625044ac893583e60ee4891492b8e8e10fa437c2d3012e00b400e809902160592406c7f310f62034436c4e510c70b4c942480d901a135c268892a901b13e40c68651101a11f4431480d901a169449a486390c621b2404c5ab101121b630386510f961b548cd88b28fe721943f9886d0c360644437847d09ae4a3691192878f96218e3aa85048fe7219404b80990fe6139494347f389ca1fcc303809701320b4c0c8816510de03cc8e088630f861c4c9b5528785a604140b252858c263b2a941c2831d931c6c3e6922289ff3b2427f527d8b4621ca93dc097013608aa93cc4a708ad49be29f926d8e5e1c5a8efc2d123bd)) (q (ReplayFast.packedGroup 6 0xe2c052c0cd0192145c9af841c80cf050403880670a22403a033c15500e214447f380df1c3207e40a0838b09be3f3c022892d079e0f7480983251bf2019c3688e1502e2400480b4067811e01cc0388ffd0196019c01493130d12053c0cb90051ff60804104821b014a03648034e158a2201c40aa83811fcd37e628b9398925b0554079838b019a00ac00d8e1489bf033400d83e5083a3f0c34184df0cdd14460a0838b019a01d41cb851101ae4d549ad906507ca1bae28b841c8a271bac0e045118a22055401f807a8a2305041cb8155007e0e2c06680cb00ea01cc03380290d4e4c4c9aa935b2212431c28b80df083a0f3c1ee83e522da419419280a5029e082410091288703037c995422182e24caa0a0c075028208849aa83810282055403a82212182046c01f838b019a145c20e83cf07ca418406b93428703050403a935b044305040aa80750442144c1c09141073e450a1c0c513071614449bf815502820e0403a80710b620e2c066801b1bf2107428ccfc30a350e0628c811b01b60e2c066807500e6019c7dd91c51fa20e7c88b9189046a0e0435286a726263874496918e9fa3046c06d80cd00ea01cc0339113230e08d41c086a50d4e4c4c70e892d23153eee834839f20cd385620e8f3706cd24b60b88fba8a3301d4868839f21a9144e1c5851126fe01d403885b10a0514460a0807500e216c41c5892d0a0645fa286c4e52101140e06681350a2e140a110c92d00ea01c42d880f307160334015801b1fa214448bf841d1c2a0d9c1b4851308b217f42a482210a19144618993350a2214627e8c4e700ea01c42d88e0b05aa032c7e04519862601d403885b101964cd428c866f05aa3f026fcc3e522fd24b61c5807526fe24b261bc2db26f124b67c7839d1f511fb603a801b0052398477a450d803630da0a0c07500e205540a09010829f024c0ce8688828301d40388141204e388c2d8838b019a04d40a78503a66a3fbc18b815da36e10720a7c07500e2050428b902682830e2c0a0842f0056006c03a8071087a40841b383cf1fd6047406f80f30196139c0ae8fd1008a053c7fa816502d20b5499586d12626028c06c87ec829f11e403880751c4616c40a7866f274a01d403890290a1a43620aec38b0056006c1f28366828301c403a8feb023a140c7e88141029a3fd20a0c07100ea3fac08e80df02d24cac36886c92546140c7e880cd01f60504026902125b64094261815d20511f5e2728f1682bb01c403a8e230b620334064815f02ba19bc28684f68a0701c403a8feb01be4c9c7fa81690fae140a3f6cfc120111e7e4968487126d140e02280fa89bf00ac00d84dd09bd0c562fe845c82ab01d403885032756055418a879f20fa3f543f68fdf00e201d42d8812f203e114498893448fdb3f540388df91fca1fb47ee4fe59bf23f54038838f0fda3f92842c4e32103109422e507d862a0554839c07500e2403c808507180ea01cc815c6290aed37e627480751bf13f5603880270036184c9b48e02862b4eac28b83148fdb04bc3f644a989ce117218ac38b1faa0e7425481552756140c03a935500ea428c00584e9025e0c5424b901e862b04bc9bd807506293f8631484769faf08540524fd580ea05542549153275642640978f8f00161e7c3f648458f9218e2254c4a90f3f145c9d544a9895204641cb8391001605549d5879f21364dec3f6c15b26791e7e03a93548953055403a9355275605541c88397095204bc84d44a98a0605541c88397219e05c41f887ed00ea01cc0339111252a44fc2e38575271e461218ac4b30892114423b93110c5a0aea0aad3ab02aa0e2c015801b019a3dc420e415582aa4eac013801b26e20c521dfc76708850c5620c8503095205541c593ab077e0e5c3cf430f862a0c3a3cfc3bf00e2151c1e783f126fe01cc033908120e60f8c1ee83e502e2429c82480950f3e3efc85585c721124a5408c933c8f3f035c04a80732102032c03380290e964bec98992ff051a08ec104820121090efe03883cf07e201cc0338fd707ba3f841928fe50ab21e7c3a5941f077e130c9938fd48f17065c0ea469f83e646522e4c69f0c71145603a850f8bfa17c423b44a982aa4eac1c585c90a1e01d403885b126fe1454337802b003610641b384ab095242a22e4c38b00ea05549bf93ab0a06033420e83e307ba40ac838909d02e20fb42e4849900ea01c42d8933c8b9301c403a85b1019a107481583e52082023c1f1937f213e01d4838807320fa01c47ef80670c7a1724259908702324a520aac38b26fe140c03a807300e200ac00d81f925ee4d741b383dd0f16423442281550cde19f42e1916510b615d49c5484580ea457c86e84c310893fce38d82868f170e2c9ae80710a061e2c7ec80710056006c1b383dd20260f3c80c832500e201cc7fe83f100ce15643cf874b283e0efc261814b1fe51e2e28183f1071600ac00d935d06ce0f941ee93ab00e6019c1cb909122da431c8849065012a05c406b878b22764a5408c93768f1701cc88490c70056006c1b383dd22da019c2e39179203e090c7df81190f154d7603893ab00ea114c9ae8fd8a5ef0e2c015801b2756113c97b53ab8a064e962748fa0a74318d49208282a52b036c11a875f0fbe1a94002807aa31b0334065802b2762460694a8084a2ff46348bf839f230146361cd918ca307) (q (ReplayFast.packedGroup 6 0x15223c7c4a50f1d48ce91985caa3db18b48f651cf8c16473a9e8c1bd26334c648cd53cd8c5a11c2258c4b10c7d4ee630c93b8a79711f49d553c9837a4f1e13882809fe73fcc32d53c58d9e1cdc9e053c3837a0a1a26fc5a109bd0cd601b802306694f0629185af0b2d3d062d285a31625363e2e5824904d92e667a0865a96e32dc42d485a716e92dc65cc85ab1b1d137e2d285a316e10cd619a832909bd0a169368284a77f097411352b188fa11069588440a77b168c2d08d84a777168c2d08d90a77315f431a44458e321c6c3a3865b0bb211129d9c5a702a94eae3068e9e9e7f3cfc22353a594d229bc53585af1f6d4e6e2d086d2a733193429085a123e214fa98cc27126314e3e294938b8c52180a9bdc58115f13a2e7459222a6ef02748cc845708b20ca49b9c103007149069208638a6e31d8476c5369a6d235742468a24a6d3121c24589fca6cb10349d84ec589c60d7c7624f5985a23d6277dc4791df54d7e303860918214d7616c90cea6b7002c489490f8016243a9aac00b11c54d4616e90ce9217002c48553458c0e18344475343806600d410380d327613a7606780d11d394cf692c926682f705ec17a4ea582763a92993c47d1d7618e298bcf9324b2059297bc0f305054bae07b8282a5cb11b42fe88149d37168474d52db85823b9a964c61f05ba19da962c18101a94b0e19a93b09d771f2c3aa8ebaa317193429186190f76462a915d22b1b9942fe32685230c3a42fa960c2db268e4ae690e8dcca4fb4dac9209346a4f34ec492dc3350652483a0d9c1b3034a152274ec207006e4ec2263c61708fa3a7426350c1a1821f9a929d22d0ced487e1aa92a08883488c3e187130ece11028e0c47924a5463e19c854aa31b4c6431c50a78c96429a8c5c7c30c69405e30b90170f4946263e18638a30f1b4c34a87c324324d9431a51858a5245fa8c1cf3f088945fe31185709d173a2c3e144c78842131a8afc42d0c05450e21091431d31454e23c846ea287487c21f5141885a3cc289fc42d01e1445e03181cca227008c0e651118bca19ba86ec0290196081a7acc60f1eb143660678192a1af3a9491586bca1ab3ae411750bfa17e167a3f0c7e12445167e29185af0b3d15e62bc843ea1a31c6c14150cf9d6a466a860c7c5268d42fe3b187a4a157181c3058bfaa15305d406a50a78da61f0c9a350a38ab21e1a84fc64b0da61f0c955487f801621fa6b2c47b08fa359284ec7c30c653c7600588fe99cf182478e4ce199c216bc6734f1d8c9a168478e4441888217841414f1d8a423c7284dc64b0c2e3a7a84cd3730c71424615c8f6aa11311ec23e8be0a10f192c840c64d183526fe23e847f137d41f611992c49faf122c9614f5b8c3e3d6a0aac57d02a93ee60368fb89ccf05c47334e7f847a39fa0e4c2410391201623c8804808f011c7eb502184924baa805c4d324b53e9e30992b89f23092c7da413f81ca04fa265c4d109951e8611e87a08f3700f43cd47938c0e1e4a770c4dd24f106b60d6900a9db316847d34ed184ae3e42767c2dd0ee13b0e2698ee0851b035c1464ec18122025476892051d9e024c76193a91d821e0476c85f70bde4082839c0cb005603349d88073262e0212834c6072381419e2d5927c8ff719443fd506180a2475a321c2b50c8540a62b08696a04f125471e50258122024c75250238812094c06a50218ac215ec429501f8c1a194436750178f8a18d2809c1a303c54046251846ea01f00cc00f81cca0170a6c0f350098346079a803c5ff0aed3ffe14085e1087d3fee30082a89ce30c7c1bc46979ce21a5a7fac4091fe305fc27b4fef833a4b227f6d16d22f2164c8944feb89ba11627f2c62b0a5215c27efc62d05513f761a0833f15653c1e01e8f069fab4a2c08a4fd3832e09040ea4fd18c060cb47c5c53100711e1e30b87870ce93c1e06b87bf00f5381e0c9826d1bf3138416a8f06902b18a42b84503849207921c8c5a70a79055630c851f258218d20a7c51f0afa18d43e187910f76194c29e4141902a01d423e881d08de13a445840678ac24b92005c1410016019c0a78395072e435a0a7c0711fda0e4c7f8406780e2002c2ad806702820e2c0a78e070a05053e1c58391029e01c42ad8502829f4dfc754400b9bf2053c005815500ce145c079838b1f163eee28684b29f1746341c5860f0a053876272845c9c2b134c210843e9bf30e2c9bf800b00ce46342814c238f86256e2698421014924b633a91a124451e7e7c585048a2317ac2f2847689bf071c2a5415d89ce0f9a0a7c00b026a019a052c767087d002e9cc838b019a10741e78141014a0e541c8939b02aa046c1cb800b2306137c83580d726a102960aa80a501e64e641c580cd083a01d4237936109d222c43cf847b0902256a052c0711c561924033838b2732053c34283110149053e1c580cd02aa05040a79399083a0f3c03880df019605747e980450a221b4498980a70146082406c826d2015144603880731ffe032c0648e570226308c80e415d80e238ac324838b09be408a0a7c0711c561924033838b019204640a793990325053e18b831103220296066815c80cf05540388067014a053c08d811d2029053e052814100e23f9c1ca90c4814b019c08c807103f205041c5814f1fce3a8c1c880a5217d053e0aa8067023641cc038806702aa046c70c811903f2) (ReplayFast.packedGroup 6 0x5426325864d1b79541e16e82fcaa0b0ce40aa5503856e1902a80c01d021651a2a7fc1bd148d490e9218e148fcf1f9c96444b18c4e12c2a7ec7e90ced102e20580d4a9f7139422c54f58916285276cc27129ea5152142c1bd050a3b62a7cc4eb242548961a69224a75f03849d741f7a96207daa7ac47929ea1162a7bc4d51b111dd632684d50ee953d60799226a88f511c29f54f38c52180c7c5c52f1f1553c6242898a850f16a414347e18c2e1f82a68c8450a7d3bee26b8ad496b706f42d4860916b6107c0de861b04e20a0438b871b0e5e1f342a18efb244542de85b8ed8850f18240de86950ec24864143828101e6177ca68845c9187168446154ef88f23c5aa76c4951e2d1d8e138861f0ec553ae3168572a9d316a42d08ba4a82713aca098764908b1cbc42254e78afa2bc2766c61b1d9953962d485a116fd230e31991ab1185538e33e94d696b709c45ad53e7a7ce36c2a70cac909aa2b8a975c27125d5537e0de8a549b4f135c2688da6a9bb125c78b54db8a3e1eeaa6cc2b30c81535e3128497243553562508644a9a7135c07b8ff2a9a30ce42a154cfa45a4f1aa66c5af16a5532e2908598a7f319349fc54c9837a42dc46154c785fe53167b4828292a301d44a854a9a9521db21ebc3b907ad530e26893ee96e3137c5b853998c124e62a60c47108e6101427b54bf84ae4b4aa5ec271249552ee07b8446a973483c03181c6a343488c8d086769aa312246a854b781a21072a5ac607213552ce33e81f4a96310041e454af8856180a25ac4b5202d52b6364874a8e6711ec39954ab867611ec91a8e14a9531de43b48e14a94f01740b2524b81ee492c80554a5a522483a931c06324c60d9aa51c1a30aed52862738f48a93f136426b8be4a93b192c3268df2a9371b4c3f2867aa93310041e34d7b8a5235eaa4bc0f72015525640a949384ae078aa48c271244d523ea2c909aa47b12149f24d7b870620526b7c5ad09d24ce2602cd7b1add1cce210833b0e6638541dc8767180a48f2a46c421077211ec399c33b087e0f5c399876a9dcb186c7724b23964616ac2d18b2e9647317c2d28b229dcb3b9470a4f41867638525f7cbef0b56168c5bf4bef9aea16945b54b1d9e822fbc58e476d88421db2a45cb690b022e8aa44c64f0c9a3702a43c33b1ad135bea4384d909a235baa43cd7109aa367a4adc95b28b147b630891ec898f0ee426354578c9a515a755ceab0e360a042ed85d51d3d5166a2c85a30b4a2db25c9cb930b4616945b74b939b1216ac5c9548595b6160455a547fa8fe280aa41c47d090212144fd45798bc217542bc548180be0592055c4e7004602ac1b092d8a8ff11fc2418d5ea8fb36c42438d52943b36c42458a1ca8f7320c23d8c508b931724221547984e2186c14a547789ae134c6e14a2b94563452a3ac619182d51ce6e184211b5d42268448be1181e11ec5fd5089a8e642242438bd8a8e72f742408bf69457121c67c4a1b98ca12046264a039456280c23d8a1aa287134c8a154718c2e186c30c8c8e980b306c2758c04a8df139408291a302c94266303909897df16ac5f7546d89b213445f3546b8186064aa34c099012e0592913c60d244d519e327864d18ed3aae3e68eaaa6cb13642688c56a5b34d941f34201848e08028d3c4d516dd1dd63e98775234d4af61ae92d88e8b1d1495e5465a8ca168c2d28b78a8cb2e9c2d58d9aa8c7122c2439461a4622812a2fc60d09b2426aa2ec48b090e48c4500545ba8b6168c2d28b76a8b72e942d58d98a8b32e242d58d7ea5ef107c2f092f6a86f1094a1b44b58b024d1c85387c1233e12d49f852fda5920b7497e52f7a5ee1172a2bc64b0c9e3742a2ac61b27554fbe32793eea8a714a42a55451837a150aa27c3290795324630b861b1921513630c8ea6a8974d1ca24d1ad0f86177c98a54478baa42daa22c4d909a235faa21c479288303cc78b543f8b520552a1ec5a9173150ee24b868ea87306f45255437892e115aa1ac2490b9536066c084d509a2362a6c0cdc309b23602a19cc791a4a0b746e94b99837a2e62a18c62b0a62180a6e2c1bd14a52ffe5f484d517fd360e6e284d109b2360aa17cc7d09a231caa16c6071d3d37166c684d51b8950aea158d0909aa347aa15c4d109b2341aa14c583153d509e0de8a489d4f181c7535425a426488aa11c3391f5550868d58632a83b01841b450178b02405c9e0541b8c2e18646cb53d9a7b23b627e8c6291fa12d462d08b50a4df49bc143541785ba4d4427d941585fe1fa43b85413a33e1dc2a08cddb09b2364aa07c06300be11725ccc60d173149fe2d793c124fe3edaa06cda709aa35e2a05c5a30b4235caa04c3f70791501e30686d2a80706f456c469d8d3a18d2a00c5bf03093eae2d08fab25694ffe12e8300a7fb16a4369492b92561e5a9fdc1bd148135f626984db1af94fe68f892b4a7d31c6c9f453f789a6136c6c153f580c60daa9f9c61927554fc62d7861d0ce94fbe21091ce9d9b09c43dd8ecca7db0d0479c53e98baa0a026bdc4d309b6135c6bd53e789a6135c6e253e581ee11025a8c5a516a14f8e2fa85ff0ae1111e92584468ddb1bb43a853df8aea14c435f53dd8c9a182c2cb87a50e6e48643b186cf086a0a0a9acc5a9037a147c30c93588c4309c431085e2a7b716842d28b1aa7b349b414353d58c560aa29e9c51d036e)))) (q (q (ReplayFast.packedGroup 6 0x172c83992d1280107f67a380970c22088c11285cb03fa02126ddd01d2129346e68d8ccf1b762fec6d3c1f32455347e30b8ed50f82467c33b82d7055a347c6d3512fa32e10fa697c62908e534ae4338d2f06ba03049ab81c31a5644ba8b7c62b1a96180a897c41d01a60fe42ba8fe503c53546a9a8d509a5f219c06086290a5201740568367064e15c4695c5bd08390306060820910cd348e16d8c20925f488c6d387c31a561d9c4978d2f290924be497867309d645f489785931a45369e30b92230f861f043b3919f0cee30e4697ce151549347e30b92230f82467ca8d4c458d7a296a621c03f00f91a7615c869d229d240e6a98d6b1ad235845f184d70c9a16949f98d6c8b9b432c48589030b9a174c6218dbf0842374a621d4570c723a7c3e185a50ece36f470a8dd0985f2ff470a8c088ee72a24a028a728d3b1a74a9a8da7188a34bc65288ad1a751a7634e892f0ce61dca497cc2f18851a76515869d21111dce3b9892e8b934de42e48d131a3e13ac56b469d8c2e4d1c3e1871322d60b6c96086bd04161a728b5d47d22372b5c2438ca89e3b473c2d28b069b4f346c16d8cce9a3f36942d78da29a2718e43e187670f2624b46898ad71c2a347c16d8cd29a2713ac88d8cc705b6344a481d4571216240c6f9916b1b7d240e303863912061f0a485cda727cd240e3b3843f0da616946de48e395d6385456f48bf9e3a4d6c9a2800b11c622fc48489031216135c866c2db219945ae2d291ce86030c045708af715da085ca6140c18182219a89ed13d14a5458e316915ea27b16045275139a9162ea23e7c7cf125944de30394711d3d352e13d8d4aa25701cc065947490cf01744334c3796ce2e5423d8b808f9f1f3c61b8b44974318b4a60847301a20e225a2cb3f0b5e2d0233acb450cea1f3c27e8ba50b5e2e823e7d4cd16a919d63c38b770cea1f3c5ca4b45968a2e5c5d48ba328ca1944aa0944ca24f181c8c5511f933a280a871cb9509d62e2a060c0c11e8e0fdc95e50c987fa107283ec367064e3cc26a5c27d007106ce1fd841c818306cc11180ad05aa18440608d4b2462406ea96841c95130b741708a889cf3002c41d421f84ae0792060c61105aa06cc1118d4b043e070c0568f1b0181352e341851b0b96494404240c180ba0d9c19380c1096610741fd846e90c7218c4fb848b1a95218e242847d13f51c0e30b91a08183046402e8367064e482c0db833920c2107406980d107d20ff41fd81e505ea3cc492c82b901821c0c86588631cf219cc8a7913521fa403488f819d01b631ea73cd13d22de438c8bc910b22ce406c04a816d0e1d218e883916b224e45dc89c907d22c51c0e8929169226e4584882907d22e9030615c84791cf2552492387032a66218c0608095219219cc87e900d252a42f2864d0e32256442c8a8828b21911c0e883916b224e45dc2aa82430e0555268bc916d22ca44a489d907d221119ee20484f7019e170233ac6750cf6187467782db1a6d24b630b892ca52b01b494a536f8a5a15220d9c2d520c218449b781b30a36550e16081f88367550c27282d50c2206cc9c38e0aaa8f1364282547f82f2064a0d9c0ad05aa089c0d995449aa332941708c449473122451c4a03a8fe280c6a88daeaa8b385c1034d2b9a5a16bc695536fa462550a670c5a31a1113f69a3878726f21f2c16d875526de338426c84fcaa8701740568ca386ce14ac2a44c438f0e4de462182e11945310e62185af1881328e65185af194130be9a393790f820b6c16e919f185e4fc46164ce199c2338a9b7d36f1981550626b84d91af152362d1948caa7f06cc103553d9cda11baa9dc2b922e5258649d897308fa2582a9cc62d085a09f4301551b8cee546c33a553394f613ac53e552f89ca466401c810308b151f6240847d195930ee6028c3b1a5d491e5859485232e385457651978ede1d1c38d87cb232e29ba7f1d2231fc65212865d247219651f2a90cff50f7152a6a548cceaa374b2416d8c2909d6309aa54ccc3067632caa3dcce519b613aca54540d97f6435c667518d99ee435c60e4c238c72546c611918c98db51ec63652ab88fa3092515ca2b1a02346c23d8d2e945728ac240847d19f9491e6b68dbf08f6379a865c48108fa35823b9d2ab281a1dca61dd52f2a4124bea9992ab0f861d9c70a8c3b125e326a693cd3f1a72340c68e8d271846491a80ed01d219554de16c89e4a03b046c80e4c3999320b8461c553585ba0b6c6185533987224bc64c5531999e336c6618ce5295632caa97cd2509d634ba63ccc7918c231b462894ab19055036a0687c305b61d9c6128e15184d03ae07480eb0c0554b60688192aa57139409a8458aa5305dc17a552782ca3e4ca92c12902c90cde2158336a4571af416d922a992f325464d8c9729563262619d3c71865548e48b9346a99f533c96455219a22349468d94ab1a01547e16d8fb6aa3b2f4c5e58bd1179a2f3c27594aaa8eb032417a82a2a67318d49a39474a183430499c518da31a2ff2a8dd18d1811503616e8772a7ef4fdca0655198c2e18247d58439214d49be0de926e933b54642408485133954665ae848d133d545ea8b8481090a2802a8bcd4f091a28625adc61b16b5545620f87baaa2718a42b952af8a424abaa25c1bd28955446005886aaa1f07b41da859caa1b0b0415445978a42165aa85c24b05ed) (q (ReplayFast.packedGroup 6 0x3062bc814302a202bc6958c050cce0304a5b85cd0a9a483c6e7852d24b252040e345cd8672482c99e8fe286030544057830107ce0ce42e68b8c8603050c0a880af066a4b6419c8300970f18e43e0919f0f861d9c3e78d2716722e1ca45951e9a4f38542758b7a8d731ae459d4cdd955a2aac80b8a9e825f1644042812f0abd30be0b291d9274645c2611d3a302c9306e3dc951a8603349c6178c1b0d7a0c045c6cb831c2a2e3260dccdd1c2a3342497cb310d7a2c3a45fc0c504d91e561e3852b1e8515e6497909f0f2a240c3ca8143125e05440578c1b07ce474419c8dbf0d0e3b5c0db85cd1216308c2bc8b828f2b050c4978151015e306c1368249018a3e341f38361069e22fc3ca825d1daa1f3439f82fd2a0e0b6c7438a709daf152427b850e9837437c60d9223186718645824c1b8286437c1da892f1f1a1f0c38987a3218606dc8d28df318361af43dc8c3298372f2460b8c1b1642148c0f98ed6a1bf050c3ca892f1f1a097476a87cd0e7e430c8d28df32a0e0bf416d87b914e1430e1ee854ca17f0b645db509fa5424d5c2948361038e068c7a3c5c72a253116622913c9d3b184470547958f2a24be0a18e1a920744e4481858116091e560a193551b7e3e343438151015e02ac3ca83e7069e171c1369271018a092449785292a2524be19c8d270c2e4d544978e879a961ee26dfc0d304d91e1e0f982c88ceb181c86587811b7e1e1a0a8c66509c2139c0a88d2a89fb4a84931935682b7015c8eb40c1a34219d485580c105b637c427e867302b537c6a2d8ccf29524fbc66d4781a90a11f42408ab88e0f3b54a4287c30f821d9c8cf8e15259229ea343c0cf04d905460a184e109ce386a0a1c1910d0a0b4c17d80af0c220544272866f0e0e08241358dd3253e08ac0e281c3010a4ea410387812686475c1da92051d3a0fdc97c82310d0e49642c884c50d2613dc1f98ec12666050c93b47078d0a184416984e50cde06340c1808d09e21c1c2c881d1010a23861fb8795866a4ec20e8c1d1257e08342c7470784d24a64470808482a31a1416980af0c221e540a8866f0e0e09ac94f822b010a3a749a1818d262d1c1e0c6818309661c1c05b86490b2213c488f820d0b1e1cce0d282048e0f17bc2fc82692532021490293eb080211b20a8c79505a602bc273815104d6070c145d54504550546273868502a234aa0adc7330f0d05460c68795016e05440ad84e7099e0c4c18594570e0e0bec1454707a23e280ca41870722350a2e9d384b305160a246f84df38bfe069ca5c4df1a1be4494847947d22990a2e9cb901521be4414892908f229a431408d828a8e0f181c0db825d2a2e2fbc0f987069bbf373ca5b92589b9f00cc7434dc380c6483a3cac68505a602bc3088dd30f2a19bc0c684b3011a1924278855f223e085410885910b1e09a41014b45865200e23cac18d09ce12cc2a48f1b0be247345a247879726429a399c78709d6516485340c1a1561ccc5c9909f1bc633945ca80c1181d1ccea2b90ab1be2516c3ca81fd1b9e1cca060d4731b16377c6e181f304e603026dfc47d17de429a5b3cdbf16ce379a399cbfb17e2301c3998be09be34de4275948e9b9f336ca198dce9ba709ac1174c5788fa277a5c5cc570b4631da5b3cdf31ada3674a468dd281830ee485f40af81821a1430882d3015e1394337906103f20c1c342861105a613943378823010907f6a2d879509d654c43d385d50c3a430c6f840af818202bc0fe84e70a9a01746514b4599da11b23cacb7717162e048718b668d732d1459c84eb2181151e5c9909a83fb1a1416990610c2219bc2fb81f90a963d1c9d7412f83a21ae2057c0c105a6184405784e10a3604bc8bb40af80b6030434280af025e139c1b38037198a071a097c68503fa219a057d3ad01821a1416990610c224a84057816302a619bc2fc85ef03f2163c09784b31f2600d43ca8472825f17bc2fc84ef02320abc09790090ab6163414594c108e205fc26240af81821a14830854709ce02bc662c26b1a551f1e38987670f8e1af46178bfd17c60cec5f947c799a2337465a87c71989357e6d78d8b181e357c6e18ce50676490c35e4547a75a016c34282d30c2219bc0fc858f0a8e071c0569409275f0c1c04245478a8e0bec0d1858d04765334277818d060e0af42628289275d533601b803324b24a2406894c3a7620212057c05b015d50ce13990c29907301c5c58cdb1b4e373a50dca1b090e425263ccc3b180a50cc16e8c8309d631e25b3d4ab16cd1c5638a8280a9172e242d78b86a1571834855547d847a4ebaa3acfdf1e02513612a81e4a75f0b149d753e784b2170245fc8bf2a214af62028388a52b0ab415c517d81fe03c289ecca10b023252790c14701e103068be805b227a03040e3852d241d346e68d8b8099ef187c7904c9399ee0b6464951a1a196468233aca2b28ae301461d8617044a19d475392518b562a828d0c90b28ae519484c8b0a984b0b6c17f476d85ba19cc6138c250eda30a280bc5a5202d44f6060861105aa44f428d91778bee483a89ec0ad22ee44f406092a1232f39048c5c5f10bfa06cc23b517d818215328bbc0c1241d45c68a691710ce645d289ec0c1219314ac90750959892313423e8c50a03b44f45214d2ba192172a112caa709d62a92060c0970c2203049ab8d2b09c21a0c4338223044a) (ReplayFast.packedGroup 6 0xa410480af0f9e06dc0e287250a8e0b9425a920f19da462a25ac1191e3612d417886b905ba50123e7c02905aa02bc3e3d36f01551ae682f8f07201905460a890c90d711d16a5b84f68e4b432c3e387c3244618e4a0d8619248e521ca4246b98286054415c920f0ceb13842fe81351741166e0bd87b88a8f28aca8e8ed50f861c4c35e8c9d193613ac64b44fd845a08bc2a582670a5a081a195c62d295d05460a182b909c20544011832b096b06cc83e415180520b54057836700420714055c22d045e099c1034029896a4a842cd935700c602ac0a881430c22373c0e38df3005200bc23c84fd0a8d166e25a92a126ae14a4055814300c606dc93181c703461064865859b1a362b0423d8af48b37422451590cb2a26185c8b585ad09e30b6c92986bc896b12d420c859b1616050c278859b896a10640a180ab0b36184425a815108f219d40ac8f16843307cc10c469da68e19ee16d8eb48ceb146c27e85f91ea5166e2cd80ab08f2483c78d85f10a5639048e6846c8b37498c25a80ab028602bc2cd818f0582152429682050cea52142428481130519d687a9065042244a22cdc18f133912d6055847902a212d42cd90cb06ba19d422f8de71ada041451c459b896a02ac23c81510cf6050c0a880ab096a166c5608af508f62b7a2cdc4790b3619ee1ae8e3c896b02ac25a90cb161619d6a318af68b3728ac3c093470f9a1cfc612916a896b050c055847902a2166c71e84b48b37166c0a186b88b37050c0558151096a0d8c1a884790cea02642cd85fd0be214b422c952f020a201233ac47928de54b41c491f508dd166e6ef854889fb17e422c815b274607e225aca2b180a19d433d8a52815702ac20c84b526ae4a8403185290c2202ac9318dcf038e37cc014802f034613f43308547884a3f4227ec51b0bde4b44a008572896b02ac20c84b50b9a51945858ad314de13f426a8aec89fb4fcc58244b5828612d4278d45b14a613c454d82db15a22c0c5838aeb077249fa278c64b1a762f5c69b8ca51a2234940f9860d0b5e0ee426a859a896b050c0558683096a3b543e6873f09fa33745508aa507722ab225aced50f9a1cfc2788c250c0e2d0459c8b35167e12d459944f18c0e2d1c5a98b4d16aa2d2425ac5a3096907462c881d109e113f63e782db0e061c9417e433584160bf2055c0ab066a4a8427e9357036e0d7458594650c0e360c7558a6e866b13f40a880af0d3a0cd42a38b0a8d3b13f40558b0b06ba151ea3285468b9b19443268cf48a8f181ca2b8d8318663a7a27ec0ab0286151c950935706720d740db864b09fa2abc6418d8111c61a743a285cc91c7516c58f8ba516ee2d0c80f83b91bf913f632586071daa185c3e1871309fa238c53d86bd163a299453184d11d3d29ee303890b1d3e24be4818cd309aa32ea485c5ab0b4a3302481c4d109b232e2471ced50f82467c3e1871311c60b6c35e9245163213ac58b48e396822cd45868b3b0b46517a27eced50f86181c325942b09fa4944369454781560544057854706ba0cd61f3833525b1151e0a1854714a62abc33dcd810cf62a6a3a2c67b09b22b4233dca6d0c1a09cc33d469d99e633946618cdb07721a722a3c1431daa1f3439f87c1233e1f0c39387130e8a151c3e782db05fa4e9435e88e1841637323e7c60715322a5c5458a910b4a12d235cc6671c3634aa2a3c607203a1f3c35c82db0e06522c27591a70a8d1d16303942b1482494484d469d978e330c30685ab09b21d1227ec7c30e2624ba0fec62922bd02ae0558b0b015652740a181fd25424d5c19c81b709fa2d0c5ab8b1f0b930b6c139871483fb07f4055949d028605440578a530d3a15341f381b7076a172234ed49d21560ce457a8aaf15be135c78e85e10cf517268558d1b0b92173426b869d178e30548668c188d3b2c1c2d287d30d2a1c2c90c93c10d7a33ba33dca9b160e0b6c8ed45cd99ca303c6d38de28b9334ec5eb8d37194a1694139861d0a4616bc9ee44fd9a3651dc78e8421190634920fec0ab161602aca4e814309fa17242a681b70af242ac61d8df11906357c16d81fc8b9302ac19c949d28b642ac2bc86950ed2238a2bcc5791b5e13646bb457989ae136c6c5450fa0a643bc10690ea8603435c5364225a28e4564339915c82fb55046d884db1b19030604e8b4481570544057861101564d6c06092a126ae13f419c8361036e373c6f988e124c205f4180841f04490c060e3802f1b9e3f42112c90b225e2b820bec661010a19249449526818302ac48186390f861f3438987670e7e0c0448191a08157050c05592a126ae14a427e83611be6071c0d195130b5a0ce43148d1e8157185c060840d23ea0544057857911c2185c06083e70672050c76a817d081a474405587c1233e143c2a48dcf1be6071c0d185c90b5a4f9c4968c1b04491726a428ed50f861d9c2e586670b923cc4316841f055a110c94492668b933b543e18767290a385439382f1185e04ec548878314f505f630b80c10af223840a880af081a0f9c19c81430b9a1a7425985c909ee05f433d95250cce172a34ed14520d6085410690f70e6644ca2e4c14302a202bc2bc88e10c2e03041f383390b9a4744055869d1e624504316841f0bfa180468985490b5a071c2e581a30cce0ab416b928924ce172234ec2f10d39173676a87c30ece1f3c5c38d271699))) (q (ReplayFast.packedGroup 6 0x18b4462887f0016185449388a304e221ac498908509c603cc22b8479250524c6462892726c521ae49386250bca21ac015801b120f00a41b4486b8672002c839835d09c6241c0aa85a91d9621aa493c0cd0192240624a8900910347c41c8487f90920334064887f0932240243fc8790fea122c834887f092a38147d0888109d2136490948c5819a0324462890189ee3e82462c6290c5a1894462896911ff223c49b80270036243c251881d021603dc45a89730196032403a807311ae0be49b582e10e2241ec849919f0ac23eda462c829109211e4316800b118a228c45384a309ae4f943fc48c58c2a11e442492230f86002c31293450c5209c449888c50c9e240425188ff00521084a6d890692031f0c3b389011276525c40f490189a253e2462c61508f2488c3e187130016249c48084a3101e03dc9b588c4926311e491187c30e26002c498890909464bac40d4c2f8bfe17c41544c238e26194413985e30da6133c97b4c1b970e06dc0f6822698331a1413585ca982b18ac0a18bff8bfe0ab25d2c35725412e860d88206971b15b410f40e7832e039c7e9416b82d639fa0aec0ad02b9165e2d08596970f1684a654b778b424ad2023c0d9008d2d9e306935e968f481404247b3848a1eca0a7c609029d0a4604a829080f71bcc355807b000e075a5a2c09124e52cfe20c83c6967718249fe4b338c163cfa53dc4d50d2928e67b5866e943712ac7f549c39d6a18d24adc24d1f65238ea628c24900b128c09c47e3a11e405408d90c48ee313ac3b847cf80ae022a3e3c097013a0f9a3cacd4b22c51e0679094c08edb18047804707870e16f440a46b984ae172a33ac5f30bea03c22e2d46d17fd166e2958351241d1516651854c89fb134c9f7417b8bfe17c4153415b85b6270a0a8c7c312b62fba0a1c62b0aed02be50d8c6c805300a416a8143015e05440ad835d0b3613f417281f905aa0d7427e81c3038a057404e84e50c22483c70585fd0a5608ac22e90dd26e5056e0a8815b25420d4401482d5015e18440bd8143203648c40a8415b82a200a416a8143015e18440ad84fd038a166c2a2851b031e022c0fc459b89ca0b04082813508bd151673c8029015e0b540ad84fd0386050c0a8828b038a13948cc845d0206432401c415b82a200a416a80af0c220d440ad817b8a364a941e5808482b70544272802905aa050c057815b02f6009c064912b24b2308a0bdc14300520b540a8828b015e13941a884e106c6466401c810302ca151470b817b03ca0a8a2a2d52b0581056e0a1802905aa054414582b91cf2056a145c4e528d20414a35415b805202bc16a84e102b607e414584e50c2200a416a835106c602bc2708039020605940ba814304ce48c470344e18a5a070c2a44301a75212d42b9415180520b54057815126ae14a40e18301045612d49d49512896b16fc103430182a24a84180834f09ce4d5c0148143015e184417284e1096a0b040fc854489c3139c16a8e0b254a021225ad35705ca0b5404e84e126ae070c0e282d50572308c31592ef0072352c0c080ef1d724b448f64301805205449ab81c52542050c3088f1b06020b5404582c103f2146c2598367064e34ba180c151254200a49ab81c506ce0c9c78d81c305aa050c0578301031e551411582e5096a13860fc8e9c8603054429492a100524d5c0e28367064e070c16a80af09c20a2c81593970b8e3f920a8c02905aa050c057861102a20b0418087c7038a022c0fc851b03860b542cd854589ce0b5474e430182860544160802905aa02bc30885450f8e07140e1808b03f2146c337952d0602166e11590d9040d15e60ba9258860300a416a8611038a022c0fc851b041202bc10d91a50b8a1e5425983011406545c3c08fec8a8b050c0a884e120350c068929169220a418c80a9175047606742c987e282a3151420c80af0052151438381c305aa15e4115820701a6201401480af05aa15e41158151121e151438381c3040e034c067809b03da07140db84e706720d3c720803901fe059409d918d281a13dc8a9830128f515e6014854509ce0b54308876d0a8a02bc0a1859b00511516057802905aa063c2a2822f04560694aa2454582a200a416a8209028602bc13387cf0cea153417291a5031e483c2ff81190a8a3f7c2bc86b916cd19d63e78151023200a41048143015e133c27088e305ca2d9c90786b90a5617fc0e1867528e9238e2a687cf82a200a416a86110f9e0b9448781c32416071406085e70a3615e40a18f1b023208240578b67036641f435cc2b905e231e435c4725992634fa383c2d50f8d05460a8802905aa02bc3e781c30e4a08ac10380d30e0e20160ae92c3241d1c1e0a887cf0052070c05782d50e4a08ac10382e504a243748e3809b083207140db84e7023208240a18339069e390401c80ff085a059425a82a302761ae438390651e0e4062392c15109ce00a416a86110e4a1db690785f71c151c960578143005205442cdc7cf0c2207141a791a505ca099c27382d50b3607e470547078f0251c491187c30e2631143bb92470e0e0b6c3b6459b8572308c2a2859b013201d46a5459b8a8a180425a4547879202120a8c18f02a2483c29591968a8b0ae42cd8c2282a302bc014815105aa1f1c0e186110a8a3d0caa2822b05ca179c70544b5857218b409a847282a305440a184e1099e) (q (ReplayFast.packedGroup 6 0xb0c23c80f30bca17ac0a78dfb08e60dfc7924f398f224c542ef85409d6f169c672414f829e04c480a811907b6183c7188eb71eae00fc06f80db1e713c96334866b28d2405a161c3db029e11e4302860f1fc6184c8448dfb0bca17ac2388473080a3c941614f3980fa1a949498fb702263e24144830705713c9675b85e508f217ac309860f08e211cc2028dfb0bda198c79c8c79202e172c6fa82571f120ab4792828f015d405e2f285ed0c1e3e44189932d252940567f1814f07b611e42f485e50cc6183c30985eb0716002c8448dfb08e611c420282c3026238c41cd8f9b1e7247447a185cb265a15ca7f2c0df02250b0e23c80f30cd604e483082e523ae3b9c00e80571ec210f486a82c29fc7063c0a74fd18c3647249e344c9a8722bba23fc5df05010b0e1618613148d0b0e3088613280509fe1d28472829f053c1ed82c3090a122c13f861315ad0b0e13f847f0c26183c56f427f8c1e064480a414f829e183c4c9414f87b611e4308861304fe26d44dd843d086210ec24089b113823f8c30b84e9136e3f444de934726f2053c3e18777135e0b0c264427f84fe184c4c3427f890210f47f283db04fe281430b8fab140109fe7f283db083610c421e847904fe3f44513501585823dca7f2c3db08f218443098a15087a120423e89fd144a28cc7f184e926f2278c16d819113dd3f8e2f285eb1fc611b2755c5a91d5509fe28f86190c6a053c3e1827f0f2215027f1c3a11f353ede0b783809bb3147c8ff4d658b424fe24e1c61b138531e66fd86050bca17ac63c80d4986f183c30990890c2230dc0de8db51aca376279cc6690c22184c00e8031012e031c1b592d9083920c602b8830981f1844309883088ff183c23f80f7181d36ae3088dab0836121423e8a270afa28926d5c6110c26106c50b857d29ea36a250bcdab0916285a783c60f05763d82513c47d090a289a6fdc5e50bd605e423846058bca17ac86943db88f20f6c21e8f3887b711e43088f3907b6120423e84850c0a260c4c6857d1fa2263a302c5e50bd61814239475da9ce2bba302c611031e2ae4577838329cd0f6e23c8f3908761844307860514da2bf407b89931fc62c0c2bf851f1582060420883db082e2b442d3875d07420ea46fd8e1f0d9e3c1c39794508ebb17947db43db8c1e216c3088afd10ba29b4335866301aa105c56885a707b61d743b08543036e06f45298eb90b96094c1134fe38c1e11e479c8a6d01ee264c7e88ac108f6063c57a4fd18bca0e0c7dbc5eb08e53d0e2df93529e7f16fc2e54f398c22179430786130bd62b6456f85830afa2ad42768ada9e3b0e1c2374ef388ee11c424a92de9dcb09cc0f982ce9daf4424863828f229d3b3616c919505fa07b49df4ecb8ca2470a75ac61305aa48a2757c0f326d611e49204eab837a339274fcf39213932ae0108caa9b5f36bc78b4e9d870615c2743c1b7235939fe271835d08ad1e563ca803892b710244ad4e3d8cc2089c09743098c7a0c2270dc1a31cf9381e30b85a9289537f62128df18c5a11ca336c66d0455326e2728c9a9bcf530c19480849bc710947794ddf88fa3b926d8cf3709ba124c6d7c06108ad369e1708279059134e68a4855921f9328612081d8988334e465082e1188136661f990289b1b010c19083d3260e360e06b807e9abf094c1034d3f867a0e4269dcafd1b8a29b2406c80d01a90a7e0f481e5053e492269bc32507d60dda695c03d00f9349e00f8d26859709e41654d27806a0da2692c23304c9347e02a920f0399346e0d5824f03c5014e029810a9a27155497386f70df6161267ace8f06ee33be00880170f610a66035806d0531339667285d1288d3396a24863499bb036c83f807e99a718347664ca5870618a429492a126ae0d6c9a4857699471894a6a4b958a5e0e142bb49a18c0217d4238499f9946268423e899e93532e045ca847f1351328e245848516f5326e8cc8456983714843978737183614fa64bc0630181324e9dd8deb1907169c6cc4c799cda0fe42364c6d82ee4a5a622c09b012e08a44134c3b82e20e024b4c3f125d103f636886c901f9258604d824f01a924c61f5832506e9243e18683030cdd23fe0b88116918b231439d48b5a20a0a3c8a648a581b601fa40cc54b1031227e26c85a72859185626b92b088cf24c415640cd8c4a21242338615091611f4066889f11ce20069188800913f21242338615091611f423c862d1f4213a444f88a511630b74a0a48a5914e48c43fc489f92c248c440f47e9a45a4daa30ac0cd113e25cc45284e90c5a22d446b8ecf0fd23092233c0cd0c2a227c47f88b10196032445284670c5a22d44b982f705ba0ae48a648ff8c2a13a431288a58c5a18a47d0890f12d2125447f489f8c4a23d230ac0cd0c2a227c9878800913f033430a889f09d201d480893548c2b2124005861509ae136461d862d114a229c70288a29877227c424861509ae002c27493511f42244c24a893a8c2b1854946884891771364369489f819a18b461d889f11f21f8417088ba987718b430a92230f82467c61d8c4511720b6c44d4c459d9e0b6446e4c3b9d6a488a43fc87f220930ce2728eae92630b5c3f048c58e4e2312480d3b31031231613982ca90ff1584851486b89ca4852066c8c510d6189406680c91202243a435c8c50c520334064800b10d62404484486b8be6) (ReplayFast.packedGroup 6 0x38dc7c1829d1e3d21663079090909f183c1608e809097053c74042c38586007c8eb83bd8bca17ac1de47b78f6e15542ac8fac8f6f3c9c2a98f18858709ac13380871c6218448078e0d003e0b0c01a86130f6e0dac8d78e1e8f6f009c016841125891b7e09a81271c56053c70142c3a40e2412043c26b109e0b0c36f838b0bd217942f6866b0b8e15c44258f9b1f1e0e4c1cb8f951c3e021c83087b70551212e2f482c30bca171c2b8826b109e1b7c1c586110cd6184c9bf836507ca1edc423809b0bca17b42f582ad1c123cc2423c6110cd6184c116885527e91ede8e391a504591b7e30782b910c23d947b0839724c23862161c84f071617a42f2860f04ce09ac2e382c305723d8460791d1004224d2161c911004a213c1c582670f0a21641338911004a1e142e38847109e0e2c2f485e50cd609ac1618e1f120a303c8e880630ae608b44258dfa8587099c48880250f0a24441cf81670512213c1c5826704d61edc16186df02292446427838b0cd6099c7cd8c0f107e008403182070459213e307826b109e0e6c1ce8fbd122204d41604911909e23f61ce8f72909f0e2c2f485e50bda19ac135884f1c6221842e382e520c2211c2b8822d1f52471c1c68fbd010e0aa2427c60f04d60e3c42782b91eca211c70c484f87320e3c1c585e90bca17b4335884f1c463e942e3877505ca41842b882a9238e08b2427c02504ce09ac42385c70f0a23f442789058c1e0b0470c48fd9c6a184410e82231c26383429d88931c4e164c57d489387be0f12430c60f05723dca42cc167107e4184133826b1c3e3e6c1cf8f950f6e0b0c36f811507020a2474481291e0d215601b802324010b0e06186110bd2179430786131d623aa42e391d106ca303c2b98419004212cc16181e28f6f183c309811905823dac28b84b28dbf1b5c37786d10dbe0e2c104839f0f6e215410e8223107e3cd47788f95008206642e3846503823e7c7cb857f0f6605dc7bd47b78da24c4c06b87b690ab18442f485e50cd6183c3098e591cc647441b28c0f0b8e15cc20c80630966212c116484f86720e2c427818919d9213e068866907ce0cbc9d8484b9a36471c04d82c38bca17b41618135054d211e133838b23ae00743c28dfb0266023241fc05d181d16de11f85b682b7056c4e2483d8b561b4a41ccbb1165206f463e482f85b60b746144775826e15aa2c5c1e50559160616e8d228a1f296c9fd8aa88397189ca6c4087826e0232012c025010e072c2878581108e193c317885910aa20e49ab81b710c220b430b883505b648ac35e8711233e00a40c78677082e232c2c5884a8e17168c3ba4581a3be072c287801d005e071c9ab88548a1f009442c88470b0220f420b883f0772168c04388930c9e181c3e9870b278221820e7c3a1241d072e47e88270396021c4238025109e160c44988fd10e6193c00e809b005e20b40de81cf107221642878ff71069143e1578b99105d072e4168025109e026c42c80c511fa0bec136802f003a072c4138583107a211c04e8097037a143c1dc8417107d224e4498417031e232a439c5a10b5221ca47ec01d005e073447b444189ae110244bd19b243a4652449c4d509a223f420c89049013138c1ae87c68fe313742538f22810f009430380c31126064c8ef868505a6021c40488cb0ff61fc444487f7110e122c34d84eb112d202601684e7101254023f8c893010e1fc4465c8cb1236134448c48cb89aa13644a048098c26027404b801d082e19bc04588ca810f030c449819305a6477c04e8097005a2024273950128d24a1404388cb810a02240e847f18186224c0c991df005e00740e388270ff60b4c34280250fe2232c425c607124220d23f8c6110a9217dc33784e51096211c3f88835108609cc92548f7812e026c6ff48d5894e3faa449c893004a106c41e8583109d224e01288758c5e203620d8028901320248338a448c8b0b0415340258c8a25340618025101a064c8ef88d50c8a224c322880d10ea1694306895f09a2193c4bb84eb0a012356322896e8fff0d5c8134025a4621914406802512de257c4bb89390c16253427584210ffe46d449147ff9272108427584e70f8e1ffc1d0847b12211ffe26b87c706724bca322c025006200b400e802f0c8a52cc8f94645901a030c3ff86230326129490d86450cca199c09394688fff464c3ff88d491b708441069076901b19fc406887503221064491896f11b607cc4a683b911b623dc06280c3013a026c4bb82f505b644b2406c419124625bc8ef897711ee168c4a684d511b60b6c406493583c615ca471c03d0b0e360c37d86ae901b224c328860d012e026c765892104ba06dc114473d8236422a390c27311c5009642e8935004a189c7a682b3018619fc0c94025926a20bc41c80250186031c062880d105a09c4430861f151220d417f8f250e7a16b43908575241a155442a4935a32624d27e4cfcb1ff23f241058fcc9ff308341088ff8a00f17d48035003a06614ec81f4ff783e643a27f1c5c70ae93f2e7e58ff7042a400a18ac4e306ba0c5478a479996ee3eac3cc85d521a13e26a108b769b835114a7b8dc09e4b0b6ca7e8c248c0b0d045bb43dba73a0a321bfd1ab0a810b0e0bb85e90bca41c41bf80d5070e0b0c288437f8bd2179412a82590ae50b0e6fa8570829f0b0c1ed814f1ee50b0e23c8604829f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2186008903706fa153c8e347bf8512078a3dec075004a03547c3823104aa092c81b9035207206743de81d701b61bdc37f8df70b261efc82146ed804a1bb481e8861120a40da376c237048a1bb2430c233047e1bb681c904b07fa4cb22c2c74f23ee045202bc6ed2082015c824802500e20284930903f063e40ec1e191e10042218448d821f0b0a412a48dc1e12a79218681d91e10042412493083c3200604c402b8d1b2042079ca29891a8ddb40ec09881db8752023202bd0352092076c82586ed016e023490390330716015c8018d1283b740d482485c72072218482081db0dda023405b83a52006153448d48618dda4124050904524c240fc18f83930ab208d405b9033032e31d23c5c38b073a0e24193903e83b7101c038809b255a094c81e80d5048205d48179031051e1ed436b82f30f16076a3dec0250ab215548208b272095076e4309032801b05bc035828f001a4bfc966933b0026076a006c00d001e1ef24bbc2310492092c81a903d033a0a3c4b7c1db25161ed24b3d04b07e60fbc820895fa40a410a4a7c2330416098a4a6c37b072e41224a0ce25207524e600a801726564a2c0eb47518e9e1d448fb82f32656004c0eb423d812608f497f4935865a3e02490c5592091246e81b9033207208a41058a4c92230c4c81d46ed826240ea2c2c553207e400c1c78f790dda16120fdc23f03f5241668d88a9853a40ea449c093273d218e177903090c30f0c81d4855826e40ea427c179208d212e6fa8847804a4122417c171205d1ec611a806d0f6249d40ca819d04121acc81b47ed8aaa000c49047bf87fe01d42aa8f87206e06749848c7b2552082c3529033078a0f7481f8e5d129e3f1a001c003001e22a23dbd02f1f463e723cdc561063e0fcc1be47259406218ca41848d090e284a374c5a90b4e2de2372c4251de51b7e242848b1b5117a668b82db199515466208cf105b2323a234cc8b1a6a0b64675446386da30fc1708c9e86db0b7416d8c2a851b310416e82db185908b623484630c0508760ad953713e5056e0ad89d6843735443924149a336322a09fc13f05b620bc16e92aa827f30e423e8c3d05c23272093c1270422082c8284127a09a08348594125933e26a2043cd4b1e01014e135808700a6241436f80871c32014e307826b00a604c4160405380a63dac050c1330ad5014e42580a10c260494029410f863e3de205dcefd029e39d2043c1490c1e09ac160812705720a2408c8087043a02ec73d8e6f029a39cc361813f0dae0b141798e85053a1b1473b40bb8292183c13582c1026a0ae41448119010e087410d804100d2053c79d8eb10126066406f80bb021e1b44344831d0c22184c05480ad06da3e5418f83211f4a0f147d84149810e087410d826b02ae05244278f2f1d4608b40c9814d02ee3b1c7ae82c51f3107be0f786e88293021c0ab821d0436099c13582091e5e0664740814d03023b1c07082f51eba1e840a48e0e845b106c308861308323dcc1b291b11ec1021e043821b008209ac104822d0232218406b87bf1b0508b6043826b041208b43cd8860845b021c335821b036e08b4104828d0136099c09a8c78851b1e6c72842238c1e1b9210dc2230aa2086c42a86110c260a344238063082e0db2146c6110aa247941118267010e0a342f485c71cd60fd41f98e650fda39b22f4c08704d602842a8889304121e6a146c2230aa2086c42a828d0bd2397c1fb93b08bd3171c735821b0bd239a4724861123ca1794133859312221e1472d85710aa646944b387b70822246a488ce6b02ea05dc0bc8e3f1caa399433984c31ba10a3613580a10aa2224c10480d7051a4752449c60f0c2604641608f931222213a146c2230aa2086c42a861123ca01a4133826b079e0a347248e590b8e024c0218e691cd60f2c11f8e5f0642218408c807d0d4a1d243af8f7902ce1e1472d48618c1e0b04728428d879e088c2a8821b10aa183c135820907960a341e9879b02321b961608f60851b0a3430782c11ecd1546111826b0412390c0438934851b04643cd422390c2088c10e8edf012e099c2e3828d010e3c1411f86e51dea0fcc2a846e58446087476f80970dc92186111821d1dbe025c133826b016602d42e380871e0a21842a886e580ea0fe43c288931cda3e440ba8ef91dfe3bb43728ebc8aa33bc42e38f051e0617a42f28ef50ae20c7c7bc85530aa21d4403986ef1cda16e477f867318da3bb2430c0970c22184c02e83e506ca0db40ab83ab074210440158e751dfa4b140908860926b1e6c307811925b51ede3db8abc8aa318443098f031e0a3b6c778855515f22af456d841706822b32146c0870b8e18442f485e50c26099c1468365074215c42a881e5222e3c1477a8edb048636622a8c6110c2600842a849218486506248dc6110cd63ae4938809723d521862f485e50ae2183c1608f731eee3dac7b28dab0aa628d2146c08704120f3c20b83e5108e086c721803d051a1ad4354807e8143183c1358861014203fc1604919956a0b0e23e8ab88143009c01680a11d72218413580ff0826064a050c2c30c22403c773804110c23a8c013802d006617942f68267041203447c88157054e3d7472881e301ae028478786b5051e4cec7e9491182363a8a430c8610bda17ac790486184ce009c01685e50bd61e140d0847681770a2405d80b102de) (ReplayFast.packedGroup 6 0x4f403d902f051e40d42b6896683570fa4013802d0012035412c896682d740bc013802d001205aa09ed02f01ba00d41fc8389074e0ea47e38fa3027a02f405a932b250208ea09ec03507f20e241d48fc7074240fc02183a71f460e2c81780dd027a411c0b8932b23ee1aac040413d87f201ec8178027005a002409e903902d7382481e932d051e40d209ec03507f20e241d48fc7209240bc013802d0012161409e816f207a37d43de904a827b00d41fc838900f60a248178009207605ac81a828f027a40f48258307128505ae01981e6827b0e2c02b81d91f8d01ee1fc801f035601ec8eb8fc680f704f481c8035035610b41c4902f01ba002471d8e3902d611948238171022e47dc03d81192076145c991841d06220c5c8db407b8b0a153c81781151c7638e403d903502ce15b4076904b20620fd45a2416b827a40e42c28035035610b48fe904508e23e8c0b581fe83570e2c0d591f70d560ea47e3813d207209047d183a306f240fa120c585010508ee1d383a11f4641249f0903e835740bc0d58171208e015c7e381ffa05e03742328fa3022506ae81780dd022d000e00187ac827b40bc06e8035027a0934124824b048e412c81a903d206e06ac1d390490aaa3fbc17983a90dae3f1c7d18e5683570e242a792c7028b4a2c7f7413d805a00243c24007805a00240039039027a40d49968007207204f481a8249205e05bc049806b022a00cc1f4840507fe101c2798eb3208e410c82593cf0dde164c95d8673051216ec2a781ea827b40bc0b7809300d60454147813d07d2101420384f3208e412c9e792ba827b40bc147819d000e40e40b7809300d6045406e8027005a002415586fd0e624bfc0ff82e90b66412c12680d4800f40bc0b7809300d6045406e81ab2086001c81a828f05564bfc1f691cd208d001e0a2903101de03b4817816f00d600cc71d8e3902ce001c06983e9080a101c0f590af208e412c144813d2575001e71c8e3b028a40c407680ef02ce06ac8218093006a00cc1c486c307160fbc003904b05123b420d5c145206203bc0768093006a00cc71d8e3907fe06ac81a816707121b0c1c5856f000f40bc0b7811501ba4b1c36886d723ee4c2c09e86ab05d2015c7e3823b03fe001c03f423b8b663ccc82541aba05e037414786c50de647dc963414592be0374817816f0356051408a8093047640d4147819d259a1ed41dd88568477024c08a902f02de01ac09d823b09e647dc85786ef0066090482586c30a9e481482185930b691b0e817816f0b73045406e8033259a15be14481e68483095c2b68240847700cc11d8ed1048b09f489f423ba0960fbc4af41aba05e05bc049806b022a3bdc279823b206a09140d543799cba4122122c25712cd06ae1f481aa848307ac14487b484771b8499d819d051e0752033d2f100cd081e1cf904483b316e482441c987d64ec482141af804e00b4004935282cf15a42b78602822b059c118803303c6059c0d7904b048a04520d7c3fd046206ae013802d001203520b3d035047640dc1188033040d02fe126935280f30a3c7ea8ca080270bcc7f7400986f24124004903502ea05dc8179031207a0a3c00981af03921b5c8fb800705e61aac0ec854f1941004e00980db207201e40d54013817e002481a8167002641042ac839719ea09040bb903c8027002481a8179208e02fc0b39205208602540bb903d1f724cec8178241051e075400992cc8b73090c3f640bf81a205e482383f107da4104821832f017e0e2c1ce903f07ba2cfca5b40bf816a05e482383f1208202fc35283ed20860cbc041807f1f4600ec02183a7207e0f747b894b6817f4aa405f8009206a16e42a7930903ae40dc0ca80cf040d16e60bb903d109e02d405f8009206a059c1f690431e960e9c3db458581b60de602b8fc6845308e413241d981020e741cb903f23a241020d7c175205e1b0c81841ab8b8e412a004c05700110456454903c80130454825902f1f8e01e4004416ba3ee1aac041839f2091045681780cf02d6078c14480571f8e40ec0ba817902ee40c47c29047207a045447f416b834606ac81b817502ee40c481e82c50b8e40dc81990390452082c51f41158da21b649858753022a06540d181ab206640dc3d0820904163f0481c411583ca2e342a7904120920fc41cb837a801305dc81e8179208e05d481880cf022a07940f180090a9e0a2482586c30dae1bbc3d9411582ee40f40ba903101a2033c06480c3035640dc16292c512fd002606781e520922e3482081e30512153c0b3816b001204547e3839702f2411c1f8902f0b0a0dea08ad049240e355c02a945320062632004c0cf03c640bc824828903ca153c0b381150db247dc3a986ab10aa3f1c1cb808100120de20b5c0cf03ca41245c6904103c60a242a78167208a0e4c81781150db247dc3a986ab06f239c4004903f010249847e34079a09205ac81a8079205d06b61f983f520821194823416b8aaa40bc121817902ee411c81e828f03b21bdc37f87b280f305dc81e8179208e19cc1fa903b1f4601ac0b58079209206b40d787af25f60dec56183a7208105ae0bb903d048a05e4823867307ea05d4818809102ce033c27982e7279e1bfc2dc854f03d2471c144816b206d06be0bb903d048a05e4823867307ea16e40d6c0cf1c7638e42a7855303ca06b482081af0459)) (q (ReplayFast.packedGroup 6 0x105ca4c40078022000c0038231049e40dc12a903d0716034c2c280571f8e002400780130d4a1c24041826502320bec03d40138126161402b8fc700d200243af8173208e142c27b400f84ae412c1f983ef2082410c20b83c4800f0044127903704ae412c001858500ae3f1c824800720661f744a785930e1a410c35491c51cba40fa003c0030022412402b8fc7049e40dc11880730b0a001c0d1800f192e40fc1ce8e5d0d5a004c965826303e62a2a009c0571f8e471481f839d157d003e0d1800300ae3f1c008824f206e095c825823101a6031403980072086164c0078e5d207e018c01c832720820e5c55f401180e6002496e904300260044820401380e600241fc8012802301cc0048011208e0fec009c84701a9004603990490006015c7e38009004a03541fe904b0aa608e441786f8800740e482480571f8e0094001854f002240d405991a5017e40cc02083f92082154c1cb904b00fe100c3528013208500460018025001215542ac904b208209344a8400380062144001807500e63f8a001c0b52096009402b8fc70012010c00890350aea090c076927101aa40dc03c824b01264c2481e933b25521a940778083205e3e8c0b7828f035a000a077c0571f8e0e7c8228465035a3ee4823401180860094004932d07d20e1c82083f707f61bb4821904700ae3f1c04a8397105e00441714043804a00240219035016609248d29033017e03bc3c2904081e349240f240ef80ae3f1c1cb804107d2083a021c0b52096009402b8fc70012090c076927101aa40dc03c930925521a94021904107e60372021c0571f8e1e2c02b8fc7010601fc021903f1f460c9c1d1838881db090c02b8fc707d202fc06e83f9208103761cb8696817f015c0088fc6816b009400480be816700249964077a05e05bc3db401181ba40bc012800900ee01e43c29041072e02d405880b30022411c0d08073206a156449c875106ed004606e902f004a002403b80790f0a41041cb80b501da00441bd80730ab240d2076c3970e9e1d4c8fb86af0442001404040dd8b0a40e400481191f46244499140799f8e161481c8009205e40ec1898079023201ee9918fa280f3161481c8249206a092c81e824d209615540588078802300240128585207202fc825878501aa41041fb8011064a410a009c749126100461cb8f78801f00240398961206e1ab496586a50e8201a401280d5265a095c12a9039209640f42c283ef1d1a08a416f85b6800f00d40039041001e0fa40e4400f801e411c008807b206a001c820902f022a004c076904b0ac2003481e8251206e4c2437b87531f7e1e6c82191c5207d004e069807b206a003c8238007208240bc06e80b10b0a40e40b5824d048e045c82590370dae158400940ed80f640d4817811501ba0964129903d206e05bc147894880f7015c7e380ed0a9e40bc035807b049240e42c28115049e40dc0498255207a05bc97f92fb000e253482040ed80f6092481c8585205e095481e816f049e40dc04985b880f7003c8238011804e00b4736400f806601ec81a800f04aa1efc03d9035001e09540198010801f01ec81a803301e2003c2c2903904920046086854f03c9003e81e80ef000e410406e902f01e223fc36c875325ae01ec81a8171001e40c4076806b022a00cc966823d002240dc1be824f0a9e3c040f540ef800e410406e902f01e223fc36c875325ae01ec81a817100d6045407792cd047a2182077c00f206203bc71d8e390b0a40e4124829f0a9e0432078c07b206a0a2400384e9001e40c407780331fc2079a03dd02f00f60a3c0a2903c80f701ec81c8007208203c48258561027a04320a2c07b2072001c82080f12096158409e80090512250209ed02f01ba091c1259037207a0a3c0a288fe81e301ec81c824d035d019e2b0806680f716148178171000e410408a892100cf3a3c677837c801f003c033904b004e00b4004824d01aa019c1fe904a801f019c82583fd001240e4007802d04c1003e2c280672096003c81a902f000e410401a80d304b240f414781c900f5019e0079035205e05a40039041022a15841f98067027a40e42c280f1051e07fc81e413d80ce001c820800f206a1584817824712ee40da033c0072082003c81a8561205e002409e80670b0a043481c828f128240f2033c00720820fcc00790350ac240bc0b4809100d6045475982e705e61d4c03340f1800e03c4820413d800e410400790350ac20a24086c007208240bc06e8027005a002406a83fb07ee411c7339042801f00cc007810d0b0a140c81c410d8276003c08680330ade01ea086c007208200cc1f9904b04ae09140f540f187e601ee817809102d2037408a92cc801f001c09d800f04ae06ba007c67527c615c42fe80f0800f07647e3813d0a9e01ec144902f022a001c81a828f207a40ec00780b102e205a4086904720620c1c1779037033a075c95486a5010611941039048801f001c81a902f00f60a3c81e8115027a153c0d581ff0512002481d800f1c4a40e2007c1150b0a06ac09e854f112640dc817807b051e40f414487b1001e024417d8862801f16143d88265001e4e2438641ff8496094481c90370b0a224a003c1ab00f60a24817806b00661afc68d81e3207240dc12a8585207a05bc00390af05b24b2c69241d9827a0e0c00f91d6835707640d5903c83b3) (q (ReplayFast.packedGroup 6 0x3cb2075c61301d6113427949358a5a068c2a4492184e61c4c35e93d30f7513262648a64922f0264854466785aa199a02ac055122e475a48dc62d08e64cdc2fc860106551e568cc845c86570cac3ca4917876249840d183a9266e347a1a3c43d009a0d1a488c05b03991cf639e900c8ccf199c6c74905a3c6544a47fc09b2045000611a80db0002337246dc9170c6523163098e108f5b1eb48f148a9a9be29ba452c8db0005227653e8a8508fa29e23d0c7a109c24a42449c5f50bfe15ca431c0ad25b12186a748b9b0b4a37aa42bc5a7148921560db86bc90a315fc28f8d3e8f7f39fc2fe8f14827704ec3df45b789d616da427c61d09d648ba425d21b08f21e12423c6091ac9011e02392e3260520be30391868fdb109403384990dae1be419384568fd3160465a47e38c0e160c6b247dd8a3a463a3dfc8c505fd1ef616c8279298d1ede27a93cc8f672b84585848115851ec67ed811f20dd0bd612c82f48f431e8490747afa8522aa23d6d2bd266d1e8675f81c50a991e6e27094a4810f03146a58086897f024426183ed097d021e31692a7010d1e2e06b92028f0b4bd444e4763a17e2f223afc2d7054d0b2e16c82ca8ea31e3ca8140f18bfe03c23a0ccb708fa32ea398ca250b4228a2395c9fd0b422802387ca950b422a62386c0cd212d1c263f4932e8dff0eac8e8933688d30b6c3f0446388c611a237ec5f50bda17ec3008ba0860317fc2fa85fb0c0206c418046f98202041c01c42f38b4e0bca09ec629027908662d282188107036c04146f382f238ba2dcc64b0b711bbe1f593288adf0e9c2b740dd8c5203720e8d29f03a11bb606b8d2a852709ac14946e1807a360a36bc4991bf91b0e3148b948d77047461d46ad892a3cb208bc3b1022d1aa62128db08d2f17dc2f78e9c8ceb2d1c7bf46738b425462222c60b088916ee2d294c88b7318343b145b789ae52aa2dac4e526ed050623c81408b670b446e9459984f650c22c2c58326f50cc6193833108b915be1fc86ea8a7f0e8467644f380be48e21f0c12b256d0ca602e832907c20da2087c38f021d13b62f98ffa88ff04240818f8a881313641a0847d1d3d100e612938104710fd670a84eb24690fce1ae859b241e17f42968e1d1d8a4dca1f8c1e5234a4dba1ddc62f00510e8e13593b71ba50e26272902686f7188c8c292ed26ae095c809437985aa3d221b7c2d506dd0dde314838325c90bce26d93ec85d3181c85342e789023d02171c3fd00210436309810c80f30b44342807882ab055419c93b90f86308c3e042df82620232155c5a10b522d52093c4e308ad027e04f8127209d095633e878e81e30a9c154825501e10a46178914c84cb125c91f42638c163b72130c4251e2e115c0308369064e11ca127c61b049b181c9ba42458ca209e43dd42438546493410f42418c1a192c3ec423d8b5206f43c8871308fe14fa11dc67b1da908e62458ed484531cfc612421d8c1a534a107c9171da9081e26b93ca83ff0ae43c782b683b310249f341d78bfe09f413d94a483930d542a641af8afa186498e40b5880202d20d6c1ad035e2b2a04fc09f024e42c410a90b8835f43940d6833b157506b67ee90e483570b641708d02833b017c9be41738d2a175c29e416f8b321cac164416b8cfa1aea0adc5a70b4637b20a2d4c30c0504f625184ec825b11f47534117825a4ada08ac683235104363418f5481df169c2d08d7e81db0d7c25440dd8a5e0e142b840bf8c2e2bb205ac329276102ce5138a16800f001c82e90550416416a03fc7e300fe41b40908fe680ff047c08e8fd880f7281c504847d141d01e6135831a800b01cc0024077884a39fa033c4991e2d015e0f98da680870b5c381402b869a3872009c5ff0be20a92008c2591f69003e988826c801b0f84a27400982b6087416e82e113b1001e003911d042243c2003c215041a43b2002c1a31269000e0078005208201d40018007206a08d402b8fc70b0a01a400483f9001a412401280d504a640dc049801125fe224c354854f1cba474481f4011801a0014820807507f20024824802501aa0964008400da092003482180952096001482083f9001e000c0039035046a015c7e3858500d200242aa87bd207a00441488e8d0f5a0b743848228802340f40b7902e801b412c00290410006001c81a823500ae3f1c2c28011207a00347a583a700ed00362a780070006412c008903d001e40d411a8585001a40ba008c00520820fe400780571f8e00243de9048801f259c00890470006001c81a82350b0a015c7e3800f00ee40f4002904100ea212a008c003000e40d411a858500ae3f1c0078077207a0014820807500120fd41f6904b2086096496e400f800a410403a8009035a412c007904707da410c1d392dd0b7e3d2a007c00508ca4102002c00f017a0012007c0571f8e000c2c28007206a08d449080dd209100161b88003000e40d411a80571f8e1614817903b001e153c008904b209200941cb80dd07e2411c2858005207a37d41839335266e41c2002c28f19421bcc95491f70d4a4b1c00288a48023000c0039035046a1614008400f8006001c81a82350b0a003c825801187e6019a007c003000e40d411a80571f8e1614004904907fa15641cb88530df21c3c82190470a16003c81b930925521a940418e5d1f4640fc1d583dd0839003e6ac802b1212) (ReplayFast.packedGroup 6 0x313479e8c4a8d470b8454546158322074a161c1ed0525074e38481d305861c54351872b19fa48c44f3848b0c291cae11d923108f2139478b80f30e561c844d8472b88061c845ee471fa46227f2351c7090e2a09e40d581d30586186c38f84251e6e124c9c28bcb01e61a8c8e9471f847611e4212938523a613a4458471583561c240e982c3192a1c54656923113b6122c8674715992a186c9a88479084a3cdc9c28bbb01e6474c13886a3850613a43518710858732d468182c31ac24d7429bc48b28c10b0e65a8f3717c603cc3de41d38e121c7c29b81d3058628ac67e86159eb613ac67d42c3956a0b0c11d41d38a6e0bc40d587090e3e186c30a81d319f22f2c03a818f13cd074e13c81d3031e2f6415d8f5d1ebe37e45ae81bd0e29074e0c782790c0e099c3f48479090a545c339872b0afa27fc0e984db083227d23f4c61b04ce106438687ef2859185630d8d4d17be01d40c789fc8a6f1c2438f8caf1952325429b861526a114de29b87e9090a063c4ed47e98c36099ca1684db0832329a38fccb51aa6340c38f90cb26b91c7e5f1861b00ea063c5024075890a01d2384cc53184230d438f8709189a100c3d3d231138d1c266298c210e3e139461a8bab084a3cdc24980f308ae474c27487088e3f185c61a871f1756063c624829500ea271a38fd095047516062759304852b312424289c683a7187c36987a70e3e1f9427482950cee074c2d689048357160461a8581035632522c0c7e905b2160462948ff8362081247cc60923fd21ae309886a82ab147c30c860702a923d62908b5a91e307cc74d48ed9abe08aa214c4e508b210a446bc57902c9117e272845908be10a4213857911ad239e19c8f28916b4f1c0db88b491cb0ce446ed2f719a5235e4a6836891734dc439448b5a7fe0dba453c135186503ae16a93d68017002c075479580161e52451c00b11fd226e0058916911f002c48d432b80160caa3f6c00b0fd913ce00584f28df3002c37c47a180161e82043c00b010d1e6e005879a88ff002c23f42e380160b8a1f9c00b07e5075e00581d69103002c7c5487f801653ca008c00b002121e6005916e90b7002c75f48498016326a420c00b1e8520ee00593529053002c4ad481f80164b12060c00b01812076005952e8817002c205481b8016352a2dac00b0b6920660059290901f002c7d9480b80163ae20c2c00b0309068600581a0900f002c7364805801637d2400c00b242d035600580d4881f002c2074039801600e23fcc00b23311fd6005919c8fdf134c26d8d408e1b169c2d08d4685fb0bf40f6825d25391c2e8e785d328590e4626d8341028217442e9892b072119c6179909c8937121424d463185a6528230ad16b196514de2d08cb08a2b15f455e44ff88fa4262163c521077210841a084db239e35943858ce70c620b1a24dc2f32311099e328864d1961042e32791b2819b0d340934073801602b41b7826709ce0594206891680e3077ca75400b801652cc73c402784e2006e07993a0801703340058071004e006c73c807310b61fbc24d807f02160644386449b9052126c3f740739cf2216c41487ef057a01cc24dc495108203dc24d8615109110262d3828e81931a1475a407581ee3b22039c62d001601d403984730c0213b418382ac8017002c41d80c90812128442d4441a66e15da204d0a10192216a19ac2d9066a4652064c0c90c5e033416042f78b460932147c64f14f502c6058807c8283169c20440cb8b4e147c44040c99cf2228c06480cb019a2074405814109ba129c70293850ce21ffc40383391202206a0a0c0c90196033440589271cf103360c78e7900ea400480840cb9146032c44780cb01921fd4066818f1091033606580c90fea39e423e84d700ea128c808894109d203cc27f40cb819239e44518071019603cc1478805019a212440e814105ee13a42208617103d110626b942485ef135c305807511ca11dc28a87f9083e186c13893192336203c0db87c30c9e377c36987bb067214dc40c428f81e6126c03a8941103a3e8499b84e9103e41c440d88e700ea01cc43f91608197228c73c80c901963e84147881d031e4002147cfa109d201d499b842f0c2a21240c7807500e6009c00d810b103e423483c9071103615842ac90c0819711e4251849b103a110442440c99cf201c4013801b02320324217810b00fe126c98740c99cf2228c40080710192223c49b8973092a01fc079872111ad032640088a7023239e406580c900e6064c253887905120bdc14788b521890a3e06580c910f20a2417b8071100201cc46e811f201a0a3c7fe4879819204640388e790326129c03f80f3100244ac43c88b90e42226a453c11900e601c4013801b021624ec03f861708f2488c9a887cd114e1cfc75682a291cb01d403984ed1e61237639c90bd05ba2372451d3011946032c06482f7100201d4039800b1146244c16e867d11ca19043118d391211239e23e841b109123960398ed6900323e44a79355296623d44249355082e239426c86171002239c23e9223284a1f0c2748fa10a2a0eac838920f11e223b42be82f29003185c9aa8801284a13a424a8fa09003122c400494f88364d524a6c061294d25265608afd0afe2c0a4a1c5ff0bea17ec3008577297e4f8a4a0c071027124e613c82731761111622282830bb617848c144af895e)))) (q (q (ReplayFast.packedGroup 6 0x6840a1406580ca0e0c8e6846e88971a14662435f88221a1401283bf10023cfa032c1b5002618bc01284b3074e0ec4208864507560f2460a80852752473460a81df0d0a18ac012847708d21a0c2f585710656171c23380b91ca60192111d42714c506d628681b500261a1401287cf04460d7c1a683dd07ca206c1d180b900e2081443580891c7901c6298807087470b441d142239e6e06d431594b704463c5c22594c0844706d46938cab0026113c111886705a6235a111c26b183212d423341b5836a109411141b587560e842128d2e80e3077c03884c10369191617682eb077d088e24a845a8027088c27a80128ad3179c0e844f5884a125492f43bf88220352111c013027a088a0a1cc0509e904f631583830286404409e87eb070d088e00984110ad2077c1df822300260e0c322860127c634bc25a847909d216b449684170b8e119c0be94570c0e2dc434d8af68c8b15a40f083bf0c5618bc01280d502fe19122b4c3bf002600941c18575200e16fc4ad80d489eb2dc4a1643bf80260e0c31583bf08d3180423b43bf877e0784234449f8d8237fa234c62f058254a4780446785aa05121dfc0130706401c31782c127a9088e20d8012840f203c3868d6282cf13942fe847f08b1051611389110455010e2c18a948027010c21280130c5605142d68507125a13a49a68043028a16b40098507125a13a43178de3058213d20a2c0430c5e03744b98167028a141a0b3cde309321d120a2c04301ba25cc3178025028a4f8c40d816708ca1d120b3c42513423b142b741458c5e0b04009862b028a13a43af87e0828b010c06e87b703be109430980130c5600940a28167228200e4272810908ba017433388d682cf184c2b4822d011a07e20a2cf6f02ce11b2021c20709d2004c02185ad125a141a021c5070086088c0f08025028a1c7c9f141458026081c27487e105ae18ac1c3804304460a9c09a8144870f17f42358570828b037469783870ad21a1c0a24043840e13a402180130f5e141c30b87e108d2275c4a889a912260efc49b4223840e004c315889308ce141a103c5070c96010c00982230b5a1ebc30b870305b6275c4a8870f040e2a4a111c0430c5618bc01282230966127c0f086830ae21c7e1c3881e8d0f009433185cb265a15b60298686893f010c111849f0f6d141e561858315fd127e31791e8844b4f6c5354223844600944828f1d03c2207a111c90503c2010c009862f0582088c8b88f1d004a05dc06a4223929a253c49d89131281062695b81f8808706242838189093e18bc16082230b5a004c315871f0ada11dc215876d0086089238fc49f0b5a1b0c11284f58e060b5c1514225929e258449d41898832088c00989190b7e16f40128188844710641b284f5093e18bc16081ad0446141c1b281ad1ec61edc315822505421c7c341c5fd0ad211da112c365035a0894537893b1282276c56944f58832004c48c8683140213d450481e124d6281a48cc3650c5e0b040d69156901f1c342d18d448f671aa44b3401388f218bc00981a10f661d143f5c179269d1d1601287450dae0e1c3f581e1101d1fae212862b140e05fca60474581ba109401282c10f6e34bc1c385690fd6138c3a247eb8c2611646d792b703f221e23dbc8931fbd1ece00981a1084a11e4315847089db13946d741a193fe2462009c4790c56106400984dd04c1004e3d78025002613d427685bf034113b627a84e90f6628240f08a0705ae1fac922401388f2004c0128f1d140616fc0c4401388f218bc01282c1002616fc4aa85bf0b7a009406a87b708de15b42764a09804a0682503c8930f711ece31787b28fd70b5c34187eb0e7e48ca501c479140300944828f1d03c206260c480d493ff160c2408ad892ab13d40d040138c5e0b0400981e108f2009420980d50f6e05dc3b6401381ba11e4a8985752a2e17f400983870f6e2cfc20c836512aa06b489091550b2645724fec485090226c23f7c61709a21fba4fac6650b95276e26d923c93af17a42c18ca89353276c2c189e292ef1aa4249896692c325844b9c6a9092610644b3c369270925864a0923d08324fda233c4e908cd257e279845c92b713d4a9049519776160c5e2494f97c6160c609494d9bb6160c6b049419aa6160c6db493b9466160c5024937944a01d466f43bf81ee488c74592830f8614ec2f083be924f194459d4143804a04f41c185fd2022050c27a81e1081d246e35e8f692719245e0ef81429227135c9f24909820600e23cac1030f29240626b923c9163136426b8d7290ff3db49d547e98c9649723dec64b0c9a37b23d3c2ed01a91dc6215887e8e3f08b440a471581520da2384c62904c118560e98ac08a6f0ce422fc49327090b0e9348bca83a7074c16986850c2a1c5416184790a6e1c2455c848b0ee21c7c3d381051866117c2fc88c48f4f51742d082e10916185c303858113f11dc691889da8e13313424587a68a6f14dc6b042c38fd23b543e0919f0e122a2c17087bd15721dc41708ed50f861c9c5ed820f27a237340db82c316bd1fbe27594248fd313943038267196a359c6298d611ad6186c2d0852124461f0c122841f17c63b642688d5a8e2b185448c86150e2a2b0c76a87c1233e2a2c1708ab90ee22ada3dec2e11daa1f048cf8d5d0ee23552395c5a118351c5630a8c53212a1c2676a87cb0eaa) (q (ReplayFast.packedGroup 6 0x2c65287d29223171c9ef85708fa7181c4828b7128ae1f4c8cf800b034211e4488818b83162bda488c38324be17f42378d6f1029241620b800a903b20745304893912652d23fcc7f91695229e4f8899b00ae2762449c8931656168459748938b4a16a464347f99932015c68c47af85562d446984773800a160c5588a9d05b22a1a384c5a51bd9160e00287728ad3528c3fa444188f218a41c1844085c7001453b411193ea0b8c0884507a9ca2df42d28db283a718a44ac41a1800a52d4a16861b150d062e23e8ae080cb16ac2d18b9e8087365462e8b731a1a1be465f400b80160eec0c3400b8776002c002862f03a5002e03280050c5e0094384850709ba010c270859b054e1fe42b482bd0d36002a021c0650e12141c0c58583000a118c178890500861ebc9ae83930cea0b54086418b983216f40c581a08a0f0eec4498583120a1ebc5778507090e4d42449c0050e121a6c3178065084a229c15e400ba542166c9ab80250a5218a479b92cf00160bc46f3470987760194449847909ca244420c87089223121c246858324622892449c8930a0d227e91187c30ece1c4c294920f26ae0ce40db8ffe8e17227c38548e1950e4c64537489f8bb210fa440c7730ced01961dd8064903b29ac51d8a6f14b222b453246f983e6225a032c0650df225044a7893b1102001440e8c8a910300142c18c53103b186c13880f7090a4a0a37cc0650df201944408ed50f861c4c40e40658a0e0194002862f113d0196470888100ca1ebc9a88905800a29fa032c02500ca3062440c62f000a160c0e94573910215ca37cc9ff0df2260a40ec81d14ce2b64975898c91c3141c31780051126227e4ff81d29127001431781d30b06010c40e8a6715f6293417081f325723b5240ec00514ea160c53f480f8ca219345a04585a38e1612121c24325d920069288a450b462d523f0c4e50ffd095e12b82ac8f032064950475f948a136426a8b848df312142468ab4802700dc0094645960a2c045668ae715e2131c56d4013806a008c009458583ca09241134005800a106c2c245698df2286a153c01f06c61d7c2cd8611004a483c2fe85f70be2257a10fc5690109050e0818e1c8027009440c885b241d001631780130b0a00143c0802503ae18b40a182c1054d083e40094b5163a2fbc10780f7121626620a1c0130b0a001431680250c8a050c316802503ae3064270821f0559050e0098585000a1f8493281428f03004c2c2802503ae18b425187810026161401281d70fc2373c2518411101e47348f147818f4210b407f8780901f483c0e78819202224d427b817f0f71200630b94b51d162c723f0c005002604f42c246ff83ca087ca1a452d8a5a2b5c24589868a5b11f4a784143804a1914296413d8a9a015637f8548800b04f40098585254218ac9ab8055004a075c31780050822050a002c2c103f2001209ec13d0b09078631585bf03c215ca02ac3a500aa4bb23dbcb9308fa2fba3b6c5a314d51c7e40d8fa68a5b1a14012852d241e018c40d871f055914b62ff852c8e1b17fc386475f804a15342a4836310b51b7e2ff86de8e8b3ebc3e7854c8e3f24d410f8c19038d14b629682ad043e46942e5470d8be20a9a381c34f241d1b7e6f985488d3700942f4cc1905c601e2153c2a90bd20a9a343c52d0df10a7e124829e8ccf103406a45e9926a51322c2c62f0052004a002c5290c5618440129539000a5432234ced50f9a1cfc3e1872705b6083c470938c8767168c1dc93c4848701541d942419376100c5e2420586922072038c6170c96227a009c013030e106c03841dd8b0a26345778a9508062aa2038c0710026061c20b80b3040a004c0c381dd0166185c16b841700e209045778acb09b248c42f48468848315f4209824314d2090455545e989d62b920eec013030e105c03880b303ba08161028585131a2bbc565823909b24a1a2c2c57d29ce2a5c4c7840315550816102857d29ce122c4c74205931a122c57741dd802602cc30b8013030e105c03880252462096c10281dd09d211a623494e706be5092234caef284a119e23e8ad886bf15f4a73847d15b50776251841113421ee48e38181077e4cb40ee8466840b2dc4102425b882622c45774205980a185c32586070d2a52d490c820508fa096c2c085e90afa2b6a12dcae50afa368a121c57d0b4e2b32038c0710026106c0c340b386be2bfa038c0710026061c8e684e504b501c600980710166061c20b8c05048615f4a73835f0fde2b9a121caff0c2e3b543e587550a0a302c49b8da880e30094234864500e2004c12145158b52293a260cacb0b562932121c2af048511a60098186889f109423b44138afa539c26c8acc86bf15f458240718d0a004c01281870822060c038425b892a409c8e8846e840b1324a738c0b0d7a337a059c0b30afa06d636f898c830f161428a8585157501962df81871075010e0218a8a8027004c0c680130322004c032840d0287060c0d040658026060c009945706be141c225814300260d7c032862b004a11fc967841c80cb004c032840d0342105c20c81b50c5e12cc0bc868523764f320d0c685004a200479f80d480e320042e540658026019420981a10172104c0d0802503160354400884105d6078412d889300e208120d0c025183216fc0c580d480cb06d4032801328ae141c22581438c2e) (ReplayFast.packedGroup 6 0x12eca2a85a3251e364a29ccd5703f112ee9a894108847000430d86330f861e4436d85a111861c9c3268539047e1c0484c84bb0ce2135c211841909911c0600088c30a7208fc000861b0c661f0c3d187f50f9a1cfc3c886db036e1c9c16a8ecd177e19c45de45398002186c31987c30f222ddc19c85a111861e8c389864d0a720e2423387f514be4abc52e423f8c3618cc3e187910db62ddc3d185a10f821c7439387130c9a4eac9e48701047d230e0008aa90c3618cc3e1879111861e8c2d085210db62ddc0db8339097a237242cc8591ede37e246ecb770672186c46e8389154619c455048dd95424abc54f48c39552143c36d4881821a17e40fc845d1dc24ada41cc1f30b5e2e1a40ec4d71071205608684931edd20062d285a316911d8e13c8bb88e0316848cd87c10c9a186c13884292755077639381dc89771934000824f0c3618cc3e0871d0f861e8c39387130f222ddc36d84bb162a1a7c5df44bba79208fa233c0010c3618cc3e6873f08ce12ea348cb1b0d3e2f122a8c9a30d3e278a25dc46305fd12e616c82fe88cf1394000861b0c661f0c39387910c9a16845bb8467049e0ce42c1845f09722c6434f8bc2897300047eb94170ec5108e2a88b12847f013c75085210c9a186c13892690376334c14c832301c600643488701084612e425d85971d360b2c11f93908feb16843fa47f9975a319c7558b248feb230c2908f890f3b06dc3b9c33909791d7e26c824e8c43148c3104539849e133c29c475d92162d0229cd319067214e446e46838be21a0a1c3c629070d0e4623e839080e70b540394187830e2522180c5ed06011c0e29587028057109c01547238cc202aa38bc60d18451a6e26b93268c8b135c75d41738c1205ca073c06d01cd04b626b812c87e309241f846218c1a18822f1c65122450fce40483f28b07265c34f89ae8aa31a7c5de44bd81d6543c0ae44678c721f0c38987910c9a14844728b7688830004a2b8c05213110b6000824c8853181c2908fab0866178a05ac085240a02d423b435f98ce135c63e42e3894e4e12153c13d139e2ec49f28c648523074ca498d7a851b36f46688d1d0d3e2e0a0eec7f91a39050e532847d14c104f6171847d0916272a059cbb108fa2eb2021c38309c214a4a4a81d2801742f408f900c800304f400080430016105c20880b318321a144359409027d02ce09e800b0002050c20d81dd016505161ab854c827f4f9c042413d801613d4000c9050086001431781450016106c021802500021e8420880050c5e0ae4148813d054e11e409f828c854f010c16a85c70b5a002c0028411008651c41e68227036e488c3e0919f11022382146c025103e14b209ec04300021384002800b004a1e84208841b0c5e0ae414881e7027a06dc14684790a5a207c09fc42d019e04fa146c00505e218bc15c800b051a0e9c3228d390b06238209ec13d00150a4623384e10c22001429481cf12861fd49c54001808600143178001028b48dc34d40018016106c0008c050eba0d7c002947125190006002800b000218a41c189108003002c02182a705aa00043148383028a14c4a5141459abe0512000c00b00860b5400282271a36110431780050572010c16a82271a36002c2a7820907161dcc1788291226a43f41d8800120190a9e16a800507060a9a146c2f1220a45348ba8555051a1542209c5ed12850a46002877305210a9e40a85750a62346c0a2420f9afa35cc26a8da08343332c26d8cbc831734a426b8d168087002c20d800b0342050c021890528ca05f4a2b8717000a062c89b4143804a13947778357054e17f40a1885a8087002c20d80430a5a083a171c9cf090a3192107c1a100862414002871728e2301410794b5244606dc5f78b1d0f8615349f287670672096e70a8988827f104427b875e808724140c680430f6e0684002813f08f23014171879d036e13a48f1854880872414002871728e2301491194b504b61f044008043233e1c744a042e385c6181c60294570f6e1a5490c93c710390b8e002862f1139096ea5a8b930fde2e2a0d0c7170166002c20d81a10e2e077400581a104b611e43918b7109ca1c5c169818d0852253c07982e312a2001420988f5097a302a47ac48b09b2282a209cb710c96181c4aa869518163c2466f42e38afa0b8c4d2848b17210b8e32582e30826377447a8c0c8827122c26c8a0c85c7192c30386d3287a1f0c60682391379077691881dc84b71c5c005841705c62dc43ae825b05c209e42098acb09b252d2209c6070afa104c52791db16010b8e002947116e2192c171942c84b72a542be8a968343002c20d871706be105c12d81a092b30014645857d191d2556303864b0916282c51883b3144125466ea848b145d253e00289d3091631fc2be8c7c929b1934a84847d1bc9250616e92c90b5e1554a3c8a6a8fa736e423e8de080cb31fc23e8c6880870194021475fa3c6474c90744678bee07e4930920e86bf0d7c233875c8e2f002c27a87d2897b24bc6e0936b0e2e1c4439b93250ebe015c0f98ee526ca50bc74d84bd18e110a679491a308510b8e00282e309b229f249dc611262124dea4f8bf709b62fa23e9c00b0836002c3e984171809229e45389c49233246462c84db18c9246626c84d718a90c6e91b831a8fa71f4c20d800a9227321423e8c6e8343515c5b881a08fa7))) (q (ReplayFast.packedGroup 6 0x1684326942b1d4d0a5e9188008834319342d081a11f550a562d085a3197907be2d18b348383168c26d824e83773f4430d86350f861c4c934804b04e21f0438e87270df20b641658897052e03940cc81c103de03ea0d0c439049901c630d80010c6a1f0c3d187c10c9a24dc3fa807104f21be42148b1480e32efc26b8bc2804f1934303939a8037186c138889f224e3432004c0710012006c4ea848d090a122c6278c6b1902381426e845f09ea317c3ff8339191a4ecc643401b801201c4013801b1432545c23e841b1451009e038848b090a1234004801b1a9e106c6d6401b80e2002430d8479000210942728459004e29aa004c0710012006c0d089cb0902271c20d813c8343002400d864d00e211e400081a100ee27242d1847900ee27242728f17135a03cc41784d513990686004801b00e211e400089d1084a139478b8457034226b200dc071091a002400d813d08360a5200dc00100e211e4004848d09ca006c3ff8f171756314c079927d1841006e038847909ca0004004848d0916006c78b80f308be0ce40dd8bb3191649f461541bb9f561e6430b8bb6834303cc19c8798803731f462685a109ea409ca828c7e8013068400d80090c3601c400081bb0c6a1f0c3e08727233e0a6415d869f12fd0aee4ce89ab259216b42d78d7b13490a660388009034206ec30d80010c6a1f0c39387910c9a0a6415d85a5049e10e45bb8550857700044d1867313550a66038801b0342000450a80e3136906ee0d089f3001200049a387c30e4e229a0d0c01b034201c400086a10c3618d43e0871d0f861c4c2428536834301c42428aa30037068400d80090c3601c4000862f0c0e139415d86350f861f1438980290fe210540799269136e2c7414789b28343006c00480710342186c00086350f861c4c23c84e51e2e03cc0dd9269137506ee30d80010c6a1f0c39380e30b0506864c0801b801201c4000862f091a122c00d81a10d422034000864d08f201dc5c98cad0ffe133c12741a1803601c4245848d0012186c00081a109ba3cdc3ff80f30c6a1f0c38982c2834319340008b4f066a1694267824c81c7186c31a87c30e2649a47e887c10e3a09c414c80e28013186c03884790002002431a87c1233e11a40d081bb136a27f44e08ecf259213a42d685af06ee26f20ddc00100e2002423481a10c3618d43e6873f0f861c9c38982d5278e49a445a81b71d9a277c4ee89e50876168c17440e3809618d43e187a30c9a181c2908ea11f5606ec3dd80e30646311c63144b9936a11f44dc41a18c36000431a87c30e2611e431784e505761c043fb81a1097226ea0d0c00103411c06309926901e63fac2fc8df88577186c31a87c30f2211e415d89b9090e10944d8845706ae0ce45bb89ba8577186c31a87c30e2611e415d44698c36000400486350f821c743e1871300e2121423486a10a6f14dc5df46a185b2270a29bc48524d2047467b873919a111a6038848d0002002400d87e10356270a15dd44124d1006e2728071091a0004317801b0836185200dc48b0c3618d43e187130f2211e42128f1708ae03cc19c926916ee302a004c62f057601c4000801b08d227a423e89ed05e200247ae8f5f1bf111a631782bb0c3611a43098df905e200247af446989ca27b424389e70ffe0e24a1189ee8037186c0388001090a108c00d8bcf193234749d0863505c20474350401b80e2122c246862f09ca006c4068334803701c4246862f0c2a106c00d442384e21d8a00dc07109ca122c30d847900022f4c64e893900363c5a19ac7ff19f9068629b8faa80e3068454181a100e22642153c4211bbe1f74669407180e20a9c000861b0c661f3439f87c30e4e1c4c0d08a6b05e74f1c5288335153101c60d0807114d509061788f5e80e30a9c000861b0c661f3439f87cb0eaa1f0c38981a10c5e22d49e392eb036e01c415f88f7084612e46d695471ae901c6000861b0c661f0c38982a725d6068431782bf15ba000430d86330f861c4c3e6873f116a0b541208b0915e62bec0388ace854f2ab40d0c2a7034229cc51e8a5714e211a454342a785e6000431c87cb0eaa068431782bf084651ac25c84df0a0a0a9a26fc9190977105c01442f3834218bc15f80010c721f0c3d187910c9a181c53f85a10a4253445bb81b706721b4c25e8a77255e13641798a7514fa29e42538858841f261c33889848343068443a820e884718447ba8df8841f000425d84df034218bc15f8701084618bc15f8001041d108e00084228f2b0424081885a897712ec000861b0c661f0c389862f057e1e540db8733278e2ee458781f322511e5625d81a10c5e1c0401481c910021102380c1a10d2318bc29cc1450051137e0db8fd126ba296225dc62f0342000415f84bb057e00a4178804320123b5a25dc423005112e62728029028a1e841ab84e1038a1e52211d17307561532120c4dd021a220429c8f6e841f12cc8b941a18846230c0d0935d1789068612084231186000430d86330f9a1cfc3e187270e264f1c0d084b90832186c32684df041e4eaa25cc4c90aa2240425c8cca83434f1c0db864d05aa22d476681a128aa168ca0592eb1415119e4588da88483108c46180010c3618cc3e187270c5e0afc233869105aa205460982411815119e21188c30002186c31987cd0e7e1f0c389864d24d203cc79b8467116a) (q (ReplayFast.packedGroup 6 0x5065478a9302822a32032d09900ca09322a8c48513c1032e1a080ca8a97134426c8ac68a6f2fbc2d585a51c2a35fa26fc4e710c5137630488d0865b32ac196853289af229483a443b8dd210ea032c6190c360192234c5a70cb5119e9dd8c828877364c2d58b9c8873169c2d48b48886318246ec409f813e046c7e4442d8aaa154c88644238d9e2ccc8e7872f0bb90f8e1f18db506760cfc6c843e3867a0cfc6bb400b801645321bbc32f08ed0d7e325894c866b1214516433383423fc423b4323866611ca17bc73d21790bce6d4833b1b090b6619e833f1ae10b2e249845f064e1eca161c9f9140a13ac4fd42bba40a11ca107c98d041e264a0fec1fd0ee200e207ec0df01fa0e02153c2a71326121c4c542a7891a122457a411fa20a047c85a4297852e15542ac9166852f44042a9910a852b0a4c6af8c18851b01841b5424fa3be17a2122c3e31c8d08fe2fe85f30ad10686069931e81c7216c38f40b38c32185c3e9401b86de03ac1238ba08013006c20c8008803702cc00d8c5f01c6135463b40e38166006c004862f01c6203464340e38166006c62f85a70166006c64894670859002600d80b31902006c0598009246231ac000869a816700240c780e30036002431780b32462105c05740b38342006c07180b3047e18bc26f423f8002006c31c87c30e2600240828315036e08fc2688bb10d7a30a211fcbaf0d7a309a059c1a10cb2006c0048001047e0914918835f01661fe440e8ce4848b08fc0d0865900360024000923106be1fe4290881d29a108fe0d080e300360024000862f047e48c444e423fa46218e43e187a30f2219641af852129a207763ce8b76834306840c580e283430a5c00d862f113a0a5c00d864d0002181c31c87c30da6168463e869b18cd038e00d8009047e006c14b80e303ba168c00d80010341038e00080090586006c00480e3047f48c448c41dd98aa11f462c40e38036038c3268001052e42640d0c2e91225038e2d085a318b501c603882448037006c0718a6b0c36000431a87c30e261f3439f872705e62ab20b9c6350f861f143c8817281c7006c30d8001034218d43e187cd0e261cfc07188b514d5038e004818f0012006c0009231051a08fc6c48d7508fa135c5358fd103ba06dc32980e31afd08fe00d81a10c36000431a87c30f9a1cfc39382d514d608fc7e881b71d9a338a11fc23f0ca60a34004801b0342186c00086350f861f3439f872705aa29ac7e881b71d9a093c0718cd8849f48c4666423f80360024918823f1b5a136c0009489049d08fe00492310036186c26c823f08fa186c00086350f861d9c00d80090c5e29aca2a870b0676099c25182b910fd08fe000823e851b006c0d0828d14d6186c00086350f9a1cfc3e1872705aa3f440db8ecd19810a3600492310036186c00086350f861e443e2828d1bae36b42d3834109b605ca146c1a100360a3453585a70c36000431a87cd0e7e1f0c39382d51fa206dc7668ce8851b136400492310036186c000828d08fa08fe11f824c851b1364004801b0c36000414681410f7a4eac535428da46229aca2a823f8ca233320eed4550ca233020d0c01b0c360024000862f246234640d08419101a106c6878d3119fe120433841a1803600249188d190c360004696847d0c8a18ca071c47d054d01c628e854a8037006c0c580090036106491880e303ba01c42d085a50a0e2e3c59e847d26b901c6004801b01c6077420c92310c36000431a87c30e4e1934127828d025a01c466f869f171d01c630d8001034208fc038428d8012006c20c923101c6077430d80010c6a1f0c39382cb282e0a320eec01b01c60004004861b0c6a1f3439f87c30e2648c420c88b503ba2fe434d8c0a83bb168431a87c30f461e440dd41c189324d9a0ddc5211f561e7436d40e38036038c0c5c62f0975038e07187af0036193430d8009000248c420c8635084609343e187c1031610a40ee40e38c5e038c25d801a81c7006c00480010c3648c420c86350f86038c694869b1a2d038e3d1862f0fea105c515401b8036063c004401b81c6006c30d8009000248c40dd86350f861c9c14a82cb03820aec5b742cb96f61a7c66442958c3618d43e1872708fa0a545b582bb8d3e1d02071c0092462006c326861b0232000431a87c30f821c4c07182bb059612040e08d4317d2010c9348d8708621882165c61b000218d43e286071ae2168c1478d9e85770004004801b246206ec30d86350f9a1cfc3e1872705aa11f414a8be51fa206dc7668740852b19342d1875e81c7186c31a87c30e26193414a93bd049e24dc0719269087636a214ac64d08fa502c127893701c622c20ddc01b001248c430d80010c9a18d415d87c308fa3384165401b801248c414a801b0232000416c8535037611042d2935d166906ee32685a30382093c49b84d90376332216cc00116e20bdc16c42958012000414a82c38c5e0b0c0144295801248c416a801b23361f3439f87c30e4e000416c81c105ee16845f58fd1036e3b3414a42f78382193430d824f025a24dc11f8d84838319340e042d98c9a502c1278937047e119a165c6070da604b426d8d088587128ca9d42bb8c9a345468285a305331364126401b8c360004004923105321934a158ea70b4634145e68d070842006a14cc001052e193430d829903160bdc68542998c36) (ReplayFast.packedGroup 6 0x184c13481030892001c29a862f0b7e16f40078105058214d400d85bd0a5e0e141e483368037041400d946b094e25da00dc1030212206c01c81df27a9003e03891e5027a0f343d394c2800f001c2fe851d024a003c0b3847f08f212a419c801b00e606dc1bf8638803711e400d85a9267d006e23c884516ee2942007c4e508321f1c145833905aa21cca2b844111f1001e2728535084a10642f98007244a003c04d87c70672479407585d0801f3b14309887904d1001e30984250a6a17cc301840d09ca02748e2920510464ec41348e1d006a04f400d88ff03c215c480385c305360a84435914f001e001c23a45f3882e3b142eed1d7076d175e2de857a8ba321cc0b9844188823aac41345cf8b42182442393990d9e0ce40db873709790d561aa802882b713540ad45bb8c1a3fca2b0c0010c6904866dd87b1024204747f4417582ea05922a9c0050f250d6e769939304550d2e8d2822a810f0d6c1a5808710311006215833708ee100427b436386ae0d8c907408788ce021c0f2417582ea064a233c62d08cd15461ab8ee0895f3bbc257859b0d0d0cae907854900c60caa2a1c60d14cd0d3e1a78361103514de305860d17f108760de821c89ff13fc56b84d315c513fe2688efa89e70b6c54544238c120cfc21144c194d606f452844bf8006229410a9082897326141a08986884f109c4bc446784fa0aa2102c495040a0d6608483591c39032e30484db0195108e21185d70bb224ac2a14441911213444434427837a25ea1d9c0a90a6d0a9636593a90549007600e803106d61f1a19ac0cf01a21702102c20510910c6e16a93b706dd09a603a800883df0cd450e4075800201d418d84e705a6063434288c508ce46ec76281ef06a6022c0fc8307010a0fdc6f341ef89ce12a40ab83e7239a4814227419d811607ba03ac31b09ce0b4c03a80ad04d20c3418592a5253a0dbc8de8e93034a06747304269831a01d431782bd00f104f61e684f2824b1a148dc4075884e063403a81250636139c169862f0d0a09a418384be824b18bc1d98125027a110413c85ba84d31a1431780f104d212e225fc41709663dbc51c44b983060c6c3f9866680eb29ac6488eab134e2dfc03a8b4088cf17bc8884441897212142458bf6884f106418d43cd806e444a1d9c5530aa2332218dc6850c5e14d403882d923ca09ac07881a100223062179ceab166d0b6605c807085af45ec2b0910e858f0cfc2f942998b4e0d040b9c60702e617442e791fe83a314d423340cd884e0332044d1cd010a02240e8814d0ef905f6902808882db193c163415b8c9a0eca0a0c16d097d01ee138827314e101c600082d900ca01ec0c8814100e22b4c0ad945715ee2c2426c882f2132211c079815188f2239a038c4e51b261ef4a08815b00e105060c8807b028201ec0c8817d00ca364c3de8ddb1b6e056c27f414195a62b841c88af680f70544342826b00f63ad4a0482d7010901ee18d82d90322185c032862f031a0a64562807b02810a669a387c305e6185c32585a705310bce3258ad71592083e26d82f28283083c0a0431b832201940c68aef0a9626345658afb0916168ca5a420f80ea083a179c5a7280d0b66537800102a20b649a387c905a21a1413582f314d50b5e16b86790f250bce33c872a85b30194533415185b20bcc0a8831b000a3aac52a431b94de054617982d9000a0c6c7038a4500ca0f340028e0702a2292a1e6c0051c0e29140028e07268e1f0c3c8841b14864abc528431b85b20bcc22083cd0b5200149a387c30c96181c18d4351800a4d1c1a887c2879b0bcc16c8a5f000a4d1c3e1879108360f3452e4441800a4d1c3e2864b0c0e2c4c2d3844124ae2c62220cb13000a4d1c3e1879108362c441e6d2af14d50d463258b3a85e7019457f82d900ca2dc400293470f8a01943038acb051e2b9216cc0010322019430382d916e20bcc32593470f860d443258a4b148a1d7c51e42d985b20bca03dc62f090a01ea1afc341067a354a1a8ce0706370f3453242f394aa2bfc7558a6e85b32bbc565815189b21302078c2d3063502ce16c82f280cb4d5c1dd80b311ee1e849b7854906a20194308862f0be217fc2fe82d50b0a03c48be82ad272a0d7a078c5f101e102ce1dd87e10a9a21d419c8001180a02cc31c8151088114e6843909886bf1b2c11340f1858203c2059c0b30f6e0d7c126443781a6493a1a8d35706a10d8e2fe87951c390d46032836306a20c1421b435180ca0d441b1c0650c5a1a142a4936f0dfe2ffa078c5fd0bee03c21a8c3bb05d60bb42ee83be81c70d8c1a880e28a6f139400f810911ad146e0fe80390c020e1423b44378e1a15221e6c8bb14bd07be15e81f880cb18bc29c806480e320bca21909880cb00240f7807128ce4d5c28d891900022c8c0324071801201c40f7d357079a0a4a038c69126ae18cc28d8c0528ae186c00086070c6a01949c187c317de07bc3db87670a6e0ce421b80708c67146c30d8001163a421c49b824c8a37146c16980088c430a3c5b743cd98320ff41e6451b8c224e1c28d43db87b61e2a19ac47d066914de29b8bef1c2a2db42d18b888be7120470a44c18c2e192c9a3824d0f86130459d885683df1d7448581ee8bbb026c01280970bb917a666183b919b517760038c448b0700bc01885328ad306a472745538916315a2a5c54b29c1))))) (q (q (q (ReplayFast.packedGroup 6 0xf1a006c0fd220e4414880804920f202f486d80e1015e415c0088069001a43fa08bce4521f503f6057905707be52c205ec0af029a415a057d205015e440488290b5071a4424880831f009241e421e806f008a023c0088f0d1e22037c08b910702f2046c9748e71017a0a5c1c080fd1a7a228c36886d904ea43e437186f503320d1c0d78490823710f4022874b0e9e1b8c3738343091e13641ea8500822f1aec8fc8968822b1ad496b8061809241e40088060820f0eac1fb83dd0dd50406047804920f2004406f81710fbe08c444d40afa38a43fa034c969295a318a030cc3b2169016626192d480933c4c78780610092415c02c85190092415c03081611e1e3c4c08a4049815e3ff402490ff00c2052c86d818f01ae01a427c80110a16145c8e29107220a440c08f814109864404118881307f20612057c04921fe0eb48fd40498092035c3e88ffc8093018402485172209012685a8061009202bc3a786b70202028c88083cf07a60f12057c011015d04064b4850b220d020e37680d71c5901860ab905700c2052c3e890db071600447fe86ed0d4a4a4c04140afa3ee2cb40a590da802b1d249498375002a4caa030d30d015e01848ec40af80c21e3488281071456040486580f31e224224390870f015d041e88280610f1a063439241018f1a00a2057c4ff244e52441378fdf015d0336220811c81072cb485a406180220334030808319da06cc883846f022e42ec24c82c2810701840419103071643fc190842f0022409c0b1905700920f4c1a187430de21d2435789310dda44041d48ffc810703341fb841d010612548824083819a0fdc23c83c7006e008c2da4061a38a04041d68ffd0716033429f910108a6441422a8061220600447878f131262047c3a990570d5e3f0c0418e0b21f50406066853f08a610741fe91090f1a15d414b8001160503360668f1302b22312066c11b0252046c0e080cd023604040838353089a0d740b583f923a247f42e19109004a15ca0b5d105220205ac1c9910882d737c423986250c29047e1ca811d864a0fac91086ec82373814008811b08a60f748829103023a441c0a590db0986287c4fc848702d6288a08ec6850de5046e95b8ffd002243fc884839d1305004608e8ffd023e004428b811d1ffa04647899109046e0e741cb90ff220215bc27390b5023641e40ac84531e9212ca11bc0110a2e118c82b811d1ffa00f406b8475094e08dc2b744a7a21215d414b8abc88eb118c82b811d1ffa00f406b83fd083a08de37083cf1c5900462319057023a3ff401e838b074e0eac8848025082211d42e3801121f643f411b8cdd0412083410a90f90e66439a23ad0ff220244241c5846320ae04747fe910b021e1d4c35786e0823b04642b5811d0fa241e2231c15720f2118c7fe811b2169118e0ab907902324b841d8811da20a047485a43c5878a440a224c39d221111167fe910108830e5c88443ef926a524a1edce971d2a19ba10cc21923de1c120f6c16503da3a921e5d21f00510d6e08d83da83030fbc38184bb03020f2c05684e705aa0d6c26f91c5010a3d221f7c3cb015a139c16a84bb1e924a94381808527621064a9643cb84a609ac94e4253aa7e094c60c42fd8c1a1f6209dc13b01e64dac3888713264a1cec17e8dcc8277139c05682d5027605921d9c5d30b010dfe305844486c7151c337433786c600a2180c61f05c21602162c60d23b90a9610d826908c50a863048536813f027c25f84d683571c245ce40c1804600c48eb81ab018202142f381a100224c6a060c023006a00dc1da80c10d2616541c783b68357008c8eb81f91516008c8eb803705420a942c685f70bde0c049b686990bce1ac4262858f240a1a4c0d582c50aee1564135863703e62d8a180c02323ae198432e8035006200dc2e58d5f0b1e29d455f8ac3156e07cc1708a43098a08ac944880510461df2152c65d0d7e1ae40f142a18046177214dc65b27d20932119c27105ba531a0fdc46506f505be170816e838b15f434e41c3800a381a0c4c00105d1059e0e281c30071054615b8627058104f64c9897f11b625ea082d25b07950376907852b07950106000801b84d218ac9188006801f018c02e80aa800f001c29a801b05aa037400780710d0a09ac03193b71d6a1b041db400f8036003c31782c100820b543098df90bf207e41d988d501150106007804101ba0ce400386390f861e445bb87cb0eaa152c0b985a701de36247e28d9a81bb003c286404189ca53ba00dc535000e2dc4007801b0082130432680dd09aa088a06ec17302a24262020ca5f1d56291200dc62f000e14d405c8071058243d2007c159020a040c084800704d2184c29a862f0036113400782c1008206242cc81cd018209a42a790f501ba0c0415240dda2f245b41f791291fda06645358eab03f50106082862f0a6a09a4003801b089a003c16086130212114c19c80f309ca16fc7ba85991c522e840e680dd21ea44a489d91732032082c119819901b6010466e87db091a1e644bd40dd820a0424903400f8206184c09e85bf0b7a003a00dceeb020a001c13485350c5e11240b3813d05820374018801a81bb041429a844904d2059c3178007027a0b0408481050312040c309859901ba00e20c4c697031104f608181090c2601c48f2813d079a073423f869703be15ec4bb8cec82cf) (ReplayFast.packedGroup 6 0x297438b8a8a81bf3adc55d84d900de2ae206eca5d1582036403881b715160004a918ac281b7181c14d40d99582000456180d900522aea06ccac114ba4d1c3e187a30f22185c7558a43157e035e2d081ba818b00149a340b18b5e13c201dc03b01620312066c181089502c612782b504d61a1405840c598320ff4270868505a203140668de7017a4d02066c03b0302112c8ef80c50756474460c880508dd031660c84e1049e483c15e85f71eb202f613582d102be23b201dc24f254214a405e82bd06f6073ca1d803a817b30642df91df049e0ad405e8c192542138413582d1096a08ac1f28043296d02f61df8028816303c460c83fd27cd01e603c81f909ce243a057c4250409029e26c828681473c5403240a18d7a25ea04ed4e30051026e2c98a6a8133370c2a440878b4a0622041ca6b0b5e3072040c945111a247446784d50bc501f62f48cf280df106c33f802880932fc460e8049180d01a62d5869480c72dd42d78b7280c318449c7405b94ae28f40de8a7e80b322a457f4055884e2632028cd3b21e9013653580011f5501260ad8a6a808b139c16a80ad03da03aa01ed2a126ae0dec0318cd680774d5c1bd8063064e06041b3401785b6154a009c5a503e609e40b74003808a00fc00894b307160a24233800d009a00f400b800500260154536805120b23f3c3628049255200e4352803b00be0204356800301ee2b7a02ac04508ce00fc02680170026059c3994051808a004400b8005001a0a2429a838b00a2401436286f70df6161a028c017000a14d41c588e2809318b40d382a8802f00f4022800d051200441c59019002e0124832403d808a00fc02684670c5a016c42d879b24ca206c15440178022406402281d3007e013400682890a6a0e2c0d293ad010e41948ad803d0dc24e9c6c686a50d4e44ec8b692a90dc608d40ea8017068a0f3c06e404d808a003414480110716026c04b802520ca4064024d12916c21b82022c03f0716068c022854f07060a44144804901320274012916d22ca438469b874f23ee1ed486340498c220114294803f03460a4400881f92a721e02022c03f201242b406281a3010e483c01f900916ca05ea01fc54d26ae0152008c0110a9a15241d283af266d00ce00482b9002b2c0c10d8014805b00b4019888e80230eb400840159a72453a008c0b70946483c1d49336801b013400a800d074243fa006c04d0716012483c80451ffa00fc008800d0d4e0202006c04920f20144882843d002201147fe800d22060c84026803f07161b8c364834307a6415c0a6806918c5014602683a7002901360228ffd009a43fc2248051220e012483c80451ffa00447878f1300c247dc3558c430dda036c08b905680a3013487f80451ffa00540249079002211942358139220a116c21e839b13ed01360228ffd002a0034881804920f23c3c789910907f242d4026905701ae01441cf910508ca441c1f6817100c2040436890db25460162028c04920f2037c0228ffd00221bb435292932656044c5968fb702e20a2486d90fd220e01f455f404d87ca01740414045814249840249079220a43fc21e800d22060c84026801507520044022818f216a33b406f83cf01f61b34378910907320d0a022c1db002b00540249079216a037c006910322020c941f5806f012a02c4368941f26261bbc1e08051220e130c86d814d20ae011405180d9014e1a2487d8209032a07c410090f880a342d400a80b10da24c4c951805102f2228c87c804920f2037c05e90db1c1e02bc87e81911fe902f6024907901320534414905721f6011406c80a2815f05e445190f9009241e406f8e0f05ea43f2028d101001a440c19283eb216a0054057837d01621b44a0f83c10a461bbc498838b00a2012483c80df00de02547868f11221615742c482e521ce012c344819b017a067c86d40bd80de00348818095009241e406f832500961a24024907900961b249898011029a03e482b81b9014d02c60069103220242d400a80af12620e2c19283eb00a2012483c80df00de02540088f0f1e263f941108b2d1f6e0a2488390db21fa0b94873804b00fa0f043ab868d032a066487c82ef0d660c2c181830d1ca608ba03ec099100a003403e40af809241e406f800d22060c941f580110e961d3ca0f91f707823f941108b2d1f6e0a2488390db21fa0264402807d9d26392a028d0b522020034881804920f200447fe803f088a01444984015809241e485a800d220644041f5801100fa43fc1e99057002a3ff485d804d1c0201463a7875323ee1abc0588380802b012483c80df001a440c1f5801100a205348f390db220a05a41c68c63002a1b1a03ec3cf220201f482b80af1ffa1a2c1d6846f0a1606ca057c00d22060044066407da16a0f3c006910322020fac024907900223c3c7898867029a057c86d81691c8a43ec9308ffd007e036c03e910507561bac1fe83790aea4424014818680fb0e5403e80150d49020e28c8cec80d3038486d400d809241e403490ff009a00347878f130106415c1fb83df0ade1bac880838b0762442405e910b015e043a05ec5c31ca502be7fe80110ea61abc0404083801a02847fe80d7009241e403490ff009a004405790bb01060f3ca0440af809241e403490ff009a00342b78465079e441c08a80a280d3041c006c00d065e0ffc057905707be)) (q (ReplayFast.packedGroup 6 0x2bc05480310c5a543206fc4950fad02be30980df0c5a013c018842500d6038c7d38583015e06c414940df809e1254702862d05aa109432f921108ae513c04282ed05d6103ca60406b89ea013a02ec42524bd013e212804f1c3a037c035805d03be0a5202ec06b01be038c02784250d86017407683e5074501761b4805d0b65037e02784251c3a139416a806b0062038c05484250c26037c11792e100ba039432e8f7d06de0da2072d5430cdd037e16a80e30c26037c970832901ca179c33740e580d6038c02e8031084a184c32e8f7d015a0da206fc42500d618b43098dff048e2e846ff85f727523d1a045c7151c3901ae02780e3006218b42128613011600ac0358fa701d614ca035c04f01c602a4035408b809e109470e804f01c602a4018808b00d7061c035408b8c5a184c1968fa680d7109432f83b70f9e1172027c10905aa484431684250c26013c035808b24922422045c06b0062013c7d380e3015210943098c2f01be022c299856718320b02045c62d00620ab40278fa7185e01ac16a86130a62022c3d640df8c5a00c4156804f1f4e30bc16a84250c2611cc045c451061219ba035c031009e3e9c16a862d0c2600dc29780df08a219bc0358c2f0c5a00c416a80fa80d70b5402780311f4e14bc01b8584809f0b54045816b08be0a24212865f0abe16542ad8457009e01ac0b68037063a02ac0a98ec109de1ed407286d10d12065c0cc858d2752163a0b6c42502da05bc410808507f63fc20b7c62d084a11dc37292052662179c2c8416d8ab607e431682890a9e05b423b9205010a0a749a5858d0bce13bc0cb8591046a25ba0b6c5f70c5a11944108085053a3fd42bd416b85aa484407180310c5a10942298473279a0c9c20292bd06d205ac0be94c3044e09447f8817f081505ae23f8fa681d706c407540fb8b0a0c2415640e38fc200a4054c4970c5a020432e921a81030b542728f4880bf515c5818d81244e0122018c27b0062020424b8499092a1aa416a800f015202ac02f8fba810310942764031806217ec75a40318bf60b5408682d50062206c93d8319051500c6342866504f600c43f680e304fa17fc2fd82d50c2605ac04081570326033c0bc81770dfa0a8c07d834a8103199413d80310fda1094040416b8cca09ec01887ed05aa10940b540e384fa09ec16a83170516038c01c416b8156055c040c3310101038e18b866504f600c43f680e329ba0b02071c27b00621994057827d0bf618b40b5834d01c6114c130416b8cca0c5c13d80310fda50dc1604081a8fe3cc2012c8cb0ff6009403281b7049a186404040d9a44e09cc54d401f8c5a18441c180d91af6007c07e881901864d3c23741699d023a0c3374163a4da42920b0c36b00ba08ba0aec4cf08ae13fa0a5d1fb01da022a0a0c6090a8504f606094c2825303dc1bf41218d7a2a4a08fc4ad0cfa17bc75a411d94d6000436d411b96ce36446e48deb02b637ba08bd21b02a2191a08ac0050c69044e30d87c50ac1043e0ae8cec820f1344275949a819b01bc06641018f7e019202ac02d29c602844c384d3131100b64c980a10cb225ec016898d132200042908ce5036e01544ca8617268e3eac3e187c106721e8c08084bd09710406050865912f61c5c4bf40078c56001a050c02d131a02844c285a70202264c0c48994820319f433f94b329ae262c0058987132a02844c285b71311028e16d813a814300b44c680a10b422642050c995014226044bf864b12f60b6c17e40a192f600b44c689910b42028402a85e312fd0286050819113150286016898d1322148432685cf005a26344c885a10c1200044c9919312fa26544c4830112fd00b60378995020e043c016867d01424a8408081f5241e263c4c885af0c3a15340db800b0146219423c84ff130e10fc19d8985022646e40ff4113856225ec4c084f112fd043e016867d01424a840fa920f0a5639042fe8991131e189408740a1805a040433e81f50c4a028c23c84ff130e0ce405085fd0a5614a44c78e411322041c21f810f8eca467c9f884e908ed041e051898708422622050c10108f2028c4c3825b0a9206dc3b7871b014225fa080d0a10059028ea71802d820200b415387e1001500b6080899312f6041c3e18713005a00044bd899312fe04f476481b701e60c54032402d8c32263c294802d0145041e91186390c3600144be41018976261c4c58995132626144c884c7131100b642a897e803f007c01640dd89aa037207ec531122d03ee314851a81f3193421440f18ca22482070c60902d9037e215832281bb168c1eb40d98486514a005c0d9153e002c2798ac281b303748c980d881bb29d456186a30017036400582551305002e06c8a5d0016037455a84e5092e109422c826501e62a7ca6382731515037600580dd15722adc52e80d9292e1dbc8c9873f05fe2a7a005ca5d01ba2ae453a800b1586037c55a80e1156d037e06c8625092e1094238400b81be002c06e8ff081bf002c0bf80d305f1002e53a80d90016125c06f8ab481c3504ca4b40df81ba2ae452e94bd156d002e08c808d0232036430784c50016048415b831706221f5206ec67f01b1036e07b872081b3297406e81b701b22acc55f85a31582000413380df01b5037606c8ab3157e168c560800101ba00240328abb1586148430b80c51f561f0c3e08339035a) (q (ReplayFast.packedGroup 6 0x2a400080771d421e943b08b77067202b417d80090f8a03143d4874d0122025422f80e4817f01dc05480ad05f600240008091012a035475087a50f521f143b0874d018a045431c8b7708f20ce49b3893d1d3202fa075c095012613fc67340d5815202b417d800901aa1f0c06f40d58e4e0352071c02f126501de05480ad05f6002403b8091012625c406287c30e4e0b344694077815202b417d80090002038c3d287c5018a045431c89650c32214c07d84790152487c03b8915090224f2071c0a9015a0bec00480e310a6024404980eb01f6259406280ed0f8503ee05480ad05f60024294935703c202a4000809501264a6c082913081d702a405682fb0012038c42980eb12ca03ec3e180c481f702b4048809301db1c9c16688cc81d702a431783ca81c7025404985230b3e16744b285a50b4621dc0c0892481bf03144b840ad81c602a405680eb00ea22bc30d80df0ac103ae05480df018a217a071c0df015203ac000935701c503ae0db8091012620ac86b883281cb254c74c893c81c718d430c885281bf037c071408f812a023c2d383d881c71f0c3d1872701c63a8406a40e39116409446640df8f861ddc048809501be01bc3e18727204a29943bb8091012a2254265888481bf237c0378a930996231a06aca6b204a234a056c0a9001202b403788ef015223cc75087a50f8a031447d40ad91d603543e1872701590356054800101aa18e4401847d246223a206ac0a9091641a431c8005114102d63048468815302a405a40c981ee2b5a05ac8370122024c419885f059a1c9c39d8c24815b22f4812887c815302a405680af893a4462056c96d112202b44b18ea1015e1eaa056c06f015302b40548975015a02a4448894b01220254265877f015f1cb481288d88153190c05780b50152025404880c90996446424b893c819344643bf872d204a125c46040b5a23211e4048809501263a648a1877b06721cdc05a8a6b1d422254445859f2542214a05ac09501223a643bf872d0ef21da4a4b90250ff902be3219119110a204424b892901ee231c7859024815b257449f911908f2125c3218a6515ae205c07b8ec28153446424b8882812f125c88c4081866e13fa03ec0810152025c2d48269000a3aac53280af067202b403e40af84d2001475585a902e602b62688c088153025c0408535015202b40578d9709b202d43e1892719e102d69188a3720d2122c4ac8638815f010404040ad8152020404b80411bc102a69ac809701022fcca1f833d06720e245f14097812e01d400286170c9616a4126809700ea070c0408a65018a1f0c3d184d1178229ac26888390082300a04bc09704d2070c0548a6509a22f42054c35104d1025e04b800504d1025e30b86350f82467c2d4864b049a381c53284d11782022e11d84fb265d0206134800509fe16a47558a6505d22ff423e853880fb0ba4604864f213211e49b3405f83060352027c61309661c947b5403785d61e9a01ac327283900ae0188035005200ac27282d5009e00c401b862902ca02b42128f3701160cc40d9844e806f48c401a802f057a013c212803729f6387434581f9019100de212804f1c3a00ac27282d502ca02b4a2b803124620ce479b8035005e0afc004819321b22c0c6c0833500be022c6558c93066207ac01b404f810200c491891fb009e03cc01a802f01920afc004807d05e2086c8a6900d073e453a040c04f005e020406482f08103013c0648453006248c48fd8035005e0afc0148615054a451c806839d229d01f66808d6d18a208cc5f0404f806a48c4018802f084a013c249845300fa0afc004821b048101f62fb85ef00fa0ccc04281f709be060c200407da40a043a027c87b0bde11cc15d8085256e11c40be88052662164201ac0810cba535a015c02b020615e2015c02b006a15e2015c031084a387427294dd0056241c2128e1d05aa0084007402b805609ac2128ec5015a060418d402b806200ac27292311e6e0b5402f804f015a05d202fc4e529ba00c4014404f89ca48c42128f3700620b540458174805748c479b802b203500de14b8431023500c627a803700620322024d3b5045d00de16a8031021a047c01b838906ae1254017842529f603cc0048c111a6632241198dee806f0e241ab811f246200bc15f8b67092a3814212803729f603cca2781d116060bc410d805f0092452c139807c806f00bc0044031892a00bc702865f204e513c04282f10342109492f93e7183100be212802f092a0e2492f862d24a900be9188613084a18b401880e3005e00dc054804f00d7061c7d783b6809f0f342b4403789ca00dc309862d005e10940d480e3281e073201bd231005e038c31684250bee197c02780370bae02bc70d845c806f00bc91884250cbe038c7d781f9006e386c14e8de708b900de0179231009e00c4071806b006e17dc316857b1cfa3cdca90844e80d7109404b80af00d6124c6f840af8bee18b47d781f90bae0a7405a40978cbe17dc316842508be11740358e1b0bad01ae31694c31fe2113a027c65f246200bc2128385240a013c22e8faf02ae087a027c425005e197ca0780e306d248149188faf07ca087a017d23101c600c431684250c2601ac027802f012e160c3918602809f01ac0278389069210941ac80df020602bc054862d0c2600e407291c724920b0424f81f881cb) (ReplayFast.packedGroup 6 0x4fd400a80bb017a398c023823118f1033606180cf0016031c0298f51073e3d5a061c0cf01860332067c0cf074e1442067c5e50bd611c2066c5e50bd611c428883a70016031c47e85e50bd611c428883a7018e014c33486110cd6198c3098ea31e8a3d8441f832706ca4fd4728828d079e3b9c0b4821506b5031e2f285eb08e2144470c83a7018502a602980a91c9a390c1058e488187183c309851723d102f60058613003e30da04ac39f07363e6a02dcf95073a3ef202cc0050579014e30880530172183c02c8f73012a3b9a02cc313017a014c2b6860f0572184405c8ee70a1e016ca85805905ba3d7205ec5ed017a092c12487b8817b014c136409b8c22184c0da807d133d026669d8e74812f0b6c3ec406185b613ac32d810b0b02041c39685d501360b2202ec5a904390146435808d0abd010e26d8128807b09cc07c401f8902007a01ccb4109821af200cc5270a4a144c00c403381720142011c4c9017900569fa8160801f003c33e80152326072c313921b29661d1401180c3019e01740308334804700548c9867d0c4e486ca59800f004636fc02140158cfa07d43128039007a003c00a86df0cfa184488c930d0c7607ec04b80c301a205fc19a94c30086172c04c830f06c200ca061c03d00de472a04cc67d10d1010e037841c807b52cc04c80430cfa00f41828864807b19f4432803d081a026401e800f002a530c318403d801e026400a91932232030c72084970079030e04c91190c76125c78d8476815713fc2dd40998086003c6df867d01c2189c90d84a1002a22fc7a786df01323e3415640998c220fc449a829d0d06530c19540438cfa09540219119022d010e33e81f5001e095436f867d0ad6172c986863b0086008c03083fd27ce095c2e04061801e1b7c30892a126ae14a443383dd06c2071c10f822d01f9008e007802325424d5c24b92628087125c021803d0045010e12a930d0cfa172c1f7863b001e1b7c2b5861100864a84294857710ce0f7410f822c808719f412a930d056e172c007801507fa18c49d8813e8067197c12240238cfa172c1fe806f1c2e170200ac02324ca166c3818544801f19f401b80150be2190400782b301c1003e00a85f1006600dc33e8641056e0b54037946b001d00e633e8750802b538c0c0920f0cfa02640fa86251e36335c0198476801f003c294852b0cfa07d47209140801f14ac27081670072003c2a6400d806e138402182f10572079c00680091606217416a821b002a453c074855522a2357c203880b044e06dc0664043808600a2019c4e1006e184406380330186033c068817f24f2021403080ab0012086c15c81e3001a453c0748529013207f2074c335160615548a840ab8c220cac3dc852903c9018633e86252142219423081ff00c2162a019c06f006614a438384f68067031c270803701d200cc2a4852b05aa138401b80ab00120bc401f858505724af400a40ab805e0b5427080330a9a003c055803f07ca1512019c06f006e031c27080e909ee034c21b8405215a1ee401940e98cfa189432086ff03fe0ab49c981d90b95031e03780e90186031c27b40e9806e03ac12a80e90572075c01440e981d6095401484a30f420044074813881d700dc07582c100521e84001801101d20024178821b05ee0152075c5ff241e17d401b806f0cfa07d432082b7069e06ca066ca8514da2abca678b0a817b048453240b18c3a02c201bc0eb0d0a0b448ef861109c230641fe80cd082e00dc05e40eb819a477c3d084e1049e306420b83fd04a60a4c075825905f24f9c0a38529039e0dec209823f22fa0af2075c3fd0d0a0b4430880bd817a0d8a073c64f1c41038633e878f01c1039621682d681c319f415b8864815b489c2f0826280bb09b42e5403580361f0c00286070da60ba42e6401f890e2b5a00dc01f083202b401a8005268e017400f806f0c722bb400d93f701ca35241038d6b1aa6038465a40e5890235e46de835f0fc5006e002801a806b007c03780050c724d1c55d8481091a36dc5198f3708be1b5c20c8034815b106c00f405d822a18640029347003e01bc6f4841b022a18640028639268e35a499c84811d5636e40178ba2803f18bc02e80ad00ba039408a8619000a18e49a3801f1bc2122c073401f800a18e423c805d0c5e007c01440e7946e35a44b584ae80bb039401780050c7211e408a8619268e039c24380eb00ba2e8c03e8de881d72aec03e8b6881cf376c03e8b9681cb001431c8479022a18649a3862f219607bc3e9838324be40443f5838681c70bcc5df4007800e039a00cc0070031037e003927681ab15fc57340c5890652ea05fc271050902b61c58028815302a410882151e5502a676f820d1dc502560008d3a81270e7400540698c1a22cc034409180de324a047c4ff0bc501de03780b8808b03cc022400780ee02fc062891f01221f0c3ad8007011e24ca048c0c5015202b417d80df0011001e03b80bf018a247c2d380a90002024404987910e4e001c19c853d0bbe0b3c46940078eee02543c880d500ee02fc062891f0152000405682fb00123d4c77084ab121a21440038852812b02fc062891f0122025420f894709aa133206ac077017e031448f80a9015a0bec004800100fa255c438839101c5031603b80a900023a843d287c50ec218e45bb84790672031477580ea818b)))) (q (q (ReplayFast.packedGroup 6 0x106458940ab851e0092042c0e70c4101b65bc84db170500d6012801b0f8a181c147803509a62b12024c18d00920b4c135822f0d820124169826b044e4ea4117836f041216440fc858d00da08d417d8307029a021427783c929624c8495983e901bd01260c680b703f200dc183808510460c4c16980850cbe012411593431cfa235a054c68500fd011635e936b036e011200ac015053d028600a91bc813700547294081802a4b4a03fc0150cdd008e073802280f353fc56c406b8776007a02dc015281e307a00fc01f0011013e0c884fe803f064403a818d003e4da40278c8b285e224a027c075009e007c0c6802526d2016c3e187c50c0e01ac07387ef035501ae38993c70e4e376c5c78a931b4e1e0c7ad8213096e0b1202dced50291007e03a8aff032201d4317805b003e0af49b4802b0c5e002c1b284b322ae011c059401f80160644918801f0016064476a87c30ece016c03a80471b0a2b5c173802480b7063400a862f057a023403c404f80ea299a023c7ef004900b603f8139005900960238aa50102013c005809b004a446424b84ff014201ac00780a91b42016c600833b04e20312054c0252232125c04080a10152169c576864b01562b54531821d149102ae0278081004a0f3c04d8681198902a604d80252232125c27f80a1010211e4027806b001631c45328ad704e203dc19d84468143009432180a1004a446424b8a108143020426d80a10c86009204dc0af004902060128643158e013c012806b0c6202340fc83b701024b44183813c81030094007804f00160354572406b804a464c552804794c6011c01284a521420092023c04700d62bb40de85c9152101ce21780f7015501ae524802b00aa2bb456a80f70e422a42029c4890015013ea598024808f00940078ae4804b2bb40278aeb00122bac023802503862f045758047004a01f4574801b0f861e440028b770f46021c47883d108322b1a012cae9008e1694575808700a601bc01484ff066e2e941f9802480a7011c574805303e62bac002804f1a424b04600405395d2011c2d28aeb006a014c464808119a9011e5748aeb017601ac039805319aa2a4c0c08903008d01ce03580bb15d6006c3e18713000a013c04d86bd26d606dc079807300ca1a74690409b95d60014027869d17a101ae05d8ae915d6006c3e187a30f22001430b804f01ae2ddc19c80a90232026c0358be717a24abc302840300162fd41718a6480d72ba4575801b0f861e440028b770672168429087c10c2e1c5c34e806a81372ba4575801b0f861e440028b770672168430b87a30176035c325809b19724abc005803505c624ba054cae915d6185c00d87c30f461e4400280bb01ae192c054802b013502a657485a100aa2bac30b801b0f861e8c3c880050176035c02780350152063ca1540bb9672013c5a680a995d6001434e409b978232e41078cc680d7013c57589eb1546126c683404f802a2bac04d80a90a9e013c29a826b0d0a063405d91bd06de105c03540bb813602a428f8aeb00ea0014576861700e203bc74340a981762bac04d807500361f0c3c8800515da192c0548071036e1b6c6e58d7f0082083c6d240a981522bac04d807500361f0c3d18791000a2bb430b80d715d102ee0548aeb013601d400d87c30f461e440028aed0c2e300c0208bf5031a25ec24d8be701ae29aa054caeb0136013e03a8aed00361f0c3c880050a6a088c36d804f0239026e5728aeb15da000404d80a92a4606dc03881c9005102a65758aed00024d1c3e180370c96181c03780290d0a22640548b891b8220f46bf40a9806e2bac0148685113201bc5768b170b8a021a04dcaeb15da000457280370c2e192c03788c919b22a4c59c83370b4a04b466340998846002a04ac33f0015016e0078c7280b300040808eaf0629014e0378cd4809f2e240e18dc6808f000417485a3197100866ea807d172100762818021240d005600e8015008e0f0c029804f008e0054307861315be29b407b813100a9014e027804700b2014c00a81370129014e00a80530c2219ac30786c10fa208bc04c4059802a1f44029866b00b208bc02786110c1e026202cc0590d82005202cc47900b6013c02380150cd218442f2866b0cc6183c2f5812b1cea0f6c57e853b04fe3a22027c015009e016c02c83b11f79016602380150262183c02c405b808e0b7c00a404f809e011c00a8131011a11e402d404f808e00541e181310b5a014c33584e902f2228c113804f125a142c04d404f80a619ac0238015078605e445182270262184c02780bb0aae02a205dc9ab090a2e0a027c0bb002a013c3e88e90809f011c02780148177011c00a83c302f2228c2748131017a02ec027c5090762013a05ec5ad029e24b205dc0530cd6089c309814f1ea23bf479d820b13562e0c07b8b20812b04ac748405b802a17942f58824809f00543078613026e12ca023c015077a3dcc0058015008e3d941c9838f1ed61a2c7b04047808e183c027800b002a016c7b0839902663daa02dc0150c22184c41840478c22183c309841b0832002c7b983651ec200041f14015a39a005200ec0530cc6172a00ac5e50bd6030c23680c3019e031c00a84190016184430983650039005606380cf0016030c00a801d812a016a00ac0cd0186033c02986690c2219ac309836507ca0c9c1e7801d051a) (q (ReplayFast.packedGroup 6 0x1c6404980ef0dba048a033d26f00c3016402087210099014e00d802f01e6014c1c483390012000406793d90045014e02892310c5a00bc21280cf01720b04774805309260b2c23940538002008c0138035014e01aa028c0510712006c169802f00c20f84029406180a20e241699231011a07e40544053819e02e42af80a880a3064401780c500020ce40298009017a0094290805080a7006c169819108a648c402a84251c0a01ac07580530c9202a2028c0fb01bd006e06694dd084a117419c8f37003600045328a93037a042a00dd4dd017a0004066842529da019c017805100c2006c143406196ce00e403a807b00c20092028c685019e02e4028410b84e642dc00440cda9ba00bc016804104e6109422e83390002002406690b68213168c004403f807e00a2083ca65137e01b2082c60d007a38ca081c0e10069015e45c80568203008c00490b704e600da07fca81000a29fa07ec02b019d03ee26884d500f9002e1b9800a81f30e3c00540f18906002a077c399001503b623d800a801b003c00640eb9c0a052a074c00f0051018616d864b010e13441d98060810f00242d285a30b4200b404381810001039e2d2800881c7134c01240e1867a002a06fc0cf09b900f613982710079036660c826b0d0a0b44024807f0306057c12f866c81af187442780f10fc900060008afc8067000401940918002024206ac00101b1020e000808281a3000458140cf800234ea066c0011b89031e0008c92818b000443040c38002086a05ec001293902ee000945a8167000449140ab800235da045c00118c1021e0008bf0810b0004688407d8002362a03dc00117ad01d60008bc680e300045da406d80022fea035c00115e901960008b0a80c700045c0405980022d5a026c0011751011e0008d9c808b0004661404180022d0a01ec001186100ee0008cce8073000460e403780022a6a01ac00115a100b60008b1e804f00045294023800229b2010c001155d007e0008a84802f000456f400980022c1a002c57f0015000600480170002001456c8aff08fa011a008cf3d0049001600b800115fe005c0008009000a00bc5268011003713440124011802e00040438afa800b008400b8001152a00143e1871326d603cc27294ed003d00160048017047248c44c64001831618bc0148065036e002427c801b09fe0084317800108f214b423e8a8f15c2178ca918bef000a00dc00882b90046210c3d0402381fe00b2000c065036e006ca2b800909f213fc01080010c721f0c38986bd151a2a7430b824d0b462a6200dc7e1004601940db80210c5e01ac00d87c30e261af441a8336804718bc4048336804318bc0108023105a0cda011c01714cd008600b8a67004229bc00484f902863b543e2945709fe181c34a876d14bd0086537800909f213fc0c08a3b010e29aa004c0090042008c00b8afb00361f1430384191596168c055402380de0086004801b00422a9c549867b15ed008600b8aef006e2bcc57b801715de0024532801b0f861c4c5258a930d7a021c0db84ff00b20192004c009004600845328a4b14fa2a4c57b807b05c2044c394878715e5008603780208047002400b802300762bba011c06f0179008600f841505b1005e010802b002d0086134802300361f0c3b38027001600941638aa300421f140028607081235e434e8cb6804f106c27f80050042009c1748ae105322b4a013c5a10b4e00845674023804201c400d87c30f22001401081b70db6008c01385a70069009e0108d74804706dc010800500361f0c01183410f221b6c389811d0d7a3302011c7910db63ce45354021804e09a400d87c30f46008c32c8521002e00840028ce5036e1e443b98b76804f0084134801b0f861c9c3898027002d008e010826900361f0c3938713002e008c013c0451531008e134801b004e1f0a010c26900361f0c3d18791000a005c535811d0b4214840ee40178042005c03a801b0f860014011823d14d5008e010801700ea006c3e18713007229aa010c025002e01d400d87c30b421c4c3e285350c0e008c00b8075000a006c3e187910db606dc20c8070802f030c134800500361f0400b8021007a01042d08ba70cf62d02020c021002e515c06186070da613fc0208b0d166e083c20c8b348083005c061860728ae1b4c27f80c304d2001400d87c1002e008401e9457083201b4026403da8ae181c1558b5916622c3c5aa8aa30da6185c01e402180fa030c1348005047a10640264017802e008420c807c8043005c20c804104d2006c3e0919f0f8a0014061853500422c345878b21044a02ec0458a64804314d43038063004a039c54981550041018e29a85a10a2a1ebc5d381c51681005e0208063002e0092031c269000a030c03e823d0099005e29a8b7104d2006c3e28607010a10240598b79166a018c00b406d8a6a181c33d843b00da05540208ba280db10ec03686d28167030c0598b4881871f0c00d82688167013421c8535016602f620d801e81670014755880f1662083c551804102aa2d4a026c0b30c0e02f402080c5009a2f340618bd4818b181c5f98c1701874ee43e280aa809b030c20d861700160cf402640c3977a07145f640bd8166297c0618617017a2a8c1a0804c81872ff41a084db000205ca05ec269000a0ba426d869d01c502ee30386d305d24202059c5a70b52) (ReplayFast.packedGroup 6 0xac00880ff012a032c53b801f108e2a0a00fc013003d00a600a85b90fcd008604a8443006a111a00ec029002629840088a6501da13fc006802714ce02541fa8024802f0db401c40158b5a005401d92990b9500562d685af006600b400a8a6b004e2bec325802f04ba2a6416d891b271a0394260873f06e20b5409d867500422b3c26780b4802b29ac013802b028200ec00b85cb0a9e009c57d851f003a2a6412e861d0a9e192c16d8273271a131439d9515002900ce2d78032806b196421a843302c60a0a018c289005b00ec016402f8b5a00ec2e5400f80a6003a016c04d001d005600a800e805701040074017853a003a001c013001e000c0218135008a05dc28b804700ae0124016803d002e02848df918106ee530a00bc00f0086145c09a8003002e139c0168031008a05dc02380570eea009c23c8fc10172080c0158385298601fc04d8055005e056404f402b854213fca2b84e7008e0124798841f0bf210ac04d93b107ce0ce4282879f0f1202942834017801e010c28b813528ae009c01e8a93001e299456b82a109fe00b457b802500a2005c01a8731012d000e0078043026a145c001802d005500be02c802e8063003c0218135006101660068055147628fc06d8a468007000c80d405780064362029c00302a10006258800080a3212c000404f84aa0002026c00303fd012600186f2808f000ca96404580064c8a021c68f000101061598000807f189c000403d8c46000201dc67d000100e60018aa8806f000c5514035800627b2019c003155900c600182b6805f000c520402d8c7a0002015c1f50001008e23c863f0001006e00182b7001f4c34000400d803600040068af7001e52cc57f80ed012a008c27e802480433d24000400d8836009c57f841914de0034570923100420152006c00d031e0152006c02715fe1064569800d14dd00a633f800080471684584402195a6003400dc01315c1003607085a700850026000800f15b1000e0008021001a0ad4001801300aa003c00d863115962b1407b802900122b2402e80d91489006e06c80010036000c01082b500aa03dc01484db079e003c88c84790045006e009804f0002004c010800f15c2192c00182b114f209c4015800100262b740078ad9079e30642d68025205a06b400d402b805601a4523402b8006004c03c4029800219542ed85d90006470488c4027801e0002011cb71015900864378000801302bc0004003800218943408641001a000c0698001205a446424e86310839000e000911903060034158882d093a2994312805f14de201c41d83f908ee0024012800309d64454534401781922992008d4b300010036000902d000217bc45b82b5004a02341db800d0b6203e42ca91c50111003600085f7232617bc45b800d241e0dc406082b50092023405c869307f20ed4a61936d025d00360008371056a1f3c34983b5275d002600081e9010217f48bf4003800217f4420917e8003004c00b8009000603dc02a80090056000401082af007a02f427f90ab01b2003434a9219004e0a02004c02b017a008427f80012156003401c8a650daa1d540048071055e041c0084009805601d4532806d0042036401680090071000e0158001004203640018039005a01b4532807500460abc0388009915a0022011d0ab001a00ac27f80bd00061b543a38a6500da01548058024800702f401584ff001a0352000c021031a008406c8023017200240379209000206dc0068055016e07e449d811104ba000c03182190075000e05e8072800301b407180230042036403b8023000606dc0148000800701d401080d9005a008c8558009017200e400188ab00e1008e01f802101b200dc011800d019e023c015c1910041001e13b8006805301b400690890131009e0db803f019d008600b8065004200dc855800d0ca208a4071865a803f106427f400180520002006c01f0176009406c801f001a0424022400d803e00340848046801b007c015802705120034063402b803e04240554027803e009c084809100f9009e0438027018e00ac16d8109010900ae139924b00aa108432b80d701a214a40f080090b4600a40598411103d009e084808a803f007c00085a10011007e00f8355024a483a00fc0870056009c00f818101ce0132015c18101ce0162013c18101ce010200fc355079600242a680d1036e02c200dc3b901ba1d642cb4013804e138ca71801f093200bc0098033030e18a400d842500563b1401a82bf05e2030c7af805b006100d60ce886c804f538c009802f0056009c00080cf0201009e0818000803f00aca71802f0002004c00d8027003e00240328051006a03840678057006d0146a71801b005e0024000801f0056009c2129361024e03cc19c80bf004500ce015802f017248c4a71801b057a014401794e301b200ca028c01b29c60afc01780c305e203f48794031819e43ca017c09d0027538c00d84251c0a00c424a802f0aa20d5c3568eef028a2e940ae80f30a3a06dc06880bb017a0414009402f89ea538c0688031019e538c01880010a3e125400d8425071253ec19c80f300124f64009c00900e200b401c80750106004a00dc01b001e006c0178357005100be00d838901d1006e272801b092e48ea00dc001003603cc02980090a4200bc0628e0500a248c402a802300ce01840de93c327b2))) (q (ReplayFast.packedGroup 3 0x1c4c934804b01ea009400c84210051001e006801300020074306861d002a00140138039149a001c53f801725fa533c10b87e909fe136c20c8aca800f009c015805501ee001c33b87e50e264dac54a4007804e00e416d8a94800b004c004800180260014000800d003a1834562802502b62b72002c013001a005430e8001006e007454780a329fe13c2000c013003a007c02a800f003603dc01180070cb213fc0008005012a42943cb8747004217842214007803a007c02a800d0062004407b80150c3a147c002809501e246443b587650e5e1cd48cf85410ac615940df800b088e001c33b401f801a192c01885350a9e) (q (ReplayFast.packedGroup 1 0x1e1454b400580262b6a000c00700020074002800d004e002453f803f0056015401180f7004e00943c28a948013009c4268039002a082496494cf0fca) (ReplayFast.packedGroup 0 0x88003000200140278055004a007407b80f10002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36959 : (runProg 6 (evenMask 217) (s36959,get4 s36959 0) p36959).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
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
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h64 h75 h78 h80 h84 h90 h93 h104 h107 h109 h116 h117 h118 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s36959 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3998,Z6815,(R u1 Z3 1)⟩,⟨(R Z1072 u117 117),(R Z4845 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2018 71),(R (R Z5391 u90 90) u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2963 121),Z5956,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z165 u20 20),(R Z4270 u90 90),(R Z7105 u116 116),(R Z165 u20 20)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5097 u20 20) u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2256,(R Z5490 u117 117),Z2256,Z2256⟩,⟨(R u126 Z3303 126),(R Z6130 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z470,(R Z4482 u109 109),(R Z7590 u28 28),Z470⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5183 u20 20) u84 84) u117 117),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2478 u16 16) u40 40) u64 64),Z5596,(R (R (R Z2478 u16 16) u40 40) u64 64),(R (R (R Z2478 u16 16) u40 40) u64 64)⟩,⟨Z3524,Z6392,Z3524,Z3524⟩⟩,⟨⟨(R u80 (R u78 Z785 78) 80),(R (R Z4755 u20 20) u84 84),(R Z7801 u116 116),(R u80 (R u78 Z785 78) 80)⟩,⟨Z1797,Z5275,Z1797,Z1797⟩,⟨Z2674,(R Z5730 u109 109),Z2674,Z2674⟩,⟨Z3753,Z6580,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4121 u20 20) u84 84),Z6856,(R u65 Z22 65)⟩,⟨Z1113,(R Z4877 u109 109),Z1113,Z1113⟩,⟨(R u57 Z2089 57),(R Z5419 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),Z6000,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z268 u14 14),Z4319,Z7155,(R Z268 u14 14)⟩,⟨Z1378,(R (R Z5116 u20 20) u84 84),Z1378,Z1378⟩,⟨(R u107 Z2276 107),(R Z5516 u93 93),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3339,(R Z6192 u75 75),Z3339,Z3339⟩⟩,⟨⟨Z561,(R Z4540 u117 117),(R Z7644 u28 28),Z561⟩,⟨(R u1 Z1666 1),(R (R Z5207 u90 90) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),(R Z5626 u109 109),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3575,Z6436,Z3575,Z3575⟩⟩,⟨⟨(R u1 Z830 1),Z4777,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u104 Z1845 104),Z5305,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u62 Z2777 62),(R Z5762 u109 109),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3801,Z6628,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4150 u20 20) u84 84),Z6894,(R u1 Z38 1)⟩,⟨(R u7 Z1146 7),(R (R Z5060 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2159,Z5438,Z2159,Z2159⟩,⟨(R Z3119 u116 116),Z6040,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4383 u93 93),(R (R Z7250 u28 28) u75 75),(R u7 Z317 7)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5136 u20 20) u84 84),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2308,(R (R Z5538 u93 93) u117 117),Z2308,Z2308⟩,⟨Z3386,Z6244,Z3386,Z3386⟩⟩,⟨⟨(R Z621 u14 14),(R Z4624 u109 109),Z7714,(R Z621 u14 14)⟩,⟨Z1729,(R (R Z5231 u93 93) u117 117),Z1729,Z1729⟩,⟨Z2584,(R Z5655 u109 109),Z2584,Z2584⟩,⟨Z3620,(R Z6488 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4798 u90 90) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1894,(R (R (R Z5332 u90 90) u93 93) u109 109),Z1894,Z1894⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z5819 u109 109) u117 117),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3858,(R Z6704 u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4188 u20 20) u84 84) u127 127),(R Z6994 u28 28),(R u65 Z70 65)⟩,⟨(R Z1203 u20 20),(R (R (R Z5078 u20 20) u84 84) u90 90),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u107 Z2216 107),Z5462,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u126 Z3199 126),Z6080,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4420 u93 93) u127 127),(R (R Z7360 u28 28) u116 116),(R u1 Z392 1)⟩,⟨Z1566,(R (R (R Z5156 u20 20) u84 84) u127 127),Z1566,Z1566⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z5567 u93 93),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3445,Z6356,Z3445,Z3445⟩⟩,⟨⟨(R u78 Z695 78),(R Z4670 u127 127),(R Z7750 u28 28),(R u78 Z695 78)⟩,⟨Z1757,Z5251,Z1757,Z1757⟩,⟨Z2632,(R Z5692 u127 127),Z2632,Z2632⟩,⟨Z3677,(R Z6538 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z961,(R Z4819 u93 93),Z961,Z961⟩,⟨Z1957,(R Z5361 u90 90),Z1957,Z1957⟩,⟨(R u57 Z2947 57),(R Z5846 u127 127),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3880,Z6742,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4008,Z6832,(R u1 Z7 1)⟩,⟨Z1076,Z4852,Z1076,Z1076⟩,⟨(R u71 Z2023 71),(R (R (R Z5396 u90 90) u109 109) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z5964 u75 75),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z4288 u90 90),(R Z7126 u116 116),(R (R Z190 u72 72) u84 84)⟩,⟨Z1341,(R (R (R Z5102 u20 20) u84 84) u93 93),Z1341,Z1341⟩,⟨Z2260,Z5497,Z2260,Z2260⟩,⟨Z3319,Z6138,Z3319,Z3319⟩⟩,⟨⟨(R u78 Z484 78),Z4494,(R (R Z7595 u28 28) u116 116),(R u78 Z484 78)⟩,⟨Z1639,(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),Z1639,Z1639⟩,⟨(R u80 Z2487 80),Z5601,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3545,Z6404,Z3545,Z3545⟩⟩,⟨⟨(R u80 Z791 80),(R (R (R Z4760 u20 20) u84 84) u109 109),(R Z7821 u116 116),(R u80 Z791 80)⟩,⟨Z1814,(R (R Z5288 u109 109) u117 117),Z1814,Z1814⟩,⟨Z2722,(R Z5734 u117 117),Z2722,Z2722⟩,⟨Z3759,(R Z6594 u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4126 u20 20) u84 84) u90 90),Z6866,(R u65 Z26 65)⟩,⟨(R Z1125 u118 118),(R Z4885 u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2119 121),(R Z5424 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6008,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u78 Z290 78),Z4332,(R Z7170 u116 116),(R u78 Z290 78)⟩,⟨(R Z1391 u75 75),(R (R Z5121 u20 20) u84 84),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2280,(R Z5522 u93 93),Z2280,Z2280⟩,⟨Z3353,(R Z6202 u75 75),Z3353,Z3353⟩⟩,⟨⟨(R u80 Z585 80),(R Z4559 u109 109),(R (R Z7650 u28 28) u116 116),(R u80 Z585 80)⟩,⟨(R u65 Z1692 65),Z5215,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2535 121),Z5632,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3593,Z6448,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z847 65),Z4782,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 Z1851 104),(R Z5312 u127 127),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u62 Z2790 62),Z5768,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3808,(R Z6646 u116 116),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4162 u20 20) u84 84),(R Z6899 u116 116),(R u1 Z42 1)⟩,⟨(R u71 Z1161 71),(R (R (R Z5065 u20 20) u84 84) u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2166,Z5444,Z2166,Z2166⟩,⟨Z3124,Z6054,Z3124,Z3124⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4392 u93 93) u109 109),(R (R Z7256 u28 28) u75 75),(R u71 Z327 71)⟩,⟨(R Z1469 u30 30),(R (R Z5141 u20 20) u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2318,(R Z5544 u93 93),Z2318,Z2318⟩,⟨Z3413,(R Z6256 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z4636 u109 109) u117 117),(R Z7734 u28 28),(R (R Z651 u93 93) u109 109)⟩,⟨Z1740,Z5236,Z1740,Z1740⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z5662 u127 127),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3642,Z6500,Z3642,Z3642⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4802,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R (R Z5339 u90 90) u93 93) u127 127),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u120 (R u104 Z2924 104) 120),(R Z5826 u109 109),(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩,⟨Z3862,Z6717,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4200 u93 93),(R Z7020 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u120 Z1217 120),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u107 Z2223 107),Z5468,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u126 Z3205 126),(R Z6094 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4431,(R Z7502 u28 28),(R u65 Z421 65)⟩,⟨Z1579,(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),Z1579,Z1579⟩,⟨Z2401,(R (R Z5573 u93 93) u117 117),Z2401,Z2401⟩,⟨Z3493,(R Z6363 u28 28),Z3493,Z3493⟩⟩,⟨⟨(R u7 Z716 7),Z4702,(R Z7755 u28 28),(R u7 Z716 7)⟩,⟨Z1761,(R Z5257 u127 127),Z1761,Z1761⟩,⟨Z2655,(R Z5701 u127 127),Z2655,Z2655⟩,⟨Z3710,(R Z6548 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R Z968 u84 84),Z4828,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1977,(R Z5366 u90 90),Z1977,Z1977⟩,⟨(R u121 Z2951 121),(R Z5856 u127 127),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3885,(R Z6755 u75 75),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4019 u109 109),(R Z6841 u28 28),(R u1 Z14 1)⟩,⟨Z1082,(R Z4860 u109 109),Z1082,Z1082⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z5406 u90 90),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z5980,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4307 u90 90),(R (R Z7135 u28 28) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1359,(R (R (R (R Z5107 u20 20) u84 84) u93 93) u109 109),Z1359,Z1359⟩,⟨(R Z2266 u43 43),(R (R Z5505 u117 117) u127 127),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3323,Z6154,Z3323,Z3323⟩⟩,⟨⟨(R Z515 u43 43),Z4508,(R Z7610 u116 116),(R Z515 u43 43)⟩,⟨(R u80 Z1644 80),(R Z5196 u90 90),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u80 Z2493 80),Z5606,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3563,(R Z6411 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u80 (R u78 Z800 78) 80),(R (R (R Z4764 u20 20) u84 84) u117 117),Z7831,(R u80 (R u78 Z800 78) 80)⟩,⟨Z1822,Z5293,Z1822,Z1822⟩,⟨Z2732,Z5741,Z2732,Z2732⟩,⟨Z3776,Z6604,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4134 u20 20) u84 84) u93 93),Z6885,(R u65 Z30 65)⟩,⟨Z1129,(R Z4890 u117 117),Z1129,Z1129⟩,⟨Z2140,(R Z5429 u93 93),Z2140,Z2140⟩,⟨Z3079,(R Z6022 u116 116),Z3079,Z3079⟩⟩,⟨⟨(R u7 Z304 7),Z4350,(R Z7203 u75 75),(R u7 Z304 7)⟩,⟨Z1427,(R (R (R Z5126 u20 20) u84 84) u127 127),Z1427,Z1427⟩,⟨Z2285,(R (R Z5528 u93 93) u117 117),Z2285,Z2285⟩,⟨Z3372,(R Z6218 u75 75),Z3372,Z3372⟩⟩,⟨⟨(R u80 Z589 80),Z4570,(R Z7676 u116 116),(R u80 Z589 80)⟩,⟨(R u65 Z1700 65),(R Z5222 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),(R Z5639 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3609,(R Z6456 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z854 65),(R Z4787 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z1862 104),(R Z5320 u90 90),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2837,(R Z5773 u127 127),Z2837,Z2837⟩,⟨Z3823,Z6658,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4170 u20 20) u84 84),(R Z6906 u75 75),(R u65 Z62 65)⟩,⟨(R u71 Z1169 71),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2175,Z5452,Z2175,Z2175⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6062 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4406 u93 93) u117 117),(R Z7274 u75 75),(R u71 Z331 71)⟩,⟨(R u126 Z1541 126),(R (R Z5146 u20 20) u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2351 62),(R (R Z5550 u93 93) u127 127),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3424,Z6272,Z3424,Z3424⟩⟩,⟨⟨(R u80 (R u78 Z682 78) 80),(R (R Z4646 u109 109) u127 127),(R Z7740 u28 28),(R u80 (R u78 Z682 78) 80)⟩,⟨Z1746,Z5241,Z1746,Z1746⟩,⟨Z2617,Z5670,Z2617,Z2617⟩,⟨Z3649,Z6518,Z3649,Z3649⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z4807,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1929,(R (R Z5344 u90 90) u109 109),Z1929,Z1929⟩,⟨(R u57 Z2939 57),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3868,Z6724,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4239 u117 117),(R Z7046 u75 75),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z5088 u20 20) u84 84) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 (R Z2238 u75 75) 107),(R Z5481 u109 109),(R u107 (R Z2238 u75 75) 107),(R u107 (R Z2238 u75 75) 107)⟩,⟨Z3229,(R Z6104 u75 75),Z3229,Z3229⟩⟩,⟨⟨(R Z436 u75 75),Z4450,(R Z7520 u116 116),(R Z436 u75 75)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5173 u20 20) u84 84),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2423 u43 43),(R (R Z5580 u93 93) u127 127),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3501,Z6370,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4719 u117 117) u127 127),(R Z7763 u28 28),(R u7 Z723 7)⟩,⟨Z1765,Z5262,Z1765,Z1765⟩,⟨(R Z2660 u116 116),Z5710,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3729,(R Z6560 u28 28),Z3729,Z3729⟩⟩,⟨⟨Z1030,(R Z4834 u117 117),Z1030,Z1030⟩,⟨(R u7 Z1995 7),(R Z5371 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2955 121),(R Z5864 u117 117),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z3980 u20 20) u84 84),(R (R Z6762 u75 75) u116 116),(R (R Z3980 u20 20) u84 84),(R (R Z3980 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4026,(R (R Z6846 u28 28) u116 116),(R u1 Z18 1)⟩,⟨(R Z1098 u30 30),(R Z4864 u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u120 (R u104 Z2070 104) 120),(R (R Z5413 u90 90) u117 117),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u57 Z3020 57),(R Z5990 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4313 u93 93),Z7145,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1365 u28 28),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2272 107),(R Z5511 u93 93),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3328,Z6168,Z3328,Z3328⟩⟩,⟨⟨Z546,(R Z4524 u109 109),(R Z7630 u116 116),Z546⟩,⟨(R u80 Z1652 80),(R Z5201 u90 90),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u80 Z2499 80),(R Z5613 u117 117),(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3569,Z6422,Z3569,Z3569⟩⟩,⟨⟨(R u1 Z817 1),(R Z4770 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1832,(R Z5299 u117 117),Z1832,Z1832⟩,⟨Z2741,(R Z5748 u117 117),Z2741,Z2741⟩,⟨Z3783,Z6620,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4140 u20 20) u84 84),Z6890,(R u65 Z34 65)⟩,⟨(R u7 Z1139 7),(R Z4903 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2147,Z5433,Z2147,Z2147⟩,⟨(R (R Z3097 u28 28) u64 64),Z6030,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4366 u127 127),(R Z7227 u75 75),(R u7 Z311 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5131 u20 20) u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2300,(R (R Z5534 u93 93) u109 109),Z2300,Z2300⟩,⟨Z3378,(R (R Z6228 u75 75) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R Z596 u75 75),Z4584,(R Z7694 u28 28),(R Z596 u75 75)⟩,⟨Z1712,(R (R Z5227 u93 93) u109 109),Z1712,Z1712⟩,⟨Z2570,(R Z5646 u127 127),Z2570,Z2570⟩,⟨Z3614,Z6472,Z3614,Z3614⟩⟩,⟨⟨Z869,(R Z4792 u90 90),Z869,Z869⟩,⟨Z1879,(R (R Z5327 u90 90) u93 93),Z1879,Z1879⟩,⟨(R Z2850 u56 56),(R Z5782 u127 127),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3833,Z6672,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4176 u20 20) u84 84) u117 117),(R Z6972 u28 28),(R u65 Z66 65)⟩,⟨(R u71 Z1175 71),(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2185,Z5457,Z2185,Z2185⟩,⟨(R u62 Z3191 62),Z6070,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4415 u93 93),(R (R Z7290 u75 75) u116 116),(R u7 Z337 7)⟩,⟨Z1554,(R (R Z5151 u20 20) u84 84),Z1554,Z1554⟩,⟨(R u62 Z2362 62),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3430,Z6292,Z3430,Z3430⟩⟩,⟨⟨(R u80 (R u78 Z690 78) 80),(R Z4660 u117 117),(R Z7745 u28 28),(R u80 (R u78 Z690 78) 80)⟩,⟨Z1753,(R Z5246 u127 127),Z1753,Z1753⟩,⟨Z2623,(R (R Z5683 u109 109) u117 117),Z2623,Z2623⟩,⟨Z3671,(R Z6528 u116 116),Z3671,Z3671⟩⟩,⟨⟨(R Z942 u20 20),(R Z4813 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1949,(R Z5353 u90 90),Z1949,Z1949⟩,⟨(R u57 Z2943 57),Z5841,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3876,(R Z6738 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z159,(R Z4254 u90 90),(R Z7097 u28 28),Z159⟩,⟨(R u57 Z1248 57),(R (R Z5092 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,(R Z5486 u109 109),Z2242,Z2242⟩,⟨(R Z3234 u64 64),Z6120,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4466 u127 127),(R Z7568 u28 28),(R Z461 u14 14)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5178 u20 20) u84 84),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2454,Z5588,Z2454,Z2454⟩,⟨Z3517,Z6378,Z3517,Z3517⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z4751 u20 20) u84 84),(R (R Z7768 u28 28) u116 116),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1789 u43 43),(R Z5267 u127 127),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2664 u116 116),(R Z5716 u127 127),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3737,(R Z6568 u28 28),Z3737,Z3737⟩⟩,⟨⟨Z1044,(R Z4841 u109 109),Z1044,Z1044⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5376 u90 90),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2959 121),Z5910,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z3990,Z6795,Z3990,Z3990⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3999,Z6818,(R u1 Z4 1)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4847,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2019 71),(R (R Z5392 u90 90) u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2964 121),Z5958,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z166 u20 20),(R Z4275 u90 90),Z7107,(R Z166 u20 20)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5098 u20 20) u84 84) u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2257,Z5492,Z2257,Z2257⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6132 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u78 Z473 78),Z4486,(R Z7591 u28 28),(R u78 Z473 78)⟩,⟨(R u80 Z1635 80),(R (R Z5185 u20 20) u84 84),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R (R (R Z2479 u16 16) u40 40) u64 64),(R Z5597 u127 127),(R (R (R Z2479 u16 16) u40 40) u64 64),(R (R (R Z2479 u16 16) u40 40) u64 64)⟩,⟨Z3525,(R Z6394 u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u80 (R u78 Z787 78) 80),(R (R Z4756 u20 20) u84 84),(R Z7813 u116 116),(R u80 (R u78 Z787 78) 80)⟩,⟨(R u107 Z1799 107),(R Z5276 u127 127),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2680,(R (R Z5731 u109 109) u127 127),Z2680,Z2680⟩,⟨Z3754,Z6586,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4122 u20 20) u84 84),Z6859,(R u65 Z23 65)⟩,⟨Z1114,(R Z4881 u109 109),Z1114,Z1114⟩,⟨(R Z2105 u43 43),(R Z5420 u93 93),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u121 Z3046 121),Z6002,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z269 u14 14),Z4322,(R Z7156 u116 116),(R Z269 u14 14)⟩,⟨(R Z1388 u75 75),(R (R Z5117 u20 20) u84 84),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u107 Z2277 107),(R (R Z5517 u93 93) u117 117),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3341,(R (R Z6194 u28 28) u75 75),Z3341,Z3341⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4548,(R Z7646 u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u1 Z1668 1),Z5211,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2518 57),(R (R Z5628 u109 109) u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3579,Z6440,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z840 65),Z4778,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1846,(R Z5306 u127 127),Z1846,Z1846⟩,⟨(R u62 Z2780 62),(R Z5763 u109 109),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3803,Z6632,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4152 u20 20) u84 84),Z6895,(R u1 Z39 1)⟩,⟨(R u7 Z1148 7),(R (R Z5061 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2160,(R Z5439 u117 117),Z2160,Z2160⟩,⟨Z3120,Z6046,Z3120,Z3120⟩⟩,⟨⟨(R u71 Z324 71),(R Z4384 u93 93),(R (R Z7251 u28 28) u75 75),(R u71 Z324 71)⟩,⟨Z1459,(R (R (R Z5137 u20 20) u84 84) u127 127),Z1459,Z1459⟩,⟨Z2310,(R Z5540 u93 93),Z2310,Z2310⟩,⟨Z3388,Z6248,Z3388,Z3388⟩⟩,⟨⟨(R Z623 u14 14),(R Z4630 u109 109),(R Z7716 u116 116),(R Z623 u14 14)⟩,⟨Z1734,(R Z5233 u93 93),Z1734,Z1734⟩,⟨Z2585,Z5656,Z2585,Z2585⟩,⟨Z3632,Z6492,Z3632,Z3632⟩⟩,⟨⟨Z897,(R Z4799 u93 93),Z897,Z897⟩,⟨Z1897,(R (R Z5333 u90 90) u93 93),Z1897,Z1897⟩,⟨(R u120 (R u104 Z2912 104) 120),(R Z5821 u109 109),(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩,⟨Z3859,Z6708,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4192 u90 90),(R Z6997 u28 28),(R u65 Z71 65)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R (R (R Z5080 u20 20) u84 84) u90 90) u109 109),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u107 Z2217 107),(R Z5463 u127 127),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u126 Z3200 126),Z6086,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4422,(R Z7361 u28 28),(R u1 Z396 1)⟩,⟨Z1574,(R (R (R Z5165 u20 20) u84 84) u109 109),Z1574,Z1574⟩,⟨(R u126 Z2391 126),(R (R Z5568 u93 93) u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3446,Z6358,Z3446,Z3446⟩⟩,⟨⟨(R u78 Z696 78),Z4687,(R Z7751 u28 28),(R u78 Z696 78)⟩,⟨Z1758,Z5253,Z1758,Z1758⟩,⟨Z2634,(R Z5694 u117 117),Z2634,Z2634⟩,⟨Z3703,(R Z6540 u28 28),Z3703,Z3703⟩⟩,⟨⟨(R Z964 u84 84),(R Z4820 u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z1961 104),(R (R Z5362 u90 90) u127 127),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u57 Z2948 57),(R Z5848 u117 117),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3881,Z6745,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4010,Z6835,(R u1 Z10 1)⟩,⟨Z1077,Z4853,Z1077,Z1077⟩,⟨(R u104 Z2058 104),(R Z5397 u90 90),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z5968,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4291 u90 90),(R Z7128 u28 28),(R Z191 u84 84)⟩,⟨Z1352,(R (R (R Z5103 u20 20) u84 84) u93 93),Z1352,Z1352⟩,⟨Z2261,(R Z5498 u127 127),Z2261,Z2261⟩,⟨Z3320,Z6142,Z3320,Z3320⟩⟩,⟨⟨(R Z490 u90 90),(R Z4498 u117 117),(R Z7596 u28 28),(R Z490 u90 90)⟩,⟨(R u80 Z1640 80),(R (R (R Z5192 u20 20) u84 84) u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u104 (R u80 Z2489 80) 104),Z5602,(R u104 (R u80 Z2489 80) 104),(R u104 (R u80 Z2489 80) 104)⟩,⟨Z3546,Z6408,Z3546,Z3546⟩⟩,⟨⟨(R u80 Z794 80),(R (R Z4761 u20 20) u84 84),Z7827,(R u80 Z794 80)⟩,⟨Z1818,(R Z5290 u109 109),Z1818,Z1818⟩,⟨Z2723,Z5736,Z2723,Z2723⟩,⟨Z3760,(R Z6596 u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z6879 u116 116),(R u65 Z27 65)⟩,⟨(R Z1126 u118 118),Z4887,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5425 u93 93),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z3059 121),Z6014,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4340 u109 109),(R Z7172 u116 116),(R u78 Z291 78)⟩,⟨(R Z1392 u75 75),(R (R Z5122 u20 20) u84 84),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2281,(R (R Z5524 u93 93) u109 109),Z2281,Z2281⟩,⟨Z3355,(R Z6204 u75 75),Z3355,Z3355⟩⟩,⟨⟨Z586,(R Z4560 u109 109),(R Z7651 u28 28),Z586⟩,⟨(R u65 Z1694 65),Z5216,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),Z5633,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3594,Z6450,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z849 65),(R Z4783 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z1855 104),(R Z5315 u90 90),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u62 Z2792 62),Z5769,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3809,(R Z6648 u116 116),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4164 u20 20) u84 84),Z6900,(R u1 Z43 1)⟩,⟨(R u71 Z1163 71),(R (R Z5066 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2167,(R Z5446 u109 109),Z2167,Z2167⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6056,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4396 u93 93),(R Z7261 u75 75),(R u71 Z328 71)⟩,⟨(R Z1470 u30 30),(R (R Z5142 u20 20) u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2319,(R Z5545 u93 93),Z2319,Z2319⟩,⟨Z3417,Z6260,Z3417,Z3417⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R Z4643 u109 109),(R Z7735 u28 28),(R u80 (R u78 Z679 78) 80)⟩,⟨Z1741,Z5237,Z1741,Z1741⟩,⟨(R Z2611 u118 118),Z5665,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3644,Z6504,Z3644,Z3644⟩⟩,⟨⟨(R Z913 u84 84),Z4803,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5340 u90 90),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R (R Z5828 u109 109) u117 117),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,⟨Z3863,Z6719,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4206,(R Z7032 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u120 Z1223 120),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u107 Z2226 107),(R Z5469 u117 117),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3206 126),Z6098,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4443,Z7506,(R u65 Z422 65)⟩,⟨Z1584,(R (R (R Z5170 u20 20) u84 84) u109 109),Z1584,Z1584⟩,⟨Z2404,(R (R Z5576 u93 93) u127 127),Z2404,Z2404⟩,⟨Z3495,(R Z6364 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z719 7),(R Z4708 u127 127),(R Z7756 u28 28),(R u7 Z719 7)⟩,⟨Z1762,Z5258,Z1762,Z1762⟩,⟨Z2656,(R (R Z5704 u117 117) u127 127),Z2656,Z2656⟩,⟨Z3712,(R Z6554 u28 28),Z3712,Z3712⟩⟩,⟨⟨Z969,(R Z4830 u109 109),Z969,Z969⟩,⟨(R u7 Z1990 7),(R Z5367 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),(R Z5858 u117 117),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3886,(R Z6757 u75 75),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4020 u109 109),(R Z6842 u28 28),(R u1 Z15 1)⟩,⟨Z1083,Z4861,Z1083,Z1083⟩,⟨(R u120 (R u104 Z2064 104) 120),(R (R Z5407 u90 90) u127 127),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z5982,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4308 u90 90),Z7138,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1360,(R (R (R Z5108 u20 20) u84 84) u93 93),Z1360,Z1360⟩,⟨(R u107 Z2269 107),(R Z5508 u127 127),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3324,Z6160,Z3324,Z3324⟩⟩,⟨⟨(R Z517 u43 43),(R Z4510 u127 127),Z7614,(R Z517 u43 43)⟩,⟨(R u80 Z1649 80),(R Z5197 u90 90),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u104 (R u80 Z2495 80) 104),(R Z5609 u109 109),(R u104 (R u80 Z2495 80) 104),(R u104 (R u80 Z2495 80) 104)⟩,⟨Z3564,(R Z6412 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u80 (R Z809 u72 72) 80),(R (R Z4766 u20 20) u84 84),(R Z7852 u116 116),(R u80 (R Z809 u72 72) 80)⟩,⟨Z1826,(R Z5294 u117 117),Z1826,Z1826⟩,⟨Z2735,(R Z5742 u127 127),Z2735,Z2735⟩,⟨Z3778,Z6608,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4135 u20 20) u84 84) u93 93),Z6887,(R u65 Z31 65)⟩,⟨(R u7 Z1132 7),(R Z4893 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2141,(R (R Z5430 u93 93) u127 127),Z2141,Z2141⟩,⟨(R Z3092 u64 64),(R Z6024 u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4356 u117 117),(R Z7204 u75 75),(R u7 Z305 7)⟩,⟨Z1430,(R (R Z5127 u20 20) u84 84),Z1430,Z1430⟩,⟨Z2294,(R Z5530 u93 93),Z2294,Z2294⟩,⟨Z3373,(R Z6220 u75 75),Z3373,Z3373⟩⟩,⟨⟨(R u80 Z590 80),(R Z4575 u117 117),(R Z7683 u116 116),(R u80 Z590 80)⟩,⟨(R u65 Z1701 65),(R Z5223 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2556 u117 117),Z5641,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3610,Z6460,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z856 65),(R Z4788 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1868 u116 116),(R Z5321 u90 90),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2839,(R Z5775 u117 117),Z2839,Z2839⟩,⟨Z3824,Z6660,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4171 u20 20) u84 84),Z6953,(R u65 Z63 65)⟩,⟨(R u71 Z1171 71),(R (R Z5071 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2177,(R Z5453 u127 127),Z2177,Z2177⟩,⟨(R u62 Z3181 62),(R Z6064 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4407 u93 93) u117 117),(R Z7275 u75 75),(R u71 Z332 71)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R (R Z5147 u20 20) u84 84) u127 127),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u62 Z2354 62),(R (R Z5559 u93 93) u109 109),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3425,Z6280,Z3425,Z3425⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4647 u109 109) u127 127),(R Z7741 u28 28),(R u78 Z683 78)⟩,⟨Z1749,Z5242,Z1749,Z1749⟩,⟨Z2619,(R Z5671 u127 127),Z2619,Z2619⟩,⟨Z3651,Z6520,Z3651,Z3651⟩⟩,⟨⟨Z917,Z4808,Z917,Z917⟩,⟨Z1931,(R Z5345 u90 90),Z1931,Z1931⟩,⟨(R u57 Z2940 57),(R (R Z5837 u109 109) u127 127),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3873,Z6727,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4240 u117 117),(R (R Z7051 u75 75) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 Z1242 57),(R (R Z5089 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 (R Z2239 u75 75) 107),(R Z5482 u109 109),(R u107 (R Z2239 u75 75) 107),(R u107 (R Z2239 u75 75) 107)⟩,⟨Z3231,Z6106,Z3231,Z3231⟩⟩,⟨⟨Z440,(R Z4455 u117 117),(R Z7522 u28 28),Z440⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R (R Z5174 u20 20) u84 84) u117 117),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2427 u43 43),(R (R Z5582 u93 93) u117 117),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3503,Z6372,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z725 7),(R Z4730 u127 127),(R (R Z7764 u28 28) u116 116),(R u7 Z725 7)⟩,⟨Z1768,Z5263,Z1768,Z1768⟩,⟨(R Z2661 u116 116),Z5711,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3732,(R (R Z6562 u28 28) u116 116),Z3732,Z3732⟩⟩,⟨⟨Z1032,(R Z4837 u127 127),Z1032,Z1032⟩,⟨(R u7 Z1996 7),(R (R Z5372 u90 90) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2956 121),(R (R Z5871 u117 117) u127 127),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3984,(R Z6769 u28 28),Z3984,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4030,(R Z6847 u28 28),(R u65 Z19 65)⟩,⟨Z1103,Z4866,Z1103,Z1103⟩,⟨(R u120 (R u104 Z2073 104) 120),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u57 Z3022 57),(R Z5992 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4314 u93 93),(R Z7150 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1369,(R (R (R Z5113 u20 20) u84 84) u93 93),Z1369,Z1369⟩,⟨(R u107 Z2273 107),(R (R Z5513 u93 93) u109 109),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3331,(R Z6172 u75 75),Z3331,Z3331⟩⟩,⟨⟨Z548,Z4528,Z7631,Z548⟩,⟨Z1654,(R Z5202 u90 90),Z1654,Z1654⟩,⟨(R u104 (R u80 Z2500 80) 104),Z5615,(R u104 (R u80 Z2500 80) 104),(R u104 (R u80 Z2500 80) 104)⟩,⟨Z3570,Z6424,Z3570,Z3570⟩⟩,⟨⟨(R u1 Z819 1),Z4771,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1833,Z5301,Z1833,Z1833⟩,⟨Z2743,(R (R Z5749 u117 117) u127 127),Z2743,Z2743⟩,⟨Z3789,(R Z6622 u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4142 u20 20) u84 84),(R Z6891 u28 28),Z35⟩,⟨(R u7 Z1141 7),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2149,(R Z5435 u109 109),Z2149,Z2149⟩,⟨Z3107,Z6032,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z314 7),(R Z4370 u93 93),(R (R Z7238 u28 28) u75 75),(R u7 Z314 7)⟩,⟨(R Z1443 u90 90),(R (R Z5132 u20 20) u84 84),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2302,(R Z5535 u93 93),Z2302,Z2302⟩,⟨Z3382,(R Z6232 u75 75),Z3382,Z3382⟩⟩,⟨⟨Z599,(R Z4586 u127 127),(R (R Z7695 u28 28) u116 116),Z599⟩,⟨Z1723,(R Z5228 u93 93),Z1723,Z1723⟩,⟨Z2576,(R Z5648 u117 117),Z2576,Z2576⟩,⟨Z3615,Z6478,Z3615,Z3615⟩⟩,⟨⟨Z873,(R Z4793 u90 90),Z873,Z873⟩,⟨Z1885,(R (R Z5328 u90 90) u93 93),Z1885,Z1885⟩,⟨Z2851,(R Z5784 u117 117),Z2851,Z2851⟩,⟨Z3835,Z6692,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4182 u20 20) u84 84),(R Z6980 u116 116),(R u65 Z67 65)⟩,⟨Z1177,(R (R (R Z5075 u20 20) u84 84) u90 90),Z1177,Z1177⟩,⟨Z2186,Z5458,Z2186,Z2186⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6074,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4416 u93 93),(R Z7322 u28 28),(R u7 Z340 7)⟩,⟨Z1557,(R (R Z5152 u20 20) u84 84),Z1557,Z1557⟩,⟨(R u62 Z2365 62),(R (R Z5564 u93 93) u109 109),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3434,Z6350,Z3434,Z3434⟩⟩,⟨⟨(R u80 (R u78 Z691 78) 80),Z4666,(R (R Z7746 u28 28) u116 116),(R u80 (R u78 Z691 78) 80)⟩,⟨Z1754,Z5247,Z1754,Z1754⟩,⟨Z2626,(R (R Z5686 u109 109) u127 127),Z2626,Z2626⟩,⟨Z3672,Z6532,Z3672,Z3672⟩⟩,⟨⟨Z943,(R Z4814 u93 93),Z943,Z943⟩,⟨(R Z1950 u40 40),(R (R Z5355 u90 90) u109 109),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u57 Z2944 57),(R Z5842 u127 127),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3877,Z6739,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4256 u90 90),Z7098,(R Z162 u20 20)⟩,⟨(R u121 Z1276 121),(R (R (R Z5094 u20 20) u84 84) u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2253,(R (R Z5487 u109 109) u127 127),Z2253,Z2253⟩,⟨(R Z3235 u64 64),Z6122,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4467 u127 127),(R Z7578 u28 28),(R Z462 u14 14)⟩,⟨Z1606,(R (R (R Z5179 u20 20) u84 84) u117 117),Z1606,Z1606⟩,⟨Z2455,(R Z5590 u109 109),Z2455,Z2455⟩,⟨Z3519,Z6380,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4752 u20 20) u84 84) u90 90),(R Z7780 u116 116),(R u71 Z745 71)⟩,⟨(R Z1790 u43 43),Z5270,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2665,(R Z5725 u109 109),Z2665,Z2665⟩,⟨Z3738,Z6570,Z3738,Z3738⟩⟩,⟨⟨Z1046,Z4842,Z1046,Z1046⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5380 u90 90),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2960 121),Z5923,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z3992,(R Z6796 u28 28),Z3992,Z3992⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4002,(R Z6819 u28 28),(R u1 Z5 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4848 u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2021 71),(R (R (R Z5393 u90 90) u109 109) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2965,Z5960,Z2965,Z2965⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z4283 u90 90) u109 109),(R Z7116 u116 116),(R (R Z188 u72 72) u84 84)⟩,⟨(R Z1312 u28 28),(R (R Z5100 u20 20) u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2258,(R Z5493 u127 127),Z2258,Z2258⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6134,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u78 Z479 78),Z4488,(R Z7593 u28 28),(R u78 Z479 78)⟩,⟨Z1637,(R (R (R Z5186 u20 20) u84 84) u127 127),Z1637,Z1637⟩,⟨(R (R (R Z2480 u16 16) u40 40) u64 64),Z5598,(R (R (R Z2480 u16 16) u40 40) u64 64),(R (R (R Z2480 u16 16) u40 40) u64 64)⟩,⟨Z3530,Z6398,Z3530,Z3530⟩⟩,⟨⟨(R u80 (R u78 Z788 78) 80),(R (R Z4757 u20 20) u84 84),(R Z7817 u116 116),(R u80 (R u78 Z788 78) 80)⟩,⟨(R u107 Z1805 107),(R Z5285 u109 109),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2689 u20 20) u56 56),Z5732,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3756,Z6588,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4123 u20 20) u84 84),Z6863,(R u65 Z24 65)⟩,⟨Z1119,Z4883,Z1119,Z1119⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5421 u93 93),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6004,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z270,Z4326,Z7157,Z270⟩,⟨Z1389,(R (R (R Z5119 u20 20) u84 84) u109 109),Z1389,Z1389⟩,⟨(R u107 Z2278 107),(R Z5519 u93 93),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3351,(R (R Z6196 u28 28) u75 75),Z3351,Z3351⟩⟩,⟨⟨(R u80 Z583 80),(R Z4551 u127 127),(R Z7648 u28 28),(R u80 Z583 80)⟩,⟨(R u1 Z1672 1),Z5212,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2521 57),(R Z5630 u109 109),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3589,(R Z6442 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z843 65),Z4779,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1848,(R Z5308 u117 117),Z1848,Z1848⟩,⟨(R u62 Z2781 62),(R (R Z5764 u109 109) u117 117),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3805,Z6638,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4158 u20 20) u84 84) u109 109),Z6897,(R u1 Z40 1)⟩,⟨(R u7 Z1149 7),(R (R Z5062 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2161,Z5441,Z2161,Z2161⟩,⟨(R Z3121 u116 116),Z6048,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4390 u93 93) u109 109),(R (R Z7253 u28 28) u75 75),(R u71 Z325 71)⟩,⟨Z1461,(R (R Z5138 u20 20) u84 84),Z1461,Z1461⟩,⟨Z2313,(R (R Z5541 u93 93) u127 127),Z2313,Z2313⟩,⟨Z3390,Z6252,Z3390,Z3390⟩⟩,⟨⟨Z625,(R Z4632 u109 109),(R Z7728 u116 116),Z625⟩,⟨Z1735,(R (R Z5234 u93 93) u127 127),Z1735,Z1735⟩,⟨Z2596,Z5657,Z2596,Z2596⟩,⟨Z3633,(R Z6494 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z909,Z4800,Z909,Z909⟩,⟨(R Z1919 u109 109),(R (R Z5334 u90 90) u93 93),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u120 Z2913 120),(R (R Z5822 u109 109) u127 127),(R u120 Z2913 120),(R u120 Z2913 120)⟩,⟨Z3860,(R Z6712 u116 116),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z87,Z4196,(R (R Z6999 u28 28) u116 116),Z87⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R (R Z5081 u20 20) u84 84) u90 90),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u107 Z2220 107),Z5466,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u126 Z3202 126),Z6090,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4426,Z7367,(R u1 Z398 1)⟩,⟨Z1577,(R (R (R Z5166 u20 20) u84 84) u109 109),Z1577,Z1577⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z5570 u93 93),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3447,Z6360,Z3447,Z3447⟩⟩,⟨⟨(R u78 Z703 78),(R Z4691 u127 127),(R (R Z7752 u28 28) u116 116),(R u78 Z703 78)⟩,⟨Z1759,(R Z5254 u117 117),Z1759,Z1759⟩,⟨Z2635,Z5696,Z2635,Z2635⟩,⟨Z3707,(R Z6542 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4825 u93 93) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z1963 104),(R Z5363 u90 90),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2949 121),(R (R Z5849 u117 117) u127 127),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3882,(R Z6746 u116 116),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4012,(R Z6839 u28 28),(R u1 Z12 1)⟩,⟨Z1079,Z4854,Z1079,Z1079⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z5398 u90 90),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z5974,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R Z4296 u90 90),(R Z7130 u28 28),(R (R Z192 u72 72) u84 84)⟩,⟨Z1353,(R (R (R Z5104 u20 20) u84 84) u93 93),Z1353,Z1353⟩,⟨Z2262,(R Z5499 u117 117),Z2262,Z2262⟩,⟨Z3321,Z6144,Z3321,Z3321⟩⟩,⟨⟨Z499,(R Z4499 u117 117),Z7598,Z499⟩,⟨(R u80 Z1642 80),(R (R Z5194 u90 90) u93 93),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u80 Z2490 80),Z5603,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3547,(R Z6409 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u80 (R u78 Z796 78) 80),(R (R Z4762 u20 20) u84 84),(R Z7828 u116 116),(R u80 (R u78 Z796 78) 80)⟩,⟨Z1820,(R (R Z5291 u109 109) u127 127),Z1820,Z1820⟩,⟨Z2729,(R Z5737 u127 127),Z2729,Z2729⟩,⟨Z3762,Z6600,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z6881 u116 116),(R u65 Z28 65)⟩,⟨(R Z1127 u118 118),(R Z4888 u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5426 u93 93),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6016,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u78 Z293 78),Z4344,(R Z7179 u75 75),(R u78 Z293 78)⟩,⟨(R Z1393 u75 75),(R (R (R Z5123 u20 20) u84 84) u117 117),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2282,(R Z5525 u93 93),Z2282,Z2282⟩,⟨Z3357,(R Z6208 u75 75),Z3357,Z3357⟩⟩,⟨⟨Z587,Z4562,Z7654,Z587⟩,⟨(R u65 Z1695 65),Z5217,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),(R Z5634 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3596,Z6452,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z851 65),(R Z4784 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 Z1857 104),(R Z5317 u90 90),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2825,(R Z5770 u117 117),Z2825,Z2825⟩,⟨Z3818,Z6650,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4165 u20 20) u84 84),(R Z6903 u75 75),(R u1 Z44 1)⟩,⟨(R u71 Z1165 71),(R (R Z5067 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2171,Z5447,Z2171,Z2171⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6058,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4399 u93 93),(R Z7262 u75 75),(R u71 Z329 71)⟩,⟨(R Z1471 u30 30),(R (R Z5143 u20 20) u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2320,(R (R Z5547 u93 93) u117 117),Z2320,Z2320⟩,⟨Z3420,Z6264,Z3420,Z3420⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R Z4644 u109 109),(R Z7737 u28 28),(R u80 (R u78 Z680 78) 80)⟩,⟨Z1743,(R Z5239 u109 109),Z1743,Z1743⟩,⟨(R (R Z2612 u116 116) u118 118),Z5666,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3645,Z6508,Z3645,Z3645⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4805 u109 109),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5341 u90 90),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z2936 57),(R (R Z5831 u109 109) u127 127),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3864,Z6720,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4216,(R (R Z7043 u28 28) u75 75),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R (R Z5086 u20 20) u84 84) u90 90),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u107 Z2236 107),Z5471,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 Z3209 126),Z6100,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4446,(R Z7510 u116 116),(R u65 Z430 65)⟩,⟨Z1585,(R (R (R (R Z5171 u20 20) u84 84) u109 109) u127 127),Z1585,Z1585⟩,⟨Z2415,(R (R Z5577 u93 93) u117 117),Z2415,Z2415⟩,⟨Z3498,Z6366,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z720 7),(R Z4715 u117 117),(R (R Z7757 u28 28) u116 116),(R u7 Z720 7)⟩,⟨Z1763,(R Z5260 u109 109),Z1763,Z1763⟩,⟨Z2658,(R Z5707 u127 127),Z2658,Z2658⟩,⟨Z3713,(R Z6555 u28 28),Z3713,Z3713⟩⟩,⟨⟨Z1023,Z4831,Z1023,Z1023⟩,⟨(R u7 Z1992 7),(R Z5368 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),(R (R Z5859 u117 117) u127 127),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3895,(R Z6760 u75 75),Z3895,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4022,(R Z6844 u28 28),(R u1 Z16 1)⟩,⟨Z1088,Z4862,Z1088,Z1088⟩,⟨(R u104 Z2067 104),(R Z5410 u90 90),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3018,Z5984,Z3018,Z3018⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4311 u90 90) u127 127),Z7141,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1363 u28 28),(R (R (R Z5109 u20 20) u84 84) u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2270 107),(R Z5509 u93 93),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3325,(R Z6162 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R Z518 u43 43),(R Z4511 u127 127),Z7615,(R Z518 u43 43)⟩,⟨Z1650,(R Z5198 u90 90),Z1650,Z1650⟩,⟨(R u104 Z2497 104),Z5610,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3566,Z6416,Z3566,Z3566⟩⟩,⟨⟨Z811,(R (R (R Z4767 u20 20) u84 84) u127 127),Z811,Z811⟩,⟨Z1827,Z5296,Z1827,Z1827⟩,⟨Z2738,(R Z5743 u117 117),Z2738,Z2738⟩,⟨Z3780,Z6614,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4136 u20 20) u84 84) u93 93),Z6888,(R u65 Z32 65)⟩,⟨(R u7 Z1135 7),Z4896,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2143,Z5431,Z2143,Z2143⟩,⟨(R (R Z3093 u28 28) u64 64),Z6026,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),Z4362,(R (R Z7217 u28 28) u75 75),(R u7 Z306 7)⟩,⟨Z1439,(R (R Z5128 u20 20) u84 84),Z1439,Z1439⟩,⟨Z2297,(R (R Z5531 u93 93) u127 127),Z2297,Z2297⟩,⟨Z3375,(R Z6224 u75 75),Z3375,Z3375⟩⟩,⟨⟨(R u80 Z591 80),(R Z4576 u117 117),(R Z7688 u28 28),(R u80 Z591 80)⟩,⟨(R u65 Z1704 65),(R Z5224 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,(R Z5642 u127 127),Z2560,Z2560⟩,⟨Z3611,Z6462,Z3611,Z3611⟩⟩,⟨⟨Z859,(R Z4789 u90 90),Z859,Z859⟩,⟨Z1871,(R Z5325 u90 90),Z1871,Z1871⟩,⟨(R Z2848 u56 56),Z5777,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3825,Z6664,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4172 u20 20) u84 84),(R Z6957 u116 116),(R u65 Z64 65)⟩,⟨(R u71 Z1172 71),(R (R (R Z5072 u20 20) u84 84) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2180,Z5454,Z2180,Z2180⟩,⟨(R u62 Z3182 62),Z6066,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R (R Z4408 u93 93) u117 117),(R (R Z7276 u75 75) u116 116),(R (R u71 Z333 71) u72 72)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R (R Z5149 u20 20) u84 84) u109 109),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u62 Z2356 62),(R (R Z5560 u93 93) u109 109),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3427,Z6284,Z3427,Z3427⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4648 u109 109) u127 127),(R Z7742 u28 28),(R u78 Z684 78)⟩,⟨Z1750,(R Z5243 u117 117),Z1750,Z1750⟩,⟨Z2620,(R Z5681 u109 109),Z2620,Z2620⟩,⟨Z3663,Z6524,Z3663,Z3663⟩⟩,⟨⟨(R Z938 u20 20),(R Z4809 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1943,(R Z5347 u90 90),Z1943,Z1943⟩,⟨(R u57 Z2941 57),Z5838,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3874,Z6732,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4248,Z7083,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 Z1244 57),(R (R Z5090 u20 20) u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 (R Z2240 u75 75) 107),(R Z5483 u109 109),(R u107 (R Z2240 u75 75) 107),(R u107 (R Z2240 u75 75) 107)⟩,⟨(R Z3232 u64 64),Z6114,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z450,Z4462,(R (R Z7529 u28 28) u116 116),Z450⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5176 u20 20) u84 84),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u107 Z2434 107),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3505,Z6374,Z3505,Z3505⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4731 u127 127),(R Z7765 u28 28),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1787 u43 43),(R Z5264 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2662 u116 116),(R Z5713 u117 117),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3733,(R (R Z6564 u28 28) u116 116),Z3733,Z3733⟩⟩,⟨⟨Z1038,Z4838,Z1038,Z1038⟩,⟨(R u7 Z1997 7),(R (R Z5374 u90 90) u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2957 121),Z5890,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z3986 u90 90),Z6772,(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4042,Z6852,(R u65 Z20 65)⟩,⟨Z1105,(R Z4867 u127 127),Z1105,Z1105⟩,⟨(R u104 (R Z2078 u72 72) 104),(R (R Z5417 u90 90) u127 127),(R u104 (R Z2078 u72 72) 104),(R u104 (R Z2078 u72 72) 104)⟩,⟨(R u57 Z3029 57),Z5996,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4316 u93 93),Z7152,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1372,(R (R (R (R Z5114 u20 20) u84 84) u93 93) u127 127),Z1372,Z1372⟩,⟨(R u107 Z2274 107),(R Z5514 u93 93),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3333,(R Z6184 u75 75),Z3333,Z3333⟩⟩,⟨⟨Z550,Z4536,(R Z7641 u116 116),Z550⟩,⟨Z1659,(R (R Z5204 u90 90) u117 117),Z1659,Z1659⟩,⟨Z2507,(R Z5616 u127 127),Z2507,Z2507⟩,⟨Z3572,Z6428,Z3572,Z3572⟩⟩,⟨⟨(R u1 Z823 1),Z4772,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1834,(R Z5302 u127 127),Z1834,Z1834⟩,⟨Z2744,(R Z5752 u127 127),Z2744,Z2744⟩,⟨Z3799,(R Z6624 u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4144 u20 20) u84 84),Z6892,(R u1 Z36 1)⟩,⟨(R u7 Z1143 7),(R (R Z5058 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2151,Z5436,Z2151,Z2151⟩,⟨Z3116,(R Z6036 u75 75),Z3116,Z3116⟩⟩,⟨⟨(R u7 Z315 7),(R Z4371 u93 93),(R (R Z7248 u28 28) u75 75),(R u7 Z315 7)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5133 u20 20) u84 84),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2304,(R Z5536 u93 93),Z2304,Z2304⟩,⟨Z3384,Z6238,Z3384,Z3384⟩⟩,⟨⟨Z615,(R Z4587 u127 127),(R Z7696 u28 28),Z615⟩,⟨Z1724,(R Z5229 u93 93),Z1724,Z1724⟩,⟨Z2581,(R (R Z5649 u117 117) u127 127),Z2581,Z2581⟩,⟨Z3616,Z6480,Z3616,Z3616⟩⟩,⟨⟨Z882,(R Z4794 u90 90),Z882,Z882⟩,⟨Z1888,(R (R Z5329 u90 90) u93 93),Z1888,Z1888⟩,⟨(R u120 Z2857 120),(R (R Z5785 u117 117) u127 127),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3837,(R Z6694 u116 116),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4184 u20 20) u84 84),(R Z6990 u116 116),(R u65 Z68 65)⟩,⟨Z1182,(R (R (R Z5076 u20 20) u84 84) u90 90),Z1182,Z1182⟩,⟨Z2187,Z5459,Z2187,Z2187⟩,⟨(R u126 Z3195 126),Z6076,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z387,(R (R Z4418 u93 93) u127 127),(R Z7355 u28 28),Z387⟩,⟨Z1560,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1560,Z1560⟩,⟨(R u126 Z2386 126),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3437,Z6352,Z3437,Z3437⟩⟩,⟨⟨(R u80 (R u78 Z692 78) 80),Z4667,(R Z7747 u28 28),(R u80 (R u78 Z692 78) 80)⟩,⟨Z1755,Z5248,Z1755,Z1755⟩,⟨Z2630,Z5687,Z2630,Z2630⟩,⟨Z3674,(R Z6534 u28 28),Z3674,Z3674⟩⟩,⟨⟨Z954,(R Z4815 u93 93),Z954,Z954⟩,⟨(R u104 Z1951 104),(R Z5356 u90 90),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z2945 57),(R Z5843 u117 117),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3878,Z6740,Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z163,(R Z4263 u90 90),Z7100,Z163⟩,⟨(R u121 Z1277 121),(R (R Z5095 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2254,Z5488,Z2254,Z2254⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6124,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z464,Z4472,(R Z7588 u28 28),Z464⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5181 u20 20) u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2475 u40 40) u64 64),Z5591,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3521,Z6386,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4753 u20 20) u84 84),(R Z7785 u116 116),(R u71 Z746 71)⟩,⟨(R Z1791 u43 43),Z5271,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2668,(R Z5726 u109 109),Z2668,Z2668⟩,⟨Z3739,Z6572,Z3739,Z3739⟩⟩,⟨⟨Z1047,Z4843,Z1047,Z1047⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R Z5381 u90 90) u127 127),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2961 121),Z5930,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z3995 u93 93),(R Z6808 u28 28),(R Z3995 u93 93),(R Z3995 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4006,(R Z6829 u28 28),(R u1 Z6 1)⟩,⟨(R (R Z1075 u93 93) u117 117),Z4849,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2022 71),(R (R Z5395 u90 90) u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z5962 u75 75),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z4284 u90 90) u109 109),Z7121,(R Z189 u72 72)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5101 u20 20) u84 84) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2259,(R Z5495 u117 117),Z2259,Z2259⟩,⟨Z3318,Z6136,Z3318,Z3318⟩⟩,⟨⟨Z481,Z4490,(R Z7594 u28 28),Z481⟩,⟨(R u80 Z1638 80),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u104 Z2485 104),(R Z5600 u109 109),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3531,Z6400,Z3531,Z3531⟩⟩,⟨⟨(R u80 Z790 80),(R (R Z4758 u20 20) u84 84),Z7819,(R u80 Z790 80)⟩,⟨(R u107 Z1808 107),(R Z5287 u109 109),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2692 u20 20) u56 56),Z5733,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,⟨Z3758,Z6592,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4124 u20 20) u84 84),Z6865,(R u65 Z25 65)⟩,⟨(R Z1124 u118 118),Z4884,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2117 121),(R (R Z5423 u93 93) u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3048 121),Z6006,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z272 u14 14),Z4330,(R Z7161 u116 116),(R Z272 u14 14)⟩,⟨(R Z1390 u75 75),(R (R Z5120 u20 20) u84 84),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2279,(R Z5521 u93 93),Z2279,Z2279⟩,⟨Z3352,(R Z6200 u75 75),Z3352,Z3352⟩⟩,⟨⟨(R u80 Z584 80),(R Z4558 u109 109),(R Z7649 u28 28),(R u80 Z584 80)⟩,⟨(R u65 Z1689 65),(R Z5214 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2522 57),(R (R Z5631 u109 109) u127 127),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3591,Z6446,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z845 65),(R Z4780 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 Z1849 104),(R (R Z5309 u117 117) u127 127),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u62 Z2789 62),(R (R Z5767 u109 109) u127 127),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3806,Z6644,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4160 u20 20) u84 84) u109 109),Z6898,(R u1 Z41 1)⟩,⟨(R u71 Z1158 71),(R (R Z5063 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2162,(R Z5442 u127 127),Z2162,Z2162⟩,⟨(R Z3123 u116 116),Z6052,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4391 u93 93) u109 109),(R (R (R Z7255 u28 28) u75 75) u116 116),(R u71 Z326 71)⟩,⟨Z1464,(R (R (R Z5140 u20 20) u84 84) u109 109),Z1464,Z1464⟩,⟨Z2316,(R (R Z5543 u93 93) u109 109),Z2316,Z2316⟩,⟨Z3412,(R Z6254 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4635 u109 109) u117 117),(R Z7733 u28 28),(R u78 Z626 78)⟩,⟨Z1736,Z5235,Z1736,Z1736⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z5659 u117 117),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3641,(R Z6496 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4801,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1920 u117 117),(R (R Z5338 u90 90) u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u120 (R u104 Z2914 104) 120),(R (R Z5824 u109 109) u117 117),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z3861,Z6713,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z88,(R Z4197 u93 93),Z7018,Z88⟩,⟨(R u120 Z1212 120),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u107 Z2221 107),Z5467,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u126 Z3203 126),Z6092,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4430,(R Z7491 u28 28),(R u65 Z418 65)⟩,⟨Z1578,(R (R (R Z5167 u20 20) u84 84) u109 109),Z1578,Z1578⟩,⟨(R u126 (R u78 Z2394 78) 126),(R (R Z5571 u93 93) u127 127),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3489,(R Z6362 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z705,(R Z4694 u117 117),(R Z7753 u28 28),Z705⟩,⟨Z1760,Z5256,Z1760,Z1760⟩,⟨Z2651,(R Z5697 u127 127),Z2651,Z2651⟩,⟨Z3708,(R Z6546 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R Z967 u84 84),Z4826,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1975 u118 118),(R (R Z5365 u90 90) u109 109),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2950 121),(R Z5852 u127 127),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3883,(R (R Z6754 u28 28) u75 75),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4018 u109 109),(R Z6840 u28 28),(R u1 Z13 1)⟩,⟨Z1080,Z4857,Z1080,Z1080⟩,⟨(R u104 Z2061 104),(R Z5401 u90 90),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z5976,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4306 u90 90),(R Z7133 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1358,(R (R (R Z5105 u20 20) u84 84) u93 93),Z1358,Z1358⟩,⟨(R Z2264 u43 43),(R Z5502 u127 127),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3322,Z6148,Z3322,Z3322⟩⟩,⟨⟨Z514,Z4506,(R Z7603 u116 116),Z514⟩,⟨Z1643,(R Z5195 u90 90),Z1643,Z1643⟩,⟨(R u104 Z2491 104),(R Z5604 u117 117),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3550,(R Z6410 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u80 (R u78 Z797 78) 80),(R (R Z4763 u20 20) u84 84),(R Z7830 u116 116),(R u80 (R u78 Z797 78) 80)⟩,⟨Z1821,Z5292,Z1821,Z1821⟩,⟨Z2731,(R Z5739 u117 117),Z2731,Z2731⟩,⟨Z3763,Z6602,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4132 u20 20) u84 84),(R Z6884 u75 75),(R u65 Z29 65)⟩,⟨(R Z1128 u118 118),Z4889,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2136,(R (R Z5427 u93 93) u117 117),Z2136,Z2136⟩,⟨Z3071,Z6020,Z3071,Z3071⟩⟩,⟨⟨(R Z296 u72 72),Z4347,(R Z7185 u75 75),(R Z296 u72 72)⟩,⟨Z1426,(R (R Z5125 u20 20) u84 84),Z1426,Z1426⟩,⟨Z2283,(R Z5526 u93 93),Z2283,Z2283⟩,⟨Z3359,(R Z6212 u75 75),Z3359,Z3359⟩⟩,⟨⟨Z588,Z4564,(R Z7658 u116 116),Z588⟩,⟨(R u65 Z1698 65),(R Z5218 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),Z5636,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3608,(R Z6454 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4785 u90 90) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1859,(R (R Z5319 u90 90) u109 109),Z1859,Z1859⟩,⟨Z2836,Z5772,Z2836,Z2836⟩,⟨Z3821,Z6652,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4168 u20 20) u84 84),(R Z6905 u75 75),(R u1 Z45 1)⟩,⟨(R u71 Z1167 71),(R (R Z5068 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2173,(R Z5450 u117 117),Z2173,Z2173⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6060,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4404 u93 93),(R (R Z7270 u75 75) u116 116),(R u71 Z330 71)⟩,⟨(R Z1472 u30 30),(R (R (R Z5144 u20 20) u84 84) u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2348,(R Z5549 u93 93),Z2348,Z2348⟩,⟨Z3422,Z6268,Z3422,Z3422⟩⟩,⟨⟨(R u80 (R u78 Z681 78) 80),(R (R Z4645 u109 109) u127 127),(R (R Z7739 u28 28) u116 116),(R u80 (R u78 Z681 78) 80)⟩,⟨Z1744,Z5240,Z1744,Z1744⟩,⟨Z2613,(R Z5668 u117 117),Z2613,Z2613⟩,⟨Z3647,Z6512,Z3647,Z3647⟩⟩,⟨⟨(R Z915 u90 90),Z4806,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1924,(R Z5342 u90 90),Z1924,Z1924⟩,⟨(R u57 Z2938 57),(R (R Z5833 u109 109) u117 117),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3866,(R Z6721 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4228,(R Z7044 u75 75),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1235,(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),Z1235,Z1235⟩,⟨(R u107 (R Z2237 u75 75) 107),(R Z5472 u127 127),(R u107 (R Z2237 u75 75) 107),(R u107 (R Z2237 u75 75) 107)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z6102 u75 75),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4447,Z7516,(R u65 Z431 65)⟩,⟨(R Z1600 u93 93),(R (R Z5172 u20 20) u84 84),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2417,(R Z5579 u93 93),Z2417,Z2417⟩,⟨Z3500,Z6368,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z722 7),(R Z4716 u117 117),(R Z7758 u28 28),(R u7 Z722 7)⟩,⟨Z1764,Z5261,Z1764,Z1764⟩,⟨Z2659,(R Z5709 u109 109),Z2659,Z2659⟩,⟨Z3715,(R Z6556 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z1027,Z4832,Z1027,Z1027⟩,⟨(R u7 Z1993 7),(R (R Z5369 u90 90) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2954 121),(R Z5862 u127 127),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z3978 u20 20) u84 84),(R Z6761 u75 75),(R (R Z3978 u20 20) u84 84),(R (R Z3978 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4023,(R Z6845 u28 28),(R u1 Z17 1)⟩,⟨Z1089,Z4863,Z1089,Z1089⟩,⟨(R u120 (R u104 Z2068 104) 120),(R (R Z5411 u90 90) u127 127),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u57 Z3019 57),Z5988,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4312 u90 90) u127 127),Z7142,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1364 u28 28),(R (R (R Z5110 u20 20) u84 84) u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2271 107),(R Z5510 u93 93),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3326,(R Z6164 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R Z519 u43 43),Z4516,(R Z7616 u116 116),(R Z519 u43 43)⟩,⟨(R u80 Z1651 80),(R (R Z5200 u90 90) u109 109),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u104 (R u80 Z2498 80) 104),Z5611,(R u104 (R u80 Z2498 80) 104),(R u104 (R u80 Z2498 80) 104)⟩,⟨Z3568,Z6420,Z3568,Z3568⟩⟩,⟨⟨(R u1 Z814 1),(R Z4768 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1828,(R Z5297 u127 127),Z1828,Z1828⟩,⟨Z2740,(R Z5746 u127 127),Z2740,Z2740⟩,⟨Z3782,Z6618,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4139 u20 20) u84 84),Z6889,(R u65 Z33 65)⟩,⟨(R u7 Z1137 7),(R Z4897 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2145,Z5432,Z2145,Z2145⟩,⟨(R (R Z3094 u28 28) u64 64),Z6028,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),Z4364,(R Z7224 u75 75),(R u7 Z308 7)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R (R Z5130 u20 20) u84 84) u109 109),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2299,(R Z5532 u93 93),Z2299,Z2299⟩,⟨Z3376,(R (R Z6226 u75 75) u116 116),Z3376,Z3376⟩⟩,⟨⟨Z592,Z4582,(R Z7693 u28 28),Z592⟩,⟨Z1706,(R Z5225 u93 93),Z1706,Z1706⟩,⟨Z2566,Z5645,Z2566,Z2566⟩,⟨Z3613,Z6468,Z3613,Z3613⟩⟩,⟨⟨Z864,(R (R Z4791 u90 90) u109 109),Z864,Z864⟩,⟨Z1873,(R (R Z5326 u90 90) u127 127),Z1873,Z1873⟩,⟨(R Z2849 u56 56),(R Z5778 u127 127),(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3830,(R Z6668 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4174 u20 20) u84 84) u117 117),(R Z6961 u28 28),(R u65 Z65 65)⟩,⟨(R u71 Z1174 71),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2183,(R Z5456 u109 109),Z2183,Z2183⟩,⟨(R u62 Z3188 62),Z6068,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4414 u93 93),(R (R Z7288 u75 75) u116 116),(R u7 Z335 7)⟩,⟨Z1553,(R (R Z5150 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u62 Z2360 62),(R (R Z5561 u93 93) u109 109),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3428,(R Z6288 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R Z4659 u117 117),(R Z7744 u28 28),(R u80 (R u78 Z689 78) 80)⟩,⟨Z1752,Z5245,Z1752,Z1752⟩,⟨Z2622,(R Z5682 u109 109),Z2622,Z2622⟩,⟨Z3665,(R Z6526 u116 116),Z3665,Z3665⟩⟩,⟨⟨(R Z940 u20 20),(R Z4812 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1945 u40 40),(R Z5350 u90 90),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u57 Z2942 57),(R Z5839 u117 117),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3875,Z6735,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z141,(R Z4251 u127 127),Z7084,Z141⟩,⟨(R u57 Z1245 57),(R (R Z5091 u20 20) u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 (R Z2241 u75 75) 107),(R (R Z5484 u109 109) u117 117),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨(R Z3233 u64 64),Z6118,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z456,Z4464,(R Z7562 u116 116),Z456⟩,⟨(R Z1604 u127 127),(R (R (R Z5177 u20 20) u84 84) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R Z5586 u93 93) u127 127),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3506,Z6376,Z3506,Z3506⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4732 u127 127),(R Z7767 u28 28),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1788,Z5266,Z1788,Z1788⟩,⟨(R Z2663 u116 116),Z5715,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3735,(R Z6566 u28 28),Z3735,Z3735⟩⟩,⟨⟨Z1041,Z4839,Z1041,Z1041⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5375 u90 90),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2958 121),Z5906,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z3988 u90 90),Z6794,(R Z3988 u90 90),(R Z3988 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4046 u127 127),Z6853,(R u65 Z21 65)⟩,⟨Z1108,(R Z4876 u109 109),Z1108,Z1108⟩,⟨Z2083,(R Z5418 u93 93),Z2083,Z2083⟩,⟨(R u57 Z3031 57),Z5998,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z247,Z4318,Z7154,Z247⟩,⟨Z1376,(R (R Z5115 u20 20) u84 84),Z1376,Z1376⟩,⟨(R u107 Z2275 107),(R Z5515 u93 93),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3337,(R Z6188 u75 75),Z3337,Z3337⟩⟩,⟨⟨Z555,(R Z4539 u117 117),(R Z7643 u28 28),Z555⟩,⟨(R u1 Z1663 1),(R Z5206 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),(R Z5625 u109 109),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3574,Z6434,Z3574,Z3574⟩⟩,⟨⟨(R u1 Z828 1),Z4774,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1838,(R Z5303 u117 117),Z1838,Z1838⟩,⟨Z2745,(R Z5761 u109 109),Z2745,Z2745⟩,⟨Z3800,Z6626,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4148 u20 20) u84 84),Z6893,(R u1 Z37 1)⟩,⟨(R u7 Z1145 7),(R (R (R Z5059 u20 20) u84 84) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2157,Z5437,Z2157,Z2157⟩,⟨(R Z3118 u116 116),Z6038,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4374 u93 93),(R (R Z7249 u28 28) u75 75),(R u7 Z316 7)⟩,⟨(R Z1445 u84 84),(R (R (R Z5134 u20 20) u84 84) u117 117),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2306,(R Z5537 u93 93),Z2306,Z2306⟩,⟨Z3385,Z6240,Z3385,Z3385⟩⟩,⟨⟨(R Z620 u14 14),(R Z4623 u109 109),(R Z7710 u116 116),(R Z620 u14 14)⟩,⟨Z1726,(R Z5230 u93 93),Z1726,Z1726⟩,⟨Z2582,(R Z5652 u127 127),Z2582,Z2582⟩,⟨Z3619,Z6484,Z3619,Z3619⟩⟩,⟨⟨Z884,(R Z4797 u90 90),Z884,Z884⟩,⟨Z1893,(R (R Z5330 u90 90) u93 93),Z1893,Z1893⟩,⟨(R u120 Z2858 120),(R Z5788 u127 127),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3854,Z6700,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4187 u20 20) u84 84) u127 127),(R Z6992 u28 28),(R u65 Z69 65)⟩,⟨Z1196,(R (R (R Z5077 u20 20) u84 84) u90 90),Z1196,Z1196⟩,⟨Z2188,(R Z5460 u117 117),Z2188,Z2188⟩,⟨(R u126 Z3198 126),Z6078,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4419 u93 93) u127 127),(R Z7358 u28 28),(R u1 Z389 1)⟩,⟨Z1563,(R (R Z5155 u20 20) u84 84),Z1563,Z1563⟩,⟨(R u126 Z2388 126),(R Z5566 u93 93),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3443,Z6354,Z3443,Z3443⟩⟩,⟨⟨(R u80 (R u78 Z693 78) 80),Z4668,(R Z7748 u28 28),(R u80 (R u78 Z693 78) 80)⟩,⟨Z1756,(R Z5250 u109 109),Z1756,Z1756⟩,⟨Z2631,Z5691,Z2631,Z2631⟩,⟨Z3675,(R Z6536 u28 28),Z3675,Z3675⟩⟩,⟨⟨Z958,(R Z4816 u93 93),Z958,Z958⟩,⟨(R u104 Z1954 104),(R Z5357 u90 90),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z2946 57),Z5845,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3879,Z6741,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4266 u90 90),Z7104,(R Z164 u20 20)⟩,⟨Z1296,(R (R Z5096 u20 20) u84 84),Z1296,Z1296⟩,⟨Z2255,Z5489,Z2255,Z2255⟩,⟨(R u126 Z3302 126),Z6128,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u78 Z467 78),Z4474,(R Z7589 u28 28),(R u78 Z467 78)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5182 u20 20) u84 84) u127 127),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z5594 u117 117),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3522,Z6390,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4754 u20 20) u84 84) u93 93),Z7799,(R u71 Z751 71)⟩,⟨(R u107 Z1796 107),(R Z5273 u117 117),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2669,(R (R Z5728 u109 109) u117 117),Z2669,Z2669⟩,⟨Z3741,Z6576,Z3741,Z3741⟩⟩,⟨⟨Z1049,Z4844,Z1049,Z1049⟩,⟨(R u71 Z2016 71),(R (R Z5390 u90 90) u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2962 121),Z5942,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z3996 u93 93),Z6814,(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36959 ok36959)
