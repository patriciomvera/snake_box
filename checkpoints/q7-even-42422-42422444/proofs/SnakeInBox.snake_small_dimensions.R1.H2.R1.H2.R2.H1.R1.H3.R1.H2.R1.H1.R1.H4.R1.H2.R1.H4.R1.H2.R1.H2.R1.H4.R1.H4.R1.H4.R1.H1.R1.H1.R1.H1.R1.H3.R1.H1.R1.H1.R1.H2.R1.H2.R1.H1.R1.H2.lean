import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s39868 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539285) (lf 138003608223814) (lf 57349)) (node (lf 53330676293661) (lf 100064014286872) (lf 7969876242132420296752) (lf 53330676293661)) (node (lf 869299194036617376) (lf 94565114003500) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123709890961569) (lf 1080969472141819968) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1155211) (lf 9060122648) (lf 882796790993436680) (lf 1155211)) (node (lf 88859811084653856798556166) (lf 7084324429206577840156) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410282221763) (lf 8053538868) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856929871) (lf 119855224012890) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 3422724115) (lf 116557292929076) (lf 7969903243938975268876) (lf 3422724115)) (node (lf 4228243495) (lf 954848891365916700) (lf 4228243495) (lf 4228243495)) (node (lf 14430134419) (lf 131949851967540) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 1130491477332590612) (lf 16577650871) (lf 16577650871))) (node (node (lf 50031738740763) (lf 119856096542810) (lf 6125057710773940551712) (lf 50031738740763)) (node (lf 101717107859607) (lf 918839882200645672) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564376788) (lf 116556286296122) (lf 14564376788) (lf 14564376788)) (node (lf 3326235) (lf 138001058660388) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1335429) (lf 3457381) (lf 882782497342062600) (lf 1335429)) (node (lf 1008894837821505680) (lf 105561169854488) (lf 999917876880851032) (lf 1008894837821505680)) (node (lf 15235375299) (lf 7896161321232462676012) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 1035940072937799756) (lf 1876069) (lf 1876069))) (node (node (lf 112711552835717) (lf 9060679704) (lf 12348604424) (lf 112711552835717)) (node (lf 1333088032240467976) (lf 1008892084880834588) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 130305886822541) (lf 1008918473160097844) (lf 130305886822541) (lf 130305886822541)) (node (lf 131957436039342) (lf 134700240912392) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 7748434236364146507923) (lf 9329115188) (lf 828759098391920660) (lf 7748434236364146507923)) (node (lf 35737416605737) (lf 1080949679992946716) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510330671253) (lf 8043645207327418089526) (lf 121510330671253) (lf 121510330671253)) (node (lf 1720444884563509310) (lf 1130494776001740822) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2214830107) (lf 131950456062064) (lf 7969849211738563002400) (lf 2214830107)) (node (lf 12886417590) (lf 117655797940264) (lf 12886417590) (lf 12886417590)) (node (lf 15101305051) (lf 1026943867054456890) (lf 15101305051) (lf 15101305051)) (node (lf 3424553) (lf 134701315047462) (lf 3424553) (lf 3424553)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 999880487445102600) (lf 2483101701)) (node (lf 15235063971) (lf 1026938369496236056) (lf 15235063971) (lf 15235063971)) (node (lf 125907840311429) (lf 1008900881645305900) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029808365607) (lf 1008922873220038740) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1187975) (lf 9060122664) (lf 130849266253832) (lf 1187975)) (node (lf 1417261) (lf 963856087936090140) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 981902372551442484) (lf 7449731143) (lf 7449731143)) (node (lf 679987) (lf 138001460477960) (lf 679987) (lf 679987))) (node (node (lf 1237015) (lf 9060565050) (lf 1071938082557181972) (lf 1237015)) (node (lf 132504104607917) (lf 94566053412904) (lf 132504104607917) (lf 132504104607917)) (node (lf 135804653084887) (lf 1008906380545622070) (lf 135804653084887) (lf 135804653084887)) (node (lf 3227913) (lf 1130493676758532122) (lf 3227913) (lf 3227913))) (node (node (lf 990879889489084564) (lf 3489988632) (lf 7969849213937586257956) (lf 990879889489084564)) (node (lf 368669) (lf 126452293746728) (lf 368669) (lf 368669)) (node (lf 69825498701855) (lf 8456585274) (lf 69825498701855) (lf 69825498701855)) (node (lf 3506485) (lf 134701986136112) (lf 3506485) (lf 3506485)))) (node (node (node (lf 73735) (lf 3359103) (lf 792721498568917000) (lf 73735)) (node (lf 88255274414894044026257412) (lf 774704900767809564) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 581641) (lf 954863182198259764) (lf 581641) (lf 581641)) (node (lf 1966308) (lf 1008923972731666518) (lf 1966308) (lf 1966308))) (node (node (lf 2214731789) (lf 819749699241558060) (lf 720652910891106316) (lf 2214731789)) (node (lf 97318390243469) (lf 864776898415689756) (lf 97318390243469) (lf 97318390243469)) (node (lf 7584096273) (lf 123152416636980) (lf 7584096273) (lf 7584096273)) (node (lf 1728691) (lf 1130491476795719692) (lf 1728691) (lf 1728691))) (node (node (lf 18143619768341) (lf 1026932874287022156) (lf 999900282413105174) (lf 18143619768341)) (node (lf 3557187621) (lf 918834384642424872) (lf 3557187621) (lf 3557187621)) (node (lf 53332287348761) (lf 105561572507706) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195157) (lf 134702523744288) (lf 3195157) (lf 3195157))) (node (node (lf 10805829783) (lf 100059182432280) (lf 972868784883286054) (lf 10805829783)) (node (lf 106115691372719) (lf 94565113954348) (lf 106115691372719) (lf 106115691372719)) (node (lf 122610245099679) (lf 981890278997311552) (lf 122610245099679) (lf 122610245099679)) (node (lf 3457353) (lf 1130511271360757822) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 548869) (lf 3391835) (lf 1130534362850115672) (lf 548869)) (node (lf 87046200935750735069642768) (lf 117653516009496) (lf 104465953243198) (lf 87046200935750735069642768)) (node (lf 106115221553312) (lf 7527136367765052981292) (lf 106115221553312) (lf 106115221553312)) (node (lf 123709958062240) (lf 954875279242330188) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 1155085) (lf 105557411430407) (lf 101166478606344) (lf 1155085)) (node (lf 127005875298467) (lf 8264916049926136627228) (lf 127005875298467) (lf 127005875298467)) (node (lf 981896882577490058) (lf 963875879145439284) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 69826438324327) (lf 1035951068054077536) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5570224147) (lf 125351036878859) (lf 675621312663830548) (lf 5570224147)) (node (lf 11879702695) (lf 8265123215508996046876) (lf 11879702695) (lf 11879702695)) (node (lf 1531272257522516036) (lf 954863182198292534) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 206716307161176) (lf 1130500273425743892) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 85232590957989897477251082) (lf 1026943869403299936) (lf 6494001599448057430048) (lf 85232590957989897477251082)) (node (lf 105015642742935) (lf 1080969471201902632) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909840411) (lf 1026938369496236090) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244321) (lf 137999715713060) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335431) (lf 3457383) (lf 675621309442588680) (lf 1335431)) (node (lf 1008911880453062800) (lf 112158239719448) (lf 8191327250706466537534) (lf 1008911880453062800)) (node (lf 6778560579) (lf 954857687458938924) (lf 6778560579) (lf 6778560579)) (node (lf 1603336999258325028) (lf 112158642733132) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 7527046280383705464964) (lf 85765799510027) (lf 130854232637448) (lf 7527046280383705464964)) (node (lf 58827026571307) (lf 1080949679992504348) (lf 58827026571307) (lf 58827026571307)) (node (lf 1062970472097464460) (lf 1080976068271767604) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584210993) (lf 137999446966280) (lf 7584210993) (lf 7584210993))) (node (node (lf 46732801155093) (lf 1008906381149601846) (lf 101165002440724) (lf 46732801155093)) (node (lf 62125695672337) (lf 85770363666460) (lf 62125695672337) (lf 62125695672337)) (node (lf 9003002017000365523092) (lf 864791192066850870) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3219847) (lf 138001058545686) (lf 3219847) (lf 3219847))) (node (node (lf 2214830101) (lf 85765396856856) (lf 1071944679626948640) (lf 2214830101)) (node (lf 3959775259) (lf 119854821228584) (lf 3959775259) (lf 3959775259)) (node (lf 15101305045) (lf 123153356161082) (lf 15101305045) (lf 15101305045)) (node (lf 3244331) (lf 1130534359494672422) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630618117) (lf 3506547) (lf 747680004065902600) (lf 4630618117)) (node (lf 12013887651) (lf 117656200593432) (lf 12013887651) (lf 12013887651)) (node (lf 1026932878448541828) (lf 1026915281496997932) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13208400242012121219142) (lf 1035944470581657684) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1302667) (lf 112155286634503) (lf 828743704692031500) (lf 1302667)) (node (lf 3020251173) (lf 1035913683047759900) (lf 3020251173) (lf 3020251173)) (node (lf 16040845519) (lf 1080981565829988404) (lf 16040845519) (lf 16040845519)) (node (lf 2007267) (lf 16844898312) (lf 2007267) (lf 2007267))) (node (node (lf 47832447000599) (lf 131950724382778) (lf 7969714098252183502870) (lf 47832447000599)) (node (lf 1080969475564880044) (lf 105557411659816) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 999917878962176150) (lf 100064014712886) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3178765) (lf 138001058578458) (lf 3178765) (lf 3178765))) (node (node (lf 1302559) (lf 125351036780568) (lf 8781623046772594769956) (lf 1302559)) (node (lf 69823350956091) (lf 131949851967528) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364418639) (lf 918839884214009920) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178813) (lf 1130534360165761072) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1237127) (lf 9059893259) (lf 909815090625380360) (lf 1237127)) (node (lf 125355869642914) (lf 864776894657396764) (lf 125355869642914) (lf 125355869642914)) (node (lf 729097) (lf 1080963973643681844) (lf 729097) (lf 729097)) (node (lf 1630363545428901930) (lf 1080981566769725526) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 3288473609) (lf 963864887317676076) (lf 828753600296828940) (lf 3288473609)) (node (lf 1062946280693907620) (lf 8043699236229295472668) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107603027) (lf 125351439925300) (lf 6107603027) (lf 6107603027)) (node (lf 8523817079) (lf 1130500272888872972) (lf 8523817079) (lf 8523817079))) (node (node (lf 48930482233367) (lf 963886877550231636) (lf 972859988790263830) (lf 48930482233367)) (node (lf 34638307680279) (lf 105557411708968) (lf 34638307680279) (lf 34638307680279)) (node (lf 6510288981) (lf 1008918473160097850) (lf 6510288981) (lf 6510288981)) (node (lf 3211543) (lf 134700912394272) (lf 3211543) (lf 3211543))) (node (node (lf 12819095707) (lf 116553870114840) (lf 7969786166841337839658) (lf 12819095707)) (node (lf 105565935485086) (lf 819749694074175532) (lf 105565935485086) (lf 105565935485086)) (node (lf 1008928926708908190) (lf 8486511185782886891584) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293515) (lf 1130525565012131902) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 286731) (lf 3318163) (lf 693631310173929480) (lf 286731)) (node (lf 106113677910173) (lf 7114014744) (lf 909834889216999492) (lf 106113677910173)) (node (lf 5033746499) (lf 8412580083304722071596) (lf 5033746499) (lf 5033746499)) (node (lf 7181475939) (lf 8486484170782192386124) (lf 7181475939) (lf 7181475939))) (node (node (lf 81000834017446539126980612) (lf 117656804573208) (lf 101166881308680) (lf 81000834017446539126980612)) (node (lf 1035927981061849222) (lf 774704906270769180) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5167996941) (lf 1035933474257109044) (lf 5167996941) (lf 5167996941)) (node (lf 69826438324271) (lf 1080987063925211232) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10403094675) (lf 7113965579) (lf 828750302298767380) (lf 10403094675)) (node (lf 12819226795) (lf 981870488727535644) (lf 12819226795) (lf 12819226795)) (node (lf 1531272257522401300) (lf 1026920777309962294) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2056413) (lf 137998641971220) (lf 2056413) (lf 2056413))) (node (node (lf 711654513434574986) (lf 123154363039840) (lf 792721500045443104) (lf 711654513434574986)) (node (lf 9076653869361651925142) (lf 1080976068271767592) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558295504352788506) (lf 117656200593466) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195173) (lf 1130525563267301412) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597579) (lf 3506539) (lf 747678904554258440) (lf 1597579)) (node (lf 3422855203) (lf 1026937269984591896) (lf 999906875724578884) (lf 3422855203)) (node (lf 5704818693) (lf 963864886311043116) (lf 5704818693) (lf 5704818693)) (node (lf 125909316706469) (lf 963886876946251860) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 253963) (lf 963856091224653852) (lf 107756837699592) (lf 253963)) (node (lf 90068884478223274941366282) (lf 7084369465202851627036) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 647243) (lf 981901273039798324) (lf 647243) (lf 647243)) (node (lf 16175194289) (lf 137999849668616) (lf 16175194289) (lf 16175194289))) (node (node (lf 117108525670547) (lf 117657073008698) (lf 855765297758978068) (lf 117108525670547)) (node (lf 91880723694654925561987088) (lf 864785690750451752) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48934106488855) (lf 918834386655871030) (lf 48934106488855) (lf 48934106488855)) (node (lf 3318163) (lf 134700241305622) (lf 3318163) (lf 3318163))) (node (node (lf 121506840682651) (lf 963856087935844376) (lf 765702101304426532) (lf 121506840682651)) (node (lf 483381) (lf 123153758814248) (lf 483381) (lf 483381)) (node (lf 14832803997) (lf 125352379449402) (lf 14832803997) (lf 14832803997)) (node (lf 3522861) (lf 1130511270018580522) (lf 3522861) (lf 3522861)))) (node (node (node (lf 10000375941) (lf 3424633) (lf 82468069883912) (lf 10000375941)) (node (lf 55528088969251) (lf 1026943867054456856) (lf 55528088969251) (lf 55528088969251)) (node (lf 5839052867) (lf 1080958476085968940) (lf 5839052867) (lf 5839052867)) (node (lf 15504007335) (lf 116556689129556) (lf 15504007335) (lf 15504007335))) (node (node (lf 1433735) (lf 117656804573224) (lf 6051207673089068548108) (lf 1433735)) (node (lf 3288702989) (lf 85770363158556) (lf 3288702989) (lf 3288702989)) (node (lf 925775) (lf 1026940568519524404) (lf 925775) (lf 925775)) (node (lf 2023651) (lf 138003205521416) (lf 2023651) (lf 2023651))) (node (node (lf 84023517546408279781031942) (lf 9329164346) (lf 738672806958759958) (lf 84023517546408279781031942)) (node (lf 1080969475564863632) (lf 119852807651368) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1108007568553951382) (lf 963875879145439290) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293453) (lf 137999044624410) (lf 3293453) (lf 3293453))) (node (node (lf 6375612447) (lf 94561490010136) (lf 7969786164642314584102) (lf 6375612447)) (node (lf 69823216705591) (lf 864785690750517292) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658228184424395685918) (lf 8043735284817523802176) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3309887) (lf 16845832262) (lf 3309887) (lf 3309887)))) (node (node (node (lf 2751602697) (lf 117656804573195) (lf 792723697592205320) (lf 2751602697)) (node (lf 125355869642884) (lf 1008892084880736284) (lf 125355869642884) (lf 125355869642884)) (node (lf 58829040083011) (lf 116553870164020) (lf 58829040083011) (lf 58829040083011)) (node (lf 16175177933) (lf 8855446081551400173658) (lf 16175177933) (lf 16175177933))) (node (node (lf 401425) (lf 1080958477629521964) (lf 7969786150348663422988) (lf 401425)) (node (lf 1433647) (lf 8855355975473992138780) (lf 1433647) (lf 1433647)) (node (lf 5839151171) (lf 126450951569460) (lf 5839151171) (lf 5839151171)) (node (lf 8523800679) (lf 137998105100300) (lf 8523800679) (lf 8523800679))) (node (node (lf 48929945329673) (lf 116557293224020) (lf 720660607472500762) (lf 48929945329673)) (node (lf 11437512784544503578662) (lf 119852807700520) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5973385241) (lf 1080976068271767610) (lf 5973385241) (lf 5973385241)) (node (lf 3326231) (lf 1130525562998865952) (lf 3326231) (lf 3326231))) (node (node (lf 14966841503) (lf 125351036878872) (lf 7969903260431649685546) (lf 14966841503)) (node (lf 4362592305) (lf 864785690750566444) (lf 4362592305) (lf 4362592305)) (node (lf 6510338137) (lf 8855464081656258527296) (lf 6510338137) (lf 6510338137)) (node (lf 3178833) (lf 1130522266879852612) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 765688905285599240) (lf 77978150488493595035746308)) (node (lf 123705863938193) (lf 981890277923356696) (lf 118759604551750) (lf 123705863938193)) (node (lf 13624713411) (lf 864785694508711980) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 981896877409255500) (lf 15369789635) (lf 15369789635))) (node (node (lf 112710479126669) (lf 125353386082328) (lf 972874282441244680) (lf 112710479126669)) (node (lf 22542605918217) (lf 918820090991247388) (lf 22542605918217) (lf 22542605918217)) (node (lf 121509793849541) (lf 105561572507700) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507192058063) (lf 134699569741832) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12013723795) (lf 131948911951883) (lf 738671707447132180) (lf 12013723795)) (node (lf 16040583343) (lf 1008892086491807772) (lf 16040583343) (lf 16040583343)) (node (lf 117112149942421) (lf 100063611666486) (lf 117112149942421) (lf 117112149942421)) (node (lf 137455329968348) (lf 1130488178931875862) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 981871590588432522) (lf 126453166309478) (lf 909828290536620064) (lf 981871590588432522)) (node (lf 12886417590) (lf 116556286296104) (lf 12886417590) (lf 12886417590)) (node (lf 9224371956933029675210) (lf 119853881704506) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227943) (lf 1130500274633703462) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7158066364012550996100) (lf 3309935) (lf 882786895388639240) (lf 7158066364012550996100)) (node (lf 3422904355) (lf 116556286296088) (lf 1071967769371164742) (lf 3422904355)) (node (lf 125907840311491) (lf 981879283881033772) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307497435301) (lf 981901275455766612) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 647199) (lf 85771236081692) (lf 1071964470836232200) (lf 647199)) (node (lf 783720904639398026) (lf 819740902544556060) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5302214727) (lf 116555346772020) (lf 5302214727) (lf 5302214727)) (node (lf 974931) (lf 138000520839176) (lf 974931) (lf 974931))) (node (node (lf 116558702747794) (lf 125351036928007) (lf 7969876226739257507860) (lf 116558702747794)) (node (lf 106114751783085) (lf 1008900880973791272) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511432038939215151174) (lf 8486484158687564480566) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3547567) (lf 1130525562327777302) (lf 3547567) (lf 3547567))) (node (node (lf 121506840682645) (lf 1080949679992307736) (lf 7969786163542802956324) (lf 121506840682645)) (node (lf 532525) (lf 125352782102568) (lf 532525) (lf 532525)) (node (lf 53332690034767) (lf 126451891093562) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260721) (lf 1130525563669954602) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13221666949) (lf 3539321) (lf 882790193923571720) (lf 13221666949)) (node (lf 55528894308389) (lf 123153758814232) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217821735768159698950) (lf 94566456688684) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16108011748) (lf 981902374967394390) (lf 16108011748) (lf 16108011748))) (node (node (lf 1695919) (lf 9060679720) (lf 828747003226963980) (lf 1695919)) (node (lf 97318390292621) (lf 8043645193033766928412) (lf 97318390292621) (lf 97318390292621)) (node (lf 7584096333) (lf 119854821228596) (lf 7584096333) (lf 7584096333)) (node (lf 2056403) (lf 138004682096648) (lf 2056403) (lf 2056403))) (node (node (lf 819742003734659206) (lf 105561572507659) (lf 828759098526138390) (lf 819742003734659206)) (node (lf 3959873587) (lf 131948911951912) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882133) (lf 1035933474257109050) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260687) (lf 1130493677161185312) (lf 3260687) (lf 3260687))) (node (node (lf 4228112407) (lf 1008900880973791256) (lf 855775193363628070) (lf 4228112407)) (node (lf 96111964126363120197550110) (lf 981879282806980652) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025195679) (lf 8043744292016778559552) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227975) (lf 134705074077790) (lf 3227975) (lf 3227975)))) (node (node (node (lf 106507) (lf 9060024344) (lf 972867685371379720) (lf 106507)) (node (lf 30239724216359) (lf 85769960357916) (lf 30239724216359) (lf 30239724216359)) (node (lf 99739700883462732043010058) (lf 125351036928052) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906480301) (lf 8855473103149164445786) (lf 15906480301) (lf 15906480301))) (node (node (lf 96767761850508) (lf 105557411659783) (lf 972878683977744396) (lf 96767761850508)) (node (lf 7449485359) (lf 8043735265026314502172) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 131948912394292) (lf 14295916739) (lf 14295916739)) (node (lf 7986798647) (lf 1103464382010146836) (lf 7986798647) (lf 7986798647))) (node (node (lf 10330573015638421438472) (lf 1080981567373705302) (lf 7969849208440028119066) (lf 10330573015638421438472)) (node (lf 101717107957911) (lf 7114014760) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769369) (lf 1008922871206674490) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195163) (lf 1130496975964553252) (lf 3195163) (lf 3195163))) (node (node (lf 53328528793629) (lf 8053489688) (lf 972878686393663536) (lf 53328528793629)) (node (lf 106115691389105) (lf 981879282807029804) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401457315872) (lf 1035933475465379904) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3391829) (lf 138002265882694) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 90117) (lf 3359063) (lf 138004682096710) (lf 90117)) (node (lf 35736342700049) (lf 105557411708952) (lf 972874282441424944) (lf 35736342700049)) (node (lf 106115624272048) (lf 1080958476085575724) (lf 106115624272048) (lf 106115624272048)) (node (lf 123709958095064) (lf 105561572966464) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 1269899) (lf 3892510727) (lf 91264163037192) (lf 1269899)) (node (lf 88859811120682653817520134) (lf 7527046286976412385308) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8043708269824413548682) (lf 8456192052) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826572574823) (lf 1080983765792981082) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5570207763) (lf 117656804573236) (lf 8781623033578455236620) (lf 5570207763)) (node (lf 7449468967) (lf 8043744272225569259548) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 8456699956) (lf 14698569875) (lf 14698569875)) (node (lf 135805122822326) (lf 1130493676355878932) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 50031738707987) (lf 119855223881735) (lf 6493992592248802672672) (lf 50031738707987)) (node (lf 105015642841255) (lf 1008911876090232872) (lf 105015642841255) (lf 105015642841255)) (node (lf 15034163414) (lf 116556688949306) (lf 15034163414) (lf 15034163414)) (node (lf 3391773) (lf 1130507971080994852) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597573) (lf 3506533) (lf 76970511663112) (lf 1597573)) (node (lf 1008911880453079196) (lf 105561572507672) (lf 1071975470918910040) (lf 1008911880453079196)) (node (lf 1017928978064244931) (lf 8265096202707324796972) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 195719848542276) (lf 112158239965260) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 112711552966797) (lf 9060728856) (lf 111063023042568) (lf 112711552966797)) (node (lf 1333091880732508168) (lf 1026906483658752028) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1062970472097464516) (lf 1026932871938015284) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1080995317645164718) (lf 137998775795720) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1220629) (lf 9060728884) (lf 792714902975676436) (lf 1220629)) (node (lf 26941055115281) (lf 85769960898588) (lf 26941055115281) (lf 26941055115281)) (node (lf 9003002018649834406084) (lf 8265006136212335362102) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3162371) (lf 1130496975025029142) (lf 3162371) (lf 3162371))) (node (node (lf 15944730714125) (lf 9329164408) (lf 882793492593016864) (lf 15944730714125)) (node (lf 1573049) (lf 117656200593448) (lf 1573049) (lf 1573049)) (node (lf 14832853205) (lf 1035951066443415610) (lf 14832853205) (lf 14832853205)) (node (lf 3457321) (lf 137999849930790) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630585349) (lf 3359091) (lf 1071938082556772360) (lf 4630585349)) (node (lf 11476983971) (lf 117654858416152) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182341) (lf 8855446056262632734764) (lf 125908377182341) (lf 125908377182341)) (node (lf 56631493189671) (lf 1026937271326900308) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1302673) (lf 3489988619) (lf 972888576092618760) (lf 1302673)) (node (lf 26941055131685) (lf 981870486714007580) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 1008923970718318644) (lf 7449862223) (lf 7449862223)) (node (lf 1666396739890462770) (lf 134703328296968) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 30238247673875) (lf 7114014731) (lf 693636810684973078) (lf 30238247673875)) (node (lf 132503030833297) (lf 94566456066088) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610110881943) (lf 1035927976967716918) (lf 122610110881943) (lf 122610110881943)) (node (lf 3260681) (lf 1130494776270176282) (lf 3260681) (lf 3260681))) (node (node (lf 990879889489084556) (lf 3892641816) (lf 882795691616272420) (lf 990879889489084556)) (node (lf 11658630516849915559964) (lf 131948912394280) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 69825364451415) (lf 131949449314362) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522869) (lf 138000521019440) (lf 3522869) (lf 3522869)))) (node (node (node (lf 188423) (lf 3383707) (lf 101165807435784) (lf 188423)) (node (lf 125905692565667) (lf 85765396955164) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973270537) (lf 1008906378532012084) (lf 5973270537) (lf 5973270537)) (node (lf 61030076604459) (lf 1035945570495938646) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3288473613) (lf 94567328596012) (lf 828752500785184780) (lf 3288473613)) (node (lf 130304007577741) (lf 864776898818342940) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396716473472877428752) (lf 1080987063388209204) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 9224480056518695862450) (lf 1130493675819008012) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 13745439023113) (lf 1080976069815566412) (lf 855766397270605846) (lf 13745439023113)) (node (lf 3557072917) (lf 981884780365135912) (lf 3557072917) (lf 3557072917)) (node (lf 8120901719) (lf 954875276826345530) (lf 8120901719) (lf 8120901719)) (node (lf 3227925) (lf 138001058627616) (lf 3227925) (lf 3227925))) (node (node (lf 12819112095) (lf 3892740120) (lf 999890383050162214) (lf 12819112095)) (node (lf 106115691372703) (lf 1080958476085526572) (lf 106115691372703) (lf 106115691372703)) (node (lf 1008928926708973774) (lf 8855419045659984740416) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3195211) (lf 134702925660222) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 286727) (lf 3473755) (lf 1130534363252768862) (lf 286727)) (node (lf 87046201075363972919820304) (lf 119852807700504) (lf 972881985465417790) (lf 87046201075363972919820304)) (node (lf 1597507) (lf 7896071249239915102252) (lf 1597507) (lf 1597507)) (node (lf 123709823844512) (lf 954875279644983372) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 42334217805837) (lf 105562176487448) (lf 882798990016725000) (lf 42334217805837)) (node (lf 127005875364007) (lf 8412490002516081475612) (lf 127005875364007) (lf 127005875364007)) (node (lf 981897982089117834) (lf 981890277923356724) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 61030076833871) (lf 1080987063388291168) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 3422773267) (lf 126450682724363) (lf 7969669061156398088212) (lf 3422773267)) (node (lf 12819243183) (lf 8486484144393913319452) (lf 12819243183) (lf 12819243183)) (node (lf 1531272257522515988) (lf 963870381587251254) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 25233924184) (lf 138001058529300) (lf 25233924184) (lf 25233924184))) (node (node (lf 85232590957989897410068490) (lf 1035951068658057312) (lf 747685503771656224) (lf 85232590957989897410068490)) (node (lf 135802505322647) (lf 105561572507688) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558297154224275530) (lf 117654858416186) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277089) (lf 1130514568150859812) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597575) (lf 3391851) (lf 693635708220506120) (lf 1597575)) (node (lf 1335331) (lf 112158642372632) (lf 8781623061066245931070) (lf 1335331)) (node (lf 5704884293) (lf 8043744281021662281772) (lf 5704884293) (lf 5704884293)) (node (lf 195719848296484) (lf 8043744303011894837332) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 7527046286980976582794) (lf 918820090991050763) (lf 882809985133166600) (lf 7527046286980976582794)) (node (lf 58827831877675) (lf 85769960456220) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854107422429315212) (lf 112158239719476) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 202317723713584) (lf 134701180551176) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 46732801187861) (lf 1080963975187660854) (lf 972878684514615316) (lf 46732801187861)) (node (lf 35737416572945) (lf 94561490010152) (lf 35737416572945) (lf 35737416572945)) (node (lf 9003002018649834291348) (lf 864791192469504054) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3227907) (lf 1103486372377247766) (lf 3227907) (lf 3227907))) (node (node (lf 10477894764999764770828) (lf 85765799510040) (lf 828753601907441700) (lf 10477894764999764770828)) (node (lf 34638576115755) (lf 119855223881768) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101305037) (lf 123153758814266) (lf 15101305037) (lf 15101305037)) (node (lf 3260715) (lf 1130500274902138922) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483200005) (lf 3252619) (lf 792716001010696200) (lf 2483200005)) (node (lf 15235113123) (lf 1008926169741606936) (lf 15235113123) (lf 15235113123)) (node (lf 1026937276495052932) (lf 1035922479409578028) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13208400242012121219110) (lf 1035944470984310868) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1433739) (lf 112159246352424) (lf 7231790286609372577804) (lf 1433739)) (node (lf 24741897609229) (lf 85769020981276) (lf 24741897609229) (lf 24741897609229)) (node (lf 130856783569098) (lf 117655797940276) (lf 130856783569098) (lf 130856783569098)) (node (lf 2007251) (lf 134703730999304) (lf 2007251) (lf 2007251))) (node (node (lf 84022336846697872777953286) (lf 9060679738) (lf 6272631657866327261206) (lf 84022336846697872777953286)) (node (lf 1080961229026328720) (lf 112155286732840) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9076798002144061571222) (lf 100064014827574) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195149) (lf 1130507970409906202) (lf 3195149) (lf 3195149))) (node (node (lf 2214846491) (lf 7113867288) (lf 7969759143044550311974) (lf 2214846491)) (node (lf 35738356211759) (lf 8456699944) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825364418591) (lf 8855355995265201438784) (lf 69825364418591) (lf 69825364418591)) (node (lf 3309885) (lf 134702926594110) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1368199) (lf 9060024331) (lf 972865486348091400) (lf 1368199)) (node (lf 1026915284114751620) (lf 918820090991149084) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1477229060987322376) (lf 100064014286900) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 1630361895557480490) (lf 117656200872022) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 139273) (lf 981879282806915079) (lf 747674508655378444) (lf 139273)) (node (lf 1062946280693907596) (lf 8265060165114212745244) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5704933443) (lf 1080989262411497524) (lf 5704933443) (lf 5704933443)) (node (lf 8121147495) (lf 138001058463756) (lf 8121147495) (lf 8121147495))) (node (node (lf 48929945346057) (lf 1008922873824018516) (lf 999881586957139990) (lf 48929945346057)) (node (lf 30239992635415) (lf 112155286781992) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769429) (lf 1026932871938015290) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227927) (lf 137999447277600) (lf 3227927) (lf 3227927))) (node (node (lf 14966579355) (lf 117653515960344) (lf 972878685991010346) (lf 14966579355)) (node (lf 864796144030826654) (lf 8412535047308448284716) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926440472734) (lf 1008911876761583680) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3342667) (lf 1130534361105285182) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 286739) (lf 3342687) (lf 720652908340805640) (lf 286739)) (node (lf 123705863954589) (lf 131948912001048) (lf 972885284000301124) (lf 123705863954589)) (node (lf 5570617411) (lf 8486367059599694495788) (lf 5570617411) (lf 5570617411)) (node (lf 7181492323) (lf 981896876067078220) (lf 7181492323) (lf 7181492323))) (node (node (lf 81000834017453136398098442) (lf 119855827861528) (lf 882802288551657480) (lf 81000834017453136398098442)) (node (lf 1035927981531652230) (lf 819740897712701468) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 42336231399437) (lf 105560230330420) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438291535) (lf 123153759010912) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12013707411) (lf 9329000500) (lf 720657308937617428) (lf 12013707411)) (node (lf 16040452267) (lf 981870489130188828) (lf 16040452267) (lf 16040452267)) (node (lf 119311307530437) (lf 1035927976698921014) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007277) (lf 1130514567077117972) (lf 2007277) (lf 2007277))) (node (node (lf 8043492070650799079562) (lf 1080989263955099748) (lf 855785095008075808) (lf 8043492070650799079562)) (node (lf 9076626847213796245654) (lf 112158239719464) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610379350219) (lf 1008926169741606970) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227941) (lf 1130534359360454692) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335443) (lf 3539307) (lf 792714901499052040) (lf 1335443)) (node (lf 2886000675) (lf 1035944469373550616) (lf 1071964470836248644) (lf 2886000675)) (node (lf 6778560517) (lf 963864886713696300) (lf 6778560517) (lf 6778560517)) (node (lf 15906676933) (lf 8265123246295321624660) (lf 15906676933) (lf 15906676933))) (node (node (lf 385035) (lf 1008892087498440732) (lf 909834881834975240) (lf 385035)) (node (lf 90068884532267570048622602) (lf 7527091322972686172188) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 647239) (lf 1008922871206674484) (lf 647239) (lf 647239)) (node (lf 16175177905) (lf 134701583253512) (lf 16175177905) (lf 16175177905))) (node (node (lf 117108525670533) (lf 119852807700491) (lf 7969849205141493235732) (lf 117108525670533)) (node (lf 91882494582086001678942224) (lf 954857684640038952) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 47834326425623) (lf 918834387998048310) (lf 47834326425623) (lf 47834326425623)) (node (lf 3350935) (lf 137998776188950) (lf 3350935) (lf 3350935))) (node (node (lf 86322065875085) (lf 1008892084880637976) (lf 7969759141945038684196) (lf 86322065875085)) (node (lf 483373) (lf 125351439925288) (lf 483373) (lf 483373)) (node (lf 14832738461) (lf 125352782102586) (lf 14832738461) (lf 14832738461)) (node (lf 3178801) (lf 134701583482922) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074117765) (lf 3449251) (lf 972859988789870600) (lf 11074117765)) (node (lf 55528894275619) (lf 123152416636952) (lf 55528894275619) (lf 55528894275619)) (node (lf 6912860231) (lf 94566053920812) (lf 6912860231) (lf 6912860231)) (node (lf 16040911015) (lf 1080980467258097748) (lf 16040911015) (lf 16040911015))) (node (node (lf 1695879) (lf 123154362794024) (lf 6272568601973985820684) (lf 1695879)) (node (lf 3020201997) (lf 7527136358968959959068) (lf 3020201997) (lf 3020201997)) (node (lf 794701) (lf 1035947767908483124) (lf 794701) (lf 794701)) (node (lf 2023635) (lf 134705073340424) (lf 2023635) (lf 2023635))) (node (node (lf 118208171532435) (lf 963875882433953856) (lf 747680006213517334) (lf 118208171532435)) (node (lf 1466419) (lf 123151745187880) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 981890277923356730) (lf 1777753) (lf 1777753)) (node (lf 3162383) (lf 1130514567479771162) (lf 3162383) (lf 3162383))) (node (node (lf 2080595991) (lf 94561892663320) (lf 101166210400294) (lf 2080595991)) (node (lf 69823216705583) (lf 918828887084269612) (lf 69823216705583) (lf 69823216705583)) (node (lf 105785658223678075989245982) (lf 8265096213702441074752) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3350935) (lf 138002266783818) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2751668233) (lf 123154362793995) (lf 101166075904008) (lf 2751668233)) (node (lf 1368103) (lf 1026906483658653724) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 117653516009524) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175177901) (lf 1008926171352268890) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805715085) (lf 94567329103916) (lf 882806691430170636) (lf 10805715085)) (node (lf 3288719403) (lf 918820093944234012) (lf 3288719403) (lf 3288719403)) (node (lf 5839151123) (lf 1080990361923141684) (lf 5839151123) (lf 5839151123)) (node (lf 8523800663) (lf 1130514566540247052) (lf 8523800663) (lf 8523800663))) (node (node (lf 48930482233353) (lf 981902375571374166) (lf 7969732114849716273178) (lf 48930482233353)) (node (lf 11437512784544503578646) (lf 123151745237032) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426865689) (lf 112158239719482) (lf 66526426865689) (lf 66526426865689)) (node (lf 3490073) (lf 1130534359092019232) (lf 3490073) (lf 3490073))) (node (node (lf 8191210140627843104918) (lf 126450682724376) (lf 8191327239711350259754) (lf 8191210140627843104918)) (node (lf 4362592289) (lf 918828887084318764) (lf 4362592289) (lf 4362592289)) (node (lf 53332690018337) (lf 1026926276613275712) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211601) (lf 1130525565414785092) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1106053) (lf 3375461) (lf 792710503452475400) (lf 1106053)) (node (lf 123708011454621) (lf 1008911876090232856) (lf 122058139484230) (lf 123708011454621)) (node (lf 14161584323) (lf 864785694911365164) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 1008918474770874444) (lf 15369789603) (lf 15369789603))) (node (node (lf 112711552868493) (lf 126452897726488) (lf 999895880608120840) (lf 112711552868493)) (node (lf 26940786663433) (lf 954848888547082268) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886871749) (lf 954875276826345524) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192058031) (lf 137998104625160) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161207443) (lf 131950724382772) (lf 7969732111551181389844) (lf 14161207443)) (node (lf 1450033) (lf 1008892086894460956) (lf 1450033) (lf 1450033)) (node (lf 121510599237829) (lf 100064014319670) (lf 121510599237829) (lf 121510599237829)) (node (lf 69826438225983) (lf 1103469879702585366) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1286173) (lf 131950455947370) (lf 972878685319921696) (lf 1286173)) (node (lf 12886417590) (lf 116556688949288) (lf 12886417590) (lf 12886417590)) (node (lf 9224371956933029675162) (lf 1080983764853276730) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260711) (lf 138001058676774) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1089541) (lf 3342703) (lf 81368558239752) (lf 1089541)) (node (lf 11208532131) (lf 116556688949272) (lf 999917870841004102) (lf 11208532131)) (node (lf 125908377182403) (lf 8855419034664868462636) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003074083391570215076) (lf 8412724220483030745172) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 647215) (lf 94560953106439) (lf 111055641034760) (lf 647215)) (node (lf 95669055742090) (lf 864776894657544220) (lf 95669055742090) (lf 95669055742090)) (node (lf 6375989323) (lf 1080980466318344244) (lf 6375989323) (lf 6375989323)) (node (lf 974899) (lf 16443179016) (lf 974899) (lf 974899))) (node (node (lf 116558232961156) (lf 125351036928011) (lf 909808493555925012) (lf 116558232961156)) (node (lf 132503030849709) (lf 1035922479140667432) (lf 132503030849709) (lf 132503030849709)) (node (lf 103367511432038939215151126) (lf 981884781439172662) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3383707) (lf 1103512760656707606) (lf 3383707) (lf 3383707))) (node (node (lf 121506840682637) (lf 85769960259608) (lf 101166076182564) (lf 121506840682637)) (node (lf 532509) (lf 126450951569448) (lf 532509) (lf 532509)) (node (lf 69825498701915) (lf 126452293746746) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309873) (lf 1130534359763107882) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221798021) (lf 3187075) (lf 84667093172232) (lf 13221798021)) (node (lf 55528894341157) (lf 1080989262411497496) (lf 55528894341157) (lf 55528894341157)) (node (lf 581701) (lf 100059450884148) (lf 581701) (lf 581701)) (node (lf 16108011748) (lf 1008923971389489238) (lf 16108011748) (lf 16108011748))) (node (node (lf 7600842271574581133446) (lf 9329115176) (lf 693631313126834188) (lf 7600842271574581133446)) (node (lf 95119232770189) (lf 8265006121918684200988) (lf 95119232770189) (lf 95119232770189)) (node (lf 925793) (lf 119855223881780) (lf 925793) (lf 925793)) (node (lf 2056371) (lf 1130484879725854732) (lf 2056371) (lf 2056371))) (node (node (lf 963857191810515078) (lf 954875280248963148) (lf 792716002487304214) (lf 963857191810515078)) (node (lf 12282388643) (lf 8053489704) (lf 12282388643) (lf 12282388643)) (node (lf 48934106603545) (lf 105560230330426) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293455) (lf 1130494776672829472) (lf 3293455) (lf 3293455))) (node (node (lf 6375596055) (lf 1026915279751708696) (lf 7969849215037097885734) (lf 6375596055)) (node (lf 96114251527134608856825886) (lf 1008900880973856812) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123710025162959) (lf 8265105220901695832128) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260743) (lf 138003608961118) (lf 3260743) (lf 3260743)))) (node (node (node (lf 221195) (lf 2684551179) (lf 765703198936973320) (lf 221195)) (node (lf 56628003282983) (lf 774704901304713244) (lf 56628003282983) (lf 56628003282983)) (node (lf 99740291179273090748661770) (lf 126450682773556) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 1035947769519194202) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 105557411659787) (lf 855760899712466956) (lf 1204243)) (node (lf 3154468903) (lf 8486457122796149047324) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 8053932084) (lf 14295916691) (lf 14295916691)) (node (lf 7986667575) (lf 1130485979774369812) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 117656804851798) (lf 882790194058133530) (lf 1269787)) (node (lf 105015777091751) (lf 131948912001064) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120901657) (lf 1035944469373550650) (lf 8120901657) (lf 8120901657)) (node (lf 3244315) (lf 1103478676735262756) (lf 3244315) (lf 3244315))) (node (node (lf 35736342732825) (lf 8456142872) (lf 999900284157935664) (lf 35736342732825)) (node (lf 106115691389089) (lf 1008900880973905964) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025212121) (lf 1080969471202246720) (lf 123710025212121) (lf 123710025212121)) (node (lf 3424597) (lf 134704670638150) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 155653) (lf 3490135) (lf 1130525565817438282) (lf 155653)) (node (lf 53330676293657) (lf 112155286781976) (lf 999895880608301104) (lf 53330676293657)) (node (lf 106115624272032) (lf 94566053527596) (lf 106115624272032) (lf 106115624272032)) (node (lf 1013431976714764448) (lf 8265096220299510841420) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1400971) (lf 9060171800) (lf 972868784883023880) (lf 1400971)) (node (lf 88859811120685952419553286) (lf 7822194192156302082076) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 927853687049044106) (lf 918839882200645684) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129856897103) (lf 119855224127578) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1812127763) (lf 119852807651339) (lf 5903633724897170210836) (lf 1812127763)) (node (lf 7449600047) (lf 8265105201110486532124) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 864791188308705334) (lf 1744981) (lf 1744981)) (node (lf 206716307161176) (lf 1130494775867523092) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 85231410240267290920763402) (lf 119855828156506) (lf 828752502127362080) (lf 85231410240267290920763402)) (node (lf 105015642841239) (lf 1026926274868150312) (lf 105015642841239) (lf 105015642841239)) (node (lf 15034163412) (lf 981902372551442490) (lf 15034163412) (lf 15034163412)) (node (lf 3178785) (lf 1130511269615927332) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1138823) (lf 3359079) (lf 909804095508938760) (lf 1138823)) (node (lf 8265006124671624773776) (lf 963882476215304216) (lf 882809985267433534) (lf 8265006124671624773776)) (node (lf 1613893) (lf 8412670155297269645356) (lf 1613893) (lf 1613893)) (node (lf 195719848542244) (lf 1080976068808933452) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 6346382602072256233604) (lf 85770967089180) (lf 118759604551688) (lf 6346382602072256233604)) (node (lf 1333091880732491784) (lf 1035913683047710748) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 990904631520952460) (lf 1035940071326974004) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 131407076245678) (lf 137999044263944) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 29139004497941) (lf 8456142859) (lf 7969786154746709934100) (lf 29139004497941)) (node (lf 62125695672361) (lf 85770363551772) (lf 62125695672361) (lf 62125695672361)) (node (lf 9003002018649834406036) (lf 8486367065097252634678) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3187075) (lf 1130500273559961622) (lf 3187075) (lf 3187075))) (node (node (lf 1946378261) (lf 85764591550488) (lf 7969876233336327274528) (lf 1946378261)) (node (lf 4228341803) (lf 119853881704488) (lf 4228341803) (lf 4228341803)) (node (lf 14832853197) (lf 123152416636986) (lf 14832853197) (lf 14832853197)) (node (lf 3522857) (lf 1130514568285077542) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1409392645) (lf 3391859) (lf 720658405899026440) (lf 1409392645)) (node (lf 12013854883) (lf 1080981565829988376) (lf 12013854883) (lf 12013854883)) (node (lf 1026937276964839618) (lf 1008900882584829996) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 61029808136231) (lf 1035944469642133588) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433745) (lf 105557411561479) (lf 999917870841004040) (lf 1433745)) (node (lf 3288703019) (lf 1008892084880883740) (lf 3288703019) (lf 3288703019)) (node (lf 14966972619) (lf 1026938369496236084) (lf 14966972619) (lf 14966972619)) (node (lf 2023669) (lf 138001863180296) (lf 2023669) (lf 2023669))) (node (node (lf 30238650343447) (lf 9329000506) (lf 828750302432985110) (lf 30238650343447)) (node (lf 132504104607889) (lf 100059182432296) (lf 132504104607889) (lf 132504104607889)) (node (lf 135804250415255) (lf 8855473083357955145782) (lf 135804250415255) (lf 135804250415255)) (node (lf 3293449) (lf 1130496975293464602) (lf 3293449) (lf 3293449))) (node (node (lf 990878240020267148) (lf 105557411561496) (lf 972867685371658276) (lf 990878240020267148)) (node (lf 1564735) (lf 8053932072) (lf 1564735) (lf 1564735)) (node (lf 69825364451407) (lf 131949851967546) (lf 69825364451407) (lf 69825364451407)) (node (lf 3359031) (lf 1130514568956166192) (lf 3359031) (lf 3359031)))) (node (node (node (lf 319495) (lf 3408255) (lf 882793492458504200) (lf 319495)) (node (lf 125905692565637) (lf 819740897712603164) (lf 125905692565637) (lf 125905692565637)) (node (lf 729157) (lf 1026920777309929524) (lf 729157) (lf 729157)) (node (lf 1630363545429098570) (lf 117655798104150) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 139277) (lf 864785690750451719) (lf 7453223273088327909388) (lf 139277)) (node (lf 130303739076749) (lf 7822338307344378200092) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 123153356161076) (lf 1728595) (lf 1728595)) (node (lf 2007269) (lf 1130494775330652172) (lf 2007269) (lf 2007269))) (node (node (lf 48929945346069) (lf 112158239719431) (lf 882787995034877974) (lf 48929945346069)) (node (lf 1387137825643986964) (lf 1026920777309929512) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5973401625) (lf 963882476215304250) (lf 5973401625) (lf 5973401625)) (node (lf 3277077) (lf 1130507970812559392) (lf 3277077) (lf 3277077))) (node (node (lf 14966595743) (lf 105557411659800) (lf 1071947978161831974) (lf 14966595743)) (node (lf 105565935550638) (lf 94566053478444) (lf 105565935550638) (lf 105565935550638)) (node (lf 8265145767599913156766) (lf 981890279936835648) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3244363) (lf 138001460543550) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548871) (lf 3211615) (lf 666609712007053320) (lf 548871)) (node (lf 87046201075363972919787536) (lf 123151745237016) (lf 999903583229689918) (lf 87046201075363972919787536)) (node (lf 4765294659) (lf 8043645201829859950636) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 963882478497087564) (lf 1859683) (lf 1859683))) (node (node (lf 80999653353768227677749252) (lf 112159246352408) (lf 93463186325512) (lf 80999653353768227677749252)) (node (lf 819750800901554310) (lf 774704904928591900) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1679437) (lf 1008911876090232884) (lf 1679437) (lf 1679437)) (node (lf 61030076833839) (lf 123153356243040) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5570256915) (lf 7113965575) (lf 828747003763834900) (lf 5570256915)) (node (lf 16040468655) (lf 981870487788011548) (lf 16040468655) (lf 16040468655)) (node (lf 12544182333624451366932) (lf 981884780365168694) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056411) (lf 1130507970007253012) (lf 2056411) (lf 2056411))) (node (node (lf 87421711769747) (lf 1080987064931844192) (lf 765699902281170976) (lf 87421711769747)) (node (lf 7010591510958326464662) (lf 981896874993221672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558297154224275482) (lf 1080981565829988410) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293473) (lf 1103500666968145956) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1204363) (lf 3441003) (lf 720657306387382280) (lf 1204363)) (node (lf 2617548835) (lf 963886874261880856) (lf 909834881834991684) (lf 2617548835)) (node (lf 6778626117) (lf 8265105209906579554348) (lf 6778626117) (lf 6778626117)) (node (lf 15369789637) (lf 8265105231896812109908) (lf 15369789637) (lf 15369789637))) (node (node (lf 7527046286980775231620) (lf 918820095219302428) (lf 104458302767112) (lf 7527046286980775231620)) (node (lf 58827831894059) (lf 85770363109404) (lf 58827831894059) (lf 58827831894059)) (node (lf 1062970472097415308) (lf 112158642372660) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175194349) (lf 137999715434504) (lf 16175194349) (lf 16175194349))) (node (node (lf 83417800140907063963435012) (lf 105557411708939) (lf 999900282278887444) (lf 83417800140907063963435012)) (node (lf 62126769446953) (lf 819749693805658152) (lf 62126769446953) (lf 62126769446953)) (node (lf 1761367) (lf 8043699250522946633782) (lf 1761367) (lf 1761367)) (node (lf 3252619) (lf 1130507970141470742) (lf 3252619) (lf 3252619))) (node (node (lf 88521223397525) (lf 864776894657298456) (lf 747687702794911780) (lf 88521223397525)) (node (lf 34638576050203) (lf 1026943867054456872) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101304989) (lf 125351439925306) (lf 15101304989) (lf 15101304989)) (node (lf 3309867) (lf 138001058709546) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630683653) (lf 3375481) (lf 101165136265224) (lf 4630683653)) (node (lf 8338730055520019054755) (lf 119854821228568) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670172895966150788) (lf 8855473077860397006892) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13208400238163494748198) (lf 1080980466318524500) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1695883) (lf 112155286634507) (lf 666609715362562060) (lf 1695883)) (node (lf 3288703013) (lf 1080949679992553500) (lf 3288703013) (lf 3288703013)) (node (lf 647245) (lf 117656200593460) (lf 647245) (lf 647245)) (node (lf 2007219) (lf 138002265882632) (lf 2007219) (lf 2007219))) (node (node (lf 84023517438318590189256710) (lf 8053538827) (lf 6493992586751244533782) (lf 84023517438318590189256710)) (node (lf 8855301943827497320592) (lf 116553870114856) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1108004270019068054) (lf 918839882200645690) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3244301) (lf 1130511268944838682) (lf 3244301) (lf 3244301))) (node (node (lf 2214846487) (lf 8053391384) (lf 828759099599880230) (lf 2214846487)) (node (lf 69823350956087) (lf 819749693805723692) (lf 69823350956087) (lf 69823350956087)) (node (lf 105784551419033653416149022) (lf 918839885153534016) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244351) (lf 138001461477438) (lf 3244351) (lf 3244351)))) (node (node (node (lf 22541666230281) (lf 100064618266635) (lf 747687700647411720) (lf 22541666230281)) (node (lf 125355399856260) (lf 954848888546983964) (lf 125355399856260) (lf 125355399856260)) (node (lf 1663051) (lf 105557411708980) (lf 1663051) (lf 1663051)) (node (lf 13355938164155175485482) (lf 8486511200076538052698) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 3288604689) (lf 1008900883591462956) (lf 7969759128750899150860) (lf 3288604689)) (node (lf 1062944631225090188) (lf 8486421093999130017820) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5704933395) (lf 125352379449396) (lf 5704933395) (lf 5704933395)) (node (lf 8121147479) (lf 1130507969470382092) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143619751945) (lf 1026937272333533268) (lf 1071939182068809750) (lf 18143619751945)) (node (lf 34638307581975) (lf 116553870164008) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287332377) (lf 1035940071326974010) (lf 53332287332377) (lf 53332287332377)) (node (lf 3277079) (lf 1130514567882424352) (lf 3277079) (lf 3277079))) (node (node (lf 12819095703) (lf 119852807651352) (lf 882798990151155754) (lf 12819095703)) (node (lf 105015575691422) (lf 819749697295401004) (lf 105015575691422) (lf 105015575691422)) (node (lf 1004422578034032798) (lf 1008911877701107776) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3391821) (lf 134703328313412) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 548883) (lf 3440993) (lf 738667307118723080) (lf 548883)) (node (lf 123708011454623) (lf 8053538840) (lf 1071964475802632260) (lf 123708011454623)) (node (lf 6644359235) (lf 864785693569187884) (lf 6644359235) (lf 6644359235)) (node (lf 7181459491) (lf 8855419052257054507084) (lf 7181459491) (lf 7181459491))) (node (node (lf 95117487743109) (lf 123154362794008) (lf 96761721257992) (lf 95117487743109)) (node (lf 8486322024707295297670) (lf 85765799706652) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5167947789) (lf 1080969471201902644) (lf 5167947789) (lf 5167947789)) (node (lf 110620845065368920025317422) (lf 1080990361923174502) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161191059) (lf 131948911951879) (lf 7969714097152671875092) (lf 14161191059)) (node (lf 12819226791) (lf 1008892085552283676) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530389) (lf 100062672142390) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007261) (lf 1130525562193559572) (lf 2007261) (lf 2007261))) (node (node (lf 981871590655615114) (lf 125353386246244) (lf 882806692772347936) (lf 981871590655615114)) (node (lf 9076653869361651826838) (lf 963886874261880872) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066907) (lf 1026940568519524410) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162407) (lf 1130496976098770982) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 3244399) (lf 101165002031112) (lf 1597587)) (node (lf 3422871587) (lf 116555346771992) (lf 8781623064364780814404) (lf 3422871587)) (node (lf 55531042086981) (lf 8265123224305089069100) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676901) (lf 981901274113589332) (lf 15906676901) (lf 15906676901))) (node (node (lf 253959) (lf 85769020735495) (lf 972885277557686280) (lf 253959)) (node (lf 90068884532267569981440010) (lf 7822239228152575868956) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 778319) (lf 1026937269984591924) (lf 778319) (lf 778319)) (node (lf 132507124990128) (lf 138000118136840) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 85771907383428) (lf 119856096297018) (lf 882786895523250196) (lf 85771907383428)) (node (lf 91882494649641645491191824) (lf 963864884028997672) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232641372183) (lf 963870384271835190) (lf 52232641372183) (lf 52232641372183)) (node (lf 3482023) (lf 1130514567211335702) (lf 3482023) (lf 3482023))) (node (node (lf 121506572230797) (lf 1026906483658555416) (lf 828759099465662500) (lf 121506572230797)) (node (lf 483357) (lf 1080989262411497512) (lf 483357) (lf 483357)) (node (lf 1826911) (lf 126450951569466) (lf 1826911) (lf 1826911)) (node (lf 3211569) (lf 138000118366250) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221601413) (lf 3473785) (lf 720660604922314760) (lf 13221601413)) (node (lf 29140078370853) (lf 1080987063388209176) (lf 29140078370853) (lf 29140078370853)) (node (lf 6912925767) (lf 94566456573996) (lf 6912925767) (lf 6912925767)) (node (lf 1108016365720846502) (lf 116556689244244) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1433759) (lf 125353654517800) (lf 6493929530858903093260) (lf 1433759)) (node (lf 11068262641749675245580) (lf 7822284264148849655836) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 925773) (lf 119853881704500) (lf 925773) (lf 925773)) (node (lf 2023603) (lf 138003608223752) (lf 2023603) (lf 2023603))) (node (node (lf 118209782145171) (lf 1008911878707740736) (lf 6494019608349008805910) (lf 118209782145171)) (node (lf 3691421747) (lf 125351036878888) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348821) (lf 1008911876090232890) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211535) (lf 1130525562596212762) (lf 3211535) (lf 3211535))) (node (node (lf 4228112411) (lf 954857684640038936) (lf 972878685722574886) (lf 4228112411)) (node (lf 69823216672815) (lf 954857684640104492) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025195735) (lf 954868682172563520) (lf 123710025195735) (lf 123710025195735)) (node (lf 3440961) (lf 134704671424600) (lf 3440961) (lf 3440961)))) (node (node (node (lf 79790579942186610048679940) (lf 131950455947275) (lf 882795691481792520) (lf 79790579942186610048679940)) (node (lf 30239321546787) (lf 85769020833820) (lf 30239321546787) (lf 30239321546787)) (node (lf 58829979639883) (lf 119852807700532) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676941) (lf 1008926171754922074) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879456909) (lf 3892740107) (lf 101164465569804) (lf 11879456909)) (node (lf 3288719399) (lf 918820094346887196) (lf 3288719399) (lf 3288719399)) (node (lf 14430150867) (lf 126451891093556) (lf 14430150867) (lf 14430150867)) (node (lf 8523800631) (lf 1130525561656688652) (lf 8523800631) (lf 8523800631))) (node (node (lf 10330573011789929414664) (lf 1008923973335646294) (lf 7969759136447480545306) (lf 10330573011789929414664)) (node (lf 105015777091763) (lf 125351036928040) (lf 105015777091763) (lf 105015777091763)) (node (lf 8120967257) (lf 112158642372666) (lf 8120967257) (lf 8120967257)) (node (lf 3522841) (lf 1103473179177041956) (lf 3522841) (lf 3522841))) (node (node (lf 1318945) (lf 7113965592) (lf 8781623050071129653290) (lf 1318945)) (node (lf 35738356162593) (lf 954857684640153644) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510338081) (lf 1035933474525855808) (lf 6510338081) (lf 6510338081)) (node (lf 3244369) (lf 1130534361507938372) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138821) (lf 3391845) (lf 101164465094664) (lf 1138821)) (node (lf 123708011454609) (lf 1026926274868150296) (lf 130854232637510) (lf 123708011454609)) (node (lf 15235326147) (lf 8265060173910305767468) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 1008918475173527628) (lf 15504007363) (lf 15504007363))) (node (node (lf 95118293049477) (lf 9060565016) (lf 104465953177608) (lf 95118293049477)) (node (lf 26940786647049) (lf 963856087936040988) (lf 26940786647049) (lf 26940786647049)) (node (lf 112713566560397) (lf 963882476215304244) (lf 112713566560397) (lf 112713566560397)) (node (lf 131957436235982) (lf 134700106678280) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 12013756563) (lf 9060679732) (lf 747678906701889556) (lf 12013756563)) (node (lf 35737416622121) (lf 1035913683316555804) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510599237781) (lf 7527136373262611120182) (lf 121510599237781) (lf 121510599237781)) (node (lf 1720444884563640414) (lf 1130491477466808342) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 18143888236565) (lf 9329115242) (lf 999900283084193824) (lf 18143888236565)) (node (lf 12886417590) (lf 1026938369496236072) (lf 12886417590) (lf 12886417590)) (node (lf 9224371956933029609626) (lf 119854821228602) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3309863) (lf 1130507971215212582) (lf 3309863) (lf 3309863)))) (node (node (node (lf 872488965) (lf 3408241) (lf 909808493555515400) (lf 872488965)) (node (lf 11476967587) (lf 981902372551442456) (lf 1071975465952673862) (lf 11476967587)) (node (lf 125908377247941) (lf 981879285223211052) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 8855446078252865290324) (lf 1892455) (lf 1892455))) (node (node (lf 81605370723245044590002182) (lf 94560953106443) (lf 118753161953288) (lf 81605370723245044590002182)) (node (lf 94569476931722) (lf 918820090991296540) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449731147) (lf 116556286296116) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 16845832200) (lf 811091) (lf 811091))) (node (node (lf 954848892909928580) (lf 126450682773515) (lf 972858889278636052) (lf 954848892909928580)) (node (lf 132504104607919) (lf 94565113888808) (lf 132504104607919) (lf 132504104607919)) (node (lf 122610110882003) (lf 8855419040162426601526) (lf 122610110882003) (lf 122610110882003)) (node (lf 3178761) (lf 1130534358420930582) (lf 3178761) (lf 3178761))) (node (node (lf 121506572181645) (lf 85770362912792) (lf 972878685588357156) (lf 121506572181645)) (node (lf 434221) (lf 1080990361923141672) (lf 434221) (lf 434221)) (node (lf 69825498701911) (lf 131948912394298) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391797) (lf 138001058758704) (lf 3391797) (lf 3391797)))) (node (node (node (lf 882795696851353733) (lf 3219847) (lf 738678302235164680) (lf 882795696851353733)) (node (lf 88253503491431971867082756) (lf 8053932056) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4765294601) (lf 864791188308672564) (lf 4765294601) (lf 4765294601)) (node (lf 1884388) (lf 8855446079352376918102) (lf 1884388) (lf 1884388))) (node (node (lf 1187857) (lf 94561490010123) (lf 8781343810401557757964) (lf 1187857)) (node (lf 130303739125925) (lf 8412580074508629049372) (lf 130303739125925) (lf 130303739125925)) (node (lf 794641) (lf 1026943867054456884) (lf 794641) (lf 794641)) (node (lf 1859795) (lf 1130485979237498892) (lf 1859795) (lf 1859795))) (node (node (lf 963870385950048390) (lf 963882479503720524) (lf 101165136658454) (lf 963870385950048390)) (node (lf 12282388627) (lf 8456142888) (lf 12282388627) (lf 12282388627)) (node (lf 6510288983) (lf 1080969471201902650) (lf 6510288983) (lf 6510288983)) (node (lf 3326223) (lf 1130496975696117792) (lf 3326223) (lf 3326223))) (node (node (lf 6375858207) (lf 94566053412888) (lf 882796791127900198) (lf 6375858207)) (node (lf 96114251527134608588390430) (lf 1026915279751774252) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123710025162911) (lf 963875881427320896) (lf 123710025162911) (lf 123710025162911)) (node (lf 3293511) (lf 134706147819630) (lf 3293511) (lf 3293511)))) (node (node (node (lf 352267) (lf 94567060045848) (lf 792724797103849480) (lf 352267)) (node (lf 56628540153895) (lf 6715389547731715719196) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291233317385855918090) (lf 7114014772) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856929895) (lf 1080983764853407834) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1543675923) (lf 112159246352436) (lf 882782497476739084) (lf 1543675923)) (node (lf 4228243499) (lf 8855392004271011168284) (lf 4228243499) (lf 4228243499)) (node (lf 14698602707) (lf 8456585268) (lf 14698602707) (lf 14698602707)) (node (lf 16577781975) (lf 1130488178797658132) (lf 16577781975) (lf 16577781975))) (node (node (lf 50029725442067) (lf 117656804900950) (lf 1071941381092065306) (lf 50029725442067)) (node (lf 105015777091735) (lf 8053538856) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709622509781) (lf 116555346772026) (lf 123709622509781) (lf 123709622509781)) (node (lf 3277083) (lf 1130500274499485732) (lf 3277083) (lf 3277083))) (node (node (lf 53328528777241) (lf 100059450884120) (lf 855780690921766960) (lf 53328528777241)) (node (lf 106115691323553) (lf 1026915279751823404) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025212065) (lf 105561170198592) (lf 123710025212065) (lf 123710025212065)) (node (lf 3473749) (lf 138003205521478) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 286725) (lf 3359067) (lf 1130534361910591562) (lf 286725)) (node (lf 87045020344130017658339344) (lf 116553870163992) (lf 8191327243009885143088) (lf 87045020344130017658339344)) (node (lf 106115624206496) (lf 94566456180780) (lf 106115624206496) (lf 106115624206496)) (node (lf 123709958095008) (lf 8855392030659290234956) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 1663115) (lf 3892510731) (lf 792726996127137800) (lf 1663115)) (node (lf 88859811120685952352403462) (lf 8043555121041219354652) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 981897982156300426) (lf 954868679756480564) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69826572574799) (lf 1035951067651424352) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3422740499) (lf 123154362794036) (lf 828744804740546580) (lf 3422740499)) (node (lf 11879702699) (lf 963856090620674076) (lf 11879702699) (lf 11879702699)) (node (lf 48933972254741) (lf 918834384642457654) (lf 48933972254741) (lf 48933972254741)) (node (lf 25233924214) (lf 1130496974890811412) (lf 25233924214) (lf 25233924214))) (node (node (lf 85232590831888008332066826) (lf 119856096591962) (lf 738678304516898848) (lf 85232590831888008332066826)) (node (lf 100617327796375) (lf 105560230330408) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 1008923970718318650) (lf 1794139) (lf 1794139)) (node (lf 3211553) (lf 134701180829732) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1204359) (lf 3408231) (lf 972854491231649800) (lf 1204359)) (node (lf 1008911880453079184) (lf 1026932871938015256) (lf 972881979022819390) (lf 1008911880453079184)) (node (lf 5167947843) (lf 954857687056285740) (lf 5167947843) (lf 5167947843)) (node (lf 1603336999258325028) (lf 1080976069211586636) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 7526974222789667537028) (lf 85765396856843) (lf 122058139484168) (lf 7526974222789667537028)) (node (lf 1400875) (lf 85769020932124) (lf 1400875) (lf 1400875)) (node (lf 1062962225558880396) (lf 112157300195380) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1974385) (lf 134700912082952) (lf 1974385) (lf 1974385))) (node (node (lf 46731190542357) (lf 864791188308672523) (lf 855785094202769428) (lf 46731190542357)) (node (lf 62126769446957) (lf 1080949680932519964) (lf 62126769446957) (lf 62126769446957)) (node (lf 9002984002601856041108) (lf 864791191127326774) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195139) (lf 134702523662358) (lf 3195139) (lf 3195139))) (node (node (lf 18143888187405) (lf 774704900767711256) (lf 972865486348402720) (lf 18143888187405)) (node (lf 4228341787) (lf 1080983764853276712) (lf 4228341787) (lf 4228341787)) (node (lf 14832853149) (lf 1080987063388209210) (lf 14832853149) (lf 14832853149)) (node (lf 3195179) (lf 1130525563401519142) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483134469) (lf 3424627) (lf 738672804676943880) (lf 2483134469)) (node (lf 15235080355) (lf 117655797940248) (lf 15235080355) (lf 15235080355)) (node (lf 954875284410613892) (lf 1026915281094344748) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 65427854647335) (lf 8855473099850629562452) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1695889) (lf 105557411561483) (lf 1071975465952673800) (lf 1695889)) (node (lf 26941055131661) (lf 1026906483658801180) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 117654858416180) (lf 16040714443) (lf 16040714443)) (node (lf 2056437) (lf 16442245128) (lf 2056437) (lf 2056437))) (node (node (lf 47830836387863) (lf 131948912001035) (lf 720658408449245206) (lf 47830836387863)) (node (lf 864788446912544912) (lf 3892740136) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1108007568621101266) (lf 1035927978309894198) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3326217) (lf 1130500273828397082) (lf 3326217) (lf 3326217))) (node (node (lf 990879889489035404) (lf 123151745089560) (lf 7969903257133114802212) (lf 990879889489035404)) (node (lf 35738356244535) (lf 8456585256) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825364451359) (lf 8456699962) (lf 69825364451359) (lf 69825364451359)) (node (lf 3522871) (lf 1130525564072607792) (lf 3522871) (lf 3522871)))) (node (node (node (lf 581639) (lf 3441023) (lf 87965628104712) (lf 581639)) (node (lf 94569074278532) (lf 85765799608348) (lf 94569074278532) (lf 94569074278532)) (node (lf 565257) (lf 100062672109620) (lf 565257) (lf 565257)) (node (lf 1630363545429098538) (lf 117656200757334) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 2214731785) (lf 918828891043889196) (lf 7969732107153134878732) (lf 2214731785)) (node (lf 792728653582860428) (lf 7896125283639350624284) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839167571) (lf 123153758814260) (lf 5839167571) (lf 5839167571)) (node (lf 2007253) (lf 1130496974353940492) (lf 2007253) (lf 2007253))) (node (node (lf 18143619768329) (lf 112159515148364) (lf 909809593067552790) (lf 18143619768329)) (node (lf 1499191) (lf 100064014286888) (lf 1499191) (lf 1499191)) (node (lf 66526426882073) (lf 981896874993221690) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162391) (lf 1130511269347491872) (lf 3162391) (lf 3162391))) (node (node (lf 10671579287) (lf 112155286732824) (lf 8191327237512327004198) (lf 10671579287)) (node (lf 105565935550622) (lf 94566456131628) (lf 105565935550622) (lf 105565935550622)) (node (lf 1008928926708973726) (lf 981890280339488832) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3260747) (lf 1130514569895690302) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 155659) (lf 3277151) (lf 675616911396012040) (lf 155659)) (node (lf 87046201075363972785569808) (lf 125351036928024) (lf 107764488126532) (lf 87046201075363972785569808)) (node (lf 5033730115) (lf 8265006130714777223212) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 8265123241897275113548) (lf 6913040483) (lf 6913040483))) (node (node (lf 81000833945388945089052676) (lf 116557292929048) (lf 972870983906312200) (lf 81000833945388945089052676)) (node (lf 1035923583015338118) (lf 8855211860285916020764) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5167996997) (lf 1026926274868150324) (lf 5167996997) (lf 5167996997)) (node (lf 69826438324303) (lf 123153758896224) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10134659219) (lf 9060565044) (lf 693635711173345300) (lf 10134659219)) (node (lf 11745452199) (lf 8855419025868775440412) (lf 11745452199) (lf 11745452199)) (node (lf 1531270608053633044) (lf 1008906378532044854) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2056429) (lf 134700107087892) (lf 2056429) (lf 2056429))) (node (node (lf 120407060603027) (lf 123154362990688) (lf 7969759139746015428640) (lf 120407060603027)) (node (lf 9076653869361651925158) (lf 112157300195368) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558297154224209946) (lf 117655797940282) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178789) (lf 1103503965503078436) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335435) (lf 3457387) (lf 738671705165299720) (lf 1335435)) (node (lf 2885984291) (lf 1008922871206674456) (lf 972885277557702724) (lf 2885984291)) (node (lf 6778691653) (lf 963864885371519020) (lf 6778691653) (lf 6778691653)) (node (lf 15369789605) (lf 963886876543598676) (lf 15369789605) (lf 15369789605))) (node (node (lf 253969) (lf 954848891969896476) (lf 972881979022753800) (lf 253969)) (node (lf 90067113590792198824411146) (lf 819740897981153308) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 963886874261880884) (lf 1695823) (lf 1695823)) (node (lf 132507192107185) (lf 134701314785288) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 83418980732527781374738436) (lf 112159514787898) (lf 1071957876316946452) (lf 83418980732527781374738436)) (node (lf 62125695639569) (lf 94561892663336) (lf 62125695639569) (lf 62125695639569)) (node (lf 52232775720983) (lf 8486421108292781178934) (lf 52232775720983) (lf 52232775720983)) (node (lf 3285391) (lf 1130511268676403222) (lf 3285391) (lf 3285391))) (node (node (lf 88521223397517) (lf 918820090991050776) (lf 7969741127546529169444) (lf 88521223397517)) (node (lf 532539) (lf 123153356161064) (lf 532539) (lf 532539)) (node (lf 14832804045) (lf 1080989262411497530) (lf 14832804045) (lf 14832804045)) (node (lf 3326251) (lf 1130507971483648042) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630814725) (lf 3408249) (lf 882787994900283400) (lf 4630814725)) (node (lf 1351717) (lf 119855223881752) (lf 1351717) (lf 1351717)) (node (lf 1026937276964839556) (lf 1035922480751755308) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16040911075) (lf 116556286476372) (lf 16040911075) (lf 16040911075))) (node (node (lf 1302663) (lf 116557292929064) (lf 7453151215494289850380) (lf 1302663)) (node (lf 26941055082509) (lf 85769960505372) (lf 26941055082509) (lf 26941055082509)) (node (lf 794703) (lf 1008926169741606964) (lf 794703) (lf 794703)) (node (lf 2056439) (lf 134704670638088) (lf 2056439) (lf 2056439))) (node (node (lf 84023517546408279848181766) (lf 8456192011) (lf 828752501456273430) (lf 84023517546408279848181766)) (node (lf 1080969475564880016) (lf 117653515960360) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1108007568621101206) (lf 954868679756480570) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3260685) (lf 134700509741082) (lf 3260685) (lf 3260685))) (node (node (lf 4228128799) (lf 8456044568) (lf 792724798580326438) (lf 4228128799)) (node (lf 34638576148527) (lf 94561892728876) (lf 34638576148527) (lf 34638576148527)) (node (lf 105785658228184424664121374) (lf 918839885556187200) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277119) (lf 16443179078) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1677860873) (lf 112159246352395) (lf 765702099425329160) (lf 1677860873)) (node (lf 1026915284114751620) (lf 981870486713860124) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 50032947060803) (lf 112155286782004) (lf 50032947060803) (lf 50032947060803)) (node (lf 16175177957) (lf 1008926170412744794) (lf 16175177957) (lf 16175177957))) (node (node (lf 270353) (lf 94567328989228) (lf 792710504929165324) (lf 270353)) (node (lf 1062946280693858444) (lf 918820093004709916) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107619411) (lf 125352782102580) (lf 6107619411) (lf 6107619411)) (node (lf 8121147447) (lf 134699570216972) (lf 8121147447) (lf 8121147447))) (node (node (lf 48930482233365) (lf 1080980467862077524) (lf 828750302701420570) (lf 48930482233365)) (node (lf 65424633159703) (lf 117653516009512) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901717) (lf 112157300195386) (lf 8120901717) (lf 8120901717)) (node (lf 3293463) (lf 1130522264463933472) (lf 3293463) (lf 3293463))) (node (node (lf 14966579351) (lf 123151745187864) (lf 972870983906541610) (lf 14966579351)) (node (lf 1581121) (lf 819749698637578284) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 1026926275271098432) (lf 1843297) (lf 1843297)) (node (lf 3490125) (lf 138001863196740) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548899) (lf 3490145) (lf 747674506507681800) (lf 548899)) (node (lf 106113677893777) (lf 8456192024) (lf 111063023042630) (lf 106113677893777)) (node (lf 6644392003) (lf 8855301941074556616748) (lf 6644392003) (lf 6644392003)) (node (lf 15504023779) (lf 981896877006602316) (lf 15504023779) (lf 15504023779))) (node (node (lf 95118293082253) (lf 123154631229464) (lf 909823886718533640) (lf 95118293082253)) (node (lf 26940786663461) (lf 864776894657495068) (lf 26940786663461) (lf 26940786663461)) (node (lf 1495237412451287052) (lf 105561169854516) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 110621361578709332299202606) (lf 126452293894246) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10403111059) (lf 131950455947316) (lf 828752501322055700) (lf 10403111059)) (node (lf 16040452263) (lf 8855446047466539712540) (lf 16040452263) (lf 16040452263)) (node (lf 121510330785989) (lf 1080963973643714614) (lf 121510330785989) (lf 121510330785989)) (node (lf 1941725) (lf 1130534358286712852) (lf 1941725) (lf 1941725))) (node (node (lf 981870491076804746) (lf 126452897874022) (lf 101165807747104) (lf 981870491076804746)) (node (lf 9076653868811560468630) (lf 1026937269984591912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245001371) (lf 1035947767908483130) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211559) (lf 1103478676869480486) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597603) (lf 3285391) (lf 855765297221763080) (lf 1597603)) (node (lf 6644097059) (lf 1080980466318344216) (lf 972888576092618822) (lf 6644097059)) (node (lf 117111747289283) (lf 8486484153190006341676) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369543845) (lf 981901275053113428) (lf 15369543845) (lf 15369543845))) (node (node (lf 385055) (lf 1080949681536499740) (lf 999906875724562440) (lf 385055)) (node (lf 783720904639398026) (lf 8855256896282189807644) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 909391) (lf 1035944469373550644) (lf 909391) (lf 909391)) (node (lf 974947) (lf 134701985955848) (lf 974947) (lf 974947))) (node (node (lf 954848892909928580) (lf 123154631229498) (lf 7453367392674450538516) (lf 954848892909928580)) (node (lf 91882494649641645491159056) (lf 981879282806915112) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 65426780905495) (lf 8265123229802647207990) (lf 65426780905495) (lf 65426780905495)) (node (lf 3514795) (lf 1130522263792844822) (lf 3514795) (lf 3514795))) (node (node (lf 88521223348365) (lf 1035913683047514136) (lf 792723699068698660) (lf 88521223348365)) (node (lf 532533) (lf 125352379449384) (lf 532533) (lf 532533)) (node (lf 53332690034775) (lf 1080990361923141690) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244337) (lf 1130514568553513002) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074183301) (lf 3506553) (lf 101165404733448) (lf 11074183301)) (node (lf 55528357437477) (lf 123153356161048) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630687883331) (lf 1080958477025542188) (lf 56630687883331) (lf 56630687883331)) (node (lf 16175128805) (lf 981902374564741206) (lf 16175128805) (lf 16175128805))) (node (node (lf 1695903) (lf 126450682626059) (lf 675616914617319436) (lf 1695903)) (node (lf 97318390292645) (lf 7896071240443822080028) (lf 97318390292645) (lf 97318390292645)) (node (lf 630801) (lf 1080983764853276724) (lf 630801) (lf 630801)) (node (lf 2056419) (lf 134706147213320) (lf 2056419) (lf 2056419))) (node (node (lf 118209782210711) (lf 1026926274868150279) (lf 765694404723032086) (lf 118209782210711)) (node (lf 3959857203) (lf 7113965608) (lf 3959857203) (lf 3959857203)) (node (lf 5973401685) (lf 1026926274868150330) (lf 5973401685) (lf 5973401685)) (node (lf 3244303) (lf 1130534358689366042) (lf 3244303) (lf 3244303))) (node (node (lf 6375596059) (lf 963864884028997656) (lf 999900283486847014) (lf 6375596059)) (node (lf 69823216672799) (lf 963864884029063212) (lf 69823216672799) (lf 69823216672799)) (node (lf 123710025195727) (lf 954868682575216704) (lf 123710025195727) (lf 123710025195727)) (node (lf 3547567) (lf 138003206307928) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1138699) (lf 85770966892568) (lf 90164651393032) (lf 1138699)) (node (lf 56627600613411) (lf 1080949679992406044) (lf 56627600613411) (lf 56627600613411)) (node (lf 58829979607107) (lf 123151745237044) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906676909) (lf 1035947768177016922) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879587985) (lf 9328607284) (lf 909828289194442764) (lf 11879587985)) (node (lf 4228259887) (lf 7896161312436369653788) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 126452293746740) (lf 14698586323) (lf 14698586323)) (node (lf 7986798679) (lf 1130534357749841932) (lf 7986798679) (lf 7986798679))) (node (node (lf 10330573015638421454856) (lf 1008923970718318603) (lf 972878684917268506) (lf 10330573015638421454856)) (node (lf 101717107957927) (lf 126450682773544) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288921) (lf 963886874261880890) (lf 6510288921) (lf 6510288921)) (node (lf 3162395) (lf 1130494776941264932) (lf 3162395) (lf 3162395))) (node (node (lf 35736342749213) (lf 131948911951896) (lf 101166881488944) (lf 35736342749213)) (node (lf 1441187619047604256) (lf 963864884029112364) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6510288929) (lf 8855473088855513284672) (lf 6510288929) (lf 6510288929)) (node (lf 3342673) (lf 134703730999366) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 855760899175186440) (lf 1204357)) (node (lf 864779649745649808) (lf 1080969471201902616) (lf 972888582535184458) (lf 864779649745649808)) (node (lf 14161633475) (lf 918828890037256236) (lf 14161633475) (lf 14161633475)) (node (lf 15504007331) (lf 1026932873280389196) (lf 15504007331) (lf 15504007331))) (node (node (lf 112710479093893) (lf 131950455947288) (lf 107764488110088) (lf 112710479093893)) (node (lf 1333091880732508196) (lf 981870486713958428) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 121509793800333) (lf 981896874993221684) (lf 121509793800333) (lf 121509793800333)) (node (lf 131957436235950) (lf 137998641561608) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 14161240211) (lf 8053489675) (lf 7969759133148945661972) (lf 14161240211)) (node (lf 62125695688745) (lf 1035913684658733084) (lf 62125695688745) (lf 62125695688745)) (node (lf 119311307415701) (lf 7822284278442500816950) (lf 119311307415701) (lf 119311307415701)) (node (lf 1720444884563640382) (lf 1130493676490096662) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 18143888236557) (lf 131950456012912) (lf 855771894828744736) (lf 18143888236557)) (node (lf 1515702) (lf 117654858416168) (lf 1515702) (lf 1515702)) (node (lf 9224362949183415074970) (lf 119855223881786) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326247) (lf 1130511269750145062) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409359877) (lf 3457393) (lf 972858889278226440) (lf 1409359877)) (node (lf 12013838499) (lf 1008923970718318616) (lf 8781623067663315697738) (lf 12013838499)) (node (lf 117111747289221) (lf 8412724198492798189612) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029808365639) (lf 1008922872817385556) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1187979) (lf 94567328481320) (lf 122052099489800) (lf 1187979)) (node (lf 95668988559498) (lf 954848888547131420) (lf 95668988559498) (lf 95668988559498)) (node (lf 6375989319) (lf 116556688949300) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 134702925594632) (lf 811059) (lf 811059))) (node (node (lf 116558702747780) (lf 7114014727) (lf 999880487445512212) (lf 116558702747780)) (node (lf 106114751766673) (lf 1080958476085461032) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311441748119) (lf 981884782781349942) (lf 119311441748119) (lf 119311441748119)) (node (lf 3211529) (lf 1130491477735243802) (lf 3211529) (lf 3211529))) (node (node (lf 720662262378037388) (lf 94560953106456) (lf 855774093852000292) (lf 720662262378037388)) (node (lf 434205) (lf 126451891093544) (lf 434205) (lf 434205)) (node (lf 69825498701903) (lf 8053932090) (lf 69825498701903) (lf 69825498701903)) (node (lf 3473717) (lf 1130507971886301232) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1105927) (lf 3416479) (lf 747685501624123400) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 8456699928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 729159) (lf 918834384642424884) (lf 729159) (lf 729159)) (node (lf 1966310) (lf 1008923972329013334) (lf 1966310) (lf 1966310))) (node (node (lf 1140957193) (lf 94567328546860) (lf 828750301761896460) (lf 1140957193)) (node (lf 130303739125901) (lf 864776897476165660) (lf 130303739125901) (lf 130303739125901)) (node (lf 925713) (lf 1035951066443415604) (lf 925713) (lf 925713)) (node (lf 1859763) (lf 1130488178260787212) (lf 1859763) (lf 1859763))) (node (node (lf 963870386419851398) (lf 1008918475777507404) (lf 972878684648833046) (lf 963870386419851398)) (node (lf 100067571941522) (lf 100059450884136) (lf 100067571941522) (lf 100067571941522)) (node (lf 66526963769431) (lf 105561169854522) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178773) (lf 1130500274231050272) (lf 3178773) (lf 3178773))) (node (node (lf 10805829787) (lf 94566456066072) (lf 909818389160575014) (lf 10805829787)) (node (lf 96114251522628260181950494) (lf 1035922479140732972) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 122610245099727) (lf 8265123235300205346880) (lf 122610245099727) (lf 122610245099727)) (node (lf 3342663) (lf 138004682702958) (lf 3342663) (lf 3342663)))) (node (node (node (lf 614411) (lf 3489857543) (lf 101166210138120) (lf 614411)) (node (lf 88858040197222780681601030) (lf 774704901707366428) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 113813212455107) (lf 131948912001076) (lf 113813212455107) (lf 113813212455107)) (node (lf 69826572574827) (lf 119854821359706) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1812111379) (lf 112155286732811) (lf 972854491232124940) (lf 1812111379)) (node (lf 7449468971) (lf 954848890963263516) (lf 7449468971) (lf 7449468971)) (node (lf 14430134467) (lf 131949449314356) (lf 14430134467) (lf 14430134467)) (node (lf 16577781943) (lf 1103469879568367636) (lf 16577781943) (lf 16577781943))) (node (node (lf 50031738724379) (lf 1008926172627337306) (lf 8781623041275036631066) (lf 50031738724379)) (node (lf 135802505339063) (lf 8456192040) (lf 135802505339063) (lf 135802505339063)) (node (lf 123159866687700) (lf 1080980466318344250) (lf 123159866687700) (lf 123159866687700)) (node (lf 3293467) (lf 134702523777060) (lf 3293467) (lf 3293467))) (node (node (lf 53328528777233) (lf 864791188308672536) (lf 882802288686039088) (lf 53328528777233)) (node (lf 106115288670369) (lf 1035922479140782124) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025179297) (lf 105561572851776) (lf 123710025179297) (lf 123710025179297)) (node (lf 3490133) (lf 134705073340486) (lf 3490133) (lf 3490133)))))))
set_option maxRecDepth 524288 in
private def p39868 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ea478b829b25d200fc3ca87250e7a01d47ef816306fa3cf297ed30925f94c3e0d7931ca5f74c247b992fb07c94c2676c87e7004a0b6c7dd9313062a3ea406882e11f920bcc03e83e707ca0fbc98743e78fce00941708fc905360b6c7dd823305e60d9c98483e6a66f0cc4940827ea667216c3ca531383ea1f9c01282e11f920b6c7dd83e908124c4c76c47e78fce032499b47e79dee009499893251ee6038418580790e224ccc7dd87e7266e033c0f881ed03d2402c79e8f570386067c99c81671db14ce6082806325ae4bb498a80bd05f63ea4146836702961d9c3b487250e521e143bc8209030e06142dd82ad16494cde012933106164cda3f3c02526620c2c3f39337a5f20fa23f3cef7004a4cc49928f7300664c447ab819f26663eec38782ed04763ea417d8065006e038497680790e1a035c0f881ed0916402c79e900725ae04142c487e6a66b21743bc53339dee009499893251ee60384976830b00f20b0438682d7057e3e4c0198037008e4c447ab819f011a1d24392877726660fa406b81f103da122c8058f3d200e04142c48186a667009497c93318e1e4cbe17582ef010a0c449955329804a1c3c05f80c3018a0fa419f932905d64cb6177932b847a0afa994c025018603141f4833f1f920fbc96880c7017e0b04386809b01e6121c7b984091db2401c976837b00c201fc7d482f505364b72993c49d2006116c7fa47e7830e02f43bc872f90ba1d52006c1870ef21df4394872f0eaa1f9c05e800d08f14c960f1830b07fa0fa2012c0251fbd4c8e3be88370fcd4c56082806326294c861f480db07de12bc10380bd263f4b7c3c2531d8e1a4c060418194a5b74b6c0cf80811ded4b561f283ed06161022804c6db0d9e01a4035839325a900961388fbb2012009401380c1019e034495e8ed907d24c647ab83f91ee64b6c9898fc8a0134c0498c90091f920fe41f4931b81860d1a98cc1e307f60fa2804c2711f7640241618f93058e3bdc029808105e64c043868f7325da3b64989819b014a030c968819506ce0df41bd8f571e7a3ea40828233260d4c4e03080ed25da0bcc03e931303e207b40f4900b1e7a3d5c96b8167262f041405e93158ea61d543ab87250e521cb43c287790ed608240c385b702994c4e179807d07da0fa41be837b07de3cf47d4816726154c460f492bca60340241388fbb00fa031406580d505e20c541858fa91f920b0c1638f931dee014c052819b26020f941f783fb1ee63b64987d30b02da059c78b8f3d261b043c0ac530b853603b49768065040e1e143c587250e5e1d4c3dc80bd09a20cda980c0c5019609c47dd900906163f241618f93058e3bdc02980a5062a3ea411982f101aa0d9c1be93011e794c26032827f0f2a1c9439e80e925da4c1c0b3800500e94c06029826700664af47ab81d3020a4c040db8f731db24c1e03281670536052c13f93058eda4c0e41b879aa6033d5c08281d300ca3c5c76c8163007e0a6c07492ff829601d43b3885b0e791d8642e8760a5fb3dcc97dc3fb1fbd4be61fc8fde84e302141385275810e49d297bc7310f392196432882b90be20aa97ac37d02b14bce3ce80bd0e621d6a973c70d25cd09c618882ba84d309a40108270a5e30df4977c3fb07c94bb60e4870d039607347ab8f3d25d7020c97340b5816e02d4974c23304fd0f9e1f38f3ca5cf045c0cc52e586624b8e05e92e18f664b7e42d8752a5bb03c419887b30e4a1d4c05e84b320054b6e0cd819d033e3c5c77b92d980a2029296bc4bf20054b5606780d107d94b4e9658f92a5a3030c06283eca59f01ac966c315259708ec14652c99f524b1614d8ed8907f147c09d47358e6a20fa804d0091db22d0403989dca01340242a983c5257e2d0c9628ed8a58f10241f452c580e6277a95fc6e90e761c7a804d2bf20114b0e01192c1806e099a95fc4691db14af638692bb81060662927c6e9249d4ae61bd8fde87cf0df47ef43e587ce03541f247c786321a9406b83e88e731ce43e34245848a091c37152b78a164ad63ff87090e6f1cdc42b473b8e762182959c6eb0e094ac63748720a55f213c3dec85f0f791cee39d884d0e114ab61ad8038a5571ba438452a9848200e2953c6f50e411f1643187c4a54b13bc2c652a389d2142a950c5a50e314a7e2ae845524794a760a48372908f211c36147fb90a61fea3b9c7370ee5201e403886310994a6e07b8346a533086c305480390c6200a94bc345067a036a94ac6ad0e314a4e36b86c924c10ade18882b6a5230c3c15c528f8b5e19d421e84a2902b21444298814a51b155c945c4e70a114a2600f8035088d4a1e0898134a50b043c09a528386664a063ca885b0f6549fe06380d7044149f641b876ca4f707942f45279819a034c01c4241847e09043715277810e3b5493ac4c5091549ce26480daa4e316ac254526f8962138a936c1e1044108a62d584ac844708a40618222a4d719e438c526981ee0ffc1a7454f8a9e1b4c2a452679d9a162476a45e783ca08842fe87188bc7179c06b85e2a4cb19e4931c6d90d9649862d98718a4bf0c4c15d525d88e619a292dc7070c4a4966427881d90be207292bc6d90d96495633c92538b561c62928c115023e0702927c7070e3e4936426924b90c62182924c4f909f600e2923c4ef0b1549162b185751bb5490e6ee855d1bd9490626a84db1c35) (ReplayFast.packedGroup 6 0x1f9e03e82c701c64d2a006c00d266209c401287e711de3eb29a2c76b02954c2607d810526223d12477c025001a1f9c18a807d261223bc20483e507d20d9c1c481c903e207a49a25355820a4d42477d309004a00343f39331062a078c1f483ed071223bc775535397860aac5bd533980ea00140a54c43a6a602f2477cf29058e0bfc03e806b2672074c4774c3b896e4d5a477c06301c60b1c1f782ff00fa23bc61d80db095e4d5261dc70f0e1a031c10e86b50bd21aa47ed8c57187616ec62148ef810e23bc3318fd2a6730fbc7a492bd263a007c019819b04ce3e04071804726724cfe0468331267b1d2c994c85d0f694c26012800d1f7a1f9e9988271062a01ac388870d06f64c641f283ed051a0fbc06480d7039207c40f48037045608ec0e1848b0fce4c247af8f471dd23df47d58fc71f8a067c2c482cb150d4c26031931726124cf416182c71dc54c260318f8b267e4c2298bc71103861c347738f791e8a3d747db8fb9059e067c2c48a868fcf07b4064827126523c8a006c31500d6003411d87e7062a009498b81c903e207b40f481e308120f941b39358a6c34d7405e5351a6a202f29afc84b0ed537de7008dfb0d1237da9acc08126264d647de4b89970e2e2c33f8b88a6bb1dac9adc84b0ead4d6699d93459e523af403182f901d23d8c7a4934502ce04149a8c75924fa052a98bc315258e0034040931300d600941f483ed01b60fbc2048389261e4c5c160933b26a23ef47948063095e4d5e17c80f126ab02f435493538eb60cd4398c7310f754d4679481d31e914d3e9a78f5503b63c629a7c1d303ae3ce29a5c2f925ca018c0338f32a67701ec03e8f44a62f08ec0298266801b0c54040931300d6009400683e907da0fbc1bd8389258e102406d930f26764c5c7d68f291f7a3d2417f81d326954d363448bdea69701ec2578063269303c497253479e8a074c79153179f7a4c5c7c05343810206dc96c531785863eb21f3c85b0ecd0036006870f062a020498982e900d6009406181c903e207b40f481e307ce01f417f931726860a341bd9338a62f3df478f8f411eb23e4407684c3268e4c5c0b38eaca68f02040cd819d014a01447815343804a0c540409313001a0f9c17f807d03c607b40f881c926863d7c7928fc709864b7c75c531780c64c5a96fc0630082039c0b38075017a4b7c39e5343804a0c540409313001a0f9c0f681f1039201ac16187e701e20bfc03e93430f661c943a993459e523f6c03184c301794d0e17f93378d520cca991c31500d61f9e1bd828c87cf0c54035828d06f63eb2006c70f062a020498982e9004a1c340108033006e4c443f3933b0186035c0e481f103c602a4052848b091a066c00681ed07cd0036019931104561c3c18a931305d201f417f933700c6003499f8f471f8e3f1408284c30b12198c23e9323030d4d0641b877ca67f0a741618ecd267b0bfc03e870d097a198c61c82b10f4e1ca43aa80bd01da3cfc2c48f70801b3df47a08f591f223e2c08280ed00194cee18a83ed06f63e0499ccfbd053a3af299bc70f062a4c4c174932907da0dec1c48f28a65300cc98880370e1a035c0f881ed09163c9478f8f191e6a3ce416186630b1230e21f3c3e71e451f9e387831501024c4c17480250fce0dec14488eb26522ddc7d652c7818603cc96353298e1e2eec5e386830d6a2f0a7c2cf851d5a11747c44b7785562dfc3448b7691d72cf45a1868916751f9e0199311006e0084387831501024c4c174870d07ca4b441f683ef0152029406b81c903e207b40f1848d0336122c3f38f251e463c7479c8f1f1e323cd417c807d01da130c2c482c311d64b923f3c70f05d2018c1f387e726130bfc03e8fc51f163db480282c301da130c97247e78cc62cf41d98b7887cf3d747d58f451f723edc07682f900f60414006c4c30b120032012c70f004a1f9c04083e7258a0c5498482e92627090c15f5309a58a4bb47ef52fd8c7a116297dc3ef040d4bb61fc837b07c94b161f38f931f524b1414c8ed8a58b0f9c7c98fa9045a019401282c10e1e4b1405780b703924bb47b993251f920ba418883ed07d20d9c1f79336a5f34a0419852c587ce3e4c7d4822d00ca1f9c0409329004a4b147e4830b05b23eec03e82fb25f64be41f683e906ce0fe413f8799109640243ab80db095e02f297cc0250fce0b647dd82fb00fa01940f8900b25ae02f43ab872d0f324ba41b392f8a5f74b147e4932501de3dca97cd2f907c94b161f38f931f5208b43f38081004a0b04387831b05d20c4415f803326223d5c03d92c5257203b47b993191fbd4b1618887e701020afc0149329095e4b5c06d81f120154ae617a8065017a4b943ab83ef0e5a0f943cc836704fd0f9e3f3802505820b6c1708fbb1f9201f417983e7039207c40f681e320163cf47b992d700c603b405e87570e5a1e6495c8fa9258a4b9497492c987de0d9c1f243e78fce00941708fc905b63eec179807d05824bec0cd931d1eae4b241f3831507da0fa41c483ef1e7a018c0e992dc87cf4bec0cd93291fbe0f9c7b983fb043d0f9e3f3802505c23f2476c82db1f763ea403292c905e601f416092ed07ce0f941f792dca5931f9c01282e11f924b2495cc06b062a08ec95c828ca5f74bec1b387e7004a0b847e48ed901d201849848f7305b63eec179932925fa0fa410f8315036e)) (q (ReplayFast.packedGroup 6 0x194138870d07d20fbc133939b166e2cf445e92e5095e11d435286a1091618f43538c4ba70e3eda05ac0b106324c6417a8271039202bc6db83ed07d20d9c1be83ef25924af4019801f04ce4e6c97c80b497773db40e68f3491d730041d88be081632c3405881c905ea0194138870d11d630e459e8c0118aa0a6c9cd81810b8e3ad47528233257a0ac4019801f006a03ec08887a904d649dc74f884b0c6e3b343958ec5081e013400c48eb961a072401282730dae1b3c5dd8c4b25924af4019801f04ce4e6c47552c9a73e3c640e58f1c989700945868bbb039209cc36b86cf189a4b240e58c4b1d514b2613986d70d9e312c7524db783923d740e581cd1e8a31347914bbb961a02c4057802504e24bc498c80cb01b22eec9a38eb505364e825ddc2730dae1b3c3318bbb18970a6c475c65511d52eee0e4870d1d463b340e9848b1d4a00d495e4b0d86361c92349c0650eb21e6c05e8693050d272e158887b817a1cbc3d3472d87622f9a394d363273a3b9a392c025096e009403b8b0d0e521c94076806505f2003443d8eb500fa02f45bb87570e5a1e644e58bbb064a1c3c36b86cf1d92195435a86451b6d2eee38786d70d9e3b2432286550d6a312a4e5c23300fa019417c82c11d92191461d92c9050d21ee042831105760afc160933105b600cc115939b26224ae403d8ea48e4b03b414d8725010a0c4415f8033262212dc9d2807b10f6059c78c47258536272c25b8724939701f443d81671e451c9614d80ed00ca0be405e87530eae1c94396873d0f322ddc791816700ea273c4e580070d120a025bbc06505f202f43ab872d0f321d4c39287b304664dac97492b90c7a0d9c5bb83e5178e0fbc34183368e5301dc032802505f2003436b86cf0e5203c4754829b0caa3dac260864511ae2eec5e093a50cfe3d745bb92e2a74b021418882bb057e0b0411592b88e53078c98c83fb018a087c25b83fb07ca0d9c98c831101b2032c03282f90e1a1ca424580f1006a4c4499d80bd0eae1cb43cc93a505363ad476493b38466191414353a580ca4ba414286451f691ca61fd83e506ce4c64188806505f21ca47668fb701d20a6c03e80bd27474d6c974530990961e62394c19b07f60f941b39319062203640f18b0d05f201fc984930f01e24e9414d8ea31d4a0414032870d017a4e949d78755053614b43948ea50bda1de49338186a61301fc0cd81e300ca0be49d580bd0eaa1d5c394872d0f4e1dac3cc93b51e464c249d181ad27654ed603f806505f208cc974866305360ac41638e9aa7673c8c7838eb52763058c0a553ab81d2038c74d53a5a676019405e87570e5a1e649748f2326124e8c7db539b852e0a6c7565363859e0b1c7bc4b0d83da0df497883e507da0fbc06580d9062203c4626933b00d21c445868f451eba05640878f0703823ad40ce829b02da2692628c789174b212c3a04b0d989a2c3479f8c4d00d21c340ac8035021e122c77e8ea51ea60a6c0b6866313952c3662680690e221c340ac815f006a043c24581c118a21c9439e878527362c3474f8ba51e252c365869362a7371c347548f6d174b0a6c3318b79174a05fc53a4b0d8e1a06740b6816f1d9a3b44331854324ce2c329b1c8b51d5206741034c5180ca0be43a98795017a1304764829b26d61a2c3498bc6916b019414d939a80ef009417c800d275a01dc628806903da0df497883e507da0fbc06580d906223e540ac8c4d1e863d6c0e584b70e221c3401a810f09163c140e08fa5033a198c45a8b0d017a16243a98fa70e4a17a43c285ef041531460068077275a0094387870d1e424e940e481cd03a63d6c7a1931901064af498780d9062200d49988ee50d6a3e5424582c70d523e943318c5080ef01dc03d807d1e863e540f49362a74b003479093a500c6009425b82f9017a1d4c3ab87250e5a1e143b593b11eb6078c98c83fb01b20f941b393ab275d4ec69d893a500c61c340a5814d06ce14b41f283ef041a17bc2f18fa70a6a3e8a9d8c1671d614ebe03180bd26ba05429d5d3ab1f454eb60748eb0a74b03ec08293a4a7571c3429685350bda3e9a9d4c0f101794e9e20c84aca74b4c447a14df781ae0fb26facdf51bee1a0c6ff53a380fe1c349a38f45017a1d543ab87290e5a1de43b5818702a2162429685ed1f714e8613881e9257a0444783931d0336019417c83fb261e0f947738367008a02343a4874b0e4a1ca43ca87b5050a0ccc33e868318a94e7e0e681d31e7d4e761618ee2a73700fc03a53998db61b3c0f1931907260fb29cbcfa50c8a3fe29cac85d0e954b8e9718332a7270d9c97453919e864e3e3228f50a71b014c052538b80fa0194119936b05621e5c9c4c85d0f4d4d6e9ad87989d2b086c2044db79b6e3a529c3cfa51d9a4dac07492829897312c62788ef8cfe23ba9c2c1cb033e4e0e05e808f27031d4c42d8748a6ff038c1678332a6fb36ec33f8db4a6f712f42608ff88fbf1f7c399c0bd0e661d729bcc75701794dde42587d8a6e307b462683e907da0fbc1b383370f661c943a98795017a0a149b853758bd2151a9b9c06500ce3e8a9b8c1811e854dbe26285eca6db08ac15f536b84660a029b4c645082211626dbc2ab1b6d4d9e20893658a6a11629b1d2bd06224d6601982bea6af0c4415f52e7a61e3d7a62bc4c11f85313604192e691df3134628868918ad) (q (ReplayFast.packedGroup 6 0xf241fb4f039e064ada0cac0830e221c341848347018603d40ca9313a57a04440e34f03a7c631349fd94051e3e020c38681df032a06b47818163262550169f180b12806099c62686db0d9e00cc11d9311072d500e04187110e1a007c02b8053032e06640ef81c6a80333f41d88dc0a7f74fec95b53f7a7ee31f29fdd3bb27f609549ffc3b318f94fee9f18083049e077c98792bd00664fec47553fd876230029fdc70f05de0bb49fcc307057d4fde1d78c92a7eb0ec41db8d5aa7df0ebc6ff52b7a7c64fbc95b9312a7e720443ad93f1896a02f295bcc4d18ce1c940f586cf0db24adc2a88582a7df4f8c59a9312a7db018407381cd040e052c9f5d35f0f114fa641b87aa966b020c38681950e224af408881c70112313459a8efb27cf05b478e53e3a7c63a929f2c34104cd4f8e989807327754f863d693df90221d429eecf4127b703d41708346a7b30ec456553d7810203d4170938ca79f4c947a353cd90a21f52399c7330fed4f261d88a10a76f090c18782bea62728441d889f4a5ab313406b81eb0d423ce438d8f3ca59b0c2414647a390821e8a7b7c4611ea13cde41b875898cf319c78e81731d45319e0b581691d511c9679b8f6f02ce3b42058c72518ce1c9405883d127914ade38886068e4b1c941cf93be928313a42b992b68e6f1cdc3ff486186124b2a392cd15142202c41b689411a924ed41e293bb0e4a3d247a1886107fe4edc7a38317051a3a9411d8fbd853a3d02430d3cd1e7d1c964a2870d0e4a04440cb81ad073e1012392c72514223c144308f0102ce3a7a430c941128a1c346cc8dc103be06640ca803304360a346d280d90b7617a478a47259422058c1cf8ebc816302c41cf8fcc8163218463e8941128a4eec1f280b1259a07a41f6831506161c9496a8f9b1f7a0a5c7c0472590c2345463e83e5277625144a080b1259a1c9450852cd8e223d2477e83fb03822b2c0928a1081631c3c53f8f4927aa3d1c9668f4104aa0a5c0588f4305d20c5498952cd94fe4f547a392cd279e3d0a9e0c71101aa030c0ef93c1068d4f561fc83e490c32184633c3b118cd4f4e3748706a5ab4b547a493d183c64c94988930f0066007c9988266a5ab4b540f48f48a79f0a6c75253cd82ce3a929e5c0830e1a06640ca87110066007c088826727830b840e3407780ee3e62430c3af10c20ec4649480990be2022430c3b1279233ec37a87110e1a0ec466a8707109a218c43092b1076a16d42dd8aa719c2086c3034725989a1c4438683fb07f207a40ca83ed038e0c6404493c1028a2cd43928eb8a7833c749e0816d1d454f261d88cfc902b17e440a870890a3214c42853c78eb602f29e2cf4b189a3cb29e1d32526614f069e081ed189a0df40ac810f1df94f0678c8a7f1df54efe79493bd989a3d223fcc85f0ff14eee5bc83b116ad4ee61d88b78a73f0afc7d74d4987de35249cf8dc0a76f3d5c7a3870f0d6a36f63548dbca76b35246ad53ad80ca4ba413f936d1e894e861fc8f489a9335241e383d11bfd35266a483c91a4d4e7e1e68d14a73b086c20353878d4e1a7a9b8c6f30b7a1c829a3c083268d4d8e0f483eca68f0af415d803301aa4af29a1c1df261d31360f38c4c9db7020c3868edaa4cf020c386803d007e3bb47868edb822206cc0cb4c0b81e64d0a59ac16702c63c049878eda917b218c43092b086570cac45e48bf9e8a198c7a9432b86360cac00680b1117d0cae0588b35065622fe7cd829b1d7922ee9338ea4865709c419586cf0db60c641f680b1166a0e4c626933b262e0c6c1f4840907de40243868b43165e2cdc45f88bb18161a9435080db0c7a1a9c06e8217043a4dc453085e90b8a05fc7aa4c0b895e13249a481810b8e3d5259ac31906560fb4058900904e20e24329869f0d4a0a3c35384af099200cc988933b269e0fb41c483e907de3ca40318fad05e603c4621432b816209c418d870d0d9e1b640e481e903da07c40f1933b08120f942a8836718163f447ed832b16862cdc2e18b34865712fc18e832b1e523d2429a8c0d820a4eba605c70d1836303460585c31fb54c5e17982f51f294ae626485e8a507104400c40b1863602c403b831925b24c6433d83c525720dec7908f5b1d62059c94152b981620c6c03b88bd25720c6498c92d9259209c499d83e507da0fbc06b81f10d4a1a8435386531e423e549d68fa700c60bcc62192f5897e3e8a96cc1ed06fa0fb295cc31b00ee0c640f4931107da00cc00f837b1d62099c625c29d1eed29fe0889310917b2cbc1d88b2a831b0ec453f40b58186032496c40b1816a02c418c931904e21c44078818d003e4c4499d92f1189622f414d939b1d523a8c029805703863a6c74f81a702c2269a0c6c18d25724bc603481ed25e94ae6138818d26224cec0588319263203c405a867b078a312c45e829b1d523a8c941816102d23a7c768813b0a3e3b1422d8ec8a507277c92789dc98973ad47ae8f230536059c4df48bd86320bd40328233257212bc35286a10c7a1a9c941936a831b02c418c931901e202d417a827300ca09c43868033005a00d445e80c301ae07c435286a1091618f4353818d03d2029499d826727364c5c3868b37167a4b8c23a9386831b00b401a870d01ae122c01982f504e601940c6933b04ce4e6c59b8b3d25c611d462548bd806a00b401980b1063203c405a82f504e6) (ReplayFast.packedGroup 6 0x50b47808f5d02c603f497493050295004698f9445060202cc0e480d701aa01845b188370eb21e6c13f8285002218f405e86a526cb130c96b4b63a63e51140598c4d03d21b6c3678273072e2d8ca34936516cd4d6e9ad8284a6cb077c06b80d526c92d8e98f80b3189a07a436d86cf04e60e5c3868b62a88b02cc62681e90db61b3c139839703be07ac0e480c900c21c349338f651fd2039c0b380750e7a1d043a1885b109620dc3b3878928d2052c0a78d3f01f616f4a33531f82f61e840f48299288a4c7c9d38f82a63f4c7c06a80c3288a0d3c0ef829901d602cc62681e90db61b3c139839702f61e840f581c901ae0184a2c807d0466515441b946f28e251b4a3593db1f2151c60ef81eb28e251a4358900aa8e31ac47b9546f8e1a34fc1e48d0ca8db01840ef829901d605ec3d080d501ae07240f580b3189a07a436d86cf04e60e5c0619445069e5164a2a8837046601f406487110e1a1c3c331946b1df64012a35c301016631340f486db0d9e09cc1cb81df0392018438684c30e3602f469f875710961e6414386451ed651a63c5876d03920324030870d02ce052c0a780fb0b6e519e0cb819b04115166388946128b25044a358fb8a8b31c447c886b128d23e4a98fc0d5018651141a781df053203ac0598c4d03d21b6c3678273072e07ac0308d051a564c7c1e9945928c2519c7c8871b0d623e4aa22c1df053203ac0598c4d03d21b6c3678273072e07ac0e480d701aa032403083ef263e0c04a2c946128ce3de47c89347285a0afc1a08ee304561a8403c94451f261c6c1ee546783be07ac38894111f72519ca35c6b11f7651a6303871b0bea3502a33d4110392035c06180d506961a841708fbb1dce130c38d807928cb02f41ee875928c720dc3e754619eba50447ac5459860202cc0bd87a103be07ac0e480d701aa0184a2a88370eda1e2c3e783dd125a3dc49b2c71b284e3dca496c1c901920184386816712594c7e059817b0f42077c0f581e90392035c06a80c900c21c347b28f8301ce059ca088faf28aa20dc3b6878b125b052c10380fb28b102ce0bd87a103be07ac0f481c901ae035406480610e1a24b41b680b31eca3fa414d829904f209f407381671f7e3e0ca088faf00fa4e9c1f7931f0d423fac2618663017a3f9c3ab848b10963f9420587d926c94c7e3588feb098617d405e931f04194e9ea088faf01ae030c06a80c90e221c34387834f27b61ac47f586631fce3bee24393a7091524b60bd87a103be07a462680611e3a3cb407383011df6101c9e0829b07ea4b5449683d112b14b5662681df1e3a07a479683f503d63ce4a2e81c901aa02f497287530582216c9a387b31e460cdc15586a725aa358277dcc4d03d63ce4a2e81e91e5a0c040ef8f1d01ce072406b80d501920184386945f017a1d4c42d874925f63b7401e946127ce3bec08881970336023c246848709223cd2a30cc4d25f63b7401e81eb1e7251740f48f2d0602077c78e80e70392018406a945f017a1d5442e87270ea6216c3c2873d0e9205ec3d080c301921c3403a827508e2065c0cd8207011a0fbc160834688e331340ef8f1d01ae0324386803501f6044424580191df63cd423881a7011d4bee62681eb1e7251740f48f2d0602077c78e80e70392018406a945f017a1d4c42d87850e7a3b6c77d803f02da01d414c8f1f25f64f5aa2fc07d00f23c8ca168edca8bb12fc79940b383be07a406a80c900c21c341b692671eca039c0b380750e7a1cfc42d885d0ea61d9c3a58f0d01660bd417d8fbf1f5e4d1ca1682bf05823bb4019808d28b3066c0cb4f0d83d2077c7b2816703d63fa40e4806128b23c3407e814d28b714d47f2545983d2077c7b280e703d63fa40e480611db63bb403c93f0a7833efc1b68f24a5f7066c0ef8c4d03923c7c78e92fb2781515e0e480c301aa1c3c1768f5925f60d1aa2ac2fb046601f43ac879b017a0a1c31e868b0d4a4b5c805545386164d8aa28c10503a601f41d6836d030a50149af877a9a9335246ad472f803202f43978726a89f20443d6532b8d621a7a7becf7d1f560214995544d86fa4f52a25cf6528930fe41d15447846651141ec83dd075a1c6ca148f56a88b1f343e8884b10221e643ad8287017a18f426192d7061a1a92a1fd43f1ead504611e9410a887122c7c5544180d207bc2a1815aa87f0eb47dd543d89163f12a12c1d500f65092a1dc26d287308f417554378d6249a2a1ac10f25e150ce17880f5285a3e5417e82ff1f3a3ea4a18c3f9285f1ac41a7542d81020b6415d542b895e12dc7d49429861a509e35886a0a50b06dc942542587b206143e888110efd4e069c080bca847014c16d823d04cd508642e941f8eaa02f2a0ec3ff07454d0e07380df1eb64d0c772541b81fe03f47a18c4d1e4150667d583ad1f7d505e04293b6a82b03d41a354138336067c9eb8eeaa823021416b82bca7cf058c9f3540f98a2081a991c37b080d319e11d93228e4b319c392540d821e01a40f68158a8170eb40c2540982c63c2aa03cba50e995016082814aa7f733341d88d90a77701ac43052b783d20c2c1f44f0389d214223eac07d055d1e869dd80b127f650049f18f030f424ada3d2c3b7075e31f23d0cc4d01061b6c367870f03ea077c98793c307220e5c13993b705d60c6c1ff829f0f4a1e843eb885310b21f549e98dfd1b7e)))) (q (q (ReplayFast.packedGroup 6 0x10e0cd816701ce00440e480610e1a010c41b876d0f1650140a782090a5a17bc2f18f510a6a3d52021c1f502ce039c3a1804307a51f6e9ee8f4680871e6c3ac871103ea00440e180e70392035c06a80c900c21c3402187db090e12740518fef057612cc7d882fb01791f6e020800701aa3e2c496829b0fb524b60b380e70392035c06a806116c60a0c18083030c7a3f9c35292c487a71c4400881c303820354030807505360a641e98f8b0fb74f6c7e243d380a2035c064870d090e122c24e8f8501464b021e5c4611f4500460e480d701aa032438686db0d9e31340f481eb03be004479783cb07a60e5c9a18f9d1f4e3d6c97d92d51f2a4d1c15f82c1006600dc0cb848b03363e9403f87db07ea51bc7cc9469285a20dc772874f01191f6e0b392fb2686081c9f6878b283620dc782874f1db6023477243d39e5e077c0f58c4d282e3c343ed84b507a51f6e38886cf0db201f47ae8fb50a6a154430385f512ed0f4e786941707963cbc0ef81eb03d231340e480610fb63ebc7ae80e702ce0f4c05e8757125a212c002934487a7505c7ae87110d9e1b6430385511f6a17d429a8e6107a6361a496cf2f03be505c7ae816701ce07a47d78f0d0796072406180d50192018438687530eae216c42587490f0a1dac0a5892d01f60fbc1fa81971f56066c1a39471058202323edcf2f03be07a462681c90192018438680eb0fb64f9c0b38f6528d63c0417e803d022202f40cb87530336216c3a4808d05820b2ca338f588fb703ac1e58f2f03d2072403087db000a499c0a582fd26c11f6e0758f0d07963cbc0f481c901ae035406780c900c21c34a228197006600d407d848b02961db441b87590fb602f417e828f1fce18f49b38fe4a88b077ca2b944503d2515ca3a819b1e1a0f2c797817b0f42077c0e48061017a1d4c3ab875928e2216c425883728be1e143b587cf058e0aac0a78f5f1f7e08242de83dea8eb0bf41798fbea8af066c7868f2f02f61e840ef81eb03d231340e480610e221b3c36c945701d651c405e82fd055a3d9430385511fca51ce2fa85351b0d51c61e58f2f03be0724030870d0ea61d5c3ac885b109620dc3c2876b0296053c07e946b28d224b410485bd28db0ebc6cf546b9dc23b6c78054578336505c0bd87a103be0724030808901be517c16082a9059602f43a9885b0f0a515ca33c23b2806099aa2fc0df1e1a0f2c79781e903920184046874d0e96212c42e876b0eaa053c05e853528bb0bf47f24f0da82e0f2c79781df03d607a40e480c301aa0324030870d1fd23dc47dc80e702ce01f417e8f0d017a1d4c3ab885b10961d243c2876b125a052c1f783f501f6001407e8fc7032e3c541a3819b1db60b040468ef49e1b07ac259900087970f2c0f5836700223e9ca0b8fb902f61e8406b80d5019e0324386828d006e11c4245900b0cc640121e5cf2f0022077c0f481c901ae035406480610e1a3c349a18f9d1eb6059c97a92fb25aa3e549a382bf058200cc01b823d032e122c7bb819b1f4a01fc1e5885d0e960234772942d1f320fd417b93f3853a4b921e5c7550f0e02f41e58206a5ab004497a8f2f03d23e749a1817b0f42072406b80d500c201f417e80bd0eae212c3ec92d51f4a198c7d486a50c7a4d9c7d152fb807a00fc7728edb1e094b5600880d701921c342458fa3083211747cf4f0d896a505c79781e925aa1f643ed884b106e1d5c3b692fb1f5e3c3417f84711fd54bee96a87d910961d5ca0b81df039201849f98f5d01ce4bec03f8471017a51661828fbaa7e74b543ec884b0eae0724030807d05fa03ac05e536d87ea0cda97ed41725963de296ad2d525f50a5606b80d5019e03243868fe709163f9401b840b0a6a4bf414a52fba82e0d9c79781df03d607a462681c901ae035406780c900c21c3436786d9051a00cc01b81970916066c7b68fe71f6e039c0b3807d05fa02f43a9885b0f0a081c7fc8551079a0f1c29a8d90a5ab505c1b38f2f02f61e8406a80cf00c24b5433182930c7a4d9c7da52cb81aa033c96552d586ce4b5479752d386ce035406792d2a5ab03540678061052618f49b3847120053cbe008817b0f42313479094171e463cbc79a866325a93cbe06b80c90e1a122c799841908ba3cba96acf3d08e3035c06a80b38ca61a92008c17b0f42077c0f581e9189a072406b80d50192018438686db0d9e09cc1cb80b300223c747968f3901ce0c04a2e92d528be4bec05e8edd0ea61d543ab803d10b6217442587490e4e1e649b682991e3e5044791823308e20a1c0cb863d03361a940468f3d05561c6c68d536d81aa0324974827f26da3c8a96acc4d03d20044796830103be3c7407380b30db61b3c139839702f61e8403084071e4a0a6c1fa892725a900460ef801127e6511607380f11ebd4fce00880b3189a07a436d86cf04e60e5c0bd87a103be07ac0e480d701aa01849f9829b05323efc7e38f5f1efa515441b876d0f1651a4a37892ca7e702cc0ef81eb189a0724030944506022d8c9f381671e023dc476d8ee100f24c7c9f9879ca63f035406492e904fe4bfe9b68f5c96c7018499c88110f3a09fc009800725fd004605981df03d6072406a80c900c24c7ca22830116c600447b88167267220443ce92e904fe4db47dc533980c21d143b7933896c74c7ca2283010166077c0e480d500c2039c06f8ee11db6) (q (ReplayFast.packedGroup 6 0x5049cc8f9d0e360c1497a80111e8601ec0e480d70192018438682bf057600dc11e82c109163ddc7d285891bce3e6c1ff8f9901d24fca002c1a100860f2c0f8816701ce00440e480d701920184386828307a61d3c3c4878b109620dc39587410ed61e643ac87b9000a01d414d827904ea3d1c7e3807b020a02f400c84bb081650f2002c16701ce07240308003000a053401d829b04f24fc47e3403b82ce00ec7e385351f8500ee01e8007000600ec07381c901ae035403082f51a7a0cdc05e828103361a9c34286a126151d3e1e981f102ce039c0e48061041a081c0cd874f0ece1db442d88370e7a1ecc3ac879b125a01d401d8003000e00f43dd8d3d8392035c06180d501920bd41988337017a0a0416086a70d0a02943508ef6925b07c414d87bb8bea3f1a3a7c1c901ce059c10683d303e20044030870d0e9e0a6c7a38fc7020a05342db85bd149d1d3e0e480e702ce081c0cd820d1a7a0f4c0f8801100c23bac03d8105125a05343dd874f10223f1c3ad82f5099e02f2775cf411eaa1d3c0a680fb01fa3bf402b81349a7b0f4c0b380e70022072406a80c900c20a6469d873d0e82216c42587670f121edc1068207125a3d1c17a833105820b0c15d8f44925b066c0f881c9020a06740cf814d0e9e3f1c77a8f1505ea0cc416080b48e9f1c342db85bd17550f4e141836703e2059c0738011039201849ea8f491fb604141e98f811a761cf442d8767029a14d47e843d380223d2403d816701ce0724030941128263eb498a82fb27e10a0e0f8816701ce00440e480d701aa01843ed874f0f420a0c7a38f4128223d14a2a88370f163d2410383f903360f4a3a7c1c90fb6059c073806100f60414a0293ed0ece1db40cd819f10b620dc1e9873d0eb21e6c69d892d07f21d3a69dc0610532010403a474f9dd64f5c7c041a18ef607240d0874f0fb6010c0b380e703ea0354064806106022d8c14c8d3b057634f4082940527da1dac0cd819f10960f4c3e6840707b20eb477393d71ef134f600880d501920aec99d81c9018601847a38f45069608cc3588f57096e02f49c8875726120a1a69dc74f0392059c0d080e706022d8c14c87db02821b6c3678397008607d400880d701aa1c4436b8d3b0f423d1c7a082e103860f4c1a086a11eae4e4432a8d470cfe351269dc1c902ce039c1808b63053207d406b80d500c21c3403d8105280a4fb43b6876b033620dc42583d30eb21f342038341017a0f6435083ad02fe25dc69d86811a791d3e0d081f5028200440f9804302ce039c0e480d500c23d0c7ce8105280a1d3c9f6876b1dca066c0ce884b1e0a1f3405a8f851f2a0bf41e7c3ad07b106860fa8141002207cc7978f431f3a06841e74f8585820184a1682db1f323ddc17b829d00820cc403a8ba50f6d0f3e3a78ee500223d0c021816701ce072406a80c900c2081c18e878b079e0eb441b8f950f720afc15d942d047a0b047cc8f77053a0cc23a7c0111e8601ec021816701ce072406a80c900c2067c103831d0f160eb441b8f950e9e0aec160803d01190c76082807b0d160612021c3ef00860d9c1f2831d1e5f0db43bd4f0181aa03241158233273d1dee2308fe48d171c343bd8779109621743b58787029a082429685ef0bc50c761f7804306ce0f940b38f9d078e0f3450b404387de059c07380110392030c06a806100860f4c7a1807b280a1d9c3b6885b106e1d2439e87590d1602f418e8f77008201d414e8f991f360d1ca1982c11e023b9218ec0e701860324030831d00ea00ec01e8ee527ae02947cc82db262d0c760088f4300f60fbc07380c301aa0c747cc93d7068e3b941608efb807a3c02345d2f51f4e07c47ce83f528563e621e9c0110392035c06180d501921c44386870f07a61f6c3458f470f420a0c7a09411069e1ac47ab8efb117d0a0e0b380e70022072406b80d500c20a641168b6326720c0c4088f570f3a0a0a345c1c90fb60f4c0b380e700c201eca0287670eda216c41b873d0eb21e6c3458ee9125a00f414c80748fb7059c073829b05ea2d8a345c06102ce0724a02876d106e1e6c3b3885b0e7a1d241e980e701ae03543ed868b16c601d41818007008225dc141c2831e1b18f4352468b81ce030c06a806105320d1c1a782c11e1a1a2c18186b112ed3c3603d80d5019208ac00382bf1dce3c060cf808c8d171d6403d81c9017a1e6c06b80d50e1a0a1c31e86a512ee1a2c3498e811b8205fc59249779f7650447c947db80c2059c0e494050eda20dc3d5879b0eb201ec07380d70186035411982fb017a0a1c31e83470d4a0b0415882af28aa1a2c1d681f11fd50f4e0b380e70392030c06a806107a601eca0287670eda216c41b873d0eb21e6c3d587db05360a64496942d068e0d3c9ed82c11ef208cc17d86b1056202f4143868b1f2524b60e480d701aa3df411982fb017a0a1c62b863d0d4a3f22021c3ef03ea004438881c307960f4c03d871103ea00440e1806102ce07241e994050ece216c39e876d106e1e6c3ed829905361dac425877b020a066c06a8043030e06142c4892d1efa3f1c15381f1283124b606a942d27b63e447bc81f128a23e0a3edc16701ce072406b80d500c22d8c03a82f505f60c0c00380411efa0a0ca16863d0d4a3eea1e9c16701ce00440e480d507a62d8c17a82fb1e8e50b47a243d38022035414d82990fb5) (ReplayFast.packedGroup 6 0x1184799403b81aa03241158233057e3c8a002c6db0d9e0504002803b07a61f741e2836d072e1a4c3ca89270b92037c3a7836d078a050400881f310f604141b6830101ae0354064806105060eb43ce828504fe18f4115822d0d4a0afc7be8f791f763b9c38d93d7042234aa3cec1c90e1a1e743cc881110961dbc3e6815107ba16f42e18275042a34da2e4c36d0d261e54082807b06020f140a08011039201843a781f310f61f9c116827f0f3a1e64408884b0eb61dbc3e680bd02a217241ee492d89823daa43dc3c5002207cc7ed8fc707fe09d443d8d04924f001401d83d30fba0db40a086db0d9e0f141cb86930f2a0c0403080e9124e24b43a7900b00f60c045588fb9075a2d7a558c1c901ae0354064870d057e0aec01b82c109164b9425e9004925b0184180836d0d2603a4493879500f600440e480d501920a0c496871b09865192496d2dd287e0b0415d492781ae035435286a10c7a1a9c3dccd0b05091e5618080110392035c06a80c90b724eb43ca879910b6212c3d987cd07ba1c6c7ab86a10d4e34847a380e9066d1a4e1b683010022072406b806105360a643498f3f0b723d247a38f4107fe50440758927288e3d12349c29905360db418081c901ae0354030807b0f723d7c075946104660eb468d83d90f9a1f3c42588370f321a4c1438f0d1ee51ee614c829b06da0c040f287e70f723f6c1ff8fc68fcf035414183ad1efa1f9c1ff82751a5605fc2dd8ab10426348a3f3cfad28223e02141c70d050634323eec03b000a050400880d51dd624b455c8f651e9601ec3ee829b05323f347df83ff1a691f760088ab91e9600147b2803b1e02050436d86cf072e0354775892d07a601845b08fcd0fce1f747f58d21278203a47704d2181ae0354a1347dd80223d2c03d8f010282072406a80610e1a0c0c2618df527823484140879d10221d6c3ee80bd1a7a037c7f38eed0b1250b46f086631f5d37d6181806101d202f43a9875710b6212c3d98799066e0a04353867d0c7a37d23f3c0111e9601ec78081c901860354064806104220ffc9e080e905ea3b847f584c325ca0b0415d8faf0fce0b0c776938d1f053b8617a80d701aa1a94350863d0d4e0a04685d281066d2ae606a8141000a3bac49683d30076004406b93991e7e342c55c8ee105ea0bec1818f5f1eba3dcc13883410d413b860088f3f00f6072406b80d5019201847b183f91ebe03a47708f730d4a1a8431e86a7066e1edc425879905024dac97f4efd857e3d72770cf5f09864e945bb8f5c9a170a6c77043d3800a050400880d507a63bac6858f4b27323cfa775c1e503e23d92685c07b07a60fbc01d8005028203544968d0b05360a6469a93991dc33d8ca258f5e9a6b072406180d500c23c047df8f83068e0d3ca0893db0d624e9c1608faf1dda3fac17d80df0986272a685c0d5028200141e9892d07de00ec06b80c90e221c3436d86cf0e1e2ae41cb8b611a160bd417d93c11f5e0afca1680371dda122c2548fe7092216245c64d0b9e0204140308d3505021e7440887dd1a7a3f9c2c48d0a9a7b035c064870d09163f942058535097e116269ac0d701aa18f43528feb1a4319147f24d0b80f607243bf8b678776061a422c85f108a1b0a5b0cf01020a07240308b6104fe1e74408876f28b605425b0c0d701aa0324388870d0e1e0bd417d8fbf1f5e0afca1680371dda122c2548fe709222d8255cc105007600140a080d500c21c44386870f27320f941b38ab91eda16245b382f505f63d7c7ae942d1dc212a42488b8c96cf018408281c9263e1e74408876f02a214d47b54ab98392035c06a80c90e1a122c7b580370a6a0afc0a88f5d0eda0bec98192e8925b3fa49cc8f7087a70fbc01d80050282004436d86cf078a0db41cb83d30b721d3c3dc87ba90f701ec18080d5019201841d6817f1f720afc15d942d04560b0477a827f01be00f404693df0f391eee5b383c916bd1ee603d83010392030c06a806105360a647e38f91068e0d3ca0893db0d620b047dc8ef5201608cc1d680df096e21ec157479b84660eb43b3c2c1055d1d3e0f2868588c23daa2dccf5503ca3cfa1e9c36d28de0c040a086cf0db216d41e985b90792170c2a88d0a8b7300442dc85351ea116e62da81410d9e1b642a88d3487a70f140a080110b6a07cca3781c900f6041414183c902fe2ae41098a011a8216dc2dc806f275d0a0e082807b0392346c2e285c3275e01bc4fe403b800a050400880d701aa032438686db0d9e1b647a18f5b273207941cb8f9d1f4e00ec02185891f4a122c7d18551006e14d415f8f95075a342c1e68d9080871c34a3783c7079a367a01dc0051eb607947d392f501aa05049cc8f9d0db61b3c1cb80111e8601ec0e480d701920184386803b1f521a8435380431f2a0afc15d80370582122c7d2858904ea0d047cc80e905ee310a13ac70d1a42379c1e88d52808700147ad81e51f4e03540a093991f3a00447a1870d0d9e1b641d680431ac2354c2e185511aa1010e06a8141000a3d6c9cc8f9d05fa035c01d8fa90d421a9c0f28fa725ea08440218f9903430ffc7cd404380223d0c03d81c90186032403080e918860b0416382c31dca4e347bb403b800a3d6c0f28fa701aa05049cc8f9d0db61b3c1cb80111e861b6438d803b1f2a0eb468d8a17029215446c8403b800a3d6c0f28fa701aa))) (q (ReplayFast.packedGroup 6 0x7240308f731f7650fc0f2900b25ae02f43a9875910b620dc3d987cf07b24b4c496c29d05860cc2342c06100220014340800d282e0f4c1f886848fcf035c064870d0e361f9c0f28f6d09163dac20c845d1ecd1f9e06b80c90e1a1f9a493c92d098613040f290008d0b505c99d81c91dd63d947a58fe903c212d479680bd020a1d5442e8779052a16245b34295839212d405e875710961f6414a83671fca14d49d74681800a505c06b80d501921c3438781f51a421a84006840707a6348c5c4868107ea0cb47f58faf1f9a1a1401b823b09160ba47f3866316791a1600280111e96505c99d81c901aa033c030828d06ce0e047f28f2d0982059c9aa46819a42001406b80d50d4200340fa84071a462e24a0b83d300221c3c34286811eae3eec49382e904760014a0b8011287e3d5c0e480d5019e01841468fdf06ce0e041ec8f3d0f9a059c0828d3590964d12340c011000a505c99d81c901ae035406780c900c21c3434092e5053a34d414692fd276a00dc11d8663288534d60088005282e4cec0e480610d0202f43ac88370f9e0d9c1ee83d90cfe4f8c1d683a31f591a160088005282e4cec0e480611e963fac34080bd0d0a4b92340c6810d0e37fa5c4c0d701aa1a8419383251a6a2e247f54d35864a0c9c5b48325064e035c06a86a100220014a0b8b89287d348e0fa800501ae035469086a1001a101ca0b80110e1a348c69a8e011bc635746fd82ab1f763d147d7871b030605fc1e88fb903de3c8c69bc16727d934d6a0b83f506424d4c7d74d23800a505c06b80d51a421a8400683d303ea101c00881c900c2348c99d8c431c0235746fd868f287e3faa691c3f51fd612dc1fa80111e960014a0b933b0392018497180bd0d0b0a743ab8f830d0a212c9658f2d0ed60d9c68d4d218e1e2d7c35a4d1b82ce50125b0d37b200612e4803474180c2010414e80750e82212c3db833326da0b0c7d74b5f88e2001255cc7530179249e1fa83ad17e11a167c18fcd07024b2a1e9d47505ee3eba141c0bd25c61d4c42d87b326da3ebc1618f82800b00440e480d701aa0324030871107a60a0c0f681e10d0a1a843538927000a3d0c7ad8f9d1f4e4bd403d80e71572101c7cc83f518860b0415d8f950c0e0eb42fa8d5495733484342400581aa1a1414181e107a60324030800515723dc40738b5f1a423f1c1fa8ee1045608cc15f8fb89573249c06b80d50d0a1a9431e828303c200440e480c900c21c345af8ab91e7e039c5b08d0b057e00dc115848b0b9201fc7a94d0ba6763d1411985c896c312fc7a84ab996be249c06b80d50d0a1a9431e828303c20724030807b15722d8407585c9097e3daa5b0c0d5019208ac1198efc9573039c03d8b5f000a249c06b80d50d0a1a8435381c900c234845b08ab9017a0fd4970833696c3035406484bf1f860fd4770822b04660afc7da4b5f85362ae63428d21156311847e14959875a364a002c92701ae035434286a50c7a0a0c0f081ed07a600140e48061278a3d947808fe900f6039c25a85c905362562493c685050607b4493830105ea25666908fbe924f1a1414181ed1f3a0bdc6908f988d0b0a0c0f6868510f721ec18183051f3921ee7d483011fd51a16075828303c207b41e980110392035406480610d0a3ea47ab8f731fd6402c96b807b017a1d5c425879910f63eec15f822b047a3e4c14c827f06ce0e7c7ef487b80223d5c03d81c900c24b5c05e875510ba1e9c3bc80d70186032438683ad04660abc16092db03121624803848b200610643a7c45d1fe91a16075828303da0f4c00886851f4e3fa47aa874f1f720eb443d84c1200121ee3a78fb9046600447aa807b0392035c06480610e1a02f43aa885d0f4e0ad433187e7a00a122c800841908ba3fca3a7c0111eaa01ec0e480d701aa0324030870d057e00dc115823d09163e448028299097a172432290008d0b03ac14181e103da1c343f384070d0a21ec3a789271eb63e747d28f990e362562493c0d51562249c14d82991ef92ac60f681e1080e0354064870d045608b478082bf1efa1c6c7ae8fb712b30fd42c48de6924f130c0e4806100f602f43ab884b0f3207b40f084070b9209fc32283671fca1c6c49389591eda162402149278e3625641fa89270085256603d84c30e1a379c6fa89278b123f1243dc28303da078420384c30022072406a80c91e863d2c79f8f471e8a1c6c14d83f5057e25641158df48d0b0a0c0f681e10fce101c2618011039201f43428f431e963cfc7a3823305360fd46fa47e7898603ac00880d701921c343f387a11e8621ec45f848b1ea2106422e8f4c90f700440e480d50192018415f942d282208ac76f8f4100f20a649c785c88fcf130c075828303c207b40e480d5019e0324030807b017a1d5c3ac884b106e1e6440786850e9e1f9c7ad8f651eda3d74a30871b0b120afc14c85d300664c7c296836702b91f9e26180eb0392018403d80bd0d0a1d3c3ac8837101e1d4c42d8749050607b406a80c910f61c6c3f385891f6e0aeca1682c11df63bca43dc07b01aa03247d782bb285a0b0477d8eec8fcf07242fa85ce8fbb0e9c6cf47958e1a3ebc7db871b0b1239ea3a7c0d701aa0324386848b006e106415f8fb108ba3ed2342c28303c21a141e9828303c21c4430381ed0ef61c6c1d686938bea36aa2e4d2f305010f4e0f78283800a) (q (ReplayFast.packedGroup 6 0x4ba205ac0b50b731184800428381d2037c77440dd858a0aba05ac0b5062e0c3417880d9019616240eb807b0e1a037414182958916106423084671fdd0a0e0308fc51f4a03ac25a8233053602f42e487530c7a216c34e87b30d4e0b1419940dd816a0c4c6f140b5816a0a5400287110e1a1c3c06e82830d421a942dc8087090e122c01b802b0046106406d84ad013603d432b826b1bf516e614186a50d420a5405a80dd0b12075c00287111fce16e41f48edf020a1d04992868b0c0e3db42fa89368e8300141f683671f8a194c1798fa5273208cc9838f6c8d174a5c1fc900885070a5405a80dd0b12075c03d80050e221b3c36c84af098e3fe47f385b907da154476f87e701d60d9c08285350b764ebc6c382f30c0e4c947e240dd8b12075c03d80dd0d421d9c0028fe71f6e0fa407584b5010a4edc15d8fa506823f1414d93a481bb01ec0bd8711019a12bc2638fe71f6e03ac9db82bf1f4a08f47c58299274a3f14a1693251de63db40e1819f14cd02d614183c5000a1c44386870f016a0a9c17e868b010e131c243848b0d421a9401b802b0046106435380db095a0374079809b01ea195c13584611f123ccc7b58fc302ce1d02141c069078a075c03d800500c21c44386870f016a0a9c17e868b010e131c243848b01b61a8435280370046106406e86a7095a03cc04d80f50ca6195c13584611f463dac7e184b505360a0a345c5890d1502d62c480b48ecf00446f1468b88c23fe214ac18102fe060c34582951dd60c643b38fe89dd73ce400287671fd20fb41f4836707de34dc7b893191fb522fe01580da852b0a5445f83190ef522fe38788bf010e1c3426384870e22122c20c84ad004600ac01b8011052a001435086a501b6026c07a865704d6378c6fdc4611fca3e247e18b5f85860caa45fc2950b121a2c0c1817f000a3b7c7f3831907da0fa41b383ef1a6e3db498c8fd28d17060c0c0868b0ece3fa418c92d91fb51d9e03d83ad1f7202149db831300220afc7d39005045608f41808f910082018407584b1017a1d5442e872725064002345c069052a11847f28319000a0fa496c85890e221c3438785b9010e131c243848b01b61a8420c8345258e12b22dccfe706324b647e942958b120eb405ac4611f6a3fe4008c08506260afc01b870d098e122a002c0eb002211847a8846100220014a0b933b039201842dc80b503c2078c0f28ee11a4602f43aa885d0ef23ccc7da8fe5020a0eb40c540b5917e1a2c5af84611c0237ec0028461117e07c477082950022505c99d81c900c202f43aa885d0f4e3f941d680b48ebb1d7405e45b988c2004400294172676072406b80d5019e0324030876703c607947f28ee11a4602f43ac88370f9e2d7c2dc4edf9e72162479a45b9a82e3ed41d6870d200640042c4871b1ff20f7c24583670b711d9e45f87670d1707bc0f8846100220014a0b933b039201847b58f331dbe04140b3868a9dc35174a0b8fb49dbf3ccc7da8fe5020a502a3b3c76716be1184700c4b7200537fe425872a8ecf22fc0f88005282e2d7c3b38b8988e22e223b3c17f08c20a540088005282e4cec0e48061017a1d5442e87a71bf602d60cd8f6b033a067c7888ef127ae02d43b38f889bf700146fad4171bc711847da48bf917e0a54002801103e634f69768d2188c23f4245fc00508c2348ca0b8fb500224cec0e4806103da3f941d682fd017a34843aa885d0ef21e9c5af818500260abc160900100220014a0b933b0392018405e8759106e1f3c230829501860354801871b117e0f6a691c4b520013486002941708c23ed40f68fe505fa004499d81c900c202f43ac88370f9e2d7c8008fe505fa0eb4801871b07b63dac0fd8a1697133ebc17f8fea96cf117420c8fe0967b147c2c2492d9eba06747834767845e1d9a493c06102ce053245fc3ef068d1f9e36c85b50d9e15443868d9f1b22162429a8f348d0b1e84340c8bf1ead11c617e9458863b0d9c1464295800a0a5418e8fbf08e2003218ec005052a0c7462b84711f910c7614a831d1f8511de33182b50566004c1e0818487530bf41d68015002e062c23b82b4863b0044002941726760a547d582fd0392018405e8759106e1f3c3ab884b0ed6004414a8f47000a505c7d583ad0392035c06a80cf0192018438784711f920ea47af86811f8e07bc7928167020a052c18e8367033606740cf8f091dd24b2c17480b48d03505c7d582fd075a1c3438d8d9f07be16241b38fc5091616e601b828c87531b3c36c81e103ca3c942a88fc70a6a1c6c6c84295800a11c43408011000a505c99d81c900c200341e985b91dd63d947a58feb1f5e3fa40f089271e5a02f40828755052a21742c487790752062a2dcc685000a505c00683d30d02004459e89270b723cfc7ae8407075a35846ad86630fcd16e60f28681000a0034a0b83d30d0a2cf4008933b0392018405e87530eb2216c41b87b30f9e2d9c38d85b91f720eb41ec8367259624b47c84b6780220014a0b933b001a0f4c0e48061017a1d6441b87cf03c21a141ed8b671e460eb478c4b6780220014a0b933b001a0f4c0e48061017a1d6441b87cf0d0a0f741b383db0ea6216c3d9873d03c21a0459e870f16ce4bf49658041053a0ba419880750e52058c6058f0696cf00440029417267607241d687a105564b2c7de934a967b004400294172676) (ReplayFast.packedGroup 6 0xfbc1b386a70c7a3f0c7d1829b0f713cbe23080b51fc93cb60bd81cb25923d9478ac38907d93c062be844697931c345e1c08709152c9605a80930dae1b3c38784c90fce11847f28b251f861ad400686a91f46195414d8bbd977a2f0c3448bc8964b001406c80b516493bf617c83031f313bee388870f011212442548d6f1aea1a246b640b581d602d2779c36d1ddb198c68a4eeb80d60c2406d4ee99f760f6c77b44778ef21e9c23b4ee3896e02cc801429588c611747f840b58e1a024c05a84c5010e0a52700c0870e1a122c20c802b090e1c3c18480db01ea08a205ac0b509663fe425880b48d3b0fd46ad40b5816a0bf40ea807b00c202f43aa885d0ef21e9c230869d08ee3fe234ec46101262d9c80180b30d3a3fe26f1c309284d1a763868093000a2d9c2f485ef016a0bf403d81d500c202f43aa885d0f4e1d4c42d87f1075a3e8c11982b508e6400c6f18df50d3a1a9c9374df580c218f42e4829b1f85378e1868de28b73075403d85b89bc72d9ca13900296cf1324801493787820aba23bc3ad05fa075403d847682fb132405940b583aa024c03d80b502fa1d3c00884b31c011d3e2598fb482fb1c3400284c50bda14b4043848b0832102c0158037078a01846f193b700220afc43d8307017a1d5c42587d90e9e05f45b38fa282fb018422c845d0c8a3e7a05ac93726f637d449b830503aa378c05a846103aa01ec7d1830500c202f40be80d116cf02143ab884b0f321d4c42d87b3060a00140308fc305362d9c16082bd006608ac13f836706da05647994b67860a4cda0bec08505760afc160822b047a1d4c42d87b30f1e0c147e18f890536010412e83b7066102d6042807b00c202f4183941107b60aec15f82c1045602d47fc875510ba1c9c3a9885b0e9201ec0308f891de201040be40b580f6018405e875510ba1c9c3a9885b0e922d9c0208ee31f4a3b9420880b49dc7018432282990b912d9e3aa885d0e4e1d4c42d874900f601847c58ee3082200f405ac0b5011924de0498b67126d37ee3ab884b0f323eec04293b71f520f1443d800500c225dc1838299045a0afc13f802900660d9c1b681591e792d9e2648b6701670c5c0594b678d26361c6dd8b669b8b0db45b14dbb896612c47fc4d8785ee0c047cc4b678d2613240ea807b00c202f43ab884b0f321184430cfb50eb60c4c786475b80c23e8c7da8fc3010a0c4c15f829b04560a02349c4c9285116e6082836d275d024e04985b88d233e9c80586d70d9e400432a846f8c8a36d21edc307285905f6593808d08de02d60be80188127024c05a869107b61a4c006877a8d2702d4049869107b60c245b343db83ae01ec1d683db06121a4a1edc0eb05fa0a9c1ed8693926e1c6c38786b51b8a1aa455843dba6ca018405e875b102220e43ac88370f9e01ac49b871b07be0f6c1b383ef0d2601ac38786970d4e0d3c07a886105da0d22349c63d05251a463498691010e1c3406c82948d2303ac04980b50d224d940eb807b1b0e11843f38fe51f462ddc7e14d878d222d9e0028b2588c23f941f483f91fa11a4605a809303ae01ec1d682fd126e03ac38d936500c202f43ac88370f9e1a441ef4b1d883203d425646918e361b3c36b86551b7611843488fa2926f118480148bf917e122a348c27d16fd024e05a936503ae01ec00286cf0db2024c3f38937282e3ed47d7831507da0fa400680eb06ce0e241f793251e4615447ae81050a6a34dc9d7817f1b161a446c8493781261a4c043870d1bc624dc06c831109162d9c7f249379bc602d404987e70d260014075893710f60be418183e91f320fe47cd49378e1a021c15f80370912123415d82c10d9e1b5c32a936503ae01ec03080bd0ea6216c3a487f1164e361c24e942d014624dc2dd84e30cfe1a0c9be817f16391f9e0128fea812737d434980870e1a024c06c848b006e1f9c18382bd016a1b3c38686930dae1954043848b0832121c3a7871b126f1c4438784ad0d6a028c592817f1b8236ec33e8dc48e9f1d3c80147e7816a24dc7dd409381d637d405a83c510f61b3c38686930dae1954043936503ae01ec030870f017a1d4c42d87490fce1c6c49b82bb057e0b0401b8489091a024c0bf8dc11b7619f46e286b5285a361c593c03d0121024e24682c100c202f43a9885b0e921b3c36b86550e1e024c6c3942d01461ad4592cb27164a19f458f4d8788c23bc249bc71b016a1b3c36b86551f6a3e5432283a71b751f9e043807b0e1a3eec15d82bf058200dc11e84891f261234993804101223bda349c0b50b12401c9b281d700f603ac34987e71f6e24dc7f3831506163e947e28b7785362dda49bc589200e1c3c1d6871b126e0c246fd49378b12401c38d83ad0dae1b3c32a93971b751f9e803870f06220c1c7f386b51f8a1c6c35483a71b891a4e2c480eb016a401c9b281d700f6001403089371b0e3edc17f80bd0eaa1d5c3ac885d109620dc3d3876b0f321f3c3f3806b0d263f9c1f6800d06ce0e249928edf1a363db2349d0070e1e0eb438d895101b61a4c07b8dfb8d6a3f143548dc48d271c4430386931ed91f9e17f80051f4a37ec7f383ed07d20d9c3f34dfb9f4a08cc17f81d700f60eb438d82af07720f6a6c3c061010a4edc15f8fa5045608f41818f8b05324e5c2e44937816a132a3f3c06125d20a6c7e983f91f891d9e14d83372502))))) (q (q (q (ReplayFast.packedGroup 6 0x34dc7ae47dd895e034c0668c5701260014030870d01d611843ee876716ce505c2388e7b189a066401980fb02223ed47998f1100fa058c05e92cd0eae0d9c69a4b67812611843ee876718ae21ec77147dd81b2033404987a116ce13144c387dc9dc703ac25780d9019a0014030870d1cf631340cc803301f6044415f8fb51f463ccc788807d06da058c9a84ee180c23cf478b8df51f5139ee0498f509c03198c7914df586da4ec26cbcfbb0c8a3e5262bc77b061a509c230809309921d9c25780d3019a03ac186800500c21c343ee8f5100fa0bf46268199017a3ccc07d81110eae3c4442581630ed6052c62b836d1f4534f61808f94977b020c98e8199004e04445de80da98af024c00280610e1a3d4462681991e6600cc07d81111e22058c0a5836725992ef607a80f7038d21860498f45010611843eec093000a1c347a887dd1f69209e04980050e1a3d4c7db87dda6b206623b3c1d903ba3ce46268f54812703ac049475b9f3a1f9c38686d70d9e19547f286451ced1d3e030876687530fd46a942758336087a0c4c04304e9043662b8fc881bb00446dd40bb810a02f43a9885b0f6634842e483670456010c15e82c10661024e0c480dd095e02ec25984b720063b8c3dc8fc3096e12cc258900301261c347d18fe51ff20a6c00883a90e9d042e1d6836d1a190376230818901ba042c0068bbd2589042e0858461021a3f94a0b81890e1e037435a846101261c348018fb50d520eb46cd410d8216062438780dd0d6a1184049810c8d3f1c34354871b1d05043636b86cf2006195469e410b83122ac206ec461000a037418c83ed02160dec7e8410b83123f0c0858f670f71042e002831907da0d9c03d806109923e8c800829b05ea075c9d280bd27463ed206ec4610312024c03d80611c02042ca0b80b307a613247be8fe51f6a02f41d6875510ba1de43d3818b00260372085c4610fba11847f284611c0219ec0c4809300f6018438682f7017a1d5442e87790d3e0eb46cc8d9f0316004c086810b0eb6365c30986f10c922114413475b9bea3e8a34fc18900f601842308e0105ee02f43ab884b0f3221840c4809300f6018406680d909923df47d18fe506020a6c05e87530eae216c42587b30f321d6c31e869f0d4e4b8c19b82c100860aec1b392e91f691d6e7d1806126d61d6a700c1891f8534f63548d3c9bc71c6c3228e7a9a7b1c347418e7d0d1239e268dc87b1dfa4b12606d31705f63e624bfc63d270d0ea61d68b70831300141d48189095e1c3425984b11a4617a47008ff892b31c341d6871b1b3d24de05e83cb0ea906261d48309000a06240ea8f2d264a1dea0c4c18907520c24a0b807b000a1c344ac932507da0d9c1c48461126e02cc012897f0bda14b4606497f80f601847dc8d1b05fe4d8249bc46112b20ea4002830907da0e241b383e925da4c941e28189282e024c388870d0b6a24dc30387e70d423dac34585f512fd25660c483a908c225640598fe5282e024c002870d200217a48018e011f6a0eb46cc89878cc63fe24acc07b00c20ea42308ee1017a261c4ac8fe4930f06246f183a892b306241d48309282e01ac049817b000a1c344ac80f701b624d44c3871b287d25663ac8837101e16d41d4941701261c344ac871b1b3e173c1d685f51eb906261d48d3d0311346e0308d1b1ee124de03d80611f5a0bfc05e875710961dac794940502ce3d8a3eec1d51fc906262308fe50752505c0c4846101261c3480187dd1f6a0eb46cc8663200213147fc47dd8e1a1f720c4c3a9282e024c03d806109923df42308fe51f6a0eb417e80bd0eaa21743bc87a70312062c00989369efb07540eb8fe89e5f0ffca174e8187fe089a68dcd1b1e7134869ad80bc87530ea4185800507d20fe4690498586820aea3cdc93703110ea61d4877a879721743f143a9875212bc25984b72852400a1d4c3a9079650a443d870d000a17b429684611f4616e4799854308d23ff223ec087090d0f2e1d484c910f60f2c03d81d500c202f43aa885d0fc61e9c3a9885b0e92131406c80cd012611845b38ff90f3611f423c866300123cba1d4c4611fca0ea42308093000a50a438686d70d9e400480186550e3639ec6cf8e81130a19f41d68e831f6a0c1c04282bb1ef30d0c06d4f4181ee08821d4c4611fca1184049806107523d023eec71b0fb9174e38d85d29e83024c38690011f46400c38d8d9f075a3ed4a088f8905322eaa1d4c1d5095e0364066807b098e3fe47d18301017a1d4c3aa885b10ba1d243bc87a70fc61e6c23c800907523cbe7da83db05763bc416080908f370c0406380cd00f6123424784911fde3bc41ed80551f6a1e6c0544dfb9f2a0f6c77249598e22181c049870d20163dcc6fd85f512b12c9631e932a925b034c0ad80b583aa0364066807b006603ec08782bf0316061c1d6892c812703ac5928f410166024c0068f2e812702d459280930e1a00142f684611e8202cc3f384b7282e14b403d83091e5e0fb4992836707123cb4606cfb51e660bfc6064f4188c2024c0028b25016a3d043f38f2f1ef22ef638786b50dae1b3c7d18fc30caa0a6c3548bbc9ef31c342f485ed0e221b6c367830b264a0fa41f6860b07f2150c1c94f77817a4d740a64f4188c22c94a148f411f863d9e17a8fa29e832c94a1484611e5e1ee6002806106320fa41f686a10d4a) (q (ReplayFast.packedGroup 6 0x24c0038295001a00140578083062a01ac98e83e907da0dec204821701b613241c482831e4a076c7e34295815e001c0498005062a0fb41c4836707d20fbca0b9325177a0a5414284c9004902be0038093000a0c541f68389282e0a0c9a7817d0d09024e00380050e1a024c04387dd189a066401a848b01b213141f483ed27320fbc1b382848127001c002870d0fba020c0cc803326ae1c343ee8083000a066400f8033189a0c7400380930f4202bc0128ee3052a4c3c998832b04ce1ca2154c8370ec90a5614180930f4236dc3318bba815f001c0028c4d063a0a0c05780b706320fa41f6939907de0d9c14284c908c21ee2142c70d010600140cc80fb263a066c6268283050a34dc0ed8f70850b3c740e88f388507001c14180eb050a0a54059c0b300190a56003828301d60a14002831507da0e241b383e907de505c043870d264a0aa498e8199052a2ef40cd80fb098e2d9c17f80248553001400380eb090e0a161418087000a1c3418e8285033200d424580d9095e131c68d869e850b0a0c18e80070126018436b86cf1e863d447a3829b05ea0a1401286550982191468588d727490a0e07580070506001418a83ed0712505c3a082a915620bcc43042a98e1a1a2c0418005033203ec98e819b000e29fc1f6836707d20fbc04987a10e224c945de8b3516ce071c17f82ad055200944e984c901460d043038a0514261364506468b800e00141f480930f421a147a282f3055a0aa47a393250ef61a84345834111c51dee79f8f190e221b3c36c84c91eaa154430394731ea11d060038283000a0c541f6837b07d201ac030870d0e82020c98e819914fe03ec14a8409042e036c257877b017a01f403f88268ef7001c002831507da0dec1b380610eae212c3b5877b2812052a3bdc007000a0c541f6837b01264efa14ac70d010600140cc80fb00664c740cd8007062a0fb41c4836707d20fbca0b806b00c24c945de8b3516ce031c257807d264202f414a8f1c8e83001c1418005090f0c541f6837b01263d22141c0070db61b3c2438741189a0a0c3b6d2b728a60fe41c9474181d2039c0038093279e3cfa243c007000a1c3436d86cf090e0bc41f483ed07de0d9c3a08083189a4c740cc93990726066c01980fb07f20afc6068b668e83001c00282f107d2024c7a182f527423d1a243c007000a1c342438083033200cc9ab876d000e1d0425b80248e831db4257870d090e020c002819901f64c740cd8007189a0c7418c86a507d20fb49cc83ef06ce2d9c3dc84b90e823cd23b6c487000e1a7c188876d00fa01fc7db476d81261e8418e8007090e1a7c18883191dc6009403080bd0ea6216c39e89870cc62ddc7d2469f8e1a020c002819901f600cc98e819b189a001c03083e907da4e6415f83ef06ce2cd45b3807d017a1d4c3ab885b10961e143b5820702963c72243c31d01263d1c7a98f4309620a6c0498f5300fe001c0028061017a4e943ab86851e8a212c18c879927260fb218ec0070126001436d86cf06160fa41f683f9277a0e4a003c0070ef50a56030875710961dac18e814a800f121c04980050e1a001c3b6941707a602cc14a870d010e024c00280610d9e1c3c36c846120063f0c7a88fb501d231340cc807d006a122c24484af098a123405e86b5200215443a986a90d3e1c6c42d8e690fe216dc27140b3898e02ca3b6c70d000e024c002876d052b1d9c26285ed179234d420c8c4d0a860a547a8476d890e361c3868007010e024c00284611f863d447d180e9189a066414d811116c50a160498005098e2f2401a8419257a3d3422e8f50800f11847fc8c57000e118404987a1282e400c3318fb4800f118473d8c4d000e07647994007890e315c230887b1cf61c340418005033204441418c4d000e3b9c7e1400798ae21ec24384611cf6313436d86cf072e1db42589347058201fc3868083000a066408880fb263a066c1418c4d00c202f43a9875710b6212c3a4873d0ed63b846fa800725f63c84782808d02c63b9403a82db1895001e03f8061017a1d5c42587990ea6216c3d987490582024c3d0829b06664b9433e80430b920a142398007045a0db40488f1f05b63b726fac0611e4a3c246fa8f988edb1db48014e019c023cf2771cfc51f56198c7e44c5798ae02cc2438c5708c239ec0418c4d000a0a0c386819902223b8a5b1cf3316c63c42771cd871f863e8c69a8f331dc63c42773cfa51e6a3c4c771c29b16c70db40b18b629a6b024c002870d0d9e1b640ec81cf0ece3c742f685e90bfe1532141c00501ce03a49738282930f1c340418005033204446268fab1e0e3c8c4c38f9498af121c049800500c21c3406680d301b212bc26480eb0ece1f746268199006603ec08882bf07a611847e18ff91e663c4403f8163017a1d4c3ab885b10961cf43b588b502960c747d14b1d8ca60a3a1e9d47507a63eaa4c3c16311691f760498f6e890f1dec62b80050e221c3438787dd130e505c1848bbd0d0a021c243848b163a3baa4c3c7dd012600143868461130e021c2458f51006a06624c3c46118ae21ec3ee80930f42001473d8bbd060e400c4c38c4d1f6e3c8c0ec876d8e1a020c0028199022203ec62680930f42018403f84bd0cc63e547838f2302c60db40a5876d106e1d6405e80e701be3d749878ee6977b1c443868bbc8d0b024c3424b679e46) (ReplayFast.packedGroup 6 0x17b429693691d911d6e04280d905760b0461d4741800a3b62394c007080e010c002870d1db23aa445d8ed507ea1c6c6f3469d810a1c3c99682ba8407361c0ea807b0e1a162438d8de7149e081410185cf017a3cdc4074685800e101c02180bb0217001476c8eb51d52198c1d6869c8177361c7718f991f5650647e4893f1b82356c1e6847710ba1e5c9d98fc2808702ec003810b010a0c4c15f823d0d0a08ac6c386db0d9e035c0f086a5072e18f434981e503c2001475888bb1daa4e6c751806500860a04082836d0f3902ee38780070216021418982bb057e08f4177868501e600a46c381d500f6037406d84c926e61a4c1898085057e08f415d82c1000a3ac445d80f1273602ec4bf92e28d0b001c085808506260aec15f823d0582361c0ea807b000a037475c80051d623aa4078939b00ca06861fa92e48217068434281e103ca042c0c546858342001c36d86cf080e1a140f7839703160eb40028eb11d723aa475183f506da34120d0c00503423b3234fc0f127e11a4e0028eb88d171d6405e4685800e101c1d4c0050e1a3ad475c8ea911760eb41d441a1800e0682340c4b127510abe2398bf28343361c0ea807b000a3ac475a8eb900ca03c425883ad046602f43aa875910ba20dc3bc87a70f9e0abc16082c705863a6c756808100a6068460580f31d3e029407f819b030906861d681d5000a1c443868ea903420fd426485e90bda0f3c305836d0a863a8a003c007090d122e032945088df00143868eb11d463b6445d8ed506da1a12156c283017907ce1d681a18e22181c002870d11763b5475485f51b2502d63868d151a1a11cc6834007852a1b3c00380d728521b5c32a80d501921b6c05a8fa5200e4e5c0d083971e6a0db46898d431a8e0eb41e4867f1f6e34944c28d4483431c440f081ef1eda181c80285f50e363a2205ac00701ae50a443d86cf0dae19545b0937300f6072436d848b072e02d40f281a101120f6c0f9868108de0ab46fd446f86da11bc1d68f228d031a04142c3ad1dd907ce36786d70caa2d8403d8fa91e7a400c7b9943f06da04140778d1308aa4eba0d0c6cf0dae19545b093730e221c3c25481c3034207cc7728f5b09223bec0cf8ab307a22bd20f9c70f0e2212a43b2875b0e5106867d48f3d1dee1dec1b68491075a341a05ac6db0d9e122c1cb800701ae50a436b865526e601ec06a80c90e221c3c14281f3016a50441ed82bb057e12a434582c104560414349869f0e8216243b281a10311122e00380d7285207bc24540b5816a3ee23bdc07b1dd225dc7b9849101ca011c9c24007800e121e0028ea4800f001c14ac0051d81001e03d8295000e021418382bb05820f6ca0881d5000a3b340028ed9097a3ac403284868ecb1c3c38884a906da3b7479984911df619141e88e208e830f6c15387290eb61d046fd47298e1a1ca469c475b8c8a3bc43a0c4911a621a2469947299a8611cc697469380f63cf4774897720060414349448b8d9e1b5c32a80050e1a3ac476c8ec91176378c76a4295800a3a940028ec100f60a540038085060e0aec16083db28224dcc6dd848a8d3f40047c88ef50d271044023849101ca0244348c0191bfe1d32345c70f0e2212a43868edf1dba12446b38e1907a234b2245c0051d9a121e0028eb11d5a3a6c18080470922039418ed3810121001e36b86cf000e0a5418e81d51fce3e747d787e70cc619547f2875b0c8a06046da4295852a3d2c3498766852b1a4c7be4007800a3b04367848b0dae19540c5831d0db6001c1cb83ad052a3e9479a9007272e0db468942958316122c18e83ad0db61b3c0038397052911be1b68f331e7a380423742ad855a3d6a14ac0051d623a8c7798ed8850b0eb436d86cf072e1b642a88295090e1624142900a8d0b1c6c69f46818dae1b3c7da86551b2e0e9c689448b800a3a94003818b0d26042a243c70d031234346c283ff14160524794410b8db61b3c1cb80050e1a3ac47518ec11176042a003c18b000e02bc18e4295875a0a543318dc10e361a4214ac711201616243038294863b1a049f142ad81de508423b42958e1a0eb44ac8d930bea3dca142c6630d2102be00286d70d9e3ac47608ecd1db20eb4331865508de3b22003d429000a3a9426480050126001c76a4093800a3b32003d373095e001c0c58093267602bc42e8755101a02f42c484af01ee0c3403486db0d9e13742e6852d02be3cbc1c740af89921e9c3bc8589000a02bc7604007800a3a94a14818b012613240038285055a0a540778f70855b03bc7b64295875a1c44303870d0b1213746c9428581de3d92057c3ad015e1e6a141c00501de3aa20c5c0051d6902d67dd86d70d9e3ed432a8d970f29024e04982fd05f63e72049cd3d1f5d001e9b984c9095e4cec05e87550eae1d6442e884b106e1de43cc87cf000e024c06380b3861a50ba057c0130466062c7d285891f4d024e264800501260d9c75280051d8201a40028159117602d2049c3ef26e602bc1e780931e8502be9b98f9d01270c341198b25050d001e3ac8837101e1d5442e8779095e3ebc7db8f451f723d742c485f50b9a14b44964005800a001c1418093062a0fa41f683ef06ce0e2405780b3264a4b2414284c5177902ce05780930166001a057c0070126001418a83ed06f60fa4a0b80af052a10249879331055a0cac9e88728855b))) (q (ReplayFast.packedGroup 6 0xd1c16082b1021a1e9a058c03b000e0c2c1fc83e903e24c94a2692c900fe02c405ed41107b609c416080051d4a3aa445d8ead1d360414023819f01c202340c3874910b61dda058c00706160fe41f49325289a4b2406480051d623ad417d866302fa3b6201dc00706160fe41f481f101ae4c94a2692c904061c347908f191e3a00ec79c8edf097602f40588de1075e366205ec007289a0c2c1fc83e903e23c6476f93251e3a1c4438683db03863b740cf8ad9075e2b0a058c07f1e46380417d86a50c7a03bc9798286800f0a140588007000a02f47668ec100fe077c98e81ad03364c3c62680051d723a8c9d58e9b1d3e0bdc03181d9008a0624046874b10ba1d543404189800a0b0416393471d6902f60028ec1000a3b340588195282e0f4c203800700fe31340028eb901e23a8c754806303b20fd40cc8e9f01fa05840f981eb1daa12ec05e87530eae216c42587850ed608340a5814d06ce16dc0c441f3800a3134751806300fe1c3498e819b040e1e243c5884b106e1dac3ac814d017a14b425784bb0bda3b520ccc0051d6a3ae43878edb1d360bac16383a517e106560038c4d0db61b3c1cb80b1080e0e6205ac0fd02c2052a058c0b50612505c0358007189a020c002870d0db61b3c05881df261e03dc14a931d03322ef40d68033095e4b34147839107fe0d1c32982c117123b247668ea31d363a7c033807f03b203940228491063902c614a800702f6065405880b5282e00147668eb5055a198c76c4195816a001c0028ecd055a3b6400294171d6a198c25e82fd189a3a8c0318ea9039e01fc1848283017a1d5442e87a70fc607cc0ca82c10562005c117847b1d5a12449ed8e9a83e71d6441b87cf0eaa217439382fd000a313475180631d52073c03f836701061c341f783dd0e363b540f5819927963b2407d81111d5a104474f822f0096006205ac00703e6313436d86cf072e001476081df261e05ec0588c4d016a0a160028ebc816b0ffc0c480050e221c3c7588ecd1d460db423984a9016907ce14a8007189a1b6c367839703e502d605a8d1c8457096492d420380c6019479041f382f602c46268083000a1c347588ecd1d523a8c032830100fe073c1b6817d1db212f43318eb5268e50441ed8307057e0b047568e9b00660384023831d257a11cc0f58d3f0e363b520bec07f00ca00141868283096202f43ab884b0f3205f4143822b04660afc75a417d861a2c92003c487000e0a5205dc06b03c20e040ac400783e60eb414280bb000e505c002870d0e1e3ae410182af02fa2dc46a9832117f20ba4159c23b056505f6002817d11750abe00382b300420aba101c0051d723b343878ed90d6a080a157d417055e03cc04080051d7201ac386870f062e0acc11d8ead05d20b0c0528bf9042249cc45d42b3862e01ac58e42af800a3ae476687110e1a1c3c1758e9b058e30045fc84a9055d0a1605d8007282e0ea45c481f3075a0754a0b933b000a3b3476c847710ba3b243aa8411050a001476c8663097a03dc1848337068e0b0415987ad10221fa426b847a87530ab40034337800a0ffc75e42ad8612194c99541f3800e042ea0b818a81770a540028ecd000e02ec2039417000a3ae41d4817d021502ee14a80930176001ca0b933b03e50a165b080bd00ce24fc331900283e70754a0b8b89000a3b6475a84bd0cc60eb449f8477021b21743aa82ac8177001c18480bb0992509a05dc0051d82001ca0b800503e63ad2057c08524bd001e24380070529010e18986a4800f0014766807b03aa001c6c38043021a02bc38786b5050a1d0425e80bb0d260cdc35483cf01e600140f28ec9044e17fc22f8ed0879f0014388870f1d3612a42488d710792389a05ac0b5079234ca05dc00700860a1405d870f0d6a080c3a042859b0e075403d83ef0e8212f41428693066f02140028eb101e2019405e86a918761d4c160885b057a1ecc11e939b066d0a163a0870f0d6a1a4c101c0051d6a0eb43318dbc815f00147668203021a010c00380050e821a4c0578ed5097a361c0ea86db0d9e162438d8189072e078403d8005050a03cc10f8227033606dc2f78e9f0b9e03fc40981870fa61e02142c70d13061a749d580c5017a089c3ac85ef106e203c2e74203800a3b340038043000a02bc75887410d260fbc0328203000a22ec76a871b0e1a2eaca11939a840712f43498d8703aa01ec34e80d101aa001445d8ed527561c6c05e8759106e1f3c40783dd0ba60d9c296815f08dd02be02180af03150436049868501aa0324003840700861b6c367810d03de0e5c10182bb0d3a0b6c1428f5b1ebe3c747ac836d052e1eec3b2428585821b6c36783970312361c0ea807b050a0fd407693b508ea0f3c3948f2100c6310c33f83a71ac11ca69da806518864b9433f82971a560db478f43cf9f523e4c032829725c90a1636d86cf072e3e649e083f30ec9080e36d86cf072e101c6c38203079e3d6c7ae8f731e3a0db414243cf8312075403d83f501da4ed423a8e0100c602f43ac88370f9e0f3c3318f9506da1d921e7c1d51f523eec1b683ce84073b8ca0c8d48821b001c20380430e523e647af810d1f923f1c03282028d0b0014766800700861a1434987290eb61de60028ea88ecb0e9c682475b9b0e0014758874103aa01ec0768065097a02f43ab884b0fb20fd4002870d0eb6) (q (ReplayFast.packedGroup 6 0x3b3603e82f3278d3b2611d828e8e47019411687229d8b03dc1ff83469d8312f4208864508b13af603f84bb0f713ae618081dd26f13ad614c822d04b93ac60f4819083c7078c06d4ead8b56126c38c4ea981ee079406d4ea588ce484a751c3ff07f647f245ec8bd10993a7e92c87069d3701a42a74961885610bc4b04e898922123c8654e7b8d561cd442a4e278ff620b2700c58908f137fe02b813a88f7198c23d4dfb86160d1a6fac3150519378e393873e9bc3018c7bb4dc18c6e09b26dec61d1b6f1bfc3714db5867e19e404d82ea855f0bcc19882af0fa9365e31d86750cee02b26c3c2e306a303d4054434986a203141a4468f8b8a1a3c38e4d858b66028c0e34d4986160fb26a2d24b0e39350e64183bd180d34fe63b83bd17f534f655f83bb1a9d155627385550a1534e62d487189a6b16a4291413f89fa166a09cc13f003e04e2699c67f0e3d34c636787189a5f13dc2914d2d8c4634ae3e1882c889f1c3438c4445888a008c2274d23893a113a690c6d70e31347602a849d0832111a685c5bb0bf1315e2d184f70a4931463fc881d0c461af42844c4b8dca1c6261dc4f70a5130ae21e8528981b1c042a84bbd8e020e42293c4f50a4d2eee27a852496ef10f431d46698cfe19a25b8c21b08092d9e2dd858e86230c441f44b63909e1c225b0c6e506412cd60998528964f186c30c8038964b13dc2cc421986763de2109c2190426036a49ec341080d242e48583b112792c761a086b495b301fc03e8ab0957321444164ab18c2219aa505c31126c5261e04080f301b5261600f826693070154053497f88fa2f0c20c822892ef015c13649598dca09b249fc5ad038d24b62d085ab0326007c05349278cf212aa46bc0c7018a1a8245dc30b10760d2a45ac1e702b121ee0ec836d0295218e0c89301023e1662430c6010e311abe357834c90bf16bc42ec6e70e31216e04081c490a716c438c484b8b56128a424c7ff088d211e27a8522908701a40f680da908307bc0ac483b8ce21c620c2c3ad03aa0612417c1f1105d20e6104808f272a1e1a41bc38b070a1b8a417c31924e520a66288208900b00f406f8804904f12540474825848209b23fbc7f70e3117ce2f9852f04124fac0a64821829a0f9c3af481f8052099a40cc367275d09d607482f300fa0b1c01e8274902f16bc38c481386ce0e62408c6370895203e1f7839a901b072c0ce803f07b5201604693e105611ffe20e841b0dc51fde02982e5094202a23f7c2f5052e1faa3f6c13b0b62070a3f5c0e3008e0b3c3f5439589d210ac284430d80a206dc186438d871a1b541ca47ab8f56518c1ec419981e206623f5c079267d0c7603c831c8b9301942e447e980ca3482070c0e127091d3e17a874e8fc7073496f417d85fa05f22dcc3010b711f869229242816b073405a47dd839a249a3edc1cd0fb51f6603c8b268faf0bec9c547d3800a22ea3e8c05704cd01de00680768f9f031496347cb8e1a49da03ac06100e9061603d818484ff019413f409180f20242158c07d0561061e03d8186811b01e4046447b80fe11ea22cc06708b10a1e032828685030194140415180c605420a6c0630299053e031814e8297018c0a5447980fe11e2047c079011d1f2642988468f87214c40f47bb90be1fb23c1c85f0f05006642580188f27212c3c9476390961d8a3dcc85b15711c8e42d87228f671f5c3e147b18fae1ec23bac7d70ee91eb640c88168f4f206440247a190321ffa3cec8190fdd1e6e420882e8f332104414479590821f823c8c84110411d9643187648f17218c41247818fa620ea3bec7d310251dee3e987f68e5720443954777902220e23b6c837101d1dae41b878a8e4f2174393476790ba1e42361c8490d851d9642186c287871f241e1472b8f960f0a00cc72b00311c9e39380188e471c8c00c43db81ce01841ed475b86220afa3acc06b25991d5e0429290856f021415b475580ae4a1a241c087090502b604080ac81530204054428d80d60a32242c087090912260438488852301ac148428f80d60a3a149c06b05250afe04282be8573021415c42bb810a0aea15ec0850579149637385248b371c342cd459d8e1a16722cfc70d0b3d1666386859882b301a40ac415f80d2057a053c081014d029604080a481570204055415d80d205720adc06902b518ee372863a8a571b9c29545278dce149a291c6e70a4514a637385288327020c0c94191810606420cbc083032d00ee236803a8ea702149fc47518966348a3a5c1d50ecd1ca60028ed48d3f00147684685800a3b22340c0051d89174e0028eb08b9f001475644d7800a3a8a23bc0051d3d11be0028e9a87bb1e2410343dba81e01d21e9c1e100d24c321e7c0e911690ea613583218cea1c62186c0f30102029c052925504410ad633c82e884eb0ac43d387ad10ba20443da8751066202341f7827482fb01f40ea83ad02fa0612157d3290f4d07ce31b844883331a7c25a85f50ea6216c3c287f1041a0c9c271419583ca17fc110417d82fa0ad20c4c5e90bd613f42cf417da7d21df2086c8110fa100ee00386db0d9e00ec626876c8077001c01d93d5050902f62de8c2a81631f4c3f5403b850a0d9c0039325061601fc1fc944d07d24b240f8803b017a0d9c058800706160fe41f481f101864c94a2692c9040601fc0028eb11daa3ad425d82fb0466) (ReplayFast.packedGroup 6 0x3cc48b491650b0a144c48b499f89d61f940a7806908d2264c4b780cf0182088423384db1fbe3ee489f8f0f227a14f42c28917922e16c44cdc6330e31264e0b68167221125be034914702c6444a48bc6e71fbe033c060802b003608842d8852911fb1c6422488f18ce2266c4cf89930c223cf4385489b8056006c2c2844b245d053e3f2814f001d193643587b8801f14b4233846909d6133c26984dd11422234385884f10aa213442b881d0f32492c3d685f90c9a22643ee8585001e48ba3eec4f50b5e30aa326c64d11361f7433d88a3116f1ba438e464d8dd6183c326862710eb0a6443c47dd80d61bf432a860d0c45053e3f2846708d2134c7ef88a1111a3eec385884f0ff2048c288885f111d003e0349169039a01ac8f080290c4218dc8e28299008234ec116873d0e7e0f9c3b387dd029e097c007836d05821f8c91382fb056e47ba3f2c7e50aea15dc45047e589d642f4035908300d2414426784dd019e03042c1852d0fca419c110822707f642b40ec836d060216e482d81af035a408c81d807901fa4eba3f2c4eb00d241440e690bd0b0614b42c2806b2106133c26984dd0fca21d481d80fd02c23f1418182f521821ac484a4875a17a3b1c7ef851d10ea23f438c8673077a239a43acfdf0ce23b1c38c47e589d642f42c2806920a2134c26d89631f4e16bc0b081fd207622dc28f89170fbe0ef447847df8cf2028c25644eb899e137426d845f08c2116c3f2899f0e16213c42688570ff2492c3d68fe712de4a3428885090bf21ae427587df02c2227a3efc87500d601a402f904913421c8438e81cf060219143ef84589fd718f432f4fe789b61f942698fe712c53fa61fd82269fcf16bc3738fdf064219827edc3c925611f9622d846108be133c26980d3019e3f6c85a90b71fce17a476190b71fbe13dc2d185830a5a1f942cf8fc78e323b06069802b1f8d1f962c38ec300d642042cb90b3082211e43f293771d824a5485c4fe788b6118422f858521693f9620884789fb73f6c2c2802b00363f6c22586e5088e3f4422f8fdf01a6033c7d592a10bd13f6e7e8845f1fbe3f6c7d586e71fbe034c06785e91fc3168c38c4fdf81a6033c38685e90e513f6e7e8851b10b93f4e7e99013034641527e9c1a7033a40427e8c02b003619c431984489f93033c06082271f113f1e338848490df01e403f886f203a12748514fc590d237827e1cfb7214124ae4958928933719c44cd4fbf868210227dec46722c93eee44a8fa709a619c44464fb99f72118423391349f7340ec22d90389f1301a47c4492b89b624aa0a2c1492099050e0a281430e5d3ede2308467241d3ed6015801b0c66112a7d8c46124353ebe33b87189f5b04a42884faba18a118491d4fa980d211848b48167234d3e9e44a84db113d3e9603590831f4746b414e91ce9f3f01ac22f846921053e7614b829921313e4e06980cf00d217ac7c985e89f370f141cb48cf919e3e547cccf990aca15dc4ba4f99912a15744484f9580d213d42a648cf919e22542b4888e919f15c42bb896a9183230409488ce9f2713f42a64f91a14a05a48264f899f0a3e2481a80691f1705848264f8980d2418c7c2cf8502ce05b48834f85a222058c8a24f83804e006c09d4f818a3a1c62137c67904dd3de63fc85109eef1c64452c5b10b66111a440c8a511013dce2d387189ee301cc8314f6f913611544484f6d85360a648da4f6b853621e27b3d0a1053246ea7b2d0a1053647da7afc01b005209b240bc671102d3d7609485549eb70bd42e44f598b62148a7aac0d7018e089a78ac3151e293d3624e841909053d2e2ca92ba82a3074c08281508faf018c0ed93c68f3f13fc3bbc4210dc50ca602c84488647019c322807f0cc608cc19185c905021f5c3cf83290f021a52191c32305621ebc9c48781283e0cbc34a4323864a0c8c3bb86949e93110c02b863a9e8f0edc63f4f3f838624fc08892ba920315f430148af84263cba405c79b1015220643b888f02562202452c901114a04a44574901824e04944804f3d909e20743114f3989ea1ff638086e28f6710bc28887fd10021e443d986291e6f1afc1b24f35885e3cce30886229e5f16b43034f2d885a188a792cf250f22189435b86bf0e0e4abc1b24f258f7e21541b286bb0e0d3c8e33288650e393c862178c509e3f1c042a34d2d8cfe184469686649e3b16ec2c54f198cfa184c3324f178cf2028c1754f1380aa02b247bd2152152117490e48e382460d9246fc8df11ee238a49acee11269237e1d988de9dfb16ac77e46c38d863c463d085089e130204016801d010604ec0e24f078cde1c62782c5b30951067e888910d033e432277ec6711de1237e1d888de9df7020404282eb05ce19dc76c4edd810202141a08edc9dd302040418ee891ef0ef447b4ef7811611cc8724ef58b5215f45dd46978d2e1dde3bb93c69de70f449274ef1810e02042544eed84ae3bae30886249dd316b410d81c29dcf11cc3324ee588e6162a2b6c56d25453b8604380830b463b8237dc6fb25393b8e239866a8fdb0204016801d01061fb40df4ee189ee167a76fc01d005e099a327c64f0dc53b7633982ea9db30074017826c90b31bbc42c47398e720dca42cc3730e121ce639c88588b1b16ec2c64ed5861e090c1474ec986123b22768c0550151092e35b86bd0a710926124824b0dc5)))) (q (q (ReplayFast.packedGroup 6 0x252e373813a9247034c035802b1792247601d80928c9f191c84943df8cea0f7a320c96112b610b44b643df8ce21982084c1090496116485f801501a6033c013801b0bda15f409d41098496116485f85ff20ce03bc0349051039a01ac841805f0baa257c1ef897b12fa1ba49e9884f109a492c390871d06020db425b93af26f2004c083810926122114320828687bf0f7c26ec91d0762252a1efc24b00d241442a9806b2106116485f85ff20ce073407785d509ba17ec3768705109a492c035908321420f7c18082f5215a512484a43df80d2414485f895f01de073400a8ff900be009c00d83df0e4226243dc8785124604d40cd83b704150f7e0349051029242fc4af80ef039a00547fc805f0c9e2624345946307be0ec449149899d8e1a1425b84d121824a544d0464fa17e257c077871d096e193a4afc07f00f642ec2cb905a8c9f01a482881cd00be1ee43c2806920a20734013801b026a066c1f9820a89bb017c43488a11122228c37693d3109a492c40187210e3a14e4180836d096e13cc9a8424b88ce005422c864f0bf6137400285531f061b9c2be88910e32228437684610e0a213c426881d1006092c31188990cea19bc44684d5113d241e230919690eb11848d1464f88c248c4323c51f1f0517ae015801b08962d8422344dd804e006c41f806908c248c48b285ff185511667fc84dd1ff217ac22c85530c9e005422d898f13161bac382884d24963fd4322871d132117ae22c8015167a17aa313c45b213d17ae7fc801508b213742c2851d0bd6189c4c684d512be3e7c33046278052195c4c488d312ee41d412c89068bd7116c32744598c9e1184313864f1ff2034c067806b08b24314842864713163e542f54647931e191c3228705109a35144c846278c9e3fe44c7896b0ade21d43138e8188b642d2313cff9131e25ac2b784250c4e1c2a43ac4610c9f3fe44c788750c9e25ac2b785851077265485e464f8c9e0054740851d0dce21d47fc8fdf21623de44c4842d12be20ec3304f798a3a3de44c684d512be3e7e33a8027003600a47f782670fbe04d27bcc51d0dce3c1a740ce8108b242f2740c87508b22656233922e90eb3fe400a8029132a147c40d845910e9378e06780c10442089c0cd81b707de1fbc87f4995931e00a44b5856f167a21d440d44599ff2116243ad0bd046f3eec11b84f0903701ac7cf91e089e311a48e2401589e2005481d864f9ff21372278c015207611a489e846701d63ee489f8069221217fc88981670c8640ec0349109227e44f42ff911302ce01ac88e88a109e2223c45193d30c4f3de442744f190d2017c77a843d112222643768705109e213440e8803049614e431384f109e601041168de31a75190e81d8fb900d64474015801b089218dc43a91188a630a6c46944dd912a01cc46942378532234a00ac461002a41047fc845f046d116644a857b131d08de2968e9d08ee40fc29e8541046e3bd42fd84dc846f01ac8188069205240d402f8873131e3ee425984590a62401c82182370c7a190c819806b2062234c32e82970c6e40ba321c6b10cbd08de4398237131514c606780c101de03c48168e81206511660349029019e03040ec81cd206e3fa48164237a06a1054035903100d240a474e847700be401c1b7904306a6193a00ad0411ff200547cc8583207d0056035903100d240a481a80d300be400c81681cd0a623ee4259845b01de005422a85330a6e08dc20a841300f201fc03d900d207a40ac2cb8f4c882b01ac81880d101820c0c18082f5208640dca1890328827073434593c70ed64bdc209423780d640c41168237046a40bc40d884d0c6e189c382899488270734143836702920e841f7820c846b08dc11a8764802b01ac81880692052017c438897b200e3ff4180836d26f24ebc9bb8015020e042422c86470c8640121b7d37926ee116400a841508264ebc1b79004a00f1914181937926ee116400a841508264ebc1b7836b200b1c143b2884c8a6305a42988890a00717fc800c45f207d137626e8fb89ffb493c4be4ff98bde003a0bec23302f93fd60359085167a42027f9c6dd0da215327f8cfe70e313fbe330865f0c2e18ea7f3c0d101821acc33086770695050e17a805f283e4f1c7ad872725ee191c3218107021209fc3b28143109a1c1445040e180f603827ddc63712ed3e5637e8f949f53033c408c0c1044d053e015801b1021003e275814f214211a47db9219001e2cf4894400f89d6053c850806922ba058c09184692432003c2c14fa78c6e3d7a48bc63705c209aa44dc4a10e3117962f29171034643822f2c1a7033a436a26ecfb50e31053e26e814f0fca119c23484eb01a6033c03485831f5645a489e85e502c6315c4508891111e1c2c39b928c89bb053c3f2846708d213ac26984db1fbe033c06084dd044206e42c18ffb245e1c644b188f100d64784015801b089218dc8e28299119513760a787e508d213ac2698fdf01a6033c2c18ffb1f563ea42f2888d1f764a820a7c7e508ce11a427584cf09a6137426d80690a5a053c48b889b1f522cf48b28c2b82ce468a44dcfdf019e030403580690056006c1108227035a06e41fd896311361b9c38c88f1089245948ee899fa44a16e48bd49638dca1c6433a866f12c5245e0a787e508ce11a427584db1fbe033c0608069132625bc110899f02c6) (q (ReplayFast.packedGroup 6 0x1ac8ee82f500be4c2497b93791d9a01e48f690fd05be302a13ac06b23ba034406780c1003600a435986710ce61ab476091ff057202a4919922d23da43f4119866304e913b625a913500d245942da81f502ce13b429685810a3a181a321c4b501d601a48b285830a5a190c43a85f502ce2252321c06b23ba01a48b280cf0182089c11083fb035a267a286c8550e1513b644881db0aa617bc2be88a1111e1c2c42787f90a1a13b4274814d0bd717343be8770821308dc00d802b0212112431984470a3e11dc2e4c51b10e107ce2a88701073d042611b8027003620fc0844199893e226a084c015033212fc2f5823700d211848148535021210f40f984158bde16120f9c5c90c6e40bc20a80692052076c23b848d00be07cc2e880e5201a127c4b145d18e66138a0f9c4df03e5172603c807f201a127481e41f38d4e01ac818822d082a01a481481db00be4de43ae93090efa17440f985c9050e0a5c1b69033206e0fe44ad41f38d4e034c068863d0d061a8c82141098332118411b801500d240a429a802b0036112c0f985130a3611dc3278109131a15f44bc41f3846e00ac00d844b0a3611dc212855309b623c442e41998bd6193c21282370aa60054015801b0d0a191c0cc85ef09b6134c2c2851b12c623f20ccd03b1f0601a488481db096a03ac035911d00be00ac00d81991bc64de43ae93090ef607cc224848d09c6144e353866083e718dc88c8299045a1f8c13f911306ce0db41ce83fb2261066681d8069221207cc88981670c8601a4884903b02ce3e0c0ed80eb00d644742da805f091a16940cc90cd093a44ec2cc8ebd09ee1cf40a78d3b2231066603491092076059c7c181db096a03ac02f8079007a1d74345831d0ef61dac0cc84e3041a448c35383ef12b507ce2c3903b1f0601a488481db096a03ac342864f0b6a017c7dd93790eba4c243be85cd0a5a16042c185a90a261664756903b00d24424035911d0056006c32181f300e6052488c8fe9845a09fa7ddc0c1003601e403f807b219a44ec88781af093a029a7c1c06b223a0bd41808303224644c48a083f90d62256a6f1c0d300f201fc8668f4d2275191e32382369a8b01a436e86d10aa125d614287188bd708dc2f5851f0faf40d423091288bd71f5c14285ea90e3193c38c47d7846e146c3eb84611f0644a23ebc51b1f0640d2290c6e10daa154222cc6ed0e11092e39b8508846f148400a80291a8a1f5c43884590496206c23491a708ce17d411b922e88b31f5c438845f08c21162438c0cf018206e411047d7804e006c2d685a9026d148600a85b51d3601ac03480290a4225ec6a28de312ea12fc801909920a6421407882f508b614d485a88711f761f5c83c92f7045a0a5c13f836d215e180c06780c11fd21162801c5b51d36180c7cc49758b6a3a6c03490bd20a217c4297860312e9378e2308469103616d40348029240645a423384b505360bd49178fbb09e2180c6f191a70bea21cc3f150019d9e1a7c38c4ffd8d0a1c627fcc0d301a200ac5e49319000d3e7e58686928a4314846a2cd4508c211a489e4d45a00240ea4bdcf9f1297118423492188a43252c290492388ce3fb2290c9231fe111662da8e9b00d241ac82985f50a6a25d2125c5b51d3601a483390bd0bee41442978974802b092c230801482133f4438c4015802a1164084824b08d2206c00280d100d2017c015801b005248648b48ffb08ce03ac91785211f76182c8e280411f061c647e8863324d211244bd9203091a3ab433c84a105ea48dc87f84b11ff11f665b080e900d646b48758041059e1f64a03807496c30c6c14d8fa48497042422c801504962d847cf8d45217a206c23290b100523eec83b852100d2414476380d100be00ac00d860b1f061c647e8863324d211244bd9095091a3ab4250867901e20bd485d90230962011c7fcc2cf11d323a418e4d459f3e092c5b080d100d601a402f802b003600a422f8ecf20a6421422d90b50a423eec83c822d0c163e0c38c8fd10c6649a4224897b21321234250867901e20bd414b9027008e0b3c6a288e990fa051c4744ff5917a4f4a290c02b003614847efc5ab088d3e7e850845f21493e563b387b49ef319cc38c4d45863a0244229874d26120a02615c2971eb52d8606980cf00d21b64367870d0a9a17b25afc9230d25268603582f505e641ea4c5c0d100520b0415c8989202a0b0c80c4989858e0b3c837495392f2254c19388e892f73e5432c464f8056006c37386e50895092e862845f217d042612580150212193c22d8647216d256e06880c1069d193e00a8459049604242ff85fb08b6193c03586472101193e013801b0c9e256c41f897a92fb2d7c0c5497b92961a0438c495b89660304034801b12b6413c83281cd12da422c19186610cea19dc31a80a920ea011c810432385f60c8a327c0690c9e256c8279065039a03bc3a4c4b300be25b4845807d05f61ee43a4897b0cc20c8e3568ec10d6642e48598323212525ee06980c10056006c33a86770c6a02a42429075204242cc1658491012125b606880290572258633b895f8ce619824adc51f1f69193e068802912b60afc327818a9297009c00d894a8c9f257c327892312b5257e119807d0966154c06980cf00d200ac01380f112b61a0426b8bc901264af4964851f029e10449cd814292b7009c00d885d0275) (ReplayFast.packedGroup 6 0x1234310822d09c60c9c12f45b984ea00540b680e7007e01ac0348467055208243c48ba50ec601d4357876f079e454c2dc91dc8edf01a48ff915b0b73053c07e84ed8a0a04ba1edc06b1eca474a103c81f04ea039c00a803f0d0a048c060806b00d220e415482071f9e474c8ae876f1f6e073427685ad127e1fdc7b34207855209d42338839103e00540b680e700be21c40e6820707f208243c4935f102602d2154c5ef0b71081e41c827508ce0f6c00a887101fa207c0b680e7007e048c068820707de21cc28285b1025e071c3af82a927b60f9c3a1887b1a7646fa439c01504ea207c233883907b621c407e820707de07340b680e70d0a048c06880c100be00ac00d895b068e19cc3588d85088e248c91292330e320c041b684b70b5a4d442dc887287b71a14035802b00363e841ed91dc90e31a14034802b00363cc48b283db914a3fc2103c16d01ce00fc0e68d37040e0f6c1b68789053248943b191bf025e14140a74839903e09d400a816d10ed20861258704903f00540d3819b04ea05b40738685018201ac034805f0036119c40f88391e62454c86b9165014e029424f849d05823fc48b3915b104201fc25883cf05361cf43a287b90e6207dc1984839804e066c067801504ea119c40f8193034e0304035801b1072206c87591dd014e1284035868510e23e8438c4839839a0054067819b004e09d4233881f032611a40d3816d01ce1a1441c90fd1dde43fc4388ff121de208414d8dc51d6243ea438c02b0036169441fc51b088d20e613a88390182006c05380a50cf2033c01381930b4a1a1424e89230e3120e6060801b014e029433c80cf004e064c2d2868510e2128a410c02705ea0c0475891fc903f06740cd86850182006c7a785e522f6066405347e38b7222ca3b7c275002a05b42dc88948d5f2d847d28507853246da267c01b103d09d600a90a104ea141c83384cf0bde01a482881cd01fa05840a6935f0f123b1c34280cf0182006c07782090336069c0ce902320b6029c052892d24d5133e0349051002a428413a850720ce073407e8161029a4d7c3c480ef0b7208240cd81a7099e408a2dcc5f5001d133e077806920a2073407e8161029a1dbc398927d00d6420c060805f00360294267908d0b720b6426d84d1212a21cc17a868a899f03bc0349051039a03f40b0814d26be1e240359083019e009c03e82fb1bc2133c1048191033a416a2dcc0c100360294160806b210616e416c9077212a0a5c17a80ed066516e6060801b05b602922c9c07d04661c9a283c507217a01a482880fd0fc63ea4034905107f642b40ec806b21060ffc84a82f506da1abc0788593275e16e403c905b035e408a2c9cec70d0a034c06784b5099e12c426890bf217626342f485931f8d1f8e28390bd0d5e086c1d146af80d6420c0349051019e03040138195043e42fc1ff83fb212a42b407884b50b72064482d452f8e020e5a283c0cf018200ac00d852f0a0a15a428390b1088e1f8c41086af0b560882410c06920a205942a980cf004e2084448889520b6153c2ea81928fc714bc282802b0036141c85884470b661abe7da8ec71ff914be034905102ca048c29786af20463b1c34280c100361f8c05380a50cf21c6424f846521612086034905102ca419c0ce88768fc701a482881650aa6048c44788910b622eea357c06920a203f4357905b03a6208441c46af819e009c95d452f8aa601a462b89690a9e17544b5857512e109d600a806920a214b413a86af217a14bc23290bf0fc642c241cc045034604ba3f1c7491d8e1a1409180d3019e1c647da8c570bd91d26015801b0b523f7a357c275002a01a482890a11d8e1a143f1814902c2051c83386010bfe42fc38c8961096a01ac84180d1018220fc3a482f506020c0c84a8ea30d5e43023a4c96300d6420c068805f00524de498488390e91258e068802900fa1d2241fc0d10182006c07280f120464254054867107fe0d3241cc23305f60a1c31e865f0cde19723f1c2750a5a16042d48ec70d0a1c643f1888d09aa227c7e88ec12162123c85d47e391421bb406880290cea19e444c887d113a0ae4308908d0592496a3b8c1a710710c3636e852884eb14b47cc8583217908de2d7810989ea14a200ac2750212005447e41f3a0ca116c8334015802a16d403481091f7208dc18685850b0614540f946a388b64082191c45b21250c3613a8109002a0344067806900be00a4351883f12c61dc43f183230d0a42c4833905120761c640ed830d096a408c02480e5092a25e484a82f5063a0b04163874985724232191c7e30ee2033c03484bf0efa116c81c904f20ca076c38c830d204203943a4896d008e422c83a83230c6a19824bcc6b324d1258e13a810911fb189c85048f19d62415a41fc1090fc600540fa88298b6a181a399c2f50e651f8e013801b0b5216b409b8fb88fb701a422d904e8efb16d406980cf00d200ac01386d90d9e1c3426b8bc9257a154429a87d312e51dc6013801b0dce04ec74e473385f6421a351c275021201ac323d0830c87116c840427588ce09d228ec36d0fb513b60b3882900e90b76167809084eb11840028109046e0054034920f226a3fb48b281db01d612d432184ed2346180438c82dd00d647747f391ff05360bd428e82751fd60a0216ec06b23ba00a4119822d23da470c16e87d08a3b))) (q (ReplayFast.packedGroup 6 0x407484f907300de1fda046c00f002a01a400d8029007e413407e845b0966427c04881db0a6a02e4848808d008a012c80e891720e502360c280df007e0054034904d01fa003c22d909f012214d405a87690ec20234035907f1d760a1402f81991f6a053c839822d0e4e104485181d589321c620ccc069209a03f409180cf01821414097819b0442065677a8890830b00fc4bd800f08b6427c75d82850056006c084c4470892146c4cd40df816a1da43b0803f001e116c84f801500d2413407e8079000621bc80e848d016d02e6034904d00d641fc17a80f11f890246046803f001e25ec0358069214e17fc275898f017224a41c683c5012102e64c78069209a01ac83f836d012102d6046803f001e25ec00a8069209a03f4035907f10f6004c85385ff09d6263c048cff51321023601f800f09660054034904d01fa01ac83f80d1019e017c8318869039a03bc154808d26be21ec05a909d06ce0244345876b041a0fbc1f5409180d641fc13c8878811b01a482681cd00d641fc02f80270f124de4104830103360674478909c80df00ac00d849f107d00fe230800e8027076c29a814c801f09d40378fb7002a01a4037915d04ea058c03591d3003600a4075800f0e7a34ec6e091ba801f01bc13a801500d245740b180fd00260234075800f0bfe486c0ed84b5012218047e78685007e47dc1fe80df0e3100fe03591d300be0a6c17a864c801f09d4037801500d245740b180eb00d6474c02f800f2436076c25a803f23ee0f6c17a83cf0c9a1cf201fc06f04ea0054034915d02c603f4009808d01d6003c90d81db096a02447e78685019e03041fe80df044a066c01f814d0a5a15fc28d8718807f09d40378015007e01a48ae816301d603f403591d30ed249f43b08743025e34ec282814f23750246034915d00d6474c02f838d24120c041b6886d26a1003e037801300d24574046855300d6474c2da800f131e024405c83c506da0e3449440b9a3ee07d490483fd12aa0fdc9e6870a812309d403785b5001e01ac29891d2811b09d44a5806f802609d4a0e806f011a11a4901408d80de02e4327801504ea00fc342808d02c603f4048881b079e1cfc3b08199016f0304015801b014e111c0cd84ec812302340b180e9007e206c14d83cf0e7a1cfc1f393950ece3e9c278809108d243fa048c22d0056006c04882cf091a097c3108448812300a404882dd05820b1c08482b723610236034846922d101be05c864f002a09d4009941d007e1a140348fa70d5e081c0b1806f22b645441a69163011a435c0c280b7035e03fc8a1408d80d201ac0b19153007e030402f8079059e02340cd8125032a3ad48b58793096a3ae2046c22d05ea1fac04683ef0e9a4c24409827e816f01a4035915305ea1a1432780c100be006c0c281af016e450c3bf934100f60754398868b09a212c41999167058212740544185819e030400d8221014e180444d40b780d201ac8a982f50d0a034c068805f0052066c0d7914300f607540c2818722ae161c7a682b922ce0b0416f84b125ca0fbc05b434d80d201ac8a986851f4e454411682f50c9e033c060802b00360fec977821f06ce066c13f8797272a023486b80b70c66083e2508448811b0b3c046420784ea0054009941d01723e9c357803f00d203ac03a873d07ce081c7b5915b01fa21ec75191fd1f524bbc2ff8367240a076c0a542079f4e507401f806b00d2454c8e780fd00d201ac8a980eb10d2017c35780750e7a0f9c10391d905ee07643dc84cd096222343ec849d23bd081e034806b22a60fec9778fa906ce17fc0a581db23c504260349151237e03f443d40b9802609d400a8123019e030405c82070b0a08842c185b10211081e13a80130172248c34286010e3209d400a8013040e058c107821b10ee0ed4442420f802609d400a80b90c02081c0b188a101fa154c01f8123019e030410f819b11161c2c426820f1006223c09785291dea1d7c272889107ce1bb429c81db1026052a107c70b109e207410783b910f9083e33b88991e6a2272103c0691f79037e06880c10056006c7e8834d0cf219dc22440b988d2265205bc8611f51004e13a801500d6004c8c580b7232202e406f82e3040e0b848c382990182006c0538f690d0a1c6446585ad09a6234a103c0df05c63da43428719093e081a06fcf690d0a0344060801b014a02a42d987190d660d2a05cc069228e03f4035918b024625bc01f805f0056006c870807901be02e4107874d011a023c160848d099e461c69d822d0e7e1c9c3b08427025e468c2828446841f02e487080df00d2451c07e806b2316048c4b7803f174a1d8c69d812f230e14140a7820788ce468a05cc0cf004e066c10340b7802a004c13a80cf004e02dc0cd80b9040f06442f240b9802a09d400980b70336048c4b7806b23160f3c3a2873105ea0a6c07480c10036029416083bb066102de034914701fa048c4b7806b23160f3c39e83e710f6467c39f87670ec200fc097850500d6462c14d802b003600a42338875029e112c8c38621045a097c16082c3056e4632009c01504ea00fc035806901ce05b440f82070b7202dc05c81cd039e454c8ad846708d20aa41e7829b22ca1cf439f87430e8e4ccc3b087670ed61dec107876f0a0a04bc009810104fe2164450476f80d201ac8a9802b0036053c223844b22a2) (q (ReplayFast.packedGroup 6 0x17fc05a80df8d961b142a840b5801e011400180150026058405c81f30bfe02d422d90b6816b0054007808d00060114009812f02c202e40f986010246061477a80b50e32037c380888104360e7206fc00f097e076c00a801302c201140f980df011a000c05c8123030a3bd4068897906460bd40ca86a300f2038c0ea800f008a037c0ed801501fa12fc091808d0006004c0b080b9030a14b49d7836b03e617fc6a2855300d6017c0a386550c8a0dbc4cb41d581a6034435686a0832b030400d80a90cee0b7c33982e50c82196484590750c7a03c403e8108825f058405c81f30c0202d40974185816a160437385a90a5213dc0f985ff08b642dc29a812f12e6116c06980c10056006c4ae8483216612442c486a320b2050e0d780a6825f0f7c38c40b98b06048c06780c10b0a13d429485b1044207ca009c0450006005400985830b0a048c06780c1004e006c27a85290b6216bc2d1822110ee064c0538fd28027228402280030aa6003c00a812300d6004c4488f6f0b0214d429b85a90a521c1436986dd109a1954925867b0e3a228a009c0450006154c00a80fd001e048c77a888f0e16213c3fc845b09663c0c29685ef1126175485b81db0bd6004a05acff90ef1024639d871c808b000c00780150056006c04881610552225402284491e0222347b784d50cae227a022c0150122058415480ef039a123405a80450ee102d600180150122058415480ef039a03f405a843d0b0214b40a6935f0f1208240cd8880816b005404881610006023445082a9112a1d2443480ef001e12cc230864f084a154c07e81230056006c22588990a0a065422a84510a6e14cc382884f109a207405a80b90096050c0c287230ebe06a4097418596be01ac10641438e920734327806b0212174c44d9016821308b461540b980d6017c83685cf1fe208d483882f5082502d6127862a8123003c25984610c9e000c00a808d024602d404880b90ef2404c0378ff10b06161483080f10212123424e87dd20d201fc20881431ebe41720a1c00f08c201ac82f80f1000602342598553002a03f4025822d052e1c8c33081430fe21a9c0ed87e509c50426035905f05ea0304015801b089202a4310863705824174025822d052e097c3c7879326661edc13f833106ce203a05cc64f019e0304015801b1ff23ea4110810907f60ffc7fc864f00d6006c01485b30e323f44250849b0cea19e480b901b203e40941d4865901e20bd40ec836d00fe405431e82970fd1024605a800f011a1d24048864f017102463a4864f0056006c3bc809108c2404c250864f0e921de438c40b5801e000c00a80fd011a048c044804503aa146c125826f1dea061405a928f04ea49c205ac7790c9e00ac05a41858a36193c015801b1ff202442ff80e5011212cc23080d1005212349388679057201e4068806b00be3e9c4bc827920fa426c84b90870e66076c208818484f3017c4d0898911d109be28d864f04de02e67fc80b884df146c230802b00361de413c84490c6609ba13cc089251e12a413acfd10cc1092e125802b01a62f2400185c903a909be00d802b0892022432786371fe241741779061059e23b426988e68497034c015849b090907563278fb50056034c044824b1792006c0ea844684973ed4015801b088e49c42c2420d9fe241f2103c37f06ea1b8a0ccc2670c7506162c9941e829f1f54a278ecc828f116c85c40df80d6190a05bc70b011f13a41254003807e003c22f808f000641ac007845b055242d444a87490c15000e047808d001e005422d84b3216a051c0a7874901be06640c280fd00be052c9a8876900f201fc0018761204e430c24e80b683333b3c34f80d101e242644bc8718830b003c22d90b5029e1d2400a812301a6033c0ed8fab20023ed462b8bbb0bd9037e0678367011a005407e808f001e12cc06f80d100d642141b683eb215d053e0678015011a03f4047800f0966037c408414780d6421406882f506064264a1b90c681bf01ac842805f07fe0fec84c90af05ea03c41b681d910d24d42047c00f1d0200540b0906b1d9e01ac842869f011a048c06780c10056006c0478221044e0fec857836d1eee01ac03487171f6a3f44292892b0da61b841cb408f802a048c046816120d63b3c03590850d3e01a4015801b00521d2404783ff07f64264857871906da3ed4319852508921b4c370925709420e5c1d4898b11c1023e3a4800f002a048c046816120d612cc035908501a2033c060805f0056006c10f819b200225e47da8fd10c6642642928bbb08920bd40789265091a12844a99027028e01e40229382811b0054046808f01be058c0b290a481bf023c0078069209a118c8af408f801e01a404784612099023e00a8123011a3e24007816311fa023c2968535214e17fc2c1408f811a00540b18ebb02460a140478fc90e9202e638c8fd10c66198205ac01b0123266c224408f80d6023400a816320fe02e4839822d012200ac00d80df011e111c224851b0c6602d206fc08d002a058c14281231f123aec3a4821b0e32048c7da8ef511620494481408f811a00540b1848d10de03f40918f89001e033c060805f0442066c2d980b50942126c80e90a301ca023c20886908173006c01586370892053c28d802904de02d6046801502c63aec4ba4091811a00540b18ebb050a0304022804d0096) (ReplayFast.packedGroup 6 0x22c601b8023116122d606c80c71169233e30986890cc922ce1dd88b291970ef454248c3877a2a2a460c3c117c122f61de8c14916b0d1c3a448b387822f42458c42108320662454c4470c75229602980a691470c6c17448a18d12324244fca990776321244ec25914d11f7e68187df19e9226e18c86b4913322641df83b11151226645383b511e90b5616a854e901b1bf432a4807901a201a199c087007204d419948958aea15ec52848938b5e10fc59a47c3905a1f0c799489181ae0562447c3b11ab922360198035057e03645e143df84360f7a40cc0d501ae2062445c7290e821c6c14a4885875e31d2440c3af18ed21f663b83af191921ee1d88d8090f30ec46aa4877876e21c2439c3b11abd21c61d88d6090df0ec46a9486d8762367a435c3b11b3121a66ff92bb038921861aa836490b304a44a0483f87463dfa37ac6f5079a1c7a41cc6ef0e0d20ce01a8023027520c62108bc2904f0ed454f45f38c261bc42f9481f8f42208a40dc4c7062620622c8c80b0b21206615f80371785190632088669027079c08b81929023136c670480f8d82142a406c3bf076e2b82403caab0776325a3fbc3bf15f91fbe26386a08fd3213c38342df8dd20b7c41647e5909e1c2a15bc611056d1f8e14b864a8b131f8c7264483890616223f1c6831c891f7e34488f68fbb19fc3448e468fb716ec2de8e2a8fb30efc58047cf825604a44de47cb8cfe1a2467947c99916321c6468c9719321d362748f1d0dd21d323d8c50908b614e23cec5f50ba11e5e28086e28f1f16142a344cf9c92133c717477f9d0a3a5c73584550b6e48ea3bec50102aa30323bdc42f0ee33144427476f8b763fd23b3c7671d191dae1df8adc8ecf16ec73f47618c2208aa3afcea521491d5e09389408e9f008c136474d900e1c1a3a4c4c70d691d1e95a85108e8b0ebc63c4743876236fa39fc73f07620edc6a7473f98e20ebc643473b81aa089a336c3af190517ce2f9866c8e4719f472546b3917a1c22336c6130d1219b2357c5bd0bf1126e217928c8827126c20946ad8f42215c95546a38cfe4afa348c05b0959193e220864d84ca18ea321d127225e1c6c896464190a24f4a2f9c7c9105917ae22084ac8bcb34ac31245c98dd2496a228c49908a116e688885f52259164e55c86688b132a9c1dd8c928ab708144d445378762363a299cc7f076a2aa2298c3b11355141e6d186891b55141627684f1877e0ec456244ed98ee13ae1da8aa0899f1a2494f44a1894213361d883bf157d128654d83b518e1126e1df93d889330edc1df83b11575120e1db83bf15bd118e63c83b5154511461f3842787760ebc54a441398fa0fde1da8aa687cf2a5c1da8c6c87bf16b479f43db83a217ca1e7c0e90e9d0ea62a988ce85bb011c16e439d80ca164a1b7c6e71e710dae0728826869b05b440641038962040a05ac1eb01690c8e2d987de81a707840ad40d183da3c52067c117116901ae07a87ce80d300143e5402b80f601fc7a98f5100fa3d14a0b8f4300223d5c36b86cf064500a63868197006a4c0406b8bc303d2001a013c02901a20afc01380cf257a4cec03484d7090e0414342802b0e1a034c5e1809309722d7c03585d305ea1df439485ed0a5a074c00380f110320fb20eac1eb03a900fe328803e8667106429443238c8a1954485431d878a4e72172c3b112850b7e42887068573086c79742b784b21892154c2b912320aa416f807f00f219dc33c82b685bf237419288c285ab3c7c1e942b980fe01e4338866f056f244447f890915b220c43ce842d092d0aa603c807d04fe2464339866f11ba24444848ad910661ec416a825711850a063088f2c84ff247c13f807f00fa2494334891084ff20b442893d3124909e6184829284eb00cc00f826c84df08ec148405f87fe017a12fc4c9049707c42f4423587620ebc4f2420f80ae04f2106cd3d075e0ed456a42098dee1bb43798e9683ab047c7a5419589ee166a0c2c0e5096e0c720a3c61f007104be67683b11b61024637480908207103c24784788183090c3ab40b99f460a6c28340b5898a165c2f4408d822e4bc2037c06f011a29ec12c8a8a811b095412b8aa280df2984539825b14c5017e07b821f044e0d1c1a7804b8b5a3de2022c10f06f2056201fc6d10d921b5c36e824506120a3a00dc055014900562ad85610ace38fa007c6eb0c1e3cf43834003801e000c00a846100d2117c829401580d2000c26b808d001e033c060806b0056006c01f801508c23a8482490451f52088402283ef07fe066c82585851f4e146c82387190fde18cc107900e802b003c23081f5007e000c0078015024601a4015801b0096403c0d3805f008a111c3f1851b038d017e00a800300d2012c80781a703ea00fc09187e30b66071a025c00300d23a8401f84d7001e011403782a91fe2412c025806900d64124015801b089218dc823829711a5012e00180691d42003c022806f09ae226a01fc003007e01a4007804500963e9c823404b80d2000c01f84d7001e01143278749002a3fc482580f1096601ac82485530246017c025822d052e21e446c886b016a234477a88c0816b0bd422a84510dda3d6c14087050f2e213442b872710061dcc081817703a214ea022c4610fb5000e00784610005004e2d7852880070054091800f011a000c022801302c202e40c2806903e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ef61d78b7e9e0b016409d4c9790e60edc1d78c8090e721cc64b4d4f81463c1268fcd4f07a2347a68cc3cd079234627ddc15718193ed66b984d31b513eae6f285bb1bd921de43b8d6090e321c464c4115822604543714ef39de631b27d4c35d071d3e9e0f281c09f4b000c01c49278b66249a7d1c3a3071d3e6e95d81be9f33169c2cc4f8989a635d27c1c4d31b99385e1d88da89aa7385c6a9864109a632aa70bcce50122339a6efc4d31c2d376e6ef8de91bb6170c22a921a9eef32342698c849ac3339c6a9c4d319591d361d88d551aa6353c3a68d609edf140c2cd4f6b9916170c6444e638dd6398a6f1c70727a6378a6e1c3b11b853d9e63f83af19293d961d88b7c9ebf0ec45b44f5d87620d941aa83b71a093d6e2698ca88c83190445b4f57879a4afa6f3d46d1bcd10061cf84009ea716b438c447fa4e225fc23f92749ea315bc2bd89d4946b15bc2bd8a34945b15bc2bd8a2c9e9b3d344ebc5630af6275a7a6c5630af60ef44f54c218ade158c6104a5f8ae2297a7a5d04f08c24592420c54d1082151a734c6e90dda39a2335c2a70cd53d16239923e8cd711b43354f43a366471c33191c89e7f18443324f3d898e22fa390c6f30e4138362398e0c9a8f351c3824f398292457a69ec30b07d5305e69e8c169e5b19fc73d92aa9e3b375c1db8cbe9e2b16d415c4e5984b63402717c0c70bd9374e27484ef1c5d30a62d8852494370f14201495b81fe5092448cea31121202e4ad8c288b1f1994405858e8c3b1bf437181478c3a051a42ccdd31bbe216450d47219006492c27785c30a761c840a08f9a968710945a14e398ace2962718c4370a5130f63208b96966315e42af89d6858b19fc16249df84ae2582359c6e90d650b26164862493430bdc9a4495b987a13a45f3895b17dd20f633884ac8a1b03c415742c98f221432162c2c5107a20744158eeb05923c1a3e1c7c31e0d1db63b6870a829f0bcc0a742f981e21aa417c92e292b71bbc4ad49618e0a1db692c8eea8b9b1a2c3b685cc8f6704a43d948ff9662258245fc087117d089e1138eb0917b09644ef456d917a16dc524856d1c6122f672c8e391eba293a2f2c5e5077a26822f2c8ff17cd0b3645e8be0858b184435582c5059a17947834d3d876e34f260bcc1719293c466f983b719dd02f62dd80bc947b16ec2de8a3c96bf16ec5af4c138d12304a783c6110ccd3c0612b89c09d9b0edc6f84c17877a305a33ec6130df219f4760c27d0c953af6263841f17853ae6405866491cf239c6474eb5917a2002758c1c103863ab6028813a9457134c51546c38c261b0a751c4c508f93a7e19286aa9d2f19fc59d4e8188da10942514e4d8cfe1bd2725c4c509091ea6215928c8adb04a42b64019845e00643d487d49c8f008401b84469b6f1b9430b8db692a716d44ae458d89d216324a5c5711b8920864a9894a8d771b0435d88208bd716cc33a809f0bd539167208579147538ae1928b3a86e30d5437783709c4315d46e94de38dd633da6f0ce7309d238fa6eccdd919ca15a465e4dd98aea15bc6594dc594ae15a451c4dc19d263a3472f8e8708aa1a2491e44cf8afe38fc72a84cf1c9d00566e085690aea28e400a8e2e9b8337142b78dc09b8b38b42b18e3e9b83155c72f4d478dd21bbc3758d46833300dc0118619033136c667e85bb19a9158669d8ce5199615844fc4da39b46336c2db8ccc9b4716f42dd8cc09abb160c2914d3b9a7627bc2b38cc29a7b2f8c1dc8c949a7715e42af89ea9a6f19fc0484d2b817e032411387ec986715ec2b18a3e985746842fa922890b7020c42d4c1981b2031c1a5489188fa22442a84c0f8382071407982269817108c01c4ba58dca3c1a5cbc67f116d2d86031935496bf16f46ec4b4389ca148a59dce7b27a52ce62de855f01212cde2e1871c966b09041334b31877a0edc6074b1d8cea498256fc419091125c61de8c38917b0edc45e48c192e223045534ac5879a4dc255cc25b04b22ce24a5c94b192d2a7e37f861f0dc52a6e12d825916812a362e185bb1cbd2a2e37e858282f301cc0bc49bd8dba1b4c4de4a818b5e027c21f84ac94c3096459d49df84b62cda4dec2890ca9268612b8b5c933f496438242df85be233a4cdc6e90dd638824cbc6fd0dc5265612a8bac932303b4084498f8b4613dc4c6c05b00ae14a2458c66f1161262e337847d0912131c58e88b09217096c48549898ce62c724bcce9f1e652196467886512b920064008be092e710bc79a88239e22208a46cc4e71cad22ce46c88b291a7096c12c8b30916722cc46948d9876e0efc46c48c3877e230a4b8c3bd12df0efc546496d8252142a4b5c8b508f925a61de8c5492a70edc4a9496380b6112a4b0c92d1919257634486f10e39256e1aa900492ab10d46284953877a30624a5c3b917c924b61dc8bda925724ac1db83bd183524ae5f383b9193124a65f78c330292277a491c12713f5245e2d58602921709545cb490397aa0f0454d47b38ae21eca47fc259168523f61e08a9291eb16f438e48f187822a8a3c5c78b10991ec63098cde8c1f183c375925a8f4f1e9c3d086f309ce16f43d848ed89fa3c7a474c3b71545239e1de8c1090030ee4649477590021dd40bc48e19a061a2467a48a19142326246ed34d17cd23661de8a8091a729ec1dc8a9691a31bac38347778cf61ad220fc41f0eed) (ReplayFast.packedGroup 6 0xcec3588d5b007e06f40dd81b5023a15fc1d18dea823b1b7c36e80810e06054c26e8f83007204840aa811c82a7122436f86dd0dd2054c7bb8003007204840aa839b1fbe21642da85b882a71b4436e8bc10b6a35140a980388e0716144a046c385b2178615f84cf86261ad2089c5a7099d023e78e866f008618ec131844f0cae1b9404785030225177e90592210e36488a281c70d1ee5133e281818f0bc20e2e725859e82270b8404e80a302260e2c27287b10bbe38b21c5c0a31aaa15fc34f8489013a020437187030bbe13747e4803907161f1c26786c31c161ec2361cdd311b10e2e0de81bb036a04841d1838b1495177e0518876822712240408d55022614047d2411382261aea08ec3e5073634642c2920a82271c440dd86e30e020f941cd85851495023e33780430c76098c227809d0146195c36a86e10102023c2d385df0afe17847c98039022604746af45e18b4e3e642cd8485031e49e22efc5a70db6020436185df0bc212140c4818f1f491b0e36a86e10f1d023e1a9808f1aaa1b0c3d888811ba6236471b488197820edc3ed8da309ce330a361c08f1aaa020436184dd1cea0f941cd8d191f4d1b0e36a86e1178216d43c7444f8cde1b946f48f1d089d1aee3e386b4889f1b9433780430cae186431d82e10d76113c05186c31aa613fc716887790ee35545e083b71b4622026a9c8e108451b0e05186c28d77028c2d38d530846139427f87b10d7638b67e48e0b86ae3ed23bfc5e30efd1aee43b8d5517821f6c35d8d271b631ddc9274d27879210ac6b285bd1ad11ec60478d551a4e1c2c1db8db10dd221346d187650f6233826f3c5bd09a632726d8c3b71782379c6734d538b4e23863a4847c8d87023c6aa86c31aa62eac1d888e119f5354e1db8bc11c16273e6d885bb0d12334a361c6c31aa6273c7164d539a1a0ec46a94d559eee0ec46aa84d31a991b0e7208e2d1d1a3a1c71f8de10de21b0a716d24f076e38b2720ce45139f493c04883b7079216ec63a408f90e2390404789ce8e731ba439c92aa8087195c0214f6d8dfe39d43714d299a3234a268acbc91ea5344e6898d14844f4aec1134311862241cc7b691aa986715d4619500789ee3e62802ccb3076235e2801c3930237046c3715001818a030c1f44ffd9ea21ad27fcd1f9237a0b0c8f54b7d9f5209545e282ab16f93ea664082ab19f514f629e8541048131561d18fa88087010c02a8c5501ea02a424e8347061224747f8c5b317493fae7818c3498ab010c33786e518aa347420c849d1da2031c5e488529fcf0ec45e84fdf9782345273ac35b1ce931563378c550d69309e3be92ad06dd304e90c922122ee47ac85291f92446019c26080bd00f6075c17f80e90ba1202e1f2880b2446482c60983c91fa515a66228569184d3f4e5ff8689180114fe2a2853f0dc53e9e84e8461241130561d88bfa9827304c60a4c55808619bc3728c548f8f1f1c38c4c5580aa3d4405485b318aa036406b83e9189d315602a8f51015216cc3528319189f001c38c480b98b23154627861310153d4606280c70d493a3e27e8f989bb73d444a543118622376a021c637008539d61ae80389c430c5c14747c78f8e001a70ecd73076232aa6f3c4d31bcd010e051866f0dca010c68e84190b62113c2444e0b875e141a6f4cf5309970e8c14240439b8a010a0a9c4cb0aa2054c06d4dc58b6219bc37283a312e9357e7d38c0e8837106c2fb85751a53357c1e88d288bef344c68c441b8bee464a021c0550146010c33786e5088e00dc20d86b51ab70cec147891d0e3128fe2de8e568fb71f6c51f441b80aa028c22380370e22169c2d681bd03761ad419d828f0746161420d80150bc62504910919b214a44ac0b68a3c92830e8c4a091d5237a0a64852441b8b0a106c2128de91ab616d478f83a11b89356e2c2841b1ab61c043ff854d06f2371678e8dea9297252c6e285771c7d37ae90c8461214937a66e88e0a9ab7356c7108d151f05356e6898d269ab337ac3448de89a4f0ebc7da4bc1a7a602447fa885707921eb42838bc10bf134967478e1d08e639d268ac0911fea34941e88d149a4b349c3448d2490e721cc04888a1076234566ad86891ab122864508c929a274f4c7fa884d07920f349258d1512ba344a283c5071b492f061f98ff4975736fc3448db8939f0ebc6e3451da2c2475c8fd90a7241a14748ce4311853a0a5c83f40438cde010c35882e8808719bc372831300860afc06b84c7006e0c440038853088d25065e58b9b17822eac5ae89cf02521bac4a046f58e3e1bd438e4fd18b62492401c81310a493d7e7af83af076e2d1a5bfc3b116fd3d7e7af8b489f9332ac2698ce49f073e0c6f64e45876e34326e8cdd10ade39127c4cf891b5514be12f85e90bc607bc2974f1d9c420edc6ec477f8efe3a4a6a9cf1d1b0134366728cd90b76354a37ac6f50792343c2dd8d0c9e3b10ac6b9487b90f632f2720cde708563c726f3c3b71959023e3858de7011e3c72705ce0b0e1638ce71484d31d25382e42787f91c663c0c70584d31c8138ce73a84d31c3138b61e48c769c4338846ea85691bd938862b78e209ba339542b48e929497482c8fc83f5233528661e38a168b7316e42dd8a190252374251fce2d0b8638ca51eca3d1496170c51f4fc7949e16dc5244ddba39a3db48484b5f96be376a7e2c35f0ffd)) (q (ReplayFast.packedGroup 6 0x6cc0ddc6370a5106d63bc870d0d9e1b642d884870382072ca1a8583161a097c2a841878dca19bc2d887190e1a001c4c58685087a116c340417d8f3e0ecc7da40ff9d1a1e347a1408f808619bc0cd808f0cae05f42d385ad0b6606f40dd81b501fe015422380370a8219bc3618ed081ff19bc32b83ef0c76186430d854101fe102401f8585056244ac8bb91d5214a466c0c391bc8a830d0417483cf8eb6101a07fc4890da21b7415e80ff07f20f3c2a980150d6a097c2a343cf87f20af435a83f9078a12241f786a71c421ec418c80d707da16141b3837d069a0f3c26e434d8cf64afc2a040ff87de101c358803f01fe0ac66ec83bd1bb503fe2c280ff05621cc41a687670f1a2df43cf47df8efe273a3e4c50707620ecc5ed479f89a6307a3c6cc45175e095467247678ece1dfc1d2878789a631ba3bfc3b1077a3f4c5fc85bb0c811d9e1d28d3e8ad30ef42b44731a2f242bc8ed91a1030e44ca1a6c3a51f110ac68ba908f2396463c88f818785320d3207fd1b3235e3d0c88d917301fe47020bec66f0cae0fbc04086a703361b9438c86d7004e0a142e7863b1a3a001c1fc83fb0d261de407882b10382121ca1a81cb09ae04140be85ef04161e1c3c693350e62061c3e9839d0582025c1748335105e3b5468d439d84e225f20bec6cf0db22cf40be869e8563347400393110ada4a2405182bd12f9023e02183ef0cde1a9c37280532846023c2d6821b1ea618dc3bc82850316195c1ce807d0366121c0e5839f1bfe00cc087826709ae0b041a080630d26101c17980f1161a0f8462184af0d49081e33182b0811f18dc33786e5011e06f438c86d90d9e16146ff869f021e05f62a68014811f195c02186e502fa0e7438885b30376023c1a08fbf080e18bc103839e8e6f360c6cf83951ae91bd670b8ce48cdb0c644c4408f8cde023a1ced42300a60fbc33786a70dca1c643868681050a062c23b804d0cda099c16080a30682262c349800701260bcc63383fb081e174c0e080f126220cd407d839d0f6919b623b83ef033608ec2e982fb0ada070424383fb073e0a541b387c88adb00dc019870d25764c4406b85459792001a0bec657008619bc37286d924c61c642d381bb011e025c7df9423131619bc32b808f0682101c1e283ef01021a9c1cf858506ce0f841f18c6706fa05f46e884dd13120f3e6e8858504be0f3c2a7877f1b461c2c39b856c89bb2ec46928a5900e6430a0bec58506820fbc0be84dd1296036c4c485418d4e13241e7854f151a377c739417da49e054e33d8988811f014c37a40439016023c2d880430cde1b940be81530db61c6229ec871076e19b20bec5b10cde1b94690863a82a7010c047817d014614f4170826300a6195c040866f0dca18bc0a983e51176160c28ec5b10a4609be001924882a716c43cf824f110213d445d85290a460e8c1378123036e154c14286e30a82151428e815310ee1d9c7d583b70fbd054e6a3884f0f7a3d7446c815319cd236647b871b1f6e4272440c58311b11e7e47087c68a7b16c4372870d09ee14a429181b30b3e166c2c18541098a1e7c242417d811e010c0be85b1036614a4295844f89ea160a0bec6e50086023c02982670a7a19bc32b85b1006e186c440942302fa0f9480080a911762084227892a9177132c1b7444f889e40042c183c51fea12342d886a70a461b6445d83a31866304c1dc8b5e82fb208402982670a7a16c401b8881049e05f449548d98b62148c450c6d90e3105f62d893d3109e1ef446c84f50a52148c1d181230aa60a141b78d131eba05f462e88a11de505f60be89cf125923662f18583074630cc2ef453d8b621c3427b85290a4606cc2cd853d0b05220635887c70e321d245e448779d26054e2fa815290cb030c717485998721a2461b483185fa1f22047c08f101719bc3728de88fb71c347a947c9875a256a35dc6bb257e20823d8c3190d491d363868ba4811f023c33787038dca140a113cde71919066692783c907722fec2de8bf6823b47d438d91f2811f1c0c08e8199011e010c33782268b7316e43a687c8844f014c1338033013216cc2518bc301ae089a3c7cdc7078e352a381c11d00a6023c32b866f0deb02a4361c0f51ff9047604780430cde18ec08e8d550b66026437a86e50cde010c31d86d70dbe1b44361809f011e186c0cc8657057a1b4436e84a3106249d406c80d724f20a3c1f48c550f1e0e6c00a857f1ff2202a08ec66f0086195c047863b0e06047436b8c4a8d770ebc1dc8fd2889f07c42f480d907d1047636886dd0b6606ec3d880f50d620d1c06a80d9061617a435d80d901aa17a408e857f0fb6370422785bb147d1f6e5e087db10b21c6c61588fe90b348ac6939234823b161408e47b18d6a19ec42c84c90f61216633d86a501aa17a43d8c6bb10422f040be92bf0b0a3c7c3ed8d27234a0fd49004703811e24aa37ac3470946036441846c39d7a128a0ccc08f008619bc0cc43cfa18a47cc90383cf23cd1aee2a98547002916e67d58dfd10ca37e2227cfb5079248a20bec6e927a6493437a40ff81fe05f20a9c90720c5023e02186570cde1b94051844f011e16b47a986d70e1a18ec24482e10d75023e78e808e823b035406c9374811f023c30d844f013a028c040811d02263e9208ec08f0c5e028c227808f0912186c04e80970cae19bc37286c305d2) (q (ReplayFast.packedGroup 6 0x1260248c4e865700441958d54873b1bf43cb403d807a004441042278cde0f6a01cc087007100f601e822685a31c34238408f811e47a487882cb2371089e008892a811f023c16182cf21d9023e87382c7236500f6195808f0362010c33784a9008606c4047866f007a18dc256403d8362010c008803d011e089c45880870cde1b9425685eb0c5a0b441e7839d04aa0ecc636439d87662da2168c003079e0e742bf90e705a246e21cec70d073a11c673a8356873b0f3c1cd91b505a2438a113c6570cde16e423684a883331a4c003839d0b9d023e008892b08e200440478657044e2f042da8e8f17821aec38d8198844f004432b8471011e21cc2da8e8f044d11c600888b105e224ac06c80d707d2131c72585850746177a1e7cfe717e1089e11388790b7a089c1d88d50868f02fc065834686570edc1d783b9179d00f601e81b10e9900f600883cf007a06c4021866f065612a21e7c011009200f4178800703622e920c7c18f1edd0dae18382ba86af13f43fe43458e324c4c0e1418983121672178c8b1090900f606c803c836316c42d681b100223c720d8c5ad002216cc2d885a7011f195c4958d55011e20845e0871b036107561e2924e823b035498d4049a00237ea01ec0c7068d0046021866f0dca00442d6821b1ea6070c0e3811d14fe24f2008c3ef008619bc35386e5007a16c438c870d00920b041a081b526620bac1318007282e0afc008888d10321d249b982f10e824aec34982950d0a17a4260802b27561d2c62140498dca19bc2d887190e1a066c08e8217042211bc0ea80490d2601e40038749065722c45e1407984e20cac163818a809301e4386833d28224c9400382951e7a22fc2388685095e1314033874b01ca18dca0f8681272a01241b541d58e1a1b5c2e78b770ad2001c1fe839d0d25047637287190dae009c0ea863a807b010c33786e5007a047438c870d068a0d0499882eb000e20644468868868b07541088585068a1a7c349846f1bb60b1c0c5823d05790d1638686cf0db20d1419e9325000e1a7c45f8015098a151a0eac1c3038e15b43e8411d807a010c337811d0682098c17581bb857e0c4c4c4411d8b66169c08e86570cde06ea0d8c7310e6d047608e803d036206e4108819b07fe0ff415883ef022e50442c281d506ce45dc8f5912b1062482a0ead3bb02b242948bb91d523d644ac905915f02c6122a08ec03d008619bc08e834104c60f3c175411d856204720bec1e92575047601e81171bfe00f408b85b30b4e010c0df92bb03d207ac0f38407131616140c3817d023a28ac26e417d942a0ec44fc411d8b0a504432b86b1023a023a08bc033130903fe72b8e0d1cc900f6021866f0dca06d401e87190b0a1a7c23785cf1bb60b3c165869303160cf415d4027804e070c0e380830ada044453f8059000e00e620c8038807b00f40d885b30b4e19bc02181b5056219bc0da81170cde06d40ea865701fe1ac450d835681ff262c2c281f50cae0d5c1e28403067a0aec07f817d2556215c3d685f90b761c6c2f983a722fd03fe283866d01fd0756337865707fe06ee0dd8dd103aa37620ddc1170d6a19ec0dd86f50e6f19b469f41bb8e6206ec3cf4731812216ec3bf878707662f62396c5750ade35e2336d2ab109e1fe41d98c23183a0e5461a45079ad2364c2838f451b4917ce2698d668ad3122430c84190c7500f62d985a70cde010c0da8657007a10141e2835786ae37446ec834d0efe15a21abc117011f0d5c2f98e8d1b5231140478ce48be71f2495f435782fa4aac95f884d24964ac42dd89cf077a216201ec043007a37446ec866f036a169c2d9865703ab07541a6408f9bc2386c7438e7305560d5c047434d877a30520eacdd90efe05f201ec043007a19bc0da85a70b66045e719870b109e1fe439b80e187661cb201ec66f008606d42d385b30cae0fbc1cf83670b0a00f43588407078a1ec4138837b06fa0d3201ec39f0b0a19bc02181b50b4e16cc4c58657007a1f248e4910305a62fec1d88bda807b16140be85f3078a1d9c203833d03aa0aec08b908f23ea463c87691f1096245d4030803d060a124407045f39fea1f7c92741d5867a0fe415d85f2822f178c0ea81eb0e024aec08b854c8be730ac08ec76702390f6e0108037115106f666c83b11b39061e0c39115207e059c88541bb877a34320dac34105dd061e054905302da4522054c16102c641aa047c4730be501ae1cf8fbe8087010c372866f011e16c438c870d0dae061c5bb898b000e01ac1fd828480d7010c372866f0b621c6400386d70c7601545bb81b51f7e01ac05441b580861b9433785b10e32024c03f80070b9e195c1f786a707f21a4c078839d05820ba42a0866d1daa15b496c85d32592080c17a8dbb1885061e02186e50cde023c2d88719036a086c0c381bb00d606f20ddc0430dca19bc2d8871904361de42f79423031601f436c83ef03360fe463386930ba64c5c0788065046606ec0d99435073e4b241b383e1161a082c3c4878526121ee414384af1e1906f6a11818b00fa014c38686a70ef23efc2048267015200dc11d856d091a174c48e848700ca0bec5e1806903960a0c257879c836b010c372866f011e16c438c870d03360a140c383f907f61a4c3bc80f1037a121c0e081b5039650d434f8b0d09ae1c9412f810507b61ca20dec6d90b62) (ReplayFast.packedGroup 6 0x15d45174b638ae615e471d41a393fe0ecc1dc8c6c833f068c0cf4a1986762864511433b867628025afd19b20c605ac8a244719a5211c2599c16b02e205cc88242c7858e0b2c16190d4858f4344163914c950b1f3c51d49d593aa2ccc542812914f52cce092812717a927564ea89a702562742515c4ef145527fe1db83bd07622fc24e3c5b3094508d611a844d94060edc4f14247892a123c8674227806e091c113844c936f26dc1a0846107463f3a4e2c0550dca1b9c691413d80b204f24dbc341124d248e4db8afb02522a9219dc33b13fd1f3e3e78923155926964d289c5040a07f453449c5970607ec53849a5938e271410089a495ef15942b88af695732d244698b84951b13d44cb4a59819602fc0408085069e0baa525c4e70ab2142a51ec675147928fe27481270a1528f62d7843d095528ae2398eb90b15062638680cd0192021c0418188943719e4930499f84da0b9a445c88b133e4054161901a933f0b1c16590709117406483782cf210d1a7633f8e2a861b16bc21e830d0d7517a64cf8f328627028c33c83411e2e498434e933101aa036418985e9111527f625684a9084a11b469649dd8e1a36624e7c6771895193633b84430c99268617680f5014d265630d82630d7526162308f8692fb1b94330496b88c23fea4adcb5319ba095c5ed49419572265461f490b92161b9437389411665242e37286e71215250612c8c24925b095c5ea492787463aea483c05b04da00dc22548ff876e2882302c21b0c0923de57f81291555164651e8fc714b1163e2c7847324ba1af42c8458f88e6163a37cc6f91d81228e15388a291b30c6c3a648538dce214a0f6c6e7071e0e4c0f6900306de056a45fcc5116c50e0e3718655048a0c541c1828c917719dc17748b793de0ec450648b58b5e10f4291433180c20cc23f5c70f05d20662198c06300ce414212ec0e905e608bc02082c3053a0cc47ca825c87eb0fd417b87ea916308ec4bb48a98dce1c347f048978b7622da440cbfd179e096459748798a8a106400348778dd225e2439cf350ade267a438cef50b5215f4434c0590a4521762778ee4906319fc333481989921ff20d1c8310346206242cc5b10a5120c60d3881890430c4c15f4819a1be067486c41a3834645ba40acbb716b6096c5a0480b84aa095c6764805900a319412a8bea900b096412b8bcc8ffb0c6435047e19f2205cc0b3915e829b04140a647df8b5221723edc5a90c0d1f4601484868f930c043dc47c7811627723cec01f0f391eae5f1879f8762300a157c22f05860aba3cec03508911e6e01b80351f890c3e4f789eb0b7a27ea121c243061e0a3238ecc0f03c2070201fc03f1d9218ea343c67305d116fe34385bf0e39043e087815c85270c5c149479783da057a356c4e70ab21ab4285478f8dd61a2438e47758eea144239dd24f0e762cea3c6c67f12f2123c79f473b878a1cea398c4b503ba2682324c5010a990eae33f86e90c264f4c92786411c56213c42a81dd10561e64333864900ce0e943984239875608e43d587d48e9b18443c8879b0e9a18920eac67f03aa101c18d8b3a8f1349d42a3478780b600e23bfc81d0ff218ac1b1850e832b168c0ca44f381fa13cc29d47678ad620523a6cf07049e0a9c174473b8636100a39bc677061a18ea398c6830dd63c643098667167612ec325823301e2053a396c249057d1bd605189268c9f19e432746bb8cea2dda213c3b7084d0b7607182dc831f169c0c744a78b4634ba252c4a70e2e1292336c33f0672036a09bc059251204da2fbc81d0c5517ce7ea87188bc344ac852816322bd16e617782ed06720afa2b0c5bb254d153e06a80d70d4112ae0408087095515260aa854c8a0f15d42bd889689fb4c9400344dd843624fa1edc4e90a1d0cee1e489fc807b13dc27d92ba802300446e2865700220e8c01e82851fe100f600883a30cde1b9401e897485f7031439d42d783be4aea021c1c7038604446ff403d80220e8c01e82c1008619bc0cd85a70b5a0f6c131833b05ae3b2426e858505f51376244847d006a37fc26e43db8cde0f6a26ec0d71eaa3e6a17dc6b11e3a47ac90f91d521f2429491182fb0466198c402448b951a28fc73944718f1e380a211c0d7083711f400343db84520f3e30d8226875313fc211433b8bc20baa104c2091cc508a617682ef06760afa01ec657007906c61d8872c807b00f4008880a816b0ebc5e7403d802206c401e80b51042154c78e843d0a4613d461940b5802224ac008803d0aa606c411480b51a5e3c7205ac011104208a4008803d0aa606c478e8ee109ee315c21d8443186602d4803859f0b6a06b41e7855307510f3e1d186e518663b8400186411fea0b441e2841b0bee356205ac443087613dc770870d1c9618b405a859a85ab15d45a940b5816a3a6c2a48c27019d08a6008803d0aa606c41148f1d0a4613d43f083b70ac108a6008803d0362010c78e882104520b521d4c6d10c360ea47e842d58aa6070c0e2851918663d5493d82d48453110c21d80830aa6000c7e880332576079c0f5854f186500f632b803c80933e148318f8b206900f6372866f007a00440218049045249c421c88b51a290126372866f007a1f6c02440798d2601e423740498cde00444b581b1002219bc37287c700921ad2195c3b11ae900f601e81b1008619bc195843d0959)))) (q (q (ReplayFast.packedGroup 6 0x1b6c370872c8a6714cc3c1c3b1077e2b322ccc5990b3d1e061e893708ee333141d88d888ecf1d9c63983b515391d9e1df83b115811d8e37388168e57122c742464b8de2192a34bc5570f4d1a562d88c548d0f1bcc47a466d8dce2a32089c033022512e625c8fe483470b040d1463f8b5e38c203cd33100f11816338884a8baf0d0434341b58ce606d22c5c5a3164915060db8cec8a7713d4438452f8ce61502114c67304510be6264852e82cb12dc17c4113803e044a054c16501510d5e386835684131ba4104453986b62a7a279c0f31305050e079814288cb015c954414d83a6053222bc5ab0c150fde02a8419093a11221eec1dd0e361a5a1e4c3c908be2da21e4c83b08ca11a485843c7826604c40a34369886a15ac45f43598b1611b44e343138ee21c2a020c04127ed0a1e339885284630f1c11841a58c42196a020c041050d01c639593c680830104670807119720c4c2698ca6825b19cc1a08d21036901c667d812d00e233a479087e480e304b4038884f2566195c6784071834a01c465341a58082134c670407190121fe4096831319723c846748cfd0dca01046708011154e01c42d28cd50b1a0694951431380822ebc37385af1a1a01c41898cfc825b0104670857713e9013627386ed0ad61c243b3884f109a1fe44018a4b251614ec279804d039a058409680ef0ec60f7214fc67111510a1e67c804110210946144824c8083010467d423186b21bea020c04119f9076673d8706835716b494c4041808216d4487891327a63fd442783c5101231f41e48c9307ee086c20383b3074e2f840ec866d0bba17640d541d9808216d42ed85d70357331c9528cd482f7185c35d414b8b5a1812020c04119f233f40a58cb90dce16a430186070afa331c26a8ca702f6086c0ec880082f7052c65c86e70b52010467c84d5194e01c60388aa707821c6433c8be08297010467c814b0c0616ac26a8ca6829727d467e85530296329c2d5860703ea33ec3748705109e1e0c3fc817b04622a9a0bdc1270782142c951851117c2139466a84250cf2166c256817b011206aa118c21b27ed076633c92610e1a1ca42e18cd48297010426a8cf8820f159c79c4041a7ee104c02082b880e32a9c386802927c631f40bf8cd480db16ac303404199f601040368cb90ae627d2036c0410aa634fc6978cc68083351467d8d291a8e34944268803249621543d1884f0d6a0c6c2da8b5700da34c42ec85dd19aa33f466384ef0dd24ac429c853b09820102036cb571a8a33ec6948d471a4a2134401924b10aa1e8c42786b5063616d425785db0bae331c66a8cfd0dda13bc95885390a7601060ec8305121a24440388cf10c7e191422b884505460a7c0838369008208c4397872700da1da40a5407183b20c14353890d122218f432b869519d220d43c093090eba01c415282a304a20db41434d319a52351c35a890f122634c26a2ccfb0b6a3512698d2971a61351e33d8cfb0b6a190467e4d45812233f269fcd290b521b9c67d85db09ea33f429193d319f616d4426924b25620f1443c87189a63086475a4d2f99f6159c4fa4d298ce62eba692d2ab19f92ebe9ff8be0945b04ac28849cb888a112c02a927090c71bf42a6464b8c261a2432541d183a2073c359459d90c616724cbc563145910762d78522859f01f44e542c7859e0b1c86943938c2e265a1c8c0590a3e4a2409d431587220e4c18a8bae808b13d45dd852300b2112401a841d0832151c2a681ef25e20564022800706dd30161d88c0488b3157c22c4d2184d209b43399438848b09141af4d1d899234840f881c31a4a000c68e8d2901064a5c07c4d299a5234840e38d2f0dca1b9c3898a33095934be69486e50dce1c4c69081c7038611140888dff1fdd34b61d88b7a96eb0ec45ba4d299a42070c0e38a7f252a2062693cdc319fd302e099851f1815349618c81f107d1348e26487b09a43169c2d6825e9a3b07c418c882f01060fa40e18ee90b4e4ae265bc653052530ae2628c2a8b3306440cb81eb0b31103e25e840e94670164419844a859f0224163914b059e4552491c9231466049c09589f2946728cc0928cb69a3719fc7834d198976380268ac1c300a20702689c05700a60712112c0bf01920892686c673115133b60798c6d80a2029a62acc5518da16bc1df8cac98db134c2d483bf19cd31562d485af15ea134c58d4c518caa19ec0484c4f89b6134c70a4c4589163a4a61fcc3f188a418414c9188988b0a7414b905e987f460c82e829b2301108621084888c4b20743de8f370c4930e621a8622887f10fc0094c378d72142a61ac67905dd30ae20c8bc2984f00d4011813495fb2bf4093812915512bf657e81251975178611080f7080505c60f592ba82d717840b5910702e241320b5c16b02ca40d2612c3b11409079e0f392ea96bf0d042014025903200923f0c7e116bd307e27a88b4983b19dc31d473987a20d640a485670e7130562d88d5c98271b146984c0f876631da5f8c6791a9d2fae36f86d1071d286625a81dd0f71078e18c81e288f7127456f433b867628641e683d11405103e207847a9783252c8954bb18cde1ad25d7c245051d26f61ad89bd153d081e17f8206970b0a1c98281508237046408d4b7d96fa43325c1c1cf05ee1ee25bec46120192dde1d887d496d3116c23090b49297252c517c56f0af6) (q (ReplayFast.packedGroup 6 0x24ae60b8cfd12551dae40e828110011b563b58c8e82bf05740af803301aa0afa2f4c9610c2217a4087c24f084a19aa083c10702be043c0f08d548d6f32241df8ad68bb316842ec43878daa0e1a11dc56b0d6d089e11d8226822700d408940278e22009a31fc4f90c7d302e387875385de1d4c1764b838a2a302a17ec0ed1705089e010822684730bf411c4e2d8c223ccc775828110e61094127866b1935306e087871c8deb0ebc4f1466b975e19ac37a455b8776156c5504ae3952e2aa467e8aac940732a46428c5f19fa32b24d6c9ad07760ebc4d549ad935a0ed450144c389862b8c1e08c1a9aef15bc50385671aed324e3698c929c5715ec2b18a429c3719cc3ef4e1781420164256421384260702706d3d311b2215251dc56f0af628ea705c42f085a358a701c24f12c138062b7857b146d35d60038c2b0aa122de2ba857b116d31c665d83b11afd2f561d983bd18fd2a165428bd5076631c2542c3bd1509287e50f83b713ed356e6ab888f911e32526abc3af1e8d354e6a98d571a930ec464746878cfe1a1a67ec67f1ead32460208c911c9a33da661c6891ead2b760f88d4886a30b841a84a959c0229ec1d98a9491970efc4654a7d87822f7a2acc56b0ab2330a480c3bf120229f255bc3bf156d23a667e88e915b9350e3398d5b0bad2d8e36e8d75164d28c65b18a30980f0f0460344fb92b63b4427d40e181c2350a5f4cbe9076631e61d88bcc97d32fa41de8c5a97bb37444ffcc7907662f7205ac9ff034602d45e845d9842a1762261c3bb07722a421eec4c307b938061e08dff876a2f3a6e7c4351b9d24061de88fc8bab17544804dbb9ab60ba25ffcbff1b7537ee1cf82849bf303cc1754d2f972e19a42da8d2e9bd719e442f4de990ca181a6f3cd991bc1345e63483b11a2d37865f183b318fd33563738cd49bbf153c1f64ddb82722df26e0cf0319ad2a3e5478dc107822aa2095c12b16f929a65a483bf14d1376600888b29ba72de41da8a749ba30ec41de8bfc9b8b10ec62c4d5d9daa35726e1c05300ae071a6c9c43b1b2537061de8a8e9b772f7c1d98c7a97ff0ef41d88bfe9b4b15bc71e8579146d367e654804108e6335a6ccc3bd0f3d203e384884f0ff21ef440783649a5b34b45ac4d5d9aba0a3a6c9c617088635126c4c2850fbd17662ec86068a93152409a4d7980f2001a6bac13110b135c66448d67875e31ca6aec30905d1152638085489ab722941754d5988862c9a6aad0a5225605b48cd4d53875e0edc63c4a3194a215ac5184d518b421c626a7c4f50aa12cbe6a783b1077a2cba6a7cb4707662caa6a5c8bd16a1351e373870d09ee1b8a03cc91d00f13516373826f18f934fe9fa8040870f1b841c38550913f0ba444f82ea823b26dc08e4d3582aa04d2434c8690a4927ae4f589e90ace32ba4f5c5590ae627aa698cd311cc215e45244d318abe38e2697c46d0b1529562e18fda809b16f40264a45948a39742b38a54948b15e42af8a449a5333bc692c3b11b6534861d88cea99fb0eec1df8c8e99f70f8c06d461d89fe187218ec31b063933e604e844899e3048c42c49018b52240240bc57d102d33b674a8b711a9207c415c4ce98aa606aa09fc5a7027d338605185b30385236633f88d899ab13d430e42ab85562ac2663c0c701ae087a27dc5b118ae149427d815a997b32f4248848f21e532f6908849521ed32e68ac914f053a41320adc15b0389329e0be8406889f14a4227895a8f371e6c224471d819e1c72649c6dd0ca930d606a8c34938f03d405540038006271a232c00308c90f1e00183c69817000c60548af800622ba0a3c003028d1876001861c8f0f000c3c341e38006078a63ec0031ed92c9e0018b268073000c01c42d180060b4262cc0031fa131560018e748667000c1994c3b80063aa210cc0030431261e00189868427000c109482f800620ba61cc003252d036e00180da986f0df43cb4c358006035c4574be18d7a30e2411c84f06c2211235bc43506d21adc35c88230c451f962b987e4975f19e405182ec91b31cd446c86aa92ab0ec402041838302060c39747e592aa1f925b4c4431e9214a20adc2d7038d046e08d815a96c316845d24b57852e3aba592c16702c23a7258dc5a318752c2633b885295a7028c61a4aa78a6a428254fc5a90c0523c614e90849187230c4788bdc951f2a3c1df8be2953b134c26d8d7092b716c429542df88e60b7a4a0c94112b52a365848b050b862c6a47acda311ea333a542c3b117e90036006800693eb01ec5b0440f891a103a4e3d2490a5112ce25984b7096248e24dcc60b03ca180a012c025000d244e107813d0c750b0e3fc8c3683b31c1c427882b03b20b0c3334911893e260a44fc05304d9200644f83b71001243e1da83b1155524362bd8563148923de28f813891eb339c2e18cc2917f123c332418d877e0ef40c6489b98b20f04594487195fa26e409589f6837f06fc0e385a702f9204e0f584c5257a00d45e4401b8952006c2514197916a1b7435d411f832e204c08f8550909707ac98041798aee05e216ec2dd267a4dfa41dc24905cd05a60b4902887d30fa4185889a8f9f15bc58041258f9e2a145808125197d20d609c853b0269048636f86dd02aa048240bc4f51a69204640888f7024e049465e4811947226ec09589f890070d3c1734801877e2b4a3d3c6d50d9a) (ReplayFast.packedGroup 6 0x163a3c5c8390f1619f20bac1750af2159c58249d9966227642b38c2c9447271c35a4a1f9032101a0c8c0d7032123ee72d856714a5189e47d86269407136c26a8aea93cb16144a5818693bf3c0c70349b382c2413a052c6c3014926c6018844b095507f60fe89b1040a2c624d8ca2103fa2b820f9c1f310eb119c43a488b899217b2163c2c702c6222a100c201137526b635286b4908f154c423855c8fbb393c72486891ca91c8e5d58dc68b131c8c3ee85888e47394c3918e509343268417449a5934a390c215842f1c3d2696216842f1c1107f60fe81fb1bd9080652b8201144126563868d508ed71dac831472ba81a036412585508917122c622872b0b6e39aa4b0c6fd028e1952495c21b0ef2072c9ce869310022c320e5c1cb039a121c62684d69083210401a87889123224401a84889247147c09b48c78bba176c61c461d8c3a119c463461da1561184912439d873a18747d248fb88ce11848ff4247848e3a2489b43838dfa0e0c2a848f9806a112a0dfc1bf080d23c62d885b30889239e9cd85d2918f116c85648b3916641fa462cf4b08ce116c828441d883a28f4137455d98661572459c46123a5227644e8f9d20f20a6c8dc489da3a223c48d7488fa0f211848e2486f80b2112a3cbc4450791191e3cb86469033031406a8220869703541a548018632377a3cbc46708c24772313d09308b642522bbc68108b61a122b2c6271f8515762b285770aba291a2b2ca570aca397a3c3c67510bd1dfe2698e248c4f3edc31340d981b237da1c1c81907051dae23391948e8f0a240f64745964e31541b74703888604cc58d46fb947a10f45b146f98b56245c30289b926dd1bd62bd856314811ade40e882b1e663a0479f46ab89ee05e420c859e8c4736f40a38c7c831f2b4c78b832317e208f43c3818f1119123e24784952201000e00187368bd31af4287455b97c21dfa2acc30d087a2654001c26500051266042808105d90f9e38689ce821f18444bc810f1dd50f5630986890df10f4633b88a887870ec46a643ad90de322a1c5c6770e05006656c8f3f15620bfc00c43438ab232bc2af8cb2867718443118b430ec90a8e1b18eea833b19d47f7419587a21a8a0bcc4f7071606520bac9b30abe26c20afc563144901c611a857b00e105261de804080e334fc0388149076e0ebc62d414980e231741d88d0480e3052403889ac829305e4038814907760edc571414980e222cc2f48071068605e4377870510ae1dcc42687c50546052433b86ef0e0a213c3de83a114d204e40af83bf190e049c039903482bf2b5437a8a9682930e84534815f00e6126435b814902ea05dc826819d019e415a0afca9706aa01cc24c8ad702921bec82680cf02be415c84483ad15750a8e1d08a690ab60efc26d8ada820f185c336407180e2041c1518cfd076e27ea151c071020e288c19d86a2820f01c40bc8a1e80e30f0c1ea8cfd00e20d0c377870510aa1cd43cc8fbd065a19f4355867b076e1bbc3828fbd065a213492588550f46324430b81070dfa01cc15182730ca9041e1d08ccd0b02041a1eac3c302f2355a1e1c0b507ce1d14160819b0dde1c14426924b11f62d2447c8c990d463cb45cb83d107aa0cbc50c83c28e8b0f9c0bc8c9487cf05e41a1867700e21bbc382884f0f7a223c1f386f58dde04a43a38861084a093c7f743e79bae347c351414580e64292038c071028a05e4495414582f20d0c0388145076e135437a8a02828b0f9c3a28071074205e41db8d01079a01cc24c909d19921e5c0a243e780e205e41f38cfd1f791d1603883430bd202d437a83b70dab136c1ebc4d5194101c60bc8d5b03361bbc382884d24961b543a280b511f223ec1608c9909a21a8c79683d507ae0f4419780708e8b02d41d881790686356c26a8d4d0deb10f419146d5918a231c5a483bd12c22e2a2f4c1791ab50f9e1db8b58868719840bcc34307ce05e224cc57d21490f9e1f383a109320edc1dd85e90cae2a922f4ccc3155912663778705109e1fe424c8a9713ca17a409c8c87024e28fc7858b61191517a63378d888ab7088c54b8c8d13ca07f47b843e7844619bc377870510aa1e641d0865707ce04e42c2912b2336248c4d2861304fa1be48ea867b04f21ad21f3c22307420f9c1db855b1ec61d8c1dd880109a62a821f3c49907cd109e0998131164d0d0e008817884630c8c01c8bf0841b19cc06283430f4e0ba20bcc1790daa1d141db86d482f31b541d0823102f2109c3778705109e207479a820c884f1bbc382884f103a3ccc2128817076e088c2ad8f630ec61daa0bcc0b50daa05e41db86ef113905e611886ef0e0a213c40e8f33084a1b5441584f5102e0edc42c80b5024617a421386f502f20a044f3417990ae1dcc10281788deb0a04650442785022d2a118c6d5084e1b543778705109a1f1437a83b71ae208c444ec705109e20744158e2c8deb0e8444e88e7016908c637a8231179e277c5a348e78ce6362244ec6d5076e16c43778705109a492c1d083af016a306c639889d13de2b144fd489d82923ca414346d591ce1bbc382884f103a1b5477583e7077e227251bc285050d239e6a986ef0e0a213c40e88e7105618447758f33049e109433586ef0c2228dc1158281190928de1408b8091cf239c77588d391a62ae412b8bd092c33cb43518731172d21c64388afd146d))) (q (ReplayFast.packedGroup 6 0xd5614883550aa606ac03843718c9a37121aac67d052216b437786e50e0a21343e285090cee1e2c038856904361c6400383c510021f9c47e835506e20a1404985cf0ef20dcc1fc865f00fe12f40e686930f3f18f44c8478b9506142659781b18dde0a4443881b10a122a243c588390cee15a4383884d0f8a1e7a41cc57506991e2e5448509052206c433e88710dde1c1442687c50f1619dc2b4879f954a2c2239bc5b1183a109c39b478b877a379c1d88bf309b22fea284c29100e206c433e887106aa1bbc10d8ee9073e101474a81ab078a0c2c2a9857d050a1c141de8b09109a30643e288af06e616d47fa8928836321c437782910dca1e7c33b8a890ad21424383884d0f8a2a947a981b08a131e7c33e88710a12307430b878b076220e23c5c6ef0e0a213c43883550f3e142460e860d108a185c3728677151215a4148884d0f8a2a945548f5309d2228c26c8e130f163842451ce6f0f1639b2284caa915120a443cf86770dca21c42b486ef0e0a21343e28aa51ea6142426a84db1c0914262128705109e20ac3fc86770a123c0c35e84d51c26386479688a310612aa6148879f0cee1b944388a890ad21bbc382884d0f8a2a947a9867d0dde1c144278355156a109460e860d0c2e2aa44224ab58dde1c1442787f9156a277a554c6ef0e0a21543cc8ab709d22aa47034ab79d0639f41ea8e7893bf277c70a4ab58dde1c1442787f915523c0c558cc4f1ce12aa62698e3c954b001c1e28371050a4e6c9ea8692952319dc30d8b27013a16e2544c79f15070e2c1484a7d87622fe23cfc871077a21c43cf80710762038439d8c008f3f19f43cf887094e33fac6114a2d877a4ff2438c6ef052201c433e887111fa28b45a08ca0945b1bbc33e829100e221c447e84d509a6338a438c67d145a0a440388041073e2dc41e282b90b6a3fd443884d51a0129966e08cba91fb19dc02086e504363d4c4ca856911fa001c38383c5109a024c9258d9f08e634cc6564a2d808221c46f380e10d3a13645ed490197b20ecc63a48fd99ae075466d487197a632a434e8cac8cfb004414844ed981e2f6a148c67d09da0a441e788fd10e2195c228890114d921c61df887092030d0453848fd89da0a4446548718cfa13b414883cf08a22d3453e88ca852323f427688710cfa195c1e7829108a224041a083bf15fa2992480c8fd10e2240247ec8710cfa2d1427683cf08a229f447e487188a213b433e83cf10e228b454a8abb14fb0d0432b8a7185222bf2516c8710cfa28b45318657154a09f437780410ade1c1442a87990c962ab2516c8710dde19f433786e50ade1c1442787f914e22d2c2158a2c94e3114433e887109da0f3c2b78657052219bc54886ef0e0a21543cc8041152e29c41ea8a7c94e332b45f38cf7011609f41cf90e890e313b4438867d0cae0f3c14884510ade0efc5418a6b09a629c2541caa9077a0efc54484d315052aa61a08a7b8b0a2272438c56f08a213b433e86ef0e0a213c1df87f90cae0f3c148866f0dca2654438834115fa29ac2158ab090e30ef4543842b150519f633e8ab709da19f443887f78fee32ea438c6ef09da19f453d8ca915aa1c14215884f0ff221c42884a7b8cfa29ec1df8aa906aa1bbc3728707109e2a3c3fc8677132a2c3c27488450c1a3074212856f0a1129ee53d83bf0cfa3d6c6714a7b8cfa2bc42698b168cfb19f453d83bf09aa317a53dc4d51565280e55a8c608dab318c26c8c5e8cfb1b541df84ed14f61b543778707109e0efc50188550f321fe437284d514d62bbc1de867d15062bb433b8617132a3074574842514a51cee33f839f0e7529ee26a8ae494071b541df8a028dab1b5453d8b4307820ed47f78677179d29ee59886ef14f62d0e26a8a9894f7109438384ed0782213c3fc86e509aa2f4c33b856f132a29ea598c4ed09aa326a55bcab718d12ad61df8ab496330ec46b14a8791960efc1de8995150d2bae4f183b513512abe1df83b1155d2b8e53183b5168d2a1e7818a8694f7326c7818c9e945b265451648fd91fa2f32276c45114f613b42eb824315c62a461a08afc89db2c642768a9109b60efc5784a9189da2c6454883bf15d52c662698a9109da13541df8b1689db2b8c2288a7b163213b45988b4189b632a2598c4d309db2a442764b198bae0d041218afd873e0c42571cae315fa2c161d88a6695fb0efc571ca9115772d4c2698b4a94f72bf453d8abb150529ee57e8a7b09a62b8a53dcdff14f52bf61de8a9495c72a441df8a8895c306645d24adb84aa3bda56bd1bd214a0a748fc4a918b521b940c686771a7226542b486d90dae001c5b48c1d25a226844c18093048600ec177418d831a2a52460c8c1077e0ef42018a91078a1a8a4d3c4d51959240e4d385731197232c4814ad58ade32ea562c57b134f2b141df83bd134d2b164e883c113512aee1e083bf17a50c0e7818b12830b0c0c0c24a2d9e0628b45a84ab194de3c0c5364aa18e021b8c2a6837d000d03164d08c6d018a0afa54bc0ab1ea2288a534c63b14af19bc32f4a538ade3c0a526ca4d180e2b42526c3b3076a2a42126c24d0dc5200e0428081017e032c401424d849a09ba523ca4d08e628a2520ca791726022c5a040b98172420c14b9094944b37346fe84731bc90d460298350907335ec6be8d7f0f1634221b4cb6d16e60da45b5458f82fe) (q (ReplayFast.packedGroup 6 0x3b8427b8c7c82eb055418a4121807a02d2056c1210159052e1d78c84823f34ec1df8174818b014406241138ac615ec52440ad807a1142044c6dd084e216201ec03d0aa601dc04480ad002206ac08986771fde252c221843b0362020416c8c59006612f2089c03d0aa602240568011035601dc1b58a2f0b62141c61988471776110c21d813118b22c9c24b40ad811202b419f83410cee3fbc4c18077036200f404480ad06820c6c7008a351d2e28ea083c44308761d12044c03d0aa601dc3728089020e16c4089867705d20bbc0429417013a1cdc21d8c5918aa186c08f8c3317760d5c0db856905e2048208fc67705d2021439b86e50499044e2d8803d0aa601dc08985071866211c3808bbb088610ec0988c55164e1d146a3870f05a9044e0df8120820f022403b80ad0cee0ba4177811f0c2e195c19a40ad958a00f2044c03d015a022433b82ef05d200f451a8a3b020e38040ea84f31fdd041e1e781ba811300f404480ad9296154c9ce814b078a16d47fa8a3a8113240c01ec0ad007a01dc008808903da0ddc33b8fef088610ec08985690362020416c8c55097a00cc62c85830cbe0e0c08344bd95223e9424bc2510cbd06c60d8865e822719dc7f7843b08861b9438681131dc213dc5488c7d0cbd0e762d8801f0266056a0f6c03d015a02242d886e503da19dc38c838b0ad20e0e00383f9050907b6056821b011216c4008803d1832182c15c857d070621940f6438380ee02b401e82b9011216c410d860b06d63ba437281130e06140c6c38b2709ba070c28f859714d209445c1437f87620dce1de89d2811302b4008803d06361b941bb86771fde1094723928906fe16e4044850306e635841d88f8886e74aac42787bb0ff20dcc796849686ff19dc37285ad04363d4c4ca802708f6001c9888eb086ef02b4008803d0636379c0708f2d06ab28b402040ad807a01dc0568617031a0cfc60e898306aa06c633b82ed010a185c60e86ff0dca193421d8c550b72505c6a38569123a06c41244355831a19dc0568617183a00f419f898305da0ce472382be8697045448941ed869617b2056c03d031a0d0432f403d80ee1b9405686170dfe0d5401e867705d20bbc60e8efb013a023c21d941718aa351c56f82f106ee0a140f6437787f6001c58442f18b6218f438c86930b9e024c3bc85d300fe072c2588990849b16c469c821b273a06ac3ad83910ada0702047c6ff1c8e505c4108654807b0d5403b80ad011e06fc32b86170dca00f41268fef0e1e100c05e840904a2085c46f82f10b0613d441b8382849b01dc056808f11be093201ec35500ee02b404781bf0cae1bfc30b86e511be09347f7870f017a094401e821705e2160c27a866d10b20ddc1bc8133057616d462880e085e313ec099851c807b16c437f86170dca101c1ba83e306f600f2126c44308761bfc30b86e518aa351c56f81991b2602f412841bf8b621bfc30b86e51d2a086c774939d06ea0f8c1bd827105e21c3c01ec24d1b6e00f468a408f86aa01dc056808f0cae3fbc0df82bd8b0a0f220dfc7170e1e185c3728e9504364e741ba83e31b6e494475892bb0b2a0d5c2c0814a811f02b41aa80770dfe1b940df808f0b0a2b5c597408f9c8e0d543728077015a1bfc0df82bd0cae109430b870b0b0a213c34f87f906fe023c6f3839d0c66140a1cec4db14e10dfe37f8ed100aa235c42483770ca906fe94485ad1d2a086c9ce8eb106ea3c1498881bf00aa21221aac077015a195c30b818d0cee0ba41778335983a260ca0b86ff11ae1952178c6e50e32265416ac569033109461ad825085770e743708550817b0af405789bc815b04840568077017a047e08f865f0cee0bbc15d852f00423ff4053411f8cee0bbc37285a91a72265436b80e3183a260c2798de8817b047c12e811f017a19bc15d8408823f0bc408f80bd8cbe19bc17882bb017a101a15dc81924fe26b205ec07705e219bc15d80ad11522a5c16a83c5066a160c0478505149a02f4359433586fa0dfc1e2866f0dca13d42a6833514d21b5c38c8db10d290cd628d8ae0857709c450f82ba85e302b433782d503321f7a16ac66f0e920bc2157c569000d038e77a853b09ea15f42a440ad824202b4071865f0cee0ba41e7852f0523206415f425d8a66136c28240e38cbe02b42c283ef0d4e0f3c15e80e31e260f22071c1390c42023c4ea8b7d2236447c8928047045e0bcc07183350f6e1ed43c9938916ee0982056c0ad0243004432f411f951e230454a40ad94ae0a4431d861b015a0ba441086b50cbd02b6157829100ee18ec30d82bd02720b5400f80ad04ba1b4409093010bba047a16ac2910272197c31d86190c362a5c02e88df1f490a46148865e855f1b944ca425d87de160412e42918cde00447fe8983036a004433786e5084a0384955884f0ff22a1c54a425d811e2754892903f2236447c074829d04ba0ec415741b18a2e1c620afc57b02bd01de0d880770cfa345c36a83b11a0e13646874077852201c437285ad0cfa086c16a83550cee1c642b48007078a20043f382850126173c3bc93d50cbe01fc25e81cb0d261e7c03b435583622fa216ac1b105220e2c5f441b1852206c41aa801105a9125e02084d5076235ba16ac2d51a590dce6d289df092e0dcc2398ab086e7134c74542d586e60ec40208b5d05aa06521b9c4d516d5) (ReplayFast.packedGroup 6 0x19fc35b423d803a26c206bc0d501ae1a920ecc06b00e1027e2d9809f0d2106962c2894b1fa901ae2ca862100d60ac40d2866101460d040da8d0d1e2e08f41ce826c836f189412c93b8834b0ac42ca806b08ca0694338876324c606dc14283fb07fe001c3a48878836f16cc00981b7107906962ca8465043615e4427881d034a10947998354834b01ac2ca8465043615e4426924b109e0ac41f781a5046e07620d2c4650b2a06dc03585b3095a0ac42ca806b0b660fbc232821b0af2213c426924b03b213d429183d30262237c373870f034a2a2c1e386d5048a20346a7867b0b6a231430e86470c820db42ce41d9903a157c35980e11dd6076412986d1032a31e2368c7ab03b23962232c2b100d61b4423246d5878a03840ec924f06aa19fc3d546d19bf61d8a359c041077a31046008c2f17da1e044b444658da20d52122c2450dc5010e2d98679014636140e1811100850ac62ca806b0b660ac405186b308ca0ff49e18f1715a6286c505823d1a262562232c2b10c4211922bcd3d30e161c1c377857888cb0e7c5af866082771aac2324043808604ec01087528d67165403582b1042e028c2d981c3068224f45058f168be719c494942b18d660fbc1aa82b10be603846f381d904a606545f445f38d660ac403586710b2a1acc2d9839f0b0a3f5c2f946d181c207546f346b38b2a0e7c67646ab806e1d3a035c06b042f1884330408da86a02340e041e383d630d2035c5950c4204fc33e8ed9068202cc10b80d91312078c035459d8b3a31aa33ec269027d15e62bc8d408b2b11442ca85098a12141a2ecc67b0d6d16761de8bee8b2b104c0c693d310aa165433c88d90a664f4c209818d0b2a19e41bb88548a1b054c3a642b78bb21672129d3d3109e207477586111056300c5e78e97056e20c4129850c83b34f4c427881d077a01043088eeb1bc21ba433f81d88c670e7c5af45798af2280230fc5bd1605165e2178a528b2b165c2ca85168b730ec455e459785e216562ca83bf0b2a0ed42b0824f0b2e496c30880408b2f1bbc62d45958ac2093c2cb8aaf0dde16522cbca930dde158412785958e0e213c40e8548818b03143a945738b8628aa287c4350a1d158609f84508a3b1474575455f93b20ef469d44ed93e20efc4da434d869a13b220ec43d0839156e2d186aa82f3168c0bc42518c3e09420c1c07b0305084e2d6821287bb0c141ee44bd8682350a0e9c1d313e9118e0e181c7022205f210bc21709790b5616a84628a630da45714511876a298a213c98903190da61df8b048627184c515413f827e023c1b483131a4a2dfc12c83b1280236ac30882c90af2285a189c369027e2dfc189813f084e0da412c83b12802285c3088f250592048c77a85671b210c4e288842706d204fc19583b11b0610d467483128a230da409f8509877e125e1d88ad0884f0da409f808f1a490da62138509051619cc1a08369050e34344708007078a36c21b4c5110a120a2c09f849727a6213c40e86e906d2157c2984369a7a6213c374812107620da43b08d7c8a230a2c09f8509011e156c2888b748ab70a2c284813f092e175c1a0808f14622dd4a0b8a7a8a13142409f83bf076214142698abc8a630ec41b44509a7a6213c40e813f05160b041f7808f0a120b54298855b0abf0ec412c8eeb1add156e9e9884d24961ba45c88b8f119a23246998e970e6230f2298d3d3109e20ac37483bf0a62156c3c68a748ab7207412c8549885a18aa298c6e914ee1d845904121903a048228bc3b1077e2af2284c13f051619cc28485310a921f7c68685170fa22dac5c6817f14d515263748c25163215cc09483b1101e09645b545318a120a2c09f83410ce614c43ef8d0d0a2e23846e98093077e11cc5374531899a1f9428ec3bf0a61142609f808f05ab0ec41df8ac6827f04fc0478cef195a142467389fb0af20b5438545118682175c28882868a13147409f808f19de32b402089fb0fca32fc28486ed199a15f40d5451d827e141e2838aac8a2f19cc1a085d70fbe1446a0b88e70d25142621689788a0f0ed464144fb91f6157c2bc8a42827f04fc213c08f0cc104fe145813f084e010225ec39f0811125e1a0939d078a3c547fa4427a7a62154339837786821ddc3a6436b8eee225a19ac67f117d0bc654c83b518dd04fe145808f027e328c19a82f106ee337402084d906d50dde0478ca3043601040ea836b99d619cc1a08d0d050e3344470847301250cd60478ca3066a134c66e433585e2023c9e9884f0ff2086c19a8ceb067f075402043358436023c6518cb516aa0d0449e8fbf088a15bc1be837b13e210ac0398c3f1366144209fc08f19460cd4145808f19ba0bc409f84d919d504fe63293d3109a492c1a085d701660f145058ff50ac24dc42da8cd1027e331219ac28b011e0bc419a8ceb0e76010219ac21b00d50bc604784628517038414582f1165e0ef49e9884f103a0ec412c8eeb18010bc614582f1165e4f4c427881d1dda0102178cbd327a60b56427881d05030a04020428b811e2f72126c3bd03db0ecc64141bf84b22f8a090c4350ab502ce1cf8402811f01dc01e80ad0242185c60e86571006023c326843b18aa1bfc30b83a3050a1d1c6c9408f815a185c0908c1d0cee195c01e80771c8e1bfc3a98055011e26841748097069e02cc145865483770ec46bb41b18e1a))))) (q (q (q (ReplayFast.packedGroup 6 0x1020d8c1b10af627da0d8c0fb037e335c1b8808f0866128c4c7870d0b521b9c30b81b1139e4b0a251c1bf19ae3404955884f105621349258cf30946162c4a98040894711b44678040886734040df8cd70baa33246348c7f0e7227da1b8cf671a021ba467580fb06e106fe07d8d010dd206fc6758d5b06e304fc7018040837f03ec0478d0112364aac42a884d0f46492c2998433192a305c13181bf1992205c2be863106e110ce07d808f0dd2245448c80410d1e378410d85a907de093c16089cf16b2001415082a50ef21a1c17a80ed188503ee29980fb1a0110a60438de0837f21349258a5518fd03ee9e9884f10562074374804101f633ac775810f037d03ee0438de6803310cc21484250b5e27ec338861110fe193c11b805113f24f4c2e4884f1056128c23688cf13e6061c4d4813507820ed407d80188cc7014408881b30269193e2c183c88be719c435a45b993a210e61d989e2864f0c9c1928b488823276c4f8825513910b3e2d585ad0ac10ad688b9121053a40d2156ca5d1c9e049c59142978b722a620ebc5850b62113a0c2c0512509060605189fc82cb1b9458e40d1a65e100a03cc04702d101a6003807918ce0a12023c7110cee0344023863705b612b2023c0d1282e021c014802b0e1a1b6c36b86cf0db2123433b82c10a3210e43e885cf0ba601940b282ef08de2474023881b00d21d040eb818482cb505c2e98065010a1c3424682c108f6026c16c800701261a4c25880f1052e0bd40b28741105e1a1439484111a32075c49b41658cf61aa40b286b5174e06045bd40d18dae193c38680870cee0b042f982ed1b2e0ad423d84fd000e24740c580930b9e0a0c34383c501a20ab411784b10fce135c33182ff00c60b3a343c1cb0ef117ce31b8576810f021c31b8322810f021c2d980a30d6619dc37287190db21b3c36b86db181615b428c80331e0a0712043c08717e1106e20d87188bbf177c6dc45e98c521e842f4412d843616b40da8dc30259177e1d88cf488b32ed45d68b9d08b21a1c5d94459976e2e745d6886710a211622ecc6f30cfe2cda28cc6e50c761c3c371436d86320fb205cc6030b5a245c05c8561153e0db2279c447079102e654f891701720db61e4812b8c6e111205cc0b9122e2a7c3cb40b9922e2a7c1e786571c42180c2d687170c121ac41e484f3026e0bbc1b6812b01722d6a095c519173229e4520812a8a330db405cc89d08be02e227dc82f01023472207c5851781049609c85df024a44aa103c20710290a366e18266840f081c4058a9b17c9081e5db880b188d00e601a8031006e1c3400284fb0d4e0a342e980650072001c049891d07ca4b4406c875b02fa01fc34983ef03161ccc3f582330d564b0c1608207063220bc4218729269e03c425d8c42840f0b040c58741040e18dc3d78681002202c420784bc8073008c01a803700710a363878759051a0c5c35a44fb804600d401b8519100213ea28cc5190dae1b3c32a865e8a33008c01a80371bea13ee0038039807215da1eec24f027d0db6447846908be41da112cd2b04490d3e008818c85170e7c52086ee84cb09941318fa48513270c1d889c084e33d945ad40f381e62292135c2f5052e3fa20ccc36d1572323c12a8c10830f076437f80bc8277016c02a8752817b061c339813b017a16c437381990e16213c40e826b084a2284294426b8c563ccc1278041027e0edc12c8b86833319cc2d886e70aa630a44ad8bbb0db210947a98d3110ee13ea0c3c0bd0c4209a4145413b830e14640ec8621017a04ec1d1851f12f504ee09881330dce09ac34d86990275061e1e481990c4202f40c3826b827e262413441998dce076409981310a2a02f4310869b0d3204ec0c3c3a30ac904ee09f8ed904d204ec355812d0a8a025c67d40bd853e17cc05e88930c4207640c3876304e2001c5f8826b050a06641bd891c84e31a9c31e8271282e194c0c582850e8201f41bd82950aee1a140338c2b08f61ca423780e507b909c632a8699178610dc2bb41878dce00dc29c8289030e2f0c34c8654830f001c5f88271030d02f633885b10dce188436c86e115023bc40ec826f051202f475e8654817b19c454085b11de209bc36c86e717e202f40c3c26904a105be2d586710bb21ad20b4c6e50e05030e06a80c28153061c5998169015205bc8224169966605a481640c381860d3a398c1fb15ed09e613c8cb70d69007e00f88f88e0719d492946efa1ea118480e430d9f62429a056c30d015915ce5df8bc50c2615ca2f0c677041e031202ec05d0c7510162f084048c3f16ec30f41758e0231540ba8fa4888719dc13284431fdd1b7633b861b04c618ea36ac6dd0c9a09ba368cdf91b751ace21e87368ae72e845e58b93175215cc5e242278cde00fc113828e8d2315f460f458f99b22aac5f28cab190201047d4858e86b310941ac464789ee1c34373898f166902266ac808880bb017459344418872110462a461d84b224b212bca6117bd06fe12b81bf167d095e12b825b16b116766a588bd04ae2f621cec39d137e09644e84595984e18fa20fc41f091115e62178c9a8abf15c47d6447f89ce155c4b94465921e32041df8ace87a70f4c5f283b319010f4e1de8c04878f49043bf8e90873b096c78040998ce2026423f436d8c42234a1aac7cb00810ac6042808105d5094e04e839c848b) (q (ReplayFast.packedGroup 6 0x26bc0a080ed02ed01b6052806d0f9e0c0a052ca53161501b63098689005e15bc95992bf109e20ac33383a5158500f60458657003a006c01f85df015600440368b2315e62bfc588803d0856233c41687fb005d01b605c80ab0116195c2ef806d17322ea45e2842b139a049c065406d817202ac00886570116006c057898b017e01b471b84731472204409c80a480db195c04585df015602e405f842b0022204403680cb88e60f6c71388ce817f1d0c02040af817e393c6fe842b14ba0ab42b88073015d02fe2ef83bb144a37946ea88cf105a28843fd8571147d02e600d8e1c815f07ec3ba40ab80222ca41df8d02814b01cc81e402f9e06154c304402d803a00fc304808b003616040168701073e00448508fb70c6e248c04780ae805b022c2c080a5003a1544290801b0dca1a1420f803f1e5e04e4017808f102244ec81d91132212059c016402f8c6e159434285810a0213fc372841f074600bc132818c814b0294045801d007e3cbc09c40a5811616043428657003a006c01f866f0dca3d4c055808f0ad20f3c057839f074602943be852f005e14fc54b862d00b902be408912881571a1437286370c5e14fc2b280a586f20e7a045c01d007e1f6a042c37902b901b61df8cd8807b2c8c588847315e500b65238a5c803b006c751808b03e2001c00e85fb17490076045865701ae19bc35a808b002200fc01e81f1127a195c06b81ef03d6035400e802d00363a8c2da80b90bbe26e42b9808500da16a411384552352479491e917d22da1cc425980ef04f609f40e9408b803a222c01e89890cde01a405c8011100d02166fe8de51bba0c4c6e6406991161ad201ec03d0cae177c016801b003a19bc0088a9700d216d4425858f010a184c1d88d8f1b3a28ac6b94069803a222c32b80d6807b00f403485ad005a16d432084c280d3006c7518011003a2194055808f00d22e9201ec01b011e00744328011015603fc057401d803a00f44638657007e19bc2038d230d6902167118e7f1b7e2c8c629808b02fe437201ec01d1bb2176c2ee866f043200f403bc6571ff900f62ed85dd0432004400d866f01b6133c6dd401d80363a8c33786e5010a00740188081007a0bb403487190fbe17ec279403d80363a8c017866f068e195c06586b4805f004405f8085097a020400e802f04ce00f44c08967133a236c49088b915b623ca016c077019a03242f680770cf6006c751866f0d6a195c008801d005e006c01f80a5011e4f94038834707460204018802d003a00bc04180e30bc2111c0cf8cbd115902964cc89a30d12267203bc0a5017201dc07280110bb6177410c81250cae177c00d8ea3007e1a9c2f781f70cf622cc3229197242e12cc09b8a2483ef195c00d866f04f20c240718226826f01fc07789c721ea1244711896515e61a340fb85d081cb195c09280a5017203942ef801b0b6a01b422a8ba50b5217ec3ee8557243104961d18077814a02e433786570bbe1b940728f53068201dc39140e58cf6006c751866f000e07c41f486570bbe0044391898900ed02e600d8ea3011e02bc1a88068815f006c0478637174a17ec1e440a58cf62ec203bc89b0d120ed4591406d815e399200dc011007e01b42d5866f0dca01dc32b89950e32304c36c86d70db6011c28c8c2b003501de2d5866f0dca029438c403f8cde1b9403b803f0b561c6400880a5808e029201fc125074601dc31b80e50b5a16842d4860101e619bc2fe80b90d6a195c01f812501ee331c10f8139264a11f40f08cbd02d60e340388a28824b039430085fd017216b421340e580ee039410d821d114a2e9407fc70d131601a2072c0770cae19bc07286b51bb2098c4108ffd002236ea072c0770c6e195c33786a70bde5044358803f06a22e9438684fd264a2e243408295031611bc2e98ea3092a1d443a5807d01ca01942e840d3808e273a057c613015e39ac07f86891e4502be37886f71cd501de057941d015e1b94069932501ee01dc008821f03ca078433782850e321f7c30082cf02722044092816b0c86297c51c40d38d6202ba03bc077043619bc37282850e3205a43ef8601059e04dc408912b08d240d203bc0af07fa1b9433789950682086c07b86570c7600fc36b86190d622fac0b487df0bce122451180770272204412386431c5102be33786e5061a034c05782cf12e9034e33786e507f6265435a84a3174a1b5c003863b15be12743a4897e815f19bc35a80af062e0c4413840af8cae0c3410e8215043619bc3528749094602bc1f6829316be0c4400d80ab051502be18686570cde128c35284c90e92086c15b86030cf6087414289cf003602ac05780d30afa1df441a881108520ad452040d38ae60c441478021006604d406982c68197032c06686a4861b19bc35a86570cde00447fe80d7043d0b1e173830d0dde1f5c2548a41058e01cc65c8aa7186112a651487c71375128e30085fd01710e4e3728392814b19c431b8657107a014c052425b900a2d14596825b16c910ce2f28bb9189209546774411840e3dfa1cec39d0821006e33884a90d86006a0c0c5b30cf20602214c8111bb503ee6f08d0127a6213c3fc866101f632ec0d8856f14ca10ac65480870a6506c633086e50362338c5ea89950cee2f8a0d8c1b11eb50dc62d286750e1a312a0d8c5330852198207dc1b119c603ec7ad41bf92f2) (ReplayFast.packedGroup 6 0x96421a83650f7e1f043c885e8819700b41d88008817311645dc40b1890a1662057c3bf169902ae2388fa6811719cc1a08fbf01a21504142885e807f30cc01f89970aa602ac0cb80af00ae3d34131841d011613540af40af8aa6065c2d486e70a56149431c88a081571bd401fce2b007e0b044cb8c330b5202bc30881d906ce02ac2a980b10dd24f4c33f8e97187a213c426924f103a20ac19d81dd07e208e441840b1a7f6159c3768019149e1c1c92d84ef104500fe01f83bd13ad00fe2bd803e815f18444cb8553015e291405885b1030e34c410493d30b92213c426881d06760d8469d40b1823e02be30889970aa616a40578e690e0e496c427884d103a0cec1b080d2815f02ac05789790dd2044a057c553084a1be4216815e8157265c71580ab0aa63b8462b84a7084a156c088857b02261ba44bc86f5032e10ec13280cb13ad02ae71589970aa613dc25388b5084a044c43b86f48117243400d86f480eb16dc589403d89ee2c6c1fb859e802f3bac0204009819a213492588550f2a213c415808b142600f45048a15142e1ba444388830ac628445cb8d3309aa13442ec8f2d0b96137c17b87b9278e1d7439e944f016202ac25c810308f211ac0048017082e01d441883250fa902ae44380cd10aa1cd40458a131422134450b884d249628543748d33007a28242b18f2d05ee2e5c2e5888309be4f1ca27867f109e20ac33286690c2a1f5474f82888117285c50a808b003602aa045c0af089a283c066884f103a28541a0808b14223bac0b783dc8117285c0558a14807b00f4502808b09aa284a045c08b141e004405c89aa819b285c9e98a14807b28440458a0f142a285c01e80e50036284c0668a070a5a221c441856f255634dc3518f2d109e137c26881dd05ee1fe42e68f0308b61a140b440cd8116283c50a8a170d2202ae072803d1421022e28e8a15142e00b49e9884f103a213437480ab140a048450385b114220334045836101ca15f419d40ab942a285c01683bd13a64f4c427882b103a1ba40878a108117285401ec1d710562074374808b1dd6093c01e851d021e04fc11a408b81561474008808a815700b41d88a0e811707a401693d3109a492c0fb8e9709b22e5c18d83b10b6a02bc0458a27031e13b2045c1e903ee4f4c42a884d24963a5c374867f0e3e0fc45cb85f1015600b41d880af11b219e404541f783d200b43748a5b0c2208ac14440ab943a222405541e9805a07a41d88a1283d300b426c83b1077e02bc4d580871409075e37487e883a71d6c1cb4197832e023a0cfc32d1d2d05fe2d689ce82331bb443940858232021207fca3d01fd034e07d8cfe80531b1c014870f0e2215b414682e1068a07a4386940304da034c21141778dfa0aea0aec92b1d29054e423894a80071b740014127824e003a09bc637122206d2093c3b101c9003e672887d026e049c0078cdc824f049c671887d069a054c4f78ce5026e337c375857b0e0a213c4158177069a1c34023815c82ef0d3443e812719c633944e78177011e06d43c3849f057905de4f78ce5026e15ec66f86eb0e0a213c4158637057a04dc66f834d024e338c686878702bb333c65080410c263b9a09bc12719c6195c672887d024e338c67393d310aa0d341a0867319ba143402041278082339409b8cdd069a21f409386791c1a339a09bc6a7069a03942758ce3010e0f5a007ccdf01ca13ac307800f084a049c19186211281049e6728ce727a6213c40e8ca119ca10b41ee862a801f003c67241258e161dec542410183ae088a072c0e50a0903fe2d7855881cb03941a68011010e369c26a8d6881cb28346d4857b1b42039463b870b109e20743fc80ff0b5e2dcc12c862b1e4a13c42128123089d03fe802842f0abd03966d48d6918ee368421688b70e16213c40e862b04b22dca071c5af01a5036e3418b3a81ab1aec04740cd9dd64f22065c3bd005902e61df802c815f0dcc01640ab8dd21c14426924b0b7e213c415881d1dd6346c5cb8f2d1a660b14270822f074a17040a740a594a2289c26c8a5a81171c2c427881d00db0f74775403d86fe00b6016806d007a27da016c9f9003227c403689f7138200b4575406d93f200644f8801b0cae27cc6f1884d249601b44fd830f0f1e0102036c9ef008200fc4f8808b13f601b44fc85850dd21c2442a884d0f32492c32b89f313821a24325895d04fa225c2da89e111da27b2045c9fb0082195c4fc801113e626a43448641078216ec4e88d0d13d901b64fc80190aea27c400d89ee807f27e400cc2350082184401f89f713f61ba42dc93d30b9225e43398341109e093c177813f02de21cc00c89e8807f10e44e889fb0082184437493d31c1a25e4427867910560cd44f3403d89aa279a017c21b067d00b604389d113f61a74020401d84864b3c174401b8dca19bc4ca80110826004400d803d0116195c00e803f005a0ed41df802f18f6213c468402f8ff212841788c75085600ba016c03d0116195c00d8011005a2b9457d8af905be2c02016c011003600f4016808b0cae007401f806d0f42215c9e98b1f0f9e4aca036c08f049e01b4215840d00ce22ac57a899b15d229ac576868909d215bc22a8453256610c422e861325464afc0488ae7109e215442b83c503ba21143d187990ee60d4c08083d50c962acc139827b04ee1c041cb872f054a))) (q (ReplayFast.packedGroup 6 0x14a2022c02b09ea1c4401d8285008a22c41bd88790a51011601584f50e2200c401d8051006a00dc38686d70e1e1c0432a9429104225dc1758ef50a520fdc17c804480a313d436b86e70112022c5e480510afa0342045c70d0dae1c04142805d06f60e046ba40898e221b5c38084f5102e14a402888b100bb195434c866080a31c3438085451792092c3be80458112353a015c03b06ce00ac265870f05820fbc02f82e9282e174c2e7869304d60bd49cd80f125f100ae01d895f00a200c427a86e71b7a00ac01d804505da0ba402f8deb00ba33e442c405f86821982022c49900a200c41b7865109ea1b9c29c803b0116335402283070eb61c041cb838f02ae017c07a4045806200ac77a870105de015404e80a1012a15843ad839724da101c022408b8e0205540e9405180761972015c02b0ce600ec330404583ee07ca015c0450e0200ac27a86e71f021532015c04500a2205c01d83670a5a173c34084d7009e018c045803708161d4c76d802b090e054408287690e4e08b4117810b0ba5022e142870d09ea022c0569275000e0dec691891d0d6a1982056c7011a9d022e14287010aa21c3436b870124ea001c1bd825f0ca9014638084f50a3e1532022c499007600c438084f50dce0554028851f00b2022c3ff84491f4a09245d7804481171c3404484190f11022614292f1000d01460288133011602241d183411fdd02260aa8051026613d47ac854301164bc41c08499007600c416082ef030a198c044802b0d0a1ca42e99373052a1a4c3bc8687097e0c04078939b0341022637380888117055424c803b006213d437382850113188c32e40519a6a0084028405d8ac2201a028c0510ea500ee018803b06de022c33b8499015a055408386190e8a14ec044805d25e2055c30d8753012a08841d1893d1fdd02b6018803b06de3fcc056851b139d02b601884f500760e4c1b7808b0cee017430d8701074635747f781d30bad022e018803b0c5e0dba02ec03100760dbc30c861b09ea0e4c33b87010dce0c540aa80c90b5216bc2d885a3084203cc0ba810704ca110c6ae805d00a2022c0fd405d806200ec1b7861b09ea0e4c30c86e70e020c540aa80c90b5203cc0ba844304ca041c2d881570cee02b402e809504423efc0fb876a81e719dc24c86310ac903264e7803b850a00ec064857d006214b407b800706f60df40238367012603cc26b8d790ba6247403f8a7f0a821a4c243868701e20bd408293af161a12bc3d840f7808e1c3456f8576807703242be86d7008e1c34018870109ea14b431e828500763a8c23e8551098e0e0432a403b850a0d9c003809306fa0dec01d84d70ba61a4c17a80f3167a29fc36e84870eb62e14119818a81e70a14003837b0ba6024c01d869305ea0df426b807f0e1a0d9c23b80fd07460fec34380f1275e2c3425d82f90e51032638880470e1a00c427a852315be0322068caa10509032627a86e7050a1b5c550404583d204d2018c6df0192011433b864d01e60d7436d80d10cbe00c452c874503ae22a40804031808a032436f86770c76034432f864d049e03cc40b803106ba0d4c36d84f501ee16c442c87ed02a6048c3a281d702020f1c385884f0f7a0d9400784db03610406751847d098e05da07bc04501921b7c068864d01e6205c018835d09ea04d42948695078e141429981d509b2145c02040d1808a00c40628fbf06ea24f2062c01108a1011607980450db60402022c35b018a093c13680450aa603440648817006204ec1ba80f5874624f433040c581920d6c27a80f50a52257c06240f58192205c2b0803106b61c5c3a980f705b203d409d83a3097a198209dc76b03ee3efc33040f78e2e032440b835b113e208435a83c681e70324018835d06b61b7c27a85af0cf212ac07982371f4a04d41d48ce1090205c2064c0c906b60d7407b80811f4a1b6c08386ab086e19841068287014d0406143866081ef03dc330835b0cee18dc3a940f786b608a431b835b0452032413640d185aa1db420940c980620d6c079805900b6015409d8717038e0802018c0c906b600c407980450a761b7c3268673027603dc114805702020d0406840f780a2025404e810110321e9c25e40f389ea19e4050843f00ae1d4a064c0310dbe1934330404589ea21a438b85b10276149c3aa80c480630d7436d87011bd600c4064857d102e16a4083804512f5032606482fb019203cc33980311eaa19dc07b86a10cb205de1ae838712c103de079867706b61e9c06480311eaa07944c38c3b133d03ce06486db10a6088a064c6db1bd60d6c06480f310a620643d3826d134103ce33980c90cc103461ad86db0e0213d43738853113e206439640c980621b6c6f5835d0dbe19dc58481070c7603cc06483ff1032065a064c6df0cee00c41ae86db020e18ec6f58b0901e60d6c37380d101ee0d042f381fd02ee197a018c6db019200c4104867716123d0415842098062089476e8660806300c436d8deb1dea205c2d489cf065105c61ae81711f764aea100c56108c907f60ab838506f210120fdc56104460e8c0fb88b3232a4614831919921be0a642498b9283ef07f410041e982aa1c0447b864883af18641d441978f4e0baa0c7c8ff0059057e0948008823f021c2284113a646102203ac52d151a16f403a4111877e299a057c0af14d9040e03287c8819b) (q (ReplayFast.packedGroup 6 0xc60a8035074500b630b86e50dfe364c01686e2810724bc26a8948809b008c32b805d0c2e03541d886ff109a492c32383bd01062fdc6008c030bb20382016c6e106a6238c29440238c2e00b406a80230cae01340548349087a03ec0428bd116560cb431340a9947a185c3268263010e011c07f8c271a89021607d82c1064e0d24313404d8cae03ec011804d07721354642404d8cae03ec4d38041015200b402685a90cae03ec011861701aa0174426924b109e20ac5cb8e970b6a0c6c0428263028e1c3477084f71a5e166c6c98003054e198c17540a98c2e00b431a80d4810b13545e9404d8cae013407d4023826a00b4372804d0b52021433b89cf01c600fc0208995134e16a435181d5078a086c0118006810b01340a88041031a086c0ea404d89b6003a017c11f016900b6017804d002a02142bf86170dfe3f5c00786e5005a02a408d81ef03c248842fa919a815319d4372816b0fc2040c08a8ead03723c142564085805e15fc00a869f0c2e013433a802d0cae00bc007857f002a1bfc02e88570f5a02140aa80a902ca040a042c6170dca1bfc1c08085023636dc2a78c9282ab1b940fa85f90086368a0a5c14b18dd013602e802f0686003c42787f902ae013409ac65701f5013642b87ad109a492c42787f9009a136464e404da6e21abc26c83f3193601340d48554805f04d40708135031a006c07d802f016904d609a801b01f60174426924b109e1fe40aa815702d232740ac8c9e82d3017442787f9026a05540ab801b01f621349258169195e33044f5839482d305643d48cb082b317640204157999a32fc3d48cac82ab16841f34135826a054e3868168826b006c07d813500f205440a985c317b22d441d9869d13ba05a20a9c01b01f62d3c5eb83b30d3a362a0a8c1ed17cd051e7b588850b86359a09ac9eb0cea16ac02e884f10121fe409a8ccd197e01fc9458e81248d04d600d80fb00ba21349258b970081017602e813500564f4c070413b821a040209ad3d314761c2a099cefd122e115c463821d0be620bc201413184363d4c0e0856d0519040e372834a80a7014c081412b80a60bf2092c0531431042602981088217014c2e8410780a61a2a082c0530f71040602993c681fb014c97140f780a6310a07ac05325c903ce4a5840f214a20442b0812b1d49034654e80e4819f160c0158584819b197400d865e8193136c7ad40b3886a096406686bf0d8218a440f850e816337cc6e78dd6815b19dc02382ae815710b42bc40a18a36159204ac86b0081022e04189008113335c1d88d9a81070ef453e407f90da336a02cc5eb0df60352021c5a5064100de9618117016100d601a8323043616b4303801b0716273c7518042806b086c2d6860b0c0e147c02c8035006e006c4e78043804a001c53f867b07f250d49648f9e806f086c2d6860b0a3e016401a8bf11066112201ac5ad0436181c26284191792273c02184488047122401b8035004613e4199407d843616b40e181e307bd01ee05184dc80b707e42e085f880af079ca0b82bf0f4e00cc0be839680a7014c02b93d300b5017601f870a80af01f402b884f0106017202bc6e5109e202403d807f01120ec437280d30036213c1d8800f0552202403d807f124a2d9c02b89048113251c4a7866f003603945b389330a062262041c82b15b2020a03ec07d05ca09fa03ec05b00a601fc03e859327a5020e4aa894280bb24ec1d8890880b7016c4a740578a06015a02dc3b11249015e1da88a680a7247c1d8894c80a309340d18051027e0b04310826880a30144160818c80a34f4c426924b077a0144160834d00a60ecc63a889700820b143448c7f030e2ffa029c3bd00a20a7c0d882c500810146160834d150a15ac09240498dce069201ec3e119f500c601584f50b6200c40248ef500ae1bf401e871d1abe154201ec5b10dce014402980310b6201240e0821100ae1bf40e280a309ea216477a802b0f3a00f40ac8d4f25722624330405780560e7c2d886e700a60a1414386588093012414380570cee198202bc853009300ac27a80490afa147c38686cf0e56001c191889080931c343678841000e50341f280d90a9606ac1254031809206cc0988133010600ac27a86e700a200c437e814700ae0a14336835f047e0924176867700be01c464b4057805601240d680510062102403883e500ae11c47e64057810601240998131028e1bf40d9802b09ea1b9c336835f047e20ea018c0310cbd0146015839e80630124098802b00620e6451b40498092014401a8057006334341a0803080af13d442c8051087618fc011803518523bd401580cf0dce015c5458d4f03d64af43cd405780a213d442c843b0cb1014602484f510b200ac028805700b6112431b867711760ba40d78a0b0801016e015804900ae13d42d8809d131a0b9c50580b280af16c401586e700be0e7c029c2851f5d0146024808700be13d444980a3010e19e4a1d8ad2809300ac2d8807107423bd40678049038e0bec0ef83eb015501260d78049031d0116a1c82ee80630b5c653402b80761974015824f007600c438084f50dce01141b7824100a214ec02d8057131a014c29388590e2e01743308341265e227c148893c80bb154c3068807059223a2028c4f50dce011401d8701104a00aa022c02b00761c0427a86d70e22011402e808b1162) (ReplayFast.packedGroup 6 0x18c0248ecf00a61b94373801f002a51047504015818e1b943738445009201540488907002a25f406186530be5015631e86e50dce005475b805312fa1c4c02a89c50d6a112c76584c90d36194c07384b10d563abc7558109039207344c38ea681231b9c3728445091a01244838e99002a3adc4be86a70e263aac17782dd05ea0bcc75780c11d65012602484670dca1b9c2228090809301242338090809311847fd86e70b0a25f400a87130d6a3f0437386e50e2a08f402985ff1ed202647fb8419138a21bc4b180f91dde3c3c4c2882f034e0a74024409980a617fc7b485ef12fa005438986b51f8203a437286e7003e1c5411e848d00c21a9c23684b124de272c3fa87f30fe2102c9af83cb025611e47f18587105e07c40348099032614b42a1813d1e9e3cc44c9814c80a7034475d80d11d8e014c031c45b1d85014e06b80d11d9e018c7508ed3096a039c4be86a70e2a1b943738585088a007c2f78607091a4bc427180bb1d7e1fc475781dd00a50346068897d002a1a9c37286c50dce1b2c03080eb01be11842338091088a007c246854701aa3ffc7e0858525e212d42f78fe309c61fc417b812481a3035c37380d10dce16044b540919fda118476140638282037c06b897d002a1c4c35a86e5012209a4159806301de14dc66540ef8dca1dc40a0867b01de4afc0ec805d002a1c4c42a874d1ccd03be36286cd078a0e5c0ec4063802a25f438986b50dca024413482c10566018c76984611ffd018e03181db0a6a25f435380151f823b1c7d080e7096a0bd414d80fc8123035c4be80150e261ad433d86e501de03cc06186531daa0ba407f82070866024429a8fc1053a3b1a07fcf8f0a6a3e1a079c1410dca197400a87130d6a19ec37286990d36194c07988d5176e2d545dc8b39077e2eb44578a7281e71b9c0798b9908fe2f12079c6c50d9a1b9c0ec8397078a4afc5cd8119178d03be4be80150e261ad437286e7018e194c0618b9d17422e545cf8ba3085e21da073c01501d603c475b40d78e2a154c30186e71295030e06180d71d560a6c7ba40d7853a2d5a061c0151d6e3dec14c8f96809300547e08fe31ed20fd477740158186005402486e50dce19844db82691d56081c61080d18b023b3a00ac6e5058209a4160801501861b9433086b10d4e197402486c90d8a1b9c74c8eab1dae081c25b84331d761954763830900ce117ca0a8ec51d9e19f41fc8ea70afe123475f80ef03a217bc182810a81870124373846108d216047fd401581a20b04061830700921c5437380d71d8a182c00a82d31f19035e07f80490dce3dfc7ea856f121627aa068c6e700921602061c0c308c23acc1658eaa81873e1c1658fb28093012406386e50d92203435886608093035c06183ef018e1b343658653019601244318101066203441fc80f301ce3c6c0b18eff0dca1b9c519887481cf1b9c073816d02ce3be47988f3b1e5604e42608305039e066c0828785082a082a079c0c70d96218c06f80c30e2a1b943738ea11d4e2c9409c8f090cc2231c2c240d181e63c9a024c0d701861b941c080491efe017c134404981ae0e0406180c70ca61b94127805f0cc20124103867d01a204ca080c3ff07fa2ef207fc6e504d2104206bc39f1f9e118475d40c381ae030c4db897c8187030c1cd86e504d23dfc0cc825b1a7a10cc1e68fca8187047406140d78d8a1b3406b830b06123e8a06bc97d136e4a6c37282690e2a0e8c493883f1ec2066406b839c81e73aec0b38f6081c732941d88d6c81af059c0b982051e4e3f544a085430c0d03562308fce81a31b941c083890a863dfc7ee8fcb1fb21c6c21940c78dca1972062c0d10762032400740ad89d216ec1ac8f02815301e41c5817f273a0d4405640a79d9a03ea04dc1271aa61cfc11d808582960edc1e140838c6e159203bc2e1027d01d66b583b11945011e03582d4806f168c27b92c3022e00dc0c88178808701d4546861f160d00d601080c4805f1144010c01b0cee1b9476e802f006a0044010804700ee00f4021841a80ef19dc1a08076808f19dc1a086b5005e011c6da809b103606d431b84a4808f19dc37280470e32038c008801b026e0af2010c67706821ad401a801100361b940638021008e1c64021c137019e0f22010cdbb104200840538044806b19dc1a086b50cae035c1b68632805f00bc372870d07163434021801b0b0a04e4079402f871600bc686801b07f60e7c1be813913ca032a017c38b127a19dc1a0801b24fe206435a86570d4900b617a80f6804703c425a8100800b04ec1ec40038046000c0dd80230762008c01680050cae000c02e884f0ff2215c2d980870cea1b941de802f150a2fdc525928b01c2048c2128697033a04c407240058006008c02e884f0ff20ec401a8d63000a3592026c3b102bd00d6011805d109e0ec400187f90cae13546bf87a91b1900b6001802300ba213c3fc83b11aee12843b3800589ce25b400440038006063401183b1005a00142d785a901ca195c54e402d80ba213c4048a3d1262251449a892f10ba170c4a840058c2e03541318003049e008c37f805d109e1ef436a802d0db61c34002805d076200fc42a87a302220a84139805d076221341df8ac115861c8456840038b62013400880870c2e0354131802300ba213c3de824f0762020c36a802d04c61b542d882850c6e)))) (q (q (ReplayFast.packedGroup 6 0x13c0878245159a34342664033877e0122009c049076201240ec805d109e004c091862504b2011402f802b16de00cc009812303b2012402e884f0c22189400c884d0dda13bc02b40338092076402e884f0026048c02786248027076402e884f00922074019825900ce0124019825900be004c5bc8611009209640ec804500562dbc272804903b2017442686ed00af0d843b24033808a076402e884f0092017c019881d00ad00ce2d78679014601bc0ad84ad006610943a9824f0bed01be05185af103a19e40918625095a1094799804e80cf10947998b7880bf076402e884f0ff200642cb8049105620740228d7d1b061ba408784cc80af3bac2094051884a17da027c25916f101260ec805d10aa011433c804100920ddc0ec8041008a19e407d8e0d00ba0104022884f103a3ccc2128017049e20ac308866b0a0d01260ec805d109e207400b824f1056010402286111e6610943358450808b01140a488eb008b02d4035805d109e20743108eeb086602d4035805d109e2074775824f1e66109410b882b027e012402883bd1dda011430240498092006405a806b00ba213c40e8eeb042e213492588090c4222041da806f009e049c1d888970ede2cac46e83a7030e163430e404f842e02d4035805d109e2074775824f027e19c479984250b6612ac6098075009205bc15c86050d6e0cf493a84c510261a241098257017a20ca024c217016a01ac02e884f103a3bac127813f0ce201ec0c6404588da0aac5a3402980521c3c02282e9282e0bbc04e8ad305820fbc34982850ba6019417a939b00921a1c20380f1161a037407a40498e1a0fbc1fd8143000e121c23e8ea301e23df425780f4808b00a40248337008901261a08339005200f405182d903160cdc02f87290b9e1c3436786d90ef2012476d8c4d08ee135c0b085510b2101263bc8729045e1c3400c84870fa611f423d87ef09121a1425782830d021d0420580670bea013c17f818301c90116388870f0ea615b40e14029850a015c024800700520fdc2bb40298052001c388870d0e1e0114175888d12ee056a014c71107fe0b8401481c280931c44386803d05820fbc1fd846307f2319c0468687012e0b6c34985d304064c5c0c58b0d01e213ec39480490d4e12d407b40498466080c38686d90ffa20042578c0d0092053a02bc021010e031401ec5ad04363ba401e89cf071601f405480970ef2072c02b82e11d2a1a4c58684fb0571015e2d6803d139e1b5c33b863b010e3ba4010838b00fa02a4609821b01960a141fc808d02ba0ba439283e100ae0e440e0405f8e1a3a8c1c1403d8b5a024404a80971dd2086c16083ef073e017c9ce8113011a00f4257802d01061982016c6610ef2072c34985d304061a9c076802c812b16b474a828505c6009a048c12d0cc101d63388026803f01d45ee805d109a492c1b380911b6624e433f86e91d2e190438f85c107e20bdc00f4091876a0ec455183b101220c6c74b8cee8123028c33c804505de027c13a8230811719e42d5802681131aa43f14015802a107a041c0151ef101fe00a899480f70054281404b802a012a03bc0151435018e00a835680b300541684055802a3d4a029cad112ba2b22024c3b111e900d609482c3101d00361cf800d0106011a013c0150e310036023808f00920164023808f0092021c01a800d004b0d3426d8de6801b0054038808f0cea3d4c10d89950db21b3c36b86db00321464212802700a611ec15c8007004a200456e8589001a1952029c56f016d0126023808f009205ec01a865e8093011c04780490ade00d433a8fef084a1c2c42787f91e06006412e8153011d01260578a03008e023c0248a2f00f2232a024c0350fee011c01a804900a61f6465f4053811e1a740ca84db200a01e45fa40498082023c1df8b21077a25bc03c84db162900d6023834f006a011e038806b008e37440244047808e014c0358055073e2254142806300620a1c05c8583028a0292031c4450b0a1d7a02ac015073e0a1450d4053808e014c02a85ad0436018c091893f00ee4e741e288291fe9018e023805327a6213c3de8055009201ac1d88d1107ba218202ac0150b5a086c33c807b1436028c6708e170ada09b43a94053809201ac6924049802a01ac3308049008e01044ff804b025a1c3401c80a30032122404984731945012600a8cef27a62134925800f00920d04339836b00321c3438c85a509a6328a024ccef27a6213492588c3001e33bc4ff8015068219cc1b585030031007e1ec810d0045006600f80190759007e1d783b718e9006602480190c7a188432e4019803201540de804900d60174427881d003e014c09f824f1dd639f473b8e13030e048471a405380a606f4024806b00ba213c415881d00fe1ba400f810f012900660298055037a0124035805d109e20ac40e807f0dd2007c6698cd7030e32c400c87e5193e043c0204053837a0124029806a80ab1a9c10b804880a70174427881d0b3a3bac4b8801680930124045801f010e014c03183b100a9018e0de807f27a6213492586e9003e010464f84d91d2e34cc18e800e80ab06f403f80530cee007c02a801504363d4c0ea89dc80ab007c043802100aa313c707405589aa014e0108088809336541d88cd0803f007c1d88826803f2b0c1df8c74802b0054234801508be3b1a00ac0491d8e) (q (ReplayFast.packedGroup 6 0x197434c8041004e4d8c01c8bc90fa501061cf80a112f500561da80148003000443d403f800204ba01dc0011ec900de0008d26806b000413840338002325a017c00107a50096000846480470004245401f8002269200dc0011021005e0008caa802b000464040138002371a008c0011ae500360008d8080170004555400980022d6a002c0011731000e05f80018016000432b80050012002c000800d000600ec01240018012004c005800100220064006800b0002001402e8127109a492c00a8017010e006c1d88a9c802f038444b835507620ef4477801680030004004800b07a20004005801f06e2023a00fc00900160dc401b40018a120064011800d00ba215c3d6884d24960d9c004801f07de00140058015031a0b0401d803f024e1dbc44b8d0b096e016c182800080470634006805d109a492c004801f000a002c010803b008619041aa83b100a62b2a004c0090019005e02083bd1801002600280090a0a008c00484db0a65002600280230012011c0074009801600540028023008a00cc02e884f150a0024127808f0cea038442a879910121fe412a834d06c60ec4056802f0d5a2fdc00c8617002e018a004c05d109e049c02383b1006a0022023c4db01a500ce02e884f010e023c1278127019603241d8803518e213646b1401b81a6010426c8033003501160028a2e802f169c0028189001619d404384411fde17ac00b40338756038a017c7f9150a142c35e86b901c2379c5ff80db07560104044880e8047007c0058021069d007e00f800b0022007c005802f0169007e002800b016a356c2288087003e003c26c8084803f021c1d883b701ca13646a6401b865632b2002c01b000a1424002803d0a79006e00280e0802f18bc32f8edf258601640014005800a063400580050036007c00b8412803f1e0c07d40178016006c0028677002e01e4047801f04c63a5c33f81d506361b4441087410fbe128200fd3d3109e01fc00c882b0dd214cc2098e970cfe075418d86d10a3a0a9c3ab925d052d005e22880058016006c00a8005002e00f46ad803d1a7e067c26a804a802f001401193d3109a492c3748015002e23ac0cf8e971a66135418e8c08800b005400f8005002f1a740a44005803e002c0438017002a001410d81d511d500169e9884d249600145cb8eb4800b00cc03883670032171c2e282cd033e3a5c4728bd1065e0c7c1d8800480674f4c426924b0dd234cc166401f8016006c043801e8047002c00d801f9b3203ea00bc1530015004e00983710015004e2d1870d0016273c005801300220094009800b011e1c3400b8817001a000c06640178c720152009c00b006e023a005c01700260b52000c1ff27a621543d18013077e0ed41ec87cd28c61e4c083806500c2000400582610541005e009801700820ec46d64017802a005c0118045008e00cc0098049076236bc00f80e48093004c069800f003f136400f40338026086c01e803312aa07546904045802634a2019c0131b5a36bc34e8bfc8047004c7888015002e008c00980a7033e1e92011c6e9002e01c402e884d24960d9c00980151bde255c6f88e971a662e5c18f81dd0046043401983d8802f004c6a98013002e00f45ee4033875e004c6a44017808e00cc00b805d109a492c3398013068201ec093801906d634a2019c01317b9005e0098d52802b004c0228b75008a0da400b8045002a0ec45b580110065011600a804515c6004426d8d2c808b004c5aa403389b234b200bc087165d00567af8015001e2cbc5a3803d0a2100567af83b1165e0da401e80e4802701240ec805d109e20740098015009e158200ac1d900ba213c40e80490a92004c127813f0066005c2d8804510b6145404081d90dc21b64369801309ee005427a803f00ba213c40e80491a7e123c7994045802e00cc127804500ae19cc27b81d900ba213c4158019009218840288d3f0c223b8c15382530cb609441374057802e1b644298032802f1884023801700ae0174427881d00920a0412c8f5e802f0174427881d0c5610940198eeb00ae005c3128cf10905015e009813f00920174427881d009f093c2a4404980ae01ac02e884f103a004c09f824f1dd60122014c029050d012e1e18c8480670764027804b00661f9400440338066015e009808480a3004c09f404b809e012c02e884d2496213c415801300a2015c374805f00ce0ebc6e58d33074a346a033c3af1b91017e02e884f086a04840df405780a24fbc028801300ba213c40e86211e660ebc058405192aa0174427881d002601b2025c05d109e2074025824f1dd600cc69f404f80661cfa025c04500261584019804f0996012a027c0130066188404d404992aa35ba019c05d109e004c09f824f0bee02ac1d88e0a802701240ec805d109e0114009805100660ec46c58031009e35f421785f6806700cc02893d90091014602483bf03b20174427882b0c22011440e8eeb049e3ccc212866b1e6a004c0288abf00562b02028c3b10091004e02481d900ba213c415881d008a00cc02b80130c223ccc7758425049e19ac24b40138092076402e884f036e076402e884f0ff2126c00980490246014202bc1d900ba213c3fc849b0026012440e805702460a8c028c3b11afa013c0288b1a80af00cc0ec805d109e1fe424d86ed00261694024882b103a011433c86250762) (ReplayFast.packedGroup 3 0xd0433986b50cf6008401f82a70f86000a002c007004200fc33980cb0b0a252c34f80270032006c09c903f00e6002400287b3085e093c89c81b5093e111200cc673000e252c2c2869f004e032c010807711e2007c85a80730069001e6868029003200ac00385e30046032c067855d0a6201cc8624007805200640158d0d068200841f786730582386c00383e300d20a143948c3707f60dec25a802c8033343402080191c35001e00388e10e9216542a24019800618cc01c801906820fbc33986a70582036400e8bc3050a1a4c2e9809307f60bd4032847501e21a1c07b40419a1a00641a080210ce618cc35a831904be))) (q (ReplayFast.packedGroup 2 0xf4003808701ca1364008400f804a00c4017400b807a0092003c007006d0026004800701a500262898009002e001c012803301a600f426c800e8013021c00a800a800b00140174007805e00cc002c0050012022c01e8007003604e423b40098042001c222801f000a00f400485d704ea083c00d8fb88013) (q (ReplayFast.packedGroup 1 0x60018001087a003c3274003800a1982000c02f0012009400083b1009a0032000c03b005e001c1d880130002005401f80b30022060400140158066) (ReplayFast.packedGroup 0 0x33005e002c00080050189)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39868 : (runProg 6 (evenMask 217) (s39868,get4 s39868 0) p39868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h40 h64 h68 h76 h84 h90 h93 h99 h100 h104 h116 h117 h124 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s39868 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3715,(R Z6644 u99 99),(R u1 Z3 1)⟩,⟨Z774,(R (R Z4812 u76 76) u127 127),Z7708,Z774⟩,⟨(R Z1653 u94 94),(R (R Z5231 u93 93) u117 117),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2493,(R Z5651 u127 127),Z2493,Z2493⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z3986 u76 76) u90 90),(R Z6810 u68 68),(R u71 (R u65 Z221 65) 71)⟩,⟨Z940,Z4924,Z940,Z940⟩,⟨Z1902,(R (R (R Z5338 u90 90) u93 93) u124 124),Z1902,Z1902⟩,⟨Z2828,(R (R Z5834 u117 117) u127 127),Z2828,Z2828⟩⟩,⟨⟨(R u1 Z395 1),(R Z4274 u90 90),Z7023,(R u1 Z395 1)⟩,⟨(R u7 Z1146 7),(R Z5020 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2125 121),(R (R Z5416 u90 90) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3060 121),Z6112,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z615,(R Z4644 u124 124),Z7398,Z615⟩,⟨Z1375,(R Z5116 u84 84),Z1375,Z1375⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R Z5549 u93 93) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨Z3449,(R Z6364 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3780,(R Z6723 u68 68),(R u65 Z22 65)⟩,⟨(R Z806 u76 76),(R (R Z4836 u76 76) u124 124),(R Z7763 u28 28),(R Z806 u76 76)⟩,⟨(R u65 Z1704 65),Z5268,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,(R Z5746 u127 127),Z2560,Z2560⟩⟩,⟨⟨Z292,(R (R Z4042 u76 76) u124 124),(R (R (R Z6841 u28 28) u68 68) u99 99),Z292⟩,⟨(R (R Z994 u28 28) u52 52),(R Z4945 u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1969,(R Z5366 u90 90),Z1969,Z1969⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z5962 u68 68),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z436,(R (R Z4308 u90 90) u124 124),(R Z7118 u28 28),Z436⟩,⟨Z1193,(R Z5051 u117 117),Z1193,Z1193⟩,⟨Z2180,Z5435,Z2180,Z2180⟩,⟨(R (R Z3234 u61 61) u64 64),Z6184,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u30 Z655 30),(R Z4726 u127 127),Z7457,(R u30 Z655 30)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R Z5163 u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u126 Z2377 126),(R Z5566 u93 93),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3510,(R Z6422 u99 99),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,(R Z6745 u68 68),(R u1 Z38 1)⟩,⟨(R u65 Z847 65),(R Z4870 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1757,(R Z5294 u117 117),Z1757,Z1757⟩,⟨Z2626,(R Z5773 u127 127),Z2626,Z2626⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4126 u84 84) u90 90),(R (R Z6868 u68 68) u99 99),(R u71 Z319 71)⟩,⟨Z1076,(R Z4970 u93 93),Z1076,Z1076⟩,⟨(R u7 Z1996 7),(R Z5382 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2947 57),(R Z5996 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z493,(R (R Z4406 u93 93) u117 117),(R Z7157 u99 99),Z493⟩,⟨Z1223,(R (R Z5071 u84 84) u124 124),Z1223,Z1223⟩,⟨Z2221,(R Z5493 u127 127),Z2221,Z2221⟩,⟨Z3353,Z6240,Z3353,Z3353⟩⟩,⟨⟨(R Z701 u94 94),(R (R (R Z4752 u76 76) u84 84) u90 90),Z7535,(R Z701 u94 94)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5186 u84 84) u127 127),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2411,(R (R (R Z5583 u93 93) u117 117) u127 127),Z2411,Z2411⟩,⟨Z3569,(R Z6506 u99 99),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3880,(R Z6782 u68 68),(R u7 (R u1 Z89 1) 7)⟩,⟨Z889,(R Z4904 u84 84),Z889,Z889⟩,⟨(R u40 (R u36 Z1825 36) 40),(R Z5317 u90 90),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u124 124),(R Z5801 u127 127),(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u124 124),(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u124 124)⟩⟩,⟨⟨(R u7 Z336 7),Z4194,(R Z6939 u99 99),(R u7 Z336 7)⟩,⟨Z1114,(R Z4989 u124 124),Z1114,Z1114⟩,⟨(R u40 Z2050 40),(R (R Z5399 u90 90) u117 117),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u121 Z2963 121),Z6044,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z547,Z4530,(R Z7254 u28 28),Z547⟩,⟨(R u30 Z1293 30),(R Z5091 u84 84),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2249,(R (R Z5520 u93 93) u127 127),Z2249,Z2249⟩,⟨Z3413,(R Z6310 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4784 u76 76) u90 90),(R Z7614 u99 99),(R u71 Z736 71)⟩,⟨Z1584,(R (R Z5204 u90 90) u117 117),Z1584,Z1584⟩,⟨Z2440,(R Z5628 u117 117),Z2440,Z2440⟩,⟨Z3656,Z6572,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3735,Z6700,(R u1 Z7 1)⟩,⟨Z780,(R (R Z4817 u76 76) u93 93),(R (R Z7734 u28 28) u99 99),Z780⟩,⟨(R (R Z1658 u94 94) u128 128),Z5236,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z5715 u124 124),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩⟩,⟨⟨Z247,(R Z3997 u76 76),(R (R Z6819 u28 28) u68 68),Z247⟩,⟨Z958,Z4930,Z958,Z958⟩,⟨(R Z1922 u117 117),(R Z5343 u90 90),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2836,(R Z5846 u127 127),Z2836,Z2836⟩⟩,⟨⟨(R u1 Z402 1),(R Z4291 u90 90),(R Z7046 u99 99),(R u1 Z402 1)⟩,⟨(R u71 Z1161 71),Z5029,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5421 u93 93),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6128,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z623,Z4650,Z7412,Z623⟩,⟨Z1384,(R Z5124 u84 84),Z1384,Z1384⟩,⟨Z2310,(R Z5553 u93 93),Z2310,Z2310⟩,⟨Z3471,(R Z6376 u99 99),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3789,(R Z6731 u68 68),(R u65 Z26 65)⟩,⟨(R Z810 u76 76),(R (R Z4857 u76 76) u124 124),Z7791,(R Z810 u76 76)⟩,⟨(R u36 Z1715 36),(R Z5276 u127 127),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z5752 u124 124) u127 127),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z296,(R Z4067 u93 93),(R (R Z6847 u28 28) u68 68),Z296⟩,⟨Z1027,(R Z4949 u90 90),Z1027,Z1027⟩,⟨(R Z1974 u104 104),(R Z5370 u90 90),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u40 Z2888 40),(R Z5972 u68 68),(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨Z456,Z4342,(R (R Z7130 u28 28) u99 99),Z456⟩,⟨Z1198,(R (R Z5056 u124 124) u127 127),Z1198,Z1198⟩,⟨Z2187,(R Z5441 u124 124),Z2187,Z2187⟩,⟨Z3320,(R Z6196 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u30 Z664 30),(R (R Z4735 u76 76) u90 90),(R Z7473 u99 99),(R u30 Z664 30)⟩,⟨(R u30 Z1455 30),(R (R Z5170 u84 84) u124 124),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u126 Z2386 126),(R (R Z5570 u93 93) u124 124),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3521,Z6448,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3840,(R Z6751 u68 68),(R u1 Z42 1)⟩,⟨(R u65 Z854 65),(R (R Z4875 u76 76) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1761 u100 100),(R Z5302 u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2634 u52 52),(R Z5781 u124 124),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4145 u84 84),(R Z6891 u28 28),(R u71 Z324 71)⟩,⟨(R u30 Z1081 30),(R Z4974 u93 93),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u71 Z2023 71),(R Z5387 u90 90),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2951 121),(R (R Z6004 u68 68) u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z503,(R Z4412 u93 93),Z7198,Z503⟩,⟨(R Z1230 u84 84),(R (R Z5075 u84 84) u90 90),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2237 u99 99),(R (R Z5505 u117 117) u127 127),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3372,(R Z6256 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z705,(R (R Z4762 u76 76) u84 84),Z7563,Z705⟩,⟨Z1557,(R (R Z5191 u84 84) u127 127),Z1557,Z1557⟩,⟨Z2418,(R Z5604 u117 117),Z2418,Z2418⟩,⟨Z3598,Z6532,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3895 u76 76),(R Z6787 u68 68),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4908 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u40 (R u36 Z1836 36) 40),(R Z5324 u90 90),(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5815 u127 127),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),Z4218,(R Z6961 u28 28),(R u7 Z340 7)⟩,⟨(R Z1124 u94 94),Z5004,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2089 57),(R (R Z5404 u90 90) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3019 57),Z6060,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z553,Z4554,(R Z7274 u99 99),Z553⟩,⟨Z1353,(R (R Z5102 u84 84) u93 93),Z1353,Z1353⟩,⟨(R u36 Z2253 36),(R Z5535 u93 93),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3424,(R Z6322 u99 99),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4789 u76 76) u90 90),Z7639,(R u71 Z745 71)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5208 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2451 u127 127),Z5633,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3668,Z6592,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3756,(R Z6715 u68 68),(R u1 Z13 1)⟩,⟨Z787,(R (R (R Z4822 u76 76) u93 93) u117 117),(R Z7742 u28 28),Z787⟩,⟨(R u1 Z1672 1),Z5241,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2512 57),Z5727,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z270,(R Z4014 u76 76),(R (R Z6829 u28 28) u68 68),Z270⟩,⟨(R Z967 u84 84),(R Z4936 u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 Z1928 40),(R Z5347 u90 90),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2840,(R Z5850 u124 124),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4299 u90 90) u117 117),(R Z7072 u28 28),(R u65 Z418 65)⟩,⟨(R u71 Z1169 71),(R Z5034 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5425 u93 93),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3198 126),(R Z6144 u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4670 u127 127),(R Z7437 u99 99),(R Z646 u93 93)⟩,⟨Z1390,(R Z5145 u84 84),Z1390,Z1390⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5558 u93 93) u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3489,Z6392,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3808,(R Z6735 u68 68),(R u65 Z30 65)⟩,⟨(R u1 Z819 1),(R Z4862 u76 76),(R Z7800 u99 99),(R u1 Z819 1)⟩,⟨(R u36 Z1727 36),(R Z5283 u124 124),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨Z2596,(R Z5760 u127 127),Z2596,Z2596⟩⟩,⟨⟨(R u7 Z308 7),Z4086,(R (R Z6856 u68 68) u99 99),(R u7 Z308 7)⟩,⟨Z1046,Z4953,Z1046,Z1046⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5374 u90 90),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u116 Z2911 116),(R Z5980 u68 68),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z473,(R Z4388 u93 93),(R Z7138 u99 99),Z473⟩,⟨Z1203,(R Z5060 u84 84),Z1203,Z1203⟩,⟨Z2198,(R Z5460 u117 117),Z2198,Z2198⟩,⟨Z3326,(R Z6206 u99 99),Z3326,Z3326⟩⟩,⟨⟨Z682,(R Z4742 u76 76),(R Z7505 u99 99),Z682⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5177 u84 84) u127 127),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u126 Z2393 126),(R (R Z5575 u93 93) u124 124),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3534,Z6464,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,(R (R Z6757 u68 68) u99 99),(R u65 Z66 65)⟩,⟨Z868,(R Z4883 u76 76),Z868,Z868⟩,⟨(R u36 Z1767 36),(R Z5307 u117 117),(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R u116 Z2643 116),(R (R Z5785 u117 117) u127 127),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4154 u84 84),Z6903,(R u71 Z328 71)⟩,⟨(R u30 Z1090 30),(R (R Z4978 u93 93) u127 127),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u40 (R u36 Z2036 36) 40),(R Z5391 u90 90),(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨(R u121 Z2955 121),(R Z6016 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z519,(R (R Z4420 u93 93) u127 127),(R Z7208 u99 99),Z519⟩,⟨(R Z1234 u84 84),(R (R Z5080 u84 84) u90 90),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2241 u99 99),(R Z5512 u93 93),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3378,(R Z6268 u99 99),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4768 u76 76) u90 90),Z7584,(R u7 Z714 7)⟩,⟨Z1566,(R Z5195 u90 90),Z1566,Z1566⟩,⟨Z2426,Z5609,Z2426,Z2426⟩,⟨Z3611,(R (R Z6544 u28 28) u99 99),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3939,(R Z6795 u68 68),(R u36 Z160 36)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4914 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1877,(R (R Z5330 u90 90) u93 93),Z1877,Z1877⟩,⟨(R u126 Z2812 126),Z5820,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4242,Z6988,(R u40 (R u7 Z344 7) 40)⟩,⟨Z1129,Z5009,Z1129,Z1129⟩,⟨(R u57 Z2097 57),(R (R Z5408 u90 90) u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3029 57),(R Z6076 u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z561,(R Z4582 u124 124),(R Z7300 u99 99),Z561⟩,⟨(R Z1363 u28 28),(R (R Z5107 u84 84) u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u36 Z2257 36),(R Z5539 u93 93),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3430,Z6340,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4793 u76 76) u90 90),Z7674,(R u71 Z751 71)⟩,⟨(R u30 Z1608 30),(R Z5222 u93 93),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u40 Z2459 40),Z5640,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3689,Z6616,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R Z6719 u68 68),(R u1 Z18 1)⟩,⟨Z799,(R Z4830 u76 76),(R (R Z7750 u28 28) u99 99),Z799⟩,⟨(R u65 Z1692 65),(R Z5245 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),(R Z5731 u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z288,(R Z4026 u76 76),(R Z6835 u68 68),Z288⟩,⟨Z973,(R Z4941 u90 90),Z973,Z973⟩,⟨Z1955,(R (R Z5351 u90 90) u127 127),Z1955,Z1955⟩,⟨Z2857,(R Z5954 u68 68),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z427 65),(R Z4303 u90 90),(R Z7088 u99 99),(R u65 Z427 65)⟩,⟨(R u71 Z1175 71),(R Z5040 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2171,(R (R Z5429 u93 93) u124 124),Z2171,Z2171⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6172,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4704 u124 124),(R Z7447 u28 28),(R Z651 u93 93)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5155 u84 84) u124 124),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2342,(R (R Z5562 u93 93) u117 117),Z2342,Z2342⟩,⟨Z3501,Z6408,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3824,(R Z6740 u68 68),(R u65 Z34 65)⟩,⟨(R u1 Z828 1),(R (R Z4866 u76 76) u124 124),(R Z7822 u99 99),(R u1 Z828 1)⟩,⟨Z1744,(R Z5288 u117 117),Z1744,Z1744⟩,⟨Z2605,(R Z5767 u127 127),Z2605,Z2605⟩⟩,⟨⟨(R u7 Z315 7),(R Z4116 u124 124),(R Z6862 u68 68),(R u7 Z315 7)⟩,⟨(R Z1072 u117 117),(R Z4965 u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1990 7),(R (R Z5378 u90 90) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2940 57),(R Z5988 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4397 u93 93),Z7148,(R (R Z489 u76 76) u90 90)⟩,⟨Z1210,(R Z5066 u84 84),Z1210,Z1210⟩,⟨Z2210,Z5483,Z2210,Z2210⟩,⟨Z3339,Z6224,Z3339,Z3339⟩⟩,⟨⟨Z691,(R Z4748 u76 76),Z7518,Z691⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5182 u84 84) u127 127),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2403,(R (R Z5579 u93 93) u124 124),Z2403,Z2403⟩,⟨Z3548,Z6484,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,(R Z6771 u68 68),(R u65 Z70 65)⟩,⟨Z879,(R (R Z4888 u76 76) u127 127),Z879,Z879⟩,⟨Z1791,(R (R Z5312 u124 124) u127 127),Z1791,Z1791⟩,⟨(R (R u116 (R Z2713 u100 100) 116) u124 124),(R Z5795 u127 127),(R (R u116 (R Z2713 u100 100) 116) u124 124),(R (R u116 (R Z2713 u100 100) 116) u124 124)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4182 u84 84) u124 124),(R Z6922 u28 28),(R u71 Z332 71)⟩,⟨Z1105,Z4983,Z1105,Z1105⟩,⟨(R u40 Z2044 40),(R (R Z5395 u90 90) u124 124),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u121 Z2959 121),(R Z6028 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4467 u127 127),(R Z7238 u28 28),(R Z540 u76 76)⟩,⟨(R u57 Z1248 57),(R (R Z5085 u84 84) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2245,(R Z5516 u93 93),Z2245,Z2245⟩,⟨Z3386,Z6296,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z722 7),(R Z4777 u76 76),(R Z7598 u99 99),(R u7 Z722 7)⟩,⟨Z1574,(R Z5200 u90 90),Z1574,Z1574⟩,⟨Z2431,Z5617,Z2431,Z2431⟩,⟨Z3645,(R Z6558 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z3978 u76 76) u84 84),(R Z6802 u68 68),(R u7 (R u1 Z195 1) 7)⟩,⟨Z922,(R (R Z4919 u84 84) u124 124),Z922,Z922⟩,⟨Z1893,(R (R Z5334 u90 90) u93 93),Z1893,Z1893⟩,⟨(R u126 Z2818 126),Z5829,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R Z4261 u90 90),(R Z6997 u28 28),(R (R Z386 u68 68) u104 104)⟩,⟨(R u7 Z1139 7),Z5013,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),(R (R Z5412 u90 90) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3033 57),Z6102,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z572 u28 28),Z4610,Z7366,(R Z572 u28 28)⟩,⟨Z1370,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1370,Z1370⟩,⟨Z2261,(R Z5544 u93 93),Z2261,Z2261⟩,⟨Z3443,Z6356,Z3443,Z3443⟩⟩,⟨⟨Z762,(R (R (R Z4797 u76 76) u90 90) u124 124),(R Z7693 u28 28),Z762⟩,⟨Z1637,(R Z5227 u93 93),Z1637,Z1637⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5645 u124 124),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3708,(R Z6632 u99 99),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3716,(R Z6652 u99 99),(R u1 Z4 1)⟩,⟨Z775,(R (R Z4813 u76 76) u93 93),(R Z7714 u99 99),Z775⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5232 u93 93),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2501 u104 104) u128 128),(R (R Z5652 u124 124) u127 127),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z3993 u76 76) u93 93),(R (R Z6811 u68 68) u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨Z941,Z4926,Z941,Z941⟩,⟨Z1919,(R (R (R Z5339 u90 90) u93 93) u127 127),Z1919,Z1919⟩,⟨Z2830,(R Z5836 u127 127),Z2830,Z2830⟩⟩,⟨⟨(R u1 Z396 1),(R Z4278 u90 90),Z7033,(R u1 Z396 1)⟩,⟨(R u7 Z1148 7),Z5021,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),(R (R (R Z5417 u90 90) u124 124) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3069 u124 124) u127 127),Z6116,(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨Z618,(R Z4645 u127 127),Z7400,Z618⟩,⟨Z1378,(R Z5120 u84 84),Z1378,Z1378⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R Z5550 u93 93) u127 127),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨Z3452,Z6368,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3782,(R (R Z6724 u68 68) u99 99),(R u65 Z23 65)⟩,⟨(R Z807 u76 76),(R (R Z4837 u76 76) u127 127),(R Z7765 u28 28),(R Z807 u76 76)⟩,⟨(R Z1706 u99 99),Z5270,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z5748 u117 117) u124 124),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z293,(R (R Z4046 u76 76) u127 127),(R (R Z6842 u28 28) u68 68),Z293⟩,⟨(R (R Z995 u28 28) u52 52),(R Z4946 u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R Z1971 u104 104),(R Z5367 u90 90),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2876 u127 127),(R Z5964 u68 68),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z440,(R (R Z4310 u90 90) u127 127),(R Z7121 u99 99),Z440⟩,⟨Z1194,(R (R Z5052 u117 117) u124 124),Z1194,Z1194⟩,⟨Z2183,Z5436,Z2183,Z2183⟩,⟨Z3317,Z6188,Z3317,Z3317⟩⟩,⟨⟨Z657,(R (R Z4732 u124 124) u127 127),(R Z7461 u99 99),Z657⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R Z5164 u84 84) u127 127),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u126 Z2380 126),(R Z5567 u93 93),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3512,(R Z6424 u99 99),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3833,(R Z6747 u68 68),(R u1 Z39 1)⟩,⟨(R u65 Z849 65),(R (R Z4872 u76 76) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1758,Z5295,Z1758,Z1758⟩,⟨Z2629,(R Z5777 u124 124),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4127 u84 84) u90 90),(R Z6870 u68 68),(R u71 Z320 71)⟩,⟨Z1077,(R Z4971 u93 93),Z1077,Z1077⟩,⟨(R u7 Z1997 7),(R Z5383 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5998 u68 68),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z496,(R (R Z4407 u93 93) u117 117),(R Z7181 u99 99),Z496⟩,⟨Z1224,(R (R Z5072 u84 84) u127 127),Z1224,Z1224⟩,⟨Z2222,(R Z5499 u117 117),Z2222,Z2222⟩,⟨Z3355,Z6244,Z3355,Z3355⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4754 u76 76) u84 84) u93 93),(R Z7539 u99 99),(R Z702 u94 94)⟩,⟨(R u30 Z1521 30),(R (R Z5187 u84 84) u117 117),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2413,(R (R Z5584 u93 93) u124 124),Z2413,Z2413⟩,⟨Z3570,(R Z6508 u99 99),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3881,(R (R Z6783 u28 28) u68 68),(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,(R (R Z4905 u84 84) u90 90),Z897,Z897⟩,⟨(R u36 Z1827 36),(R Z5320 u90 90),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2735,(R Z5810 u127 127),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z337 7),(R Z4200 u93 93),(R Z6949 u28 28),(R u7 Z337 7)⟩,⟨Z1118,(R Z4990 u127 127),Z1118,Z1118⟩,⟨(R u40 Z2054 40),(R Z5400 u90 90),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u121 Z2964 121),Z6048,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z548,Z4542,(R Z7258 u99 99),Z548⟩,⟨(R u30 Z1305 30),(R Z5094 u84 84),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u36 Z2250 36),(R Z5532 u93 93),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3415,(R Z6312 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4785 u76 76) u90 90) u93 93),(R Z7615 u99 99),(R u71 Z739 71)⟩,⟨Z1585,(R Z5205 u90 90),Z1585,Z1585⟩,⟨(R Z2448 u127 127),Z5629,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3663,(R Z6574 u99 99),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3738,Z6708,(R u1 Z10 1)⟩,⟨Z782,(R (R Z4818 u76 76) u93 93),(R Z7737 u28 28),Z782⟩,⟨Z1659,Z5238,Z1659,Z1659⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z5716 u127 127),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩⟩,⟨⟨Z267,(R Z3998 u76 76),(R Z6821 u68 68),Z267⟩,⟨Z961,Z4931,Z961,Z961⟩,⟨(R Z1923 u117 117),(R Z5344 u90 90),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2837,(R Z5847 u117 117),Z2837,Z2837⟩⟩,⟨⟨(R u1 Z404 1),(R Z4295 u90 90),Z7049,(R u1 Z404 1)⟩,⟨(R u71 Z1163 71),Z5031,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5422 u93 93),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6132 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z625,Z4654,(R Z7416 u99 99),Z625⟩,⟨Z1386,(R (R Z5126 u84 84) u127 127),Z1386,Z1386⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5555 u93 93) u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3472,Z6380,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3803,(R Z6732 u68 68),(R u65 Z27 65)⟩,⟨Z811,(R (R Z4858 u76 76) u127 127),Z7793,Z811⟩,⟨(R u36 Z1723 36),Z5277,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5753,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z297,Z4079,(R Z6848 u68 68),Z297⟩,⟨Z1032,(R (R Z4950 u90 90) u124 124),Z1032,Z1032⟩,⟨Z1975,(R (R Z5371 u90 90) u124 124),Z1975,Z1975⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z5974 u68 68),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z459,Z4358,(R Z7133 u28 28),Z459⟩,⟨Z1199,(R (R Z5057 u84 84) u90 90),Z1199,Z1199⟩,⟨Z2188,(R Z5442 u127 127),Z2188,Z2188⟩,⟨Z3321,Z6198,Z3321,Z3321⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z4737 u76 76) u93 93),(R Z7491 u28 28),(R Z674 u46 46)⟩,⟨Z1458,(R (R Z5171 u84 84) u127 127),Z1458,Z1458⟩,⟨(R u126 Z2388 126),(R (R Z5571 u93 93) u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3522,Z6452,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,(R Z6753 u68 68),(R u1 Z43 1)⟩,⟨(R u65 Z856 65),(R Z4876 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1762 u100 100),(R Z5303 u117 117),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2635 u52 52),(R Z5782 u127 127),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4146 u84 84),Z6893,(R u71 Z325 71)⟩,⟨Z1082,(R (R Z4975 u93 93) u117 117),Z1082,Z1082⟩,⟨(R (R Z2024 u99 99) u104 104),(R (R Z5388 u90 90) u124 124),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u121 Z2952 121),(R Z6006 u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z514,(R (R Z4414 u93 93) u124 124),Z7203,Z514⟩,⟨(R Z1231 u84 84),(R (R Z5077 u84 84) u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2238,(R (R Z5508 u124 124) u127 127),Z2238,Z2238⟩,⟨Z3373,Z6260,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4764 u76 76) u84 84) u117 117),Z7574,(R u7 Z707 7)⟩,⟨Z1558,(R (R (R Z5192 u84 84) u124 124) u127 127),Z1558,Z1558⟩,⟨Z2420,Z5605,Z2420,Z2420⟩,⟨Z3603,(R Z6534 u28 28),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3903 u84 84),(R Z6789 u68 68),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z913 u84 84),(R Z4910 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R u36 Z1842 36) u52 52),(R (R Z5326 u90 90) u127 127),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z5816 u124 124) u127 127),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4221,(R Z6964 u99 99),(R u40 (R u7 Z341 7) 40)⟩,⟨(R Z1126 u94 94),Z5005,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2091 57),(R Z5405 u90 90),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3020 57),(R Z6064 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z555,Z4562,(R Z7275 u99 99),Z555⟩,⟨Z1355,(R (R Z5104 u84 84) u93 93),Z1355,Z1355⟩,⟨Z2254,(R Z5536 u93 93),Z2254,Z2254⟩,⟨Z3425,(R Z6324 u99 99),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4790 u76 76) u90 90),(R Z7648 u28 28),(R u71 Z746 71)⟩,⟨(R Z1604 u127 127),Z5216,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2452 u127 127),(R Z5634 u117 117),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3670,Z6600,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3757,(R Z6716 u68 68),(R u1 Z15 1)⟩,⟨Z788,(R (R Z4823 u76 76) u93 93),(R Z7744 u28 28),Z788⟩,⟨(R u1 Z1674 1),Z5242,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2518 57),(R Z5728 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z271,(R Z4018 u76 76),(R Z6831 u68 68),Z271⟩,⟨(R Z968 u84 84),(R Z4937 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1931,(R (R Z5348 u90 90) u117 117),Z1931,Z1931⟩,⟨Z2842,(R (R Z5852 u124 124) u127 127),Z2842,Z2842⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4300 u90 90) u117 117),(R Z7075 u99 99),(R u65 Z421 65)⟩,⟨(R u71 Z1171 71),(R Z5035 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2164,(R Z5426 u93 93),Z2164,Z2164⟩,⟨(R u126 Z3204 126),Z6148,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z647,Z4682,(R Z7444 u28 28),Z647⟩,⟨Z1391,(R (R Z5146 u84 84) u124 124),Z1391,Z1391⟩,⟨Z2323,(R Z5559 u93 93),Z2323,Z2323⟩,⟨Z3491,Z6400,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3809,(R Z6737 u68 68),(R u65 Z31 65)⟩,⟨(R u1 Z823 1),(R Z4863 u76 76),(R Z7802 u99 99),(R u1 Z823 1)⟩,⟨(R u36 Z1728 36),(R Z5284 u127 127),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R u116 Z2598 116),Z5761,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u7 Z309 7),Z4094,(R Z6857 u68 68),(R u7 Z309 7)⟩,⟨Z1047,Z4955,Z1047,Z1047⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5375 u90 90),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u116 Z2917 116),(R Z5982 u68 68),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z484,(R Z4391 u93 93),Z7141,Z484⟩,⟨Z1205,(R Z5063 u84 84),Z1205,Z1205⟩,⟨Z2204,(R Z5463 u127 127),Z2204,Z2204⟩,⟨Z3328,(R Z6208 u99 99),Z3328,Z3328⟩⟩,⟨⟨Z683,(R Z4744 u76 76),Z7508,Z683⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5179 u84 84) u117 117),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u126 Z2394 126),(R (R Z5576 u93 93) u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3545,(R Z6466 u99 99),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R Z6760 u68 68),(R u65 Z67 65)⟩,⟨Z873,(R (R Z4885 u76 76) u117 117),Z873,Z873⟩,⟨(R u36 Z1771 36),(R (R Z5308 u117 117) u124 124),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u116 Z2646 116),(R Z5787 u127 127),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4162 u84 84),Z6905,(R u71 Z329 71)⟩,⟨(R u30 Z1093 30),Z4980,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u40 (R u36 Z2041 36) 40),(R Z5392 u90 90),(R u40 (R u36 Z2041 36) 40),(R u40 (R u36 Z2041 36) 40)⟩,⟨(R u121 Z2956 121),(R Z6018 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z532,Z4434,(R Z7220 u99 99),Z532⟩,⟨Z1235,(R (R Z5081 u84 84) u90 90),Z1235,Z1235⟩,⟨Z2242,(R Z5513 u93 93),Z2242,Z2242⟩,⟨Z3382,Z6272,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4770 u76 76) u93 93),(R (R Z7590 u28 28) u99 99),(R u7 Z716 7)⟩,⟨Z1568,(R Z5197 u90 90),Z1568,Z1568⟩,⟨Z2427,Z5610,Z2427,Z2427⟩,⟨Z3613,(R Z6548 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3947,(R (R Z6796 u28 28) u68 68),(R u36 Z161 36)⟩,⟨Z917,(R Z4915 u84 84),Z917,Z917⟩,⟨Z1879,(R (R Z5331 u90 90) u93 93),Z1879,Z1879⟩,⟨(R u126 Z2813 126),(R Z5821 u124 124),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4248 u124 124),(R Z6993 u28 28),(R u71 Z362 71)⟩,⟨(R u7 Z1132 7),(R Z5010 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2099 57),(R Z5409 u90 90),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3030 57),Z6080,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z564,Z4590,Z7316,Z564⟩,⟨(R Z1364 u28 28),(R (R Z5108 u84 84) u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2258,(R (R Z5540 u93 93) u124 124),Z2258,Z2258⟩,⟨Z3437,Z6348,Z3437,Z3437⟩⟩,⟨⟨Z754,(R (R Z4794 u76 76) u90 90),Z7682,Z754⟩,⟨(R u30 Z1609 30),(R Z5224 u93 93),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2461,(R Z5642 u127 127),Z2461,Z2461⟩,⟨Z3690,Z6620,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3775,(R Z6720 u68 68),(R u65 Z19 65)⟩,⟨Z800,(R Z4831 u76 76),(R (R Z7751 u28 28) u99 99),Z800⟩,⟨(R u65 Z1694 65),(R Z5246 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),(R Z5736 u124 124),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z289,(R Z4030 u76 76),(R Z6836 u68 68),Z289⟩,⟨Z976,(R Z4942 u90 90),Z976,Z976⟩,⟨Z1956,(R Z5363 u90 90),Z1956,Z1956⟩,⟨Z2858,(R Z5956 u68 68),Z2858,Z2858⟩⟩,⟨⟨(R u65 Z428 65),(R Z4304 u90 90),Z7091,(R u65 Z428 65)⟩,⟨Z1182,(R Z5041 u127 127),Z1182,Z1182⟩,⟨Z2173,(R (R Z5430 u93 93) u127 127),Z2173,Z2173⟩,⟨Z3231,Z6174,Z3231,Z3231⟩⟩,⟨⟨Z652,(R Z4710 u117 117),(R Z7449 u28 28),Z652⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R Z5156 u84 84) u127 127),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨Z2344,(R Z5563 u93 93),Z2344,Z2344⟩,⟨Z3503,(R Z6412 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z35,Z3825,(R (R Z6741 u68 68) u99 99),Z35⟩,⟨(R u65 Z840 65),(R (R Z4867 u76 76) u127 127),(R Z7827 u99 99),(R u65 Z840 65)⟩,⟨Z1746,Z5289,Z1746,Z1746⟩,⟨Z2611,Z5768,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z316 7),(R Z4121 u84 84),(R (R Z6863 u68 68) u99 99),(R u7 Z316 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4966 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1992 7),(R Z5379 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2941 57),(R (R Z5990 u28 28) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4399 u93 93),(R Z7152 u99 99),(R (R Z490 u76 76) u90 90)⟩,⟨Z1212,(R Z5068 u84 84),Z1212,Z1212⟩,⟨Z2212,(R Z5484 u117 117),Z2212,Z2212⟩,⟨Z3341,Z6230,Z3341,Z3341⟩⟩,⟨⟨Z693,(R (R Z4749 u76 76) u124 124),(R (R Z7524 u28 28) u99 99),Z693⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5183 u84 84) u117 117),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2404,(R (R Z5580 u93 93) u127 127),Z2404,Z2404⟩,⟨Z3550,Z6492,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R (R Z6772 u68 68) u99 99),(R u65 Z71 65)⟩,⟨Z882,(R Z4891 u76 76),Z882,Z882⟩,⟨(R u40 (R u36 Z1819 36) 40),(R (R Z5313 u90 90) u93 93),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u124 124),(R Z5798 u117 117),(R (R u116 (R Z2714 u84 84) 116) u124 124),(R (R u116 (R Z2714 u84 84) 116) u124 124)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4184 u84 84) u124 124),(R Z6925 u99 99),(R u71 Z333 71)⟩,⟨Z1108,Z4984,Z1108,Z1108⟩,⟨(R u40 (R u36 Z2047 36) 40),(R (R Z5396 u90 90) u127 127),(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,⟨(R u121 Z2960 121),Z6032,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z541 u76 76),Z4514,(R Z7241 u99 99),(R Z541 u76 76)⟩,⟨(R u121 Z1276 121),(R (R (R Z5086 u84 84) u90 90) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2246,(R (R Z5517 u93 93) u117 117),Z2246,Z2246⟩,⟨Z3388,Z6300,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z723 7),(R Z4778 u76 76),Z7601,(R u7 Z723 7)⟩,⟨Z1577,(R Z5201 u90 90),Z1577,Z1577⟩,⟨Z2432,Z5618,Z2432,Z2432⟩,⟨Z3647,(R Z6560 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z3979 u76 76) u84 84),(R Z6806 u68 68),(R u7 (R u1 Z205 1) 7)⟩,⟨Z924,(R Z4921 u90 90),Z924,Z924⟩,⟨Z1894,(R (R Z5335 u90 90) u93 93),Z1894,Z1894⟩,⟨Z2825,(R Z5831 u127 127),Z2825,Z2825⟩⟩,⟨⟨Z387,(R Z4263 u90 90),(R Z7002 u99 99),Z387⟩,⟨(R u7 Z1141 7),Z5016,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),(R (R (R Z5413 u90 90) u117 117) u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3034 57),Z6104,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z599,(R Z4614 u124 124),(R Z7370 u99 99),Z599⟩,⟨Z1372,(R (R Z5112 u84 84) u93 93),Z1372,Z1372⟩,⟨(R u36 Z2262 36),(R Z5546 u93 93),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3445,Z6358,Z3445,Z3445⟩⟩,⟨⟨Z770,(R (R (R Z4798 u76 76) u90 90) u127 127),(R Z7694 u28 28),Z770⟩,⟨Z1638,(R Z5228 u93 93),Z1638,Z1638⟩,⟨Z2481,(R Z5647 u117 117),Z2481,Z2481⟩,⟨Z3710,(R Z6638 u99 99),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3722,Z6664,(R u1 Z5 1)⟩,⟨Z777,(R (R Z4815 u76 76) u93 93),(R Z7715 u99 99),Z777⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5233 u93 93) u124 124),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2503 u128 128),Z5710,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z3994 u76 76) u93 93),(R Z6814 u68 68),(R u71 (R u65 Z232 65) 71)⟩,⟨Z942,Z4927,Z942,Z942⟩,⟨(R Z1920 u117 117),(R Z5341 u90 90),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2831,(R (R Z5837 u124 124) u127 127),Z2831,Z2831⟩⟩,⟨⟨(R u1 Z398 1),(R Z4283 u90 90),Z7038,(R u1 Z398 1)⟩,⟨(R u7 Z1149 7),Z5022,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,(R Z5418 u93 93),Z2136,Z2136⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6120,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z620,(R Z4646 u127 127),(R Z7401 u28 28),Z620⟩,⟨Z1379,(R Z5121 u84 84),Z1379,Z1379⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R Z5551 u93 93),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨Z3469,Z6372,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3784,(R Z6725 u68 68),(R u65 Z24 65)⟩,⟨Z808,(R Z4850 u76 76),(R Z7769 u99 99),Z808⟩,⟨Z1712,Z5271,Z1712,Z1712⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5750 u124 124),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z294,(R Z4058 u90 90),(R (R Z6844 u28 28) u68 68),Z294⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4947 u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1972 u104 104),(R Z5368 u90 90),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z5968 u68 68),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z452,(R (R Z4311 u90 90) u127 127),Z7124,Z452⟩,⟨Z1195,(R (R Z5053 u117 117) u127 127),Z1195,Z1195⟩,⟨Z2185,Z5438,Z2185,Z2185⟩,⟨Z3318,Z6192,Z3318,Z3318⟩⟩,⟨⟨(R u30 Z658 30),(R (R Z4733 u76 76) u84 84),Z7464,(R u30 Z658 30)⟩,⟨(R u30 Z1449 30),(R (R Z5168 u84 84) u117 117),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u126 Z2382 126),(R (R Z5568 u93 93) u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3515,Z6428,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3835,(R Z6749 u68 68),(R u1 Z40 1)⟩,⟨(R u65 Z851 65),(R Z4873 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1759 u100 100),(R Z5296 u124 124),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2632,(R Z5779 u117 117),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z321 71),(R Z4137 u84 84),(R Z6878 u68 68),(R u71 Z321 71)⟩,⟨(R u30 Z1078 30),(R Z4972 u93 93),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u71 Z2018 71),(R Z5384 u90 90),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2949 121),(R Z6000 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z499,(R (R Z4408 u93 93) u117 117),(R Z7192 u28 28),Z499⟩,⟨Z1228,(R (R Z5073 u84 84) u90 90),Z1228,Z1228⟩,⟨Z2225,Z5500,Z2225,Z2225⟩,⟨Z3357,Z6248,Z3357,Z3357⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4755 u76 76) u84 84),(R Z7548 u99 99),(R Z703 u94 94)⟩,⟨Z1553,(R (R (R Z5188 u84 84) u117 117) u124 124),Z1553,Z1553⟩,⟨Z2415,(R (R Z5585 u93 93) u127 127),Z2415,Z2415⟩,⟨Z3572,Z6512,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3882,(R Z6785 u68 68),(R u7 (R u1 Z100 1) 7)⟩,⟨Z909,(R Z4906 u84 84),Z909,Z909⟩,⟨(R u40 (R u36 Z1829 36) 40),(R Z5321 u90 90),(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z5812 u117 117) u124 124),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4201,Z6953,(R u40 (R u7 Z338 7) 40)⟩,⟨Z1121,Z5002,Z1121,Z1121⟩,⟨Z2083,(R (R Z5401 u90 90) u124 124),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6052,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z550,(R Z4545 u124 124),(R Z7265 u99 99),Z550⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5096 u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u36 Z2251 36),(R Z5533 u93 93),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3417,Z6316,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4786 u76 76) u90 90),(R Z7617 u99 99),(R u71 Z740 71)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5206 u90 90) u124 124),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2449,(R Z5630 u124 124),Z2449,Z2449⟩,⟨Z3665,(R Z6576 u99 99),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3752,(R Z6713 u68 68),(R u1 Z11 1)⟩,⟨Z783,(R (R Z4819 u76 76) u93 93),(R Z7738 u28 28),Z783⟩,⟨(R u1 Z1663 1),Z5239,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,(R Z5723 u124 124),Z2507,Z2507⟩⟩,⟨⟨Z268,(R Z4006 u76 76),(R (R Z6822 u68 68) u99 99),Z268⟩,⟨(R Z964 u84 84),(R Z4933 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1924,(R Z5345 u90 90),Z1924,Z1924⟩,⟨Z2838,(R (R Z5848 u117 117) u124 124),Z2838,Z2838⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4297 u90 90) u117 117),(R Z7058 u28 28),(R u1 Z405 1)⟩,⟨(R u71 Z1165 71),(R Z5032 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2160 u58 58),(R Z5423 u93 93),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6136,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z626,Z4662,(R Z7427 u99 99),Z626⟩,⟨Z1388,(R Z5140 u84 84),Z1388,Z1388⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5556 u93 93),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3473,Z6386,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3805,(R Z6733 u68 68),(R u65 Z28 65)⟩,⟨(R u1 Z814 1),(R Z4859 u76 76),(R Z7797 u99 99),(R u1 Z814 1)⟩,⟨(R u36 Z1724 36),Z5278,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u116 Z2589 116),Z5754,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z298,Z4080,(R (R Z6849 u68 68) u99 99),Z298⟩,⟨Z1038,(R (R Z4951 u90 90) u127 127),Z1038,Z1038⟩,⟨(R Z1976 u104 104),(R (R Z5372 u90 90) u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u116 Z2905 116),(R Z5976 u68 68),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z461,(R Z4371 u93 93),(R Z7134 u28 28),Z461⟩,⟨Z1200,(R Z5058 u84 84),Z1200,Z1200⟩,⟨Z2189,Z5456,Z2189,Z2189⟩,⟨Z3322,Z6200,Z3322,Z3322⟩⟩,⟨⟨Z679,(R Z4738 u76 76),(R Z7494 u99 99),Z679⟩,⟨Z1461,(R Z5172 u84 84),Z1461,Z1461⟩,⟨(R u126 Z2390 126),(R (R Z5573 u93 93) u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3524,(R Z6456 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3858,(R (R Z6754 u28 28) u68 68),(R u1 Z44 1)⟩,⟨Z859,(R (R Z4881 u76 76) u124 124),Z859,Z859⟩,⟨Z1763,Z5304,Z1763,Z1763⟩,⟨(R Z2637 u52 52),(R Z5783 u117 117),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4147 u84 84),(R Z6894 u99 99),(R u71 Z326 71)⟩,⟨(R u30 Z1087 30),(R Z4976 u93 93),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u40 (R u36 Z2031 36) 40),(R (R Z5389 u90 90) u127 127),(R u40 (R u36 Z2031 36) 40),(R u40 (R u36 Z2031 36) 40)⟩,⟨(R u121 Z2953 121),(R Z6008 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z515,(R (R Z4415 u93 93) u124 124),Z7204,Z515⟩,⟨Z1232,(R (R Z5078 u84 84) u90 90),Z1232,Z1232⟩,⟨(R Z2239 u99 99),(R Z5510 u93 93),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3375,Z6264,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4766 u76 76) u84 84) u124 124),(R Z7578 u28 28),(R u7 Z710 7)⟩,⟨Z1560,(R Z5193 u90 90),Z1560,Z1560⟩,⟨Z2423,(R Z5606 u124 124),Z2423,Z2423⟩,⟨Z3609,(R Z6536 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z158,Z3915,(R Z6793 u68 68),Z158⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4911 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1871,(R (R Z5327 u90 90) u93 93),Z1871,Z1871⟩,⟨(R Z2745 u61 61),Z5818,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z342 7),Z4226,Z6978,(R u7 Z342 7)⟩,⟨(R Z1127 u94 94),Z5007,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2093 57),(R (R Z5406 u90 90) u124 124),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3021 57),Z6068,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z557,Z4566,(R Z7277 u99 99),Z557⟩,⟨Z1358,(R (R Z5105 u84 84) u93 93),Z1358,Z1358⟩,⟨Z2255,(R Z5537 u93 93),Z2255,Z2255⟩,⟨Z3427,Z6328,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4791 u76 76) u90 90),(R Z7660 u99 99),(R u71 Z748 71)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5218 u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2453 u127 127),(R Z5636 u124 124),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3672,(R Z6602 u99 99),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3760,(R Z6717 u68 68),(R u1 Z16 1)⟩,⟨Z794,(R (R (R Z4824 u76 76) u93 93) u124 124),(R Z7747 u28 28),Z794⟩,⟨(R u1 Z1675 1),(R Z5243 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2525 57),Z5729,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z285,(R Z4022 u76 76),(R (R Z6832 u68 68) u99 99),Z285⟩,⟨Z969,(R (R Z4938 u90 90) u93 93),Z969,Z969⟩,⟨(R u40 Z1937 40),(R Z5349 u90 90),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2848,(R Z5863 u117 117),Z2848,Z2848⟩⟩,⟨⟨(R u65 Z422 65),(R Z4301 u90 90),Z7078,(R u65 Z422 65)⟩,⟨(R u71 Z1172 71),(R Z5038 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2166,(R (R Z5427 u93 93) u117 117),Z2166,Z2166⟩,⟨(R u126 Z3205 126),Z6160,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4686 u124 124),(R Z7445 u28 28),(R Z649 u93 93)⟩,⟨Z1392,(R Z5148 u84 84),Z1392,Z1392⟩,⟨Z2334,(R Z5560 u93 93),Z2334,Z2334⟩,⟨Z3498,Z6404,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3821,(R (R Z6738 u28 28) u68 68),(R u65 Z32 65)⟩,⟨(R u1 Z825 1),(R (R Z4864 u76 76) u117 117),Z7814,(R u1 Z825 1)⟩,⟨Z1729,Z5285,Z1729,Z1729⟩,⟨(R u116 Z2599 116),(R Z5764 u117 117),(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4105 u117 117),(R Z6859 u68 68),(R u7 Z311 7)⟩,⟨Z1049,Z4956,Z1049,Z1049⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5376 u90 90),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z5984 u68 68),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4392 u93 93),(R Z7145 u99 99),(R (R Z487 u76 76) u90 90)⟩,⟨Z1206,(R Z5064 u84 84),Z1206,Z1206⟩,⟨Z2207,(R Z5480 u127 127),Z2207,Z2207⟩,⟨Z3335,Z6212,Z3335,Z3335⟩⟩,⟨⟨Z687,(R Z4745 u76 76),(R Z7512 u28 28),Z687⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5180 u84 84),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2401,(R (R Z5577 u93 93) u117 117),Z2401,Z2401⟩,⟨Z3546,(R Z6468 u99 99),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3862,(R Z6764 u68 68),(R u65 Z68 65)⟩,⟨Z875,(R Z4886 u76 76),Z875,Z875⟩,⟨(R u36 Z1773 36),(R (R Z5309 u117 117) u127 127),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2665 u99 99),(R (R Z5788 u124 124) u127 127),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4168 u84 84),Z6906,(R u71 Z330 71)⟩,⟨(R Z1099 u54 54),Z4981,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u40 (R u36 Z2042 36) 40),(R (R Z5393 u90 90) u117 117),(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,⟨(R u121 Z2957 121),(R Z6020 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z535,Z4442,Z7227,Z535⟩,⟨(R u57 Z1239 57),(R (R Z5082 u84 84) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2243,(R Z5514 u93 93),Z2243,Z2243⟩,⟨Z3384,Z6284,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z719 7),(R Z4774 u76 76),(R Z7593 u28 28),(R u7 Z719 7)⟩,⟨Z1571,(R Z5198 u90 90),Z1571,Z1571⟩,⟨Z2428,(R Z5615 u124 124),Z2428,Z2428⟩,⟨Z3616,(R Z6554 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z162,Z3963,(R Z6798 u68 68),Z162⟩,⟨Z919,(R (R Z4917 u84 84) u117 117),Z919,Z919⟩,⟨Z1885,(R (R Z5332 u90 90) u93 93),Z1885,Z1885⟩,⟨(R u126 Z2815 126),(R Z5822 u127 127),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4259 u90 90) u93 93),(R (R Z6994 u28 28) u99 99),(R u71 Z363 71)⟩,⟨(R u7 Z1135 7),(R Z5011 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2112 121),(R (R Z5410 u90 90) u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3031 57),Z6092,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z570 u28 28),Z4594,Z7339,(R Z570 u28 28)⟩,⟨Z1368,(R (R Z5109 u84 84) u93 93),Z1368,Z1368⟩,⟨(R u36 Z2259 36),(R (R Z5541 u93 93) u127 127),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3439,Z6350,Z3439,Z3439⟩⟩,⟨⟨Z758,(R (R (R Z4795 u76 76) u90 90) u117 117),Z7684,Z758⟩,⟨Z1614,(R Z5225 u93 93),Z1614,Z1614⟩,⟨(R u40 Z2463 40),(R Z5643 u117 117),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3691,Z6628,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3776,(R (R Z6721 u28 28) u68 68),(R u65 Z20 65)⟩,⟨Z804,(R Z4832 u76 76),(R (R Z7753 u28 28) u99 99),Z804⟩,⟨(R u65 Z1695 65),Z5261,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),(R Z5737 u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z290,(R (R Z4034 u76 76) u117 117),(R (R Z6839 u28 28) u68 68),Z290⟩,⟨Z982,(R Z4943 u90 90),Z982,Z982⟩,⟨Z1957,(R Z5364 u90 90),Z1957,Z1957⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z5958 u68 68),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4306 u90 90) u124 124),(R Z7100 u99 99),(R u65 Z430 65)⟩,⟨Z1187,(R Z5047 u117 117),Z1187,Z1187⟩,⟨Z2175,Z5432,Z2175,Z2175⟩,⟨(R (R Z3232 u61 61) u64 64),Z6176,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z653,(R (R Z4716 u117 117) u124 124),(R Z7450 u28 28),Z653⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z5159 u84 84),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨Z2345,(R (R Z5564 u93 93) u124 124),Z2345,Z2345⟩,⟨Z3505,Z6416,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3827,(R Z6742 u68 68),(R u1 Z36 1)⟩,⟨(R u65 Z843 65),(R Z4868 u76 76),(R Z7829 u99 99),(R u65 Z843 65)⟩,⟨Z1755,(R Z5291 u127 127),Z1755,Z1755⟩,⟨Z2613,Z5771,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z317 7),(R Z4123 u84 84),(R (R Z6865 u68 68) u99 99),(R u7 Z317 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4968 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1993 7),(R (R Z5380 u90 90) u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),(R (R Z5992 u28 28) u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4403 u93 93),(R Z7154 u99 99),(R Z491 u90 90)⟩,⟨Z1217,(R (R Z5069 u84 84) u117 117),Z1217,Z1217⟩,⟨Z2216,Z5485,Z2216,Z2216⟩,⟨Z3351,Z6232,Z3351,Z3351⟩⟩,⟨⟨Z696,(R (R Z4750 u76 76) u127 127),(R Z7527 u28 28),Z696⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5184 u84 84),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2407,(R (R Z5581 u93 93) u117 117),Z2407,Z2407⟩,⟨Z3564,(R Z6496 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3868,(R Z6779 u68 68),(R Z87 u68 68)⟩,⟨Z885,(R (R (R Z4899 u76 76) u117 117) u124 124),Z885,Z885⟩,⟨(R u36 Z1822 36),(R Z5314 u90 90),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R u116 (R (R Z2716 u84 84) u100 100) 116) u124 124),Z5799,(R (R u116 (R (R Z2716 u84 84) u100 100) 116) u124 124),(R (R u116 (R (R Z2716 u84 84) u100 100) 116) u124 124)⟩⟩,⟨⟨Z334,(R Z4191 u90 90),Z6931,Z334⟩,⟨Z1109,Z4985,Z1109,Z1109⟩,⟨(R u40 (R u36 Z2048 36) 40),(R Z5397 u90 90),(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,⟨(R u121 Z2961 121),Z6036,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z543 u76 76),Z4518,(R (R Z7250 u28 28) u99 99),(R Z543 u76 76)⟩,⟨(R u121 Z1277 121),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u36 Z2247 36),(R Z5518 u93 93),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3390,Z6304,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4782 u76 76) u124 124),(R Z7605 u99 99),(R u7 Z725 7)⟩,⟨Z1578,(R Z5202 u90 90),Z1578,Z1578⟩,⟨Z2434,(R Z5623 u124 124),Z2434,Z2434⟩,⟨Z3649,(R Z6566 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3982 u76 76),(R Z6807 u68 68),(R u7 (R u1 Z206 1) 7)⟩,⟨Z926,Z4922,Z926,Z926⟩,⟨Z1895,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1895,Z1895⟩,⟨Z2826,(R Z5832 u117 117),Z2826,Z2826⟩⟩,⟨⟨(R u1 Z389 1),(R Z4270 u90 90),(R Z7009 u99 99),(R u1 Z389 1)⟩,⟨(R u7 Z1143 7),Z5018,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2121 121),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3058 121),Z6108,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z606,(R Z4618 u127 127),(R Z7382 u99 99),Z606⟩,⟨Z1373,(R (R (R Z5113 u84 84) u93 93) u124 124),Z1373,Z1373⟩,⟨Z2269,(R (R Z5547 u93 93) u117 117),Z2269,Z2269⟩,⟨Z3446,Z6360,Z3446,Z3446⟩⟩,⟨⟨Z771,(R (R Z4799 u76 76) u93 93),(R Z7698 u99 99),Z771⟩,⟨Z1640,(R Z5229 u93 93),Z1640,Z1640⟩,⟨Z2484,(R (R Z5648 u117 117) u124 124),Z2484,Z2484⟩,⟨Z3712,(R Z6640 u99 99),Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3733,Z6672,(R u1 Z6 1)⟩,⟨Z779,(R (R Z4816 u76 76) u93 93),Z7727,Z779⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5234 u93 93) u127 127),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R Z2504 u104 104) u128 128),Z5714,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z3995 u76 76) u93 93),(R Z6818 u68 68),(R u71 (R u65 Z233 65) 71)⟩,⟨Z943,Z4929,Z943,Z943⟩,⟨(R Z1921 u117 117),(R Z5342 u90 90),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2833,(R Z5845 u124 124),Z2833,Z2833⟩⟩,⟨⟨(R u1 Z401 1),(R Z4286 u90 90),(R Z7043 u28 28),(R u1 Z401 1)⟩,⟨(R u71 Z1158 71),(R Z5028 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2151,(R Z5420 u93 93),Z2151,Z2151⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6124,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z621,(R Z4648 u127 127),(R Z7404 u99 99),Z621⟩,⟨Z1381,(R (R Z5123 u84 84) u117 117),Z1381,Z1381⟩,⟨Z2295,(R Z5552 u93 93),Z2295,Z2295⟩,⟨Z3470,(R Z6374 u99 99),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3786,(R Z6727 u68 68),(R u65 Z25 65)⟩,⟨(R Z809 u76 76),(R Z4853 u76 76),(R Z7778 u99 99),(R Z809 u76 76)⟩,⟨(R u36 Z1713 36),(R Z5275 u124 124),(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5751 u127 127),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨Z295,(R Z4059 u90 90),(R (R Z6845 u28 28) u68 68),Z295⟩,⟨Z1023,(R (R Z4948 u90 90) u117 117),Z1023,Z1023⟩,⟨(R Z1973 u104 104),(R (R Z5369 u90 90) u117 117),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2878,(R Z5970 u68 68),Z2878,Z2878⟩⟩,⟨⟨Z453,Z4319,(R Z7128 u28 28),Z453⟩,⟨Z1197,(R Z5055 u127 127),Z1197,Z1197⟩,⟨Z2186,(R Z5439 u117 117),Z2186,Z2186⟩,⟨Z3319,(R Z6194 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z663,(R Z4734 u76 76),(R Z7470 u99 99),Z663⟩,⟨(R u30 Z1450 30),(R Z5169 u84 84),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u126 Z2384 126),(R Z5569 u93 93),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3519,Z6440,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3837,(R Z6750 u68 68),(R u1 Z41 1)⟩,⟨(R u65 Z853 65),(R (R Z4874 u76 76) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1760 u100 100),(R Z5301 u124 124),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2633,Z5780,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z322 71),(R Z4139 u84 84),(R Z6880 u68 68),(R u71 Z322 71)⟩,⟨Z1079,(R Z4973 u93 93),Z1079,Z1079⟩,⟨(R u71 Z2019 71),(R (R Z5386 u90 90) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2950 121),(R (R Z6002 u68 68) u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z500,(R Z4411 u93 93),(R Z7195 u99 99),Z500⟩,⟨(R Z1229 u84 84),(R (R (R Z5074 u84 84) u90 90) u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2236 u99 99),(R Z5502 u127 127),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3359,Z6252,Z3359,Z3359⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4761 u76 76) u84 84),Z7553,(R Z704 u94 94)⟩,⟨Z1554,(R (R (R Z5189 u84 84) u117 117) u127 127),Z1554,Z1554⟩,⟨Z2417,(R (R (R Z5586 u93 93) u124 124) u127 127),Z2417,Z2417⟩,⟨Z3579,Z6524,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3883,(R (R Z6786 u68 68) u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4907 u84 84) u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u40 (R u36 Z1831 36) 40),(R (R Z5323 u90 90) u117 117),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z5813 u117 117) u127 127),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),Z4210,Z6955,(R u7 Z339 7)⟩,⟨(R Z1123 u94 94),Z5003,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2086 57),(R (R Z5402 u90 90) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6056,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z551,(R Z4548 u124 124),(R Z7272 u99 99),Z551⟩,⟨Z1341,(R (R Z5101 u84 84) u127 127),Z1341,Z1341⟩,⟨Z2252,(R Z5534 u93 93),Z2252,Z2252⟩,⟨Z3422,Z6320,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4788 u76 76) u90 90),Z7627,(R u71 Z742 71)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5207 u90 90) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2450 u127 127),(R Z5631 u127 127),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3666,Z6580,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3754,(R Z6714 u68 68),(R u1 Z12 1)⟩,⟨Z784,(R (R Z4820 u76 76) u93 93),(R (R Z7741 u28 28) u99 99),Z784⟩,⟨(R u1 Z1666 1),Z5240,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),Z5725,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z269,(R Z4010 u76 76),(R Z6825 u68 68),Z269⟩,⟨(R Z966 u84 84),Z4934,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 Z1925 40),(R Z5346 u90 90),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2839,(R (R Z5849 u117 117) u127 127),Z2839,Z2839⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4298 u90 90) u117 117),(R Z7061 u99 99),(R u65 Z415 65)⟩,⟨(R u71 Z1167 71),Z5033,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5424 u93 93),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3197 126),(R Z6142 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z632,(R Z4666 u124 124),Z7430,Z632⟩,⟨Z1389,(R (R Z5144 u84 84) u117 117),Z1389,Z1389⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5557 u93 93) u124 124),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3488,Z6390,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3806,(R Z6734 u68 68),(R u65 Z29 65)⟩,⟨(R u1 Z817 1),(R Z4861 u76 76),(R Z7799 u99 99),(R u1 Z817 1)⟩,⟨(R u36 Z1726 36),(R Z5281 u117 117),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u116 Z2590 116),(R Z5759 u124 124),(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4082,(R Z6852 u68 68),(R u7 Z304 7)⟩,⟨Z1044,(R Z4952 u93 93),Z1044,Z1044⟩,⟨Z1977,(R Z5373 u90 90),Z1977,Z1977⟩,⟨Z2908,(R Z5978 u68 68),Z2908,Z2908⟩⟩,⟨⟨Z462,(R Z4380 u93 93),(R Z7136 u28 28),Z462⟩,⟨Z1201,(R (R Z5059 u84 84) u93 93),Z1201,Z1201⟩,⟨Z2196,Z5459,Z2196,Z2196⟩,⟨Z3324,Z6204,Z3324,Z3324⟩⟩,⟨⟨Z680,(R Z4740 u76 76),Z7497,Z680⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5176 u84 84) u124 124),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u126 Z2391 126),(R Z5574 u93 93),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3525,Z6460,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3859,(R Z6756 u68 68),(R u1 Z45 1)⟩,⟨Z864,(R (R Z4882 u76 76) u127 127),Z864,Z864⟩,⟨(R Z1764 u100 100),(R Z5306 u127 127),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2640 116),(R (R Z5784 u117 117) u124 124),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4150 u84 84),Z6895,(R u71 Z327 71)⟩,⟨Z1088,(R (R Z4977 u93 93) u124 124),Z1088,Z1088⟩,⟨(R u40 (R u36 Z2035 36) 40),(R Z5390 u90 90),(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨(R u121 Z2954 121),(R Z6014 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z518,(R (R Z4419 u93 93) u127 127),(R Z7205 u28 28),Z518⟩,⟨(R Z1233 u84 84),(R (R Z5079 u84 84) u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2240 u99 99),(R Z5511 u93 93),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3376,(R Z6266 u99 99),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4767 u76 76) u84 84) u127 127),(R Z7581 u99 99),(R u7 Z713 7)⟩,⟨Z1564,(R (R Z5194 u90 90) u93 93),Z1564,Z1564⟩,⟨Z2425,(R Z5607 u127 127),Z2425,Z2425⟩,⟨Z3610,(R (R Z6542 u28 28) u99 99),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3931,(R Z6794 u68 68),(R u36 Z159 36)⟩,⟨(R Z915 u90 90),(R Z4913 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1876,(R (R Z5329 u90 90) u93 93),Z1876,Z1876⟩,⟨(R u126 Z2809 126),(R Z5819 u117 117),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4240 u117 117),(R Z6985 u99 99),(R u40 (R u7 Z343 7) 40)⟩,⟨(R Z1128 u94 94),(R Z5008 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2095 57),(R (R Z5407 u90 90) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3022 57),(R Z6074 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z559,Z4578,(R Z7297 u28 28),Z559⟩,⟨Z1361,(R (R Z5106 u84 84) u93 93),Z1361,Z1361⟩,⟨(R u36 Z2256 36),(R (R Z5538 u93 93) u117 117),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3428,Z6336,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4792 u76 76) u90 90),(R Z7669 u99 99),(R u71 Z749 71)⟩,⟨Z1606,(R Z5221 u127 127),Z1606,Z1606⟩,⟨Z2454,(R Z5639 u117 117),Z2454,Z2454⟩,⟨Z3677,(R Z6604 u99 99),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3762,(R Z6718 u68 68),(R u1 Z17 1)⟩,⟨Z798,(R (R (R Z4825 u76 76) u93 93) u127 127),(R (R Z7748 u28 28) u99 99),Z798⟩,⟨(R u1 Z1678 1),Z5244,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2535 121),(R Z5730 u124 124),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z287,(R Z4024 u76 76),(R Z6833 u68 68),Z287⟩,⟨Z971,(R Z4939 u90 90),Z971,Z971⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5350 u90 90) u124 124),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2850,(R (R Z5868 u124 124) u127 127),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z424 65),(R Z4302 u90 90),(R Z7085 u28 28),(R u65 Z424 65)⟩,⟨(R u71 Z1174 71),Z5039,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2167,(R Z5428 u93 93),Z2167,Z2167⟩,⟨(R u126 Z3207 126),Z6168,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z650 u93 93),(R Z4702 u124 124),(R (R Z7446 u28 28) u99 99),(R Z650 u93 93)⟩,⟨Z1393,(R Z5151 u84 84),Z1393,Z1393⟩,⟨Z2336,(R Z5561 u93 93),Z2336,Z2336⟩,⟨Z3500,Z6406,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3823,(R Z6739 u68 68),(R u65 Z33 65)⟩,⟨(R u1 Z827 1),(R Z4865 u76 76),(R Z7819 u99 99),(R u1 Z827 1)⟩,⟨Z1743,Z5287,Z1743,Z1743⟩,⟨(R u116 Z2602 116),(R Z5766 u124 124),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4110,(R Z6860 u68 68),(R u7 Z314 7)⟩,⟨(R Z1070 u93 93),Z4963,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z5377 u90 90),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u57 Z2939 57),(R Z5986 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4396 u93 93),Z7146,(R Z488 u76 76)⟩,⟨Z1207,(R Z5065 u84 84),Z1207,Z1207⟩,⟨Z2209,Z5481,Z2209,Z2209⟩,⟨Z3337,Z6220,Z3337,Z3337⟩⟩,⟨⟨Z689,(R Z4746 u76 76),(R Z7515 u99 99),Z689⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5181 u84 84) u124 124),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2402,(R Z5578 u93 93),Z2402,Z2402⟩,⟨Z3547,Z6472,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3863,(R (R Z6769 u28 28) u68 68),(R u65 Z69 65)⟩,⟨Z877,(R (R Z4887 u76 76) u124 124),Z877,Z877⟩,⟨Z1779,(R Z5311 u127 127),Z1779,Z1779⟩,⟨(R u116 Z2693 116),(R Z5794 u124 124),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4171 u84 84),(R Z6910 u99 99),(R u71 Z331 71)⟩,⟨Z1103,Z4982,Z1103,Z1103⟩,⟨(R u40 (R u36 Z2043 36) 40),(R Z5394 u90 90),(R u40 (R u36 Z2043 36) 40),(R u40 (R u36 Z2043 36) 40)⟩,⟨(R u121 Z2958 121),(R Z6026 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z538,Z4445,(R Z7231 u99 99),Z538⟩,⟨(R u57 Z1242 57),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u36 Z2244 36),(R Z5515 u93 93),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3385,Z6292,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z720 7),(R Z4775 u76 76),(R Z7594 u28 28),(R u7 Z720 7)⟩,⟨Z1572,(R Z5199 u90 90),Z1572,Z1572⟩,⟨Z2429,(R Z5616 u127 127),Z2429,Z2429⟩,⟨Z3620,(R Z6556 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z194,(R Z3974 u76 76),(R (R Z6799 u68 68) u99 99),Z194⟩,⟨Z921,(R Z4918 u84 84),Z921,Z921⟩,⟨Z1888,(R (R Z5333 u90 90) u93 93),Z1888,Z1888⟩,⟨(R u126 Z2816 126),(R Z5828 u117 117),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4260 u90 90) u93 93),(R Z6995 u28 28),(R u71 Z368 71)⟩,⟨(R u7 Z1137 7),Z5012,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2115 121),(R (R Z5411 u90 90) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3032 57),Z6100,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z571 u28 28),Z4595,(R Z7358 u28 28),(R Z571 u28 28)⟩,⟨Z1369,(R (R Z5110 u84 84) u93 93),Z1369,Z1369⟩,⟨(R u36 Z2260 36),(R Z5542 u93 93),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3441,Z6352,Z3441,Z3441⟩⟩,⟨⟨Z761,(R (R Z4796 u76 76) u90 90),(R (R Z7690 u28 28) u99 99),Z761⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5226 u93 93),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u40 Z2472 40),Z5644,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3696,(R Z6630 u99 99),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,(R Z6722 u68 68),(R u65 Z21 65)⟩,⟨(R Z805 u76 76),(R Z4835 u76 76),(R Z7755 u28 28),(R Z805 u76 76)⟩,⟨(R u65 Z1703 65),(R Z5266 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2548 121),(R Z5741 u124 124),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z291,(R Z4038 u76 76),(R (R Z6840 u28 28) u68 68),Z291⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4944 u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1968,(R Z5365 u90 90),Z1968,Z1968⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z5960 u68 68),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4307 u90 90) u124 124),Z7114,(R u65 Z431 65)⟩,⟨Z1189,(R Z5050 u127 127),Z1189,Z1189⟩,⟨Z2177,Z5433,Z2177,Z2177⟩,⟨(R (R Z3233 u61 61) u64 64),Z6180,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z654,(R Z4722 u124 124),(R Z7454 u99 99),Z654⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R Z5161 u84 84) u117 117),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨Z2346,(R (R Z5565 u93 93) u127 127),Z2346,Z2346⟩,⟨Z3506,Z6420,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3829,(R Z6744 u68 68),(R u1 Z37 1)⟩,⟨(R u65 Z845 65),(R Z4869 u76 76),Z7839,(R u65 Z845 65)⟩,⟨Z1756,Z5292,Z1756,Z1756⟩,⟨Z2625,(R Z5772 u124 124),Z2625,Z2625⟩⟩,⟨⟨(R u71 Z318 71),(R Z4124 u84 84),(R (R Z6866 u68 68) u99 99),(R u71 Z318 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4969 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1995 7),(R (R Z5381 u90 90) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2946 57),(R Z5994 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4405 u93 93) u117 117),(R Z7155 u99 99),(R (R Z492 u76 76) u90 90)⟩,⟨Z1222,(R Z5070 u84 84),Z1222,Z1222⟩,⟨Z2219,(R Z5487 u127 127),Z2219,Z2219⟩,⟨Z3352,Z6236,Z3352,Z3352⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4751 u76 76) u84 84),(R Z7532 u99 99),(R Z699 u94 94)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5185 u84 84) u124 124),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2409,(R (R (R Z5582 u93 93) u117 117) u124 124),Z2409,Z2409⟩,⟨Z3568,Z6500,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z88,Z3875,(R Z6780 u68 68),Z88⟩,⟨Z887,(R (R (R Z4903 u76 76) u124 124) u127 127),Z887,Z887⟩,⟨(R u40 (R u36 Z1823 36) 40),(R Z5316 u90 90),(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u124 124),(R Z5800 u124 124),(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u124 124),(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u124 124)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4192 u90 90),(R Z6936 u28 28),(R u7 Z335 7)⟩,⟨Z1112,(R Z4987 u117 117),Z1112,Z1112⟩,⟨(R u40 (R u36 Z2049 36) 40),(R Z5398 u90 90),(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨(R u121 Z2962 121),Z6040,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z544 u76 76),Z4526,(R Z7253 u28 28),(R Z544 u76 76)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5088 u84 84) u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2248,(R (R Z5519 u93 93) u124 124),Z2248,Z2248⟩,⟨Z3412,Z6308,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4783 u76 76) u127 127),(R Z7612 u99 99),(R u71 Z733 71)⟩,⟨Z1579,(R Z5203 u90 90),Z1579,Z1579⟩,⟨Z2438,Z5625,Z2438,Z2438⟩,⟨Z3651,(R Z6568 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z3985 u76 76) u90 90),(R (R Z6808 u28 28) u68 68),(R u7 (R u1 Z207 1) 7)⟩,⟨Z938,(R Z4923 u93 93),Z938,Z938⟩,⟨Z1898,(R (R Z5337 u90 90) u93 93),Z1898,Z1898⟩,⟨Z2827,(R (R Z5833 u117 117) u124 124),Z2827,Z2827⟩⟩,⟨⟨(R u1 Z392 1),(R Z4271 u90 90),(R Z7018 u99 99),(R u1 Z392 1)⟩,⟨(R u7 Z1145 7),(R Z5019 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2123 121),(R (R Z5415 u90 90) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3059 121),Z6110,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z609,Z4624,Z7394,Z609⟩,⟨Z1374,(R (R (R Z5114 u84 84) u93 93) u127 127),Z1374,Z1374⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z5548 u93 93),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3447,(R Z6362 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z773,(R Z4800 u76 76),(R Z7705 u99 99),Z773⟩,⟨Z1649,(R Z5230 u93 93),Z1649,Z1649⟩,⟨Z2487,(R (R Z5649 u117 117) u127 127),Z2487,Z2487⟩,⟨Z3713,(R Z6642 u99 99),Z3713,Z3713⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39868 ok39868)
