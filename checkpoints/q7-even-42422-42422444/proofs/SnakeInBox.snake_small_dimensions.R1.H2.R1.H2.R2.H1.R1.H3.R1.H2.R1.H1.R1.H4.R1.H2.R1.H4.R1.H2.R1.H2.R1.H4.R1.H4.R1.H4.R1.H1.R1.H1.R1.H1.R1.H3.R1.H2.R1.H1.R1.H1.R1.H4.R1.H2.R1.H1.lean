import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s33158 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12886007898) (lf 7453376409769309945894) (lf 57349)) (node (lf 1368103) (lf 1409150) (lf 1368103) (lf 1368103)) (node (lf 121510599237781) (lf 136347898544218) (lf 121510599237781) (lf 121510599237781)) (node (lf 1720444884563640382) (lf 6124985639985762959368) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 79174032212100) (lf 10469851160) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040452263) (lf 7114276918) (lf 16040452263) (lf 16040452263)) (node (lf 15101304989) (lf 1130496974353940492) (lf 15101304989) (lf 15101304989)) (node (lf 3309873) (lf 999900281473581064) (lf 3309873) (lf 3309873))) (node (node (lf 10134659219) (lf 117656200593432) (lf 10134659219) (lf 10134659219)) (node (lf 55530505150469) (lf 131956697071716) (lf 55530505150469) (lf 55530505150469)) (node (lf 57731273252903) (lf 1130494776672829472) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539301) (lf 6125057704176870785044) (lf 3539301) (lf 3539301))) (node (node (lf 720662262378037388) (lf 12886179930) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14832738507) (lf 9150548947436481200212) (lf 14832738507) (lf 14832738507)) (node (lf 202317723713584) (lf 1130525563669954602) (lf 202317723713584) (lf 202317723713584)) (node (lf 1278091) (lf 7969732114849716273178) (lf 1278091) (lf 1278091)))) (node (node (node (lf 1335429) (lf 116555346771979) (lf 909828291610361904) (lf 1335429)) (node (lf 3288637449) (lf 1080981569856733270) (lf 3288637449) (lf 3288637449)) (node (lf 103367511432038939215151126) (lf 8855473108646722584676) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178761) (lf 7231799291609604079624) (lf 3178761) (lf 3178761))) (node (node (lf 112711552835717) (lf 117653515976728) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466419) (lf 131949851967542) (lf 1466419) (lf 1466419)) (node (lf 123710025162959) (lf 1130485979774369812) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195205) (lf 5534689831825006821388) (lf 3195205) (lf 3195205))) (node (node (lf 954848892909928580) (lf 125352782102552) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125908377247941) (lf 1026937276158738516) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500755045) (lf 134700912672800) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359091) (lf 855785094202769428) (lf 3359091) (lf 3359091))) (node (node (lf 10805829787) (lf 116558702559316) (lf 10805829787) (lf 10805829787)) (node (lf 6375989319) (lf 1026937271729553492) (lf 6375989319) (lf 6375989319)) (node (lf 2007251) (lf 138001998348358) (lf 2007251) (lf 2007251)) (node (lf 11543756811) (lf 972878685319921696) (lf 11543756811) (lf 11543756811)))) (node (node (node (lf 2483101701) (lf 9329000538) (lf 1071965575314260038) (lf 2483101701)) (node (lf 97318390292621) (lf 1032246) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526426882133) (lf 1103463281693196296) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178773) (lf 7969714090555602108424) (lf 3178773) (lf 3178773))) (node (node (lf 1695889) (lf 16107044888) (lf 1695889) (lf 1695889)) (node (lf 16644571321) (lf 126457528238156) (lf 16644571321) (lf 16644571321)) (node (lf 15101321377) (lf 1130491477466808342) (lf 15101321377) (lf 15101321377)) (node (lf 3375445) (lf 6124994649384040972300) (lf 3375445) (lf 3375445))) (node (node (lf 117657878806662) (lf 11544002650) (lf 117657878806662) (lf 117657878806662)) (node (lf 13356277897) (lf 12885934170) (lf 13356277897) (lf 13356277897)) (node (lf 16175177901) (lf 1103500666968145956) (lf 16175177901) (lf 16175177901)) (node (lf 3408255) (lf 6051252714582900473878) (lf 3408255) (lf 3408255))) (node (node (lf 1297089471455625232) (lf 1080987066341130336) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1843407) (lf 8412724221582542372950) (lf 1843407) (lf 1843407)) (node (lf 8523817079) (lf 1103500669115629636) (lf 8523817079) (lf 8523817079)) (node (lf 7113981963) (lf 7969786163542802956324) (lf 7113981963) (lf 7113981963)))) (node (node (node (lf 13221666949) (lf 126452897923174) (lf 8781650087062056714310) (lf 13221666949)) (node (lf 4228259887) (lf 112158642372662) (lf 4228259887) (lf 4228259887)) (node (lf 15101272279) (lf 1130522262853320712) (lf 15101272279) (lf 15101272279)) (node (lf 3277083) (lf 8191102041038283653128) (lf 3277083) (lf 3277083))) (node (node (lf 3288473609) (lf 112158642372632) (lf 3288473609) (lf 3288473609)) (node (lf 106115624272032) (lf 14362329174) (lf 106115624272032) (lf 106115624272032)) (node (lf 15504007363) (lf 1130494776270176282) (lf 15504007363) (lf 15504007363)) (node (lf 3440987) (lf 6051207677487115059220) (lf 3440987) (lf 3440987))) (node (node (lf 10404368998033136959498) (lf 131951865233462) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 58829979607107) (lf 1035940071327088716) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438324303) (lf 1103492970520854566) (lf 69826438324303) (lf 69826438324303)) (node (lf 116553869885451) (lf 8191102048734865047574) (lf 116553869885451) (lf 116553869885451))) (node (node (lf 15235063971) (lf 11543461942) (lf 15235063971) (lf 15235063971)) (node (lf 5704933395) (lf 117656200757334) (lf 5704933395) (lf 5704933395)) (node (lf 206716307161192) (lf 1130534363252768862) (lf 206716307161192) (lf 206716307161192)) (node (lf 15435874315) (lf 1071946878650482724) (lf 15435874315) (lf 15435874315))))) (node (node (node (node (lf 548869) (lf 136352327852152) (lf 7969903258232626429990) (lf 548869)) (node (lf 88859811120685952352403462) (lf 12886311018) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 9003002018649834406036) (lf 9150612004428334268512) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3219847) (lf 7305577260705321746440) (lf 3219847) (lf 3219847))) (node (node (lf 352267) (lf 1409048) (lf 352267) (lf 352267)) (node (lf 7583703057) (lf 1035951066443415606) (lf 7583703057) (lf 7583703057)) (node (lf 1008927826794610844) (lf 1130507969470382092) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3506485) (lf 8191210127429340741640) (lf 3506485) (lf 3506485))) (node (node (lf 14161207443) (lf 131948912263192) (lf 14161207443) (lf 14161207443)) (node (lf 11953940565910645915652) (lf 131956831289446) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 108203214782563847118798886) (lf 134702523744288) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457383) (lf 7305649324896429572116) (lf 3457383) (lf 3457383))) (node (node (lf 990879889489035404) (lf 12886179946) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 121509793849485) (lf 1035944469373599828) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177905) (lf 138001058758704) (lf 16175177905) (lf 16175177905)) (node (lf 116558702633044) (lf 828752502127362080) (lf 116558702633044) (lf 116558702633044)))) (node (node (node (lf 1335431) (lf 117656804606038) (lf 7969903263730184568880) (lf 1335431)) (node (lf 1333122667527847972) (lf 125355869323364) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 135804653084887) (lf 125352782151780) (lf 135804653084887) (lf 135804653084887)) (node (lf 3326217) (lf 8191029983444245594120) (lf 3326217) (lf 3326217))) (node (node (lf 7527046280383705464964) (lf 126450682740760) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 169328146415636) (lf 1572954) (lf 169328146415636) (lf 169328146415636)) (node (lf 123160269340830) (lf 1130493676355878932) (lf 123160269340830) (lf 123160269340830)) (node (lf 3211591) (lf 6124985642184786214924) (lf 3211591) (lf 3211591))) (node (node (lf 116558702747780) (lf 126452293746712) (lf 116558702747780) (lf 116558702747780)) (node (lf 1630279) (lf 1117009268706312276) (lf 1630279) (lf 1630279)) (node (lf 8121032807) (lf 1103473179177041956) (lf 8121032807) (lf 8121032807)) (node (lf 3252619) (lf 999900282278887444) (lf 3252619) (lf 3252619))) (node (node (lf 10671579287) (lf 1035945572509204566) (lf 10671579287) (lf 10671579287)) (node (lf 1695943) (lf 1035944470984310868) (lf 1695943) (lf 1695943)) (node (lf 2023603) (lf 138003608961118) (lf 2023603) (lf 2023603)) (node (lf 112159246352438) (lf 972865487422292000) (lf 112159246352438) (lf 112159246352438)))) (node (node (node (lf 4630618117) (lf 8456454155) (lf 118759604682840) (lf 4630618117)) (node (lf 97318390243469) (lf 12885639222) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526426882073) (lf 1103469878763061256) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162391) (lf 6493992579054663139336) (lf 3162391) (lf 3162391))) (node (node (lf 1302663) (lf 12885639192) (lf 1302663) (lf 1302663)) (node (lf 11732696719070564040734) (lf 123159530176596) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1013431976714764448) (lf 1130500273559961622) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3490133) (lf 7969732107153134878732) (lf 3490133) (lf 3490133))) (node (node (lf 48929945346069) (lf 131952939335792) (lf 48929945346069) (lf 48929945346069)) (node (lf 1777861) (lf 126456722964582) (lf 1777861) (lf 1777861)) (node (lf 1080994217999302828) (lf 1103512761596231716) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 10470121479) (lf 7969714098252183502870) (lf 10470121479) (lf 10470121479))) (node (node (lf 123708011454609) (lf 1117018062383415396) (lf 123708011454609) (lf 123708011454609)) (node (lf 1679505) (lf 9150593984532266614870) (lf 1679505) (lf 1679505)) (node (lf 8523800679) (lf 1130525565549002822) (lf 8523800679) (lf 8523800679)) (node (lf 9060728886) (lf 909828290805055524) (lf 9060728886) (lf 9060728886)))) (node (node (node (lf 188423) (lf 136348502573176) (lf 1071975465952804952) (lf 188423)) (node (lf 7449468971) (lf 116555346772022) (lf 7449468971) (lf 7449468971)) (node (lf 136904298930389) (lf 1130534357481406472) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244321) (lf 8191120055436793167880) (lf 3244321) (lf 3244321))) (node (node (lf 11879456909) (lf 1035944469373550616) (lf 11879456909) (lf 11879456909)) (node (lf 4765294659) (lf 868442) (lf 4765294659) (lf 4765294659)) (node (lf 1603338648727339044) (lf 138001058578458) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3277151) (lf 7305586274501646270484) (lf 3277151) (lf 3277151))) (node (node (lf 86871888846986) (lf 14228357204) (lf 86871888846986) (lf 86871888846986)) (node (lf 99740291233317385788735498) (lf 9150593979034708475980) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192058063) (lf 1130525563401519142) (lf 132507192058063) (lf 132507192058063)) (node (lf 125351036649479) (lf 855785094336987158) (lf 125351036649479) (lf 125351036649479))) (node (node (lf 12013887651) (lf 11543756854) (lf 12013887651) (lf 12013887651)) (node (lf 14295916691) (lf 1035951066443415642) (lf 14295916691) (lf 14295916691)) (node (lf 136905708437720) (lf 5534653800828964536328) (lf 136905708437720) (lf 136905708437720)) (node (lf 1138794) (lf 7969786164642314584102) (lf 1138794) (lf 1138794))))) (node (node (node (node (lf 548875) (lf 963886877550231636) (lf 972868785957175334) (lf 548875)) (node (lf 126455515504774) (lf 1008922876307046484) (lf 126455515504774) (lf 126455515504774)) (node (lf 1761367) (lf 1035951068054077536) (lf 1761367) (lf 1761367)) (node (lf 3285391) (lf 5682272789415183171592) (lf 3285391) (lf 3285391))) (node (node (lf 1400971) (lf 125355869110296) (lf 1400971) (lf 1400971)) (node (lf 132504104607919) (lf 1080989262411497526) (lf 132504104607919) (lf 132504104607919)) (node (lf 69825498701911) (lf 1103492968776024076) (lf 69825498701911) (lf 69825498701911)) (node (lf 3424567) (lf 891787499989942280) (lf 3424567) (lf 3424567))) (node (node (lf 1677893651) (lf 123152416636952) (lf 1677893651) (lf 1677893651)) (node (lf 125907840311491) (lf 16643981418) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143297191) (lf 1130511269347491872) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211631) (lf 6494001592850987663380) (lf 3211631) (lf 3211631))) (node (node (lf 4228128799) (lf 112160655884364) (lf 4228128799) (lf 4228128799)) (node (lf 14832738445) (lf 8412724220483030745172) (lf 14832738445) (lf 14832738445)) (node (lf 974899) (lf 1130522265537675312) (lf 974899) (lf 974899)) (node (lf 10469851147) (lf 828753601639006240) (lf 10469851147) (lf 10469851147)))) (node (node (node (lf 1597579) (lf 1035945568885194763) (lf 891817192172601406) (lf 1597579)) (node (lf 10994736874783047434250) (lf 136350985551978) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 9076798002144061571270) (lf 1117019159479009382) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3260685) (lf 6493947543058389352456) (lf 3260685) (lf 3260685))) (node (node (lf 647185) (lf 13690830872) (lf 647185) (lf 647185)) (node (lf 11437512784544503578662) (lf 1572970) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843297) (lf 134702523645972) (lf 1843297) (lf 1843297)) (node (lf 3342663) (lf 7010429357724455305228) (lf 3342663) (lf 3342663))) (node (node (lf 47832447000599) (lf 131949851967512) (lf 47832447000599) (lf 47832447000599)) (node (lf 12027736550504854511622) (lf 1035945574925123670) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 8121098345) (lf 1130500274499485732) (lf 8121098345) (lf 8121098345)) (node (lf 3449251) (lf 8191246162823429537812) (lf 3449251) (lf 3449251))) (node (node (lf 14966579351) (lf 123155772080218) (lf 14966579351) (lf 14966579351)) (node (lf 14966972619) (lf 9150666041026793046100) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 1130511271360757822) (lf 1859795) (lf 1859795)) (node (lf 117656804573238) (lf 828753601907441700) (lf 117656804573238) (lf 117656804573238)))) (node (node (node (lf 9463472261) (lf 123154363039840) (lf 972885278631592004) (lf 9463472261)) (node (lf 792728653582860428) (lf 12885770294) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 66526963769369) (lf 1130496974085505032) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293463) (lf 738665112659066888) (lf 3293463) (lf 3293463))) (node (node (lf 1695903) (lf 12885934104) (lf 1695903) (lf 1695903)) (node (lf 105565935485086) (lf 136353669906516) (lf 105565935485086) (lf 105565935485086)) (node (lf 6778806339) (lf 1130512368188047382) (lf 6778806339) (lf 6778806339)) (node (lf 3424599) (lf 747674510937079820) (lf 3424599) (lf 3424599))) (node (node (lf 18143619751945) (lf 112160655638582) (lf 18143619751945) (lf 18143619751945)) (node (lf 118760544960648) (lf 954875277229064268) (lf 118760544960648) (lf 118760544960648)) (node (lf 62129856929871) (lf 1130500274633703462) (lf 62129856929871) (lf 62129856929871)) (node (lf 3624075271) (lf 6493992586751244533782) (lf 3624075271) (lf 3624075271))) (node (node (lf 1008911880453079184) (lf 131951865233514) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1974497) (lf 8855464093750886432854) (lf 1974497) (lf 1974497)) (node (lf 7986798647) (lf 1130522267282505802) (lf 7986798647) (lf 7986798647)) (node (lf 14228217940) (lf 7969876235535350530084) (lf 14228217940) (lf 14228217940)))) (node (node (node (lf 1237127) (lf 12886179864) (lf 1237127) (lf 1237127)) (node (lf 11879702699) (lf 1008923970718318646) (lf 11879702699) (lf 11879702699)) (node (lf 52232909840411) (lf 1130488178260787212) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309863) (lf 7969786148149640167432) (lf 3309863) (lf 3309863))) (node (node (lf 1187977) (lf 116556688949272) (lf 1187977) (lf 1187977)) (node (lf 13624713411) (lf 125359358771296) (lf 13624713411) (lf 13624713411)) (node (lf 1099008066820260036) (lf 1130514567479771162) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3440993) (lf 6125012668180596998164) (lf 3440993) (lf 3440993))) (node (node (lf 88521223397517) (lf 15302099044) (lf 88521223397517) (lf 88521223397517)) (node (lf 112163810721930) (lf 9150666036628746534988) (lf 112163810721930) (lf 112163810721930)) (node (lf 1080995317645164718) (lf 1130534359494672422) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 9329000472) (lf 999900282413105174) (lf 9329000472) (lf 9329000472))) (node (node (lf 303139) (lf 14362706006) (lf 303139) (lf 303139)) (node (lf 48933972254741) (lf 125352782102618) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056429) (lf 6493884492663606050824) (lf 2056429) (lf 2056429)) (node (lf 16643981323) (lf 855785095410728998) (lf 16643981323) (lf 16643981323))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026937272333533268) (lf 1071947978162110502) (lf 77978150488493595035746308)) (node (lf 7046750245) (lf 1008923975818674262) (lf 7046750245) (lf 7046750245)) (node (lf 48934106488855) (lf 9150666047623862812768) (lf 48934106488855) (lf 48934106488855)) (node (lf 3350935) (lf 6272568599774962565128) (lf 3350935) (lf 3350935))) (node (node (lf 9887797105876965343236) (lf 442392) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 132504104607889) (lf 126452293746742) (lf 132504104607889) (lf 132504104607889)) (node (lf 69825364451407) (lf 134699570495500) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309887) (lf 8191327221019652587528) (lf 3309887) (lf 3309887))) (node (node (lf 10182981044251920580612) (lf 1035953265466703896) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 13758931077) (lf 16644030584) (lf 13758931077) (lf 13758931077)) (node (lf 1108012517094375590) (lf 1130514567882424352) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3408241) (lf 8191102047635353419796) (lf 3408241) (lf 3408241))) (node (node (lf 6375596059) (lf 1035944472997576788) (lf 6375596059) (lf 6375596059)) (node (lf 1695823) (lf 8486529211176512684116) (lf 1695823) (lf 1695823)) (node (lf 1666396739890462770) (lf 134702926594110) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 11543863386) (lf 7969786161343779700768) (lf 11543863386) (lf 11543863386)))) (node (node (node (lf 7158066364012550996100) (lf 117656804900950) (lf 104465953521726) (lf 7158066364012550996100)) (node (lf 95669055742090) (lf 15033172022) (lf 95669055742090) (lf 95669055742090)) (node (lf 9076798002144061472918) (lf 1117024657037197418) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3244303) (lf 6051252706886319079432) (lf 3244303) (lf 3244303))) (node (node (lf 1187979) (lf 15033171992) (lf 1187979) (lf 1187979)) (node (lf 16644571321) (lf 116561923440716) (lf 16644571321) (lf 16644571321)) (node (lf 193520556769312) (lf 1130522263658627092) (lf 193520556769312) (lf 193520556769312)) (node (lf 3293515) (lf 7969660049559096819724) (lf 3293515) (lf 3293515))) (node (node (lf 84023517546408279848181766) (lf 12886311068) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 15503909063) (lf 125357211287642) (lf 15503909063) (lf 15503909063)) (node (lf 1630363545428901930) (lf 1103489671851704356) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3219847) (lf 999880488116797460) (lf 3219847) (lf 3219847))) (node (node (lf 1297054836638023696) (lf 10470015066) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 16040845519) (lf 1035945568885227606) (lf 16040845519) (lf 16040845519)) (node (lf 2040053) (lf 1130525565012131902) (lf 2040053) (lf 2040053)) (node (lf 125353386082358) (lf 8781397866791225835556) (lf 125353386082358) (lf 125353386082358)))) (node (node (node (lf 10000375941) (lf 126452897759334) (lf 8191327255104513048646) (lf 10000375941)) (node (lf 1062946280693858444) (lf 1008918473160097846) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12691900407449987481624) (lf 1130507969201946632) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3522841) (lf 828753600028393480) (lf 3522841) (lf 3522841))) (node (node (lf 1140957193) (lf 1035940071326973976) (lf 1140957193) (lf 1140957193)) (node (lf 106115691389089) (lf 126458199326806) (lf 106115691389089) (lf 106115691389089)) (node (lf 6913024035) (lf 137998776467478) (lf 6913024035) (lf 6913024035)) (node (lf 3277145) (lf 972854492306014220) (lf 3277145) (lf 3277145))) (node (node (lf 10330573015638421454868) (lf 123155772080182) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 50032947060803) (lf 954875279644983372) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826572574799) (lf 1103489671985922086) (lf 69826572574799) (lf 69826572574799)) (node (lf 1138712) (lf 6494001593950499291158) (lf 1138712) (lf 1138712))) (node (node (lf 2886000675) (lf 131951865348208) (lf 2886000675) (lf 2886000675)) (node (lf 1728595) (lf 9150621006130030886998) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 1130534361910591562) (lf 16577781975) (lf 16577781975)) (node (lf 1138778) (lf 909817291662245924) (lf 1138778) (lf 1138778)))) (node (node (node (lf 1677795333) (lf 10469720088) (lf 1677795333) (lf 1677795333)) (node (lf 11745452199) (lf 117656200593462) (lf 11745452199) (lf 11745452199)) (node (lf 1558297154224209946) (lf 1130493675819008012) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195179) (lf 882806691161735176) (lf 3195179) (lf 3195179))) (node (node (lf 1204243) (lf 1035945568885194776) (lf 1204243) (lf 1204243)) (node (lf 15235375299) (lf 136354475212896) (lf 15235375299) (lf 15235375299)) (node (lf 1099008066820014244) (lf 1130534358689366042) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3391845) (lf 6493974571253223391252) (lf 3391845) (lf 3391845))) (node (node (lf 88521223348365) (lf 16644276344) (lf 88521223348365) (lf 88521223348365)) (node (lf 182524098199620) (lf 8412679184486756958292) (lf 182524098199620) (lf 182524098199620)) (node (lf 1974385) (lf 1130511270018580522) (lf 1974385) (lf 1974385)) (node (lf 8455913479) (lf 8191327228716233981974) (lf 8455913479) (lf 8455913479))) (node (node (lf 94569074278532) (lf 15436447846) (lf 94569074278532) (lf 94569074278532)) (node (lf 1531270608053633044) (lf 131948912394330) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1941725) (lf 5534689829625983565832) (lf 1941725) (lf 1941725)) (node (lf 1138814) (lf 972878685722574886) (lf 1138814) (lf 1138814)))))) (node (node (node (node (node (lf 90117) (lf 125357211574372) (lf 7969885243834116915238) (lf 90117)) (node (lf 3691307043) (lf 116561118855252) (lf 3691307043) (lf 3691307043)) (node (lf 119311307415701) (lf 8486529217773582450784) (lf 119311307415701) (lf 119311307415701)) (node (lf 1720444884563509310) (lf 6493920521460625080328) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1138699) (lf 131951865233432) (lf 1138699) (lf 1138699)) (node (lf 16040583343) (lf 131948912263222) (lf 16040583343) (lf 16040583343)) (node (lf 14832804045) (lf 1130500272888872972) (lf 14832804045) (lf 14832804045)) (node (lf 3375413) (lf 101164197412872) (lf 3375413) (lf 3375413))) (node (node (lf 10403094675) (lf 123151745499160) (lf 10403094675) (lf 10403094675)) (node (lf 11953940565911115702338) (lf 136354743648356) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 56631493189671) (lf 1103475377931894816) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359079) (lf 6493992585651732906004) (lf 3359079) (lf 3359079))) (node (node (lf 990879889489084564) (lf 123158188490848) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15906480331) (lf 963886876946251860) (lf 15906480331) (lf 15906480331)) (node (lf 202317723664432) (lf 138000118644778) (lf 202317723664432) (lf 202317723664432)) (node (lf 12886179847) (lf 828753601236353050) (lf 12886179847) (lf 12886179847)))) (node (node (node (lf 1597573) (lf 1117009264881107028) (lf 972878686393663536) (lf 1597573)) (node (lf 7046832165) (lf 117659287928918) (lf 7046832165) (lf 7046832165)) (node (lf 103367511405016791359471638) (lf 9150621013826612281444) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3211529) (lf 7305586267904576503816) (lf 3211529) (lf 3211529))) (node (node (lf 112711552966797) (lf 6040240152) (lf 112711552966797) (lf 112711552966797)) (node (lf 450611) (lf 13691781196) (lf 450611) (lf 450611)) (node (lf 123710025162911) (lf 1130488178797658132) (lf 123710025162911) (lf 123710025162911)) (node (lf 3227973) (lf 5682263784414951669772) (lf 3227973) (lf 3227973))) (node (node (lf 116558702747794) (lf 126450951569432) (lf 116558702747794) (lf 116558702747794)) (node (lf 125907840311429) (lf 1035944475413495892) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047274597) (lf 137999447556128) (lf 7047274597) (lf 7047274597)) (node (lf 3391859) (lf 882806691967041556) (lf 3391859) (lf 3391859))) (node (node (lf 10805829783) (lf 117658213892182) (lf 10805829783) (lf 10805829783)) (node (lf 7449731143) (lf 1035944469642133588) (lf 7449731143) (lf 7449731143)) (node (lf 2056439) (lf 134703731900490) (lf 2056439) (lf 2056439)) (node (lf 11543863422) (lf 999900283084193824) (lf 11543863422) (lf 11543863422)))) (node (node (node (lf 4630585349) (lf 136348502523994) (lf 999910180299456586) (lf 4630585349)) (node (lf 130304007577771) (lf 112163071557686) (lf 130304007577771) (lf 130304007577771)) (node (lf 48934106603545) (lf 1130484879457419272) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195157) (lf 8191075019440519381000) (lf 3195157) (lf 3195157))) (node (node (lf 1302667) (lf 16643981336) (lf 1302667) (lf 1302667)) (node (lf 1564735) (lf 13691076684) (lf 1564735) (lf 1564735)) (node (lf 123709890961569) (lf 1130493676490096662) (lf 123709890961569) (lf 123709890961569)) (node (lf 3391829) (lf 675616916899020812) (lf 3391829) (lf 3391829))) (node (node (lf 117658348609670) (lf 123156846313568) (lf 117658348609670) (lf 117658348609670)) (node (lf 1777863) (lf 1035951072483262560) (lf 1777863) (lf 1777863)) (node (lf 15906676941) (lf 1130525563267301412) (lf 15906676941) (lf 15906676941)) (node (lf 3441023) (lf 6125039690877872898070) (lf 3441023) (lf 3441023))) (node (node (lf 106113677910173) (lf 123155772325984) (lf 106113677910173) (lf 106113677910173)) (node (lf 1974479) (lf 8486511197877514797142) (lf 1974479) (lf 1974479)) (node (lf 8121147495) (lf 134703328591940) (lf 8121147495) (lf 8121147495)) (node (lf 131950455947318) (lf 792723701350400036) (lf 131950455947318) (lf 131950455947318)))) (node (node (node (lf 13221798021) (lf 126452293746699) (lf 999910174930747466) (lf 13221798021)) (node (lf 7449485359) (lf 963886874261880886) (lf 7449485359) (lf 7449485359)) (node (lf 136904298930391) (lf 1130525561388253192) (lf 136904298930391) (lf 136904298930391)) (node (lf 3293467) (lf 747672311913824264) (lf 3293467) (lf 3293467))) (node (node (lf 3288604689) (lf 963886874261880856) (lf 3288604689) (lf 3288604689)) (node (lf 106115624206496) (lf 15033172058) (lf 106115624206496) (lf 106115624206496)) (node (lf 1876069) (lf 1130496975293464602) (lf 1876069) (lf 1876069)) (node (lf 3473755) (lf 6124994653782087483412) (lf 3473755) (lf 3473755))) (node (node (lf 1270064574955216906) (lf 10470015030) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 99739700883462732043010058) (lf 112157300310092) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438291535) (lf 1130514568285077542) (lf 69826438291535) (lf 69826438291535)) (node (lf 117656804573208) (lf 747680008495218710) (lf 117656804573208) (lf 117656804573208))) (node (node (lf 11476983971) (lf 125355869110326) (lf 11476983971) (lf 11476983971)) (node (lf 6107619411) (lf 1080981566769725526) (lf 6107619411) (lf 6107619411)) (node (lf 206716307161176) (lf 134706147213416) (lf 206716307161176) (lf 206716307161176)) (node (lf 15436177510) (lf 828755801064947750) (lf 15436177510) (lf 15436177510))))) (node (node (node (node (lf 548871) (lf 12886007934) (lf 909818391173873702) (lf 548871)) (node (lf 95668720124038) (lf 131954281644144) (lf 95668720124038) (lf 95668720124038)) (node (lf 9002984002601856041108) (lf 1026943868799320160) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227907) (lf 7969660047360073564168) (lf 3227907) (lf 3227907))) (node (node (lf 614411) (lf 12886310936) (lf 614411) (lf 614411)) (node (lf 1369155862660497424) (lf 123152416636982) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1826911) (lf 1103489670241091596) (lf 1826911) (lf 1826911)) (node (lf 3522869) (lf 7453376393276635529224) (lf 3522869) (lf 3522869))) (node (node (lf 14161240211) (lf 8456454168) (lf 14161240211) (lf 14161240211)) (node (lf 14295802051) (lf 136354877866086) (lf 14295802051) (lf 14295802051)) (node (lf 108203214755541699262988326) (lf 138001058627616) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3391851) (lf 7969732111551181389844) (lf 3391851) (lf 3391851))) (node (node (lf 1302559) (lf 136352328024184) (lf 1302559) (lf 1302559)) (node (lf 130305886871693) (lf 116555346821204) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507124990128) (lf 1130507971886301232) (lf 132507124990128) (lf 132507124990128)) (node (lf 116558702665812) (lf 7969732118148251156512) (lf 116558702665812) (lf 116558702665812)))) (node (node (node (lf 1597575) (lf 1008923973335646294) (lf 8191327243009885143088) (lf 1597575)) (node (lf 1333122666856742920) (lf 126455380787302) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 122610110881943) (lf 9150666049822886068324) (lf 122610110881943) (lf 122610110881943)) (node (lf 3178765) (lf 675614717875765256) (lf 3178765) (lf 3178765))) (node (node (lf 7527046286980976582794) (lf 131948911968280) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 34638307680295) (lf 15033958496) (lf 34638307680295) (lf 34638307680295)) (node (lf 123160269275294) (lf 1130494775867523092) (lf 123160269275294) (lf 123160269275294)) (node (lf 3227975) (lf 6272559594774731063308) (lf 3227975) (lf 3227975))) (node (node (lf 1237015) (lf 131948912394264) (lf 1237015) (lf 1237015)) (node (lf 12027664488512300269574) (lf 116561118478420) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66528037642341) (lf 1130494776941264932) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375481) (lf 101165002719252) (lf 3375481) (lf 3375481))) (node (node (lf 12819095707) (lf 117658214023254) (lf 12819095707) (lf 12819095707)) (node (lf 1827023) (lf 1080980466318524500) (lf 1827023) (lf 1827023)) (node (lf 2056419) (lf 16443179112) (lf 2056419) (lf 2056419)) (node (lf 116557292929078) (lf 999887085186564128) (lf 116557292929078) (lf 116557292929078)))) (node (node (node (lf 2483200005) (lf 1035951068658057312) (lf 1071975470918910040) (lf 2483200005)) (node (lf 130304007577765) (lf 123158187999286) (lf 130304007577765) (lf 130304007577765)) (node (lf 66526963769429) (lf 1130491476527284232) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211543) (lf 828752500516749320) (lf 3211543) (lf 3211543))) (node (node (lf 1433735) (lf 126456722931736) (lf 1433735) (lf 1433735)) (node (lf 11732696719070564040734) (lf 125358553464916) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1859683) (lf 134702523662358) (lf 1859683) (lf 1859683)) (node (lf 3539285) (lf 738667311682322444) (lf 3539285) (lf 3539285))) (node (node (lf 18143619768329) (lf 136350985846904) (lf 18143619768329) (lf 18143619768329)) (node (lf 1613961) (lf 1080990367291932774) (lf 1613961) (lf 1613961)) (node (lf 1957999) (lf 1130534359360454692) (lf 1957999) (lf 1957999)) (node (lf 1138695) (lf 8191075027137100775446) (lf 1138695) (lf 1138695))) (node (node (lf 864779649745649808) (lf 125354795581540) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 16175079629) (lf 1008923972731666518) (lf 16175079629) (lf 16175079629)) (node (lf 8523800663) (lf 138001997692998) (lf 8523800663) (lf 8523800663)) (node (lf 8456159243) (lf 999900283352629284) (lf 8456159243) (lf 8456159243)))) (node (node (node (lf 319495) (lf 11544002584) (lf 1071978764487688286) (lf 319495)) (node (lf 4228243495) (lf 1080980466318344246) (lf 4228243495) (lf 4228243495)) (node (lf 16711885013) (lf 1130484879725854732) (lf 16711885013) (lf 16711885013)) (node (lf 3277089) (lf 8781415865796572561416) (lf 3277089) (lf 3277089))) (node (node (lf 1187981) (lf 116555346771992) (lf 1187981) (lf 1187981)) (node (lf 5033730115) (lf 16107044954) (lf 5033730115) (lf 5033730115)) (node (lf 1603336999258325028) (lf 1130507970409906202) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3318163) (lf 7969669061156398088212) (lf 3318163) (lf 3318163))) (node (node (lf 85772310036618) (lf 14362574934) (lf 85772310036618) (lf 85772310036618)) (node (lf 927853687049044106) (lf 9150611993433217990732) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 132507192058031) (lf 134701315325990) (lf 132507192058031) (lf 132507192058031)) (node (lf 125353386082328) (lf 891813891356016662) (lf 125353386082328) (lf 125353386082328))) (node (node (lf 15235113123) (lf 1573036) (lf 15235113123) (lf 15235113123)) (node (lf 1744981) (lf 123152416637018) (lf 1744981) (lf 1744981)) (node (lf 136905708437688) (lf 5682227753418909384712) (lf 136905708437688) (lf 136905708437688)) (node (lf 16107044871) (lf 8191147093527231856678) (lf 16107044871) (lf 16107044871))))) (node (node (node (node (lf 286739) (lf 963886874261880843) (lf 8781623047872106397734) (lf 286739)) (node (lf 1035923583015338118) (lf 1026937274816561236) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48934106587207) (lf 1080987063388291168) (lf 48934106587207) (lf 48934106587207)) (node (lf 3293443) (lf 5903633718300100444168) (lf 3293443) (lf 3293443))) (node (node (lf 1663115) (lf 126455380754456) (lf 1663115) (lf 1663115)) (node (lf 106114751766673) (lf 125352782102582) (lf 106114751766673) (lf 106114751766673)) (node (lf 69825498701903) (lf 1130514566540247052) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211583) (lf 8781541966586139164680) (lf 3211583) (lf 3211583))) (node (node (lf 5704425491) (lf 1080987063388209176) (lf 5704425491) (lf 5704425491)) (node (lf 125908377182403) (lf 1032298) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365720846534) (lf 1103490771094913056) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3285391) (lf 828753600833699860) (lf 3285391) (lf 3285391))) (node (node (lf 6375612447) (lf 963886878959517780) (lf 6375612447) (lf 6375612447)) (node (lf 15906480269) (lf 1008922871877861460) (lf 15906480269) (lf 15906480269)) (node (lf 811091) (lf 1130525564072607792) (lf 811091) (lf 811091)) (node (lf 11543830582) (lf 7969741125347505913888) (lf 11543830582) (lf 11543830582)))) (node (node (node (lf 1335443) (lf 1035945571368353878) (lf 909831590682116158) (lf 1335443)) (node (lf 1342130966160039946) (lf 1572918) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 8191327264458147414166) (lf 126452293779558) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293453) (lf 7010456377123196321800) (lf 3293453) (lf 3293453))) (node (node (lf 647179) (lf 14227767320) (lf 647179) (lf 647179)) (node (lf 11437512784544503578646) (lf 16107700336) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690018337) (lf 138001058529300) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162443) (lf 7231790286609372577804) (lf 3162443) (lf 3162443))) (node (node (lf 84022336846697872777953286) (lf 136347898544152) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 98531217821735768159698950) (lf 117660629942358) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076604459) (lf 134702523777060) (lf 61030076604459) (lf 61030076604459)) (node (lf 3473785) (lf 891794097059708948) (lf 3473785) (lf 3473785))) (node (node (lf 14966841503) (lf 126454307012698) (lf 14966841503) (lf 14966841503)) (node (lf 16040714443) (lf 1080980467258097748) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 1130512370872401982) (lf 1859763) (lf 1859763)) (node (lf 9060433974) (lf 7305658340891777351716) (lf 9060433974) (lf 9060433974)))) (node (node (node (lf 10000343173) (lf 123153758814219) (lf 1071964470836527172) (lf 10000343173)) (node (lf 1062946280693907620) (lf 12885934134) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12691792317210438565912) (lf 1130500272620437512) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3326231) (lf 8781388844198808289288) (lf 3326231) (lf 3326231))) (node (node (lf 1695919) (lf 954875276826345496) (lf 1695919) (lf 1695919)) (node (lf 105565935485086) (lf 14228111444) (lf 105565935485086) (lf 105565935485086)) (node (lf 6778806307) (lf 1130514567211335702) (lf 6778806307) (lf 6778806307)) (node (lf 3490135) (lf 792710507210866700) (lf 3490135) (lf 3490135))) (node (node (lf 48930482233365) (lf 116558702215222) (lf 48930482233365) (lf 48930482233365)) (node (lf 1663051) (lf 8265096220299510841420) (lf 1663051) (lf 1663051)) (node (lf 62129856929839) (lf 134702523793446) (lf 62129856929839) (lf 62129856929839)) (node (lf 9060139032) (lf 828752501456273430) (lf 9060139032) (lf 9060139032))) (node (node (lf 1008911880453062800) (lf 136349911810154) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1843345) (lf 1026938371241181270) (lf 1843345) (lf 1843345)) (node (lf 7986667575) (lf 1130525565817438282) (lf 7986667575) (lf 7986667575)) (node (lf 14362435670) (lf 882795693897973796) (lf 14362435670) (lf 14362435670)))) (node (node (node (lf 1368199) (lf 112160655638552) (lf 1368199) (lf 1368199)) (node (lf 11879702695) (lf 117654858416182) (lf 11879702695) (lf 11879702695)) (node (lf 50033349713947) (lf 1103469879031496716) (lf 50033349713947) (lf 50033349713947)) (node (lf 3408169) (lf 8191147077034557440008) (lf 3408169) (lf 3408169))) (node (node (lf 11879587985) (lf 117653784674328) (lf 11879587985) (lf 11879587985)) (node (lf 13624729795) (lf 126458870415456) (lf 13624729795) (lf 13624729795)) (node (lf 1099008066820260004) (lf 1130522264061280282) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3490145) (lf 6493947549655459119124) (lf 3490145) (lf 3490145))) (node (node (lf 121506840682651) (lf 15436316774) (lf 121506840682651) (lf 121506840682651)) (node (lf 113263322349706) (lf 1080976069211586636) (lf 113263322349706) (lf 113263322349706)) (node (lf 131957436039342) (lf 1130500274902138922) (lf 131957436039342) (lf 131957436039342)) (node (lf 131948911722503) (lf 101165136936982) (lf 131948911722503) (lf 131948911722503))) (node (node (lf 827429) (lf 1409114) (lf 827429) (lf 827429)) (node (lf 1531272257522516036) (lf 126450951569498) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2056413) (lf 828739306377019400) (lf 2056413) (lf 2056413)) (node (lf 16644137080) (lf 882806693175001126) (lf 16644137080) (lf 16644137080))))) (node (node (node (node (lf 1106053) (lf 1026937272601968724) (lf 7969903260431649685546) (lf 1106053)) (node (lf 3288653833) (lf 1026938374328189014) (lf 3288653833) (lf 3288653833)) (node (lf 47834326425623) (lf 1080987064327864416) (lf 47834326425623) (lf 47834326425623)) (node (lf 3482023) (lf 6493929528659879837704) (lf 3482023) (lf 3482023))) (node (node (lf 9887797105876965343236) (lf 12885344280) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 864788446912544912) (lf 131948912394294) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 105784551419033653416149022) (lf 1103512759985618956) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3350935) (lf 972852293282758664) (lf 3350935) (lf 3350935))) (node (node (lf 117108525670547) (lf 125351439925272) (lf 117108525670547) (lf 117108525670547)) (node (lf 15369674949) (lf 954875284074168396) (lf 15369674949) (lf 15369674949)) (node (lf 1108016365720617126) (lf 1103500666699710496) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3441009) (lf 747678908983590932) (lf 3441009) (lf 3441009))) (node (node (lf 4228112407) (lf 116558702395476) (lf 4228112407) (lf 4228112407)) (node (lf 5302214727) (lf 1026937270387376212) (lf 5302214727) (lf 5302214727)) (node (lf 2023669) (lf 138001461477438) (lf 2023669) (lf 2023669)) (node (lf 126455381057638) (lf 792721502327144480) (lf 126455381057638) (lf 126455381057638)))) (node (node (node (lf 1089541) (lf 123151745499147) (lf 999906881764573252) (lf 1089541)) (node (lf 94569476931722) (lf 15435874358) (lf 94569476931722) (lf 94569476931722)) (node (lf 9076798001593970114710) (lf 136347898544234) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260687) (lf 6125039683181291503624) (lf 3260687) (lf 3260687))) (node (node (lf 1187975) (lf 15301640216) (lf 1187975) (lf 1187975)) (node (lf 16644571321) (lf 13690945612) (lf 16644571321) (lf 16644571321)) (node (lf 15101321437) (lf 1130525562193559572) (lf 15101321437) (lf 15101321437)) (node (lf 3391821) (lf 8191020978444014092300) (lf 3391821) (lf 3391821))) (node (node (lf 84023517546408279781031942) (lf 112161730035788) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8486466157489704943750) (lf 126456722931802) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1630361895557480490) (lf 1130512369127571492) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3416479) (lf 1071938082557460500) (lf 3416479) (lf 3416479))) (node (node (lf 10625756950164884619280) (lf 1026943870812586080) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1695949) (lf 117654858448982) (lf 1695949) (lf 1695949)) (node (lf 2007269) (lf 138001460822078) (lf 2007269) (lf 2007269)) (node (lf 126452897726518) (lf 7969759141945038684196) (lf 126452897726518) (lf 126452897726518)))) (node (node (node (lf 11074117765) (lf 126453166194790) (lf 972886378143219782) (lf 11074117765)) (node (lf 1433647) (lf 1035940071326974006) (lf 1433647) (lf 1433647)) (node (lf 123709622509781) (lf 1130511267736879112) (lf 123709622509781) (lf 123709622509781)) (node (lf 3162395) (lf 7305658325498614562824) (lf 3162395) (lf 3162395))) (node (node (lf 2214731789) (lf 112157300195352) (lf 2214731789) (lf 2214731789)) (node (lf 106115691323553) (lf 14362165334) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504023779) (lf 1130534358420930582) (lf 15504023779) (lf 15504023779)) (node (lf 3342681) (lf 1071933684510949388) (lf 3342681) (lf 3342681))) (node (node (lf 10330573011789929414664) (lf 125354795368502) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 58829040083011) (lf 963882476483821644) (lf 58829040083011) (lf 58829040083011)) (node (lf 69826438324327) (lf 1130511269750145062) (lf 69826438324327) (lf 69826438324327)) (node (lf 12886007832) (lf 828753600967917590) (lf 12886007832) (lf 12886007832))) (node (node (lf 11208532131) (lf 1409078) (lf 11208532131) (lf 11208532131)) (node (lf 5839167571) (lf 1035945570495938646) (lf 5839167571) (lf 5839167571)) (node (lf 136356019618006) (lf 1130525566756962392) (lf 136356019618006) (lf 136356019618006)) (node (lf 15033491552) (lf 8191327236412815376420) (lf 15033491552) (lf 15033491552)))) (node (node (node (lf 1677860873) (lf 123155772080152) (lf 1677860873) (lf 1677860873)) (node (lf 12819226795) (lf 123151745499190) (lf 12819226795) (lf 12819226795)) (node (lf 1558295504352788506) (lf 1103473177566429196) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244331) (lf 891813890416492552) (lf 3244331) (lf 3244331))) (node (node (lf 1543675923) (lf 117654858416152) (lf 1543675923) (lf 1543675923)) (node (lf 1613893) (lf 15033417824) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1103472079396962336) (lf 1892455) (lf 1892455)) (node (lf 3424613) (lf 828750302298767380) (lf 3424613) (lf 3424613))) (node (node (lf 121506840682645) (lf 1278078) (lf 121506840682645) (lf 121506840682645)) (node (lf 182524098199564) (lf 8486466160781729382484) (lf 182524098199564) (lf 182524098199564)) (node (lf 62129856913457) (lf 1130512369530224682) (lf 62129856913457) (lf 62129856913457)) (node (lf 9060728856) (lf 972859989864153110) (lf 9060728856) (lf 9060728856))) (node (node (lf 125355869642914) (lf 1409130) (lf 125355869642914) (lf 125355869642914)) (node (lf 1531272257522401300) (lf 136347495776346) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 137455329968348) (lf 5682263782215928414216) (lf 137455329968348) (lf 137455329968348)) (node (lf 112163072041036) (lf 999900283486847014) (lf 112163072041036) (lf 112163072041036)))))) (node (node (node (node (node (lf 155653) (lf 126456723202150) (lf 8191246172719034187814) (lf 155653)) (node (lf 3691372583) (lf 117660630483030) (lf 3691372583) (lf 3691372583)) (node (lf 121510330671253) (lf 1026943867457142880) (lf 121510330671253) (lf 121510330671253)) (node (lf 3187075) (lf 828743704423596040) (lf 3187075) (lf 3187075))) (node (node (lf 106507) (lf 136349911810072) (lf 106507) (lf 106507)) (node (lf 8781505959783715651750) (lf 8456454198) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14832803997) (lf 134702523580428) (lf 14832803997) (lf 14832803997)) (node (lf 3391797) (lf 1071957875511640072) (lf 3391797) (lf 3391797))) (node (node (lf 14161191059) (lf 125351037190168) (lf 14161191059) (lf 14161191059)) (node (lf 11953868503918561476612) (lf 15301853284) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 61029808136231) (lf 1130496975696117792) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408231) (lf 828752501322055700) (lf 3408231) (lf 3408231))) (node (node (lf 990879889489084556) (lf 125357211746404) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13758980237) (lf 1008922871206723668) (lf 13758980237) (lf 13758980237)) (node (lf 16175194349) (lf 1130534359763107882) (lf 16175194349) (lf 16175194349)) (node (lf 12886179975) (lf 8191210137324945391642) (lf 12886179975) (lf 12886179975)))) (node (node (node (lf 1138823) (lf 1117009265149542484) (lf 101166881767472) (lf 1138823)) (node (lf 7046733833) (lf 11543593050) (lf 7046733833) (lf 7046733833)) (node (lf 119311441748119) (lf 1035953267077333092) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227913) (lf 7453160220494521352200) (lf 3227913) (lf 3227913))) (node (node (lf 6346382602072256233604) (lf 123151745204248) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12013813906) (lf 14228652116) (lf 12013813906) (lf 12013813906)) (node (lf 123160269340878) (lf 1103469879568367636) (lf 123160269340878) (lf 123160269340878)) (node (lf 3342661) (lf 5903624713299868942348) (lf 3342661) (lf 3342661))) (node (node (lf 116558232961156) (lf 1080990361923141656) (lf 116558232961156) (lf 116558232961156)) (node (lf 125908377182341) (lf 116561118314580) (lf 125908377182341) (lf 125908377182341)) (node (lf 66528037642343) (lf 1103512761327796256) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424627) (lf 909828289731313684) (lf 3424627) (lf 3424627))) (node (node (lf 12819112095) (lf 1008923974744932438) (lf 12819112095) (lf 12819112095)) (node (lf 7449862223) (lf 8855473099850629562452) (lf 7449862223) (lf 7449862223)) (node (lf 2023651) (lf 138002266783818) (lf 2023651) (lf 2023651)) (node (lf 1138742) (lf 101165808025632) (lf 1138742) (lf 1138742)))) (node (node (node (lf 1409392645) (lf 8456454151) (lf 111063023288394) (lf 1409392645)) (node (lf 95119232770189) (lf 116561118134326) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526963769431) (lf 1130485978969063432) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227925) (lf 720650714149552136) (lf 3227925) (lf 3227925))) (node (node (lf 1433739) (lf 1032216) (lf 1433739) (lf 1433739)) (node (lf 1432179319744348190) (lf 136353133035596) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 15101304993) (lf 1130494776001740822) (lf 15101304993) (lf 15101304993)) (node (lf 3424597) (lf 6125057699778824273932) (lf 3424597) (lf 3424597))) (node (node (lf 18143619768341) (lf 125355869569124) (lf 18143619768341) (lf 18143619768341)) (node (lf 1630345) (lf 123158188081248) (lf 1630345) (lf 1630345)) (node (lf 15906676909) (lf 134701181108260) (lf 15906676909) (lf 15906676909)) (node (lf 3473791) (lf 6493974572352735019030) (lf 3473791) (lf 3473791))) (node (node (lf 106113677893777) (lf 125354795417700) (lf 106113677893777) (lf 106113677893777)) (node (lf 1843405) (lf 1008923971389489238) (lf 1843405) (lf 1843405)) (node (lf 8121147479) (lf 1130534361507938372) (lf 8121147479) (lf 8121147479)) (node (lf 136348502523958) (lf 8781442902787499622436) (lf 136348502523958) (lf 136348502523958)))) (node (node (node (lf 1105927) (lf 136348770959466) (lf 1071967769371410506) (lf 1105927)) (node (lf 3154468903) (lf 116554273030198) (lf 3154468903) (lf 3154468903)) (node (lf 16711885015) (lf 134699302060040) (lf 16711885015) (lf 16711885015)) (node (lf 3178785) (lf 8781397851398063046664) (lf 3178785) (lf 3178785))) (node (node (lf 9731940489) (lf 1008922871206674456) (lf 9731940489) (lf 9731940489)) (node (lf 106115221553312) (lf 15301640282) (lf 106115221553312) (lf 106115221553312)) (node (lf 57731139018789) (lf 1130500273828397082) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490139) (lf 6493929535256949604372) (lf 3490139) (lf 3490139))) (node (node (lf 10404368998033136959498) (lf 1573020) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 99740291179273090748661770) (lf 8486511192379956658252) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110620845065368920025317422) (lf 1103500667102363686) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 9060433944) (lf 7969786155846221561878) (lf 9060433944) (lf 9060433944))) (node (node (lf 12013854883) (lf 11543593014) (lf 12013854883) (lf 12013854883)) (node (lf 14430150867) (lf 1117010363788755030) (lf 14430150867) (lf 14430150867)) (node (lf 206716307046488) (lf 138004682096744) (lf 206716307046488) (lf 206716307046488)) (node (lf 868359) (lf 828759099599880230) (lf 868359) (lf 868359))))) (node (node (node (node (lf 155659) (lf 112157300195339) (lf 8781559997477323096102) (lf 155659)) (node (lf 1035923583015338118) (lf 1035940076024807500) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 9003002017000365523092) (lf 1035951066711900256) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3252619) (lf 8191020976244990836744) (lf 3252619) (lf 3252619))) (node (node (lf 1155211) (lf 116559775957016) (lf 1155211) (lf 1155211)) (node (lf 106114751783085) (lf 1080987063388209206) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332690034775) (lf 1103490769752735756) (lf 53332690034775) (lf 53332690034775)) (node (lf 3359031) (lf 7969885227341442498568) (lf 3359031) (lf 3359031))) (node (node (lf 7748434236364146507923) (lf 1026943867054456856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15369543875) (lf 15436071014) (lf 15369543875) (lf 15369543875)) (node (lf 131407143526567) (lf 1130507970812559392) (lf 131407143526567) (lf 131407143526567)) (node (lf 3441003) (lf 8191093040436098662420) (lf 3441003) (lf 3441003))) (node (node (lf 2214846491) (lf 12886179966) (lf 2214846491) (lf 2214846491)) (node (lf 15906480325) (lf 1080980466318393428) (lf 15906480325) (lf 15906480325)) (node (lf 974947) (lf 1130512369932877872) (lf 974947) (lf 974947)) (node (lf 117658214260822) (lf 738678306798600224) (lf 117658214260822) (lf 117658214260822)))) (node (node (node (lf 1204363) (lf 1008923970718318603) (lf 972874283515314224) (lf 1204363)) (node (lf 1400875) (lf 1080990365949755494) (lf 1400875) (lf 1400875)) (node (lf 135804250415255) (lf 1080989263351119972) (lf 135804250415255) (lf 135804250415255)) (node (lf 3195149) (lf 8781325793804024987656) (lf 3195149) (lf 3195149))) (node (node (lf 253969) (lf 8456159256) (lf 253969) (lf 253969)) (node (lf 34638307581975) (lf 15302393956) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008928926440472734) (lf 1130496974890811412) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3260743) (lf 6493920523659648335884) (lf 3260743) (lf 3260743))) (node (node (lf 30238247673875) (lf 136347495776280) (lf 30238247673875) (lf 30238247673875)) (node (lf 12027736546106338197510) (lf 117660629811286) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584161893) (lf 1103475378200330276) (lf 7584161893) (lf 7584161893)) (node (lf 3408249) (lf 1071957876316946452) (lf 3408249) (lf 3408249))) (node (node (lf 14966579355) (lf 1080981568782991446) (lf 14966579355) (lf 14966579355)) (node (lf 1958095) (lf 1117009263874359380) (lf 1958095) (lf 1958095)) (node (lf 2056403) (lf 16845832296) (lf 2056403) (lf 2056403)) (node (lf 116553870131211) (lf 1071944679627227168) (lf 116553870131211) (lf 116553870131211)))) (node (node (node (lf 4630683653) (lf 1117015861950873696) (lf 130854232637544) (lf 4630683653)) (node (lf 130304007577741) (lf 125357211287606) (lf 130304007577741) (lf 130304007577741)) (node (lf 53332287332377) (lf 1130493675550572552) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227927) (lf 7305649318299359805448) (lf 3227927) (lf 3227927))) (node (node (lf 1695879) (lf 12885770264) (lf 1695879) (lf 1695879)) (node (lf 12886466734) (lf 14227947604) (lf 12886466734) (lf 12886466734)) (node (lf 6913040483) (lf 138001058545686) (lf 6913040483) (lf 6913040483)) (node (lf 3359063) (lf 6494001588452941152268) (lf 3359063) (lf 3359063))) (node (node (lf 48930482233367) (lf 11544002686) (lf 48930482233367) (lf 48930482233367)) (node (lf 14564237449) (lf 126456723128422) (lf 14564237449) (lf 14564237449)) (node (lf 62129856929895) (lf 1103475378334548006) (lf 62129856929895) (lf 62129856929895)) (node (lf 10470088728) (lf 720658410730946582) (lf 10470088728) (lf 10470088728))) (node (node (lf 1008894837821505680) (lf 1080990364876013670) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15101173905) (lf 8486529212276024311894) (lf 15101173905) (lf 15101173905)) (node (lf 8523800631) (lf 1103512763877933126) (lf 8523800631) (lf 8523800631)) (node (lf 1572875) (lf 101166076461092) (lf 1572875) (lf 1572875)))) (node (node (node (lf 581639) (lf 10469425176) (lf 581639) (lf 581639)) (node (lf 7449468967) (lf 116556688949302) (lf 7449468967) (lf 7449468967)) (node (lf 16711950553) (lf 1130485979237498892) (lf 16711950553) (lf 16711950553)) (node (lf 3227943) (lf 828759097586614280) (lf 3227943) (lf 3227943))) (node (node (lf 10805715081) (lf 1080980466318344216) (lf 10805715081) (lf 10805715081)) (node (lf 5033746499) (lf 16643981402) (lf 5033746499) (lf 5033746499)) (node (lf 1603338648727093284) (lf 1130511268944838682) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3375457) (lf 8191029990041315360788) (lf 3375457) (lf 3375457))) (node (node (lf 86871821664394) (lf 1278042) (lf 86871821664394) (lf 86871821664394)) (node (lf 927853687049044106) (lf 1026932873683042380) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131957436235982) (lf 137999850209318) (lf 131957436235982) (lf 131957436235982)) (node (lf 126452897726488) (lf 909828289865531414) (lf 126452897726488) (lf 126452897726488))) (node (node (lf 8338730055520019054755) (lf 13691617356) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933972369429) (lf 1080987063388209242) (lf 48933972369429) (lf 48933972369429)) (node (lf 1121531563521802424) (lf 6051162634893771505672) (lf 1121531563521802424) (lf 1121531563521802424)) (node (lf 16107044875) (lf 792724800862027814) (lf 16107044875) (lf 16107044875))))) (node (node (node (node (lf 548883) (lf 116557292978260) (lf 999890383721447462) (lf 548883)) (node (lf 3288653861) (lf 1035944474071318612) (lf 3288653861) (lf 3288653861)) (node (lf 52232775721031) (lf 1117015860944126048) (lf 52232775721031) (lf 52232775721031)) (node (lf 3318163) (lf 6051207670890045292552) (lf 3318163) (lf 3318163))) (node (node (lf 1155085) (lf 11543592984) (lf 1155085) (lf 1155085)) (node (lf 132504104607917) (lf 1080990361923141686) (lf 132504104607917) (lf 132504104607917)) (node (lf 69825498701855) (lf 1103503963892465676) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244351) (lf 7969903241739952013320) (lf 3244351) (lf 3244351))) (node (node (lf 5704458261) (lf 1117015860944044056) (lf 5704458261) (lf 5704458261)) (node (lf 14295867589) (lf 136355548954736) (lf 14295867589) (lf 14295867589)) (node (lf 1108016365720846502) (lf 1130512368859136032) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3309935) (lf 7010510426915794632724) (lf 3309935) (lf 3309935))) (node (node (lf 2080595991) (lf 116558702264404) (lf 2080595991) (lf 2080595991)) (node (lf 121509793800333) (lf 8855446078252865290324) (lf 121509793800333) (lf 121509793800333)) (node (lf 811059) (lf 138000521297968) (lf 811059) (lf 811059)) (node (lf 1409031) (lf 8191102054232423186464) (lf 1409031) (lf 1409031)))) (node (node (node (lf 1597587) (lf 117657073172566) (lf 972881985465417790) (lf 1597587)) (node (lf 10994736874783047434250) (lf 14362001462) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 9076798002144061571222) (lf 9150666050922397696102) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162383) (lf 7453178234893030866952) (lf 3162383) (lf 3162383))) (node (node (lf 647199) (lf 14362001432) (lf 647199) (lf 647199)) (node (lf 11437512780695877238806) (lf 16644571256) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 193520556818520) (lf 1130507970007253012) (lf 193520556818520) (lf 193520556818520)) (node (lf 3195211) (lf 7305577262904345001996) (lf 3195211) (lf 3195211))) (node (node (lf 84023517438318590189256710) (lf 11544002614) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 15503777987) (lf 1080981571198910550) (lf 15503777987) (lf 15503777987)) (node (lf 1630363545429098570) (lf 138001058660388) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3506553) (lf 8191327227616722354196) (lf 3506553) (lf 3506553))) (node (node (lf 8191210140627843104918) (lf 10469851226) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14966972615) (lf 1008923970718351446) (lf 14966972615) (lf 14966972615)) (node (lf 1728691) (lf 1130514569895690302) (lf 1728691) (lf 1728691)) (node (lf 123154362794038) (lf 7969741127546529169444) (lf 123154362794038) (lf 123154362794038)))) (node (node (node (lf 11074084997) (lf 125351439925259) (lf 909835983359918150) (lf 11074084997)) (node (lf 1062946280693907596) (lf 954875276826345526) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12691900403601495457816) (lf 134702523547656) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3408153) (lf 6272640657369000624136) (lf 3408153) (lf 3408153))) (node (node (lf 7600842271574581133446) (lf 1008918473160097816) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819218590) (lf 14362034262) (lf 12819218590) (lf 12819218590)) (node (lf 7181492323) (lf 1130522263792844822) (lf 7181492323) (lf 7181492323)) (node (lf 3178841) (lf 999900281742016524) (lf 3178841) (lf 3178841))) (node (node (lf 48929945329673) (lf 117658213859382) (lf 48929945329673) (lf 48929945329673)) (node (lf 50033081294923) (lf 8855392030659290234956) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826572574823) (lf 138001058676774) (lf 69826572574823) (lf 69826572574823)) (node (lf 1105944) (lf 7969732112650693017622) (lf 1105944) (lf 1105944))) (node (node (lf 1335331) (lf 10470015082) (lf 1335331) (lf 1335331)) (node (lf 1974417) (lf 1035945569153761366) (lf 1974417) (lf 1974417)) (node (lf 16712130791) (lf 134703731245130) (lf 16712130791) (lf 16712130791)) (node (lf 1106010) (lf 8191246171619522560036) (lf 1106010) (lf 1106010)))) (node (node (node (lf 1630343) (lf 116558702215192) (lf 1630343) (lf 1630343)) (node (lf 12819243183) (lf 1080981565829988406) (lf 12819243183) (lf 12819243183)) (node (lf 1558297154224275530) (lf 1130491476795719692) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522857) (lf 792708308187611144) (lf 3522857) (lf 3522857))) (node (node (lf 1319057) (lf 1008923970718318616) (lf 1319057) (lf 1319057)) (node (lf 14161600707) (lf 15033253984) (lf 14161600707) (lf 14161600707)) (node (lf 1099004218327990436) (lf 1130525562596212762) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3514795) (lf 828747003763834900) (lf 3514795) (lf 3514795))) (node (node (lf 86322065875085) (lf 1278058) (lf 86322065875085) (lf 86322065875085)) (node (lf 1679437) (lf 963886874530332756) (lf 1679437) (lf 1679437)) (node (lf 1080995317645164718) (lf 138001058709546) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 131950455947288) (lf 7305766419586253045782) (lf 131950455947288) (lf 131950455947288))) (node (node (lf 125905692565667) (lf 15033794656) (lf 125905692565667) (lf 125905692565667)) (node (lf 1531272257522515988) (lf 1080990361923141722) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007277) (lf 7969624018563054534664) (lf 2007277) (lf 2007277)) (node (lf 1106046) (lf 891813892429758502) (lf 1106046) (lf 1106046))))) (node (node (node (node (lf 1138821) (lf 1035944471588290644) (lf 999892582744703018) (lf 1138821)) (node (lf 7046832167) (lf 1035945573582946390) (lf 7046832167) (lf 7046832167)) (node (lf 52232641372183) (lf 1117015861346893920) (lf 52232641372183) (lf 52232641372183)) (node (lf 3514795) (lf 828744803935240200) (lf 3514795) (lf 3514795))) (node (node (lf 95118293082253) (lf 112155286749208) (lf 95118293082253) (lf 95118293082253)) (node (lf 1080961229026328720) (lf 136347495776310) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 105785658228184424664121374) (lf 1130534357749841932) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3547567) (lf 999873891047030792) (lf 3547567) (lf 3547567))) (node (node (lf 117108525670533) (lf 1080989262411497496) (lf 117108525670533) (lf 117108525670533)) (node (lf 14295801989) (lf 963886881375436884) (lf 14295801989) (lf 14295801989)) (node (lf 9076870067985174806694) (lf 1130522264463933472) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457393) (lf 7969786154746709934100) (lf 3457393) (lf 3457393))) (node (node (lf 6375596055) (lf 1080980469271363668) (lf 6375596055) (lf 6375596055)) (node (lf 6375989323) (lf 8855464092651374805076) (lf 6375989323) (lf 6375989323)) (node (lf 2056437) (lf 134703329247300) (lf 2056437) (lf 2056437)) (node (lf 11543592971) (lf 891813892027105312) (lf 11543592971) (lf 11543592971)))) (node (node (node (lf 872488965) (lf 126452897726554) (lf 999907981276201030) (lf 872488965)) (node (lf 95668988559498) (lf 868406) (lf 95668988559498) (lf 95668988559498)) (node (lf 1777753) (lf 1117024657439916144) (lf 1777753) (lf 1777753)) (node (lf 3293455) (lf 6493974564656153624584) (lf 3293455) (lf 3293455))) (node (node (lf 1302673) (lf 15435874328) (lf 1302673) (lf 1302673)) (node (lf 2031801) (lf 123158993305676) (lf 2031801) (lf 2031801)) (node (lf 15101321433) (lf 1130534358286712852) (lf 15101321433) (lf 15101321433)) (node (lf 3457357) (lf 666609717644263436) (lf 3457357) (lf 3457357))) (node (node (lf 86871553228934) (lf 116559776546900) (lf 86871553228934) (lf 86871553228934)) (node (lf 1630405) (lf 12885770330) (lf 1630405) (lf 1630405)) (node (lf 16175177957) (lf 1103492970386636836) (lf 16175177957) (lf 16175177957)) (node (lf 3359103) (lf 7010456384819777716246) (lf 3359103) (lf 3359103))) (node (node (lf 1297089471455674384) (lf 1035951070067343456) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 15101190349) (lf 1080981565830021206) (lf 15101190349) (lf 15101190349)) (node (lf 2007253) (lf 1130534361105285182) (lf 2007253) (lf 2007253)) (node (lf 126453166161974) (lf 828759099465662500) (lf 126453166161974) (lf 126453166161974)))) (node (node (node (lf 13221601413) (lf 1117019160485757030) (lf 8781623065464292442182) (lf 13221601413)) (node (lf 3288719403) (lf 112157300195382) (lf 3288719403) (lf 3288719403)) (node (lf 14564384981) (lf 1130512367248523272) (lf 14564384981) (lf 14564384981)) (node (lf 3195163) (lf 7453232278088559411208) (lf 3195163) (lf 3195163))) (node (node (lf 3288473613) (lf 1080976068271767576) (lf 3288473613) (lf 3288473613)) (node (lf 106115288670369) (lf 131955757547606) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789635) (lf 1130491477735243802) (lf 15369789635) (lf 15369789635)) (node (lf 3359067) (lf 5682272796012252938260) (lf 3359067) (lf 3359067))) (node (node (lf 1269787) (lf 126454307012662) (lf 1269787) (lf 1269787)) (node (lf 58829979623499) (lf 8855401037858544992332) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076833871) (lf 1103490771497566246) (lf 61030076833871) (lf 61030076833871)) (node (lf 116553869885447) (lf 7305658333195195957270) (lf 116553869885447) (lf 116553869885447))) (node (node (lf 11476967587) (lf 116559775957046) (lf 11476967587) (lf 11476967587)) (node (lf 6107603027) (lf 1080981565830152278) (lf 6107603027) (lf 6107603027)) (node (lf 2039929) (lf 1130534362850115672) (lf 2039929) (lf 2039929)) (node (lf 15301959780) (lf 972867686445547556) (lf 15301959780) (lf 15301959780)))) (node (node (node (lf 9739988966106397196292) (lf 125354795368472) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16040452267) (lf 125351037190198) (lf 16040452267) (lf 16040452267)) (node (lf 15101305045) (lf 1130494775330652172) (lf 15101305045) (lf 15101305045)) (node (lf 3260715) (lf 909828288926007304) (lf 3260715) (lf 3260715))) (node (node (lf 1812111379) (lf 1080981565829988376) (lf 1812111379) (lf 1812111379)) (node (lf 55531042086981) (lf 126459138850916) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616135) (lf 1130493677161185312) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457381) (lf 7969714097152671875092) (lf 3457381) (lf 3457381))) (node (node (lf 121506840682637) (lf 116561118724180) (lf 121506840682637) (lf 121506840682637)) (node (lf 182524098150412) (lf 963886875604074580) (lf 182524098150412) (lf 182524098150412)) (node (lf 202317723713640) (lf 1130514568553513002) (lf 202317723713640) (lf 202317723713640)) (node (lf 11544002699) (lf 999881587628425238) (lf 11544002699) (lf 11544002699))) (node (node (lf 125355399856260) (lf 16107536496) (lf 125355399856260) (lf 125355399856260)) (node (lf 119311307530437) (lf 8456585306) (lf 119311307530437) (lf 119311307530437)) (node (lf 69826438225983) (lf 5903624711100845686792) (lf 69826438225983) (lf 69826438225983)) (node (lf 116561118552148) (lf 101166210678822) (lf 116561118552148) (lf 116561118552148)))))) (node (node (node (node (node (lf 286725) (lf 131954281341040) (lf 891803992664358950) (lf 286725)) (node (lf 6912663591) (lf 12886311002) (lf 6912663591) (lf 6912663591)) (node (lf 9003002018649834406084) (lf 8855464099248444571744) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195139) (lf 7010429355525432049672) (lf 3195139) (lf 3195139))) (node (node (lf 221195) (lf 10470015000) (lf 221195) (lf 221195)) (node (lf 1450033) (lf 1026943867054456886) (lf 1450033) (lf 1450033)) (node (lf 14832738461) (lf 1103486371706159116) (lf 14832738461) (lf 14832738461)) (node (lf 3473717) (lf 7453340364479616499720) (lf 3473717) (lf 3473717))) (node (node (lf 10403111059) (lf 7114276888) (lf 10403111059) (lf 10403111059)) (node (lf 11953940561512599404548) (lf 15435907174) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 108203214782563847118798918) (lf 1130500274231050272) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424615) (lf 7010501419716539875348) (lf 3424615) (lf 3424615))) (node (node (lf 990878240020267148) (lf 126456723374182) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 130305886871749) (lf 1026937269984641108) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194289) (lf 134702523875376) (lf 16175194289) (lf 16175194289)) (node (lf 12886179979) (lf 6125057710773940551712) (lf 12886179979) (lf 12886179979)))) (node (node (node (lf 1204359) (lf 116557293273172) (lf 891809490222497840) (lf 1204359)) (node (lf 7046832137) (lf 1117018063457157220) (lf 7046832137) (lf 7046832137)) (node (lf 122610110881991) (lf 1080989262411546724) (lf 122610110881991) (lf 122610110881991)) (node (lf 3260681) (lf 7969669054559328321544) (lf 3260681) (lf 3260681))) (node (node (lf 7526974222789667537028) (lf 125351036895256) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 303125) (lf 14362869846) (lf 303125) (lf 303125)) (node (lf 1008928926440472734) (lf 1130491477332590612) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3162439) (lf 6051198665889813790732) (lf 3162439) (lf 3162439))) (node (node (lf 954848892909928580) (lf 1117019159478976536) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8412670172895966150788) (lf 1080980471687282772) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7584161895) (lf 1130534359092019232) (lf 7584161895) (lf 7584161895)) (node (lf 3506547) (lf 972878684514615316) (lf 3506547) (lf 3506547))) (node (node (lf 14966595743) (lf 1026938373254447190) (lf 14966595743) (lf 14966595743)) (node (lf 1695947) (lf 9150621005030519259220) (lf 1695947) (lf 1695947)) (node (lf 2023635) (lf 134704671424600) (lf 2023635) (lf 2023635)) (node (lf 12886007862) (lf 8191327234213792120864) (lf 12886007862) (lf 12886007862)))) (node (node (node (lf 2483134469) (lf 9060728922) (lf 999917876880851032) (lf 2483134469)) (node (lf 130303739125925) (lf 117660629778486) (lf 130303739125925) (lf 130303739125925)) (node (lf 53332287348761) (lf 1130488177992351752) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326229) (lf 6125057697579801018376) (lf 3326229) (lf 3326229))) (node (node (lf 1695883) (lf 116561118134296) (lf 1695883) (lf 1695883)) (node (lf 1432213954964602910) (lf 14227816532) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 15101272225) (lf 1130496975025029142) (lf 15101272225) (lf 15101272225)) (node (lf 3473749) (lf 828752500785184780) (lf 3473749) (lf 3473749))) (node (node (lf 13745439023113) (lf 11544002666) (lf 13745439023113) (lf 13745439023113)) (node (lf 14564253833) (lf 125357211336804) (lf 14564253833) (lf 14564253833)) (node (lf 15906480301) (lf 137999715991588) (lf 15906480301) (lf 15906480301)) (node (lf 3506559) (lf 828750302432985110) (lf 3506559) (lf 3506559))) (node (node (lf 123708011454621) (lf 1080989265364385892) (lf 123708011454621) (lf 123708011454621)) (node (lf 1974477) (lf 8855446079352376918102) (lf 1974477) (lf 1974477)) (node (lf 8121147447) (lf 1130514570432561222) (lf 8121147447) (lf 8121147447)) (node (lf 8456159239) (lf 882806693040783396) (lf 8456159239) (lf 8456159239)))) (node (node (node (lf 73735) (lf 8456585223) (lf 999917871512141912) (lf 73735)) (node (lf 4228243499) (lf 1035944469373550646) (lf 4228243499) (lf 4228243499)) (node (lf 15101272277) (lf 137997836943368) (lf 15101272277) (lf 15101272277)) (node (lf 3211553) (lf 7305676339897124077576) (lf 3211553) (lf 3211553))) (node (node (lf 10805715085) (lf 1026937269984591896) (lf 10805715085) (lf 10805715085)) (node (lf 1597507) (lf 15435874394) (lf 1597507) (lf 1597507)) (node (lf 1603338648727339076) (lf 134702523695130) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3244383) (lf 828744804740546580) (lf 3244383) (lf 3244383))) (node (node (lf 711654513434574986) (lf 13691486284) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 99740291233317385855918090) (lf 8855446073854818779212) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 110621361578709332299202606) (lf 1130522264866586662) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 123151744958475) (lf 792716004769005590) (lf 123151744958475) (lf 123151744958475))) (node (node (lf 15235080355) (lf 131952938975286) (lf 15235080355) (lf 15235080355)) (node (lf 14295916739) (lf 1026943867054456922) (lf 14295916739) (lf 14295916739)) (node (lf 136905775325369) (lf 5460866824533992112136) (lf 136905775325369) (lf 136905775325369)) (node (lf 1106026) (lf 7305703377987562766374) (lf 1106026) (lf 1106026))))) (node (node (node (node (lf 286731) (lf 1117004866834595916) (lf 8191327237512327004198) (lf 286731)) (node (lf 126455045701766) (lf 963886880033259604) (lf 126455045701766) (lf 126455045701766)) (node (lf 9003002018649834291348) (lf 8855473106447699329120) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260675) (lf 666607518621007880) (lf 3260675) (lf 3260675))) (node (node (lf 1269899) (lf 117659287601176) (lf 1269899) (lf 1269899)) (node (lf 132503030849709) (lf 123153758814262) (lf 132503030849709) (lf 132503030849709)) (node (lf 69825498701915) (lf 1130512367516958732) (lf 69825498701915) (lf 69825498701915)) (node (lf 3408183) (lf 8191246156226359771144) (lf 3408183) (lf 3408183))) (node (node (lf 1220629) (lf 1035951066443415576) (lf 1220629) (lf 1220629)) (node (lf 117111747289283) (lf 16107044970) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726941351) (lf 1103489671583268896) (lf 135805726941351) (lf 135805726941351)) (node (lf 3457387) (lf 738671709728833556) (lf 3457387) (lf 3457387))) (node (node (lf 2214846487) (lf 954875281658249292) (lf 2214846487) (lf 2214846487)) (node (lf 13758931085) (lf 116556688998484) (lf 13758931085) (lf 13758931085)) (node (lf 974931) (lf 1130514568956166192) (lf 974931) (lf 974931)) (node (lf 10469851143) (lf 6494001599448057430048) (lf 10469851143) (lf 10469851143)))) (node (node (node (lf 1335435) (lf 1035945571099918422) (lf 1071953475720249392) (lf 1335435)) (node (lf 1342097980609806346) (lf 126455380951142) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 122609976533143) (lf 1080990361923174502) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244301) (lf 6272586614173472079880) (lf 3244301) (lf 3244301))) (node (node (lf 385041) (lf 1572888) (lf 385041) (lf 385041)) (node (lf 65425170161703) (lf 15436611686) (lf 65425170161703) (lf 65425170161703)) (node (lf 122609909481630) (lf 1130500273425743892) (lf 122609909481630) (lf 122609909481630)) (node (lf 3293511) (lf 828743704692031500) (lf 3293511) (lf 3293511))) (node (node (lf 30238650343447) (lf 1117024657037197336) (lf 30238650343447) (lf 30238650343447)) (node (lf 12027736550504384708614) (lf 1008923977160851542) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8121032805) (lf 1130496975964553252) (lf 8121032805) (lf 8121032805)) (node (lf 3424633) (lf 7969885233938512265236) (lf 3424633) (lf 3424633))) (node (node (lf 12819095703) (lf 1117010365802020950) (lf 12819095703) (lf 12819095703)) (node (lf 13893198023) (lf 116556689129556) (lf 13893198023) (lf 13893198023)) (node (lf 2056371) (lf 138004682702958) (lf 2056371) (lf 2056371)) (node (lf 116557561364534) (lf 6494001601647080685604) (lf 116557561364534) (lf 116557561364534)))) (node (node (node (lf 4630814725) (lf 1117015860944044043) (lf 972881980096708670) (lf 4630814725)) (node (lf 130303739076749) (lf 126456722931766) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526426865689) (lf 1130494775062216712) (lf 66526426865689) (lf 66526426865689)) (node (lf 3277079) (lf 7969732104954111623176) (lf 3277079) (lf 3277079))) (node (node (lf 1433759) (lf 131954281152536) (lf 1433759) (lf 1433759)) (node (lf 12886466718) (lf 131955623329876) (lf 12886466718) (lf 12886466718)) (node (lf 7181475939) (lf 1130507970141470742) (lf 7181475939) (lf 7181475939)) (node (lf 3408215) (lf 828753600296828940) (lf 3408215) (lf 3408215))) (node (node (lf 48929945346057) (lf 1278006) (lf 48929945346057) (lf 48929945346057)) (node (lf 1777801) (lf 136352327729258) (lf 1777801) (lf 1777801)) (node (lf 69826572574827) (lf 1130496976098770982) (lf 69826572574827) (lf 69826572574827)) (node (lf 10470121496) (lf 6125057705276382412822) (lf 10470121496) (lf 10470121496))) (node (node (lf 1008911880453079196) (lf 126454307209318) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 16174915729) (lf 1026938369899003990) (lf 16174915729) (lf 16174915729)) (node (lf 7986798679) (lf 1130534361642156102) (lf 7986798679) (lf 7986798679)) (node (lf 13691347020) (lf 7969849213937586257956) (lf 13691347020) (lf 13691347020)))) (node (node (node (lf 1122439) (lf 1277976) (lf 1122439) (lf 1122439)) (node (lf 7449600047) (lf 117653784674358) (lf 7449600047) (lf 7449600047)) (node (lf 1117015867454570708) (lf 1103466580496564236) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3260711) (lf 7305703361494888349704) (lf 3260711) (lf 3260711))) (node (node (lf 11879456905) (lf 1117009263874179096) (lf 11879456905) (lf 11879456905)) (node (lf 13356277955) (lf 1032282) (lf 13356277955) (lf 13356277955)) (node (lf 130307497435301) (lf 1130512368456482842) (lf 130307497435301) (lf 130307497435301)) (node (lf 3408225) (lf 675621314945531924) (lf 3408225) (lf 3408225))) (node (node (lf 88521223397525) (lf 15033663584) (lf 88521223397525) (lf 88521223397525)) (node (lf 113263389532298) (lf 1080976068272013388) (lf 113263389532298) (lf 113263389532298)) (node (lf 131957436235950) (lf 1103512761730449446) (lf 131957436235950) (lf 131957436235950)) (node (lf 126453166161944) (lf 972878684648833046) (lf 126453166161944) (lf 126453166161944))) (node (node (lf 1351717) (lf 14228488276) (lf 1351717) (lf 1351717)) (node (lf 46734814781461) (lf 1080989262411497562) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905573990584) (lf 6124949611188743929864) (lf 136905573990584) (lf 136905573990584)) (node (lf 16107266160) (lf 8781442903887011250214) (lf 16107266160) (lf 16107266160))))) (node (node (node (node (lf 548899) (lf 1008922873824018516) (lf 8781650069469870669862) (lf 548899)) (node (lf 2617548809) (lf 117659287634006) (lf 2617548809) (lf 2617548809)) (node (lf 52232775720983) (lf 123153758896224) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326211) (lf 6124994647185017716744) (lf 3326211) (lf 3326211))) (node (node (lf 1206973497100812292) (lf 131952938975256) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 132503030833297) (lf 1117019159478976566) (lf 132503030833297) (lf 132503030833297)) (node (lf 69825364451415) (lf 1130525561656688652) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277119) (lf 8191264170624869285896) (lf 3277119) (lf 3277119))) (node (node (lf 5704425477) (lf 123153758814232) (lf 5704425477) (lf 5704425477)) (node (lf 15369609413) (lf 16107159664) (lf 15369609413) (lf 15369609413)) (node (lf 1071983720075411622) (lf 1103492970118201376) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3375473) (lf 7969741118750436147220) (lf 3375473) (lf 3375473))) (node (node (lf 4228112411) (lf 1026937273742819412) (lf 4228112411) (lf 4228112411)) (node (lf 8707854107422429315212) (lf 9150593983432754987092) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 679987) (lf 1130534360165761072) (lf 679987) (lf 679987)) (node (lf 1409163) (lf 747685506053357600) (lf 1409163) (lf 1409163)))) (node (node (node (lf 1597603) (lf 1117010364392734806) (lf 999903583229689918) (lf 1597603)) (node (lf 783720904639398026) (lf 737334) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 9076770979996205891734) (lf 1117019159881777254) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211535) (lf 8191047997842755108872) (lf 3211535) (lf 3211535))) (node (node (lf 81605370723245044590002182) (lf 737304) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1573049) (lf 1572990) (lf 1573049) (lf 1573049)) (node (lf 1585320401457315872) (lf 1130514567077117972) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260747) (lf 7453151215494289850380) (lf 3260747) (lf 3260747))) (node (node (lf 84023517546404981246148614) (lf 1409180) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 15503843527) (lf 123158187999322) (lf 15503843527) (lf 15503843527)) (node (lf 1630363545429098538) (lf 1130507971080994852) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3187075) (lf 972858890352525332) (lf 3187075) (lf 3187075))) (node (node (lf 1318945) (lf 131951865233498) (lf 1318945) (lf 1318945)) (node (lf 16040714439) (lf 1026938369496268886) (lf 16040714439) (lf 16040714439)) (node (lf 9224480056518695862450) (lf 1130522266477199422) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 123151745204235) (lf 747687705076613156) (lf 123151745204235) (lf 123151745204235)))) (node (node (node (lf 13221568645) (lf 125352782102535) (lf 8781560015069509140550) (lf 13221568645)) (node (lf 1062944631225090188) (lf 963882476215304246) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12691900407449987498008) (lf 138001058430984) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3490073) (lf 6494001586253917896712) (lf 3490073) (lf 3490073))) (node (node (lf 1187857) (lf 1026932871938015256) (lf 1187857) (lf 1187857)) (node (lf 106115691389105) (lf 123159664394326) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913024067) (lf 1130525562327777302) (lf 6913024067) (lf 6913024067)) (node (lf 3227993) (lf 101164465848332) (lf 3227993) (lf 3227993))) (node (node (lf 48930482233353) (lf 10469720118) (lf 48930482233353) (lf 48930482233353)) (node (lf 58829174317131) (lf 9150539935839179931724) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129856897103) (lf 1130507971215212582) (lf 62129856897103) (lf 62129856897103)) (node (lf 196619) (lf 738672809240461334) (lf 196619) (lf 196619))) (node (node (lf 2885984291) (lf 1117024659453182064) (lf 2885984291) (lf 2885984291)) (node (lf 1080987069697327248) (lf 8855473100950141190230) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 16712130775) (lf 138002266128458) (lf 16712130775) (lf 16712130775)) (node (lf 737291) (lf 891802893152731172) (lf 737291) (lf 737291)))) (node (node (node (lf 1122313) (lf 117658213859352) (lf 1122313) (lf 1122313)) (node (lf 16040468655) (lf 1117010363385823286) (lf 16040468655) (lf 16040468655)) (node (lf 1558297154224275482) (lf 1103472078054785036) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162411) (lf 8781442887394336833544) (lf 3162411) (lf 3162411))) (node (node (lf 1450129) (lf 1026938369496236056) (lf 1450129) (lf 1450129)) (node (lf 14161633475) (lf 131956428636256) (lf 14161633475) (lf 14161633475)) (node (lf 9003074083391570215076) (lf 137999044902938) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375461) (lf 6125039689778361270292) (lf 3375461) (lf 3375461))) (node (node (lf 121506572230797) (lf 16107405424) (lf 121506572230797) (lf 121506572230797)) (node (lf 42336231399437) (lf 8265105231896812109908) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407076245678) (lf 1130507971483648042) (lf 131407076245678) (lf 131407076245678)) (node (lf 136348502523928) (lf 8191210135125922136086) (lf 136348502523928) (lf 136348502523928))) (node (node (lf 125905692565637) (lf 15302230116) (lf 125905692565637) (lf 125905692565637)) (node (lf 12544182333624451366932) (lf 126452293746778) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007261) (lf 630578721601978376) (lf 2007261) (lf 2007261)) (node (lf 1032203) (lf 909828290939273254) (lf 1032203) (lf 1032203))))) (node (node (node (node (lf 1204357) (lf 116555346771975) (lf 891813893100847152) (lf 1204357)) (node (lf 7046750217) (lf 117659287765078) (lf 7046750217) (lf 7046750217)) (node (lf 103367511432038939215151174) (lf 1035953265735155812) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3383707) (lf 7010438362724686807048) (lf 3383707) (lf 3383707))) (node (node (lf 95118293049477) (lf 116553870131224) (lf 95118293049477) (lf 95118293049477)) (node (lf 1080969475564880016) (lf 8456585270) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 105785658223678075989245982) (lf 1103464382010146836) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178821) (lf 1071931485487693832) (lf 3178821) (lf 3178821))) (node (node (lf 85771907383428) (lf 1117018059967332376) (lf 85771907383428) (lf 85771907383428)) (node (lf 15369543813) (lf 116561118183508) (lf 15369543813) (lf 15369543813)) (node (lf 62129454243941) (lf 1130525562998865952) (lf 62129454243941) (lf 62129454243941)) (node (lf 3482023) (lf 792714905257377812) (lf 3482023) (lf 3482023))) (node (node (lf 6375858207) (lf 1117009266290393172) (lf 6375858207) (lf 6375858207)) (node (lf 7449731147) (lf 9150611997831264501844) (lf 7449731147) (lf 7449731147)) (node (lf 2007267) (lf 134703463465030) (lf 2007267) (lf 2007267)) (node (lf 11543863402) (lf 909828290536620064) (lf 11543863402) (lf 11543863402)))) (node (node (node (lf 1409359877) (lf 7114276871) (lf 108864000032838) (lf 1409359877)) (node (lf 97318390292645) (lf 16107044918) (lf 97318390292645) (lf 97318390292645)) (node (lf 53332287348821) (lf 1130480481410842632) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326223) (lf 828750301493461000) (lf 3326223) (lf 3326223))) (node (node (lf 1433745) (lf 868376) (lf 1433745) (lf 1433745)) (node (lf 16644571321) (lf 125358016593996) (lf 16644571321) (lf 16644571321)) (node (lf 123710025179297) (lf 1130488178931875862) (lf 123710025179297) (lf 123710025179297)) (node (lf 3490125) (lf 8781316788803793485836) (lf 3490125) (lf 3490125))) (node (node (lf 963857191810515078) (lf 117659288174678) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 14564253893) (lf 131954281152602) (lf 14564253893) (lf 14564253893)) (node (lf 16175177933) (lf 1130514568150859812) (lf 16175177933) (lf 16175177933)) (node (lf 3383707) (lf 8191048005539336503318) (lf 3383707) (lf 3383707))) (node (node (lf 10625756950164884619280) (lf 123155772162144) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 16174932173) (lf 117656200626262) (lf 16174932173) (lf 16174932173)) (node (lf 2023543) (lf 1130514570298343492) (lf 2023543) (lf 2023543)) (node (lf 7113981959) (lf 7305703376888051138596) (lf 7113981959) (lf 7113981959)))) (node (node (node (lf 11074183301) (lf 1117019160754192486) (lf 999907975907491910) (lf 11074183301)) (node (lf 3288719399) (lf 1080976068271767606) (lf 3288719399) (lf 3288719399)) (node (lf 136903762043093) (lf 1130514566271811592) (lf 136903762043093) (lf 136903762043093)) (node (lf 3244315) (lf 7969741112153366380552) (lf 3244315) (lf 3244315))) (node (node (lf 2214731785) (lf 1117004865827602456) (lf 2214731785) (lf 2214731785)) (node (lf 106115624272048) (lf 136353804124246) (lf 106115624272048) (lf 106115624272048)) (node (lf 15369789603) (lf 1130493676758532122) (lf 15369789603) (lf 15369789603)) (node (lf 3391835) (lf 5903633724897170210836) (lf 3391835) (lf 3391835))) (node (node (lf 1270031589404983306) (lf 10469851190) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 58829979639883) (lf 963882478899740748) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076833839) (lf 1130512369261789222) (lf 61030076833839) (lf 61030076833839)) (node (lf 116557292929048) (lf 7969741119849947774998) (lf 116557292929048) (lf 116557292929048))) (node (node (lf 12013838499) (lf 117659287601206) (lf 12013838499) (lf 12013838499)) (node (lf 5704933443) (lf 1117010363385987158) (lf 5704933443) (lf 5704933443)) (node (lf 1693419988264484952) (lf 138003608305758) (lf 1693419988264484952) (lf 1693419988264484952)) (node (lf 15435874311) (lf 999889284209819684) (lf 15435874311) (lf 15435874311)))) (node (node (node (lf 9731907717) (lf 126454307012632) (lf 9731907717) (lf 9731907717)) (node (lf 12819226791) (lf 126450683035702) (lf 12819226791) (lf 12819226791)) (node (lf 15101305037) (lf 1103475376589717516) (lf 15101305037) (lf 15101305037)) (node (lf 3309867) (lf 972878683709308936) (lf 3309867) (lf 3309867))) (node (node (lf 1812127763) (lf 1117010363385823256) (lf 1812127763) (lf 1812127763)) (node (lf 46734412128261) (lf 15301689444) (lf 46734412128261) (lf 46734412128261)) (node (lf 61029942616103) (lf 1103473178908606496) (lf 61029942616103) (lf 61029942616103)) (node (lf 3506533) (lf 720657311219318804) (lf 3506533) (lf 3506533))) (node (node (lf 121506572181645) (lf 117660630351958) (lf 121506572181645) (lf 121506572181645)) (node (lf 13758980293) (lf 8855401042256591503444) (lf 13758980293) (lf 13758980293)) (node (lf 1657386792662138928) (lf 1130522265135022122) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 10470088758) (lf 1071939182069088278) (lf 10470088758) (lf 10470088758))) (node (node (lf 125355869642884) (lf 16644407416) (lf 125355869642884) (lf 125355869642884)) (node (lf 119311307530389) (lf 131949851967578) (lf 119311307530389) (lf 119311307530389)) (node (lf 1720444884563640414) (lf 6051198663690790535176) (lf 1720444884563640414) (lf 1720444884563640414)) (node (lf 117660630179926) (lf 1071957877524906022) (lf 117660630179926) (lf 117660630179926)))))))
set_option maxRecDepth 524288 in
private def p33158 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c5128ce51b26363c07f83a508e214cc1b3915102c145be3898660944b0884304808118bd18261348089073e14cc51282310cf2182431b80b701c633742388d1e801734c466f8cfd1a8634fc07f80e30015458613f82d4a26317c413f916904a60b543ccc033226a00dc06881b3035e0dcc65f8cd319ae14cc2388a248cb7331c6828d7319c636046be80e304c6021c07f800b874a11c400541ff8be21e6432d808d03fe458413f913104a645a60f1823ca2cf0b5c166516183fe352c32d91611ae2085c6348051214d44c689882cca23705c48a441ffa23607fa89fc3370a25446e88d80cb22ce44fc63451678cb61e6488d827f1ae209248acc21b1b2d44fe32d805b22c2020288dc65b0f3209246cb82451b0a016c8b0913f214e31a232dc65b0186459a32dcc9d0f32458c8aa8d2701b609d404285f10cb6361412b915922ce03240d981af0356378466d8cf92236052c0a29168a23701a4889911b227602dc132820b1ae145b6099916b8c96182432e815ea2cf1e648b1827522cd45a665e8c6900be43228acc79922c609d48ac9167a2620b428accc9d0f32458c8aa8d27006644d467c865b1b0a17c412b81db1ae20994035803701b6446c04280d1036606bc1b98de119b6376488980ff08e245628b2c7390cb9196e64e879922c6455469380db223609d4042823f047a352c0198037008e44d467c80970c56181432d916505a203440d981af06e6378466d8dd901fe11c40b051658f3244c48b1c5f104aa0964048827b22b945863cc85f1017202f405f82d1052603ac12a915f84b245760ee823ca2b71cdc353515982c202dc8abc65d0c231ce431b400b82c2197433086090c2218dc35b80b700160d8a8aac1a504ea454e16d82d0a2a3198438986b6a27703fc034913aa29f038c0dc914d816e452e88b8664a293023c0b45147859a451616a827505c9450e05e829aa283069416c82d0a27f019c071911b04ba022416a81b3035e06ac6f08cdb19f2444c0a5913d81fe02dc89dc6350c6e18e430286090c1a199432e864d037605842468134a2730394040513583564212897c101027944a632787130cdd447e32487370c41441e3338dc58e72190a3ccc7991b8a0b523ccc799225244ba6e2d10704fe09d46b88d97042a07ec6a547998f32447c2d685a3017a06cc0d781ab034a378466d8cf901fe37146ec90c7226944de0a18345086144d66e7843b083a285a899c73f0e4144be2d685a3036606bc0d58de119b633e42388dd9218e44bc6e7513185ae36ba897c43b083a288a890c091224144b61c2836ea173024c85c512b8c2a19c2894c5f30b5a168c06180d1036606bc0d581a51bc233e424b84711bb2431c1b7843b127e0e140c25127a18e10ea892c0510101448e3a0870b8e761c2a890c27b0471447e88d81ff9a4e44746d741fb83f600840ff511d85b20b3288dc18b031a063c67c8cdb2233023c88c5107a21e441a88cc10702d9445e39b86349b8b33e488980870be611c44a08161030a060c3308059015218441ba86b706c60bac1c78dc4a22b0164052511387420e74888cdcf218e3762887c0c901960b52883d10d221e09fc13a8d711b2e086c8838c68a21f4434166910718d236bc16b8d97043608846b8871d1a95441e8838080a21b02f405f82d4a21701cc884c27f0e3b076c105461b8c361c72883c5f10b56167402a805709ed420e84185dea20b008c01b81f8a20317cc2d6859d2201440e0768080a2030c6c2035085811e05b2167c5c121090b3616780cf059943fe2de83150906101a0f2c1e503ce16da2f4c5b908d617a287ec3f521f71b242f1861d8c3a1cd230fc61f0e7943e62e08602a1ef1cb4342c73b0d09187e30f872b0bc543d62e085e2a17742ec01c50f38d8a0fd2878c5cd0c051a3639f868ca1df12d4361873b0ddd43b61ee83f4a1d70f6c86b50e98bae16e423285e8a1cf0a8c10382b08e4b1c942cc46c58e621b12872c0f505c9195e30e8656a1c71b0436ec73f0db943862dc85e8a1bf107c86ec6c10d9b1cfc36650db85c6436614c829101a9435e2e984470262108286ac5ab0b3e424a38bc5ff0afa1cf439f8716a1a7177c868c4b5219f1cbc39886f0a19b16ec27885f9080d432e1ed83f2a19301bc1b5c0ef0101073e23e81cf039a069416f42f385e60daa863c093075e0bcc1b950c58202047a861c11f006607f2860c0c101a2073285fc6ad217b1c4c32750bb83be07842db50b987620dca85bc5d7094942d603a85e90baa175c19d50b387720352858c3ab215942be79a8eed08323cc2856c1a7094d42ae07681a3039942a607690a780de0202852d09b212d074e0808120839f074c05e81ce8bdf11b42f750a38b7217ba850c2770ae90dae04983af06d510e62d1843515b510ce21c85a70865427e26285faa13b12ec2fd509798be11c463144a981260bc484b44a589520344252509b834e130484cc3ab0955425e1bf83a706d542562e384510bc5424e24385faa1230d7429c508f8bc213a4846c72d0df31cec37c508b88fe17ea844c35d08f5421e1e083d301a942162f0860121071cac840c73f0e7941fe2e284490bc541f60858166a0f716c42d385190a2641e6140820aa0ef41dc5ca8441178d41de222844b16fd41d62e385e2a0e70f9c1f48038a0e3078c13c8212a0df1234836c3e308e9) (ReplayFast.packedGroup 6 0x28b445f51698be633a416c9109830625d2306c5f123e233a48b38ce52212337c10a860d19c2094c13f9168a21347c48b38ce5221a442402f918b19c1458e2e085e0a28f451c67481a522aa44d488d8033003e458c0fc5147a28e06ac6745221811e17c414382e3034205b40b4911b0066009c00f81c503f2020412a8c59047a086c13c8d56869b0d346a846df8e761b7a516d1190be60b6416b81ab226a44340b482d5003e06241418081012a48846358a2d18a54886660922102a23112867c4b7219e178a397c7310e5d489e31e80b6a44b33ac88c8ccea44745548b15221a44206bc88c813d0202328a910ccbf23e2328290fcccd223233a290ec6d30dea1d1a361c73b0d85486e11e8d76a43333e458985fd213633d290bc2ad147948560e382e28c07172c2488602a42736d41cf8dbca423023c11d82390066033c842520f8342446a906c521211d44660d49118a417023c081817502d54456073911498d7052c0a38ca7223631aa39ec73f0e7a43e2321c6430e72188a903cce30a6633c28fdc05523f5425e84b8c46a40b00748fd5141875a0352890c25d04be353a88ec2271ad932a602991fa8c1b32a4143834d240a0a0c8a09207237a44848ba910f05aa03440d985730af244746628d4f0c1a35a4034825d0516474e1d0839d23a54476105802103b647ec88e8c670442351a904c49719ad481e0d782d4a40b0a1c1a68283240706ac16a5201844234aa8f8c103226944761118227189e31340ed81f8995347c48fe8283228247ec00f805300aa44748ff8889042a32a40a28cc2a3ff01c40d7813ca37b46f465f818d198147f61438a2c8ac701ac31d866f016e158c1044231846202dc30886788cef1cdc33b51fb80de4762516d1f3068a0d3400585a30b56147403781ff0be203c4040805122c6162c8e48a2ca3f30e9c1b951f7895e12ac25e8436a3eb0e8c1cc8c8f068a467a8f9c34d23e3086c10e8c66a3df35f48638d7aa3db426c6e951eb86de323c1ba91e9807a02628f3c1d90a0a08228f2c7290cd9478e0ec8533046147866638cad18a2477e0a38132a3bb038406e8c3ea3b7085410d8c4ca3b303c4040511d80aa085467e460580e206bc88e910d05aa0314069827b0c0a038c06e91bf224a31d2302d11922ea01c4302813d003e020410d8c50a3a319a48e6c7290c491816302911900e204f400f918b8102086c6234605a23201c42f9813d0286007c01a810101020dcc0c1918b0c0a19948ec91cd0436310a8e6d1d12399476610d8c4aa3a305440a98c5f18c214cc21590971369473610d81b91895462e03582630c6a02dc1cf83a304361e3e62f90c718b90d360ff8263001618348c5834d00e206bc88e82d5018a034c13d8d4f027a44646708d01031a47542f9803502020dcc0c18d630a661e3c4da80b708e218d46b48605095619948e1c4b103790d36005918b0c1a33141a6818f033a4744680518b8106021c0448ce11a9e06ac8c5460d81ae0384627806f23990d360058cc500d207fc8ea8263016e18d431c86050c1a199432686ab23b2353c1a6911d1a010d3603491d52386052c0a2814d189e32ac6b38053068e0d348538d5f1ab602f40608d6d05d2472c27e8332a387470c0348135082206fc25884a51ad2107424684911abe2ff486385331ac54766048827b047208f48b180210052077469582212272313a8ebc14b037147561cf83a323a7358c8638d5ea3a3426c6b451cf80d202dc89f813aa39b038406e8c4f224a31f28e1c0f901fe470a8e5c411083a12bc6b451c989fe14146e551c781ea131c0e851c581c203748968c3ea38744d467051c181a20b52647c093218e0dbc1c28c8ea37f038c0708c4aa37b063c0ca8cdca377358c2828dc6a3731ce431651b7a25a31f28dacce119e214148638ceea36713a4899c59922661bda8d8c05b014946be39c8678a35b071c1725185876a4612516ca2d145546ae0c691a9816e026431a87370c55469e046805101494696586854f160d468e2f991a180a2014c0c34a2d945e153c516512d874e44b28cfc39f0746371a30cc6b1016e186431f519d8c1a466e31c80b6a33302dc1968639232f1ca4355519580d601b46af51939b1a464628282ed066544b6046912ca31f0bb420e8332a31b1414196518ba10a09ec8c4c0330479461e88d8d06a30b10bc2575183873e0e8c8c0cd8f218e36328bfc53305da11c41b44609a18e3722005c1ff001618248bd827f22fb069416a428b851602da512c053010125060498799874e0352304d163224209fc03985f32282443416a820b018603440c581b30356008401b81d503b606141b987990c1233946c989411b1d1826034917d0c1201a45128d3ea2fb17cc0c28ce31afa36044a0c47112811e660d780c322421e64663400b84fe01cc38e800aa2f70b9416646818d0202da8bcc7290c9944fe32687290c711a0631d90bd026518562d585a3227d0a2e31e828b0c2a1a028bbc53319a545d6043808919c545ce02d81f8a22b02340bc9114a2e31cdc324515180a244c289ec069227944c60398080a22f02dc32dd1170c41002e005836784fe0586039820a801717c413f808d22d2094c0ff8021006600dc89a9161017a03440c581b3034a02a41b98375001606bc32d400b806644d40ea80210be209fc8b4825300e60224134913100d2)) (q (ReplayFast.packedGroup 6 0x498e9349262a4db13ec2bb5263842e087c931526b9b0a48ec6a5526980ce052c0c592330c9e1c4c33e808703b20994117525b831603440678d3103b2099405b8209230613ec8aec5771b2d34be06792450536350c69781b322ba34da92cc06700f9495604b8c7ca4330f1c1b7520fa25a35f26c1c26704ba362a516c0d1019e0e6c1cf8dc91bc215762888576816702cc0d6855d1ad2494c6a182251bbd02ce516855d0342062c06880cf018602cc9078d01029634ec6c18d4f047a00dc0ee83731a56358c04592190e7218b404b8c7d248a08846a852198cce06e26c1c55d1a76474c51681a11a02052c0d58d57241e062c033808904ce43f269dc03d007e31f49058caa8e3b019c021807c816728b40d080d1019e1c74059839d074a0e8488985770a22371c68a8c8f029600f491b471d835634ec38e82251b751c7669d923d0e3a360a6a3c26f1b091c7669d871d0d561ca431c815d087206840c580d1019e019c03b808904ce02dc06f91bf1a0e495429992189a771c7435587290c7206840d5818b00ce494c92d8d3719fa022413380df016d1c7651680cf0192351c92c871d01a2030c0338d3f218e0dcc69d82e7083a0caa92dd23d24a634ba92ccd4724ab034406780c90186082c01b8373044a375a6a3d23d02ba10e46a3853324a634bc6c1c2251b05494e06780c90e39351e51680cf0192019c105821103b613ec8c78d471a9608946f24d478a2234ec1128dca994308841138d46945b446466c8a2d044e3322109c21309f60cb2516d1190aba33140648a2d1986089466c455d834206b40d591190316033c033855d1982333c66b80df04d6494c65091190aba086c664455d834201dc92d855d01be46fc683455da4b649540ae8439034206b40c580d1019e019c10d82171a0e34c42ae87130cd64962933c3a52225499668c90c71a29496e0d08217043e497492d9263a4c6351a164c5fd0591498e91d8d82a4c31c4c34b525f9a0a48ec67e525d81be348a92dd25502ba10e40d081ad0316034406780670aba1c4c3358d2324b3062c8eb5255835649541569257843e36ea8a5c0b7229606fa92ac1ab2232495410d9250a4ab44640d68cd724a606ac667826b0342330406f818b019e019c650d255016e18d439b862b194231b48b6c03d012d328688c81ad19ae494c0d58ccf04d6068466080df0316019c0679255016e18d439b8665241632840a8916ca4ab02240428cc7248a31b2929c39d0742334c8638cd0a4a3362c1568cc8a2db068488c818b037233022aec26503b2022431d866f016e082427d855d0aee444c6f0515d81fe065404482ad22d9184600c80b70c22181a31ec63d045e19fe375867e9a6334c46b9809122b948ee0ee923aa49f1aac195524d80e206c4215813ea4970dcc6c746a38e521a8a924c1dd04a9491e08091fe8d631a6c3585245811a090411c50c582f24312921c05b048a49060ee81f8a47f18dc05b5157816e455c0af520f81be0364680920f18f948f604881e2a477024411f823a98c332e463052398bba0af291bc06701b2025c03e9235a39a18ba919c0ff026548c61f1848d08ed48be2468c0aa45b01cc516522b87ba0fca65dc089045d185665d80b68ad315a430a5229a10a040c0c45225811e17cc00f805f00b605ac0b681a1031148862f8825904ae487e138823ca433329c6934c6b80ce037c0c781b9026645e43344169811e05a42f990850206062404a911918d632840a88cc0a41301bc029910286d701bc029836aa3631aac19646338cfe1bac319429b81d2092414d518b811a03a412491b0a2d3087c67b514d844633da0f1c1e304f208f28a3c881022a266a309c67f00321bac309510984e6082a87ec0b70cb7196c03e4d89803e014468ec18902d533568a681bc99771c4c31d4cb9997233040ab8c449973053c0a68c4a98c3335468e814b18c12b6e05e80c914491836176832a8873183455882c316261f9c21c8adb197e32ec080813d034606c467a85fd197233e265dc43915b632fc55885f30b3a16b46c48cf519762bd4252842b081233cc566844d117d32ee2f98cbb2211362656d8ae91626183455882c30bfa123c67c8af5197232ee0e3897499730b8c65ac277075a329a56dc975223210e4589860d15620b0c56d810302de421417180cf01a206b466b85fd19b6329e2c3857295b710e488c85f30b3a16b4653840915b60af490f4adb95d22c4c22f846915b612949044ca7959a446421c8ca1022a22fa651c3dd089e43f230ec61d0d9128b6139871c887328f445f813115b6183415687e715620b0c516843919d2328c67082bd194e0b7490c8ce5050232a41058c4703b6088466f4ca799ba05342328cf2887328f445f813115b604ac3f485ad194e040c0b5908502de06b4170843908ca0af2653ca2d147a22fc0988adb195632cc15e8cb5194e05342328cb8996b1f9c3f48ae9162606840b681690066071c1058af501a6123c2558cba945b28f445f813115b617cc2ce85ad021e0454566845d08111836306922519d6366c0958d89196a22fc15b8145145a0b746864d8995d22c4c2d68103210a06b46dc8497091e2b6c21c8af508c60af2516c5f11b160b8c91081a1223609644fd460d8fce1fa4166860d22d206ac16a827f04ea28b48a38d551b12085469a4a2d859a1fa43f3860d22d2) (ReplayFast.packedGroup 6 0x36341cd92191b1d36562b1923d194235cc13380b322ea062c06880cf00ce02dc31b87390cf236546c690c71b1e15746cb915d8a6608ca1b0c267002a005c0b28361046936560598563247a45d46508d7304ce062c03380b70c721ca435580d1018636548ae832d05ce0bb4925515d81a2033c27d84fd22b94a1601b820aa50710742fe8ae09b97089c6e552818c320cc293ec39f24f949fe05b863b058f1c4c34b82c6a4fb18941d283a3034e182293dd0c71ba5467e8cf8dcf0736376293ccdb90362333a939c635016d49768968db4a4a7089c6eb51139b0609846bb4ca18ac6494c6504563a22634d406880cf194e158a8f5c0e10b0e341a889c5630436087c3368d94946b431c6d945638ac606bc51a8d239a4609b41378d569a4735c41358dbc946b497469180cf018628d46b88de12226361411e81dd042e352a889c0b319f2021c0c580672226449e05b86370e7219e48934d5ba25a327251ad25d1a4628d46b48d5b073e0e8c304c6091ba5356e6ad8d8103b202cc67a8087031603440618067016e18dc31c87390e5219e435582350a66374c86383731b920b9c8c64d5b819e030c11e8d3183ba085c6a14a35a4ba158c0d181af0316019c1d28a3505c6356c9398087016e18e439486ab23d634c46ab8d6324ef17f493b4d31819e086c10b8d30a4ef11c45a0527588e2363a939c0b324c9356e51a80b31ab64996670821b19c928d61d2925d0166062c06880c300ce499421c8ce124e645d46719207016e14cc86383730c7246d451a8ceea4e702cc937d23b042e337a932c3a524ba158c0d181af0316033c06480c300ce021c05b86390c761ca438986ab0dd2356c8f592651a1a346468285fd08e208f424f803308220502932c3a524ba062c0338087016e18e439486ab1ab647ac31d87130dd218d439b862b0ac606bc067926524e617f493784711afa49148b68c92a4e7021c0678d77248a45b4644526f8ac6068c0c5849d096649bc6bd9271868635fa937c0b3019e17cc9228185137149961d2925d0316019c04380b70c721ca43558d5b23d6158c0d785ab0b460ca428e92651aae358c936c5fd08e22bba932c3a50316019c04380b70c6a1cdc31580cf0a0a495c922923b042e31e68b68c78a4af35dc6be85fd08e22fda8f5c0d1019e030c033835306e600dc173823d1a9e46348f74d5b874a49740c58067010e02dc31d87130d2e18e439486ab0c6a1cdc3158563035e0344061925706de0dcc1ba82e705e244b46ad926523d5356e0438d5b18fa010c04c526580ce463292bc18b24be495c6da525f8bfa0b1a92ec5630346348c05980cf01be038406c8cdd1a3e349c6838c75248a44b46828c6ba4ae34622b1c56318d5496e07085871991495e238913b8a662ba2691c563036231ae662821f19b128d61738729236118961cf83a324c9158e3128c6b0ac6348a336c0d1019e329a2b1c0b3043e33dc10f821704360ab4135818b01a2033c0338087146a341c92e925f03b2290416286950d2e1ca4389866d0ac608249368d26946b0ab40d3913b146a28da691cc6b1a46495a8bec5331aed348e067862518d645f46915169834e06cc68647238e761c8c2cc513b843e377a893c1d9045d348e10f8d22a23b33d40d38cdc946b122c09585a30b5a29042478497147228d4230843498d7189468081a71ad2474c067917d1aae02cc670808703160344061806718d635c42b98579223a353c11e8239006e0dcc6b1847115520a546a880e104c20a2a88ec6251a02069c6b4812b016633842d185ad223a2adc5548471092e358c8938aa6a23b033c3128d0122fa355c13380d118d635c42b98579034e35a48e9911d1aa20b746aa511d81663384043818b00ce03841454c6b8c4a34040d38d69019e04ac8be8d570b4602cc67085ad0bfa29045778471118a358c09890c708762b82312c62518d644748b38d54a23b18946358d35a23a3542635c1b301be02cc0c580d10186019c8b48c6b1a6a19a433587290e26182c326863b2276086c102820319ca364c04380ff016e00641ce82e7249544ee0a580df031603440338003000a00f409a821b040a364c05b841d073a323c6c74d358296037c0c581b899d3086c10f8d9498d706cc8b38da918d6085c69a4c6b816633a4043814b01be062c06880c300ce48ec6ba81b92276099433580b70e260e741d0863123d63692312c62522d21894059814b19c203fc6354625836e04ac05981b50c4a02cc670814b01be062c0338d2f81fe021c919815e8c4b06dc059814b01be062c03385f3055a496c0c181851a5e06e402c82e30cd21ca4312807d017a030c02080431a6e36c4124838f0151496e15680b319d603fc0db812b036a052c06f818b00ce496c03e86210e6e192409a8411094a12c4937525b817a030c01d803d0086322492d8db0a4df037c0c5926980ce01f4931c6250e5219a40dd521b819e030c0ea81d92435496e1c780a69a5f052c06f818b24b606ec33487290c4a34ba92dc1b701660b341568ceb01fe04ac0da814b0316019c25884a5082204d432487370c4234be2f981b70166061416682ad19d604ac0da848b0296037c033807d0082086c6979250a467197c32e87290e72193433381350376104425884a4a2d302cc8b4818b0436052c06f8067010e48cc32787130c7619bc931821724b5))) (q (q (ReplayFast.packedGroup 6 0x376c0a788be977731ac2b946138cda069c0d281a3036a03642b1923d0b4616b4194843b1942184c8b38bbb15d22b5457791730a6617f46888d4319ad45ce6f0841d19b52eee2d685a3065210ec6dc8ccf1b7a322420e912d22fe2eea8b3c5ad0b460ca421d8d77198e36046c2841d0bfa2efa309cca10b5a19b40d385a303460ca421d81a5036a03640708c6d1a16350c68884710c26364a6a1cd5b2506347e8968c969a2337646e985fd2529184e2b1923d036a036433681a719fa068c63680ff194202bc0599175019e0bb42388de1192e14cc3098d432316070c14d4d0b9b723224238925c98db4a148968c6c99fb36046408471241d32862d6866d034e168c0d18329087606d407080d1019e15cc92d8ca10b0e364c20e8ad4994306d407080d1019e15cc33681a701b231ae2c38c831b2644b493a4a2d8b0e35ca336c1b501be036463a912d1a32158c91e8d050cda349c2998a2d05d62ba46888359071e2b0a516c1b501be036463a912d1a32158c91e8d050cda349c29980e11a0e02bc059917518d6347c0d88cc101fe184c67e81db049245ca309c0670082075c30982348cdb06d406f80d1019e47ac2b941b58ac602cc06880cf1a1606d467790c70aba4a4a0dacd0b194202cc2b1923d22ea062c06880cf00ce06d433681a5034e4a345168d2f816e18dc39c865d02c519b60da8d0b0166158c91e91750316034406780670cda06cc0d8928d22ce48cc86381630cba1ce431b80b724fa2bbc5748d2f0ac2349a1b0c361251d459e06780d10ac619b42ae92328cdb158c91e92970cda033c0688d0b251a07fc1348ca122ce35d294bc5631942342c51681b5016648f48ba818b00ce02dc31b87390cba45d40c58162a2ef18ec38986e91aee35ec6828d811b0a17f424e84b324e118fe31f80b6836b342c65080b30ac648f48ba818b01a2033c06480c300ce06d40d181a5034e4a3451680b70c6e1ce432e9177218e4a5c942ccd708e2334a936cde108e244428bbcdc908e2371c9428372836b342c2b1818b01a2033c0da81b303624a348bb9233218e157493e8d2f24d949f666d839f19a534be0338d2ea46706c468580b30ac648f48ba818b00ce3454668927d01fe052c919528da51a099c1348db30aba36f2946d23d1aee35ec2ae8d46a2ef06d40d88d0b0166158c91e9175031603440678067016e18dc39c865d0cf249f4863855d251a057c00980ff046a45dc66d528d8ac648f49468d04a4fb4a5c668526da4fa349a8f7c7290c15475e8f7839f1b0944f66a392a2836b342c65080b30ac648f48ba818b00ce45a4516926d036a4a740ff8269016e18d439b8665227a335c8eb8d1ea27b158c91e8d0b22d202cc93681b5253a07fc1348ca1145a45d40c58471253e431c68c913d19a54a7e68580b30ac648f48ba818b1a2a334489ec14b22794a766508563016606d48b38d0b01a2033c2ae8da0a4db158c6508d0b145a48f48b480b322ea062c03381af2496099c05b86370e72197433c815f002608ba516c0d1019e329c9338dc9145a49ea925cdb31b72431c2388db4a2d347bc2388d809a1702cc2b1923d22ea062c033866d2496342c67c8ce3253a09a405b4d0ba4da19b42b1923d1a162ba48b481b31aee36f494f917f8a6636d28b4d2a51a162ba4577917f0cda0ca405985ab0b4606d40ff855b0a262b9a685d17f24da062c0338d0b036645a46978cce9a174a948bf924b0cda02cc2b1923d22ea062c03381b503fe342c05b8269254203fc6634d0b9a164a968bf926d0cda0ca42b1923d0b4616b40db81a5034e48646bb8dbd253e333c21d841d1b6a14cc2388bbaa54735dc1348dbca543158c91e80b3031603440618067036a07fc1348d05198e360420e8471250e35f432783730e260b9c356832a9a1718d439b866522fe3284059818b036a459c68591d722fe492c2b180d1019e03240618cd708e2084c669517fa4da492c33680b30ac648f48ba818b00ce04ac0d792791aee36f413480b70c6e1ce435a929f22fe36d294fc0b30ac648f48ba924b0316019c936866d1b7a35dc13480b701a2033c06480c304254a76925866d0ac6034406780c901864a4c109c21306e54a6e1ba836ea533051c03e5289828e04d2943c067029604d2936c0b30ac648f48ba924b0316019c3368d47016e18ec38986e9250e4a4c94c8d851afa4a24682928d24da360294cc66d0166158c91e91752496062c0338d47016e18dc39c8679045e19b42b18329019e03240ea85ab0b46144c106529781fe057a94ac5ad0916168c194843b15de2b84238841d19a54a4e2b1923d01664a4621c920719f14a3e2998368a51b02cc2b1923d19c6062c03381b11a5e331a945c5fd08e226e2944c18b0346069c6638d81083a17f4238849e9a8f099c6a35287a49619b40598563247a45d40c580d1019e0324061806706e64a246c2826f250d4a2692580b30ac648f48ba818b019e03240338267250f02dc109c6390e521aac173803700ce084a925c66d0166062c03383a3074233e46f081a70362349c66d8d2f829634ba336c66d194148668b48db9034a347a6cad1671b5132862b180b3031603440678067194233946ca8d8b034a06bc0d9800b1a0e33246c985770aba052c07f84fb1b1a0e8420e8135217e0cc26cac5631942034406780c31b2a460c6cb85730aba) (ReplayFast.packedGroup 6 0x2c1a1e6c271248906d68f5809b1ba606d46dc83cd0feb35a46ca800a879b026c168c2c7016609d46d482d0836b47ac04d8de1073e021c033819704de02dc31b87390cba19e40da923d1b0214cc11a801302bd06d68f5809b1bc20e7c043819700ce09bc05b86370e7219e46b481b523c636020dac09b1ad247ac6f0839f010e065c033826f016e06d4163c21b1b2506d631a87370c56026c0438271248a45b464b409ba3d602cc0da809b079a0b1c3fa80d91a1609fc3fc800a8feb026c8f581b5079a0b1c67e82690126499c0cc808700ce02dc31a87370c562c3400587f51a152c360da83cd01662b8613987f8858f06640438ca104e62b84133926700ce02dc586863b0bfa0b1a650c073012602cc1d3836f18db0f2406a4b0da4ce099c03380b70c6a1cdc31580931ab61fd61d38569a53647a21e6c1b523d60f342b487f501b2342c13a8ae08feb47ac0da83cd0ad233f404980d306e60b9c12d90c724ce06640438067016e18e439486ab0fea09d4946919d0a0a0d323fad1eb19fa019c925918d1aad15a604980d306e60b9c12d85a3218e16ac28e92670332021c0338569016e03646478d5b0bfa2c3428291b68ad3096c2d185ab0a3a066431d87130d2e15a42fe82cb161a081c31ecd5f09fa35b22b4c63b0e261a5c31c87290d56168c2d5851d24ce019c6b88dcf0fea125c19543cd836a02cc1e687f915c10f3604d91eb0c7a33f413485a3036a431c2d5851d24ce06640438067016e18e43948c6d251a0f3467e85691aae0d361a68d54879b024c059848f074e32841b7837300560b9c06a91b1079a156c2aa8c1298db31b40da47f981261fe231ed1eb0b4606d486385ab0a3a026c0cc8087016618f42fe8b0d1626153458b8ca1874e328231ec63d01b2356a31ecd7103b2099c93380670c7a02da636c09301661fe61d380f718da0dca3facb0d040e0b2a04dc0b301361fd491e91611aed1fd604d87f50ff209ec1388d570436362a3fcc7f5036a024c3fc4cfd83fe36f23fac09b1aee084c04d8d7704ea49c2109c0b305a9026e0da809323d6499c0cc808700ce026c069825b06de0dcc1ba82f1042648f41398d791ae6010c07091a919f9084e04d80d30196084c13887f495c344b493a47f5a3d6168c0da90c70b5614740498373006a0dbc05985ad0fea17f45898b0d0a9a2c5c1e58afb091a2b8409e843a8feb45646b84213a3d61fd46c2409b836a024c8f592670332021c0339167013601cc91e91691a8e02dc1d38212a2cf024c05980d701b233f411e80290f31026e8f582c31a4606d404992670332021c03380b70c6a1cdc315809b0fea1fe611e803723f11fd62fe91eb0b4606d486385ab0a3a45a46a785698a0a2c3204dc093010e361411e803703ba0dc46a58375070a010404d8c9c836b11c40da85691b6a09fc13a92528ad311c40da825b23d637649338199010e019c2fe87f504e615a46c747f5a3d611c46ec85fd0fea35f40da825b24ce066404380670ff202dc03d88c48ff311c46b181d9010e18f23fac1b504b647ac2388dd924ce0664043806704f609c46da8d8f0bfa15a6070927e836b47ac2388dd9016606d42b492970bfa1fe43fa80d501ee459a2b4d1eb08e237640da8d7d04d2499c0cc808700ce030492f80b701be038468c8d8f22aa36d42fe8569053e0b746d245698752371c2b48dd709fa2c3292fd1eb08e206d46be80b324be4a5e16a8db4a4bf18ec38986971bb209a40cc925ea52737642d585a3252506d623881b4a52714748dd8b0c836b02440f1823d1ac607740da4ae381260ecc1b9802b15c615ca8f5d1eb252609dc1408d93252b086c6b45293875a47ac2b985871b26089c6ef4da985ae36a2698c1e3047a34c46b451eba3d60a0413b825b01a603142388199010e496c863836f225a0dcc1739275078e15b427d919d251b357c941c21b1b19467603383a1233a46c293ac0e101b2320a8d8c067236149c66b9925d8436353a92dc28104ee494e6c792338436358a8f5c47101660eb42b98587194247aa907c3ad0ae6161c8f5d2531b1d19b6048823d005219b28bfc2550f2d459e16185f101ea03ac1718ddb84aa27aa571c09315c60dba336c5f1012208e411e80d503ba19b26a1c32b1a23104409f4ca181260dbc1b983cf18db00ac06a4bbb85060b52571c3cf01a919b607582588c270eb42d585a30122078c13e85638a3215da0dac2171a7d02ce06780d1016606d407080d90ac63394638912d194e4a4a2b1c1b501b203842b180d1019e19b40d38613191e2eec6358ca115c6374c89d8de095c732845dd81b501b203443098c8f0cda06945748aef15c617f48bf4ae397762bbc06780d10ac606d4070861318d619b40d18cdb18da2b5420b84911bba131c5714c6d8ac619b40d180cf01a206d4070861318d6373c0d38c6c9943033c0688563036a03843098c6b177619b40d381a5034648f46bb8d7b198e36046c285fd19422efc20b92709943158c309923d0cda069c0d18d7b18db168c2d68343086931ae2b9855d0b0e36325ddc1b501b203443098c8f0cda069c0d281a301c2033c2d185ad249631b45dd926d18d6374c2fe8ca1086a374420b8ae09943184c06881b501b2323c63583431b8d31ae309866d034e033c0688563036a038406c8bbb24da48f48b481a318da11c42998dc90686)) (q (ReplayFast.packedGroup 6 0x2b84863921299730f2c5dd8cfd04270a0c1094bbb81360f2c6d480b3095e12ac03e84b1082201dc6d991b11ba2461484d8cb9031a333c324c0ff250e192439b8dca95c3348c03e809b016636a425784110796021c0338db3230a109c6678db701fe06540a78563816e44fc09a407d813602cc6d484af082212ac1e5808700ce2b842b18bbb19fa002c1d18d8b23623744131818d02ae002605b86350c721cdc39486210d5601f4004832a977702cc1e58bbb1b16089c6dd456395c236a41e5809b010e019c2b18cfd074631e464786ab0e5218e405b818d1b22426c10d8d008ac736a4194856322d60e6c04d80b309560f2c6b380c5050618346da4d678652359a2b1c5ab0b46096c2b151b1897a36da8b5cae10652026c0598da9095e1044043806722d602dc31c87290d560cac17382ed234a494a8b5c3cb013606346b382831ba3426c6864d678b56168c2b14ae18652026c0598da9095e0f2c04380671ace2b84139909b1ba233f48cf916b04d246dc05b91b1252d46de0c682d51a1946c6176841100ce18e4394924ea2d748f416a8d769ba309cc6534d67865236a41e5809b010e02cc03387e719fa0e8c8b58c790d561ca431c80b7031a359c84d8d191a1a09d43fc4d6787960ca46d487e719fa0e8c04380b322d6019c04d8c790d561ca431c80b7031a1a9c39b862b02ba17cc1a98dd11ace025401e809906ba25d484d818498f30e8c19480b3095e10440338c7905ce0bb48d291bb066146960498372a2d7096c134826d1a46353c04880f7221f443c06a4c79874631e26ded1a51611323e131826d1aa10f2e04d80b30796035c06f80e101b236446b3915d011a45ac1d59169191e426c68c8d151a0201d48c28dbd233b3304693918d855a45b62998a3ca2d7026c1e580df01b2457404680e11b22359c06b80b31b5245a48968dd0a2d301cc13980d4a2bb426c63a4dd1865216ac2d187e70a3a426c68c8d271a0236562998b0c9b23426c6834d67a13634141e68c748fcf16ac2d18d908ad319e46ca43cb8ad20f2a309c28115c515a6049861301350f2e0cb809b010e02cc0338569073212bc2088d670796371c8c2842719a6374407f814f22d604d22aec2810ab90f2e04d85691ace02cc1cc84ab096212bc0cb8077073e0d541af8ac30fce0f2c8cf8ddd230a109c8acc64921361cdc6938c611b9719940df43cb85020f2a3f3c7e90fce02cc1cc8dcb1b7a459c90b8d709b970b0c84d82e315610f2e1e585729b7b16ac2d182770aee35e428c4d6786520e6c8cf925b241d15a62b48267032e026c04380b300ce02dc31b86390e721ca433c864d1b7a359c6ca8dc7230a0ed466984af01fe10442138135029e37426b3cdbd0ad2099c043819700ce02dc31c87290c9a026c8ac8ddd1ace0a042ae915d1b9636326eec0b322b212bc20880671b9e459c21380ff026a053c6ee515d84e60a1c6354d67813602cc8ac84af082215a41338087032e019c05b86390e5219346b381b522ce33a413b915ca2cf373c8c28cda836b065c04381b4a2bb45640598ca71b9e01d48c28d7919b60ab43d25159876a0ee46e74dbd8ad2099c043819700ce02dc31c87290d5618dc39c809b016636a4257841106561974043801502bd36a61d5809a9b2b099c043915c9b2309dc2b14569813615a468fc0930c270ec405984ab0c1b0f141b74569813602cc2b4860d0c260e8c8cf839f23ae01d404881e323aa086c6c782711af1184e306826f032e026c04380b300ce02dc31c87290d561934309923d1afa347c6bd9185076a331c25780ff0822109c09a814f1afd347e17683ab18f302cc0338da88c27183413781970136184c63c8d1f0136065c137808700ce02dc31c87290c9a36446b3c0b300ce357c8c283b5198a12bc07f8411084e04d40a78d669b2309bc03380b70c721ca432682c30166365406984af08224a0c8c28427043604e603392511b2233240a781389b2b02cc94183b50cd9347e137819724a6021c03380b70c721ca435580b305da347c6a88d9501a636a6257841106553656048823d03ba480268fc2ed00ce02dc31c87290d5602cc68f4c79a4760f3463c4d79876a34c607b80d498f3021c03380b70c6a1cdc3158c790082085c92a4c798c6a1cdc315808718f1184e1378087032e019c05b86390e521aac0598d7d1a9e34c46bd9185076a184c6634d318166019c1768d1f8a0a0ccc2088a2d875612ba306c09b0ad2361404881e31ae218348ac4613895e03fc1568411239d18366c2809103c635c410b926a8ad3065c04380670772184c91e82810aba15cc6bd85690c1a1aac3948639016e0984516461381660ee416887f524e115a62b486131af515a6194839b0ad1342e130826b1aa11fd613e866c8c1b02cc1dc84af0822019c30683290ad3184c6be42d187720b1e13b8ca6836b03fc15691ce813747ac04d81b5058e15a46dc82d10fe915a66858087032e15a2685c0d91a3d15a66f08269218e37241d1809300ce02dc31a87370c5644b41d38569192d0b1e04d81b51b02024c0f18d69058e024c1388d30836b47ac04d8de1016616ac2d18dd3036a035c07080d91b26325c04683cd1b0214cc3f38d0b04e603541d48dc90a26377c6adc4fd160d342e6f08d691a1613fc6ef4d0b8b56168c28a8b06994335a46f085ab0b46372428e8b0d8a0a) (q (ReplayFast.packedGroup 6 0x34bc00580b300ce0b1c55d835301260dcc01a82e7210a33e467a91b5074617f419688630d561ca431c80b701b244b46384abb8b4632d42d583290a3a348c697800b087202cc2d6919f21fa44643fa843b04e22aec044910f0a6646ec6e98cd30bfa35e2887c08f016605b407c911900160b1c66d91731ae20ab48e78bf381be03645f950fd8b4616ac194851d001602cc67c8ce119ea374407b85fd0a0a0244138886101a91fd62f987f49ba3002c9484d2f801610e405980d31a5e48f487e8dd122f943f606980cd196a48f43fc80c7016605b4019820d0b56168c6eec3290a25363604491ce8ff3002c21c80b319f21fe49034d2f80160eac06980c7087202cc697917d1b1a05b4019823d1ba345ec29987f90752371a6c6c3a919dd34be06980b30ff234ba6bcc41d17b534be00582c7196a348c06980c7087202cc68f911902da00cc07c8103047a0f3c06f80d915762fcc2998d192236324a55dc5a30b560ca428e8d8115c62aea68fc00b087233e4670926f240d0f3e1cc800b0872019c1e78089016e18e4394864d1a2214cc6b18cd318d632da688c06719b632f46358d70879f0e6406980c700ce01dc1e78d4f198e022c15680b7227e478266bccd3196e022401f814721f932760cd8cdb19a631e62998cc698d70ab48ef4bf39a4e446c64e4ae39b0a14146a74abb9b0a353c66385fd055a2a6251bc41d251120f61358d4e8feb023c8a4816d004e040c06a80e901e60622336d15b0c410d8600580b319d635dc0478360879f002c0598cf11afa0d868c4816c858f066c0cf8cd7223233d2109cd5719fa16ac2d1851d1b6614145f941398b56168c19485050a3a20f45fb85fd237901f68b286a88017002c03e807b116d002e163813906c2084c0ff800b069a086c8ea421384260d8609c82c700fa0f3c9338ae915de15841b08de0879f04e4336807305020e642b980b315c601f49078ae90fb20d5c06a83cf157519b6163807d06c21fd494a866c8feb04e4336821b23a519b6163813900fa19b48c0839d06c2364a336c139058e0e6c1d08d8f1a3e364a1b0d09b05c62aa20f1cd850122078c10d8d70869b460c6cb4139858e04e41b0866d00160d32336c21306c118361d6857286c31834043806702720b1c1b0923d2226443a1b0c60d010e019c1b08d23221d0d8630682c706c20eb409c82c70fe918360cb818d1ba221021b0cd8322b904e6163807d016604e41b08d970c1a36348c083a90cda44ec6b9466d84f619b2306c00b1aa237746cb4361842604e6163807d010e019c6c58197146e365c13780b70c6e18e439c87290cba19e435a864d0c1a36348c08139247a0d846b941398752362c6cb819700fa17c46a881391b2617f42c58bfd0b56168c5ff854d0a2a2fda306c2c71b16065c0438067146e365c13780b70c721ca4355807d18d648f43064c6b9b2e34441d58c78946f0b1c6c58197075a28dc91e82810c1a31aa51bc2c71b16065c03e808700ce342c697460d8c1a35ca213c2ad146d0d3610d834c827302cc257842f0822109c09c47f5a4ba02cc3fa4d118652168c2d5851d1b1635446cb8d9315c317f42828bf68c1b021c03382c71b0602dc31c87290d5618dc39c865d00fa02cc3ea816501f2005407f832b1a223322168cd93083a3322163c0b3050e0b44039923d04e645641cc82c718d6499c03e80b315c218343ec8d78858f0e6413983290ff20b1c8cf515985a209cc0599159032e46dc8aa909b108146c61d583ad22fa46c43248ae0a3630ea46d9517d875a0ea46e7517b875235ea8acc2d104e602cc16a9158a2d702dc6d48636a2b30b44139915900e601f405987d91a614566168923d075a44f48ae4dc988c210da570cdc91b023784863913b1ba528d6176928e9083065c0cc8db885a302cc6db807d05a221041cc82c72426456451a484185a201f404380b300ce21046dc8dd10756063416384af1a46456420880b71b6618e48c28729199e19348d8484185a203dc03e80b303322b841638cfd22b236cc03a90c71b6a210406a8271227635da420c09122fa21028acccfd1aae37762d585a30652141428e8ae695c30b446ab808700ce0e9c1d483ad1b6a36cc6918cfd05da14148cc42d180fa02cc0cb916b07322b8425784ab05a212c48bd860d218e4614213927d1bba47541568a850ac22a026eec07722b23772306c39901661834255517b873202cc25583290c1b467c049860c95c345ec9338de107460e7c93d8ae0a2f70e64163516b832e021c033916b058e348c8bd80b6a37b360407b8da0a2f718dc39c865d032e01f40b1c08702c545ae1d68d23032e45760438067221f02dc31b87390cba01f40b14da98e721ad26d0c09104e203526c8c09306dd32e614b80d4991f03cc0e64bbb8bfa127a570cdc91b9e19262fe8aee8c0b353c1e68c7c879735c42808de4813732241e68d7680fb02cc04d83cb00fa035c06f80e101b237446c8915d04ea02341d5910e80fb02cc03e9161177501f603e809b016636a425584b1095e10440ae80771972152c570916b191e426c25e8605218e46148de917b18c23684312864924f936862a5808700ce02dc31a87370cca36828d8c0ff250d368603b91f3037e3642302c5a30b5a357c68a8d8d086e06343028da0a2d72b846e5c0b31b6f09d416a4ae19972152c03e83cb1b66) (ReplayFast.packedGroup 6 0xcca1a3c139196a0eac1d483471b6a374c6ec83618bfa4a4a1a3c3471bc214cc65043478b4616ac28e847123620ccc109853319f90cce32483cb15cd0c1e00585ab0b46313c62f8c690a662ba484b91850a3a2c3462e4139996a04e484d800b18a2338c6c0834505550abe6be8d85073e353c03586390c761ca438986ab0dd20c1c1578d80860f002c6288d7d1b0a0e7c6718d770bfa11c4155849d093e242c22383471afd0b466c083a9055736142d585a31af614745719256827335f465a8d85073e353c035800b18a203bc671807102d245d468282ab027202dc06d9125190104e66c2839f1a9e01ac31c87290d5604e4157d185095e35ec20882ed15c60cca09ccd85073e353c6bb8d8108e204e48bb42ab9b0a16ac2d1917b07560ea45718d810a3a495a0f1c051227105a60b4826704ca355a0b4c83d1aed04de117801303b205946b184711ad102ce1dc87e6801704dc00580b322c1002e00580930166078c0b6803506e6034c155400b826e02cc8b0800b087205a409b82ab04f60a0c1e781ff24e214cc91942ab81660b5409b41e38c1205a66e58137801602cc09b8ceb011e05b401a82af001604dc675808f016605b401380330872218c6ab923d1aee14cc83c8cfc826f04dc00580b302d2431c1558073247a0d8430981e303220b1c1d884ab0ff244642608cdc83c7431c049800b01660b440f18cee85a3024c05982d103c6002c059806719ca32fc8ba8cf901c20e8c05b86390e521aac1d391a505ce0cac208841d095e33d2168c00b0166019c88c8ce522ea33e407083a3016e18e439486ab074e469401a82e71a850aae09b8169012602cc30481e382da00d48fc4169801610e42ae81e3247a374488c8c9d0aba078c91e8dd1011e02cc0b68103026e1fd488c800b0872351c0b48067055644446698cb71afa00fc0a3808905a202dc93385611ba6426c17188d085a3019c32d42ab8aba078c91e8dd1011e02cc0b68103026e1fd488c800b0872351c033808b0cde0aac05b839d073e0d7c65e8de1028e426c17188c88557002c21c923d0cde019c31a87370c420b4429982ab19590b4631a87370c42019c1558cbc83c704dc00586092232078c0cd8191058e426c66041e3826e05a40f192332301078e2ae8d23026e1824168822d060e0d341cf81e2860f4844045808f016605b408180f90fea446403380b70c6a18e439b87290c561934183821b1a76025c63e824524010c1e0338cc9195e31ac6a842d1860e0dba0b4c55d026e002c21c82d1247a374488c87f5193a374404780b302da040c88c8d470652467c033864f02d2335c6be4169811e02cc0b680f92232351c194800b0872019c2d185ad011619bc05b86390e5219341d584af0956104421b84bf02d204d2327cdd1011e02cc0b6810301f24464194919f001610e4033864f011602dc31c87290c9a19bc353853322e64a2465e46a780ce32b451b8d808cdf31e466d464f80ce35f46698cb71ba602240a3841d0ac50f3e6c78d730a66365a168c329026e002c304911905a20b1c1d587f885a304dc2ae8d230c12023c059816d020603e401985a322321fd419485ad079e47dc2ae8d23026e182404791190fea02cc0b6803301f2040c1e78329233e019c32780b70c721ca432686a70aba04dc69186092232023c059816d01f21fd4194919f04360b42327c5ad0b460ca421d85ab0a3a022c6ec8cd31ba646ec20e883085a3363c9288cc905a2022c8e743cf81a608f41e7455d801602cc1d6864f157601cc140855d19de023c8a4816d01aa040c3374bf3855a04ea55dc1371a6a218e09b8ce88cdf17cc431464f875a02cc2f9864f011e45240b68027020619bc14080d510c703d407581888cdf0eb4194864f22321fe409b87f51ace09f433792528ff3002c05985a30b5a066c0c882c7198212bc25584bf086d1fd605980df01c2461c93a466f85da0e6c0458d0b011e02cc0b6810301f2446403380b70c6e18e439c87290c0e1934938866f0d4f331465591cb251119be04780b302da040c07c806703b2006401f821b195d193e09b800b19ca089c67b4609801649921b0cd83222635ca155c03f253104de0058439016632d409b8ceb19fa023c0b68035055614cc157d1f91b690aae09b836104e235da09bccb5016634bc09b923d04e61fd43fc41379a5e002c05982ab026e024c863837319de00d40b64137855632d46918d2f001610e405980671a3e023c88c816d0fea03e40818271055e12bc208836f0c1214cc6b18cd3196e07641568147026e193c389866f041213fc6eb4609a23235f4663819b060d0dbe6b8821f1bc90abe138911900160b1c15783070c12358c66985fd055a2902183c08f016605b408180f92232002c21c806701160e7c2998d4f195a331c0a382ad0266193c389863b016e037c06c8d0522363202157c00b058e023c059816d020603e488c80671b0a3784688808924ce193c389863b17e602da155ccb51a4634bc00580b300ce218c257841115760d4c049836f06e60dd401b803505ce0bc48428ced19f233848da804307460ccc35386a90d5e1cdc39c86eb0d3e181c3388307060a487c0058439099e019c8ba8ce303b2479c00c821f042e0abc15583e123652aee69780b310c612bc2558329196a168c2d68d1f22323722431c5a3196a16ac194851d1a46))))) (q (q (q (ReplayFast.packedGroup 6 0x12ac25784b10822184c6808d270c4a31d403580dd016e06d431c8cc10e52461435591911a29184e0cb808701c61e0c309455d81360b8c117863d06e6002c63490970aba318a31ec2e30be606144b2434d85c6342c6a88d07069a365c93b8d930c7a01ac0cb80871906036c05b86390e521aac33080d3095e10440da8cc9230a464a330c0910be2457c11c455d8bfa2d02213c09b05c608bc142855d079e01bc213808d01ca196a1e7c00b18d231442998ab0868f0f3c558422f813608bc048827d047a07742d585a3068e03442bb867d0cc2182233ec00b0b56168c3308c52868f17c4048827d047208f40ee8259005200841a391390c13002c8ed8c4e868f002c62980e5228108be11780d1019e15dc2d585a30c12068c0d38661068d19e604d8679066620c233cc5f104aa353c6c08cc708e20ab44f04609845e03440678577013616ac2d182e30aba06c43048661868a1462304c00b189e311424cc2ad1465109e04d82e30a3908be04d8d0b032e021c005860918be358c6be806b03b2109c1e58d7d1b1e17c412a8c9301ba27cc1178a010cf21ce431b80b7093247b2213c00b18be0b8c32e83b9095616ac2d1834507a2109a32ecaa9156e17cc6e98497091e2a9c55584610991182604d86a721361f9c41883330796198209bd09b1a16065c09b87390d260d3c037909b1a16065c2d185ad058a44dc3044137810e197433c81368cc3426c04d8d0b0016313c1a3909703b201c40cb8087027a03e40b286610e2619f411743338136342c0cb80870be2095419980dd13e61e544fd847106be449c6b4483d8016425c4f94831a136002c2f88c531b261fe623880b304a627ca3f3d09b1a16065c0058c511ae6353c6c0806b073a11c41e5800b18a2426c6c080f5010e320406e80b70c761c4c37487e7039a12c4263849b1afe10541a28d7a8fcf468c85446a781360b8c1d6855d09562ac4554835d078a2a8a31ec00b06e6314a30ac34b072d184e0de8989130219ac1af86148c0b18ec05b455d81360b8c24e83730a3b17c46ed449d8016425c55444278a3215b21e5c05121510dce028806f22710cce2f88255192e11c44f940b380aa42a204dc00b0b4616b4059818b013633ac6788c4719c2022c035826b196a4a4467c923b079a0e7c66f8c71008e0ccc8d480db223a337424585fd03460d3c65f8cf3086a0ab420b8a788667002c6238377069633b204dc333001631641a2809a86df015486443338666026c005834518bd0cce65a8d23013602cc2f9833306de069c1b9923b079a06141a280870016313c6228c691896313461f806b055a0e7c02380db12be46ac1ae895686e70ccc65a809b068a109a1b7c333196a026c1a283618016313c6228c69212e318c15683ca866732d404d80b303620d1410942c7858e25b4936853312e90b1e6c2928b1b01084e0058c6902d3425c3248c628137021c059818b01a246543f3919f1a4605a46da8d5719fa36cc90d82ed0a0a084c66780ff058e14cc6bb809b247634dc02380190c0e1ce431b86a9016e463c06d9218858f168c6ab80d10fce33f46d985050b56147458342139aae03443f38cfd1b6614142d185ab0a3a17cc09581a324f211c410985331aee0f340c289b282d3168c05980d10fce16ac28e81691ac637648dd849d01a21f9c6ec81b106c2374a0b4c0b301a21f9c2d185ab0a3a465404380cf018605a419981a706e60dbc116923b047a07542ae86131abe331468086051a560bb407f804701b6006416380968c270ab4661821919b1157651d863d239228ea1b7c5a30b5614741b7855d1abe353c6b685331ab50dce2d185ab0a3a35c466d8dcf055a37942808a3a866702cc06887e7017a033c06480c306660dcc1558139047912763098cd286df45b41b74427801612746284169816603443f380cf018606c41b9833302d20aae1558d80816702cc00586a718b102ce059809104e208f401484270feb03dc1d480d48d4f02cc048827102d305a411e442781660244138823d0052109c338c0f70cb70eac06a4427996a02cc0488271047a0dcc0b4c0ef02d10dce2d185ab0a3a002c6278c6918ba425c5708c62858f47bc3174169805204e60108080816716ac2d1813901664a440cb8195108236d46ab8d7719fa333c8c285330a3a2c346d940b382d233ac0cd82c7016632fa0b4c197032a210466780b3a30a02ca09cc139196a4a44213837302d2193e005834518b105a60b4864f1ac6334c6ec806b03b203fc1568a41147a17f42ad8dd304120ed4257867108221bac328813a8c9f0d1424e460988e24a141568d6886e7109c65a85a30b5614741b985a3196a16ac28e81390c12358c6698dd92376184e1568a3a8c13109c65a929102720ccc1d585a30b5a47da2aec2ad19a2336c3378b0c893b002c6278c45231a31a2213ccb50272002c6288d771a9e331c156834506dd0f2e2fe8a8486df16ac2d18d7b0a3a2b8c51d43478016313c6228c59212e109a09cc139196a4a441a3836f068a0c1a1b7c5a30b5614741b783739b6a355c6d98d9519f90dbe2d185ab0a3a0dbc6b18dc71bb24a4c28285fd1b7a374c1e884aa86df168c2d5851d066612ac1b78533160e472431e436f8b4616ac28e8d711b9e37942808ae7160e0d741e28ac086670ccc2998b130bfa3282199c5a30b5614746e78de108e2) (ReplayFast.packedGroup 6 0x18b439c8637016e0e7484d8c6282d304dc17182b6810305a4168806f0be6020489c80bd058d05a60818adb210904de09b80730136057421c9109004200cc84280bd010204dc91e8168866700d419341378136023c09b81a102da00cc90f809b026e023c0d0816d003e009c0ae833308710abe1578aa8847708ec66643478016315a199c0f3010205a60058c5f18a214cc65a8c68826f026c09b800b02d23162183cd750a6636ba168c053011e17cc6c442c78312452209bc13701350abe1ae8a4284770ab46aa413782d204da11cc1f3211d05a6077806f011e17cc0409125003e014c68e413980d201ac662413782ba10e488c808f0016313c62f8c4b188a01ac135808b03220ab465a8c69073e14cc628923b079a09c411e8c4d187e00cc06d8047235242141ae81ad150a17f4631409b826e026c0058c4723f633948a68cde813704dc04d923d196a4a4209bc169013604dc09c800b18b203b491e8db500e617cc2f880b30102094c02891a300ae322411d8db08273002c09c8c5882d304dc0b480ed013648f411c80730be202cc0408253234624da142c1a3027905a611c813702d20a14554800b21490a1604d82ab004248f414280e7011a002c03985f105020aac0ed8253014a27cc0e190b3212d0aae1408160850b17c412a909b107908ee1cb8377127508e609b809b196a05a409cc073047204e20b4c00b18d2426c0b4423980424422109c1a301a9078e01b8326836b002c16e8c56827303cc8984137826e0b8c04d923d001604e462f851d00a201cc8ec4139813604dc171813900e647642f985f100a2468c02b839712da25d41ae8966827348f424e83cf05020ee45588aa90ae60d741e38aa2826f026c91e8073001616742d585a30be209cc65a813718b236d46bb8cfd0a660d146d985131b76083427e81db069634dc2798db109ca307a09bccb5013609cc039800b0b3a16ac2d185f1026e317c6ec83451b8e144c6eb820d09fa076c1a58d3f09e636fc2728afc826f32d409c809b04e648f48ba80730b56168c2d681b5068a04dc289820d005e19c41a783d103c506d60cb923d227a09cc039800b0b3a16ac2f88c6918a2312c1cf85330fca15a439c86370d521c4405b80d701b630fc0da8c5d042615e42b28c6709f6083419e81db18b613c462684e515fd084e005923d18a214cc1398c67161e16742d585f1053a14b412484f315fd06d61cf800b05da06d42bc856509fa319a0dac7e516262c3c2aa832c8273026c91e917500e6002c420813918b236d46bb8d0d1b7203bc1ce8471196a33f489e8533107e193c6d98a350d6a1ce431b80b701b6449464441398272374c65a8dd90bfa026c91e800b18be17cc2f881b506de061412b894c8273026c65a821301de09cc91e80730be616ac2d181b5030a0b1c1948513027208320dac0ef22a104de1b780ef04e648f403985f1053a449412b409b826e338404d8ce5043a33da09bc137013606d46ab422f84fa15da0f1c4a5036210da0dacd8b043a36ea09bc1b5213606d4117809b001604dc62f8dd91ba617f4142800b18be02cc0f14137826e06d4005823b0472318c142c0ed00de02440598285010108ee117813704760d346c0423b826e08e20b4c00b02d108e62388aa8826f06d404d800b026e317c6b18d8f0166085469f41e38be2094c5004137813606d4117800b026e0aac11c8c4f1ad201bc23885fd108a078c11d4239855608e4035823b0796490c8ed423b873e08e40488d0b032e021c2f88661019602fc06782af0166096409c823a855f002c84b8c6323ba02dc31d87130dd22eec208814306c10aae11c800b18d202cc31242398122002c62980ed016608e4142c02100a2488411d42398016429c6294137813606d4117800b04720aac1428c4f1a9e35a409b86488557026c0da822f0be202f40d181c30cf20d840598253234d0a1604d822f036a08e41cf82ab050a0f2c1b04285836a0e7c15580e7011a08bc04d828500e2035416883070a6604dc57442ab80d6026c0da8831045e342c0cb80870cf20ccc64082ab01ba0ea415780b68473002c2f88c690ff237820dac22f01360b8c0da82391ac6109c6e981b10932334a11cc1b5019e030c04d82e3045e15740d883470472198412286131a02126466046139552342c0cb80870c26038c558835f0c4a18d466280690516153c55b4635956201ac145854f042a294c1568cc28c4b35c410a8d4a8c2735449288a32868f0b8c68583470c2634048ce8d048c272aa40cb808701c62ac41af866f00d202dc31d87130d2e184c29984991a9d184e0cb8d71055a0b121a6caa9156211c42998de0836b026c171822f1a16065c043800b036a317c6b18d8f1bb2346403580e3069a109c6e98613012a0eac25591c30cd61c4c31d91f5016d184e6c78d1901c6021c2f981850cc2034c4c68989095615842588cd4884f37642fe8ab6869b002c62f806f05c60a1428e808d01ca196c32e41b581360b8c1178427069a15740da861300160dcc62546139a16065c04380e30c2635c48ea83ab0956470c33587130c7602dc0349195230a3312309c0e3032e021c0358613073e02dc31a87370cca0eac8e184aa8c2701ac0718197010e0eac25584af0822470c334866b0e521c4c326863b016e0e6c8b380ff17e506d66858197010e17cc0c2866101a6)) (q (ReplayFast.packedGroup 6 0x347e13882368e7b1cf43954d1da11a1782685c0711a15346626784ea9a2b15fc688c61b0e652fce5f9832a9a1b3ae40a78ea09a1701d42194d0788e20d8a682c05f024918ce04b863319751446288820c9a03065407f815e8e77013439d4cfd812209ec06a4cf987e2114a321c3f124b2190c08c4cf7872602a42a083d699eb181c311456380d2158a679c3a309fa0cb2678c1a9020e04fa371c27305391ad635a87470dc61a842a785350b1a17fa677c24d19db03a40544ceb890e028c0c44ce990820b92672ccdf09221b04671d0810bfd319e1618c6699c313342744cdf87b610fc1fa4cdd8a12336e34986f699b313348d94cd78d7a1d1a094c47d080d048e094801f024533562a7860099a716e48708cd18b4617ea667c5b109e1320e08a8c82999b139c364870c999316ac2fd4cc781d602a2662d0e10b4a13ca661c48f096d330636186f909ce164c1f94cbf87b632f636183f2997316ec2fd4cb787ca102a65ac31b081d32be1f28408995b0c8427b4cab8e16328638c857c8a73153c29c4c9d838e0b8264bc6ef0969324e18d90cc9913137c01c4479891e11e2641c0870116317c1ee90f30dc1320639685e298fb1bbc37886c30e5e0fd42c785e298f3137c26e803898eb0a3c65c4c71852a0b8a635c6990dc531a6045808506f5319e0db82e098c7133c29d4c5f87ba11ea62ec27b2405316e045839f0d65316600f81f898af06e43fac7f5012d314e02e80a698a3314c0ca8c5098a7314c79e819d1f09314e0cd8197033e3cfa628c199032e3dda627d1b90d5131360d380f50cb5312e034841d0de642fc09d4c47a2e218aa162c261058931162dd81fc9887489c0b482c4987f12040c44c1f80860cb45f9c66d24b12eee02880a696830eb42b84b0d8a8e0e5a583c19b055a04ca57ec0f3222a05e402c824d014e04a4573c48315c716f42fd4ae1811a061a560c4850bf52aee1b9818095530224133915695470e440be80a6816f02dc8194727849a1c9a36bc6d70dc211d2390c051231609243904a3787ba11d251ac2db1f3d289603881af01a9285e92c89e1a46a02624d9c1b1027926368ff8989803e429a109c071042526062c485fa9277092c2fd486384d2466a422c19702bd210613a81b30ce120fe0d987e6907b11741f290fe90630ba419543cd835e01c41e647f9837602643fad1b90ccd005e00b832c8fcf0a0c859462f8c8a18ba388c03d01b21c423f2c135217a183a3cac0eb02fe0e44053478f89de17ea3c1c5b90bf51cfe20e813a8e770fc408c4739882213ec0b64737849e17ea398c055214d1ca61d4816c8e4f0e4c0544725899a423a390c0a9090e060a38fc3170a86435427846ab8d56166238ac6dd08e91c4e075838f01511c4604b863304691c3e0be85fa8e13014c85347078d7a12d2381c125090a061237ec08523511bee06d91aa8deb022c51a46f3873a463a375c085246d1ba62dc90b4839f12140e746e580be430a36dc0750fe9002e00590968bdf16e42f7415f810e057a0b2c08702c90cbe036832e865b01b41964097810a025a1b2c08b06c90cae036832a866301b4198420980d6082209dc069027504d60348134826701a4099436381160d8a04cc085013108d6044823486d3022c1b44233811208ca36cc07114491b5e39887248da71cc438346d18e621b42348c7310d211b2639886fa8d771cec35d460b8e52182a35fc7290dad191639486448d671cdc939469d8e6e1aca345c69d0d1519d634e86748cb31a7432c46bd8dea1bca35ac6f50dc91aae37a86d28d4f1bd436446a58dea1afa350c71f0e1d1a6e38f87088d331c7c35e46978e3e1bf230bc73f0c2d1a4e39f87028cfb1a6c36d46798d361a92337c6eb0e2919ae38986e88cbb1c4c36c464f8e2619aa303c7390c0d193639c86a08b331c9c2cc46178e42166200cc6170031183e30780188c17182c00c46078c0e00621a6c18d0699192603991088c7b17542f440a9811a02a2279c5bb09e50db6049836c86e3024c1b8420f80e6083a106c073041908460398210847b024411e4237812208da204c5bd081104f6038813c828701c40a140a7811a029a052c08d014902ae04680aa828301c40a0413f80e204fa278c5bb09e113e62dd84f889eb16ec27a44f78b7613da207c5bd081d102e2de840a880f16f4203440d8b7a10322f5c5b90bd517b62dc85ec8c77023c83e4167811e059a0b5c08f02d518e6005878e8c6f1754870463580e641c2316c00b18d118960058c628c2b002c62f46138016314a2b4c00b18a115760058c4e8a3b002c625449d8016311224cc00b188510e60058c46884f002c62c43cf8016319a1e6c28322810f2e0d1836180e244ba1a6c08701fa057a19dc393213d0a160388284860f151c12942d187e2227a157c4c1216108ee02c811e8417069c25f81cc82db01d419d41698dd61a6209bd021043639f205bcff7055a3db204dc491142d02060b48da5010205a46cd4081813605a404081a102ba10e405b923d011e05b4013803304160a0418340b78136057488c8169087204dc16f8081016e068488d85f30be208ec30a82ae8103026c0b48081068d0b1e04280dd008e025a0b4c1370136023c0058169034205b4013801f2206317c62c80b7811606848a4816f223644640058c53188a477461f8c4304c201a40cd8045012e) (q (ReplayFast.packedGroup 6 0x17fa846c6bd096d41f606480bb03a23bea317c0990c5e046283cc53d09e141c614a82e49df701c40378efaa0c304c470e4c4f989e026282fc1fd0a8a17ea819c11507f53d0e0398071029e055c7a14f6185463d82810c4191e9d307e1748c1ea03f3ecc1108fe6a02f085410b8e70a02b3d54727814b1f15401610d81551e053f2670d81491c053e7e7af814b1f253e6e039807100de3e6c70b81551dc53e6e039806f029e05247004f61899a33842e89132909701d403883e5086d207640e82070f551bb6376882f819a032425547b5a1d212b2376c6ed00e620bc74787b5201e087c83347b580e601c47cd8f610dda20bc31b8f6d088e1ed4103884a9edb3db43a94f9b905e10643768e8f00e601d4802821f20bd3a3e03a807100de3a6471484191d1d20be3768f9b00e201d421987b1040e18dc4174f9b80e201d4219807300de403c7308f61029e1d8a7cac82f040e1ec27bece7f029a387277dceed1df63814038806f1e97051470e4efb80e23bb40378e3e9ddb3bb40a581511dcd3bb677d81471e8d390e10491290275338e013801b02491d560a58fa28ddb1d5406680c90176119423584ad1f361bb47768ce303a20b74721806f1d3a08747394eed81920334256802700360494038806f1dda38a40a28e0c9ddb01c47cf81511dd9390e7cd80711f3e3df2671c07100de390c7cf8f4a8ddb1bb43aa846b0192033423284ad1f3616e403a8db11f2a338c2c385851f920b9410387a69f9301bc31280c9017601c40e685fb02f63eae7408f71028e3ca27cac0c9019a12b40388faa8ddb1d5406480cd08ca12b40388f950dda36c47d5c7bb1b5e20ba376c0c9019a1194256875508d63e6c03780710dda38a47bec21f1ef91bb62f380c9019a119425687551f2a11ac21e806f004e006c7cf86ed024a04c4706811510213e7e7cd8147004e006c0928f9d843e3ce27cdc07300e201bc013801b1cc23d840a381251e313e5606680cb00ea01cc27d85751f1f338c80a900509fa405a671cce320be13fc8304ce38a02141483546ed80ea01cc3da87b10f921eec2e5851b096a152c67186ec9f0b17fc383c7070e8d3dde10a8e749b9f373c86b4f6d840e1db279fce3b043a38f279ec21f044e3e3a784cf951c86087c7d547898f121d32763cf1f1c06087c7884e7d80ea01c40378f6b1cf6052c7ce4de58436085c7de4de18a8a13e26edc07500e6376626d85189baf01d40378e7b0436407a6e9c723192d374600d802903f9373e36686ec9b970f6c6e490dd21ad372608a8cde9b8f429c0108160858b06441624dbf824a047c35cc485080d198e011802b006200dc839840a8c673e6c10d8f9683cb034406081d082bf07940b0400786ca159433786b8800b001c0af8005002618ca003c66322de19fc3188cbb000e025a6dec47102c90b260cf826f059118ce12e86329b77065407f813a9b7309941044d8188c2342c8434ccd90fa04544cb4789822a1e2251acf091e16106477047dd8e5a1be427347298e520d423ecc46b21fd1f4e2ca82a88fa3133c27347cf8a561f3c34b84e90b1a16542f090f705511f3e3438733055216442f047a5834a33f235ac48f0d6a164c2c78535224617fa0ffc1ff050615ba35ac48f0d6a11d23acc1f305521a1c34486970d4e13a42c983f48e97136c27846a58d4a1bfa38dc4cf199a14d223ac48f08e91b262a684d50a690d7e2a380a304a90d6e186831f00710cce00f833286af3f8c7fb85331ffd0a96364871a826f081c7fe40b78f2e359c3c087ef016e149c29887e31b621fca05bc35703de1d643d287970f0236046a880c50172024c046802d003a02440178161188a429c05b82a503fa0a8c2a287e904aa0a1c09b8205040e1f8c26d8f730eb21d2c046802d003a04c409787d30bb216dc1f287d1024a1f6408a8eaf06ba0d7c70280d9007a1bf209bcf5b045239640a386730d0a0aa205bcf6d1fee39f405b8137029628d21abc7590e961e943cb87811aa2031405c8093011a020c00e8091005e095c2a3854502c2429c3e787e90fba07cc7e48fb11d8e3d4c725835b06ae0814101812f025a036401e86109b6b043c1544db38d821b342104d4f88ca353a6d8c5d50bd536be0988f709b4b03146cdc02f02c116662cc8d978d4e0fca6cac08d005a00740478125030d364e29e85fa8f031e0415e4d8f88ce101a6c5c6970d0d359e0468091052a359a6c4c5f904a935ce046808f1ae5361623e845b195d0d661aa83590c21360e26784e89b03031406180931aff0b540404d7b8a6217826b9c481038e06123c0c78101261c0c16c808105ba16e46bd84850bf61e5c00e802f1ae615140fe4d7d8a5a13a26bdc08d005a0074048808f024a061c2fc917e9af30d7423a478b889a43b23a7c74f022a1e2a6bbc3db08860fd26bac68b0d951c0e046802d003a023c38181809ae70234048808f04a2095c16e8d718bf206126b6c01d005e07e26b4cc4504ad359e2a082549ac7095c6afc01d005e07f267ac2ed19e9356e24784769aaf00f450b4d51805a030c09e4d4f8bae17b26a1c2731a85352e02e80a883d307a40f585b69a8f022412e92269a87076c1064d3f895a02f41eb4d3b897e12b269bc0f707ad34d6045839d0d6534be1138ffc9a5703a412080a89a4f1724300447f834a03521c3c47f070e17ea691c1a701a9) (ReplayFast.packedGroup 6 0x42608481409b9f373c25a52c981a20f5a837d27120dd4b1e24688fca58b1bbc95e52c387623642960c54f250d4afe37086c524554af624884b4a5770f8c24690d6a5730bec91552b786ba1b2295ac31f09e94ace0f782fb09f14ac62a68c10a55f0ec41b652ad8e661a6c28452a989b64aa23c5c1150f154a8e2ec92a2a3d30aac8f452ab89b613d2954c33923d14a9e29e90b2a54b14f427c52a38672146234cc6990d8d434686885e2a1130f7484451e386ba478a6adc3dd1ab51a462e68690a5430a8c2e382b0a53f12446e5529d8b82171c2e18a98a537153c2e6871694e729cc52b835d14dd4a6605c80c303a21c0a570c08f15c14a5e06980c105394a560c1818701ce074264bc35d192d441e90983968233046488381ba9b2716ec6c952938a9e425a8b6c3e5090a45b235ac35d0d69459e2359166992f123464b906ea0870f948b64ed5a08640ec1bb8ed4a5230714171528f89222cb21fec5a707fa4382946c15d21114a2e298910ea513132c29a52879a2a458a942c5550a4a15f2941c2810a31479e2a191e6a4ff150c19084f0a21f153c8879162a4fb186c2be527b892e17fa93cc15d08f549de2a19092a4eb1b8436890d6a4e70bc41b852718da21b82937c5c10b8e2a7a29fc53f0f0548462479210a4db09cc2c5525f892e2f02878c53d0e951c3684090f08da71c3436985089a3b34743e85123a48a448c92f4d979b2e1bfa871c2fd21c549ae0bb82568d5f19bc3575267822a0fd2932c4cf03e613a21dfd1a5077e0dc292fc55b0b9217fa640c2a30e46320292ec2fd1981496e2cd859f0a25495e1d38d909b7b03bc6de5255892217fa929c6930e55483626685c32419322615185d10c2d0c8e27c84f306463222928c4cb03de13ca927c5d721c1492e23690e0a43f170c90f524589aa156c29a524380b6029a91dc28704a548de02d923581d6029a17cc2f906d948ce1ad84f0a44307cc670521f8a42178290dc2fd219548661ee90c286ff120c1bf83a7080e0f9c8d2521785ba429c1a35213874e4692908c491176d483e138823ca40f00cc01a823d01a646928f5c0cf01a247aa901cd05210a061a397c70d0e5e35ea900c115125d47ee293857ca3f304548fbc2a30551328e08a8ca2a3eb0b0469951f38a9e15f28f7c03500460492861c4d50b86430a8f6c6a70dfd0be617c82f109e107ae0f581dd09e547ae11e80372349469e29291d70e87469c3a151e98bb2144a8f3c3170e95478e225848f08ea325e36f8c96a3c306a40838166a3bf0bec3a551dd8b2e0fd28edc72d0bc1476639685e4a3a7136c8e951d78b9215542ff51d5899e35f28e5d1cb1755474e2ea8512a39715545d151c98a9e156c60751c38a9e156c5d251bd891e12445ba51bb822a221a23ac3dd08e9438e1ee8c5f21c60fca8dbc497178546d603181fc97f730542478bfaa367133c11cc52f047146c601181fca35743ec1fd51a9852609625d4c54d17511cf639e85e29e5b07dc27b4f219e423cb42fe8f28a34f1cbc8b1519f834203528cec11510f546562809082a327170484751918e5a177a8c7c27d0b1546361a18516a3130af417051878206049a8c2c44511c5460e0ee81fca23709f42b94007873e001a002c26100092aa60cb8aa88e4303a43904f3d8766469266ec51f19b91f7629087dc8ff3036c3fc4d698bea35a2319cf3d0c6504de294813699cb172c6724d3f875634fa625c19d18951f9e04687e69b8f03f488d4dbd84e6371a35ac54f0d6906660cc8dbc99ef03ac67b4d3b834e34ea8c0c045012d32ee1338cba8deb0e6c37a46f380da1bca375c03d0dd5363e23e8d8ea27f06b489f517f835a059a8bec1a3027d1b8e07786e2a2f7147c670514985021442393c0eb0e4d2a8e0738aa282d705ac01a914901a246940d580809aff032c064802b019a46946bf463b835a18ea3cac0590f2945de1dc827d01a941fe14382e28c3b45cc30e907ea2eb076c0b05173822a35da6bec1f31af945b622e8406a2cf101c8b0c5a721c1457e13982108ce708ac67086f90ce52fce019801f03f90026004800300222fca8aec1db041d0cbe174832e815703ac055457184fa15c28acc3b9036612aa6dcc1d91b71455e02f8126a2a30bf468c514d88fa102288ec5cf0b8a172c61b47e780de03943f34bbb81ca2eea0e9c05303a5420e2e090830bfd407e80f821b223944fe1d884aaa27b041c8ff494583e6251289dc48121a915be28985d9027d15b62b680d30add1a462aa86010e861a4436982b10b2a142266ec4cd19c2155466e513984e608325cbc443088e11245cb482ba32e0caa3eec5c3099a1f742f048179056205c22288109057112c220882aa187430c2f05137890e0622899c483081944c62d0859b087544be0b880a68c3f187c2ff47f9808a1fe2893c4bd094d19fe65d867f1a8d315e06d8c56a24b067420e8134a23b085c7df511b808a046288ac377013118be02280db0c5d444e27885b10819444603a80730bb21462887cd110af944262ec843aa2071ccc2f250fd84da1bf287bc07500e216c42d2843aa1e717142f150dd8e7a458a86ac5410bf54336013801b0b7a0492861c6170e5542d63569197217a466c0068134a167136c27950a58b62169421b4f779eee398a37dc0870df5146e62d86208a2f146c2d285169bb717646ed50978b82)))) (q (q (ReplayFast.packedGroup 6 0x4c0c7fd47b18f624d549ac473da6aa1cf2255c8290956033406484ad1d1e1bb43ed80bb00e601c440b8777088e403c7bc814b1f4e074416e821b2055205e03a80711ee2411c20c903c89571f6c22285cb21a110a621484ab0bba4d5a255c7db102e12ac22893528957205c06680c91e6212ac42e4f318fb6111c3bb48178852205c9ab485d8b7e20dc2ec8d0b10ba117479853578fb6202437685d7101641f624887fe902f10a4013801b0bba205c245875b26ae1ffc685845d0576049483e53578852205c3ed848d1001205e9ab881708524d4c05d80c903a21774039802700360aec73e8efb024a1ffc2ec880508ba46547fc535788524d4c05d80c903a21774066807100de104425682bb0eab3dc43aa8e80a6a710a43ad4817901610a621493530fb6205c2df90d0885310a440b93570fb54d660398071201e0ab47bc5357888a4d562288762a6a710a4414441f87b6107a9a7c14b096d46562829194a60701c41568f70a3a3037c0dc91d124b1205e2149303269e1f6c87c80cd019212b441b88171046009c00d8777024a11bc08a8f34a69f10a4428c6ed10531f6c428849110514d2e3bd84910ec54c0e21487db00ea01cc03893030dda17543ea846b26a612449a78861040e4d2c7af5353907220a62478828a69f01d40398491083a105c430820720054c0e21480cd019201cc0388837057a4c0c7ad84ad269d4c0e15e8777085201c4037930326a3387410f8f72a60720dc09887c4a1f321a424888368fab1ec424887c8885310a406680c908ba1f52867c44b219d10a606680c908521f562558d0a885317642eb85bf08521f5442e8f318f8a0a8c3ed8869104601d4039802700361ddc0928843022a123c3c583dd1e323cc498186c08fab16fc21e87db0bc6175c3ea872d0d8643e4413878b0ef5211e6518846909711744254d119a2217829a7c07500e63fd420e8ffaa69b051c0a28e44a69710547ae52d7a5ae07bc1168252a693150414a858aa68f43d465f872ca617136c03a807326154d1614382dea50b170c6bd87330c364a129a1c53d109b0c6c3a548178822205c411843f109933762e48cdc961b028c5864cad8a8632b23f3c1b30fcd460606d9180a6631514998517d820245f21acc08b06b11a060348680a16b01a485a5005842e4012025c04b05d213941f88308a6830a4c14680d4a67f1be427651a988ce1322793c0f5228139fe7938e7f028e3dba04ec09d23514cf606780d10ae50e5e0468093072d4cee2d385a90219039607280a88627137418984f0800b0374002533982a2051470d5337a2aa020299ad1650c45143e28785b6a667071c61f533189be07d427941eb83d608f2997c1a121094cb60c4818502063412995c5ab09e14c1e0688d9101014afe26f9228a23b44749834f4b9fba3a6c10b901088eb4afc23a4b5388a22d4a776ceed1c7e3d2c70252298a7a13ca903c3ab0959001e17685330a0a001a901d229030947ae16182cea287033c8a15029a3d6481c9014c5980663162804d0091d2a086c81453299afe06140c4808f226a040c8f8806101020bc401c4f4986e2137417884f69dfb3d2477e8e0b02963baa993c0fb02694c9614a82589e93390471381511e9139060a281471c814c8e15e9070a64314cc11a5135806e00cc842913501a24c7e8d28080a04739fc811821b1ff120be4178d0aa63b0a0c2bb51bd95f2124456f504f807e4962736c533000d37967368e4b1bca3ec2389c05d0e2539b698e8e6c9fd741a482785fd20cd39ce715841d1d2139867398feb044e3982739c21d043e39ca5c2c2810419187e2e0861e94a346f45c24a4f94a2156c527531d8442085472c531b856e428a428c851108e123441c5059a0b2140480753199d06409410d8ffca62f121483980390236102298ac8d1022a2caa5c2cb77092e2e1296cd2d91206125c47a531392164c4624689009cdb3f946f28e6c801301b4004530f80c20492986c4810f054c2e2ea8518a60b4c147f2821f1cd92c362438b0c9db33a6c3758ed8a6130a8c51c53078b862f6a982c21d044e3962981c5030c2d4c0624085faa5ff006c015806f00ea0c9c1a852fba5f6110422788faa5fb112447652fb96fa11244754383870617ea97cc437136610c297bc5c10b8a2f8a97ac3dd07b62ef283fc2c320fd4bce0988f6ea5e30adc2f54ca18df23282231c5d708c64382977c3d10a9148762e5921d0bfd4bb62ea924aa4e30f8c93852eb890a102290ed21d08411d0e2958743252543e624790f8a313123c2e090d0a1f31cac39a90810d7a43e425b82c3036e462239ec5c10e79440e88184e8941f11142258a0e995f1174657470d891e1c3436052e98d3a18aa881c69722054b9e92e872c8cff097433f4c818b8e3202972c44f088223d2938c5d3026249c2971d29101a945468f69150a4e349c423b47158e2a1bda0adc21702b54ac60a28420a39347249588c1a8eb314b43ac52e18a5a0a8c08a844d0eb14b7e37884b4a43710fc90d453f890e14fa96ec1471ec94b6e24784911779026e247809aa5b3123c24888f2a51f123c94752d7899e14da96ac4d50ba21534969c2070a1149c6938842098db0eec63652d186ba0de2967c45f0c6d353e15b8d4ea4eb0f8c246927524614b368f684eca5970164092415f8502057a6d9c3db1b651cbe2e1872f0d91) (ReplayFast.packedGroup 6 0x10f440c85bb0b72209408a891e904b10f440c844b0a5214c4412843d1032113c29485bb06722462412c5a10b3610f42188437036216ec2cf88250756206c7f685bb0b7216f49a583d1038120961ea83d3180d206e038810f0bee16f406a874f95c21d3a40cc5bb0b3e166c2dc85bd0b42209440d8b9f103214a42988b9925de4c4c5ce48258b3e166c2dc85bd0b42148c297852d174e208c4128bb106724c4e21b8513086206c41dc856b07aa0352977c5bb0b7a0ce45cc52d98b7616f42978b78a5a74b649898916a55f17449695283a5ae457c2c551a99ffa3dcc1569038991f068464751918a9a15f286fc10322fd32ae1438caa958316f45604cc1998246427f6d2830a253f0e2a284f29eef3f0c7bb8e509f873fb410d82171f853fb67db82211fd9434e03390d29fdf09a4132825d1fdd434e034806d1c45415e03380e104ba181282ac48f212d40962e2848d21a5046607d818f02314036240816681cb01440724cc780b6331a805c1f313ed400698f82f101011c561ee84cf05fa139c1ae87149f7b01842034f7da1960f6c86f4f6587c635e2793c5c71af53b762a184f89d2b12142064d9b8a3e15542e487169b0b024413e8f269a2317dc0c14c2b84fa08f2611cc231f9a409410a8ffc9847308c11182191fc9308e7de821d1f61278e241840e8feb11a4870457384be402c82a850520c9097e12f900109fa403212fc50109fe415a0e0c25f03810e1e6888582858f07cc4f1425f8a5214bc2988c2083830704615852718450706291852d186906f66cd80d4808f086c768404180824962000c1b708fa12c42de80db06961fd420184c91b0a07046308f390bf60e1c000873d008e0b5c3b582c70c620884111864f037a063c715404781b60d2c3fa84031b0a070423e81b718c216f42fd84c9070e000439e80470962097c04b86310c9e06f40c8818f1c3d097e0a58edc800306dc277800105c6092c0fd40019e72036c25882d722161dac74a8001037a063c7b2815704363d7a123c2830ae50006123876b01b6199c8dc8001012e097412f803d1ca93a56277838d25dd000633391b90cca1dac06d8085012e000403c833d1d2a05347b2ce17043a38aa79ccf7d02ae052c7b74edd82ae08947bd476b8ed6055c0a58f648ed73b7470d473d8ed6055c39e4edd829a39c23b5ce4f029a38523b4c033023d1afe01e809688b303fc09a41c1895212c406d81c10cd247346c287f508060d2c04a808506360cf49ae83eb0962070433486bf1dba06dc23e83d1232e19942648f391ae606140d687690eea1dcc48e908704b63a5429784588ed335cc1f584b11dba46a43b58769210e096c74a853108b13a567138e8d1d2a063c1cd86b2a35314ac28f84591d1a4d7c74a4f3990fa14b44414edd9c563a6c9b08e9095c711f45714d8588fa1fd420181b7099204044d947f5869606dc23e8d850fea054c23384c91e723bf21c3c387255d1fd606d8d85008a12c43fa81c09c1746e404b4d858696025499981b71b0a11f401e91a91c1206dc25e8f3926ca3bac76e8157031a4742704c18f029647426c2cd85036e4d9c25e8f391c160cf4704536788fa46a2705ce0b1bf2053420c88769e73361423e84bd036210241f4813e9e673ce420e8f32a6cb11f4264863b08114d8e13586b2a6c31064229535f85da0e6c196535d807a496299cc1b102851f563ea93391c054d6e0a28eaea0633fd41569030a6b31514278509981da068c0e849bd836242624acc959040e26f29aad17500aa02fc8535295a52a4d4e0d18182a69f014c092534b98062e642258c22a68f089470052af85e24aba357c6af0ac94d161d284b4a66b01a403582b48ab3150412944938ab2124c2ff53038202050296bc28104214a1e0d78142a4731b0c8b951eb850e160a392c5c30e4946562eb845f21c143e62a78ca11b050a962be82a509cd43ce167928705864d12655c4cf0d2e1a8496b84e88d33153c8f582e3050e4a1a29accab0a690de621f83790d32432a81fc441268d3cc62388f829dd3141427f903e9d871be436184ed054e0fe23ccc1a1011e03d43cc4ec182ea059a747c03f01fa037c0b2933524b136be0b68037041d285e0ce8417264d21861d0883090bb024413c80d490a30e6c176832a90730ddc50b4829820e45fa40bc0a700460db2321c03f0c851cfe0ce873e8fab05440a58ee48f773b0c6f4821f1d811cf60a58f548c07122c25b4503863615143a544ab8956140c39e92390c051ec631392588c0710f43ed90f30e56420406680c9095a01c43d886030ef604c44148f708f6310f43ed80cd019212b43e4807500e6124430f903d1ff6152c8ca85170f75180e0398491102e180a39ec503095610f441c87db21ea1cd435e88290969140e39e88510f6212ac21487db00ea01cc03887d50ba60a8c098885d0dda1244235882707b604546e48ee91dc61b0430b84cb0a061464430485d8f621f5409880cd019212b43ed807121f20af47b847d58f8a1f6c3ea86ec90a312ac3ed802700360494428846b21f121463d880cd019212b437682bd00e236bc3e247b18fb61ddc9a586ec8e7b214441b44ab895620e439e877b0f62214443447b19072033406484ad0fb601c487987350d7a20a4747934f1ef11cf63ed84470ef512ae06680c9095a1f6c41486ed095620dc3d8873c902f)) (q (ReplayFast.packedGroup 6 0x34f40c58533073e08c2624cc65189200a400d8c449893161c0f18c65047e0a54147829b1266019c2bc83c707860db414b818b1892370c6f18c991baa35ac0218377073e43f2624cc49043e35ba624cc49043e356463d8d4d1ac209a417583771cd931260338c4909fe0d0c6b28c7b1a9a35840ab935d04d2146a0f1c5870b76167c2cd828f078e0cf428981e3041a46d4632cd45043e34a20f1c5bb0b7a00840f142978b760a5c2a08c751b4202346b1416588e245bc0b24c51852a16e416082251b5530260d191c6973316e41608cb0923f247c2dd8bf30b720a541608dab044a34ca23bc47701d9247e00f8297052a2e6223bc5bb0b7211dc48f844103e6302223bc5bb0b7216f421f844508ed312662484ff0a023732624cd6f09fa35725ccd0a7135f16e41608c54933f0e141794933806e008c6b44865891a2a1242fc563216a216e00a832a90671fcc7e68ffd042e3a0a3f9c7f3043e086472547f39f62089472c47ef90fe04544cc4047808e1fbc6f8821d1bdd1fbe10f82271d99011e76980471bed1fa698293188c6718cc79f8e448fc70d3c0b147bd8432087c72947878f0e3e1c10f8e388f0f089410c8e3a86c73b1c1b18e0f04363c6a1b1c363043a38020b1cf770f7a058c3c38f770f7a058c72447bd9eee088c11282191cad1e1e10e8e468efb018408081248edf0cf42784725818a02e40468091053e0952061c5430edd009601280c3011a023c39281810ef91c96061802d003a1c923bec7871ace1df23dac31b199e363a3b7c48306420e5a392c703023d1bce18d90428dd311f42338cb48187030c012c7ef0a620092061c0c301720f4439281d0804b00943f94363843e089c7884025804a031c01883430dd1097e2a39092810716a42d98512804b020c3f98025016e0ada012c0250186031c05c80c5037a024c016808f1b6217ac2eb813f095e15dc10f8ffb1eb63fdc7c18ff51ffe13f46244163843e089c1128fae8107020c0b180c7018a030c01280b9037a37642ea87f282c7020c90280c7018a058c2bb8865018a031c2bb802f041a26bc280825e81074814041899f018600b400e802f04be140442f87bd0ede04f40fe83630262086470a425f818a031c2bb80c5005e08340498e5d0122097c73284fd10b50d8e28090e91065058e06280c305aa1fa46a880c5005e083406380910aee058c12f85010fc5097e72a85331cc9058e062802f041a024c7438e251cba097c15687bc8107020c06280c305a9020e4cf8093011a024404787f31aa21ed462880831c2237a470c8e291c4a11c41d082ed02c61bd41b18e2d06ee24cc1a48e2082c711c435b916f02c5020e6a88c6509f6023c0418e370de6024c9af8e96810713ec1d0841d01060cc404780931c6a1bce35491651a01020e27d808d011e1bcc35491651732020c6f580ff03312e66048808f1c5e03fc5cc408389f61bcc8cb83a1033601b406380c50106023c1338c49233603747188da5194e145a632c4fb0126023c7438e330f6a387c6248e888f6b4bb406380c30f69312607f807c973302440478e2f1c3239a403ec6f300fa06624cfc0c5005e058472d801d133d26be74984ff1cb5267e10c81fd1c9924ce06380c50c6e15da432c0911cce024c7458e930a6621948e9885a8647150c191492d8a8613c2471c5410f0520662a28cb88f2f15141928f2c8e9f03a405343ed8b760fb23a1c36f05c91c966b387968d4b00bc048801d011a35a43cb44a1a2d2145223bc1f3173d10d60f989ca86fb0df435284ec87db09240fd41cba2b61b52076c81907da054c690843d07da206423b844f1b0211440aa81530e9e043c2fa874306e602cc07688e3123e1c944d784350942072c069892d26820962496c5bb1289247e2dd85bd03e62e423a1c3ed02aa2064632447782aa054c0878743022a247c2fb84770311247e2de85b90b762e7c0f988e3057a3152471c0b31a891d0e08a899e8e4b16e439282c11b551c960e3933308ef0dcc62443ed903211dc2dc85bd11de0fb41f885b90b76247c0f987430e4a24ba3a1c5b90b76247c2de88ef1d861c64496857c8e4b16e415e85bb0b7a3674699806303fa00dc2b5c3c7064d11de40c843d0b3616f42d08fed08ee238c0f9856b11da1c9447483390862122c3a188f092174d0497147438b7a1d0c475456b8b7a07cc2b5872511d115ae21e856a88ef3fb423b83ed07e22064499890088ef112c7f6881908ee245c1f683f1126511de437843d10320fc45cc848b07da043c2de8c6b121611dc0e3931488ef17dc1e281891a2211dc4704c6b90320fc41f689331fd911de04a815d06fa31ac23b4fed8b7622ea5ccc59b0b422e6421849338b823b0c8ed466d8cda2142496c5b91266153c4964d818b7a206c4084d13838e1322250c4a101a926be2de8877135e113c4c94cff86a22e9e075838f18a52e6619e8dc295c3066c99349af8b7226ba003cd131a4a340c67f80071a2d10d62cd85a1034e068c21a44a1894236024cfc5b90b7a267a493c115133d1d3e08785f70b7a1d3a412c44b089e244a40dc59b0b4201c403a84369033206440d85b90b7a4b645c0481b8b7616e440d811511fd206e297844f11ed206621e88190b722094291852f0a5a249c900856b8b36167c19c85130b4210c41dc8437036215ac1ea881a924f16e408a8926904b) (q (ReplayFast.packedGroup 6 0x333c75843b580063ad41d181651d420654687808700d218fc3589227225604347548505002d0826913863f22561ac400bc01704110b260018eb502ca3a8407c8027005a216406b80d507560e9c75d8c4b1d6d0436019810d0592324489c8eac8593043416483b504fe05a475843b5821a3442164c0031d6a00cc1d18b851d7d0b160b28ea1010e06546878069188505a60b28ea1010e065407c8d0f00d248fc8b28844821b0594001815d021a0a04287410da676020c28985b10219000e0b28ea1000605a47548eaf055a3ac41a28de710b20b1416482cb85a63ab2164c34518e90b1613a821b1d5905a60198649247a05847568eab04fe32440b48eb0833305947508027005a216442080f71d6245a41568ea880070ea41a28de703323aa40018c6f1d59000e0198859000609cc1624199868a1bd2001c1651d4203e4001827704e609d41388ebf1d523ac475583431d7a13fc6dc912b068a19446f38d0d160d04ce8948db8800705947508d0f01f2009c016885901aa31ac06b80f31bce3a940a5818f02661a0485e80030f6105a60b48ead033208d475442c59a06144475f423584e6143a0ccc1651d42066c04480691a1e0ab40cc8399076a0edc3028ebb1d7e4984164419982ca3a8415681d902d23ab40cd808900d2343c07c8035005a159433d8695233608d416585611d7e09dc68b416982ca3a840cd808900d2343c07c8035218e3adc0cc8ea9055a05a42b2869523360b141ce8ea521363aea0b4c399076a0edc6a38ebb1d7e05a41644565a2f2479409d87391b71066668781651d42066c03481991a8e19bc01991491d7e247c27d90c71d7a3adc2bd85330ac9247e019820e833300cc8a48ebf073e267a0b2c16503323ab41398ea9123e1bd66468de6833331cc0b280bf1311059601681650a1e345c754416581820594758850f1d5232344c68de682cb041c75180f902ca1bd48b78d2107720ecc0cc8eba9a43143c754802d1a2f345c75e4d1b8736469475b4d1790b2087410f8ead18d6379a0ccc1991d6d32ee79e8eb68deb05940838ea3032e021c687850f1d5201ac35b8605005a009c42c83990dea035263ac21b1bcd1bd607b8c751d591ade013802d10b2035c8a04165820e3a8c0cb80f9004e00b401988591d7e32ec06b80d507520eac1d38eb51d763adc23881650d6e1bd411e8eaa82cb0eac75d83a702ca3ada65dcebf020e3a8c0cb850f1d5201ac019823d1d56076465d80871a1e46bc91f83a3073e267c75a4d1180660832687cd0f04b6143e01981608a1b14342874d0f9d520994755825b006608f263bc26d083a141463b4d0387460e7c75a8eb701261b6a67dc283199f2164169c2d705a532e613b9140996b037c0ab9258994f09a49904c9ba16a0caa64ad12b1b71323610f8ebc90b332347548c951bce3af442c8ebd191a326610e8ea8992b3af4646821f1d51324607180e11d4a321c6f34c8d817a033c0b0802103b6429c6f38ea7044a3af2645c23f053931460d98c50990f3af40598c851b7a2e62642cea91d7a26bc42cc8591d59159e4d78eac895b13ec13c8eab011209cc75682811d7e01a412d8d470d6619bc33284ad0ace15ec75e44ad81a6033c2fe8ebb095a12c426084bd1d4a3ae40a681be801f066c03482ad001a466c8e791e500260822006c00d001e390a63fc41109f60ce475a806d250131ee12d827304ea3aa475881d9055a31de10491291b7531d60788c739bce31be1138ebc98d701bc07780d498cb0224133919a98a30eb48934c09836204fa5fec5011d792e6675382231d592e461d98d90935f087475e499fa18e3ada499c3451d6910be2178cf0850b03e4142491f9d7a216610c836f1d4d1bf612487128ad7113c2288b908a37089c1108fdc8a2b3e8471f814f1e8d11de0a7815502ae3b7a1dfc86b022a24f20f3c03703ce48a4193433585d233ca003c335000e0a541a789ae866b247c14a83350b7a4d3c2dc82c106de2e646d383d108ee34ca19ac007052a26ba003cc51000d08c60318326800f08c419a823f126616ec2de800700c615aa14bc0d91aad001e1188335047e24cc0038515052e0efc64842978b0e326c11f859f193231fc2dd8d5f0b360a3c299851b0db6323428984fd10b20f0c14b451b993606840d281a718de321c64a85fd08e22ff228ac295123e001c19a851b01b214546ab451b8b7216f41608d05173205540a38da71812332a28ac231052a14542dc82c1190914561ba8231066a08fc49985b9052a0dc428a83770582367228ac5b90582368a14dc059024d001e1478295000e037c06c8cfb053631ca19ac29503c508c614a824903c716e48fa400780ce167c2cd828f052a15e42c381e3046233ec6878d25053608fc0218c731266340c13483351a360f1c1a183710a26345c6a18377000d0cd62c38d2504d231cc687843d0b0e34942dd85bd078e0f0c1b892ff052e345c0c5839f06ee1bf2118c1e30b0e167c2cd828f052a08c428a851300e60ea414b83c7066a0d0c28d8d391b820a6c0ab86eb1915146e0c580670086319412082491a5a35246a08269133e055c69e851b24b131962dc8c6503b6311402f837105822e646d18c8502a220e6021883898cb350463b8c4982ae1baa118c067051e31240398d43041a18d401b81d51a5a161c6a4826901120f1c1e18371052e) (ReplayFast.packedGroup 6 0x172c92a4c918112415a002c1970009323610d8d2e991703649ae4559852a1562643c3b32235285e0a48a1690c31054430485d80e6217263dc5dd18f532162a093248c7f05e431f416782de059a63fc1491c8131ee2e0911c98ef0c6c8b34c7583f607f40ee8d8898e7039c8974c6f80be42ea635c0db037511660ca8458821b09240864c4b84fe0842621c2fd0896330261ec7350d7a12e261bc4cd2436147c8f68514986b15045604c318fb2169c2f44c1d83ba30aa39cc541052a1ce49924bfd8baa474c6ec90b305030a048ba4bc98da24b7a210c59308412e666748c9c972f151c5604b819a2a17825bbc555059d2c1e19c85d907ca10c2509c4811a25278e8f582e4935f1334957499f875a04ca4c6c44925e526264c48c350ab630e24c4c54f0aaa30c2499cc37187a153461d491f87a211ba48ac31720f123fe5c1844f12011f462a78ca10fa109f62aa827c91cb120c20341d181e6074242cc43702024be23e9c13105691ef629392d48f633e447ad814b1cb11cfe08a8a128acf01b42b3473983f607f42a092488deb052c0a68df48da7063c0dd46b7a2b20ee41e882468d2b054c39d468182a23a3a007c23f001d19ee1d084b3082a0cac0e5845281631aa4311832b01624962321c0fd0c8519be1ce8d068cb713c426e91068ca3016491a4167820606840b3463f81ce186602c80a68adf46f460e4567866a0e8c30c45658b96495490e8ce50e8e051484645638df21a143e984e88ac3158480c8fe1042e3a7a2b0c7bd1cca08947dc451585fa139a288c4db2569143e2c783f48a0b0ce46ec44e18a8e0962256c0350046047a23fc11513390ede5cb83b7089e11445bb43b181260ec469143b7972e2f245cb844d17010ed62468be286cf2ee42488be8865b2fb496d8bfe85970b2c48a88ef087e23fa169ce7f05a63b9c0aa8e1c85a7053c0a48e0485970b2c97288e48597112c8c242c991a6235422588de858b491426a86d2854b0a5416f427d8a3e133415242799e721452138c31513c508d62a284f6841316942d38c9283330bec1a98b0c82d3166c668416585f640fa09dc1c302e6050c99d4133850611fa086c0e900b602a4849918a8217040c760401781c6005a019c4650581000e75e80330006089c6f340339d5a00cc75e407d84e2322a019c0031bce087c1128ea9245a3a9a001c00300663ab2001c0f100063afc75e802500de21641d680d505023262019c0031d7e3af4012806f10b20022016c057214d003e02a924080073af400184fd1265000e64280031d7a457c8ae8b9880070d1475a83a31d7a0d2c75982e9065a465c036854b004a321c752806f0006216428b800f00aa076c01c84e10ade3a84916923d2216063c7568eab1d623244632400f8a960d1428b923d001d005e131919a801f3af41a58ea7068a3ad41d18eb305d20cb435491af01e2009442c8eab1732075c8b483a7194e3ada006c1931a69002607b8cb8800700d40018eb500120e6468d4009801a3aec004801700fa3aa40018eb502ca3a846878033005a3afc282800f021a3ac2019c0d3002e01f4754800d1d76000c75a81651d4203e40568c911d5a066413b827102763afc75586510a0a3252016c01700fa3aa40b28ea11a1e03e4141827d1d623aac0cd82ad1b19005e0068ebb00063ad40b28ea110b2104420c8eb9002e00cc0699126802f000c75a81651d42106475c8411001a3aec013802d002e063c7528c4d01a634ea00bc07d1d52005c758810b021b09d42b3410b80fa3aa475780171d6221644d782ca802f000c75a81651d4201f475482ad02163afc0b48bfd02ca3a846878069233647948cb807d1d52000c00b8eb4821701f475480031d6a059475080691a1e1414104800d1d7600d404590b91d6d01f603e891f04f23aac0448d0f04e63ab464881651d4209fc758819b18fe12b203ec00d1d76002601980031d6a05947508027005a216462683ab1d4a03540c780f11bce052c004841108320ed2004c0031d6a343c0044033804e00b442c80d70cb50036019800d1d520d9c758800d1d5208d47568c9102ca3a840ce8003091601f4751810b0066083c0b09109095900360b28ea1001a0ab41628eb0801b26bc75680031d6a043475f850502660594750819d083a343c07c82c9001a473a162c9af1d5a000c75a810d1d7e1414099885905a63aba099c0031d6a059475080f904e209d47558eb1055a04cc39f410d935e3ab40b28ea1033a000c75a841d1a1e03e442c82770d6e05a48e7810d055a3a948a98eb082d300d40458cba821b26bc75682770d6e0594750819d00063ad420e8d0f01f2158c8e7935b055a33ec758407d821a3ac403e8ead02d2216416a410d80fa3ab40868ea902ca3a8415682c480fb01f475f8027005a216413b86b71a6201f475f81651d42065404380031d6a01a4687839907660ee431f8eb71d761ac4176841d06550b160b48c91021a3aa41628027005a21641cc80d501e231d20b4cc9100fa3afc0018eb5006a034c1418eb11a3605a203ec10d1d52159c03e80d300063ad40868ea90a0a0594750885904e209d47558eb103b231ec1568c770822106475d83b5a24e3ae203ec0031d6a0434754850502ca3a8407c8027005a21641da80d701aa0eac1d38ebb00fa3ada1dac10d1d52159c0b28ea1021a3aa41da8eaf055a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e5203dc2e9060901e6019807100de0b4c16e8efc80cb122c509402b857a057c21480cb0fb6033406480bb00e601c403780650056009c00d86030956212c0928efb039a05cc243836d096e1f14411880f108604547028f131dce3c9403d8079040a080c096812f06b112de066802b06da01c4037801b004e212c09282d3087a3bec0db875500e201bc169843d1df606dc3d587b3022a31f47928ef508e212da301c15f08521f6c019860310961d7c3bb844b0eca0f743ba82e105861d4c83a8c810e56132c34692a122223db23bac7db036e1d4c2258755987a41d2374c44520491a467ed8e99042e403a065c0cb02be10a442584aa8b67086c7b140cb8196009c00d812100e601bc15e87891c0a3c4c10f8f2a8197057c06585b3036e1f6c3d587c50f921ecc2e0848f219d180e0af84aa8b6716cc3bd85b310d2171c42388268b67032c0db815f0fb61ba43018823089a210c2d98cc28c07057c3ed80cb036e1ba484a84510e6a1af430186910955180e0db86030fb51a460af87db019606dc3748451212a1cd435e8cc30e5a1b0c03a8071102a1a441ec92668dd317343bb875f219e123c3b24691885210ea32bc2070a4e1a422d9c6ef0d861e2a13cc01b005209e40fc40cb82be35fc0668027003612ac092818919ee032c40d85fa8197062400d80cd19ee35fc05d80730052032c1e38d930bf602a40fe80070fc5032e06680cb017601cc037801b00520f5c675829d0fe9057e1e8815e84f335fc00d8029188a417a0afc15f0f8a1dfc2d987b90066071c3e185311afe01c40378793057a1d4c77d8279219a10f4233825f0bca1eac97387a88b6712046bf85bb0bf615143c943f79e22380c10b8f0282bf0af4039807100de16cc23084670dd2195c0af883702624d447ad415f88ce118421e807300e201bc83a815f07ee04c47ad821f1c39195e013801b097e049477d43f7887a41d4233846100e2057c0988f7282bf1cd432b872d0d8612c403a807110221dd43aa878d07ee3dac156815e8f1b04bc7b8819302b11d56019807100de043c77681c70f190fde258803300e201bc013801b07ee3ca46a0875482bf00cc73e815f05b6375a3bac07500e601c40378f5b1fea39647fd812f028e0fde1d083f68dd31dd43bb8f270e66186c29880330dd2071c3a645b39a8634e43ba85b31a161dec24591a7100e1db22d9c7751e4e1ccc30d85b30a621ba64f180328b671d8c3ba8531006601cc03781c70b661e9c3748d491ba237926a4c7750b8e351e14383868b6700cc039807100de408c7b782db0b651ba6013801b023e1ba26a1c7771a7300cc00d807100de0b4c0138d3904f11e9e3d3876308821d7a6a0c1c7024134ee40e88111a761eaa69ec0731f363c5a69dc03300e601c4013801b02623d7c7cd8d3900e601c403781311e86385a69cc1c7023d34d696e8f1c9a63385c10a8e1498ef05540a78ee4905f085c7ac47f583f2058a3c3c7f508d2169c8a646e780e601bc24dc7871f1a391410b8f9687ef43b424d86e7232e20c419583df07ed202e2a28ac0901310747af480780ea01c48529110900b123425a44e181461382401c54526191ffe05692588ffb447c22c47a7889e1124408478588064c3a2d9c5b300ea01cc81882ad08323fe22d9c07102be3da420c903482bf01d4039807102bd0596232846d0955057e8188f748067057c01980cb017601cc037829f0fd1057e2d988050f0a202c0af801b005207f49a18ddb21e21ff40b287fe8f0b00cc039806f106516ce0af85b30f4d1d6e26692ac8b6700cc039813682bf202401985ef26ae17aa019c80b0b661d6c0af80330ffd1d6e41784aa8b671d6c2d98785058120067bd841d20b51fee1108e5e8f0b15e406680cb00ea01cc976846d100a15d42aa905d20261404834475b8b6610f43fd87ff0eb61e123fdc07500e2342c852848b0ff6118c40447fba222469c402475b8b661d6c3fd88088eb71204976875b100a110c3fe8c771006366c24b88008b67201c1e885b28ff711243ad45b3900e1fec40485b30fb51fee3ed90e920fa1bb22d9c3c70ff617042d987fd0896178c868872d091612443ff8d0b21ee0d248889079100a200c290925c8b6717042d990d1091612443ff845d1a1516ce228875a82bf104425540838b6616a42d785b50a32057c0414d2f8a860c8424191129a5b0c5c4964c93a1c2169427a4a19890a103a508c5a50b4e11ac6494a0f89be076c27949c3941e28642208a10936326c44d284971385326e047919e90bf42140c0401190be004464d4c9986ba438a2e2c5c5193134a6233847d081d0ede839840c85970edc1654d2780da0e8c8cc4d2587e219ea691c3f1009a0c22690c0890116406a178c2f1062e0db2287c6c30a1d346e7398e9c9a2f110497e4d15812245da689c41708b1344692f8c0a9a1f41347748ffc9a1b11fc4414d07a23206024c4d0bf08b124ce4c4893299831514660933106b5340e0518547220d33ee1f4811e99d3170c29485e099a305346fc4cc1998213c2667d1bb1341330663c81f709f132ee9989232997319a48bc8458924f0f940944885924e2212650d0811a4d327677f934d1e992d4e2278b529833094431a816284d730642268bb084cf09ac1338fe29933171c2e08a78980346f46004c6b831a31aa4cfc0f5133d1a060c68680992b) (ReplayFast.packedGroup 6 0x2636041853114150586041816110d1171687d883e82c314bc4f5808323ce212c30681608a5f020c2e2853118f214ac2ee87a7137a0af450786e70c3a118429747a788ce1dfa2e2c0830b8a14c44e1407185f601c22e2c0830bba0704041852b0a62283c3d38451212a1cac36685c50a5e4aec4c645c5a12a1cb436185c70b8a26f45c2878b17dd26362e3832d21a10aae28282ab25511446467898d1669049624091e7038e46b458390b30a2233bc61f818502060492583d32d12822b4e1248cec8a5f14bc5e84a9582824c0c1f4914c9523050c94381a305c1299e22e8b06941f14bc48e49bd8a5e2e723d3c52f180d14a629489248613345c5bf844f11f9006600c8679061114ae2988083129214c429589bd0a8a1ed40418a0f0bc61e9a507c083133a26b44ec903f0a520bec3a589cc938714bc54849bd8a56270c8f389bc9387020c295884b0c1a05844dec53101061e9e29489cc8a57020c4de852b0f4d26f6041852f138d20fe97a83f29047153c612481b8a522a523edc45d07ca176419c8b07086e26f416ac47d05a9178e19c933109b647a42824161a662136c2a281610ede145a286c45d196d04b618d92a48137484440a4083813617745cc809b0fb6177415c881b0bc64cc42dd854109b643c4953876f0696020c09688230b0e14343f448238a8230f240dc529155d1f6e04d85dd057a208c63c436786ce123c8db467187ba35e230fca890896299a2b5c56b1035178e2d58347069641e204dc09b0a5227e22e2c48505ab176419c845d07ca2164657409b81364d0c16a409b87a2026a18fca8f089629b204dc2d50a7a43c495382fb063e07e45078505172a152c4e185c50bc61cb439586c32102026c569922b21962efa04dc83f0c3e1f6c1ee83db01362ed216ac52f13ed030605f80bd0182071416a867098f314bc5564807900e2b5a282c5d90a091ece19087b2906f20dc1294c6f81ce0952636c54b20a931362a38ae6988b2fc42468bd29887048c0014c3d8b1648b45ca4b99857a208a5cac33d0a2d2e1608a844f0bc6249c39684e50d8640ca5a5c1011811278e0818d70925b0c44496499f8a522e924a0c05b00be06223d9c4850a8634bc76e811b0f6524c62a7904a908f04542278926904b20945ca845111d91e961e9870888834bdc27882fb0882211c08a87a4908f211c81f8930924f178c39686c30d0a477415447a58bc61cb436184f105f60fea220c441089e211a27ac4f509f216c43d246f58a8a1bd2485c0cf11ff02f414e48698a6214a45a5484b817e034c1eb48478a6223f2421c53120ed209e69b90e507ad0c9600f8325104e1ece18985bb004a13c42d885ab0b4a1eca106c20d170a49b2420c0bf014d20fe87a861f0e5a32f45284837a4860952413c02509f213cc1928514904741c4012881da6921bb4152481b921a112c47348159a222f9a408c2f30101203e1df8f0a900f112445c47f58b7a16dc2f984088fc70f4425247c987861f223a0ccbf0e811f6e52890968f930f5406a47c592d6125c4b647c3800e450a3ddcfbd08111ee62fc858a8f671c6c20647ab91fe110422488f08f5306cc06a401b8236006a3d3c531138d1e962fc84068a373a6c7a5851b0c9240b23ccc5c100ca0b0c6a392148233051408c47938d1a4a823c6c2fb0f13116c493477f857a1b9a3bdc0a3090e0612037c54f00dd1b9e0e38d730dce284a032c06521b901c624380708eef0f8c0394775825e10223b6cc2b04a91dae0d181428ecb1cf43b18f8b029e3d023b1c73d1c7100a601481868ebf0af48d647558ed63e621dbd1192529006e00d83b68ea7006c68a474d8036326a38dc01b18dd1c1600d8cc08deb006c65d46ed8036267a373c01b17310ec600d83b08ce3006c86d460380362502004c01b001104ce00d81328aff006c4854515803631e2273c01b1b0906f600d81bc896f006c9a044ab80361e62214c01b262d0db600d8c6c8647006c191435b80360d6a1acc01b0f490c3e00d8cfc85a7006c6264279803620fa102c01b1081080e00d867082cb006c86c40d5803603520afc01b210d00e600d8038825f006c839412d803641ea066c70b0e09032e7998eee8177164c28a40798a8e1e0a03ac2fd188616342c78d9709cd00ae227802a80e707cc2918f6080e3028c586818706a649e2037c61b195615fa019c35d0e3500ae92e91d880534cbc0c44027861e239200dc0bb0056118c05d8029005601cc038806f00361d8c9768f6d004e00cc20c8f4f1c2e08947b140338056006c05d92ed1eda032c014807300de397c7da82252021009e014807500e601bc7d98e5b044a401a00dc0cb005602ec013801b21c2175401981251a7601e47ca81151a7900ce01580cb006643842d380bb005235fc039807100de009c00d8129229a047c98681c702c61b9c39380010dea1eea03cc0cb005201cc037802700360fac221812500f2058a065c165005502ee05d802a805300ac01480bba1d212aa014c029003600ac0fc81fd261609e405d8d7f00e601bc401847d19c61e24065876d02ca01e41b140cb805609e423e8d7f0052006c0fe81f910061e2467180bb00ea01cc0b28f2f1e2e140479b40c99aea47da05dc02b087a02ec376848b1a1612aa05dc02b1afe009c00d802903f207f413c880308fa047c3a6802b26163e6c40e844321d2)) (q (ReplayFast.packedGroup 6 0x171c4c34a978b8e2a5c4da8ca311012a5e04185c70bc21ccc34d801b0f7a2a544e7808300362a5426d8fc312992a562ee8a4d8a9e0af487949878bc21ccc34d899b127a261c4bec545216513d618d897d087a13d24bec31b1bc2020c526831b025a24d4955801b0bba2a5415e897d18452a5614385c70bbe1ccc30d85831291293e15e8de4895f06cc2574a4d8636119c27a4a4b835a035229bc88b0a6e29a49578ba2948f3c5470382171e0d290e05e92c893af14b44eb4a0f86e60dbc12a49119222243c489899f1149282e80f8e5b042a39ba502d15f05c526664cc8af2940714b45b849eb8a5a30e24e1cb9f0a5a2ec2355c5d30d55268e94b8d369333267c57a499580b62b4a4c3c9990f7a254a46fcb6916ae113446f40cd86ba03324c1cb150a5a2c0a403c98713260f8c4ca46c99306201a066c6c9019a1ef24cfcf2724a61ef24c6d2870286068c638415f851a057a4c3c3dd07b6268a4c2c6c10d1a0ad2355c6ab2575260e2288445116925fe4bf8a770b9e2a5a4bfc5d10ba62f624bed15f125f084413f892e92633e347ab814b1ca124be28882e2925b0d745aa48a9978a11244884847890e340a3eac7d51df238f40a38f448a930e342a4481b908e206c70745079142227c45588a9113a229c61b88a489d313342838cdb09d1222e44591c32395222e5d98ba9175d0d9e1b3888a91ff2ecc2258c1a919f2d9c2258b54919b48bc5f84815902a0cb2465c4a5119507fe49981fe9047153441148cb8ade411a135c26b125d226e7418fa502963dca40ac81506ce147c9088c4486cf0d9c5fb848d17b52056445851f1029222e1b38c108adf46f42b78c01091a2f92438d29d0bc110e60c6818f0872446424e43139e6e0c4c74d4869a02a085c7cf4847993a05440a58eee9073086c771481d9bfe085470046ed8f720b9437682de90374d347154649844e087c8158649201d187630e90708ff73fe40a78f5a8a031fec27f850120811fee7fa84fd1ffd1f767d48e9b02963dea3c6c78d202e393c10d8fc08f1b3fa43fd8fb48e871d0c10d8d348e873c5c0a38f5e8c3b359c40e426d81b6452a132c26504da39aa305d0371ee20ab47fd4515a45a442c16f4511817e033c0e644d5807e00f4001446f875613221dad06b203a14cc831432d876a2f1c60d849706590ed696d83b506590f6606991c084eb0b941708db704ea23fa16acbd30892248215fc59307f102ee05d8ec282c315f425c84b50b064d141318193229d01c6876922b021e01c2019c4d50ab64aba00bc60b002d006e01988cd0066006c2278b2502c2006c2288033168a0b5423e878916921bcc17d87dd168d058600d8449166600ce0198161113500ce0b0801b089e291400d8451089205840198a47149611f437940338036114422481610106291c5258a4d0f1220f416a82fb1486206c0198a4885770bec0878a1882c30afc00d844f0576058450142bb85760afe0b0888a85770afc00d84510892058415d847d0de6281215dc46f090a260a0b0c2bb02c221c215dc1610036113c4be82bb003611240b083d908fa1bcc4bf43d98576006c22481610106171c4bf83d913090aee00d845113060586457801b089e2a9400d84510892177415d85c70106121415f846f07a21784399869b02c10afe15185c70106144415f8aac8a23006c2288aaa82c31bcc28181610f7a2cc2237c6f3165d0f663c68d1c857f178439684cf1a3a1c8c17d83d880372ac400d8a3282c311f423386f3152a144200dc8af0a2a006c2e38a031946281a00dc5dd003620e40b085150106171c2ef87330d360afc3a187bd08de11842f18b4d0ada24c2237c5c70bbe1ccc34d87bd08de151485981ef108e2a92237cb230c3a2cc20b0c46f0a2a20e404189eb0b8e177c399869b0e5a1b0c3de81610bc62c8c5a1878b167505862ee82bf02c11d0e2e38743164d1456237883913d6151404185c70bbe1ccc34d87bd109a2aba237c01b15650f661ec8d8e826f095c907825880370f4400d8083107224e42ee82bf209221a409b93430bc611ba09bc5dd057e457409b8986803720e42ee82bf0106006c4f585bb1b5a44ea1dbc11d0236145200dc9eb0bba20e494c801b01060afc43483b7090e020c41c85dd057e1c14824803508de0dc42f1904522ba1ed42e381371196328c59d43b780360afc38282cd209211bc2f1915d235204041db401b890a04b4382831b266207dc00d4869a092210e1a492a49073171c55680830bbe1cb437c92649037293c52947b596360d7458f4743919e328c59f46bf828633c498193528cb7036441c4075889601d2321c0d90d7d079e0ed81e68647137419145c58be64ca226ec4dd125914be29791a2880305ec20081228a5f007c0b585f300a2014c014413b82f604ea162c55b058914ae2a1865a8a53055432141e78042079a050c02301420184883432580c20c9a189c1471ef505862379048824b2df409888ea8107020c297874326621514092852b062614c440d85c7133e14a408a844f124e4acc0b04313804a0c6c2428313064a006c01c41618a62206c4cf85290b8e113c8d5412581061d0c29785e30a0617740b085450a560494421874b05f614c497b85c5159d1d0e041853113f904963d382bd02491106059874282c314bc0418161131a151443487b509b6178c2988441164d) (q (ReplayFast.packedGroup 6 0x17042c881ef0106458c847872d099e1be4342895f09da47dc05d82fb021e266c2868d29136a26ac37489be87f30bf41fc45e98132311c6dd45918056006a2c7c54b26910f9e29189ae804f0f9c01344af942217a21f6c4a5078a495c04083c1095d04361f6810c8ab306148f8818889a746a44ed4495838a1f1a11cd20d181900ae0418017005608e4582849383e62c4c57d84cf089f440c22888c486b3440c84785c7063d01d660b8075175d08e61ac894d06b208e401581f307a2113c5b98b590f9e0454470444f838e12041be8baf1766133c6c187cf211e1bdc087858f0dba060c9468b8e86fb0bf405d84ed0e5a1c042f0868b0b220aa41be810f012a4cca1acc02b12f508e60158017160900ae00b91630e5a1be401583590f7e124c24a8239089e13468b187330c361cb437c872323e607cc276856305f6043c50c843d23122ba211cc49522c61cb437c82390e5d12568b1872d0df22bdc8ea8af489272c048b187330c361f0211cd1630e6a1af439586cd0e5a1be42e081f3047213b42b1859305f6043c50c916d15d610f44608add065a4ac46614301979e111425a41118b8246cc8b1872d0df202ec2ac872b21021ccc30d85c111d6202c410881f03e608e42288583092615f486884ed0ac6134426982630512125418081110c211efe015894d22c61cb437c87bf110202ec227488183e6360c56647bf8056071c1ac801716021a6457f472f889e1c8e8b1872d0b8202ec8d98acc8ab349945c943598e5e0a9664283730ab20a5491e816280570a94015835911fe458c39686f923aa22044df8451231226d21acc7bf054b00ac39785dd0ab2321415e9071054a43040738358889f07cc6c18ac2805700ac00b88cf089e458c391872c91ff17048d989d0919f00ac8b1872d0df21efc0f98d83228e158a05dc6f901751efe00b91630e66186c3df444f938a2a544e3402b8e5e23fc01588cf0b8222c455c844f022a07cc493402b91fe1cbc4678969005621ba47fc01712e123ee2e38a6c919f150414a8559190a2b8c91e8bbb0c13182430948a99152111422888fa9017304c5b7807517551f1e15e82e48f8347cc57f47bf938e47cc4e247238df207cc2b184ed021e1c8a397c083002e27dc2ee82bd0e5d02ee17e80ba8e5f07cc7e6472385f634a2379c2bd05bd187e62582e284ff084413f82de85070a0c171453780461ca227ac021041d0fee5ac90cb16bd0ede2d883b71d290fbe92b933687c3121400f811d00510f7e04082d7068d0bfe7878f1f0442383a11ac5bb199213ca096cf490101005e0418017046a04b451e8a3f221e2902162ca5d0d32298211ac017058a0bfc2a2823501060f7c1f0831f2166458c30f87330aaa49f21f0c017046a0b141ef80830bca1cb439987350d86186c35e83e123e62a3c53687cb0f8e2a143c5816087c31efc53487c124de2a045458ca302c10f7e5358a9b14be2a3455091e315050b1600d82c505ff005c4ed423589ea16ec24082350e5e13d400d81c7002e020c4f389e50d3227a2162d2a7126908d62a289430bf5005e27a8017046a0b1424286f30d910b1627a801712ae020c162894310150b162e385df0e66186c4fe89fb23e6280211ac4f50036253400bc01712ae261c2a28235010642cc2e38d7b0e66186c153c88b0af9005e4c38545216613d44c385450b76250c98080170896113c4ab8910846b005c4c3854509ea255c2dd82a7046a16ac9808824854f255c00b89870a8a13d415185c7010616ec15388cf21660bfc5d58b8d174a0d7410382c511fd0bfe2258c1317da486460742a7a6020d2c1e74017930e273411a84db099626dc04185c70bbe1ccc34d872d0e1615144ab80170a6e222c116923b1701005e04185c70bbe1cb41518987139a08d4265872309b616ec2a284f5128626dc98083dd07f6005c5b1899f16c1005e1f083df0b8e0a8c04185df0e561a3499a87350d7a1ccc30d872d0d861aec34285dd054e0bfc1f782a903e212e42c1857d096a31a40c99345002d0fee5f5899f17d10a9e1fd82a7057a3f1a4e6c2fb136e13d44c385450b763d2404185c712864c044ab90b3266215b410789cd11162e047f08215203127362e385df0e5a1b0c81983fb2456171c15185df0e561a3499a87350d7a1ccc30d82a71fb23edc045820702c22fa24dbc98712ae020c2e385df0e5a151415189b705f608d426584db0e46020c2e385df0e661a6c52783dd139a2eca527cbff17f200cc5fa49b78a8a020c2e385df0e5a1b0c4db87330d3627349158bf9006642cc5fa49cd8106171c2ef87330d362eac01990b3174926de5ff922b1765261e04189870036280454a89fa930f27f44abc12d254e255c49a801a92af4a9c04189fb054627e44f9921913dd1cbe39784f4929b17743d349438b563f0a49ac559269208be1d6822e8e5f14f42dd93010b5648a227ac72f257e006c27a8c8517764a9c00d8295129913d627a893d0e5e4a9c95f820f0036177449a8295190a2eec5274935928624d24a6c20f0bba293a4a1c9570e5e006c4a180830b8e177c399869b254e0f549528c53190a251c4fc80331299250e22583d5254a314c642894292af0f44397c72f12c213d4397899d0e5e27441518083129215144db83dd218642cc4e6472f930e257c4a8893512ae0d744be872f12b9261e27a8a970106) (ReplayFast.packedGroup 6 0x1044212842d105607a411e4785821601dc0db81571ff216340a88f130f62040409f87851d9e117496547859f0613dc7fa8ffb0326037c01e8101027e1044043806701ae1e147f988310f52465c4d58ff6821701dc0db81571ff2163427b8ffb0326054478987b101be06a40858ecf19e210447fa8101007a26bc7fb87851fe621441bb8c4e935f021467884110352040403380d70f0a3fcc41891971357466c12d86029323382c354482b9fea3f8c5548c65002a20aa4c3c0ff1eb5255e3408f828c87354c6aa85fa8b1b3e443218e588873498c64540eb85e63fda06bc0d701d603c47678e59007a10e42c6925892a3460478948cfa2fe3e0a330c1930322063c7fd8ff11eb610ac628443981e203d405e84388c871ec40a8842b16963c4a2c6c623237203c472c80eb0c863b3a21ccf911cb21ec40a883611e2506662678198877b16ec93b43af8ada413218bc2952692138460e835e86233c3c70782171e350bde2c6827b8b56151418b84f083ef10e428e41e58a8a16ec05181e504be16ac2e284f083cb028c24381e503ee00d40118311161a131c17b8dbf005107de0f280a30a8a16ec1de909f24464c7a0f2c18303ca254426e91a4830707dc2438545030608d20fbc09312a1060e26e81f7030633ac081877a8307121c2dd8545038602cc13d835f052a17ec16e84b70306168c2d583cf0c5a4cdc2f583af0a26233a13dc0a309ba121c2dd8545047e1984069827b263e49da4a8c317161919862dd86610bf525369a483ad26390afe27586a7057d250e0e0904c9283172c2a7927a914f229c48e891b2536248249acccd01762212488c0bb1559158e2b1878c91ff006c55a470789221c1c64a48fb80a21c9c84e47a985d60ddc33792e901311d6e1d587a88b87170c3ad921e8ed300843b448638112218a467c083126523360fd88811a8907e64a081f8910307cc51342cf81060b3a42ec74b067f0cfc5fe485b8b2a35f2417c0832581208620a841d1ef5135626a9258858b21ec43b8887058a21d240fc81f10423a4410e8e5a9043089c10d9006903f409c737821f1fcd202e74684171c451f5680184171eb91f46036808b0736466a3e7c189030a040c9a7479788ca0e0a04dc79701362f4a2b2c43f09220f6c2b2458d8b761632285c523099a142a2ecc3390bb221623e0ccc7049e42723dfd17122b610741d0885b22491e5e04d88cc870705040a1801f017a429a1c0c3810705158e2b187970f32085450584191c2d1e6672684191c291e5e80f8221043640823c9c155200a053c7714663819e198a23bcefd08ee1e4c63f81531c251e4e23b8cd11bf91dfe7ed902b042a403a2b1c56308323d444178e1a8e83107474c4663817a0a7a0e8c1d1019e198a189c36306261d040a481551c36087470b47418e86397c10e8e7086270c4c0a481551c551cbe91e915f04a1198e079829e88174584205458d8a86422a2b1ca0b1f7d14d63ea881b06c618cc113821d028a385a0e7c1cf05c913de7fa83a11ff5137e6868ccf0aaa1fba268c1c1079d124e678917d1ae10c8e0fa812f1b1d07de998803903ee0c8a0fac54509be07d427b412f8b621e5c097444f895a198a21acc6f106d0fbe24790ef21d90f86245871686fb14f42dd83ef0bf50db624884b519ae475a1acc555185106663e881990a690b268a883f8858b1d0464a42bb8122023412a4239894a0ed20e2c0cf01a215da099d0ff19f609c205dc01b00df020c0374075a28a0b82037c06f09c601d415d8133038a0f1405d41c581460a54642835f03ba0f840fe40bb80ea0aec18a806f058a07140e181b700ea121c15d813301761cd435e872d0e16151c586839706a60e9c25b883d06be1384116885d190e07bc631837f1152463421a823919862ba2162c07500de0aec09980a3058a17145cb42c580de0aec03a8133161a0dfc1a783cf172d0aee0378075090e0aec6ca81c302660b14146836c858b121c6ca84e306be13845f9811103ba00e418c88468177458c2f285e10b8e02ea15dc06f00ea04cc67580a3090e0614081854723de4c3c8834183a67a0022099c9fb02661e4c5004133878e01d601581ef00de060c21e807502660b142c685e10e5a158c15d933e858b423c2e085c7089e2a3a099c5dd0efd01d60c18133058a0b2401581ef06b2133c03a4359a3260d62162c183005607bc099806f087a071c249837d058a171c84784cf1585124e0378493211e133c5d787991755124e2e088fa830700ac0f781330306179439686f91b062b0c037849315ea13445874111806e46c203ac11100e9060e271802b00de071c240894103fa07bc18f85e50e5a158c08793330306093c89a8ac10bba01bc01584e3063e071c24082bd265a09248d642c98bba2d4c16444958e6a1af4399861b0e5a1aec6348160888b491c89e8182826701bc2ee84e300560c7c6af82950de612541ec934902664c8a21ac6f91b062c4a18fc1fb005502ee547831f088a20f453c406f810602ec0378963099e171c2718435211d02ee4ea806f92ea458c39787330176151c03783c711fd1e4e8b187330c3647cc4fe472fa2c61cb437c84e3128a360c4a3472388a212e2162c2c514bd18466708ca10ded02ee04180bb12a2171c2c881ef211e133c4c8450d85861e4a05dc083017616440f789630b8e423c26789d48177)))) (q (q (ReplayFast.packedGroup 6 0x3242024c04901d6396209ac3491ff103ae00c86ea8093012404cc34b1fe5012602480d901b6061c72c4049804e01247fc80eb1eb60d3c25880191cb2131c7c880990da503ae0248ff9004e12c400c80d7020249347fd86d91cb2131c7c881930871026633491cd1915017e7c180270962006464586270c9e31ac1e58f908093017c7ad804906ea0ddc92b8ff68093012400c80d702421b6472c405f80be10647fa8019068a04d202fc02700920684356863100be02647fa837506ee03aa0d0c0270962006485e864f08b21b4c7c1816f1f21017e174804909620064430832b10a23fec1d18ff709823ffc7c886d30cce46e404c83751721009e6a98d5500be0e040134121991603644f0402782423b3c00c80271ff20d3c09ac6eb1cb1009e09a805f01ae0bcc21e835121461b6401392c30865009e01382ca8243017c1d3820a80bf009c06b81a102021b640e5805f0241072e09a8ff301ae068436c8e5900863fdc00c81cb1d9e322c06c837713c1072e0d081cb1ff204049268ffb1fee0d0c7fa839b1ffa035c36c8e59026a3fcc00c817902ea3e447c180df08e2307c28085270fd2161c48441cb81ae068436c8135087a0d441d481cb1d9e082e02c8cf70f2a190a0e5c0d703421b6409a8e591fe63fdc00c865a83433d6c7fb81a11ff2072c029805f80be20ca0d0c019069e0d0c72c8ff50416042c4288ecf0d5a1fa441990bd0342462a105c3431fea0d3c72c81351fe6104420e8ffb075607448568f9083a3010c70441cb8396104421e802721460b2a0e5cf5b1fee04d47f9801903960d147fa88510d521ab48dc90bd08b23e0c0e8816f02ea3e44767804901b644520e8c019068a3fd442886ad217a11647c18027230d072e7ad8ff7004e006472c81d103d218848b88459039507a672c801919161fa4419918b1d9d074609a8ff30086006432d8ecf02f205d47c88f830ffa32d209ac01906920d2c19e8ff91cb23fd409a8f5b083212a47fb810b10a23b3c3568ba7217a06860ba81a0826b009c3be4015a2b645c419580150269072e8c38f82833f1c2472c404b81ae1c22013c04b004e3fdc0728ff305d60fac00c841120861e54767804906ee0c1434f867922b618a44288c8b1fea0d1472c40e5803212949698ffa804f009c92b407b98123fea025c4a9004e035c19e8ff51fee0bb47fe84031ff210141f580190106012c1eb83ab075a3fec7ff841519e6072c22a404b9aa6355402585850bf5012e7fe90a30a2e14040418b0a804f3554025807b1fea067c1d480271fe623941f2834502da39648f385a70bda0f940e880e51f2107461578ffb01ff15bc05d809a80f7012c7fc837507d6006403d8f91062a3fcc47282e907ca19ec7fd83bb094e062c0d681b11f063d6c07f8419026a192c329864d0cfa0c0c05d8454834311647c1407b8096355403d819f871a2b9a0cbc419021719b4645407b9ff200647f988e507ca0abc0b3917d1ff63e0c7ad841713122182025c37507d600646aa834f080639647f9804300960d0c7fa807b0cf218a464592591d9e038457e8fe480973fcc1a78e5900963e42072cff906ea0fac0218cb50c46193418282eb06fe3fda025c0df008600641a192591fea188c326807a8033042c7c8804b1cb200643fd8ff902aa0f2c789401980323b3c0258e5901b2019c042810b1f22035c26380e5039a082c0c581a503463fec7f88f5b06860d247fe8ff509ee3fcc20e82e90656465c8cd826f04c2099c7ff8fe50fe6161c03e40e580960d0c1a480e5032e161c3f441979fe63fd47fe80191d9e012c72c803d01b23ffc4c8833481cb0d247f983431fea0ba47fe802502163e4426380191d9e012c72c80d9010a035c6468fe50fe607448aa80e500fa070c7f88f8304ce00240b78fff1e26159c0a3819f084a3d6a072c0251fea0064767804b1cb20364042810b1f2207448aa81c31fe200240cb8fff0a0209bc693404b869e042c7c880e509823fec7fc834b1fe60d147fe8ff510c21aa4326920901663c4c0258fb0830f48247c840e582163e4407292091e2505ce091811f020a101a072cff906963fcc0858f9101ae043c0a483f11eb6068c85590991432039424381731f06061c7fb80930c060e9c42581650dd9061e7fc80191d9e0ddc5a88b5308e2237c7fd90b70bd90396087810b1f223fe40a48f5b2156006488c8186803300641c9810b1f2206840be8642803300640728995106503963f4801984d6042c7c881a102e23e0c04381791e2603f40be80d700a20d2c072834f068a3fcc50c8ff91ffa3fd41f8814900da0ba47ad8019252a3f9430e83d703d20eb42bd8ffe84d7042c7c881a102f23c4c2638ff902aa10b20d0c10b1f22035c1b98e59034207342638ff90ff605541358f1283430dcc72c8067174e3fcc0858f911aaa062c0d081a7034a068c7c18ffb1fe23d6c04381471e262bf431f8fe506ea0e1407082611fee0bac1ce916b0cdd10b61b98e588857119c09144259ff610ac252426b80b243120f4c825214609aa085c0d7021639640f48f5b028a1c24789401986de34ac7d88fe3009e13940eb801883d3042c72c81e91e26054c11ec34f1ff107a60858e5901ae1b62085c1571ff20d0c03b81b702ae3fe42c681511e261ec40858785035e033c7fd81930202037c0a08ff11f0613dc0338d531aaa) (ReplayFast.packedGroup 6 0x64413780611cb2004c06d80e31d9e3f947fe80930d3e456c19a804a812701047fb82eb004e3c4c1f8804d1a460c142728375132a3ec2009c0411fee022c0c8826f00c2396417580271e260fc40268019233648fc62d86450d4646bc332830506ea0ddc767805100921cec7f280131a56329c7f1406180ce037c88b806080bf013c7fc8ffb00823fdc0138f1301ae06cc1d5830f1fc6017c7f9804d07e20bac0498e5900ce037c0308623239a193418283771d9e023413c8fff10c606340c78f831eb6041c4d94093804e3c4c0278ff900be3fcc1f88ffb00823fdc00c80d701263ffc3f382791d9e023c1bb862f012b03f47c14093804e3c4c02f8ff3009a3fec0d980d707560c3c7f181b700823fdc1348093040a023c0468f8303023b3c3a483770df5024e7f28fe304d201047fb85331fe63ff42bd804b066a13f4357405f81d6037c0138f13007e3fec0278ff9196a188c8dc805f012e3b3a02fc6210cee06cc06b83ab061e3f8c020808d04f21d6c1ab825b0465013e7fd834900823fdc1a18ff5073601b4045801901ae3fcc1d5834f1cb23ff406f8c1f0e3a009428086210cc21acc12d80d5036207447ad404180820d0c0278ecf01263e440138f13012a3fcc02680410032017c1ba834f02423962027c04f01263e44020834300bd024e04a8ff30082006406b8d531aaa047c76783a7070a131c1a183d71fea0d3c0368e591ffa024c12d81671ffe4634280833507461f8460f80ad0205059e1c283a70b0a1c3c40b41039cb2465c8cd80e11fca26543f9409380820e9c1a18ff5012a3fcc04980271e26006406b83b10956084c7fd84f71f063d6c20e80fd0206449208fc02700820254789834f1cb23fcc026801902420dd492b4119a24a1074081c6530d6220c204ac3490081013e1c583890c850106020912d1d9d01067fc80271e26025402280411f22036c0c38ffb009e3e0c2548ff307e2040c7ad8119096244fa081c3a7023e3642027c0411f22009c7898ff901fa040c3228695009d01060208e5900323fe48638ff51916189c32e86230c9a18848ad835302ce3fec0138f1309520abc7f9841107e20ba4418832f08aa348c1d185210b8501068638ff51ff2009c789801906963fcc7fe83f103423d6c0208ffb10c21aa46e28dc722323e0a020c4c12156428c50c804083433fd417480271e260fc40368045010a006406b80fb0832067c7fd81a7034220c419780b50a024c9c3f287530c96194c7f1864d0cfa075c691920d08a906863548dc50e75067e50b90bf10c1061e1a981671ff2006406d8193096606ec1a586691fe6465c430804a82cf396406c81671fed05d60138f13034606a44ab8f9082cf009c7898e59007e00640ba92590c42456c2548ff902ce3fca0bacd531aaa0e020b3c86105e63fd2094c5311379049e19e8ff4823f44dc8f0405f80be0d3c72c405f9fea037c08f86210c4e456c32783a70032035c1a48ff3024e0f5c7fe83351ffe161c330805e824f006425884bd0376064c7fd411f81be009c789803f020b006492c4103804e3c4c32f834c80f7006413b805f80923f92027c4a91fe5012e1a28ff48093038c0dc4041810623ba013c05f1fea0104013834503d1009e02f8ff501ae010401383c50c323b3c313864f00963d6c258801907963e446358f83085e012c7ad8027020206a4806804907961322025c0491ff2010401384b10032035c02781031f06012c0f486210c4e45c43278d131ff60f1426086191f2231ac767404f808201ec7c18105009e3964029811e809f3e440278ff300923fe402080270962006403086270c9e31ac11d8ece820b009c08284c11ff5041603d8f8300923fe401384b10032035c20b8d130ca642f433e862708a60fac0cf80410032322c14d8ece80f7059c03d8ffb00923fe420b805f1fea013c7f98041004e12c400c8f91068a396403086270cba114c1f5812280f7013c0248041004e18ec094812280c3010c65a405f809e01247fc8041004e12c400c805f07d611f4203810500c23d6c20c93610daa45c43df8459119e3fea030c02700be11f40278049080e04143c483eb1fe60ba47fc801922fa3e4433d807a80bf017c1e2802680bf035c02086191d9e0ca40248ff9004e12c400c805f1eb6106403084f709823e4409390df1f05049e65c8c6a80bf01247fc804f1fe6010400c81d31cb2322c310915b10c23fec414805e80c301040248ff9009e3fcc01384b10032106441886ad217a197422c84571f0616440819156809f01241a58e5900822e9c767833d1fea01847fc80191916188431391710c9e197402783eb024e04040818f5b1f06106422c404f80923fe40208027096200649b084531eb6104420a810122fa3fec8bf8f8318d63e42024c027085601060208ff300923b3c0bc8f9102ea3e0c0c68027096200640278e590086037c934404f868a009c7fa83c500823fcc174834f1ff201b40248ecf02f23e440ba8f83031a021c02c802701ae354c6aa80a9030e1c9c1248d2b213a3ec47f18ffb009e075c43086a90c0e1b644c34187896200646a98d551fca038c0dd8669232e21847fd87c1184501060248ecf02f23e440ba8f83031a009c19e804101d70d2c72c40418962006406f81bb0cd2193c8e680eb00823ec2075c713071e354c6aa86fd048a1f047f28fe309ee)) (q (ReplayFast.packedGroup 6 0x22e208ccaab0bba22e451c8af91e4e1cb434289f50a8a042c579896f0306005c0f791f7022a2134564410b95f22aac037810b15e22bdc08388b882172be451c820713ea33a414a872b0a1a1bca083ca3909f6041c4cc8af8820f43a4082ca39040e17449848ad702620ad43479239095e2b22081c0fb15ee28e4579820703e6337457d40fd856a1a3437b40fb917228e457984af15e2465456b8131040e148c55589f52692263496b8f6281d701bc55540e58c6e14f419f90f081930454064903281c3457c13f40dfa6021c9c90a40d78a9e1c1a063d06f2575031648688f7257a2482061c3e1142502d63b5928705c502c610c8dee815f3b2c76882171bed02b613d8818813f0314063857681331f5410b880a812b1404687408d83ba0232049c8811a65023e0f98890811b08dc68f918e80ff153c0cc407ba606042489940719b6645ca036d27f0642030c1db4067910a310a030c0830dd1017e103800e80b711ac11840519e1a3c6410b8e0c809f0f74038404d95422a642a68a9e8097027c12a404993ae2722020c7cf234201fc3a6403f96f223dc2268bc0804f009c01f8e9f04423f8201fc2270446394a013d02f1cee08947e2401987aa429a00acf3b20ca3dfc829906b1f5a3b6c8348149033a12cc0274013817e09dc250400f801e01240098e59001e00347c880191aa635541d48ffd044a3ec400a8623191607a476787e900b61c3c4ca833b19ed00560138f13002a3fe41f88019002639640208ff705d600fc7fe82251f6200347c880d70c9a3714182837506ee3b3c9218171012a1cea00ac343001d004e1a2800f801a3e440208ff7004e3c4c00c8ff50736003c009801506963fcc1a78ff910621aa46e282850e75005672c80271e2600fc00a801300823fdc7fa82ed00da00347c8808b0032354c6aa810b10a202c476786b102e218a47c1904f01fa03843038fe503e21c3c7d8805b0e4d0056007800d1f2200542608ffb00823fdc00c91191f0611c443c4015801a3e4400781a301ae0732009c411001a3e4400984c701c9004e7fa8ff9082a3fec20880e5001a13047c8400f9fea3d6c009800f083208f2007c00f1eb601047fb8ff510a2009c78980fb00823fdc176839b0032035c35486ad1b5242f41b2912508b22b847fd8f831fe2023c13c8c5d06ad004e7ad8ff500823fdc0138f130032396401f8013002a2142009cf5b1fea104420e84191ff63fe40068f91097e42c2007c0271e263d6c07d80411fee3fd41cd800d1f2200641ba800f1fe60ddc76780131cb204647fd81a70982012c20892068097013441880158d5a1ac485e86290ffe4c9a009c0271e2603ec0208ff7073600347c8801900a231cc1a78f831ff2065420c873b002a1902007cf5b1fea003c76780eb00823fdc00c8349032e3fe2007cf5b00823fdc7fa839b001a3e440138f130032354c6aa8ba702e23e0c0ca800f1fca0d2c72c803f01c204d420c9259002a1882007cba700ba1c9c387400d801e064c0208ff7004e3c4c00c800d1fe60134009804b069e0d0c72c8ff501be49648e687d0809f0ddc3fc404b9ff201047fb808b001a3fcc007839d0326004c0308e59004e3c4c1f882eb00320d1433d8ff48027003c02780131cb20d141a78ff5082a3fe2009c0af04b6009c789800d1fe601340208ff7001e0e7400c801324b218840338ff5183e1efc7ad804b00be3ff47f2802500121402033c0271e26035c1a183a91ff23ff450b80251eb6035402fc0411fee06a47988174809f02bc0278e59004e3c4c0068ff3009a01047fb800f073a006492c86210c4e456c32e88311fea0d0c7fc84b319f1013e0208ff7001a3fcc175800f004e3c4c00c8345069e3fd46928ff88097035c130825d04c63fc47f18fff01220f32009d0bd0c4e02bc0138f13001a3fcc0268104801b004c7c1808f009606a407580411fee003c1ce8193004e3c4c00c80d700ce00fc06f92590c42189c8ad869d001a193c12d81bb01aa0eb41d48fff1fea0bb4428935f091a157c1b4404b801e009c78980191eb60d2c72c803f01be496431087bf024d004e00780411fee009c78984710d0203aa007c0411fee003c1cd8ff50026012619e8ff280273fec02780411fee003c1cf8fff1ff2009c78980131cb200fc65a86270c9e188c32680b50732035c1f882eb060a0ddc1aa8ecf0d0202347c181ad00f60352009c0411fee003c1cd804a801f004c7ff805f1fe206440278ff91ff601047fb808b004e3c4c06b800f1cb200fc06f8cb50132188c130826723723f943a98103035a3b3c7c182410a521c4c7f9400f80263ffc02f8ff1009e3fe47fd80411fee009c78980d7012602b4024826104ce3f943a9800f035a3ec47c180fd06963ff47f984e505d61a5469186790c8d024e7fd83b9009e3fe40db80271e2600646a98d5501b6038c7678fe5011a014400485870e4e06b47fe8721069623ec7d884f91fe634dc272827107e2239a024c05f1fe2013c7fc819100823fdc045923f23721acc33281031d9e466c351801900923f941a58ffd01263fca081c02712a1026603380988027017c7f8826f0322013c7fc80411fee022c0138f1300263964033803f01be026688b8cb48027026402f8ff104de06440278ff900823fdc04580611cb2004c056c06d0095004e0208ff70116013c7fc805f1fe2) (q (ReplayFast.packedGroup 6 0x29d45e88bdd0a4607cc0858ce0815316e487085a304be43a401f84fb21462b0498690b701520b7416b915f051a03ec09a8a75065a23f45bf8bc7040e113480741358a4e155409a88f514e2081c7cb8e6302ae404209ac4fb1a6e2d041d48f8f1f5a12cc7f540fb97c629e44808b831796149c103844d202102a687085a3261a16e485b87831582097c2d290e9007e13ec05a82bb015230640c3804701721bd409d82e30c660b0c09a816717c62f2c29380fa82cf05d453a8bbd16fe059c5e341758a4e195c07d8a70826b23f44508657120102e608882310e5102a62d2817702fe05f499d84770dea23f447b890125a6366a01fc4fb21c243a42d280b90bf24a0c1ea803f052a359c4c693490a9602a40b181ef026a05dc0bf817d26760c4c17186f511ee240416185230c2104d614a84fb0bf24a0c0548163026a362207dc0fb0966312474e40a986e61cc412c403f89f643841ea80b9090242dc2fc9283090a169487480a907061cc4016870924520d140ba8f8f0b0e1dfc01f852303e63f7a0bac09b0a4607cc0d18fdd1e1e3d5c0cf8fd2815302e424285f921c2168c29f90e909f606c414c81751a9614dc054417589f602e42fc84850362428c16e90e921c24a0c24085a5038a48a424d888f046e1cf40ba81f3007d08de9818d06838b438485b84fb2506169487481fb18b23414278814110be11dc19e81c525a63e3a0d8d28321d202d40b18c591a0a0c4c0d840b9a1c2168c8748d9302d2238c0fd80b90b12161411b80271446156c50f423786e6429c384801f005105d60ba87631cbe081c163423384b2015463a422f97e63412110c2fd259a0fe210dc3e30395084e0f9820719b9082e1b980550e7106e63648213041606e421e847d220220620dcc1b9089227c2105c01b010602ec10582d50436071c43e8449134d086e1e88699123a11245e8420b842622a405d820b0436112441a8183143d086e3b881831129084e3d592fb0bba0b2c1e8928b0611082e5e784491235081624689b883f349d406384730d5507c60f88fc91ce107c663b874283af07a43c981d7029234c20f4c3f7103a088410d8f0083cf3bc46fd821b1de5075e3c98fc883a706dc78b814502a23d7c72f9119157507461f288588397111c6e741bb8bf249aa0d6d1c9181906ae26e81108343443485340c3915e21bc44480c301ca23140d088bf035a06ac4608317116106b644481b91176030c07288c5034201fc0d641b9818603940dd81b9118223140d688be837721bc0f28888836306ec87088990bae22d431b88bd018603940d08207039622ec29e9283202210fc0d841cb8376438444c85d7116a18dc45e807307c622da061c8af037611b40dd88c5034216e444c85cd21c2168c2ea886f117a120444490d511821554061886e834306ec0d081cb095e22ea0e5c1bb034218f429188bc834322fc0eb88c11166074c0e888bb0376079c07281e905f6072c21e90e10b4606820e5d0cb0d8242040e541e983a222ec0d085f12655079e0eb88c11166074c0e888bb0a4e22f48f388b103ce0bec3a585451111079e45f837906ba22da0ebc1d1117606e645f83c711620f4407281b91189074e45a90e9037507460e8852d118107460dd88b30a4643a445e88b503764bb407281d10c6e10f425a86ef0d860f1c90d88b083a3124446241cb918a250445b41bb9186020c46188c5037623041e880e5035222fa0ddc1bb0e66186c46291f3117d06ee46291631185068643781a1111106e645b81a91186123c1ae9123117a18dc878843d05f611d40d8c4af116506b60d688b0835706ac46081ad8d6a22da0d5c1a9118643a40d588bb0352230c45a8491095e22cc21f92c50dbe19c445b41ab8352230c2588889116e123c1ae8715224622cc45e8c35259e12946ef41a99112020c8b1872b210206a445788b718da4d220d4c08322c61ccc30d91f31212020c24791630e56420494988c082e705cc20741a78d26142a0d1c4e303e607ec7eb41a1890220620ccc5a51a59006602a8018832f13c42d292f0832b0d74063418d86ba1b5a0c3d15d0e5d060e18d832282d731ec4bf40ad82d617cc89a81f90492480c0d5922503fa02b4983417580ee21a2060c08504d902e605c80c082e3116c37384630579059e386878a826b08fc117858a824f049c9a483ad2662359c2a2870502ce05c48008135103105c6093894c82cf4d241d693310c3a151483c82bd0b561e0c98e8135803e0a546388aa30ed9049e30e854521e20af419e8bfc82430af430e411f85b2312c71d8e5f02a6053470092471c2d046616186f2809f1b0c36f804e8217336c01941079ece39d40a38f1e81f71f7476c40eba1d22f0a072ca3901ca2bdc07d80eb15e2046457c84af21d22b2445c8ad7020e174c1ed813124722bcc4fa86cf0a8a108c1948bfc81f703ec57880eb91722bd40728af7147207cc8ea80eb0e022b2434591f881f7040c57c84af01f5040e072811915ed03ae0758af90c7a040a082c52d03e613b46c582a881f72b2445c90e908862b5a072c0fb01ca2be40758af1020a4d0c564410581f6039457c80eb15e243c417d8afb09b6479c1f5903f15ae0aac0f392a281cb03ec87480e50c7a2b5c57a8af111722b241e381f3022a0f6c1648abc81f72bcc08590e901f62b5c56483db1472042c0398af1020a) (ReplayFast.packedGroup 6 0x2cc05c40eb830e00542b1807701ba07cc66680eb0262256a075cee5042a3b8a06eca35038a1fbc6668207017d01e60e38015082200fc0fd8787128a01e205ecf351ef205147d34079877e28d201fc76b26721322002c3c5007e001405e81fa800b18dc01f8079000a037408480eb078e428c8af82d7002a2514208890b028605347858fcf1f6a3d5415681c481d700fc03c800501ba0054075814d826621aa084c543198903ae40783bf1e3a088c79b4091999a333c6868d9b0fdd00fe002854701d600fc0488079002a104485190e1035616942ea8d2d0e522fcc1ca8319028231d416e81ba81230054208837301660dbc119809121c100fe2a38079000a037400a90a3029a0dcc12b8259190a48f416e80ef005a324c0a790e10baa10442528383068a055c9698815021200fa0abcf8f0fde42ba0a7d0e10baa05da0a6c54700f2001406e801508221294662801521c217540a68ccd0212148c3f7414d8baa0054208814d03d207cc8af809b00a1053600a84111e1a3c2c96981338886111c5644109882233340e2914703e6174c15184cf1b061bdc403861681d7151c6694079800a428c243871f00f233ac05182dd00522fcc27040798186037438f8015000a121c20886bf00f203ac0fd81151592111c7aa813113b903ae0f9873f011d01e60fd841120163c2c7708417094a3c32002c0dd2146048c8f785b9021201e400a800513ea111c06140798b72097c05184e1108e0b742e2400581ba048c24381330e3e03ac0028079201504ce091837324121f3a002c5b90212048c24380eb0f0601e429f8549000904260918d0518b22fcc13d825e81bb458487f40059fa2428c00a841126063d5472780431c123e2c16c82dd02f205bc7e7878d1f823b247c0923d000a3eea055c1d31f2501668b086b8803f093c38740158c6e0374851801521d202ac00f8955040e04245f9814122ba1b9402c813308ee052416e81d682670054874887680b3037400a90e90156007c0f78955040e04245f9814103f6457437291f71c023c5c7718687029e1a6c47b80590b1e0f9a084c1ef00ee255410380bf134d03768748174803f0054874801f135102fe2918672803f0054874801f015625544d38523127e004464289ac815743842d280ab21d23f0c09940ab802a43a449f90e10b46005425780ab103202fc1e88488817f43a400a88772146457400a84af024643a405f82dd0ed602cc18940bfa1c216942a284f1061a12bc055915d002a048c874809108ee050c06780d102da15d417880bf12aa11fc3f784df0a4e081c80c40bf82ae2b642b9820714e502462a285a50706283c1b7809105c61bd462e933a815702ac05ec19921c102ae874801501561b940fd8bf30a8e050405e83c700b211dc02a9183141d02f685190e901562fcc0a081fb002a1b9413881ef003e02fc1ba82dd01660f1c1e283c92182144410490ad0e9a000c0f381f101ba0d9c70640aba1d202ac87480bd003e0054642854700b209641b583c504e226944aa8993135a4b844d340bda1d2005405e81090fb225544d489a7100e01ca05ed0a3003e05342a3825905ba43a46428059017e02f46308c4c829b43a4099c015127d02fe0c380ab878e053450e401f802a0dcc055801f0c6a083c8ae821122be008405f81b08157438467f85a51a5a02ac2a2876e803f0dcc00a801f0dca2fcc8c5923721d205041e3831300b323e447b8523046d007e1b990e9002a08ac00f80bd04e2016409940bda1d20054851812310ee029623b82dd02fd007e94381410286007c01a80bd01a2029498f839100f108ae1b98015045601743a781628457428c1b990e9002a08ac16e8162845719441158728846f228447c88f7002223f2115c035028211dc43b406b80d64d8a114c1570185084e103894e82af380478b81571ded0376001849906ea01e463a803b03e238047018df9040e03742f441f1852e07c43a1814f107107a60f48635041e08440c3830700422102104c7ef038a3434666820719ba333a0ebc1550e850716436811512a506ee23b886e8363029418380a6833f0a5449b41499cbe054c0a48e3b0ed6385a0bac015135103ae2d190e0802b05d431b801521d223e45ed819f16f604541e880eb089a0fbc5dc41a383e60bf415486870d121a5c15f419f82ea43842d18637002a43a461a8a1c82ff075c3c64175a49e05d400a90e10b4617545ed8bd711f205fc5e6852d03e62f5487c8bda82ff12bc4018b7b17862ee409ac115026905d600a90e10baa28720b3cc4b1409005600a90e913e1053651089df1436149c008410b8c3e058a07dd1ef0e520c9498789e309e502a60fd8c590412341201fcf371dde053477f4015807e13ec85185b901520dcc0c390e9070643842d385a30b4a097c654933325d603ec0b3817505ba03bc1b78189030200b48538fc3094a06ec011837102ee042c2938555002905de1d6857082eb13ec1b9818705c602cc7e1810b0ada149c2aa90191fc20854817416785b20b5c0c4818118ba362209ac44d07dd004610382a30ba213340f98d7d0dee1c0434686930cea1a2c15882b50a12142c114822b23ee066c13785570512051c00840a9807e13ec87480a90bf2151435f856d026a2f8c53c8bd317c213346be8cdb0f7904d608585270aaa3dfc74f9069029e228410988f68217))))) (q (q (q (ReplayFast.packedGroup 6 0x14403c8f4b102a1a42028c90d1226245c13e890e806b00c40008005006a011e4258210806b00542088005000200c402889a300c6438401f8163006a02a48828d6d18b20d8c394814106b607540ee833d109634fc66390d3103e2d0402e8079008e02641b88117022640246908cf51915018e00080e480a343842d285a3006200fc0008005002a10442a28fc326621e0c278915d00aa014419e884b1a7e2d040318079114a244c48b890f040e15540484079887e23a447884911f1d018e031809900f2208483340998e82389a03cc21f10121922031d05b2006087c746405d91da23a4478888b0a4e12448354059892223c202ac0310002001400a8411028602d40688d3680a30054000803f026600c420880cb024605ec25287dd008a192474c4045865a149c1b34035807e0054208915d18b2050468280ca8063030c8518015000200fc018853d198a43842088045006a168c94180cb024602a46c9817b052a31c43ee8755043a089c08f40458266030a01ac141131a3162018c03f000a005420890a3006a0ccc0a0930f0172016401b803105de083c0b180cb05ba0a4414a808f09361c4c0288a35015e011402a4059a146001401f8035002a104405c8333261e05041938021003a00ec02e820f190a058c06582dd0522023c24d8051067a01563e4818b23a21e6201ac015082200d401f872906a247bc04c80cb0185014628d8e4f043e3ed201ac141006a1ca201fc05100b200fa028c03f090a0ff497587bb00a200b41b581a12521014600a8411000a000401f805121c2175425783fd25d6043c2df830b067a01540b1810b040248f40e1863f04a2481c80589db08220a8c8fb86830d1a0ad409892d31fb610647ea4055807e12141fe87bb21c205a42d285a90b4601440008005214616e416e80b101ee260438183d7252e10a412181ec80a300fc242805122c2101c2778cd280a300fc02c8111000a018c31b81fd03b607740ea803f090a16e40fd81ef002a104435f800121c20ff42d185bf02d24bac61a873704960d2c0238d3f0ada043c17d841106e2014402a83b5203a3a747f7871080ab104419683671042026c08284e9054615540264051902a398201fc03f00a20dcc02a836f095e31d4372817307fa1022028c03f00a243842d18079095e005487085d522ba10445f981410182032e851847705ba0c4a03cc6e5080a13bc3c14051802a10442278050807f005401f840b095a32a420880518c6e1ca201fc001214600fc00a834b00f20b740588637095e014443781770ec9030643e887910fe1ddc436405188224c0c060805110dd030620889b109220812028c4110d220144223815512b20522058c63722bd01e603c800121c2175449740998c6e03aa03cc34b02c500fe00a841100021292013c12301b9000e06582191e2e10543ea4001800217e40138cc5002a1044001838300ee11f4240812325da0d140bf402780060f4c3984003800212ec058803f000211f424085f925da12c485183d107820f4c00182d71896058a001c123000a005420882e322be428403c816d0936009c01a802309be05040538a4700a211dc00185fd04de06441d28779018101e617190a122be048c00280150822009c03c8cc506a2137c04c83330281026651a8099083a105477540b1898a000201fc001098a00fa048c527203100fe00a8005000212ec01f82e3082211f424085f925da0f441e090a101724bb48ae841121c216943b7807912e602443e28cce8123048c109822880f3048c7c787ef1c1a3e7478c403f800211f42408123002a104494381ba800301e42648015082203ec00081fb07da1e0c12582e3036628b2000c18701f60534084807907a6005420884c907da0f44851803f25da00142dc90e10e52169c0488409063a059c2b1800105ae037c30c400189360004057c0af016237b410f8ec48163089405840918992122c2378015082200fc0028327064a008402e84772666083c04885632142055c013418781f604241e98015082200fc976807706e61e943988787266605fe06e817783e625c207dc3d301f605d61a5816f8e62324a07dc015082201e426483ed029a4bb42dc87290f1e001403c83d3002a104426483ed1032053497687291a9643842d284af007e05bc07d812282df11dc999886a804f15848af8026829b04241e98023214e05341868350829b01e41e98023214e4bb401b820f02121324245801508220fb423783d1007e16e408885630bf61c9c0a6830b23de428423b93330ac202440abc4df146a053e10c9346829b008c1e990a702120d42048c015029a024451a414d83e6229a084c079002a104426483ed08de0f44851803f25da12c42dc814d01d60d1419e803500460bd46c78dbf08ee0424088816309360b5c2fd90a10e4e158499984df0006291c18880db032206fc33491cd09aa380410c8dfe821301e400a8411067a053426483ed10324414649407980f2071c87085a3103224da03cc10900f2030a0a6d2ed002a10440a64109838e428c16e92ed0f4a1da4372820f02c501e600a8411007e4bb403c80eb021205361e0816c8213428c011811121520292075c21101a636ba03cc1c9038e428c16e8015082200fc976800500f20dcc92180a709ea158a03cc78725da428c03c81c705ba0054208803f01d6005420892ed000a) (ReplayFast.packedGroup 6 0x2c7424892c50dbe43a458e83c716363d9458f408b963a0a8c58f81f9099e2c92044c48d0395021e4fc820713b502164ca80e91a9613e203ecb8b0a9e2e3203cc5b5054236d42064075878a0c7a018c0310fc901ae018816080cf00c430740638062181202dc031247d014e018919a80a300c4145401d803a369a024c2fd03e6068c2ca859709d647b41fc403d8a8a09ec096402d88d20002011d1512435007e998853d03d630ac147858a803b03b4658400388820dcc00682e50526007c01690a7004200740118053007a17e42a381890056000c44280671e0a3c8c0f9837116d60ddc7924003869e000a01ec37305ca0a4c8538053005a007c006861d04ae0d3c061803d00b604540288271143200ac024405b9f4a054c82440518252270a01ecf2b1e0a086491e800e803f0a4c1b7802d1bc1003630e85eb1b6200042d2800d003e0b948af8293001e00f43cb836f214e3f0c029821900a23e247a981451e0900f6018861d1b6217ac2eb800d003e0b941498a9122be003c0008833043e01f41248e3f1be638742b68265031e036c7428343069239ec2b38e78803f36c401d80e10fd2003401d8db10c3a15b4070800f003e13fc10f8e84803f36c42f585d70076003454880e1001e007c54c8bdb1252087c830401f8bd60004006803b007a092c2d185b90bf6130c85b85d7152216946d8861d0ada0b6c070801f004a016c37a84010276323c99d405b800211ac26185b90222100479087ef04be20541b8805b1f56182c76a889c807b36c40708832803f0dcc6d880e1106609243f4400d8002003401e80e7003e018c0d284c70399018e01e8db10076038416f82491065007e01e803b1b62038400685eb0b4616e400f8832807b00c46d8803b01c2003c0318e83001a17ac2eb8a911ee6000430e8ed7007a03643f4828d05b640e405b819b0bde01d40e180970afe18ac1cc806a80eb43042ba8343012900ee1a78000801b17ac2eb8a911ee60b947d28293031e00341b990a71dae00ec0298f2b028a315a006cdb105ca457c7d2800d0bd6175c548861d00c6226c10388ad115615541d7406380c636c407085eb0bae1874548807511360b6c8d48a3a80eb24a449289230a9e0eba031cdb101c21fa202fc05f14ed01768bd820701f9015e1d58a4a80ab028c99940478a464882018c031008e015401885c10b8e1f2a02ac5e1010600c2023c0470e5a1b7c043808b0fda1fdc1e880e508f21f5a023c0470e5a015c018806f10aa015439680570e5a1aec045808506f61e440f2880c80af1c2c04580890a7214ec2c986df010e022c23d884880ab1cb43ce870b0112022c29c87a0808f006c018c0310f9900fe08a8ac8806300c43f8803588da0002018c0310fe21f5c3ab80350002022c23584651026031c3d640358116021c62f86e10d8a1e2c3ab4031909e20ec4298001087a1edc018882d08be2b2464187668063000421e8087092e49c43b340278fb6009c8ca8035007e01bc4bc4027804e30d48ca8035007e01bc018831b126615b415e8942807f00d48ca812100620c6c22e83e5007e4bac4b8403f8ada00d48ca80310636009c41e85bd080a00fc15e81c1209a24cc49d802a808b492412c403f907a00fc8ca8035008a1bcc1ec82d9104d011601a91950f8d00fe018831b12e205c401ad19511fd00c68b6803108ba493c01a9043057a0b9407a81ce806b45b43c4845d107a00d49278295057a00fc8608d36807f290c03a4035a2da00c66a7801b1315009e22e883d0be6410c9398081059a493c1ec85a307ca16bc2d587f5220217640e8931d06824d242684019822204da00ac1c305c500166588cb30bf5000e20780570ee9000631b801921460054000803f006a04cc20880310706001402a82dd01de36f41b58175000602ac25280bd008a0d9c023820709222192001c031214601540778015000200d401f813302ea0b5c3c0836b1b7a0dbc16e801908220e0c03b800500ba02f41a28a430012009c0018d0d199a333c3f7851f1fd501762088d3e80ab005400280010032104469f803100aa429c010820f002a000401a803f02661cc400c841107061dfc2088345008a200202ac0f100610066018801900aa0f548538021041e0054000803f006a04cc208834500ba148c252809b20b101768518031214e00841078015000200fc01a81330032017420883830e1212941b380bd05ba1dfa00cc0310a7a006202ac015000200fc01a8133082200c41c1805502623dea00cc01919890156018805500bb082c0fd4055802a000401f8035026600c41b98c85058e3f7201ac03106e601dc01f803507aa1c24016873102ea321404788911126148c05f8fdd1fa63c3c10382d0806b00c401a834b01e205ba01ac03500a3014429185271239014648c852d124900d601f8001000a00540238035123223a446c81f305fa10fc7ee9051022208c201ac035123a0144473403583e6173c2088507006a488415182070ec21d7447686f70dfe1be434986bd0e323364285841302c1014621f836d1241011e56483db008e300c5b2890f03e6045411040478b9e00d44868a8722e60a8c0988207130900d62e783db082207cc91086ff0d4e45cc28382a319b100c6018803f0002001400a8411214600d402380b902c6268c02a828d1a7e34dc5a083a906a20bec199930f014a)) (q (ReplayFast.packedGroup 6 0xdc2a381fb1f9601544404037862a20f403d82bd1ee240ec01b811d09060f248538e81008638247d18179220d006618a806f090601c41cb852b023a046c01c801900c101c62a3807080df028c03780718a860182037c83d094a2b04037856f017601b404d406f86e61892030c9ff00ab02ec4fb404181ca01844b54025822a143c493401d800617ea009c0030902071c2a3805504be028c3bd80a1226a07f409b4011803a43a400e801115de12bc012800108da2b5400e8001087a0104009870701c9004e00e801f00262fb42a78bea80270074000843d09222f24248801d003e138c03780710aaa004c5c692f521ad01c653f90eb171101be2a585cb003a007c8e98329083e01f2020c01d003e240c479890901ae241a012c01d002212bc5778b2d008e009459b80410aca2322020c01d003e2cfc577854f1679009600e801112da492c2d18803140d004600e801108da428c008801d08da000415b4011803a0044000846b087a2bbc0128a7b14de228c532849121de3722012c01d00220004235843d004a2bbc151804111e62dd408a80490eb22d6c1e38bbc8083010424880e48083173400e8001087a01045648903026201c2020cac7253e030a008caef094a00744b68b2d166e292424888c9088e04c46e58011090a11ac35f8f78804b2bbc00e8b39176e0004236846b120a2f9c5c3929f14f90076576801b15da01bc57289f315da2bbc04191630e66186c00e91f315d100760938aea802729f400f8a82801f1514004c85d0001001e2928b768007025c0014005a33a2b22001c00500060d3c6d380050b3616e42de85a10596104400e934f02020d1421b400387a200142dd859f0b3616e41a28dab012600146d580031b0e4d541118d32800b025c62a8dab0006089c6c340038d4a000c04b80831b55000e00280a900060b740e180948007000c00380970049000e00280a9018603dc009809700060b840d7808e800b16e407b85bb000a2204003800901aa003c0e0809e801f0cdc1d6925a800b16e406180f70bee16ec2de85f5014a001c004829f000a0b746d58d3313862fcc0584005814a0014004c28d0081001605280070b72030c07b80050bee16ec2ce85bd0bea0354004810d17e61cc4682932d027e029c442800e801316ec2dc8d4503820cdc004925a814b03dc2dd81fb0026078c14887c8812714640e0409196322c542a78b10802716ec2cf859b0b72242c94b829d014a004c0e0408f8122332a012c5bb0b7207ec049400f9882052c65240058b7602ac0fd80af252e242c2dc82bd1a66023c012800f18aa09cc0de800501e63422012c0250b3e1b8c95140ab804a167c0558dbd254502ae05a839901a2009419c80ab051a1a9427d84110b720af40618d9f18aa0cc43549165000a342416d8d990172080c89840b9a23204f467380f9108900162fb85f502a2052c0028361199502d60558293051a1a942dc84b7057a030c62a809503860b846848a250296332a04ac5f70b7616e42de85f502460252058cd05022a0012057c5bb000e07ec2dc80971b5634cc0418880815716e447f40a98f86198a053c5bb0b7216f449a8c9e808316e455a4025804a16ec2dc81c10082009404f40a58b7616e4466409f8b7215b44998de2812331540a58d0880830094041856d1bc60a1c0208091186630bc04cc5c1070d02462dd80bb10463082020c5bb0082156c2a680bb185901062dd80bb06b2309a012c0070082009404f879f0f461e6c2ad8de2808316e402080910132059447f409981a60eac36d91308123024407786d9069e010404884110b3616e42d0834508620eac0b282b90039010606880cf012217dc2dd85b90b7a17d404b90c915b60dcc00280411269025e2dc82bc812b24d40024091800e457c007c5b90b7607ec15e8c551a66085c007408b840e3c6a042ca3720da2dfa02ec363028e16cc083404b84ee0a0a00fc53d0096007c1e38085095e01741be8091265a08d202ec05d0786022c025801f0002210c6b68165095e316468281ef0a7a0f1c04283d1038606040ae90e9087a030c4f989ef022a43b436086cb01ca1b7434592311ab647dc53c4091803e24da043c087001d022e29e8097032d012e02580012635012e00f853d069243c427c84f103c208342d28c590b6235b42dd91050b561c6c1a7846b06c627bc08a8888803f049c04a90e9014a030c04c85ab0122206429e801f014e161c12a879500962a8c04585a521c20d3c99884db041a3984784836302a23a72053c09909b6169487085450116049c87483432662083404a80a51f1e2aba052d28f156d02660939359012f0adc1a490a2812b0f440724091824e2592045c7e3024e43a447f405d87a212bc1e38488808b20dc6158021014e0112023c01b16522cac52290e9163a174c023805d25da2c8c04587450bfe125c58f408b81222c9c34d87bd16490176023801b16522cac8748b1d1592124464a87450e8e186c35e805d087a12d202ec091164e18dc8fd8b22808f2cac0488b270a9e2c92008cb2100222c8c9768047002218dc5914047948a2b24232808b118d00465908a4501222c9c151851f0ba2081c00881f3008e336402e86f70836069a048c3d116562b24048848f163d02465928b2b01222c8c89183c70f6902461e88b250122006c594409196562b2431b843d21d2) (q (ReplayFast.packedGroup 6 0x23fc00ec12100850056010801d002a05f42738d88802f005c0154007800e2c0a027c0070121012e0038b14808b001c5854043800e27fa020c007129500f60038978806f001c4c14033800e2b7a015c007169d00960038b188037001c5624019800e2b4200bc0070022005c00c8013182a30ec5fd801b018604d45d6802704362f7a00dc0071539006600389d2802f28c4003c007003600ac04185dd0636006400b81ef004a00cc09380270bb621c439687330d0a186c01b804513aa273c02789d8806f00842428079016e07d41db812f006d00ce01580070032005c012915d0bba0af40434025810600ac0038019002e01049a185030bba006c62c82bd028209d428a84410fd245542694007800e00f4564802b004a00cc2a28083008606e42f2872d0d8601548ef83f28087009401585e3006500f60158007004a00cc02180830096458c395908100a2020c015800700360094019804b22c61cb436f86c30086151409385e323ce1d2c0dc82fb00220cb441f803c8097010c2a280830bc6479c3a581b905f6179439686bb0d860fec96880108087010c2f181b88087020c93785e10e6a1af439686c30bc6010c5648baf14a212d2021c043002100ce4fd80331401010615581db0a0900ce9458a0113fa00ac00381030106009426d853d122a4a9c1e1808d05f2458c39590810022123c82a854b255208e2012c03313f200cc012802b03ca25ca019c025003600ac019812703ca25dc0278974804b001c00d802b004a049c07280410067020c4fd88710e661a6c500803313b5010650a8a2b141a012c5174025810621c439687350d7a1ccc30d801703de040c020844b004a018c02b87df00c1018e51f87eb00c5015e399861b0106464402b8ac280c7020c43887350d7a1ccc30d869b00c2018c0358b0e80c746440198b1680c301ac58440578e66186c2be84950aaa219a02ac3dd0021014602f9292809f4a144cf8962808b020c4bb91f312e9010604182a7159d001e020800714010106003801b002625ea003c0450082001c49c404587a2001c0208949010617745268946808715142f1874b03724ae2020c02b07a2001c2a2801b05ee020c8b1872d00221c2c4bb8975105e153c34c8287086a08b48488966800f00ac0218017000e004c2a283d10e4a060c240804106e602cc3e740418056001c2ee8013058212041a38818800f010c020802b002e020c0228a09009e0a1c90a82c32216019416780070a964634515404f81060262022d28b0081010e021802b03ca020c00d81c70d3227ea021c02b07a207944fe404187a227f201ec92d010900ae02a803d005602ec4e5403d805600f405d89c4807b00ac05d803d2516271a01ec3d1007a1504015801b052a0f1c9a483d5008900f6015803d0106458c3959081002241542a780bb138d00f601580bb137500ae00d802b002601d2015c0bb13ee02ec041802b22c61cd435e803d180a004424780411736009c1804041889612d201ec011010600ac8b1872b2102170400d80bb007a17740208c07105e33541438118808302ec041802b22c61cac840803d20aa153c580402b803600f405d8c29185a013c0098c0b00222a4c793872d0dbe010401580191741010605d8c0b16da010c020404f817628a2020c04117a500f605d8aad017600f400989f6807b015448880bb007a0394008856b23122c12025d1e3002100f60108c348057112c0274021805617c4010825906e600ac2f8802104a648f430440218be200ac04e804b026e00f401092168097004c0518373036a0dcc02b86250b4616b428e804b2416446424c849d028a0d1c96982d7102210ea025c011225a002a01ec5f30be204dc89a8184805700ac1b785f301660b8c1b9855880570d1c0158081007a17cc16e8249015a061201ed2570be60064051902906bd00ae2f982d90ab20b5c885844503ee028c12286130aba04e4890856923fa46fc35b8625005615e492b8051073a1852015c1d90272091c1cc867e8027004c0f284811032049c2a28035005642cc00b81ff007900ae0098d730306120440c81c7265a0dcc124802a8027004c1b987a52665004e00980350ebd00ae8d69215006a071c30991fd00961adc509936708c2247c3064013806a0a3414a80130b4616ac268802b068618342894057a5860f7a015cd731426057c25183ec80270a341498d73038e120400e824d030a004c02b8a12802712040e3801d049a0614008815d2666092c14a8035002610f42308467092600ac0618b0300c601844984063938627ac64c8a0280c307bc01581f31605016e23280008087104404180431526215c5b685c700c2177c39687330e6a1b0c36f861b0d7a15f42c184b50972208c2a885530916064c0718a6700b6018c5d091650cd6127c876834d2111018622889208087010c2a780832106017e2478010808711440d440418022026c7b2403986c6089c111910b1bfd000e001825e806f000c2db402f822a25a200ccc31003100a62e987d2803320f40088019078a01044bc8019878a01b42418315003210341f480290146018200cc037000620f42528019005e0c5403d91e70a861ecc1db8cad02d6176c1e482bd03b61cc40ef83470b6e0ffc3b780390ade2c2c4658f71207a106402f40398bc21cd435e80c301ca3ce43914037907a03fc2528019057a) (ReplayFast.packedGroup 6 0x8600380190d821b34007802b003b016c0108b7e8033006400e403380b62f4200ec007001e00ac53581151aee016c53a4019800e004c008805b0056003c00c8ac9178e00fc6bb4019801e00ac3c58bab032a2dfa009c0070056003c0098b5511ba045400e8d7700310076003800f14be0a8c46e802b16aa0454014801980b62d72009c0070056007c00988d5113a23842e682a311a6235c000843d0022015446d848f099e374a009c9ed000e007c9a4854b0022006400981f3157d0066003802b000210f45648a5516b217342478f848027001c000843d022a43b4365868b23ee29641f78a60801f001c019800b003a00641de800f002600ac01e8ac915722b344f785450022002402d806f019a2b62019c007002600ac01e8ac90002002c00e8019077a295421e801100b629a464b8a62803b004c0158953000e0a8c00e802b001e0064009803d1592263c008805b1a5a264c26581f8803b004c015893d06ea00f4015800b0032122440c400f800e00ac009801d11a6227c00c888d001e004447480cd11d5007600c800b077a004c01588748033004c0158019003a00ec43a401d80660064009802b007a2b2400e803b0086254c151801103f2133c4cd403b802600ac00189ee803b004c0158aca8033001c00c801d00b6004c015803b1705010e00980248077001c29681f321f2004c015805b16f900760038019002600ac02d8b788033001c009802b007a2b24000843d00322e8406b8b9a8033001c2088013005600f45648001087a006444f85d3007612d437786f1003a1be436884211af900ee009802b007a0164564401d8056004c0f9889f0a5a1bbc37c8d8302490066003852d03e600f401580010822004c2bc8019025604c43d7801d069e0d0c42589311fae0b4c20e8fde803b00ac00981310f5e04ac1178007001a00f40008579069e0d0c425881b22ea0b74169805d1a350066003852d03e600f42bc800d000200ac00c822f17e605041a7884b1c56206c8ba82dd00b9006601e85791eae290c0a1401380da001c000843d0076006400e85450086000c00883dd002643b436386c10d961b0c350861b0d161bbc0228009009e12d4246848f009a016c56c404d8a8a15e42938041009a15f2027c5450af2013c5448c0d23ee0d740f78fc3035a4a22027c041256e2a2a022c007000210f487686cb0d161b041ee8545008a2964007804116c9011600383dd0f161b0436586c30d161bbc02d80070d9a1514000843d00120114020880514ad011656c92bb14b5002600480068087001c2a280010086016c42e895d15b20a8c0149172808700ac09193310af213ec293820f0116257c2a6856d1e750076003803b00860064000843d00aa499c00380130d861bbc36090810d8e186c34b8001087a0074027804500b600a45e084b9036e2f3c5e985cd0a9e01c2014c0070d961a2c15486590d821a34000843d005101160038001087a0112027c0070026000421e82a3008b2a1c25a805f1525010e0038001087a006402a92670d8e1a5c02182a3003a256a021c007000210f400c805524ce1b2c34586590d821a34154805b0086001c000843d0eb2256c014c13102b600a2021c007000210f43ac89a68033001c000843d007a006402183f50b2e0f6c3ac805b11ed010e0038001087a1b1c36186970dde007402d80c48033001c01d803d000210f42a2801107ba43b436386c10d961b0c30d868b0dde010c42e8007000210f448780190969010e0038001087a149c020875100d62292020d1f724a2322201ec035000d00ee0038035000e016c44480e5000e000421e89f122e61b0436586c30d1a196434586ef00764af44f4403b800e000421e82a3026200a40ad91f6804b00ac4c9400d800e17ac2eb800d13e2001c006802b13de001c00680c3004a276a010d2bb0021000e0108002806f001c000843d24560042019c05b000d00be03b82ff00720894781402d8622053c0284017802e00ac017802d1a1900be015802f001614b46668819077d00be015800b002e00bc68680331032451c66691d50df21c648f98cce806700ac1df402f805600b62a083be802f001c3c1800b8056002c0918017005e126200bc03b000d002e2f9802b00160dcc29790a90f9d002e00385f300b6168c2f586bf0022000423684a500560f3c312849d002e00b428e8145093247bc909808123e2002a016c00700b6000423684a50c4a067403482d905ba109c040861304c20d4c8e2863907421074029919706560cc417384fd263e0ecc316402b80ca001a013d2c71225009600385d302620a8c000843d022a48e432a868f02b2319c159401d90b61d6200dcdb1000d005e00b9311122d005e24b8016803324a4247890e802f123c47a400791fe005c00380130079001e0208007005a005e00e80070186009c0728033004a013c0314007807a001c0368018800f00ac2bc88ff0086004c00c80e5004a001c019804f19c9001e021802b0af2009400c8045000e00dc024801b00fe005a022c8ff0026039401585e3008a155429385c900be1c5a03ac4cb26b101c6300907f0b01009e0139195008501be1f1808880db0454061402f805e030a032c46b000100b601687a680971744873402b8056012a018c0690061018e223870680c300ec1a7931a80af07ec188894500a337fc10f8f008057)))) (q (q (ReplayFast.packedGroup 4 0x44686802d002e07bc0094017800e00d4001800f13810056001800f13b1004e001800f12c2001c0158003001e343402d91f70d121a9c66f89ac8023001c01580030246007c14a83bf00ad0016003802b006a016c0018123001e000421e83631a1a001400b801f078e1ee46678ccd0a961c1c01282fd022a21ca005c02b0006003c4ce4009928a000e0038035000e0024001800b0a7e003c4fe4009800e00540618115002601240048011003e27da00ac02b0012030c4f78011800e007c006802b2692018414a82a5045e2fcc140801105b247fc29a4011852a15049a4801518e100260038013001e00ac00c88ed1226002448e81f300b623f4011892a8013006400e86830d121a9c444800f115600ac47685450022002401b83dd124a0bec03a8c88803b001c007801911560a8c3b98913005623b400988970a8a004400483dd124a174400e86c1006e0bec02d9359004e24ac265818c803b174410383dd0a8a0a8c36e868d0082322402582b50226045c26b84d90336019c018916f1a0248c200cc00f147e0064365868b0d82004c007802b05460074564803f034600a4603401d800e0064365868b0d821b34007802b00420074014c00f022a47dc0f789fd0a8a25f400883dd00822c22010c00700320a8c009800f004204540d180290065) (ReplayFast.packedGroup 3 0x7c00782a3000a00ac01a805b0006000400685e7087a032443d887710fa221c16283db0ba612442a5859900e63df42658ddd10fd002600381ef003e0a94004400f8006253a005c003001e005c0058019002a004c94f88828033001c02d8003001e26b2002c00700020d3c00240138006003c4b040118056000c4d040058056000c002801112d2001c01a80e50006004c08a886e8027001c0098003000210f466f80190d960b8c0618659036e0564098894e803300ac0018123221600bc17f80391c05004e003805b000625aa008c003001e25dc001819e800b00ac00180050022002c14a893c8023000c0158123001e)) (q (ReplayFast.packedGroup 2 0x5e2488000800f00542368006802b428c003401388d6001a000c001154d004600088d0801f0004529400d80022d32005c001146500260008046800b11940034003856e00060158003001a266c003805b0056000c00689930016007c4cb8011006a2b240048005000210f468c86f925890036003800b0012) (q (ReplayFast.packedGroup 1 0x1c00a80050026003407280010012002c6e580c2801b001c0728015000a005c00a8013000a0004004800f00220a8c2e9813124721a3c15a82070019) (ReplayFast.packedGroup 0 0x30036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33158 : (runProg 6 (evenMask 217) (s33158,get4 s33158 0) p33158).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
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
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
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
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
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
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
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
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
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
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h64 h76 h84 h90 h91 h93 h100 h104 h109 h116 h117 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u29 := (R u62 (R u30 (R u26 Z1507 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have good : Claims4 f s33158 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4438 u32 32) u109 109),Z7612,(R u1 Z3 1)⟩,⟨Z917,(R (R (R (R Z5234 u22 22) u29 29) u93 93) u127 127),Z917,Z917⟩,⟨Z2175,(R (R Z5837 u109 109) u127 127),Z2175,Z2175⟩,⟨(R (R Z3233 u61 61) u64 64),Z6735,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4747 u14 14) u76 76) u117 117),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1174 71),(R (R (R Z5484 u91 91) u109 109) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 Z2390 126),Z6056,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3550,(R Z6845 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4875 u76 76) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1731,(R (R Z5574 u29 29) u93 93),Z1731,Z1731⟩,⟨Z2623,Z6300,Z2623,Z2623⟩,⟨Z3783,Z7082,Z3783,Z3783⟩⟩,⟨⟨(R Z699 u94 94),(R (R (R Z4983 u14 14) u32 32) u109 109),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u104 Z1952 104),Z5759,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),Z6484,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩,⟨(R (R (R Z4068 u14 14) u29 29) u93 93),Z7316,(R (R (R Z4068 u14 14) u29 29) u93 93),(R (R (R Z4068 u14 14) u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4575 u117 117),(R Z7691 u28 28),(R u65 Z22 65)⟩,⟨(R u20 Z982 20),(R Z5282 u22 22),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2212,Z5854,Z2212,Z2212⟩,⟨Z3351,Z6756,Z3351,Z3351⟩⟩,⟨⟨Z292,(R (R Z4804 u76 76) u91 91),Z292,Z292⟩,⟨Z1235,(R (R Z5507 u91 91) u127 127),Z1235,Z1235⟩,⟨Z2432,Z6104,Z2432,Z2432⟩,⟨Z3633,Z6884,Z3633,Z3633⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4893 u76 76) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1755,(R Z5611 u32 32),Z1755,Z1755⟩,⟨Z2668,(R Z6342 u116 116),Z2668,Z2668⟩,⟨Z3833,(R Z7128 u28 28),Z3833,Z3833⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5020 u14 14) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u7 Z1995 7),(R Z5778 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2952 121),(R Z6544 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4251 u22 22) u127 127),(R Z7449 u28 28),(R (R Z4251 u22 22) u127 127),(R (R Z4251 u22 22) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4636 u109 109) u117 117),(R Z7753 u28 28),(R u1 Z38 1)⟩,⟨Z1105,(R (R (R (R Z5430 u29 29) u91 91) u93 93) u127 127),Z1105,Z1105⟩,⟨Z2245,Z5958,Z2245,Z2245⟩,⟨Z3412,Z6789,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4823 u29 29) u76 76) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5537 u29 29) u93 93),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u104 Z2489 104),Z6176,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3707,Z6904,Z3707,Z3707⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R (R (R Z4929 u14 14) u22 22) u109 109),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨(R u100 Z1848 100),(R (R (R Z5631 u32 32) u109 109) u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u126 Z2813 126),Z6386,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3882,Z7188,Z3882,Z3882⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5039 u14 14),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5796,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u57 Z3019 57),Z6614,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R Z4355 u91 91) u117 117),Z7518,(R (R Z4355 u91 91) u117 117),(R (R Z4355 u91 91) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4706 u127 127),Z7831,(R u65 Z70 65)⟩,⟨(R u7 Z1137 7),(R (R Z5463 u91 91) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2273 100),Z6016,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3446,Z6815,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4858 u76 76) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R (R Z5558 u29 29) u93 93) u127 127),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u121 Z2547 121),Z6244,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3737,Z7039,Z3737,Z3737⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4963 u14 14) u91 91),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1888,(R Z5727 u109 109),Z1888,Z1888⟩,⟨Z2839,Z6426,Z2839,Z2839⟩,⟨(R Z4011 u76 76),Z7224,(R Z4011 u76 76),(R Z4011 u76 76)⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5214 u22 22) u91 91) u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u57 Z2093 57),(R (R Z5813 u117 117) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6708,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨(R (R Z4403 u29 29) u93 93),(R Z7566 u116 116),(R (R Z4403 u29 29) u93 93),(R (R Z4403 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4462 u32 32),Z7619,(R u1 Z7 1)⟩,⟨Z943,(R (R (R Z5243 u22 22) u32 32) u117 117),Z943,Z943⟩,⟨Z2185,Z5841,Z2185,Z2185⟩,⟨Z3320,Z6741,Z3320,Z3320⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R (R Z4770 u22 22) u29 29) u76 76) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z1201 20),(R Z5489 u91 91),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R Z2396 u109 109),Z6068,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3569,Z6853,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4880 u76 76) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1736 u36 36),(R (R Z5578 u29 29) u93 93),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2635,(R Z6310 u28 28),Z2635,Z2635⟩,⟨Z3789,Z7088,Z3789,Z3789⟩⟩,⟨⟨(R Z704 u94 94),(R (R (R Z4987 u14 14) u32 32) u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1959,(R Z5763 u109 109),Z1959,Z1959⟩,⟨(R u104 Z2920 104),(R Z6496 u28 28),(R u104 Z2920 104),(R u104 Z2920 104)⟩,⟨(R Z4082 u14 14),(R Z7401 u28 28),(R Z4082 u14 14),(R Z4082 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4590 u109 109),Z7719,(R u65 Z26 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z5302 u22 22) u127 127),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z2221,(R (R Z5859 u117 117) u127 127),Z2221,Z2221⟩,⟨Z3359,Z6761,Z3359,Z3359⟩⟩,⟨⟨Z296,(R (R Z4808 u76 76) u91 91),Z296,Z296⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R (R Z5513 u29 29) u32 32) u93 93) u109 109),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6116,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3644,Z6888,Z3644,Z3644⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4897 u76 76) u127 127),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1765,(R Z5615 u32 32),Z1765,Z1765⟩,⟨(R u20 Z2675 20),Z6350,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3854,(R Z7134 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R u71 Z742 71),(R Z5024 u14 14),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5782 u127 127),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2957 121),(R Z6560 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4326 u91 91),(R Z7484 u116 116),(R Z4326 u91 91),(R Z4326 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4647 u109 109) u127 127),(R (R Z7764 u28 28) u116 116),(R u1 Z42 1)⟩,⟨Z1114,(R (R (R Z5435 u32 32) u91 91) u109 109),Z1114,Z1114⟩,⟨Z2252,Z5970,Z2252,Z2252⟩,⟨Z3422,Z6795,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4830 u32 32) u76 76) u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1578 u32 32),(R (R Z5544 u29 29) u93 93),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R Z2503 u128 128),Z6192,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3713,Z6955,Z3713,Z3713⟩⟩,⟨⟨Z550,(R (R Z4934 u14 14) u22 22),Z550,Z550⟩,⟨(R u104 (R u100 Z1855 100) 104),(R (R Z5643 u32 32) u117 117),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R Z2821 u117 117),Z6398,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨(R Z3898 u14 14),Z7198,(R Z3898 u14 14),(R Z3898 u14 14)⟩⟩,⟨⟨Z804,(R Z5045 u14 14),Z804,Z804⟩,⟨(R u104 (R u100 Z2069 100) 104),Z5800,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R u57 Z3029 57),Z6644,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R (R Z4366 u91 91) u127 127),(R Z7525 u28 28),(R (R Z4366 u91 91) u127 127),(R (R Z4366 u91 91) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4730 u127 127),(R Z7851 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5469 u91 91) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2280,Z6028,Z2280,Z2280⟩,⟨Z3471,Z6826,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z363 71),(R Z4863 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u1 Z1663 1),(R (R (R (R Z5562 u29 29) u93 93) u109 109) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6256 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3754,Z7046,Z3754,Z3754⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R (R Z4969 u14 14) u29 29) u93 93),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1897,Z5736,Z1897,Z1897⟩,⟨Z2857,Z6440,Z2857,Z2857⟩,⟨(R Z4025 u76 76),(R Z7248 u28 28),(R Z4025 u76 76),(R Z4025 u76 76)⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5221 u22 22) u91 91) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u121 Z2119 121),(R Z5818 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6714,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,⟨(R (R (R Z4408 u29 29) u93 93) u117 117),Z7584,(R (R (R Z4408 u29 29) u93 93) u117 117),(R (R (R Z4408 u29 29) u93 93) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4554,(R Z7628 u116 116),(R u1 Z14 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5270 u22 22),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z2189,(R Z5846 u127 127),Z2189,Z2189⟩,⟨Z3324,Z6748,Z3324,Z3324⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4778 u22 22) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1217,(R Z5496 u91 91),Z1217,Z1217⟩,⟨Z2407,Z6078,Z2407,Z2407⟩,⟨Z3575,(R Z6867 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u26 Z443 26),(R (R Z4885 u76 76) u117 117),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨Z1744,(R (R (R Z5582 u29 29) u93 93) u117 117),Z1744,Z1744⟩,⟨Z2658,Z6320,Z2658,Z2658⟩,⟨Z3820,Z7096,Z3820,Z3820⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5008 u14 14) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u104 Z1965 104),Z5768,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z2941 57),Z6520,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4107 u14 14) u117 117),(R Z7413 u28 28),(R (R Z4107 u14 14) u117 117),(R (R Z4107 u14 14) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4603,(R Z7734 u28 28),(R u65 Z30 65)⟩,⟨(R Z1046 u22 22),(R (R Z5308 u22 22) u117 117),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2236,(R Z5864 u117 117),Z2236,Z2236⟩,⟨Z3376,Z6768,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4815 u29 29) u76 76) u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1363 u28 28),(R (R (R (R Z5517 u29 29) u32 32) u93 93) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2454,(R Z6130 u28 28),Z2454,Z2454⟩,⟨Z3651,Z6892,Z3651,Z3651⟩⟩,⟨⟨Z503,(R (R Z4902 u76 76) u127 127),Z503,Z503⟩,⟨(R Z1790 u36 36),(R Z5620 u32 32),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u20 Z2684 20),Z6360,(R u20 Z2684 20),(R u20 Z2684 20)⟩,⟨Z3861,Z7155,Z3861,Z3861⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5029 u14 14) u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u71 Z2018 71),Z5786,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),Z6572,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4334 u91 91),(R Z7491 u28 28),(R Z4334 u91 91),(R Z4334 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4670 u127 127),(R Z7813 u116 116),(R u65 Z62 65)⟩,⟨(R Z1123 u94 94),(R (R (R Z5439 u32 32) u91 91) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2261,Z5984,Z2261,Z2261⟩,⟨Z3428,(R Z6804 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4837 u32 32) u76 76) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5549 u29 29) u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u57 Z2515 57),Z6208,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3719,(R Z6969 u116 116),Z3719,Z3719⟩⟩,⟨⟨Z557,(R (R Z4955 u14 14) u91 91),Z557,Z557⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z5709 u109 109),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2828,Z6408,Z2828,Z2828⟩,⟨(R (R Z3989 u76 76) u91 91),Z7204,(R (R Z3989 u76 76) u91 91),(R (R Z3989 u76 76) u91 91)⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z5051 u14 14) u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5804,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u57 Z3033 57),Z6660,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R Z4384 u29 29) u93 93),Z7542,(R (R Z4384 u29 29) u93 93),(R (R Z4384 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4738 u14 14) u32 32) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5474 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2310,Z6040,Z2310,Z2310⟩,⟨Z3505,Z6835,Z3505,Z3505⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4867 u76 76) u127 127),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u65 Z1692 65),(R (R Z5566 u29 29) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2607 u116 116),Z6272,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3760,Z7055,Z3760,Z3760⟩⟩,⟨⟨Z680,(R (R (R Z4973 u14 14) u29 29) u93 93),Z680,Z680⟩,⟨(R (R Z1922 u109 109) u117 117),Z5750,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R Z2874 u117 117),Z6448,(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨(R (R Z4036 u76 76) u117 117),(R Z7254 u28 28),(R (R Z4036 u76 76) u117 117),(R (R Z4036 u76 76) u117 117)⟩⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R (R (R Z5226 u22 22) u29 29) u93 93),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨Z2151,(R (R Z5827 u109 109) u127 127),Z2151,Z2151⟩,⟨(R u126 Z3197 126),Z6720,(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨(R (R Z4415 u29 29) u93 93),(R Z7588 u28 28),(R (R Z4415 u29 29) u93 93),(R (R Z4415 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4566,(R Z7632 u116 116),(R u1 Z18 1)⟩,⟨(R u20 Z974 20),(R Z5278 u22 22),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2198,Z5850,Z2198,Z2198⟩,⟨Z3328,Z6752,Z3328,Z3328⟩⟩,⟨⟨(R Z269 u14 14),(R (R (R (R Z4799 u29 29) u76 76) u91 91) u93 93),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1228,(R (R Z5502 u91 91) u127 127),Z1228,Z1228⟩,⟨Z2415,(R Z6094 u116 116),Z2415,Z2415⟩,⟨Z3611,Z6878,Z3611,Z3611⟩⟩,⟨⟨(R Z462 u14 14),(R Z4889 u76 76),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u100 Z1751 100),(R (R (R Z5586 u29 29) u93 93) u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2663 u116 116),Z6328,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3827,Z7104,Z3827,Z3827⟩⟩,⟨⟨(R u7 Z720 7),(R Z5016 u14 14),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1977,Z5774,Z1977,Z1977⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6534 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R (R Z4224 u22 22) u109 109),Z7440,(R (R Z4224 u22 22) u109 109),(R (R Z4224 u22 22) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4618 u127 127),(R (R Z7739 u28 28) u116 116),(R u65 Z34 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5424 u29 29) u91 91) u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2240,(R Z5869 u117 117),Z2240,Z2240⟩,⟨Z3385,Z6779,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4819 u29 29) u76 76) u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5532 u29 29) u93 93),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6156,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3668,Z6897,Z3668,Z3668⟩⟩,⟨⟨Z518,(R (R (R Z4924 u14 14) u22 22) u32 32),Z518,Z518⟩,⟨(R u100 Z1799 100),(R (R Z5626 u32 32) u109 109),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6370,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3868,(R Z7170 u116 116),Z3868,Z3868⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R (R Z5035 u14 14) u109 109) u127 127),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u71 Z2023 71),(R Z5791 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6592,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4346 u91 91),Z7500,(R Z4346 u91 91),(R Z4346 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4694 u117 117),Z7827,(R u65 Z66 65)⟩,⟨(R Z1128 u94 94),(R Z5457 u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2268 u36 36),Z5996,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3439,(R Z6808 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z335 7),(R Z4854 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1638,(R (R Z5554 u29 29) u93 93),Z1638,Z1638⟩,⟨(R u57 Z2522 57),(R Z6228 u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3729,(R Z7032 u116 116),Z3729,Z3729⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4959 u14 14) u91 91),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1876,(R Z5716 u127 127),Z1876,Z1876⟩,⟨Z2833,Z6418,Z2833,Z2833⟩,⟨(R (R (R Z3996 u29 29) u76 76) u93 93),Z7216,(R (R (R Z3996 u29 29) u76 76) u93 93),(R (R (R Z3996 u29 29) u76 76) u93 93)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5055 u14 14) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2083,Z5809,Z2083,Z2083⟩,⟨(R u121 Z3058 121),Z6672,(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨(R (R (R Z4392 u29 29) u93 93) u109 109),(R Z7555 u116 116),(R (R (R Z4392 u29 29) u93 93) u109 109),(R (R (R Z4392 u29 29) u93 93) u109 109)⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R (R Z4743 u14 14) u76 76) u109 109),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u71 Z1167 71),(R (R Z5480 u91 91) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6048,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3519,(R Z6840 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z387,(R Z4871 u76 76),Z387,Z387⟩,⟨(R u65 Z1704 65),(R (R Z5570 u29 29) u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2612 u116 116),Z6292,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3776,Z7071,Z3776,Z3776⟩⟩,⟨⟨Z689,(R (R (R Z4977 u14 14) u29 29) u93 93),Z689,Z689⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5755,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2878,Z6464,Z2878,Z2878⟩,⟨(R (R Z4045 u76 76) u127 127),Z7287,(R (R Z4045 u76 76) u127 127),(R (R Z4045 u76 76) u127 127)⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5230 u22 22) u29 29) u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5832 u109 109) u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3207 126),Z6731,(R u126 Z3207 126),(R u126 Z3207 126)⟩,⟨(R (R (R Z4420 u29 29) u93 93) u127 127),(R Z7593 u28 28),(R (R (R Z4420 u29 29) u93 93) u127 127),(R (R (R Z4420 u29 29) u93 93) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4446 u32 32),Z7614,(R u1 Z4 1)⟩,⟨(R u20 Z919 20),(R (R Z5237 u22 22) u32 32),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z2177,Z5838,Z2177,Z2177⟩,⟨(R (R Z3234 u61 61) u64 64),Z6737,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z194,(R (R Z4748 u14 14) u76 76),Z194,Z194⟩,⟨(R u71 Z1175 71),(R (R Z5485 u91 91) u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u126 Z2391 126),Z6060,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3563,(R (R Z6846 u28 28) u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4876 u76 76) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1733 u36 36),(R (R Z5575 u29 29) u93 93),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2629,Z6302,Z2629,Z2629⟩,⟨Z3784,Z7084,Z3784,Z3784⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4984 u14 14) u32 32),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u104 Z1953 104),(R Z5760 u127 127),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),(R Z6488 u116 116),(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩,⟨(R (R Z4069 u14 14) u32 32),(R Z7322 u28 28),(R (R Z4069 u14 14) u32 32),(R (R Z4069 u14 14) u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4582,(R Z7693 u28 28),(R u65 Z23 65)⟩,⟨(R u20 Z983 20),(R (R Z5284 u22 22) u127 127),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2213,Z5855,Z2213,Z2213⟩,⟨Z3352,Z6757,Z3352,Z3352⟩⟩,⟨⟨Z293,(R (R (R Z4805 u76 76) u91 91) u109 109),Z293,Z293⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R (R Z5510 u29 29) u32 32) u93 93),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2434,Z6108,Z2434,Z2434⟩,⟨Z3635,Z6885,Z3635,Z3635⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4894 u76 76) u117 117),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1757,(R Z5612 u32 32),Z1757,Z1757⟩,⟨(R u20 Z2670 20),(R Z6344 u116 116),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3835,(R Z7129 u28 28),Z3835,Z3835⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5021 u14 14) u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u7 Z1996 7),(R Z5779 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2954 121),(R Z6546 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z4252 u22 22) u127 127),(R Z7450 u28 28),(R (R Z4252 u22 22) u127 127),(R (R Z4252 u22 22) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4642 u109 109),(R Z7756 u28 28),(R u1 Z39 1)⟩,⟨Z1106,(R (R Z5432 u32 32) u91 91),Z1106,Z1106⟩,⟨Z2246,Z5960,Z2246,Z2246⟩,⟨Z3413,Z6790,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4824 u29 29) u76 76) u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1553,(R (R (R Z5538 u29 29) u93 93) u117 117),Z1553,Z1553⟩,⟨Z2493,Z6180,Z2493,Z2493⟩,⟨Z3708,(R Z6915 u116 116),Z3708,Z3708⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R (R Z4930 u14 14) u22 22),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5633 u32 32),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u126 Z2815 126),Z6392,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3883,Z7189,Z3883,Z3883⟩⟩,⟨⟨Z787,(R (R Z5041 u14 14) u127 127),Z787,Z787⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5797,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u57 Z3020 57),(R Z6622 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4358 u91 91),(R Z7520 u116 116),(R Z4358 u91 91),(R Z4358 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4707 u127 127),(R Z7840 u116 116),(R u65 Z71 65)⟩,⟨(R u7 Z1139 7),(R Z5464 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2274,Z6020,Z2274,Z2274⟩,⟨Z3447,(R Z6816 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z342 7),(R Z4859 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R (R Z5559 u29 29) u93 93) u109 109),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2560,Z6248,Z2560,Z2560⟩,⟨Z3738,Z7040,Z3738,Z3738⟩⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R (R (R Z4965 u14 14) u91 91) u127 127),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨Z1893,(R (R Z5728 u109 109) u117 117),Z1893,Z1893⟩,⟨Z2842,Z6428,Z2842,Z2842⟩,⟨(R Z4014 u76 76),(R Z7225 u116 116),(R Z4014 u76 76),(R Z4014 u76 76)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5216 u22 22) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u57 Z2095 57),(R Z5815 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6710 u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨(R (R Z4404 u29 29) u93 93),(R Z7568 u28 28),(R (R Z4404 u29 29) u93 93),(R (R Z4404 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4466 u32 32) u127 127),(R Z7621 u116 116),(R u1 Z11 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5244 u22 22) u32 32),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2186,(R Z5842 u127 127),Z2186,Z2186⟩,⟨Z3321,Z6744,Z3321,Z3321⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4771 u22 22) u32 32) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1206 u22 22) u32 32),(R (R Z5490 u91 91) u117 117),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2401,Z6070,Z2401,Z2401⟩,⟨Z3570,Z6863,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4882 u76 76) u109 109) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u100 Z1740 100),(R (R Z5579 u29 29) u93 93),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2637,(R Z6312 u28 28),Z2637,Z2637⟩,⟨Z3803,Z7091,Z3803,Z3803⟩⟩,⟨⟨Z705,(R (R Z4989 u14 14) u32 32),Z705,Z705⟩,⟨Z1960,(R (R Z5764 u109 109) u117 117),Z1960,Z1960⟩,⟨(R (R Z2926 u116 116) u128 128),Z6500,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨(R Z4084 u14 14),Z7407,(R Z4084 u14 14),(R Z4084 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4594,Z7727,(R u65 Z27 65)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R Z5303 u22 22) u117 117),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z2222,Z5860,Z2222,Z2222⟩,⟨Z3372,(R Z6762 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z297,(R (R Z4810 u76 76) u91 91),Z297,Z297⟩,⟨Z1352,(R (R (R Z5514 u29 29) u32 32) u93 93),Z1352,Z1352⟩,⟨(R (R Z2451 u109 109) u127 127),Z6120,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3645,Z6889,Z3645,Z3645⟩⟩,⟨⟨Z493,(R (R Z4898 u76 76) u117 117),Z493,Z493⟩,⟨(R Z1787 u36 36),(R (R Z5616 u32 32) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2677,Z6352,Z2677,Z2677⟩,⟨Z3858,(R (R Z7135 u28 28) u116 116),Z3858,Z3858⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5025 u14 14) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5783 u117 117),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2958 121),(R (R Z6562 u28 28) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4330 u91 91),(R Z7486 u116 116),(R Z4330 u91 91),(R Z4330 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4654,(R Z7765 u28 28),(R u1 Z43 1)⟩,⟨Z1115,(R (R Z5436 u32 32) u91 91),Z1115,Z1115⟩,⟨Z2254,Z5972,Z2254,Z2254⟩,⟨Z3424,(R Z6796 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4833 u32 32) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1579 u29 29),(R (R Z5545 u29 29) u93 93),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2507,(R Z6194 u28 28),Z2507,Z2507⟩,⟨Z3715,(R Z6957 u116 116),Z3715,Z3715⟩⟩,⟨⟨Z551,(R (R Z4935 u14 14) u22 22),Z551,Z551⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5644 u32 32),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2825,Z6400,Z2825,Z2825⟩,⟨(R (R Z3918 u29 29) u93 93),Z7199,(R (R Z3918 u29 29) u93 93),(R (R Z3918 u29 29) u93 93)⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z5046 u14 14) u127 127),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u104 Z2070 104),(R Z5801 u127 127),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u57 Z3030 57),(R Z6648 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R (R Z4367 u91 91) u127 127),(R Z7528 u28 28),(R (R Z4367 u91 91) u127 127),(R (R Z4367 u91 91) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4734 u14 14) u22 22) u76 76),(R Z7852 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5470 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2282 100),Z6032,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3472,Z6828,Z3472,Z3472⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4864 u76 76) u117 117),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u1 Z1666 1),(R (R (R Z5563 u29 29) u93 93) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6260,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3756,Z7049,Z3756,Z3756⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R (R Z4970 u14 14) u29 29) u93 93),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R Z1919 u109 109),Z5741,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2858,(R Z6442 u116 116),Z2858,Z2858⟩,⟨(R Z4026 u76 76),(R Z7250 u28 28),(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R (R Z5222 u22 22) u29 29) u32 32) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2136,(R (R Z5819 u109 109) u117 117),Z2136,Z2136⟩,⟨(R (R Z3119 u116 116) u128 128),Z6715,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,⟨(R (R Z4409 u29 29) u93 93),Z7585,(R (R Z4409 u29 29) u93 93),(R (R Z4409 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4555,Z7629,(R u1 Z15 1)⟩,⟨(R Z969 u91 91),(R Z5271 u22 22),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2191,(R Z5847 u117 117),Z2191,Z2191⟩,⟨Z3325,Z6749,Z3325,Z3325⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4779 u22 22) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1222,(R (R Z5498 u91 91) u127 127),Z1222,Z1222⟩,⟨Z2409,Z6080,Z2409,Z2409⟩,⟨Z3608,Z6868,Z3608,Z3608⟩⟩,⟨⟨(R u26 Z450 26),(R Z4886 u76 76),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1746,(R (R (R (R Z5583 u29 29) u93 93) u117 117) u127 127),Z1746,Z1746⟩,⟨(R Z2660 u116 116),Z6322,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3823,(R Z7097 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u7 Z714 7),(R Z5012 u14 14),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u104 Z1966 104),(R Z5770 u117 117),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z2945 57),Z6524,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4194 u22 22) u91 91),Z7419,(R (R Z4194 u22 22) u91 91),(R (R Z4194 u22 22) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4604,(R Z7735 u28 28),(R u65 Z31 65)⟩,⟨(R (R Z1047 u22 22) u29 29),(R (R (R (R Z5418 u29 29) u32 32) u91 91) u93 93),(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨Z2237,(R (R Z5865 u117 117) u127 127),Z2237,Z2237⟩,⟨Z3378,Z6770,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z310 7),(R (R (R Z4816 u29 29) u76 76) u93 93),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1364 u28 28),(R (R (R Z5518 u29 29) u32 32) u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2461,(R Z6132 u28 28),Z2461,Z2461⟩,⟨Z3661,Z6893,Z3661,Z3661⟩⟩,⟨⟨Z514,(R (R Z4903 u76 76) u127 127),Z514,Z514⟩,⟨Z1791,(R (R Z5621 u32 32) u117 117),Z1791,Z1791⟩,⟨Z2735,(R Z6362 u28 28),Z2735,Z2735⟩,⟨Z3862,(R Z7156 u116 116),Z3862,Z3862⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5031 u14 14) u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u71 Z2019 71),(R Z5787 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),Z6576,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4338 u91 91) u109 109),Z7494,(R (R Z4338 u91 91) u109 109),(R (R Z4338 u91 91) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4671 u127 127),(R Z7817 u116 116),(R u65 Z63 65)⟩,⟨(R Z1124 u94 94),(R (R (R Z5442 u32 32) u91 91) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2264 u36 36),Z5988,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3430,Z6805,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z332 71),(R Z4849 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R (R Z5550 u29 29) u93 93) u127 127),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u57 Z2516 57),Z6212,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3722,(R Z6990 u116 116),Z3722,Z3722⟩⟩,⟨⟨Z559,(R (R Z4956 u14 14) u91 91),Z559,Z559⟩,⟨Z1871,Z5710,Z1871,Z1871⟩,⟨Z2829,(R Z6410 u28 28),Z2829,Z2829⟩,⟨(R (R Z3990 u76 76) u91 91),(R Z7205 u28 28),(R (R Z3990 u76 76) u91 91),(R (R Z3990 u76 76) u91 91)⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z5052 u14 14) u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z5806 u127 127),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u57 Z3034 57),Z6664,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R (R Z4388 u29 29) u93 93),(R Z7544 u116 116),(R (R Z4388 u29 29) u93 93),(R (R Z4388 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4740 u14 14) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5477 u91 91) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2313,Z6042,Z2313,Z2313⟩,⟨Z3509,Z6836,Z3509,Z3509⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4868 u76 76) u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u65 Z1698 65),(R (R Z5567 u29 29) u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2608 u116 116),Z6280,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3762,Z7057,Z3762,Z3762⟩⟩,⟨⟨Z682,(R (R (R Z4974 u14 14) u29 29) u93 93),Z682,Z682⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5751 u127 127),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6452,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨(R Z4037 u76 76),(R (R Z7255 u28 28) u116 116),(R Z4037 u76 76),(R Z4037 u76 76)⟩⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R (R (R (R Z5227 u22 22) u29 29) u93 93) u109 109),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5828 u109 109) u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3198 126),(R Z6721 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩,⟨(R (R Z4416 u29 29) u93 93),(R Z7589 u28 28),(R (R Z4416 u29 29) u93 93),(R (R Z4416 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4568,Z7674,(R u65 Z19 65)⟩,⟨(R u20 Z976 20),(R Z5279 u22 22),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2204,(R Z5851 u127 127),Z2204,Z2204⟩,⟨Z3335,Z6753,Z3335,Z3335⟩⟩,⟨⟨(R Z270 u22 22),(R (R (R Z4800 u32 32) u76 76) u91 91),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1229 u84 84),(R (R Z5503 u91 91) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2423,Z6098,Z2423,Z2423⟩,⟨Z3613,(R Z6879 u116 116),Z3613,Z3613⟩⟩,⟨⟨Z473,(R (R Z4890 u76 76) u117 117),Z473,Z473⟩,⟨(R u100 Z1752 100),(R Z5598 u32 32),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2664 u116 116),Z6334,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3828,(R Z7105 u116 116),Z3828,Z3828⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5017 u14 14) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u7 Z1990 7),(R Z5775 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2949 121),(R Z6536 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4236 u22 22),(R Z7442 u116 116),(R Z4236 u22 22),(R Z4236 u22 22)⟩⟩⟩,⟨⟨⟨Z35,(R Z4623 u109 109),(R Z7745 u28 28),Z35⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5426 u29 29) u91 91) u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2241,(R (R Z5871 u117 117) u127 127),Z2241,Z2241⟩,⟨Z3386,Z6780,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4820 u29 29) u76 76) u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z5534 u29 29) u93 93) u109 109),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R u104 Z2482 104),Z6160,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3672,Z6898,Z3672,Z3672⟩⟩,⟨⟨Z519,(R (R Z4926 u14 14) u22 22),Z519,Z519⟩,⟨Z1817,(R (R Z5627 u32 32) u109 109),Z1817,Z1817⟩,⟨(R (R Z2744 u54 54) u61 61),Z6376,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3875,(R Z7172 u116 116),Z3875,Z3875⟩⟩,⟨⟨(R Z780 u14 14),(R Z5036 u14 14),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u104 (R u100 Z2057 100) 104),(R (R Z5792 u109 109) u117 117),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6596 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4350 u91 91),Z7508,(R Z4350 u91 91),(R Z4350 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4696 u117 117),(R Z7828 u116 116),(R u65 Z67 65)⟩,⟨Z1129,(R Z5459 u91 91),Z1129,Z1129⟩,⟨Z2269,Z6000,Z2269,Z2269⟩,⟨Z3441,Z6811,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4855 u76 76) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1640,(R (R (R Z5555 u29 29) u93 93) u117 117),Z1640,Z1640⟩,⟨(R u121 Z2535 121),Z6232,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3732,(R Z7036 u116 116),Z3732,Z3732⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4960 u14 14) u91 91),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1877,(R Z5717 u109 109),Z1877,Z1877⟩,⟨Z2836,Z6420,Z2836,Z2836⟩,⟨(R (R Z3998 u32 32) u76 76),(R Z7217 u28 28),(R (R Z3998 u32 32) u76 76),(R (R Z3998 u32 32) u76 76)⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z5208 u22 22) u29 29) u91 91) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u57 Z2086 57),(R Z5810 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3069 u91 91) u127 127),Z6692,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩,⟨(R (R Z4394 u29 29) u93 93),Z7561,(R (R Z4394 u29 29) u93 93),(R (R Z4394 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4744 u14 14) u76 76),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u71 Z1169 71),(R (R Z5481 u91 91) u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6050,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3521,(R Z6841 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4872 u76 76) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1712,(R (R (R Z5571 u29 29) u93 93) u127 127),Z1712,Z1712⟩,⟨Z2613,Z6294,Z2613,Z2613⟩,⟨Z3778,(R Z7072 u28 28),Z3778,Z3778⟩⟩,⟨⟨Z691,(R (R (R (R Z4978 u14 14) u29 29) u93 93) u127 127),Z691,Z691⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5756,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z2885,Z6468,Z2885,Z2885⟩,⟨(R (R Z4046 u76 76) u127 127),(R Z7288 u116 116),(R (R Z4046 u76 76) u127 127),(R (R Z4046 u76 76) u127 127)⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R (R Z5231 u22 22) u29 29) u93 93) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5833 u109 109) u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6732,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,⟨(R Z4426 u32 32),(R Z7594 u28 28),(R Z4426 u32 32),(R Z4426 u32 32)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4450 u32 32),Z7615,(R u1 Z5 1)⟩,⟨(R u20 Z922 20),(R (R Z5238 u22 22) u32 32),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2180,(R Z5839 u117 117),Z2180,Z2180⟩,⟨Z3318,(R Z6738 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4749 u14 14) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1177,(R (R (R Z5487 u91 91) u109 109) u127 127),Z1177,Z1177⟩,⟨(R u126 Z2393 126),(R Z6062 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3564,(R Z6847 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4877 u76 76) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1734 u36 36),(R (R (R Z5576 u29 29) u93 93) u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2632,Z6304,Z2632,Z2632⟩,⟨Z3786,(R Z7085 u28 28),Z3786,Z3786⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4985 u14 14) u32 32),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u104 Z1954 104),(R Z5761 u109 109),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u104 Z2907 104),Z6492,(R u104 Z2907 104),(R u104 Z2907 104)⟩,⟨(R (R Z4070 u14 14) u32 32),Z7367,(R (R Z4070 u14 14) u32 32),(R (R Z4070 u14 14) u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4584,(R (R Z7695 u28 28) u116 116),(R u65 Z24 65)⟩,⟨(R u20 Z986 20),(R (R (R Z5288 u22 22) u109 109) u117 117),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2219,(R Z5856 u127 127),Z2219,Z2219⟩,⟨Z3353,Z6758,Z3353,Z3353⟩⟩,⟨⟨Z294,(R (R Z4806 u76 76) u91 91),Z294,Z294⟩,⟨(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R (R Z5511 u29 29) u32 32) u93 93),(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R (R Z1282 u90 90) u91 91) u93 93)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6110,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3641,Z6886,Z3641,Z3641⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4895 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1758,(R (R Z5613 u32 32) u117 117),Z1758,Z1758⟩,⟨Z2671,Z6346,Z2671,Z2671⟩,⟨Z3837,(R Z7131 u28 28),Z3837,Z3837⟩⟩,⟨⟨(R u71 Z739 71),(R Z5022 u14 14),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u7 Z1997 7),Z5780,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2955 121),(R Z6548 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R (R Z4316 u29 29) u91 91) u93 93),(R (R Z7451 u28 28) u116 116),(R (R (R Z4316 u29 29) u91 91) u93 93),(R (R (R Z4316 u29 29) u91 91) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4645 u109 109) u127 127),(R (R Z7757 u28 28) u116 116),(R u1 Z40 1)⟩,⟨Z1108,(R (R Z5433 u32 32) u91 91),Z1108,Z1108⟩,⟨Z2248,Z5964,Z2248,Z2248⟩,⟨Z3415,(R Z6791 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R (R Z4825 u29 29) u76 76) u93 93) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1574 u29 29) u32 32),(R (R Z5540 u29 29) u93 93),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R u104 Z2495 104),Z6184,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3710,Z6946,Z3710,Z3710⟩⟩,⟨⟨Z547,(R (R Z4931 u14 14) u22 22),Z547,Z547⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z5634 u32 32) u117 117),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u126 Z2816 126),(R Z6394 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3884,Z7191,Z3884,Z3884⟩⟩,⟨⟨Z798,(R (R Z5043 u14 14) u117 117),Z798,Z798⟩,⟨(R u104 (R u100 Z2067 100) 104),(R Z5798 u117 117),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u57 Z3021 57),Z6628,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4362 u91 91),Z7521,(R Z4362 u91 91),(R Z4362 u91 91)⟩⟩⟩,⟨⟨⟨Z88,(R Z4716 u117 117),(R Z7842 u116 116),Z88⟩,⟨(R u7 Z1141 7),(R (R Z5465 u91 91) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2276 100),(R Z6022 u116 116),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3469,Z6817,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z361 71),(R Z4861 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R (R Z5560 u29 29) u93 93) u109 109),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2576,Z6252,Z2576,Z2576⟩,⟨Z3739,Z7042,Z3739,Z3739⟩⟩,⟨⟨(R Z625 u29 29),(R (R (R (R Z4966 u14 14) u29 29) u32 32) u93 93),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1894,Z5733,Z1894,Z1894⟩,⟨Z2848,Z6434,Z2848,Z2848⟩,⟨(R (R Z4018 u76 76) u109 109),Z7244,(R (R Z4018 u76 76) u109 109),(R (R Z4018 u76 76) u109 109)⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5218 u22 22) u91 91) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u121 Z2112 121),(R Z5816 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6712 u116 116),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨(R (R (R Z4405 u29 29) u93 93) u117 117),(R Z7578 u28 28),(R (R (R Z4405 u29 29) u93 93) u117 117),(R (R (R Z4405 u29 29) u93 93) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4539 u117 117),Z7622,(R u1 Z12 1)⟩,⟨(R Z966 u84 84),(R Z5263 u22 22),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2187,(R Z5843 u117 117),Z2187,Z2187⟩,⟨Z3322,Z6745,Z3322,Z3322⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4774 u22 22) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1210,(R Z5491 u91 91),Z1210,Z1210⟩,⟨Z2402,Z6074,Z2402,Z2402⟩,⟨Z3572,Z6865,Z3572,Z3572⟩⟩,⟨⟨Z436,(R Z4883 u76 76),Z436,Z436⟩,⟨(R u100 Z1741 100),(R (R (R Z5580 u29 29) u93 93) u127 127),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2652,Z6316,Z2652,Z2652⟩,⟨Z3805,Z7092,Z3805,Z3805⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4990 u14 14) u32 32) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u104 Z1962 104),(R Z5765 u109 109),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u57 Z2939 57),Z6508,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4086 u14 14),(R Z7409 u116 116),(R Z4086 u14 14),(R Z4086 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4595,(R Z7728 u116 116),(R u65 Z28 65)⟩,⟨Z1023,(R Z5304 u22 22),Z1023,Z1023⟩,⟨Z2225,(R Z5861 u127 127),Z2225,Z2225⟩,⟨Z3373,Z6763,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4812 u76 76) u91 91) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1358,(R (R (R Z5515 u29 29) u32 32) u93 93),Z1358,Z1358⟩,⟨(R Z2452 u127 127),Z6124,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3647,Z6890,Z3647,Z3647⟩⟩,⟨⟨Z496,(R (R Z4899 u76 76) u117 117),Z496,Z496⟩,⟨(R Z1788 u36 36),(R (R Z5617 u32 32) u109 109),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u20 Z2679 20),Z6354,(R u20 Z2679 20),(R u20 Z2679 20)⟩,⟨Z3859,(R Z7136 u28 28),Z3859,Z3859⟩⟩,⟨⟨(R u71 Z746 71),(R Z5026 u14 14),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5784 u117 117),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2959 121),(R (R Z6564 u28 28) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4331 u91 91),(R Z7488 u116 116),(R Z4331 u91 91),(R Z4331 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4666,(R (R Z7768 u28 28) u116 116),(R u1 Z44 1)⟩,⟨Z1118,(R (R Z5437 u32 32) u91 91),Z1118,Z1118⟩,⟨Z2255,Z5976,Z2255,Z2255⟩,⟨Z3425,Z6799,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4834 u32 32) u76 76) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R (R Z5547 u29 29) u93 93) u117 117),(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R (R Z1601 u91 91) u93 93) u127 127)⟩,⟨(R u57 Z2509 57),(R Z6196 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3716,Z6960,Z3716,Z3716⟩⟩,⟨⟨Z553,(R (R (R Z4936 u14 14) u22 22) u127 127),Z553,Z553⟩,⟨(R u100 Z1859 100),(R (R Z5646 u32 32) u127 127),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2826,Z6402,Z2826,Z2826⟩,⟨(R (R Z3974 u14 14) u76 76),(R Z7200 u116 116),(R (R Z3974 u14 14) u76 76),(R (R Z3974 u14 14) u76 76)⟩⟩,⟨⟨(R Z806 u76 76),(R Z5048 u14 14),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u104 Z2071 104),Z5802,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z3031 57),Z6650,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R (R (R Z4371 u29 29) u32 32) u93 93),(R (R Z7529 u28 28) u116 116),(R (R (R Z4371 u29 29) u32 32) u93 93),(R (R (R Z4371 u29 29) u32 32) u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4736 u14 14) u76 76) u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5472 u91 91) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2285 100),Z6036,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3501,(R Z6829 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z365 71),(R Z4865 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u1 Z1672 1),(R (R (R Z5564 u29 29) u93 93) u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6264,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3758,Z7050,Z3758,Z3758⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R (R (R Z4971 u14 14) u29 29) u93 93) u109 109),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R Z1920 u117 117),(R Z5742 u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6444 u116 116),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨(R Z4030 u76 76),(R Z7251 u28 28),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩,⟨⟨Z859,(R (R (R Z5224 u22 22) u29 29) u93 93),Z859,Z859⟩,⟨Z2140,(R Z5820 u109 109),Z2140,Z2140⟩,⟨(R Z3120 u128 128),Z6717,(R Z3120 u128 128),(R Z3120 u128 128)⟩,⟨(R (R Z4411 u29 29) u93 93),(R Z7586 u116 116),(R (R Z4411 u29 29) u93 93),(R (R Z4411 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4558 u109 109),(R Z7630 u116 116),(R u1 Z16 1)⟩,⟨(R u20 Z971 20),(R Z5272 u22 22),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2194,(R Z5848 u117 117),Z2194,Z2194⟩,⟨Z3326,Z6750,Z3326,Z3326⟩⟩,⟨⟨Z247,(R (R (R Z4780 u22 22) u76 76) u117 117),Z247,Z247⟩,⟨Z1223,(R Z5500 u91 91),Z1223,Z1223⟩,⟨Z2411,Z6090,Z2411,Z2411⟩,⟨Z3609,Z6870,Z3609,Z3609⟩⟩,⟨⟨(R u26 Z456 26),(R Z4887 u76 76),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u100 Z1749 100),(R (R Z5584 u29 29) u93 93),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2661 u116 116),Z6324,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3824,Z7098,Z3824,Z3824⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5013 u14 14) u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1968,Z5771,Z1968,Z1968⟩,⟨(R u57 Z2946 57),(R Z6528 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R (R Z4197 u22 22) u29 29) u93 93),Z7420,(R (R (R Z4197 u22 22) u29 29) u93 93),(R (R (R Z4197 u22 22) u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4608 u117 117),(R Z7737 u28 28),(R u65 Z32 65)⟩,⟨(R Z1049 u29 29),(R (R (R Z5422 u29 29) u91 91) u93 93),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2238,Z5866,Z2238,Z2238⟩,⟨Z3382,Z6773,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4817 u29 29) u76 76) u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1365 u28 28),(R (R (R Z5519 u29 29) u32 32) u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6136,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3663,Z6894,Z3663,Z3663⟩⟩,⟨⟨Z515,(R (R (R Z4922 u14 14) u22 22) u91 91),Z515,Z515⟩,⟨(R u100 Z1794 100),(R Z5622 u32 32),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6364 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3863,Z7167,Z3863,Z3863⟩⟩,⟨⟨Z754,(R (R (R Z5032 u14 14) u109 109) u117 117),Z754,Z754⟩,⟨(R u71 Z2021 71),(R Z5789 u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2963 121),Z6580,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4342 u91 91),Z7497,(R Z4342 u91 91),(R Z4342 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4679 u117 117),(R Z7821 u116 116),(R u65 Z64 65)⟩,⟨(R Z1126 u94 94),(R Z5454 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2266 u36 36),(R Z5990 u28 28),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3433,Z6806,Z3433,Z3433⟩⟩,⟨⟨(R u71 Z333 71),(R Z4852 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z5551 u29 29) u93 93) u109 109),(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z1605 u91 91) u93 93) u127 127)⟩,⟨(R u57 Z2518 57),Z6220,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3725,(R Z6998 u28 28),Z3725,Z3725⟩⟩,⟨⟨Z561,(R (R Z4957 u14 14) u91 91),Z561,Z561⟩,⟨Z1873,Z5714,Z1873,Z1873⟩,⟨Z2830,(R Z6412 u28 28),Z2830,Z2830⟩,⟨(R (R (R Z3994 u29 29) u76 76) u93 93),Z7211,(R (R (R Z3994 u29 29) u76 76) u93 93),(R (R (R Z3994 u29 29) u76 76) u93 93)⟩⟩,⟨⟨Z811,(R (R (R Z5053 u14 14) u117 117) u127 127),Z811,Z811⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5807 u117 117),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u121 Z3046 121),(R Z6666 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R (R Z4390 u29 29) u93 93) u109 109),Z7549,(R (R (R Z4390 u29 29) u93 93) u109 109),(R (R (R Z4390 u29 29) u93 93) u109 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4741 u14 14) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5478 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6044,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3515,(R Z6837 u116 116),Z3515,Z3515⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4869 u76 76),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u65 Z1700 65),(R (R (R Z5568 u29 29) u93 93) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2610 u116 116),Z6284,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3763,(R Z7058 u28 28),Z3763,Z3763⟩⟩,⟨⟨Z683,(R (R (R (R Z4975 u14 14) u29 29) u93 93) u117 117),Z683,Z683⟩,⟨Z1924,(R Z5753 u109 109),Z1924,Z1924⟩,⟨(R Z2876 u127 127),(R Z6456 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨(R Z4038 u76 76),Z7258,(R Z4038 u76 76),(R Z4038 u76 76)⟩⟩,⟨⟨Z897,(R (R (R Z5228 u22 22) u29 29) u93 93),Z897,Z897⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5829 u109 109),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3204 126),Z6727,(R u126 Z3204 126),(R u126 Z3204 126)⟩,⟨(R (R (R Z4418 u29 29) u93 93) u127 127),(R Z7590 u28 28),(R (R (R Z4418 u29 29) u93 93) u127 127),(R (R (R Z4418 u29 29) u93 93) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4570,(R Z7685 u116 116),(R u65 Z20 65)⟩,⟨(R u20 Z977 20),(R Z5280 u22 22),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2207,(R Z5852 u127 127),Z2207,Z2207⟩,⟨Z3337,(R Z6754 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z287,(R (R Z4802 u76 76) u91 91),Z287,Z287⟩,⟨(R Z1231 u84 84),(R (R Z5504 u91 91) u117 117),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2425,Z6100,Z2425,Z2425⟩,⟨Z3620,(R Z6881 u116 116),Z3620,Z3620⟩⟩,⟨⟨Z484,(R Z4891 u76 76),Z484,Z484⟩,⟨(R u100 Z1753 100),(R Z5608 u32 32),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2665,Z6336,Z2665,Z2665⟩,⟨Z3829,Z7124,Z3829,Z3829⟩⟩,⟨⟨(R u7 Z723 7),(R Z5018 u14 14),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1992 7),Z5776,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2950 121),(R Z6538 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4239 u22 22) u117 117),(R Z7446 u28 28),(R (R Z4239 u22 22) u117 117),(R (R Z4239 u22 22) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4630 u109 109),(R Z7751 u28 28),(R u1 Z36 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R (R Z5427 u29 29) u91 91) u93 93) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2242,(R Z5872 u127 127),Z2242,Z2242⟩,⟨Z3388,Z6782,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4821 u29 29) u76 76) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z5535 u29 29) u93 93),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u104 Z2485 104),Z6168,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3675,(R Z6899 u116 116),Z3675,Z3675⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4927 u14 14) u22 22),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R (R Z5628 u32 32) u109 109) u117 117),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u126 Z2809 126),Z6378,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3880,Z7179,Z3880,Z3880⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R Z5037 u14 14),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u104 Z2058 104),(R Z5793 u109 109),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6600,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4352 u91 91),(R Z7512 u28 28),(R Z4352 u91 91),(R Z4352 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4702,Z7829,(R u65 Z68 65)⟩,⟨(R u7 Z1132 7),(R (R Z5460 u91 91) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2270 100),Z6004,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3443,Z6812,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z337 7),(R Z4856 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1649,(R (R Z5556 u29 29) u93 93),Z1649,Z1649⟩,⟨(R u121 Z2541 121),Z6236,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3733,Z7037,Z3733,Z3733⟩⟩,⟨⟨Z599,(R (R Z4961 u14 14) u91 91),Z599,Z599⟩,⟨Z1879,Z5722,Z1879,Z1879⟩,⟨Z2837,Z6422,Z2837,Z2837⟩,⟨(R Z4009 u76 76),Z7220,(R Z4009 u76 76),(R Z4009 u76 76)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5212 u22 22) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u57 Z2089 57),(R Z5811 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3071,Z6700,Z3071,Z3071⟩,⟨(R (R Z4400 u29 29) u93 93),(R Z7562 u116 116),(R (R Z4400 u29 29) u93 93),(R (R Z4400 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4745 u14 14) u76 76),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u71 Z1171 71),(R (R Z5482 u91 91) u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 Z2386 126),Z6052,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3522,(R Z6842 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u1 Z392 1),(R Z4873 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1729,(R (R Z5572 u29 29) u93 93),Z1729,Z1729⟩,⟨Z2619,Z6296,Z2619,Z2619⟩,⟨Z3780,Z7078,Z3780,Z3780⟩⟩,⟨⟨Z693,(R (R Z4981 u14 14) u32 32),Z693,Z693⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5757 u117 117),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z6472,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩,⟨(R (R Z4056 u14 14) u22 22),(R Z7290 u116 116),(R (R Z4056 u14 14) u22 22),(R (R Z4056 u14 14) u22 22)⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5232 u22 22) u29 29) u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2164,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2164,Z2164⟩,⟨Z3231,Z6733,Z3231,Z3231⟩,⟨(R Z4430 u32 32),(R (R Z7595 u28 28) u116 116),(R Z4430 u32 32),(R Z4430 u32 32)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4458 u32 32),(R Z7616 u116 116),(R u1 Z6 1)⟩,⟨(R u20 Z926 20),(R (R (R Z5239 u22 22) u32 32) u109 109),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2183,Z5840,Z2183,Z2183⟩,⟨Z3319,Z6739,Z3319,Z3319⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4750 u14 14) u76 76) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,(R Z5488 u91 91),Z1182,Z1182⟩,⟨(R u126 Z2394 126),Z6066,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3568,Z6850,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1735 u36 36),(R (R (R Z5577 u29 29) u93 93) u117 117),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2634,Z6308,Z2634,Z2634⟩,⟨Z3787,Z7086,Z3787,Z3787⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4986 u14 14) u32 32),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1956,(R Z5762 u109 109),Z1956,Z1956⟩,⟨(R u104 Z2914 104),(R Z6494 u28 28),(R u104 Z2914 104),(R u104 Z2914 104)⟩,⟨(R (R Z4072 u14 14) u32 32),Z7398,(R (R Z4072 u14 14) u32 32),(R (R Z4072 u14 14) u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4586 u127 127),(R Z7716 u116 116),(R u65 Z25 65)⟩,⟨(R u20 Z989 20),(R Z5301 u22 22),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2220,(R Z5857 u117 117),Z2220,Z2220⟩,⟨Z3355,Z6760,Z3355,Z3355⟩⟩,⟨⟨Z295,(R (R Z4807 u76 76) u91 91),Z295,Z295⟩,⟨(R u30 (R u26 Z1305 26) 30),(R (R (R Z5512 u29 29) u32 32) u93 93),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨(R Z2449 u109 109),Z6112,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3642,Z6887,Z3642,Z3642⟩⟩,⟨⟨(R Z491 u90 90),(R Z4896 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1763,(R Z5614 u32 32),Z1763,Z1763⟩,⟨(R u20 Z2673 20),Z6348,(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨Z3840,(R Z7133 u28 28),Z3840,Z3840⟩⟩,⟨⟨(R u71 Z740 71),(R Z5023 u14 14),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5781,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2956 121),(R Z6554 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z4318 u32 32) u91 91),Z7483,(R (R Z4318 u32 32) u91 91),(R (R Z4318 u32 32) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4646 u109 109) u127 127),(R Z7763 u28 28),(R u1 Z41 1)⟩,⟨Z1109,(R (R Z5434 u32 32) u91 91),Z1109,Z1109⟩,⟨Z2249,Z5968,Z2249,Z2249⟩,⟨Z3420,Z6793,Z3420,Z3420⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4828 u32 32) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1577 u29 29) u32 32),(R (R (R Z5543 u29 29) u93 93) u109 109),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨(R u104 Z2498 104),Z6188,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3712,(R Z6949 u28 28),Z3712,Z3712⟩⟩,⟨⟨Z548,(R (R (R Z4933 u14 14) u22 22) u117 117),Z548,Z548⟩,⟨(R u100 Z1853 100),(R (R Z5639 u32 32) u117 117),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u126 Z2818 126),(R Z6396 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3885,(R Z7192 u28 28),Z3885,Z3885⟩⟩,⟨⟨Z800,(R Z5044 u14 14),Z800,Z800⟩,⟨(R u104 (R u100 Z2068 100) 104),Z5799,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R u57 Z3022 57),Z6632,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R Z4365 u91 91) u127 127),(R Z7523 u28 28),(R (R Z4365 u91 91) u127 127),(R (R Z4365 u91 91) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4717 u117 117) u127 127),(R Z7849 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5468 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2279 100),(R Z6024 u116 116),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3470,Z6822,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z362 71),(R Z4862 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1659,(R (R (R Z5561 u29 29) u93 93) u109 109),Z1659,Z1659⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6254 u28 28),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3753,(R Z7043 u28 28),Z3753,Z3753⟩⟩,⟨⟨(R Z647 u109 109),(R (R (R Z4968 u14 14) u29 29) u93 93),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1895,Z5735,Z1895,Z1895⟩,⟨Z2850,Z6436,Z2850,Z2850⟩,⟨(R Z4023 u76 76),(R Z7246 u116 116),(R Z4023 u76 76),(R Z4023 u76 76)⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5219 u22 22) u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u121 Z2117 121),(R Z5817 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3107,Z6713,Z3107,Z3107⟩,⟨(R (R (R Z4406 u29 29) u93 93) u117 117),Z7581,(R (R (R Z4406 u29 29) u93 93) u117 117),(R (R (R Z4406 u29 29) u93 93) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4546,Z7627,(R u1 Z13 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5268 u22 22),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2188,Z5844,Z2188,Z2188⟩,⟨Z3323,(R Z6746 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4775 u22 22) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1212,(R (R Z5493 u91 91) u127 127),Z1212,Z1212⟩,⟨Z2404,Z6076,Z2404,Z2404⟩,⟨Z3574,Z6866,Z3574,Z3574⟩⟩,⟨⟨Z440,(R Z4884 u76 76),Z440,Z440⟩,⟨Z1743,(R (R (R Z5581 u29 29) u93 93) u117 117),Z1743,Z1743⟩,⟨Z2657,Z6318,Z2657,Z2657⟩,⟨Z3806,(R Z7093 u116 116),Z3806,Z3806⟩⟩,⟨⟨(R u7 Z710 7),(R Z5002 u14 14),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u104 Z1963 104),(R (R Z5767 u109 109) u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z2940 57),Z6512,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z4105 u14 14) u117 117),Z7412,(R (R Z4105 u14 14) u117 117),(R (R Z4105 u14 14) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4602,(R Z7732 u116 116),(R u65 Z29 65)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R Z5306 u22 22) u127 127),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2233,(R Z5863 u117 117),Z2233,Z2233⟩,⟨Z3375,Z6767,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R (R Z4813 u29 29) u32 32) u76 76) u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1359,(R (R (R Z5516 u29 29) u32 32) u93 93),Z1359,Z1359⟩,⟨(R (R Z2453 u109 109) u127 127),Z6128,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3649,(R Z6891 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z499,(R Z4901 u76 76),Z499,Z499⟩,⟨(R Z1789 u36 36),(R Z5618 u32 32),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u20 Z2681 20),Z6356,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3860,Z7154,Z3860,Z3860⟩⟩,⟨⟨(R u71 Z748 71),(R Z5027 u14 14),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u71 Z2016 71),(R (R Z5785 u117 117) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2960 121),(R Z6568 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4332 u91 91),Z7490,(R Z4332 u91 91),(R Z4332 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4667,(R Z7792 u116 116),(R u1 Z45 1)⟩,⟨Z1121,(R (R Z5438 u32 32) u91 91),Z1121,Z1121⟩,⟨Z2258,Z5980,Z2258,Z2258⟩,⟨Z3427,Z6802,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4835 u32 32) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R Z5548 u29 29) u93 93),(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R (R Z1602 u91 91) u93 93) u127 127)⟩,⟨(R u57 Z2512 57),Z6200,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3718,(R Z6961 u28 28),Z3718,Z3718⟩⟩,⟨⟨Z555,(R (R (R (R Z4952 u14 14) u29 29) u91 91) u93 93),Z555,Z555⟩,⟨(R u104 (R u100 Z1862 100) 104),(R (R Z5648 u32 32) u117 117),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨Z2827,Z6404,Z2827,Z2827⟩,⟨(R (R Z3976 u14 14) u76 76),Z7202,(R (R Z3976 u14 14) u76 76),(R (R Z3976 u14 14) u76 76)⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z5050 u14 14) u127 127),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u104 Z2072 104),(R Z5803 u117 117),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u57 Z3032 57),Z6652,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R Z4380 u29 29) u93 93),Z7535,(R (R Z4380 u29 29) u93 93),(R (R Z4380 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R (R Z4737 u14 14) u29 29) u76 76) u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5473 u91 91) u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2291 u76 76),Z6038,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3503,Z6832,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z366 71),(R Z4866 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u65 Z1689 65),(R (R (R (R Z5565 u29 29) u93 93) u109 109) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2605,Z6268,Z2605,Z2605⟩,⟨Z3759,(R Z7051 u116 116),Z3759,Z3759⟩⟩,⟨⟨Z679,(R (R (R Z4972 u14 14) u29 29) u93 93),Z679,Z679⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5747 u117 117),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6446,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨(R Z4032 u76 76),(R Z7253 u28 28),(R Z4032 u76 76),(R Z4032 u76 76)⟩⟩,⟨⟨Z864,(R (R (R Z5225 u22 22) u29 29) u93 93),Z864,Z864⟩,⟨Z2145,(R Z5825 u109 109),Z2145,Z2145⟩,⟨(R (R Z3123 u116 116) u128 128),Z6718,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,⟨(R (R Z4412 u29 29) u93 93),Z7587,(R (R Z4412 u29 29) u93 93),(R (R Z4412 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4562,Z7631,(R u1 Z17 1)⟩,⟨(R u20 Z973 20),(R (R Z5277 u22 22) u109 109),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2196,(R (R Z5849 u117 117) u127 127),Z2196,Z2196⟩,⟨Z3327,Z6751,Z3327,Z3327⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R Z4781 u22 22) u76 76),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1224,(R Z5501 u91 91),Z1224,Z1224⟩,⟨Z2413,Z6092,Z2413,Z2413⟩,⟨Z3610,Z6871,Z3610,Z3610⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z4888 u76 76) u127 127),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u100 Z1750 100),(R (R (R Z5585 u29 29) u93 93) u127 127),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2662 u116 116),Z6326,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3826,Z7103,Z3826,Z3826⟩⟩,⟨⟨(R u7 Z719 7),(R Z5015 u14 14),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1975,Z5772,Z1975,Z1975⟩,⟨(R u57 Z2947 57),Z6532,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R (R Z4200 u22 22) u29 29) u93 93),(R Z7421 u116 116),(R (R (R Z4200 u22 22) u29 29) u93 93),(R (R (R Z4200 u22 22) u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4614,(R Z7738 u28 28),(R u65 Z33 65)⟩,⟨(R Z1072 u117 117),(R (R (R (R Z5423 u29 29) u91 91) u93 93) u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2239,(R Z5868 u127 127),Z2239,Z2239⟩,⟨Z3384,Z6776,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R (R Z4818 u29 29) u76 76) u93 93) u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z5520 u29 29) u32 32) u93 93) u127 127),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6148,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3666,Z6895,Z3666,Z3666⟩⟩,⟨⟨Z517,(R (R (R (R Z4923 u14 14) u22 22) u29 29) u93 93),Z517,Z517⟩,⟨(R u100 Z1797 100),(R (R Z5625 u32 32) u109 109),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6368,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3866,(R Z7168 u116 116),Z3866,Z3866⟩⟩,⟨⟨Z758,(R (R Z5033 u14 14) u109 109),Z758,Z758⟩,⟨(R u71 Z2022 71),(R Z5790 u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2964 121),Z6588,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4343 u91 91),(R Z7499 u116 116),(R Z4343 u91 91),(R Z4343 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4689 u127 127),Z7822,(R u65 Z65 65)⟩,⟨(R Z1127 u94 94),(R Z5455 u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2267 u36 36),(R Z5992 u28 28),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3437,Z6807,Z3437,Z3437⟩⟩,⟨⟨Z334,(R Z4853 u76 76),Z334,Z334⟩,⟨Z1637,(R (R Z5552 u29 29) u93 93),Z1637,Z1637⟩,⟨(R u57 Z2521 57),Z6224,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3727,(R (R Z6999 u28 28) u116 116),Z3727,Z3727⟩⟩,⟨⟨Z564,(R (R (R Z4958 u14 14) u91 91) u109 109),Z564,Z564⟩,⟨Z1874,Z5715,Z1874,Z1874⟩,⟨Z2831,Z6416,Z2831,Z2831⟩,⟨(R (R (R Z3995 u29 29) u76 76) u93 93),(R Z7213 u116 116),(R (R (R Z3995 u29 29) u76 76) u93 93),(R (R (R Z3995 u29 29) u76 76) u93 93)⟩⟩,⟨⟨(R u1 Z817 1),(R Z5054 u14 14),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 Z2080 104),Z5808,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u121 Z3047 121),(R Z6668 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨(R (R (R Z4391 u29 29) u93 93) u109 109),(R Z7550 u116 116),(R (R (R Z4391 u29 29) u93 93) u109 109),(R (R (R Z4391 u29 29) u93 93) u109 109)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4742 u14 14) u76 76),Z141,Z141⟩,⟨(R u71 Z1165 71),(R Z5479 u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6046,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3517,Z6838,Z3517,Z3517⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4870 u76 76),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u65 Z1703 65),(R (R Z5569 u29 29) u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2611,(R Z6288 u116 116),Z2611,Z2611⟩,⟨Z3775,Z7069,Z3775,Z3775⟩⟩,⟨⟨Z687,(R (R (R Z4976 u14 14) u29 29) u93 93),Z687,Z687⟩,⟨Z1931,Z5754,Z1931,Z1931⟩,⟨(R (R Z2877 u117 117) u127 127),Z6460,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4042 u76 76),Z7262,(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩,⟨⟨Z909,(R (R (R Z5229 u22 22) u29 29) u93 93),Z909,Z909⟩,⟨(R Z2160 u58 58),(R (R Z5831 u109 109) u127 127),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3205 126),(R Z6729 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩,⟨(R (R (R Z4419 u29 29) u93 93) u127 127),(R Z7591 u28 28),(R (R (R Z4419 u29 29) u93 93) u127 127),(R (R (R Z4419 u29 29) u93 93) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4573 u117 117),(R Z7690 u28 28),(R u65 Z21 65)⟩,⟨(R u20 Z980 20),(R (R Z5281 u22 22) u117 117),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2210,(R Z5853 u117 117),Z2210,Z2210⟩,⟨Z3341,Z6755,Z3341,Z3341⟩⟩,⟨⟨Z290,(R (R Z4803 u76 76) u91 91),Z290,Z290⟩,⟨(R Z1233 u84 84),(R (R (R Z5505 u91 91) u117 117) u127 127),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2427,Z6102,Z2427,Z2427⟩,⟨Z3632,(R Z6883 u116 116),Z3632,Z3632⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4892 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u100 Z1754 100),(R (R Z5609 u32 32) u109 109),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2667,Z6340,Z2667,Z2667⟩,⟨Z3830,(R Z7126 u116 116),Z3830,Z3830⟩⟩,⟨⟨(R u7 Z725 7),(R Z5019 u14 14),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u7 Z1993 7),Z5777,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2951 121),(R Z6542 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4240 u22 22) u117 117),(R Z7447 u28 28),(R (R Z4240 u22 22) u117 117),(R (R Z4240 u22 22) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4633 u109 109) u117 117),(R (R Z7752 u28 28) u116 116),(R u1 Z37 1)⟩,⟨Z1103,(R (R (R Z5428 u29 29) u91 91) u93 93),Z1103,Z1103⟩,⟨Z2243,Z5956,Z2243,Z2243⟩,⟨Z3390,(R Z6783 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R (R Z4822 u29 29) u76 76) u93 93) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z5536 u29 29) u93 93),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2487,Z6172,Z2487,Z2487⟩,⟨Z3677,Z6900,Z3677,Z3677⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4928 u14 14) u22 22),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u100 Z1846 100),(R (R Z5629 u32 32) u109 109),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u126 Z2812 126),Z6380,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3881,Z7185,Z3881,Z3881⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z5038 u14 14) u117 117),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u104 Z2059 104),(R (R Z5795 u109 109) u127 127),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z3018,Z6608,Z3018,Z3018⟩,⟨(R (R Z4353 u91 91) u117 117),Z7515,(R (R Z4353 u91 91) u117 117),(R (R Z4353 u91 91) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4704,(R Z7830 u116 116),(R u65 Z69 65)⟩,⟨(R u7 Z1135 7),(R Z5461 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2271,Z6008,Z2271,Z2271⟩,⟨Z3445,Z6814,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z339 7),(R Z4857 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5557 u29 29) u93 93),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2542 121),Z6240,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3735,Z7038,Z3735,Z3735⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R (R Z4962 u14 14) u91 91) u117 117),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1885,(R Z5724 u127 127),Z1885,Z1885⟩,⟨Z2838,Z6424,Z2838,Z2838⟩,⟨(R Z4010 u76 76),Z7223,(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5213 u22 22) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u57 Z2091 57),(R Z5812 u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6704 u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,⟨(R (R Z4401 u29 29) u93 93),(R Z7564 u116 116),(R (R Z4401 u29 29) u93 93),(R (R Z4401 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z4746 u14 14) u76 76),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u71 Z1172 71),(R (R Z5483 u91 91) u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u126 Z2388 126),Z6054,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3524,(R Z6844 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z398 1),(R Z4874 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1730,(R (R (R Z5573 u29 29) u93 93) u117 117),Z1730,Z1730⟩,⟨Z2620,Z6298,Z2620,Z2620⟩,⟨Z3782,(R Z7080 u116 116),Z3782,Z3782⟩⟩,⟨⟨Z696,(R (R Z4982 u14 14) u32 32),Z696,Z696⟩,⟨(R u104 Z1951 104),Z5758,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6480,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨(R (R Z4062 u14 14) u91 91),(R Z7292 u116 116),(R (R Z4062 u14 14) u91 91),(R (R Z4062 u14 14) u91 91)⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5233 u22 22) u29 29) u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2166,(R (R Z5836 u109 109) u127 127),Z2166,Z2166⟩,⟨(R (R Z3232 u61 61) u64 64),Z6734,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,⟨(R Z4434 u32 32),(R Z7596 u28 28),(R Z4434 u32 32),(R Z4434 u32 32)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33158 ok33158)
