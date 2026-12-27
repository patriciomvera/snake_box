import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s23865 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954848889621086236) (lf 90117) (lf 90117)) (node (lf 4228259887) (lf 1080980466318393428) (lf 4228259887) (lf 4228259887)) (lf 48934106603545) (lf 3162407)) (node (node (lf 112711552835717) (lf 819240) (lf 112711552835717) (lf 112711552835717)) (node (lf 12752076954) (lf 131956831289446) (lf 12752076954) (lf 12752076954)) (lf 123160269340830) (lf 3408225)) (node (node (lf 84022336846697872777953286) (lf 136350985551916) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15503843529) (lf 6124985642184786214924) (lf 15503843529) (lf 15503843529)) (lf 7315497005) (lf 819207)) (node (node (lf 15100780689) (lf 918844282260521032) (lf 15100780689) (lf 15100780689)) (node (lf 14966972619) (lf 7969786158045244817434) (lf 14966972619) (lf 14966972619)) (lf 16712130745) (lf 737304))) (node (node (node (lf 1335443) (lf 10469720092) (lf 1335443) (lf 1335443)) (node (lf 16040452263) (lf 136353669906516) (lf 16040452263) (lf 16040452263)) (lf 66526426767385) (lf 3522861)) (node (node (lf 1433759) (lf 9150449846254446313516) (lf 1433759) (lf 1433759)) (node (lf 1581121) (lf 7969624018563054534664) (lf 1581121) (lf 1581121)) (lf 1859683) (lf 3441003)) (node (node (lf 10330573011789929414664) (lf 963870382527004726) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 14564270277) (lf 828753600296828940) (lf 14564270277) (lf 14564270277)) (lf 131407076245678) (lf 131948911853592)) (node (node (lf 11476983971) (lf 1117002666804543560) (lf 11476983971) (lf 11476983971)) (node (lf 5839167571) (lf 828759099868315690) (lf 5839167571) (lf 5839167571)) (lf 2105565) (lf 16643981336))) (node (node (node (lf 1220741) (lf 1008900880973791272) (lf 1220741) (lf 1220741)) (node (lf 864788446912544912) (lf 9150666042126304673878) (lf 864788446912544912) (lf 864788446912544912)) (lf 52232909840411) (lf 3490121)) (node (node (lf 1450129) (lf 8265096202707324796972) (lf 1450129) (lf 1450129)) (node (lf 1614019) (lf 7231799291609604079624) (lf 1614019) (lf 1614019)) (lf 15504007335) (lf 3375481)) (node (node (lf 10478164998020038606860) (lf 109964048269376) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 927853687049044106) (lf 828753600833699860) (lf 927853687049044106) (lf 927853687049044106)) (lf 1007715) (lf 105559827677208)) (node (node (lf 126456052375714) (lf 963882477154910284) (lf 126456052375714) (lf 126456052375714)) (node (lf 102762974726246480931749908) (lf 972881985465417790) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3211529) (lf 8855211860285916020764))) (node (node (node (lf 221195) (lf 1117004865827602472) (lf 221195) (lf 221195)) (node (lf 101717107859607) (lf 1035951066443448416) (lf 101717107859607) (lf 101717107859607)) (lf 15101305045) (lf 3359063)) (node (node (lf 46730922074117) (lf 8855446056262632734764) (lf 46730922074117) (lf 46730922074117)) (node (lf 112713432342723) (lf 855785093397463048) (lf 112713432342723) (lf 112713432342723)) (lf 16644882632) (lf 3383707)) (node (node (lf 6375596055) (lf 12885639232) (lf 6375596055) (lf 6375596055)) (node (lf 121509793800333) (lf 7969759134248457289750) (lf 121509793800333) (lf 121509793800333)) (lf 7986798647) (lf 1008922871206674456)) (node (node (lf 1417261) (lf 8855473095452583051340) (lf 1417261) (lf 1417261)) (lf 12618104419557713788950) (lf 3326223) (lf 864776897476165660)))) (node (node (node (node (lf 155659) (lf 9150539909450900865052) (lf 155659) (lf 155659)) (node (lf 7449468971) (lf 9150593983432754987092) (lf 7449468971) (lf 7449468971)) (lf 66526426882121) (lf 3309863)) (node (node (lf 7527046280383705464964) (lf 16107044904) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4094009373) (lf 136355548954736) (lf 4094009373) (lf 4094009373)) (lf 1843297) (lf 3514795)) (node (node (lf 84023517546408279781031942) (lf 7822320307239519846454) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 117661570236610) (lf 7010429357724455305228) (lf 117661570236610) (lf 117661570236610)) (lf 131957301805228) (lf 1138794)) (node (node (lf 123155906789520) (lf 8265096218100487585864) (lf 123155906789520) (lf 123155906789520)) (node (lf 16040845519) (lf 7969786164642314584102) (lf 16040845519) (lf 16040845519)) (lf 16711884985) (lf 15033171992))) (node (node (node (lf 872488965) (lf 123155772080156) (lf 872488965) (lf 872488965)) (node (lf 62125695672361) (lf 1117010363385856086) (lf 62125695672361) (lf 62125695672361)) (lf 119311441764553) (lf 3309885)) (node (node (lf 1187857) (lf 900814490185564204) (lf 1187857) (lf 1187857)) (node (lf 175926223011888) (lf 6493920521460625080328) (lf 175926223011888) (lf 175926223011888)) (lf 15504007363) (lf 3285391)) (node (node (lf 10404098780955983101962) (lf 1008906378800791606) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 14564270217) (lf 882806691430170636) (lf 14564270217) (lf 14564270217)) (lf 1657386792662171696) (lf 954857684640038936)) (node (node (lf 1417349) (lf 9150666034429723279432) (lf 1417349) (lf 1417349)) (node (lf 6107619411) (lf 101166881570864) (lf 6107619411) (lf 6107619411)) (lf 17249018081) (lf 1008892084880736284))) (node (node (node (lf 188423) (lf 1008911876090232872) (lf 188423) (lf 188423)) (node (lf 1080969475564880016) (lf 15033172058) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 104576584816600607743361050) (lf 3457357)) (node (node (lf 1812127763) (lf 9150539918246993887276) (lf 1812127763) (lf 1812127763)) (node (lf 1663171) (lf 8781325793804024987656) (lf 1663171) (lf 1663171)) (lf 1892519) (lf 3473785)) (node (node (lf 14832345243) (lf 112163071557696) (lf 14832345243) (lf 14832345243)) (node (lf 44535388921925) (lf 855785094202769428) (lf 44535388921925) (lf 44535388921925)) (lf 111830139851395718072385586) (lf 954873077803057176)) (node (node (lf 162730942472230) (lf 1080976068271882316) (lf 162730942472230) (lf 162730942472230)) (node (lf 117112149942421) (lf 107764488208452) (lf 117112149942421) (lf 117112149942421)) (lf 3326217) (lf 7822239228152575868956))) (node (node (node (lf 1269899) (lf 116555346772008) (lf 1269899) (lf 1269899)) (node (lf 1107989974287311014) (lf 15033253984) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 14832803997) (lf 3277145)) (node (node (lf 10537312389) (lf 94565114347564) (lf 10537312389) (lf 10537312389)) (node (lf 112713432342661) (lf 999900281473581064) (lf 112713432342661) (lf 112713432342661)) (lf 109412288176133265261609002) (lf 918844284475113544)) (node (node (lf 1564831) (lf 1035933474257403968) (lf 1564831) (lf 1564831)) (node (lf 1062962225558880396) (lf 882806692101259286) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16712130743) (lf 14227767320)) (node (node (lf 11068532865974057410572) (lf 13691076684) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 16577667287) (lf 3293463) (lf 900805693421453340)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855401011470265925660) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879702699) (lf 14227898452) (lf 11879702699) (lf 11879702699)) (lf 66526963769429) (lf 3457321)) (node (node (lf 647199) (lf 7379562415175108132908) (lf 647199) (lf 647199)) (node (lf 35738356211743) (lf 792714906532446228) (lf 35738356211743) (lf 35738356211743)) (lf 1585320401457315920) (lf 3424613)) (node (node (lf 117659959222418) (lf 8265060179407863906358) (lf 117659959222418) (lf 117659959222418)) (node (lf 126458200178882) (lf 7969660049559096819724) (lf 126458200178882) (lf 126458200178882)) (lf 110620845065368920025317422) (lf 864776894657298456)) (node (node (lf 123158188490896) (lf 8265105225299742343240) (lf 123158188490896) (lf 123158188490896)) (node (lf 62128917192781) (lf 101166210482214) (lf 62128917192781) (lf 62128917192781)) (lf 1007725) (lf 136347495727128))) (node (node (node (lf 4630618117) (lf 126454307012636) (lf 4630618117) (lf 4630618117)) (node (lf 91882494582086001678942224) (lf 123159664394326) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 136903762043081) (lf 3408193)) (node (node (lf 3288473609) (lf 7896125292435443646508) (lf 3288473609) (lf 3288473609)) (node (lf 12953575601) (lf 7969660047360073564168) (lf 12953575601) (lf 12953575601)) (lf 1603345246266892386) (lf 3408241)) (node (node (lf 10537361555) (lf 1035927976699265078) (lf 10537361555) (lf 10537361555)) (node (lf 14564270217) (lf 7969903243938975268876) (lf 14564270217) (lf 14564270217)) (lf 141303419363505) (lf 94565113888792)) (node (node (lf 30239724216359) (lf 8265096220299510841420) (lf 30239724216359) (lf 30239724216359)) (node (lf 14430134467) (lf 7969876242132420296752) (lf 14430134467) (lf 14430134467)) (lf 17248821441) (lf 7527046286976412385308))) (node (node (node (lf 79790579942186610048679940) (lf 918844280247222312) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1507476) (lf 126450951569498) (lf 1507476) (lf 1507476)) (lf 6241869901) (lf 3244369)) (node (node (lf 14161191059) (lf 8855401020266358947884) (lf 14161191059) (lf 14161191059)) (node (lf 15235375299) (lf 7010510420318724866056) (lf 15235375299) (lf 15235375299)) (lf 16040911015) (lf 3219847)) (node (node (lf 14832345237) (lf 116561118134336) (lf 14832345237) (lf 14832345237)) (node (lf 59928820162629) (lf 882786896194338836) (lf 59928820162629) (lf 59928820162629)) (lf 16510632146) (lf 1117002666804314136)) (node (node (lf 1400875) (lf 1008918473831350348) (lf 1400875) (lf 1400875)) (node (lf 990910679573217476) (lf 122058139484240) (lf 990910679573217476) (lf 990910679573217476)) (lf 3260685) (lf 819740900799725596))) (node (node (node (lf 42334217805837) (lf 14362001448) (lf 42334217805837) (lf 42334217805837)) (node (lf 12953526455) (lf 15435874404) (lf 12953526455) (lf 12953526455)) (lf 53332690034767) (lf 3473755)) (node (node (lf 954848892909928580) (lf 1035922479409578028) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7822338331541218279556) (lf 882780299124572168) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7315742821) (lf 1117004867103031372)) (node (node (lf 14966579355) (lf 126456722931776) (lf 14966579355) (lf 14966579355)) (node (lf 1695823) (lf 882787995705966614) (lf 1695823) (lf 1695823)) (lf 1117028512710705334) (lf 1035945568885194776)) (node (node (lf 15906218155) (lf 963886875201421396) (lf 15906218155) (lf 15906218155)) (lf 14430134423) (lf 3195163) (lf 7822338307344378200092)))) (node (node (node (node (lf 1597573) (lf 85768618590236) (lf 1597573) (lf 1597573)) (node (lf 11745452199) (lf 1117009263874359380) (lf 11745452199) (lf 11745452199)) (lf 66526426865689) (lf 3326251)) (node (node (lf 1433745) (lf 8265006130714777223212) (lf 1433745) (lf 1433745)) (node (lf 106115691372703) (lf 5460866824533992112136) (lf 106115691372703) (lf 106115691372703)) (lf 17248821471) (lf 3359079)) (node (node (lf 48929945346069) (lf 9150539923744552026166) (lf 48929945346069) (lf 48929945346069)) (node (lf 48933166948361) (lf 7231799293808627335180) (lf 48933166948361) (lf 48933166948361)) (lf 131957436235982) (lf 10469212184)) (node (node (lf 6644097059) (lf 13422510152) (lf 6644097059) (lf 6644097059)) (node (lf 101553310987325458780586000) (lf 7969876236634862157862) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 892989) (lf 131948912394264))) (node (node (node (lf 1122437) (lf 131951865233436) (lf 1122437) (lf 1122437)) (node (lf 132504104607919) (lf 1035945569153761366) (lf 132504104607919) (lf 132504104607919)) (lf 136904298930377) (lf 3547567)) (node (node (lf 1187981) (lf 9150503889449974857772) (lf 1187981) (lf 1187981)) (node (lf 17248559281) (lf 6272568599774962565128) (lf 17248559281) (lf 17248559281)) (lf 13208400242012121219110) (lf 3539313)) (node (node (lf 15944730714125) (lf 12214681654) (lf 15944730714125) (lf 15944730714125)) (node (lf 58829979607107) (lf 7010438369321756573716) (lf 58829979607107) (lf 58829979607107)) (lf 958547) (lf 100062269456408)) (node (node (lf 88859811120685952419553286) (lf 8855392030659290234956) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 51133264076869) (lf 8781623053369664536624) (lf 51133264076869) (lf 51133264076869)) (lf 3449251) (lf 8264916049926136627228))) (node (node (node (lf 9664798852) (lf 954875276826345512) (lf 9664798852) (lf 9664798852)) (node (lf 65425170161687) (lf 868442) (lf 65425170161687) (lf 65425170161687)) (lf 6510321693) (lf 3424597)) (node (node (lf 945840594210685075) (lf 1080958476085837868) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 55531042054213) (lf 828759097586614280) (lf 55531042054213) (lf 55531042054213)) (lf 16711999689) (lf 3441021)) (node (node (lf 2080595991) (lf 117660629778496) (lf 2080595991) (lf 2080595991)) (node (lf 100344827939107644646129676) (lf 8191327227616722354196) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2023543) (lf 112156897542168)) (node (node (lf 11745468587) (lf 1080976068271964236) (lf 11745468587) (lf 11745468587)) (lf 990910679573102740) (lf 3211535) (lf 864776896402423836))) (node (node (node (lf 95118293082253) (lf 1080987063388209192) (lf 95118293082253) (lf 95118293082253)) (node (lf 136352328261814) (lf 1117024657037197412) (lf 136352328261814) (lf 136352328261814)) (lf 123710025162959) (lf 3277151)) (node (node (lf 47830836387863) (lf 1116987273641803820) (lf 47830836387863) (lf 47830836387863)) (node (lf 954875284611965060) (lf 8191327221019652587528) (lf 954875284611965060) (lf 954875284611965060)) (lf 7584194637) (lf 1138778)) (node (node (lf 12953313437) (lf 131954281152576) (lf 12953313437) (lf 12953313437)) (node (lf 6375989323) (lf 8191264178321450680342) (lf 6375989323) (lf 6375989323)) (lf 1693419988264583256) (lf 123151745499160)) (node (node (lf 1062946280693907596) (lf 117661971955796) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1777753) (lf 3391773) (lf 8855355975473992138780))))) (node (node (node (node (node (lf 155653) (lf 8486457122796149047324) (lf 155653) (lf 155653)) (node (lf 7449485359) (lf 1117009263874228308) (lf 7449485359) (lf 7449485359)) (lf 53332287348809) (lf 3211559)) (node (node (lf 112711552966797) (lf 15435874344) (lf 112711552966797) (lf 112711552966797)) (node (lf 1392794) (lf 136354877866086) (lf 1392794) (lf 1392794)) (lf 123160269275294) (lf 3440993)) (node (node (lf 84023517438318590189256710) (lf 7379562420672666271798) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 15503909065) (lf 6272559594774731063308) (lf 15503909065) (lf 15503909065)) (lf 16175177933) (lf 819211)) (node (node (lf 15101075613) (lf 9150503904843137646664) (lf 15101075613) (lf 15101075613)) (node (lf 16040714443) (lf 855785094605422618) (lf 16040714443) (lf 16040714443)) (lf 17249018073) (lf 123152013983768))) (node (node (node (lf 1597587) (lf 1008892085149630492) (lf 1597587) (lf 1597587)) (node (lf 16040583343) (lf 1008923970718351446) (lf 16040583343) (lf 16040583343)) (lf 103971162662587912732344344) (lf 3178801)) (node (node (lf 1695903) (lf 105564659515436) (lf 1695903) (lf 1695903)) (node (lf 1441187619047702576) (lf 5534689829625983565832) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 6913040483) (lf 3457387)) (node (node (lf 1261056275853262856) (lf 8855401025763917086774) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1646789) (lf 7969741114352389636108) (lf 1646789) (lf 1646789)) (lf 1974385) (lf 327704)) (node (node (lf 15235080355) (lf 13422592072) (lf 15235080355) (lf 15235080355)) (node (lf 6107603027) (lf 855785096081817648) (lf 6107603027) (lf 6107603027)) (lf 1941725) (lf 774704900767809564))) (node (node (node (lf 13221666949) (lf 1116987273641295912) (lf 13221666949) (lf 13221666949)) (node (lf 1080969475564880044) (lf 131955757547606) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 104576584825608357357961290) (lf 3195211)) (node (node (lf 1204243) (lf 954857685714108460) (lf 1204243) (lf 1204243)) (node (lf 13624713411) (lf 7453160220494521352200) (lf 13624713411) (lf 13624713411)) (lf 1958119) (lf 3408249)) (node (node (lf 85837127663780156267462668) (lf 8265060184905422045248) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 113263389532298) (lf 7969741118750436147220) (lf 113263389532298) (lf 113263389532298)) (lf 1007699) (lf 1080969471201902616)) (node (node (lf 126456052433063) (lf 117661435084876) (lf 126456052433063) (lf 126456052433063)) (node (lf 102762974726248130400518164) (lf 999903583229689918) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3227913) (lf 9150359765465805717532))) (node (node (node (lf 352267) (lf 13690830888) (lf 352267) (lf 352267)) (node (lf 135802102669463) (lf 15033204832) (lf 135802102669463) (lf 135802102669463)) (lf 15101305037) (lf 3424599)) (node (node (lf 10537312403) (lf 9150593961442522431532) (lf 10537312403) (lf 10537312403)) (node (lf 117111478853827) (lf 882806691161735176) (lf 117111478853827) (lf 117111478853827)) (lf 16644964552) (lf 1138712)) (node (node (lf 6375858207) (lf 1008911876358930496) (lf 6375858207) (lf 6375858207)) (node (lf 130305886822541) (lf 828759098526138390) (lf 130305886822541) (lf 130305886822541)) (lf 7986667575) (lf 116554944118808)) (node (node (lf 33538393350187) (lf 126457528238156) (lf 33538393350187) (lf 33538393350187)) (lf 14564384979) (lf 3162391) (lf 9150449837458353291292)))) (node (node (node (node (lf 286731) (lf 116558702215196) (lf 286731) (lf 286731)) (node (lf 4228243495) (lf 123159530176596) (lf 4228243495) (lf 4228243495)) (lf 48934106505241) (lf 3326247)) (node (node (lf 7527046286980775231620) (lf 16643981352) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1423172670715166748) (lf 747672313188892680) (lf 1423172670715166748) (lf 1423172670715166748)) (lf 53332690018385) (lf 3539297)) (node (node (lf 118209782145171) (lf 8265042165009354391606) (lf 118209782145171) (lf 118209782145171)) (node (lf 126457663258818) (lf 7231790286609372577804) (lf 126457663258818) (lf 126457663258818)) (lf 1957999) (lf 16643981319)) (node (node (lf 123158188507292) (lf 8486457146985404858440) (lf 123158188507292) (lf 123158188507292)) (node (lf 62127843434573) (lf 855785095410728998) (lf 62127843434573) (lf 62127843434573)) (lf 1153058410315055288) (lf 126450683117592))) (node (node (node (lf 1409359877) (lf 1035913683048103964) (lf 1409359877) (lf 1409359877)) (node (lf 62126769446957) (lf 14362034262) (lf 62126769446957) (lf 62126769446957)) (lf 136903762043093) (lf 3277119)) (node (node (lf 1140957193) (lf 900814490588217388) (lf 1140957193) (lf 1140957193)) (node (lf 106115691389105) (lf 828743704423596040) (lf 106115691389105) (lf 106115691389105)) (lf 15504007331) (lf 3309935)) (node (node (lf 85232590831888008332066826) (lf 8486511180285328752694) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1646729) (lf 909828289194442764) (lf 1646729) (lf 1646729)) (lf 1657386792527724592) (lf 963864884028997656)) (node (node (lf 11544051844) (lf 131954818023496) (lf 11544051844) (lf 11544051844)) (node (lf 14430150867) (lf 972878686393663536) (lf 14430150867) (lf 14430150867)) (lf 17249018049) (lf 85768618180636))) (node (node (node (lf 319495) (lf 105559827677224) (lf 319495) (lf 319495)) (node (lf 1080969475564863632) (lf 7114358874) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 1810525) (lf 3490125)) (node (node (lf 5570224147) (lf 116559775957036) (lf 5570224147) (lf 5570224147)) (node (lf 1728707) (lf 7969687068957837836296) (lf 1728707) (lf 1728707)) (lf 16040911075) (lf 3506553)) (node (node (lf 86322065875085) (lf 8265096213702441074752) (lf 86322065875085) (lf 86322065875085)) (node (lf 44535388921869) (lf 972878684514615316) (lf 44535388921869) (lf 44535388921869)) (lf 2023651) (lf 963880277192015896)) (node (node (lf 162730472685576) (lf 1117004865827717196) (lf 162730472685576) (lf 162730472685576)) (node (lf 121510599237781) (lf 111063023091786) (lf 121510599237781) (lf 121510599237781)) (lf 3178765) (lf 7896026204447548293148))) (node (node (node (lf 1400971) (lf 1117009263874179112) (lf 1400971) (lf 1400971)) (node (lf 1107989974287310998) (lf 131956428636256) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 14832738461) (lf 3359067)) (node (node (lf 117108525670533) (lf 1080958476085919788) (lf 117108525670533) (lf 117108525670533)) (node (lf 117111478853765) (lf 1071957875511640072) (lf 117111478853765) (lf 117111478853765)) (lf 109412288167125515646877738) (lf 13422911560)) (node (node (lf 1826975) (lf 1080969471202197568) (lf 1826975) (lf 1826975)) (node (lf 1062970472097464460) (lf 972878684648833046) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16577781975) (lf 117653784674328)) (node (node (lf 11879686315) (lf 131955086458956) (lf 11879686315) (lf 11879686315)) (lf 14564384919) (lf 3490073) (lf 8486403079600620503068)))) (node (node (node (node (lf 1138821) (lf 9150548916650155622428) (lf 1138821) (lf 1138821)) (node (lf 11879702695) (lf 1035944469642133588) (lf 11879702695) (lf 11879702695)) (lf 53332287332377) (lf 3522857)) (node (node (lf 81605370723245044590002182) (lf 7527136367765052981292) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1432179319744348190) (lf 792716006044074006) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 1585320401323098192) (lf 3457381)) (node (node (lf 117659959279767) (lf 918834386253217846) (lf 117659959279767) (lf 117659959279767)) (node (lf 1646665) (lf 8191020978444014092300) (lf 1646665) (lf 1646665)) (lf 13503521126143666798638) (lf 954848888546885656)) (node (node (lf 1335331) (lf 963880278131654728) (lf 1335331) (lf 1335331)) (node (lf 62127843418129) (lf 972878685722574886) (lf 62127843418129) (lf 62127843418129)) (lf 1007709) (lf 819224))) (node (node (node (lf 4630683653) (lf 1080949679992946716) (lf 4630683653) (lf 4630683653)) (node (lf 91882494649641645491159056) (lf 1080981565830103126) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 123709622493385) (lf 3440961)) (node (node (lf 5435957257) (lf 8265060173910305767468) (lf 5435957257) (lf 5435957257)) (node (lf 17248559295) (lf 8191020976244990836744) (lf 17248559295) (lf 17248559295)) (lf 1603345245797105732) (lf 3441009)) (node (node (lf 10671579283) (lf 12214632502) (lf 10671579283) (lf 10671579283)) (node (lf 1663051) (lf 6272568606372032331796) (lf 1663051) (lf 1663051)) (lf 17248952497) (lf 1080958476085461016)) (node (node (lf 56628540153895) (lf 954875277900152908) (lf 56628540153895) (lf 56628540153895)) (node (lf 14430134419) (lf 7969903263730184568880) (lf 14430134419) (lf 14430134419)) (lf 1157561459784024256) (lf 7822194192156302082076))) (node (node (node (lf 79791760533807327459983364) (lf 954873077803057192) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1499191) (lf 15435874394) (lf 1499191) (lf 1499191)) (lf 6241869853) (lf 3342673)) (node (node (lf 10403111059) (lf 117659287601196) (lf 10403111059) (lf 10403111059)) (node (lf 1613893) (lf 7969741112153366380552) (lf 1613893) (lf 1613893)) (lf 16577781927) (lf 3375485)) (node (node (lf 14832345229) (lf 963875879414054976) (lf 14832345229) (lf 14832345229)) (node (lf 44535388872717) (lf 909808493958610964) (lf 44535388872717) (lf 44535388872717)) (lf 991349) (lf 13422362648)) (node (node (lf 10994466657705893576714) (lf 123158993305676) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 990910679573217428) (lf 3293453) (lf 100066027552796))) (node (node (node (lf 80999653353768227677749252) (lf 123151745499176) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16711622839) (lf 131948912394340) (lf 16711622839) (lf 16711622839)) (lf 53332690034719) (lf 3490139)) (node (node (lf 1237015) (lf 8855473077860397006892) (lf 1237015) (lf 1237015)) (node (lf 918844288368394372) (lf 909801896888844296) (lf 918844288368394372) (lf 918844288368394372)) (lf 7315742797) (lf 116555346771979)) (node (node (lf 12819095703) (lf 1116998268758081600) (lf 12819095703) (lf 12819095703)) (node (lf 5436465227) (lf 7969876227838769135638) (lf 5436465227) (lf 5436465227)) (lf 2039929) (lf 117654858416152)) (node (node (lf 11879686285) (lf 963886875604074580) (lf 11879686285) (lf 11879686285)) (lf 16577716439) (lf 3277083) (lf 918820092602056732)))) (node (node (node (node (lf 1204363) (lf 85769021243420) (lf 1204363) (lf 1204363)) (node (lf 12819226795) (lf 14227947604) (lf 12819226795) (lf 12819226795)) (lf 66526963769417) (lf 3391789)) (node (node (lf 1695889) (lf 864785693166534700) (lf 1695889) (lf 1695889)) (node (lf 12819292335) (lf 7231754255613330292744) (lf 12819292335) (lf 12819292335)) (lf 15101305049) (lf 3457383)) (node (node (lf 48929945346057) (lf 116560447045686) (lf 48929945346057) (lf 48929945346057)) (node (lf 48933703852041) (lf 7453160222693544607756) (lf 48933703852041) (lf 48933703852041)) (lf 131957436235950) (lf 94560953106456)) (node (node (lf 1368227) (lf 8855446071655795523656) (lf 1368227) (lf 1368227)) (node (lf 101553901283135817486237712) (lf 7969903258232626429990) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 761917) (lf 868376))) (node (node (node (lf 10000375941) (lf 136349911810076) (lf 10000375941) (lf 10000375941)) (node (lf 106114751766673) (lf 8855473100950141190230) (lf 106114751766673) (lf 106114751766673)) (lf 1008925627905638600) (lf 3178821)) (node (node (lf 11879456909) (lf 112161729380396) (lf 11879456909) (lf 11879456909)) (node (lf 1153027620231119024) (lf 6493929528659879837704) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1612353544697692198) (lf 3359091)) (node (node (lf 33537051025421) (lf 131953610063926) (lf 33537051025421) (lf 33537051025421)) (node (lf 99739700883462732043010058) (lf 7453160227091591118868) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1007735) (lf 12214255640)) (node (node (lf 88859811120685952352403462) (lf 9150539935839179931724) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933972254741) (lf 882809992917844030) (lf 48933972254741) (lf 48933972254741)) (lf 3482023) (lf 774704904525938716))) (node (node (node (lf 109960827576452) (lf 112156226453544) (lf 109960827576452) (lf 109960827576452)) (node (lf 11437512780695877238806) (lf 1117024657037197402) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 6241820749) (lf 3473749)) (node (node (lf 1220629) (lf 1116987273641672748) (lf 1220629) (lf 1220629)) (node (lf 55531042086981) (lf 7231916385199915925512) (lf 55531042086981) (lf 55531042086981)) (lf 16712081609) (lf 3473789)) (node (node (lf 4228112411) (lf 1008911876090445888) (lf 4228112411) (lf 4228112411)) (node (lf 100344827939109294114897932) (lf 8781623037976501747732) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 8121147495) (lf 112157300195352)) (node (node (lf 11611234467) (lf 1117004865827799116) (lf 11611234467) (lf 11611234467)) (lf 1761367) (lf 3244303) (lf 8265006121918684200988))) (node (node (node (lf 112711552868493) (lf 1117015860944044072) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819194011) (lf 16107044964) (lf 12819194011) (lf 12819194011)) (lf 123710025162911) (lf 3318163)) (node (node (lf 47832447000599) (lf 11543593004) (lf 47832447000599) (lf 47832447000599)) (node (lf 14430052547) (lf 8781623031379431981064) (lf 14430052547) (lf 14430052547)) (lf 7584194605) (lf 7114358791)) (node (node (lf 15100797085) (lf 136352327729216) (lf 15100797085) (lf 15100797085)) (node (lf 7449731147) (lf 8781623039076013375510) (lf 7449731147) (lf 7449731147)) (lf 206716307144792) (lf 6711623704)) (node (node (lf 1433647) (lf 1008922871206723668) (lf 1433647) (lf 1433647)) (lf 53332287348821) (lf 3440925) (lf 112160655638556))))) (node (node (node (node (node (lf 286725) (lf 954848890023739420) (lf 286725) (lf 286725)) (node (lf 3154468903) (lf 14227816532) (lf 3154468903) (lf 3154468903)) (lf 66526963769431) (lf 3227943)) (node (node (lf 6346382602072256233604) (lf 868392) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4362575917) (lf 16107044970) (lf 4362575917) (lf 4362575917)) (lf 1008928926440472734) (lf 3473761)) (node (node (lf 84023517546404981246148614) (lf 8265006136212335362102) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 15503909059) (lf 6493920523659648335884) (lf 15503909059) (lf 15503909059)) (lf 16175177901) (lf 1138788)) (node (node (lf 15101075601) (lf 112163608428616) (lf 15101075601) (lf 15101075601)) (node (lf 1827023) (lf 828755801064947750) (lf 1827023) (lf 1827023)) (lf 17249018041) (lf 1080987063388209176))) (node (node (node (lf 1597603) (lf 1008892085552283676) (lf 1597603) (lf 1597603)) (node (lf 26941189365801) (lf 117654455795798) (lf 26941189365801) (lf 26941189365801)) (lf 103972048137830297584074776) (lf 3309873)) (node (node (lf 1695919) (lf 7822320301741961707564) (lf 1695919) (lf 1695919)) (node (lf 175926223028284) (lf 6124985639985762959368) (lf 175926223028284) (lf 175926223028284)) (lf 7181475939) (lf 3506539)) (node (node (lf 1261056275853246472) (lf 117659958689846) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 13490495625) (lf 792710505600253964) (lf 13490495625) (lf 13490495625)) (lf 62129856716849) (lf 864785690750451736)) (node (node (lf 15235113123) (lf 126457259802696) (lf 15235113123) (lf 15235113123)) (node (lf 5704933443) (lf 882806693846089776) (lf 5704933443) (lf 5704933443)) (lf 17181802716) (lf 918820090991149084))) (node (node (node (lf 1613957) (lf 11543085096) (lf 1613957) (lf 1613957)) (node (lf 1080961229026328720) (lf 136353804124246) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 104576584825608357357961242) (lf 3342667)) (node (node (lf 1543675923) (lf 954857686116761644) (lf 1543675923) (lf 1543675923)) (node (lf 14161584323) (lf 7969669054559328321544) (lf 14161584323) (lf 14161584323)) (lf 16040911015) (lf 3424633)) (node (node (lf 10537361557) (lf 918839883811356736) (lf 10537361557) (lf 10537361557)) (node (lf 113263322349706) (lf 7969759133148945661972) (lf 113263322349706) (lf 113263322349706)) (lf 811091) (lf 12885426200)) (node (node (lf 1035927981531652258) (lf 1008918473160212556) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 119311307530389) (lf 1071961177267748926) (lf 119311307530389) (lf 119311307530389)) (lf 3260681) (lf 94568469331996))) (node (node (node (lf 614411) (lf 1008922871206674472) (lf 614411) (lf 614411)) (node (lf 135802505322647) (lf 126458870415456) (lf 135802505322647) (lf 135802505322647)) (lf 15101304989) (lf 3490135)) (node (node (lf 117108525670547) (lf 123156845821996) (lf 117108525670547) (lf 117108525670547)) (node (lf 117111747289283) (lf 909828288926007304) (lf 117111747289283) (lf 117111747289283)) (lf 61030076604459) (lf 94565113888775)) (node (node (lf 1302683) (lf 8855446067257749012544) (lf 1302683) (lf 1302683)) (node (lf 1062970472097464516) (lf 7969786155846221561878) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16712130791) (lf 116555346771992)) (node (node (lf 26941055131661) (lf 1080976068272013388) (lf 26941055131661) (lf 26941055131661)) (lf 119311441748119) (lf 3227927) (lf 105563585773596)))) (node (node (node (node (lf 548875) (lf 8265105201110486532124) (lf 548875) (lf 548875)) (node (lf 7449468967) (lf 116555346903124) (lf 7449468967) (lf 7449468967)) (lf 66526426882073) (lf 3408169)) (node (node (lf 253969) (lf 8264961094718503436332) (lf 253969) (lf 253969)) (node (lf 1564735) (lf 666609718516678668) (lf 1564735) (lf 1564735)) (lf 12986944728738600517712) (lf 3375461)) (node (node (lf 100066162565266) (lf 9150485880549023481910) (lf 100066162565266) (lf 100066162565266)) (node (lf 126458200129730) (lf 7453151215494289850380) (lf 126458200129730) (lf 126458200129730)) (lf 62129856929895) (lf 16644137080)) (node (node (lf 1008911880251736208) (lf 9150539933640156676168) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 53331750395977) (lf 882806693175001126) (lf 53331750395977) (lf 53331750395977)) (lf 1007723) (lf 7114358808))) (node (node (node (lf 4630585349) (lf 10469802012) (lf 4630585349) (lf 4630585349)) (node (lf 35737416572945) (lf 1008923970986836054) (lf 35737416572945) (lf 35737416572945)) (lf 123709622509769) (lf 3309887)) (node (node (lf 3288473613) (lf 109962706092076) (lf 3288473613) (lf 3288473613)) (node (lf 12953575609) (lf 7010429355525432049672) (lf 12953575609) (lf 12953575609)) (lf 126459072495778) (lf 3342703)) (node (node (lf 10404368998033136959498) (lf 9150593966940080570422) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14564270277) (lf 101164465651724) (lf 14564270277) (lf 14564270277)) (lf 132507192107185) (lf 1008900880973791256)) (node (node (lf 1368103) (lf 136352864600136) (lf 1368103) (lf 1368103)) (node (lf 14295916739) (lf 1071957878195994672) (lf 14295916739) (lf 14295916739)) (lf 17248952545) (lf 85769020833820))) (node (node (node (lf 22541666164741) (lf 1116998268757737512) (lf 22541666164741) (lf 22541666164741)) (node (lf 3691405331) (lf 136347495727194) (lf 3691405331) (lf 3691405331)) (lf 6510321755) (lf 3178833)) (node (node (lf 10134659219) (lf 8265105209906579554348) (lf 10134659219) (lf 10134659219)) (node (lf 1859779) (lf 6494001586253917896712) (lf 1859779) (lf 1859779)) (lf 15504007335) (lf 3539321)) (node (node (lf 121506572230805) (lf 954868680830386240) (lf 121506572230805) (lf 121506572230805)) (node (lf 42336231399437) (lf 7969849205141493235732) (lf 42336231399437) (lf 42336231399437)) (lf 2023635) (lf 1008916274136809496)) (node (node (lf 1333091880732508168) (lf 13690945612) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 119311307415701) (lf 999910180299456586) (lf 119311307415701) (lf 119311307415701)) (lf 3195149) (lf 819740900128636956))) (node (node (node (lf 1663115) (lf 14227767336) (lf 1663115) (lf 1663115)) (node (lf 1107986675685179542) (lf 136354475212896) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 1826911) (lf 3391835)) (node (node (lf 14295474325) (lf 1116987273641754668) (lf 14295474325) (lf 14295474325)) (node (lf 117111747289221) (lf 7969849198544423469064) (lf 117111747289221) (lf 117111747289221)) (lf 1941613) (lf 112157300195335)) (node (node (lf 10671579287) (lf 12885721152) (lf 10671579287) (lf 10671579287)) (node (lf 8707854107422429315212) (lf 7969849206241004863510) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16577781943) (lf 1008923970718318616)) (node (node (lf 130304007577771) (lf 136353133035596) (lf 130304007577771) (lf 130304007577771)) (lf 135804250415255) (lf 3522841) (lf 9150485866255372320796)))) (node (node (node (node (lf 1204357) (lf 117658213859356) (lf 1204357) (lf 1204357)) (node (lf 12819243183) (lf 126458065109076) (lf 12819243183) (lf 12819243183)) (lf 66526426865737) (lf 3195179)) (node (node (lf 1187979) (lf 7822284272944942678060) (lf 1187979) (lf 1187979)) (node (lf 12953575607) (lf 101166881873968) (lf 12953575607) (lf 12953575607)) (lf 15101321437) (lf 3506533)) (node (node (lf 963870386419851410) (lf 112162400469046) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 48933703852101) (lf 8781316788803793485836) (lf 48933703852101) (lf 48933703852101)) (lf 13503521126143398363182) (lf 963856087935844376)) (node (node (lf 2886000675) (lf 9150548940839411433544) (lf 2886000675) (lf 2886000675)) (node (lf 62128917192777) (lf 999900283486847014) (lf 62128917192777) (lf 62128917192777)) (lf 1007677) (lf 1080990361923141656))) (node (node (node (lf 9463472261) (lf 10469851164) (lf 9463472261) (lf 9463472261)) (node (lf 106114751783085) (lf 1117010363385938006) (lf 106114751783085) (lf 106114751783085)) (lf 136904298930389) (lf 3473729)) (node (node (lf 5436219409) (lf 918828888695078956) (lf 5436219409) (lf 5436219409)) (node (lf 12953526449) (lf 8781316786604770230280) (lf 12953526449) (lf 12953526449)) (lf 1603345246266892356) (lf 3457393)) (node (node (lf 711654513434574986) (lf 8855473083357955145782) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 58829979623499) (lf 6493929535256949604372) (lf 58829979623499) (lf 58829979623499)) (lf 1153054011731837104) (lf 1116987273641295896)) (node (node (lf 88858040197222780681601030) (lf 8486457149184428113996) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 963886882651390098) (lf 972874282441506864) (lf 963886882651390098) (lf 963886882651390098)) (lf 3195139) (lf 7895981168451274506268))) (node (node (node (lf 79791760605864921497911300) (lf 109957874253864) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 34638307680279) (lf 131948912394330) (lf 34638307680279) (lf 34638307680279)) (lf 6510321749) (lf 3375445)) (node (node (lf 14161207443) (lf 1008900880974168108) (lf 14161207443) (lf 14161207443)) (node (lf 46734412161093) (lf 828755799051681800) (lf 46734412161093) (lf 46734412161093)) (lf 16712081639) (lf 3391869)) (node (node (lf 990878240020267148) (lf 8265105220901695832128) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 100344827939109294114947140) (lf 7969903248337021779988) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 958565) (lf 963882476215304216)) (node (node (lf 90068884478223274941366282) (lf 1035940071327170636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 972894631594852500) (lf 3326221) (lf 7527136358968959959068))) (node (node (node (lf 81000833945388945089052676) (lf 737320) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 136902151184567) (lf 136347495776356) (lf 136902151184567) (lf 136902151184567)) (lf 12913153249393488019486) (lf 3539291)) (node (node (lf 30238247673875) (lf 126455380754476) (lf 30238247673875) (lf 30238247673875)) (node (lf 954873085387358340) (lf 7969903241739952013320) (lf 954873085387358340) (lf 954873085387358340)) (lf 7315742765) (lf 116557561544788)) (node (node (lf 14966579351) (lf 12885770304) (lf 14966579351) (lf 14966579351)) (node (lf 6376005711) (lf 909809593470238742) (lf 6376005711) (lf 6376005711)) (lf 1693419988264583256) (lf 1117010363385823256)) (node (node (lf 15906250925) (lf 8855401042256591503444) (lf 15906250925) (lf 15906250925)) (lf 14967038103) (lf 3293467) (lf 8486421093999130017820)))) (node (node (node (node (lf 1335435) (lf 1080949679992815644) (lf 1335435) (lf 1335435)) (node (lf 16040452267) (lf 9150666041026793046100) (lf 16040452267) (lf 16040452267)) (lf 53332287234073) (lf 3440941)) (node (node (lf 1302667) (lf 8486367059599694495788) (lf 1302667) (lf 1302667)) (node (lf 12819292319) (lf 7453115184498247565320) (lf 12819292319) (lf 12819292319)) (lf 17248821465) (lf 3359083)) (node (node (lf 48929945329673) (lf 963870381855916086) (lf 48929945329673) (lf 48929945329673)) (node (lf 1477229061188648968) (lf 675616915288408076) (lf 1477229061188648968) (lf 1477229061188648968)) (lf 131957436039342) (lf 105557411561496)) (node (node (lf 1400995) (lf 123158724870216) (lf 1400995) (lf 1400995)) (node (lf 101553901350691461298454544) (lf 972868784883367974) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 14020074998952721350716) (lf 1117024657037197336))) (node (node (node (lf 1155205) (lf 954857684640038952) (lf 1155205) (lf 1155205)) (node (lf 132504104607917) (lf 126458199326806) (lf 132504104607917) (lf 132504104607917)) (lf 1117012018962530504) (lf 3195205)) (node (node (lf 1187977) (lf 7896161321232462676012) (lf 1187977) (lf 1187977)) (node (lf 1597507) (lf 828744803935240200) (lf 1597507) (lf 1597507)) (lf 16040911075) (lf 3473779)) (node (node (lf 33537050976269) (lf 136351656640566) (lf 33537050976269) (lf 33537050976269)) (node (lf 99740291179273090748661770) (lf 8781325800401094754324) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 974947) (lf 954868679756480536)) (node (node (lf 100067236438178) (lf 116561923440716) (lf 100067236438178) (lf 100067236438178)) (node (lf 102762974726248130400632900) (lf 909831590682116158) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3514795) (lf 8486276978811053899804))) (node (node (node (lf 13422895236) (lf 112156897542184) (lf 13422895236) (lf 13422895236)) (node (lf 105015777091751) (lf 16107044954) (lf 105015777091751) (lf 105015777091751)) (lf 6241820701) (lf 3490133)) (node (node (lf 46730922074131) (lf 11543461932) (lf 46730922074131) (lf 46730922074131)) (node (lf 97926090784102505085681668) (lf 792708306576998408) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16644964582) (lf 3506557)) (node (node (lf 6375596059) (lf 105559827890240) (lf 6375596059) (lf 6375596059)) (node (lf 112713566560397) (lf 828753600967917590) (lf 112713566560397) (lf 112713566560397)) (lf 8121147479) (lf 13690830872)) (node (node (lf 11745452195) (lf 13691027532) (lf 11745452195) (lf 11745452195)) (lf 52232775720983) (lf 3260687) (lf 864776897073512476))) (node (node (node (lf 95118293049477) (lf 15033172008) (lf 95118293049477) (lf 95118293049477)) (node (lf 1556650) (lf 16643981412) (lf 1556650) (lf 1556650)) (lf 123160269340878) (lf 3342687)) (node (node (lf 30238650327059) (lf 9150666019036560490540) (lf 30238650327059) (lf 30238650327059)) (node (lf 15503794371) (lf 5534689831825006821388) (lf 15503794371) (lf 15503794371)) (lf 7315693645) (lf 7114358795)) (node (node (lf 15101075615) (lf 7896125307828606435400) (lf 15101075615) (lf 15101075615)) (node (lf 7449862223) (lf 828753601236353050) (lf 7449862223) (lf 7449862223)) (lf 17249018103) (lf 7114276888)) (node (node (lf 3288719403) (lf 116554944168020) (lf 3288719403) (lf 3288719403)) (lf 48934106603593) (lf 3490077) (lf 954848888949997596))))) (node (node (node (node (node (lf 548869) (lf 8855392004271011168284) (lf 548869) (lf 548869)) (node (lf 4228243499) (lf 1008922871475208276) (lf 4228243499) (lf 4228243499)) (lf 53332287348761) (lf 3260711)) (node (node (lf 7526974222789667537028) (lf 1117024657037197352) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4362575901) (lf 16643981418) (lf 4362575901) (lf 4362575901)) (lf 122609909481630) (lf 3490145)) (node (node (lf 84023517546408279848181766) (lf 105565330604086) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 15503909071) (lf 828743704692031500) (lf 15503909071) (lf 15503909071)) (lf 15906480301) (lf 868363)) (node (node (lf 105563720745104) (lf 7896161336625625464904) (lf 105563720745104) (lf 105563720745104)) (node (lf 1958095) (lf 828759099599880230) (lf 1958095) (lf 1958095)) (lf 141303956054201) (lf 1117015860944044056))) (node (node (node (lf 873787397950750852) (lf 9150593952646429409308) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 35737416605737) (lf 117654858448982) (lf 35737416605737) (lf 35737416605737)) (lf 123709622509781) (lf 3408183)) (node (node (lf 927837191354318986) (lf 8265042159511796252716) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 175926223028272) (lf 6272559592575707807752) (lf 175926223028272) (lf 175926223028272)) (lf 7181492323) (lf 3260783)) (node (node (lf 1269787) (lf 12214550582) (lf 1269787) (lf 1269787)) (node (lf 1777865) (lf 7969786150348663422988) (lf 1777865) (lf 1777865)) (lf 1657386792662171728) (lf 918828887084204056)) (node (node (lf 1417379) (lf 13422641224) (lf 1417379) (lf 1417379)) (node (lf 5704933395) (lf 909828291610361904) (lf 5704933395) (lf 5704933395)) (lf 17249018097) (lf 85767947091996))) (node (node (node (lf 73735) (lf 12214255656) (lf 73735) (lf 73735)) (node (lf 8855301943827497320592) (lf 1117015860944044122) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 104576584825608357357895706) (lf 3440973)) (node (node (lf 1812111379) (lf 8855392013067104190508) (lf 1812111379) (lf 1812111379)) (node (lf 15235326147) (lf 8191029983444245594120) (lf 15235326147) (lf 15235326147)) (lf 2023655) (lf 3449251)) (node (node (lf 10537361549) (lf 9150503900445091135552) (lf 10537361549) (lf 10537361549)) (node (lf 1679437) (lf 7969786154746709934100) (lf 1679437) (lf 1679437)) (lf 679987) (lf 918844280247222296)) (node (node (lf 26940786663433) (lf 112156897656908) (lf 26940786663433) (lf 26940786663433)) (node (lf 121510330785989) (lf 909834889216999492) (lf 121510330785989) (lf 121510330785989)) (lf 3293449) (lf 7379517370382741323804))) (node (node (node (lf 1155211) (lf 116554944118824) (lf 1155211) (lf 1155211)) (node (lf 855785096552431766) (lf 1080987063388291168) (lf 855785096552431766) (lf 855785096552431766)) (lf 14832804045) (lf 3178841)) (node (node (lf 14295408787) (lf 1035922479141126188) (lf 14295408787) (lf 14295408787)) (node (lf 117111747322053) (lf 972878683709308936) (lf 117111747322053) (lf 117111747322053)) (lf 109412288176133265261609034) (lf 12214951990)) (node (node (lf 1302679) (lf 123158187999296) (lf 1302679) (lf 1302679)) (node (lf 990904631520952460) (lf 855785094336987158) (lf 990904631520952460) (lf 990904631520952460)) (lf 16712130775) (lf 1117009263874179096)) (node (node (lf 11068532865974057410602) (lf 1117004865827848268) (lf 11068532865974057410602) (lf 11068532865974057410602)) (lf 14967054551) (lf 3277079) (lf 7527172387765978988572)))) (node (node (node (node (lf 286739) (lf 963856088875843612) (lf 286739) (lf 286739)) (node (lf 7449600047) (lf 1117009263874310228) (lf 7449600047) (lf 7449600047)) (lf 53332287332425) (lf 3424553)) (node (node (lf 647185) (lf 100067101294636) (lf 647185) (lf 647185)) (node (lf 35738356211759) (lf 666609718919331852) (lf 35738356211759) (lf 35738356211759)) (lf 1585320401457348696) (lf 3391845)) (node (node (lf 117658348609682) (lf 109963377180726) (lf 117658348609682) (lf 117658348609682)) (node (lf 126458200178888) (lf 666609716033650700) (lf 126458200178888) (lf 126458200178888)) (lf 62129856929839) (lf 774704900767711256)) (node (node (lf 123158188507280) (lf 116561655005256) (lf 123158188507280) (lf 123158188507280)) (node (lf 62127843418185) (lf 909828290939273254) (lf 62127843418185) (lf 62127843418185)) (lf 1007707) (lf 131948912345112))) (node (node (node (lf 1409392645) (lf 8855473069064303984668) (lf 1409392645) (lf 1409392645)) (node (lf 62126769446953) (lf 9150593984532266614870) (lf 62126769446953) (lf 62126769446953)) (lf 136904298930391) (lf 3350935)) (node (node (lf 5435957261) (lf 7822338316140471222316) (lf 5435957261) (lf 5435957261)) (node (lf 141300197744825) (lf 7453151213295266594824) (lf 141300197744825) (lf 141300197744825)) (lf 13134604257418382426180) (lf 3375473)) (node (node (lf 10671595675) (lf 123157516910646) (lf 10671595675) (lf 10671595675)) (node (lf 13490495625) (lf 999900281742016524) (lf 13490495625) (lf 13490495625)) (lf 16175194289) (lf 94564711235608)) (node (node (lf 30239321546787) (lf 954875277229064268) (lf 30239321546787) (lf 30239321546787)) (node (lf 14295916691) (lf 882802289357127728) (lf 14295916691) (lf 14295916691)) (lf 17248952513) (lf 10469310492))) (node (node (node (lf 40134926082057) (lf 12885426216) (lf 40134926082057) (lf 40134926082057)) (node (lf 1515669) (lf 819290) (lf 1515669) (lf 1515669)) (lf 6241869909) (lf 3211601)) (node (node (lf 10403094675) (lf 963864884968865836) (lf 10403094675) (lf 10403094675)) (node (lf 14161633475) (lf 828753600028393480) (lf 14161633475) (lf 14161633475)) (lf 16577847527) (lf 3187075)) (node (node (lf 10537312397) (lf 8855392024062220468288) (lf 10537312397) (lf 10537312397)) (node (lf 51132727140421) (lf 7453367392674450538516) (lf 51132727140421) (lf 51132727140421)) (lf 1859795) (lf 109957874253848)) (node (node (lf 162730942472200) (lf 1008918473428697164) (lf 162730942472200) (lf 162730942472200)) (node (lf 121510330671253) (lf 118759604551760) (lf 121510330671253) (lf 121510330671253)) (lf 3244301) (lf 8264961085922410414108))) (node (node (node (lf 1155085) (lf 1117010363385823272) (lf 1155085) (lf 1155085)) (node (lf 1107989974220062870) (lf 1080990361923141732) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 53332690034775) (lf 3440987)) (node (node (lf 14295408773) (lf 11543543852) (lf 14295408773) (lf 14295408773)) (node (lf 954875284611965122) (lf 7453367386077380771848) (lf 954875284611965122) (lf 954875284611965122)) (lf 7584194667) (lf 112157300195339)) (node (node (lf 12819095707) (lf 1035933474525855808) (lf 12819095707) (lf 12819095707)) (node (lf 1062970472097415308) (lf 7453367393773962166294) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16577650871) (lf 117654455762968)) (node (node (lf 11611234445) (lf 8265105231896812109908) (lf 11611234445) (lf 11611234445)) (lf 14967038163) (lf 3162395) (lf 109961632350236)))) (node (node (node (node (lf 1335429) (lf 1008892084881145884) (lf 1335429) (lf 1335429)) (node (lf 16040468655) (lf 1080980466318524500) (lf 16040468655) (lf 16040468655)) (lf 48933972287513) (lf 3309867)) (node (node (lf 1302673) (lf 7896071249239915102252) (lf 1302673) (lf 1302673)) (node (lf 12953575583) (lf 101166881923120) (lf 12953575583) (lf 12953575583)) (lf 15101321433) (lf 3539301)) (node (node (lf 13745439023113) (lf 954863182601158710) (lf 13745439023113) (lf 13745439023113)) (node (lf 44535120437257) (lf 828744804203675660) (lf 44535120437257) (lf 44535120437257)) (lf 13503516619794991923246) (lf 85768618082328)) (node (node (lf 3422871587) (lf 117661166649416) (lf 3422871587) (lf 3422871587)) (node (lf 62128917192721) (lf 1071957877524906022) (lf 62128917192721) (lf 62128917192721)) (lf 893021) (lf 15435874328))) (node (node (node (lf 10000343173) (lf 9150666010240467468316) (lf 10000343173) (lf 10000343173)) (node (lf 132503030849709) (lf 14362116182) (lf 132503030849709) (lf 132503030849709)) (lf 136903762026697) (lf 3522881)) (node (node (lf 9731940489) (lf 918828889097732140) (lf 9731940489) (lf 9731940489)) (node (lf 17248559289) (lf 6124994647185017716744) (lf 17248559289) (lf 17248559289)) (lf 1892455) (lf 3482023)) (node (node (lf 1286173) (lf 126456051843126) (lf 1286173) (lf 1286173)) (node (lf 58829979639883) (lf 828744804740546580) (lf 58829979639883) (lf 58829979639883)) (lf 958563) (lf 11543085080)) (node (node (lf 88859811084653856798556166) (lf 954875278302806092) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1744981) (lf 8191327243009885143088) (lf 1744981) (lf 1744981)) (lf 3318163) (lf 774704903854850076))) (node (node (node (lf 79791760605869320014209030) (lf 13422362664) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 34638307581975) (lf 136347495776346) (lf 34638307581975) (lf 34638307581975)) (lf 6510321741) (lf 3391829)) (node (node (lf 14161240211) (lf 94564711612460) (lf 14161240211) (lf 14161240211)) (node (lf 55530505183301) (lf 7969759126551875895304) (lf 55530505183301) (lf 55530505183301)) (lf 16175128777) (lf 3416479)) (node (node (lf 1302559) (lf 963875880085143616) (lf 1302559) (lf 1302559)) (node (lf 100344827939109294114947084) (lf 972858889278717972) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 958549) (lf 1008918473160097816)) (node (node (lf 10994736874783047434250) (lf 112157300392012) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 990909030104334484) (lf 3162383) (lf 7896071240443822080028))) (node (node (node (lf 81000834017446539126980612) (lf 123152013983784) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16711688377) (lf 868452) (lf 16711688377) (lf 16711688377)) (lf 12913148743045081579550) (lf 3162463)) (node (node (lf 30238650343447) (lf 1080958476085968940) (lf 30238650343447) (lf 30238650343447)) (node (lf 954875284410613892) (lf 972852292208951304) (lf 954875284410613892) (lf 954875284410613892)) (lf 7584194661) (lf 14362435670)) (node (node (lf 14966841503) (lf 9150666030031676768320) (lf 14966841503) (lf 14966841503)) (node (lf 7449747535) (lf 7969903249436533407766) (lf 7449747535) (lf 7449747535)) (lf 206716307161204) (lf 14362001432)) (node (node (lf 15906218125) (lf 9150548947436481200212) (lf 15906218125) (lf 15906218125)) (lf 9076798002144061571222) (lf 3326235) (lf 918820093004709916)))) (node (node (node (node (lf 1597579) (lf 1116978477548650524) (lf 1597579) (lf 1597579)) (node (lf 12819226791) (lf 131955623329876) (lf 12819226791) (lf 12819226791)) (lf 66526963769369) (lf 3457325)) (node (node (lf 1433739) (lf 864785693569187884) (lf 1433739) (lf 1433739)) (node (lf 864796144030826654) (lf 630578719991365640) (lf 864796144030826654) (lf 864796144030826654)) (lf 1153045214564942040) (lf 3391851)) (node (node (lf 1261056275853262868) (lf 8265105215404137693238) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12101460473106039078920) (lf 7969669056758351577100) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 1080995317645164718) (lf 117653515862040)) (node (node (lf 1859747) (lf 109958277136456) (lf 1859747) (lf 1859747)) (node (lf 1728595) (lf 8191327237512327004198) (lf 1728595) (lf 1728595)) (lf 2105581) (lf 16107044888))) (node (node (node (lf 13221601413) (lf 963864884028997672) (lf 13221601413) (lf 13221601413)) (node (lf 132504104607889) (lf 14362165334) (lf 132504104607889) (lf 132504104607889)) (lf 1117015867454570696) (lf 3227973)) (node (node (lf 11879456905) (lf 954857685043019820) (lf 11879456905) (lf 11879456905)) (node (lf 5033730115) (lf 7010438362724686807048) (lf 5033730115) (lf 5033730115)) (lf 1892579) (lf 3252619)) (node (node (lf 10478164998020038606868) (lf 8265042170506912530496) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 927853687049044106) (lf 6494001592850987663380) (lf 927853687049044106) (lf 927853687049044106)) (lf 974931) (lf 1008911876090232856)) (node (node (lf 126455515504802) (lf 8265105227498765598796) (lf 126455515504802) (lf 126455515504802)) (node (lf 102762974726248130400632852) (lf 104465953325118) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3178761) (lf 774704904928591900))) (node (node (node (lf 106507) (lf 112157300195368) (lf 106507) (lf 106507)) (node (lf 105015777091735) (lf 16643981402) (lf 105015777091735) (lf 105015777091735)) (lf 6241755165) (lf 3539285)) (node (node (lf 46731190542357) (lf 1008900881645305900) (lf 46731190542357) (lf 46731190542357)) (node (lf 97926681079912863791333380) (lf 7969786148149640167432) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16108011720) (lf 3539325)) (node (node (lf 4228112407) (lf 1116998268757950528) (lf 4228112407) (lf 4228112407)) (node (lf 121509793849485) (lf 7969741119849947774998) (lf 121509793849485) (lf 121509793849485)) (lf 8121147447) (lf 963886874261880856)) (node (node (lf 783720904639398026) (lf 1035940071595622476) (lf 783720904639398026) (lf 783720904639398026)) (lf 103367511432038939215151126) (lf 3293455) (lf 8486367050803601473564))) (node (node (node (lf 112710479093893) (lf 7114358824) (lf 112710479093893) (lf 112710479093893)) (node (lf 1556634) (lf 15435907174) (lf 1556634) (lf 1556634)) (lf 1008928926440472734) (lf 3375457)) (node (node (lf 47832447049751) (lf 131952938975276) (lf 47832447049751) (lf 47832447049751)) (node (lf 14430101705) (lf 5682263784414951669772) (lf 14430101705) (lf 14430101705)) (lf 7315693613) (lf 9329000548)) (node (node (lf 12953297041) (lf 918844281186779208) (lf 12953297041) (lf 12953297041)) (node (lf 1695947) (lf 7969741122048971030554) (lf 1695947) (lf 1695947)) (lf 16712130777) (lf 136347495645208)) (node (node (lf 3288719399) (lf 116555346821204) (lf 3288719399) (lf 3288719399)) (lf 66526426882133) (lf 3522845) (lf 8265096193911231774748))))))
set_option maxRecDepth 524288 in
private def p23865 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31fa31bc6390c6d188631c86208c2718e430945ff8c7217fa2f6c6390bd91a1e34486868ce71a2433946658d12199232ec6890cb9192e344864a8c831a2432045fd8d1217f234ec6b70d451a6e35b869a8c931adc32446938d6e1a4a2dac6e10b691a66370869c8cfb1b8434c462f8c5e1ab233dc62f0cf9194e3178652851719ec14546a98cf61aaa33cc6a90cf119a6354866880231b44008463d8da218f22cec6df0b391b5636e859c8da71b542ce46bd8da6167235dc6db0b3918a636c859c8a931af42a445b58d761522145c629051500462da801098bf012c62f4ca18b1e328261fc469187d312e2b38c4a985b01ac6164ce9808a0cba045c067011502260338088868301b41a041df80d6077a043c067010d0216033808497bb01a45ee413580d204d2603c2c9180d339e0b386068c3f1adc30f4ce58b622f92671c167021933862d88be699bf141c1b2462d8c5a0a4a66ec16b090d18b633d862c8c8b18bc3224cdb8b9617be36785ee99b3059c0534cd7833606aa66ac21d0a41334e01c805a8bbb29642868a52812717740494cd1812e315a05fc039017d3226195805a816f322403b4035806a02da654c2171951333e292839a999b13140df4ccb8542063a664c3230615331e2868888998b13240df46b98d7218e431b82a89833011c60c4c6b870e31aa634cc690125317e1028c5e8c871b443214cc380d60844053434380da0d0a660c04f0f01175e02380930bae1b3c2df8055000a318a65fc0c1031131de0498c7702050d160368344997b0c5c1cc4cb582b6018465a4cbb89120e7265cc0c1014d31ae1108c6a996f095c3044cb58192095c6464cb381360922658c489031d32be01480769833071c1198c1918bd176e2ed809297db19341cd45e18172029a2edc5db0b86015212cc5e10125095612c825517d932b6114822b109d31fe2eb809298c7318c0db4c6f81460284635c4c50a4118260238c6f0cf618240da800f000a31aa637c0470b8e17a463f4c6998d206e2315c6a90c551afe008809318de16d230bc67b0c2d18fe35f863e995714bc5fc4ca98a5e0922653c2170a5e1472644cc89012517662ec8092994b325c1544ca38b86173a650c44d075211bc2224c9f88de298a0e9c06303a532760e486110d91183e1428227055116e615485b90c1d300601b8c009937194c31785d48ba7185c33d85d283e702ec0f982409917019c05d81f31915326601c8c00992f1b143194c958aee324e2ce86c30dae1b52308c6b70c2115e62a983a30832113c2bc45bd8b7a1972336c6d70cd91b1636386c48bbf177c0494c9181b6094232bc6d70cad316605c8c5898cb05cc6324c8f802a300202ec03900b9181635f86048b871afc2e145138a4a144a05bc0b700b13236024809318ee04222e6c6d10b99317662e823097db15242ce8bed0d75322e01e80848c2b1b4430a4c6998d21812641c04b190532262eb86cf0b95321e2ed8092990b0e042434c83832a06da640c14f030d31fe0288003020131f60a2825098f700dc02c4c79843e097462a46258c4a024a2f2c6bf0bc931de2f28c698d7e176a312c5dd182204022dbc5b70c493166033814f18b1178e36785e298b701440498c5b0b7d17ce35485f28c0331a43004c75843e09b2639c6cf0c0117c636885f098e3024c2f88c6f8da21762636c0970481181e066810c8bcf179c354860698d7040402885e318d31b3c2df4c0580da3012633c5b70c111a7e36b869e98cb097c0864c638c12024c2db85de98c3005401081aa98bf06540da4c5d8126188c62dc6cf0bad316601d808498af00e402c4c55833606f2629c21f0d6b066c0df45bb8b761ad2628c385090d313e1738c4d88ce0f42625c42b0b1531260d185508af30efc32e85790b7b16f43654c4788b2123a622c56904e6162a13ac5690b5609d42c54c439812009a620c19d007a06aa61fc3ab085630ea61ec3ab08d230ee07683d28b7316e431945fb8bf6196636386588bd716f42f54c39808206aa61bc6550cd71b8433546618dc2198261ac23f0472029a619c021004612b2618c563080e03ec1ef4c2f8b3a1b642dc8691096130b610c81de98571b143638682985306741414c2784fe0a0c035819d0436077a611c3f507de036205fc0bf00b10cc62d0846118450176198805c984b16842318c23831606240b482ba98430b2419f4c1f80da0dfc1648344983b12fc2a84c1b8b5216b42714c198c021b3c3114c17870a05d41fa847e982b026c051818898270c2c2b5830898231aa42f34c0f8616303625f84c70aa1302e2ce86910d8e1b62604c19f0aa1301e1bf8308980b0e041a24c038712029a2a5c54b0a9e0fda600c0bd00b119de367867697ff0334078419188c60dba0c5c191012e062a5fec5070b492fee27184df0aca1542197c32f00b52fe606082b50491120610b851e867f01b41bf833e88fb1204051847c97ef167415186d50dae18c25fac55f083e15e25f9c46b0b492fc6228858f066a13cc2218bef8b3a19ac5f6c6e10da52fae2a9857709622fa6361868f8dae1a3a0f3c1e70b3a187c35b86da97cf141c5f2c4630b492f8e2c78451066a11225f0c44d08892f7e2a9855d081a15e25eec0d702692f6e2a9855f0af12f661d683af004d2f5e226858f08de0ea42214bd5845613ec0f34bd3836607222bac5530ae9) (q (ReplayFast.packedGroup 6 0x4aa096c4410259384602481610bbd383e156827c9c1b0ec4168c2d10aa1382e10281ba9c13057c0844c97992e15ea703c6bb0d3a139a338c69d0ce13816087826e9c0706fc00e80a69c031b0c34784ae9bff0eac6fec56f0aa137d627e8df49bf70eb41794df9886e313a6fbc2d915ad37d616b84ae9be705a46c14df185b2356a6f7c3551bdb192c34a4deb8a0e020c0fc4de989fe0a1411381e89bcf2c7426f4de5970a2e3c2728b969bc71a4435946018c0201526f0c45d01be36fa5b8c0db077d2c762188db096332dc458e834916312dc61a5834d16e1354e1698d529bbf36142474ddd885e36c26edc65d0779376619a8bd69baf11ac1b54dd588660f426e9c4a50abe2faa6e8c06700d608f46dc4dcf8b4607e26e6c06700d211a407681549b9711842138d4e8027004c0d54dc988be32526e3c06d00ce0daa64ac5531929371619a84429b87104c6e0c3a3077d36fe1d08401077d36f619a84ea9b771aec2dd85269b7314140fc4db78d3a13a26d9c1f9013f027c6d94db5894a12c26d9c0950491328e014805319461ab26d8c5670b1535266a486289ac335841de4daf8aa615d43618dad8d1e1a242a084b09b5708640d081be90b3084c35a485390ce216416b88529b530e1460741a5834a15426d3cbd7080a36962378da38cda1a042474da180c607f42ef4cc9858233226cfc0c918ed367603283790c71366e08d81069b33122c23a4d97818205a40534d95818205ac0534d93870e0c3a61dc4f71ae92d6e25a8b4597d215da59ec28505492cee17d80269667119421383ab18752b5e25284ae9593011467d4ac386960d245854aaf955e09e255cc28504562fda55ac5bb0d912abe0b48ad680e72ccc0398aaf15ea2a9e08c8ac280e72ccc55c8073154e139455a4073823201ca55ccab909ca2b22599cb3b1666045c08e8b7b09ca2d82599cb4502362ccc2728b3c968b2d142728b5a9b232c4408d8afc95af159c0c7842f0b52061c232849f07de154425f82cd181212b2039caa115a62bec56b8af5015a00bc0f284e500e5363e05c8b0e9b1b00a46c5c34b00e9186631786189b13056406481289b0f085414f4d858d0e1b526c1c06b0436029a062c0c501922bfa63bc04918ed360602280269aff12a46bec56d0aa135ee11d850700f607e26b2c525046504560b680d3022910b61f38385061d0bc61bf8d648497109c21682f08487092c04c82429af305442d24d77852a09f26bac4a3096135ce1d083fb077d35c62d585a49adf11842d24d6d88c234c26b5c46107a135a617383d89acf086c14f4d6585920c2a6b1c6910d410be62d385a485df0bbc00c82f89ac3197436a4d5f8b5216926aec44d091d34e62788d389ab7195c34784af0a8a0ef26acc56f04d5355e1d583d49aab16c424f4d538cb20ef26a8c6bb0d3a13aa6a7c3ab07a5352e6a583be8bfb17f436a4d4d8d0212326a5c65d0d9615d26a4c659077d351e2d785a49a8b0b4c2574d4381d60f5a6a0c411077a0b4c1b74d2f889e34ba64bcc97054934fe0c0817b014d324e64985749a7b19243384d3b833a077a69cc06500c634ca0a0c287028134de650866f1a6b1b142ba4d33894a13aa698c5b10b4934be1d184488bc3019c2f04d2d85820c841844d2b86860d141618190964b02cc05580b1164911fe1c2816507de2f740c0847e9a53141c1b6451d8136026428e4d2782da0432692c2c107ea33da039c205032a01ca691c0af00620d4c03b4d2182d2063a5bbc4cb099e15425aac4ad0aa12cee59d8117023a2dda59dcb3b02362d5268fc06702a9347623485a49a37098c68cc2cd0596154268bc46306c9180630081b69a2b0e8c2214d138652016a688c029062e0d4c0298d0f994601d2686c1750219342e10b852f0489342605081869a0f140c2d24d0588ce1692681c253053d34062818bf2980705dc6014cff88520eac6274cfd821e008c1844cfb97aa0bd267cc45b0b39147e1c4851e84cb09942a84c038446300a67bc385061133d629184de99e70d4c03a4cf188ce0f4a677c58904f107de0fb85a499db00941794ceb8636015a65ecc0903552fb631c8bec8a3f088c28f4cb585820c42657c3db096e0c4263fc5c300a931a6160830a98c718dc2ce4c2589ee1a2260cc2c106460bd2605cc0b095d174e16082f480e701cc2e981d497c3167431b82a497ab0b1c16285508dc3057431c46df84460a7a36ec6d9021d1b6e193830e8db315bc13440b780be02da36bc04b18c51b4e0258c688da307fc60c46cf816632f2363c20b19691ade2358c24866311a419846ad80be32ba02ac04700a90146023805080a7011c0294057808e015a275c58d09d513a62c684e889cf163427344478b1e111a221c58f088512ce2aa84b28253018409441b5809606d203bc05f00ed075603181d482570184095412d80c204b2039c05f00e50cf6032833c8377012c0dd41b7809606da0dcc04b03710426024810882070124081410580920412083c049020d040602481008677019419d407580be01d21e1c55707850f062ab83c0877f155c1df41d780c6075a2bbc5530aed11262c78448888b163c22246ab8b1e2f822bdc5530af50ef62ab83bc8d470a145ea44b58aaa12d2257c555095d12c62aa84b08cc71b1c33146918d8e1a42344c6d70da5186e36b861a8bf31b5c2fc46398d9e) (ReplayFast.packedGroup 6 0x3d12246cca108de3532223c44d091a19fc2234a299e9205a413f428180d201ac140477f8efe101c5144f51883e101420d874a9e9f04c47904f4d9e9a103421089909e9b1d34204876c9a3f01a468f4f4b814a026c1224f4982aa02e40c74f478b1e163452b4bf188de2fc245ac8b5116d3d162378d4d17ad3d0e20e8d849e830eac21583d09e7f049c2244f3d8ad2381613e827f185a04bc0988e049e7718cc154461d8456187431986a303a23ce6763827c9e6f163c52c4f3594ee0b6c4f44ef38b1e3bca799c6891e6318c41544ee39aee0a547714f2f88b2115c3fb4f2d8cde198c6184f298cc619ba474cf2909f613dc4744f2b8abe24e2794ca7309fe23da793c03b01093c9647d84ff14ed04fe22c813e948f15b42558550903f207c5238453104d207e2268459103d3c8e616827c9e430a0c13f8f1f8436077a78ecf1d089a115c4e64d478a06119c6a34f1d93a611445244f1b88362fa42584f19889a1e9a3ecc7d9089a1f6a78bc55319253c5616983d69e270b4c5a24be997d215d2788c04305e53c3e2af8e429e1b156c4f14f0b8ad615424e7c9cf08ae11643f949cf939e117c4114f099e12274c22f88289e13115c22c87fa9e0f011402083d69e0b281422889bc9d2f13cc27889b28fe311443f847ff8a0a3a5a3fec7fd089a114c3ff47fd93f611643fe4f03853e09f25a2c4f1168a2b5a51cc55b0aba28e2780c4ff0d113bee2278efa9dff0b6477ecad71bb7376c34a481788ba205a77dc2db186d3be6227845b138d260616d82d91301358616d8d60902f113c22a88169def113c22d89cc9deb1a443194ef387463582778c2db1ab51b5614286d4938b113c22d845513893bbe44788d301f61cda776c463093d34ce0e88d329d973b2c34a4eeb8b46167c74e4ee98946156c5f54ee78ada09b2772c6370c1d35862ab8d609dc730b41344ee18cbe17b40924edf851a09f276ec0fb0cbe17b408f4edb807a022a76cc4f30aae3b5e76b862885a30b3c16848b589e222d276bc6911cd93b5614a827e916f3b5427f84fd116d3b56474850113ad22d627a84f311693b4e03886d50c960d62768c03d010d3b3e27984f1139d3b3627984f10fe53b2e32e83c29d9315744ac4ec7851a0a8a762c3830a693b0e27e8e009d8313c43444ebf87460e845124ebd92c22f5c4ac4ebb853a09f275cc27d02de04d275bc58d094a13c46174e078b1a12942788e069d6b026c1a24d4388ce0bb46a14e918aba3a426a6c66d1a993ace27b8eac9a8310446a0857a9d0b0ec40134ca5994a15d2699c4f11a65350623586c30cae350229cc3c10a6f197434a44eb9d0a14dc29c84eb0ce21122742c6bd1aa219ac7424eb182da034c09a4eaf8d0e124a756c6891d571b0c2bd4e0d9c1a0d12293c69f0d62149a1fdc41307f53aa60138ea78766154261bc3a31a5e30dc1de4ea59ab61b0a751c0b517d919fe335867e9d43037c2bc4e9f8142063a615cc2b0af53a7621c849e9d3701141b74e9985d20dba74bc23d1ca935462c68d509d2b358c2584e938d8615d22fdc5fb027d0fee20783fb0e953a462028c929c3f02cc70f4e8f883e325a746c0bd19a5359605a8d649b330dd46cc4293840e0a4a368c0b10da139b62788e6c8023012c0084dc3889e370a096c15d025937de2788df699e702bc6794d97842a365a688c0af1a2137562308dd49cbf011472f4e5386e6394a0b8c171026938ae2358e2a9957085c6554e8b82ce043a36fc4f115ad05de0bb86de9ae711546b94d2781a6349a356c0ab0d592fd62a98bf49bbb16a46ee4e8982e22f72743c0170032077c05283409d0b15142244e838b46167c73f4e81870a0f9c69645bd8b7a2f7a73fc433093d39f636285769cf3168c2cf8e789cf710d42c54e7987a215342c54e7788520f4273ac4ff1ae939ce347860c9ce3066c0e04e6f89ee12ba2a3c54707792ad62958ab50af52abe1568aae9c1706547054e6d85b62b5a4ecc9d91cda13e427b89d69cdb276453984fd13c9276627784f309e22762735c46107a539a62b7856d0619399e14181eb184d214616d82d910a131461f78c509ccb13dc25a8e639bc614a2730c03717fd397e0f58e5d833a06aa72dc7a1009e222a72cc55117aa395e25580269cab16bc29a4e53857e0d2419d4e518986386a616c1a1185932060b380b9190131960698c649c9f03040c3818f04820924726c4651c9716b46e0451b82e60a7a28cc519014a146a724c03f0109391e0c48d31030d391627e84ae9c03156c2518e010aed390e27e8bea9c83119c1eb4e3f889e0e8c1de4e3d8b12138a6c2cd85092538ee155829e9c7310d42714e378456336e14282a88023018c0ca8010806700cc66d40518d9215ea001c0b1038e07fc31c8c770b7e000c0284e35832a1b5a641c2051905370628285a4953f141427145b595e60d3454f4199889e37020cbc199032e16d2719c4a509e212c2718c4a3095d38be1058cb69c5b119c6a74e2b8a0e020c1b74d9f82b2367a714c0fb03662d72713c455091d389627f84b49c470b6457140f581ee03d435f4e21845e0aa2554cabb02322aa22f3c1bb0bce0422709c1eb0481336e057815d027211046798cdb1c25387e1cc8c7f98fe194270ec019003e00945ec83d49c370e1c1854e1989921ad270bc0a30136063a70ac09b01321482709c0c70272))) (q (ReplayFast.packedGroup 6 0x9cc2dc461f8886187c47248798ad23cf4139829d034a0944098804117dd187e221846b1f5e259c43c827d03a2223414284f10b1a155435d861f0d4629aa43ccfaf051a21e4446ca49089e282a43cc4f10b1a15544824849919a1cb4200869c908325547b384010e7d1e167d38f3a8b7303b41288faf1f42090c2dc8899111a2334470872d1082229c07d822f1bbd16e6424828512ca21e43c2899b044e013c2dc4965850a13c47d3861c920b0a145fb8ab9044e21e2424c90512aa259439f893f109203ec6efc40b1bbd3d9e4ad869d12853d1623480ed14513b6603680a69d2b3d9c5354ddf8b122d9245bc4ed17e622da6ecc455089a2812221cd3308850c7e027831f1c49368e2158d4e9a6709dc63ecc7d184d2fc61a48e4497af11ac7d748eb85a60ccc1b347499b7e196c246c6931b69110e24684430e9222d47cc4749891a110c52789dd14ee28dc3c98335091f11bc5eb44438886123445a8f3711d63d142478c3f089a15547c48bf10f3e1e6c3b484db0e912fc661f8bf11d2a23ea5f8cc3f089a15541428f8709b63d0c4d38ed9131d2f5e22684071b462f5a247c5551a66123c3cd873717e21dda247c44d0aaa3ecc23784071bbe123c142868111f619b46ec4fb3889a15544698f8510e13ec607682509a6711344e188bb0eba11bc6994f4591d6155424688b51e8934ce2038d329e8b3cdc78e88dd1f0a21d2475c48d1f66258424688ea9d7b010466b4bef821e335c13648eb929225644ba87451f620cd41d4846f01da3af4128866f04e6198c61889068887155424688b508862fbc61f89af187e155479b88eb1ee622ec47d87371d2b1ae44654bef891a22d479b8f1d1f6a2fbc45d88fb11a61cdc1c88335080e3d125f7c5231e6e0a145f781271d2a09fa7daca2b11ba1e044e68285080e0e446c2444388863ece61f8fb1929225844ba874512a21ae6209869c888725244ac896112ea1d141c883a9066a11bc2038442891b1ae42358faf0cea12347cccf37187e28442ab8fa28d7311ac7d786750d72155479b8a5d1f0f11347c34e95851a2ae20f1c4a50a52078c74a84e880df0ccc11582850aaa167431081e900de1aec34986df1ec30b4c1b346b988d63ebc33a848d0d723d842268f37187e3e6447d88cb094a3ec47d9868f09613ece39b8c3f1196104c306868109260e544568c7d04e6223c422822f17a60c0c47a4fb18e6e28a413f80db051a370c32f88450c6e08bc1534f99889a15547b9c28511d13d862aa8f3711d723741428c3f140a1154474c6890c623d8235cc96112ea11ac7d78675091a23a4098812f187e254435c844d1f211ae61d187450826113445186b904e60434121884f11d608a434a86971f3219743098f731b86073c2188da5822e2d9235cc4a504a2036c35c48eb9bee30ec7b9830312e123a63a2896108d63ebc33a848d1452036c4ba84a5187e254435ccdc30cb61a4c258467591d213bc27a84f111d51236613812708d63ebc246896d14f623bc51b8a4f050a328433a86371ec1123661381271e6e123432cc8d311ba1cdc203844d1b4a3282246c55508d63ebc246865917de11542268a0514ba3e8411586b913312fbe34486bd0c6219ac7b08a5d1942290a32cc96112b211345f78ca0891b166c14289610e8a25644bc8ca108de0ea4203866f091a1964331839518623dcc4838fa104e6254412880db1b7d1ae61ca86b89f5f140c17c44e9894a13a27d1c96d11de293c7d188809f5b36d47d5c6210d2d3da67b4827e8d731ae42954fa981f6013c09184930d1717b43454e739ce6073a7d3c6911b693e9616c8ef29f4711347c24db78d7612946db4fa188d610dc0768d688973129c2b0850d036612e27cfc6730da93ca679483de91af257414288d695af0f0429b8ad68b7316e40e7431f8d2a190418f4d33850a377a34ec33505b638fc61b865b024e1a7469982829f3b11a407683d91f3701145ea82f29f33103c77f4bf187522fc27cbc2db1de53cb61d48f2c834b3c84141802103493cb62378f2d19413e56335868c9f27346418841a5804a0ed40d24f918aaa3ada7b1c2db1c7e264629b84b4930f0b6c77e47498eba3d8c3a944038806261c20387488edb1db44c884010e991b562c684f50da918d62dd86349f1f155c22a8eac9a6f157469b4ab5845e2ad27c6c28d03a209f2448c22f11213e2e318860e9a9b3ca45eb4bf1850a2fc2221c44d1a9a110a7c4c94910c63e1445d4f8792f2222447f8f85850a3e0e772859c9f030e342494f7f845214a27bec3b10aa12f6e5ed892e9ef708a455a4f79824e309a7bbc27304a13dd633584448edb0ff420b876c8807100c20e875e9ee7250414288ac9ee300740134f6f92ea0a1447d4f6d92c20a1446e403f807e05527b5c3a908de30c27a1c38d1e853da60b48d678506359c13f46af845614a233ec67d0d5d3d9e2868a64909308ac4244f6593a626c4524484984522122649c3810681271629f8c92935f27144d74f6387460cd420782d5071a0ef41aa86490cb53d8611582a893f7055405c808893630e8c5f149af9362115c22689ae936326c422889fa9e6f163479b4f5f850a18a27aec411082a10643a6441b9416106c4c74f5b9416107c3b44f59844e0a8a61bc44f186d0076034801d1e413d5e2af855b126d3d5676a8295025e043c1334f53871a) (q (ReplayFast.packedGroup 6 0x8ac0d289991bee1a4479d41a594ba23744b0822b0b52119421c8e9d02d6060424380a50712091c5dc850d09b2294a0cbc0dd0306158c06e84651f5e19d40cb80dd143606942b483df12ea23ec35989a6834b03742328a1b034a049c1d1858f0b5215544ba88fb050a1af4779866b05b2111435589a6832f03742328faf0cea158c4c18197139615642b4825487bf0e8c2d484651d3a11b40b58d67090e049c0a38381088a0d9c6a9866e84ab0e8c252858f0b5215542328979148623fc4f3893b050a1b5474e86890cca11b431883df04aa2cf24e5c0dd08ca3ebc33a8563032e260c1d181a5025e272c4f3c97911fe26ac359c2851f49065e4c183a30b1e03742328faf0c3e3bfc35985650ad214642d48465032e22b447a84391d3a14340b5810f1dde2dea0cbc555032e3dcc4b846b393060e8c06e8465034a049c09789cb07463bfc35988ac939716a42328e9d090e051c1c08f611df91ace1d18eff0b5215540cb86b31d3a136423689711f3e1112359c3a30b1e15544a086b30da9260e06e84651f5e287c4c185651196065c50a498381ba11940d281270b1e1554465895113f21b541d486b38ce601be03784488ac703742328faf0cea158c52c86b31409210604d84868d6728ac1d08db50d2a09dc128865d16e1158e52c89610ac62372355c46d1d39158e1428f9088e311c42278451137511c6501845b1395110e16c8982872f28644b989e7050a35820f1cec704fd065e28681e2829711a41e940e18f06103451640dd8296298c0a58a7702963e3c7d080dd0886052c4208c27024e065c0708339880a3e620cbc0ed04a211a41d58f2d1a8606ac0ce8e0e81c324cc51b8a4f0ac61e4a06ec14b1f123e84420814b1266110c2af814b1f4223bc27a85530b1a1c0c3808a11149e1e4c20883a31a6a2fd42bc866f0d661b2436080e101ba18446138881024e1aac2248be308e611c419c89dd1e8a29ec1148f7b039214a41cb820d032e1afa7d0c4430296163447784f50aa63e8a7ccc41f0edd3e3e2268a4e9f1311545084e918aa63a42221c14b088629f27c3c56b0aa2395e2548e569ef3140c17383649edb291c0134659881a1e220a5c14b14d23db432c8f7908d2129427883f9029603b46a783d307b2309c1cf82d3024e12bc346866b1f0e2f8c4e98a3105ce10244ce4f87894a13c4511855d17d53de67b686590296282c7b7c4190f113db60a58a69094a13c402886589ecf157c18f4f6585ca0f5a796c3ab1a9e0f5c2148f25808a0bcc69bc025035519660a5844314d90c7e25284f117d5014602884b08297052c0768251184e049c18f865904e23cb469b84691e4a3d941d583d705a601140d58c090ab22d6a7b2c9250eee3d9451f4f2d9e4a29646e989269e5313c4699465981da09446138127063e3cb469b844d0b1e11a42aa844304f23c9432c83ab1e5119667b386589a6f101469b4f6790e23e144ac4f2d90ea3c9446e89611eda296411387848ed7101420f876a918b10a46a7431f81da309c093825108d2110c46282711202297c49e888b0f423cb452283ab1a9e0f5c1fc842905a601144d681ab063e00941ca82f31e8a2a222b1c3a90ac5231622188c5089a297a794c3d70ade3c8e0228cbc91d7257c14288da918b110c7a38f550aaa25ec4458f851201052e79288c511d63c8c0a54f2589e23c92791c84108223ca447d8a5912723cac3cd8d3517ea19bc361868f0cae38fc79182d9147e269c73a830314fd2316475814b118a286c420876912363d9620f8f4f8abe34ca475c14b11d6376479b85531e9e3d9447d89751e4a3e144424f6588223cdc2788f8e9e9f3dbc47585991e5310445f748eb92a2154c4628f371bb2232c7c2886c8297110c53e8443029629b2424c61b0c61210630f884882973ca47b2844302951ae61d884a91e15052e22a8a8714be1e841d186b913da11ac42089ad184e052c13e819d03be02940d5801900fe0ba432ac34506cd052e3d086b913da052c15682508297049c235814b1e9e196c32a86930cd61b7c4758d2e9ecb3ca4221890108863d542aa84551e8e25ec7c2888a9eab13fc27888f89e9f036c6e187a0909335dc14a8271185a21242b78f549e8b16bc6804f2988862882791cf7919413c7627f8e629daf326c1cc4eb78aaa2fda731cfad0d45377e29b8e3e80a31a4c02841e389fe155475b81e311661ac25f7cbef0af534f62aa858d1dad231627f84f1118934ce2ba8bef8d8622ce3478db48ac7158c07d88b2935f09e4128499b850a318c59e49658ac62592459c46f1165259607d88b2920b10dc4cc48e18a6e39b246ac65d1c7d22ce7948444914f1a5c3098bd290f334f41aa45b984e63ec2221c44314c616e42218a6890933c8c13445b98b72110c6998849187e22347c8484991ca0a144b3484189e20b6420b8efc8e9313c41178e631b6916e62dc844304ee094406d80ed111a13c451887890e92282a30fc0211e9d16e62aa84430b7221e422584690c3e212436a86731ef2210243cc5b9088621e47a280ed024e259c4728a491e3a0a14278858d0aaa1b5435d86730d261b7c16983d7073e2f8c4e948798b72110c4248879114d212646a88b310922302453c4430b72187c4d785550daa19cc42081271ed121067b28a0a8c3f21044a545b9888611ac30f8f4501da04c40978251021e) (ReplayFast.packedGroup 6 0x1a7436a46ab8cea01bc36a86ab0e56106479b879f08321d14359874b889e1e02395ca1f12a208ac1428db51cc61a5c0e886371e711b560bd86750daa01ba174c2e907fe10643b946d587f2037436a890107f2037436a8f470aaa25ec5448a21050a297c22788e88dab16a4622417b81ba091c0bd46ab9196106439b44158d56105420c87528d57263c21087688d3b286c20c879a8c3b12945f543fd87fa187420a84210ebd18761fe898f08321d2a1fec3ff0812263a176c2ed07fe106439542ed917a103439442e993e610343b2417b81ba01bc17682e907fa1874128827901ba05ec34e8d670d5609f40ee80a5028e11942b38e0d035601141b346bd8daa218435e43fd8f0a21843a983fd0eed218620b8401132d1e164c789f908161da236ac9f70ece102c4c646bd8ea20ff43ba42e980de0fe406e86bd08ca05ec30e8d6704a21aac0a3869d04fa02940ee82790ace38340d582e906cd1af606e846502f6359c0a3869d014a121c24f859f1a560daa34ec29f0cd734ec13e46558aba290a30fc46505ce313c1ec83ad0c3e167c0a7836e8c3f119424f814f180a0d9a30ec17b028a359a238c099012e0a7a0c0c2c1061901ce25284e680df03740c1806f01da0374599861d0b5a340445a807308e2187c0c08e6a8c3f01bc07680dd0c3a16b4680807308e222d423284330cd6037459981818a9a3814146857b00a21b34252863712ea2cf447d407380de037430e85ad1a0222d423285a501da309c097801d166611c42dc8181028e326432a8e6b07b215341d682d3008a38147ce833f19ae09ec7418c03096a1a5c31b8e05051a187c087813712f62cf415388f900e61cd232ac06f01da187423880dd0b5a340445a846508661954335cf2507ad195606e8b330b5a34042dc854d1c0a0a3479b897b0aaa297c48089ed08a2266a238c0dd0b5a3404076825108e239ac2a68f9d09b609e230ec06f01da007406e8b3308ca19d430e8f370cd6195473583d90a9a0b4c7028e010d3a0a6c5f78c1b05ce1af41808d3e8d7b277c52888f112de28e4228828519291a761ec85730b4a1a74284466b85da01ba30ec6bd01ba01bc0768c2705da16e40938465150e1e1436a8e6b07b20e7c16986df0d1a1a5c348866b0c6e18745f188b9128e183c430461d92be23ac46d861d14b51b5636a80dc8f0b1af406e806f01da11943c283d905ce306a3c2c0dd00de1af436ac43318351af603780ed05da03742dc84650b4a142432a83d90d3b0b9c271465580de03b412880dd086638f2176c0dd05da16a423cc0ed135d0bb60768c27025e187c06e8b3308ca169428484791cd60f6424f83ad05da121c7b880a5033a3c0a23cc0ed04a20374238c43504f101be2b1806e8887157c79441a581f62daa037c1a500de286c06e85ad1a0222dc47d8975050a3bdc52c8f351de501be0d2806f088603742d68d0108e21af4278858d0aaa0a1423c8655089e3bcc31482d91a6a3c3426b89848cab0a144e6847989e2116c69e447181ba16b4680847912c111b63478e6c8887069403780dd12a2281446585ad1a023c1414285ad1a021294278858d0aaa1b5433989bd066a35440e88283024e271422441a58cea01bc0d284711dee1954221869d13ca23dc2368a548d3b1e1434e89ea8f0b272446c82851a79110e79b84430d661af646e869d117519564b0897508f31a744a444719e6e06947828470834b11e432a8bef0349195635e8655150a1af432a88ff0d7a19542aa80dd0daa0a143398a5d0f0a3bca32ac655088723ec79b84428cab3cdc06e86b311ba0e8c77e82d30af61b0c33686548d7b2fbc4ba46b3850a3c7411581d11dbe3ada23ccbef143511c64658951143e110e14285551d650e5e1698e0084ab27e42ae831e832f0b6c221406f832e01bc45a825508f21acc47c8a570746158c7a38471072d1ace0cb806f04aa1acc23cc19700de288412ac0dd08ca16a42178d5f0a1206040bd801d093e11e426d8ddd014e13546228aaf04fa07740d58019061501be0cb82550ac63d1c7aa855501ba288403788f912e6295c142844f0d7a3bcc335878585a619566138465024e34bc199814706cd01be06e82471442297c1d1806e84ab03746ee827301ba119412a827f04fa051c0ce81ab03be006402280a50ca9095612a80dc8d5706040a28aaf04a109566ee8181155d065e0cb82550d562a1c359ca5f0d3a27b2355c19704aa2882236c2851f2d095612a8c27025e03742328d5f0a12187c26d810f05de1acc50d8981147e1e6c49c80fb16d216245b9425581ba11946af85090c3e309c097810f0d66095423689f90d3a270a236cc27024e03742328d5f116a0ea43558ef70d3a1d7423689148d6715a479e829b04e609b426a86b488db0ea4093896508da3bac77f89848d5726f45f18fa70cdd09564e68a2b140a0b6c1d08ef711c20ef20cbc1970ac60952332cf750d79158e0c180dc87bf195c5b8425584aa2a1a0f1c0dd0b5a078a12ac0dd148a28841d0806f048f16b468041e388ca1692037c90112f60a147a38f550aaa03742328a890456297c22786d50d1219cc31881e3024e01ba0cbc0dd0306065a0d2ca59089e286a0cbc19701ba11947d78675034a113c50d844f0b3603742328faf143e2544465822b0f0a25420d2c1970b3603742328faf14b22374502896114ba)))) (q (q (ReplayFast.packedGroup 6 0x316c0308aff02da05bc65b8b088527334464c8c6f162a2bf41498a989f6b066c6664cd181422c1c1308c5497f305ac58946db99a22a6228ac5150d8f059c6c8462b88c20f5a28acf9f008e059c0b2816915fa2bfc5848293160e2c045fc862b041e01840ab80a304b21b1c31783db0a2a12dc36d4293960e0124149862b81662c3a149c1691612083c0b58b1306fa059457f806102ae028404982590c5618bc5fc8515096e070c6d5825305262c0a5fcc0a10a462fe45828fb38a4a2c3a7d6c4b710b13eae1c383109f1306f4010811099b3030466c4679962a14941bb80b5096e07ec05283db060619e457e804902be3e9c580821916063e246d04fa782be012412b85e7190e3234302800f0375179e004800b0bcd19e618286789d4714947514fa5814a0c146074cbb80b62a62242ccbb09093e8e0868afc9f430fd45894f9f86ee2c3a63ccb0118f22c1a7cec37306ee2c3458a84c31bed36065ea8d809f3305d40874e9f83f607f40ff820316062c0474f8b149f2f05a47274e13856a2c1a02ac0b300a918661308b0683ab08240ea86190a210e061088e12859f0e04167425d84ba2c1a71ac0631c693e3e13d8afe9e3f326454c4c5d816a2c3a36bc1ff00961b5c62e8193032a078478f8b0298cb319458346018002002c3004cb795fa364465b4f898d5214526ccc15719c6034c0898aff02b62c2415686a788e22aba33cc20f06ee0c2418583db07ea0fac25b8b131622058c28a8d990cf21a9a7bec3231ca13de61288f75808203c27b9c72f1ee314043ac4f6189fa1c9a503c419083e281a7aec3e907c6154239ac3ef07e6312225dc4a309751ca639487349b5b15bc1fb4b5195862d425a9cdad16a60d345874dad86a60d245864c7f816631fc6d64f59808a0bda651c0ab19453d561a48dad09ca3d463278643067936b61a48dac9e9b326c1cd4f3d850605bc13e49b588ba117c4da4b31866a01c45984f3b87563c2a79cc39109253cd61d083ff077d3cb61d180df077d35be2d68d6e9e5310cc7354e078aaa381a5f9c50717e52ae627d8ab89b73019c0358db89693045c5a44f1d879a0bd26b4c4371ad13c161cf85451a8a3b1a17cc50505f13c0e2c684f308be1a22404c80908aa209a4adc82108b229223ecc7d908b2114c4ad4f01851211643444ded89ee14a20f4c4ff03d23eac2574177855a05da5adc4f716b50d6e27e835b1bda12d277fc0b316f53bf60ce8d3c9de710643b74eef8ada09ba775c30309c50b3e16783449ab7356c7494edf83b60a0a676c01719d9022e01d808a97670a141514bb1871e14aa57ac31717611dce3b9802687130e2457a499b88d2367a1a8cdcb08c2109c02183d0869f0ea46e242318abe15da006c007016601542e486530b8e16dc00683770a4a2ecc66785db04620a441a8834f13353b1e23483d69cef0eac73b4ec58a9a09a275bc0ab00a93ace23383d89d5b155c22e86889d4f006402d40c98192040a74fc1a119993a762b984e29d2313042a84e838052014a731c0151cc539b60ba81129cc7008c1794e0d834208640de49c581a62712702c0bd031d37de1bf82c90621376666b8dd784e236de02082508903085c659848099270b0c6494db5819a04426d7c1730225301620c8c049abb11bc6ae4dad86e60e6a471c4610b5a39fa464c45d01be0f0a396c4f70aaa36bc29e853b185d1ca66d6872d08221ca239ac8c911c6104c39a4dad883e10644604da788ce0dba6cfcbd907a1359628587fe9ac309c41284d538aa6117c1438eac8a4f149c2734d3d808a2592697c5551b6d34ae0ec80dc999f02d466745db808e176a694cc49038133ce2648cc882e3034c0b840b181620152636c5c500a5301622e8f16827f0a1c09f4bef88c63a725dcc44d1b4d2ece1018d648527056c149469d81061a72039c4f100e513a627884e89737119c7bc47fd902e1ff2312c0cd1d1503d602480f486d30124312436786d2168c1b34b7b862e00b40294b7180c2367a5b6c5551e0108ee2aa8dac846b08ec11a80a696d311443144b4d806e016a5a5c68f09692cce1178bf695eb085c6ca4a5b96962b9c08b8b6a86db019c036836c94af23841fb4a55821609b2528c4571d2122f623488bd004d290e04c8e9e9473009c098827e943315bc7be4a03875a0f5a4f3c56b1d4d2796034806b0505027604a809d031d2596036896493bf04c407181549397115424949c98182063a4c1c0a5130527160b6810e935f02846364983813609024c0c03119e525ce156827e92df2e6c57a81c717652596161802692bf385472a494789ca075247cc26d04d205cc08748f7850a3d62478cae71756071c5c94841812e2102475c21f037d23a6111852091c30e1418548db8aa63ab236ec6dd04cd23667628342917b03940988a288807100c5a648bb8a0207a245bcf511e9922366ec888c90c309b43c2c0d50aa11dce2b78ea68ecb038c01343ed87da0f942a8475f91ca237423788d28e5708840df40038096000a20dc9d3066a29221e9c46917b2009c07283d2881f103c7ae841a881f26b4510840f14d9100e5b6811715d90fee1fd840282a7054c2d246d58106375a359c4651abd1aae06885508d3b11ac69444178aba156c51e42478f02105c4cc4089807a02220bdc56301ba091c06e806f07f21a7430f817b0b72138a34ec06f0d56) (q (ReplayFast.packedGroup 6 0x414185809306f10416047825301262bf412e80c300460084052809b06e20e141bf81c516262c345878b0102c20194637825716122c1c0828c77090e2abc1864105961e31bc0498afd00920dc41c28b1302c209741bf8b0d00ca18e42df808f00460f6c07d83dd061a2c44190832916162dec54c408f81262bf412e80c30046023c1b8838506fe2c4c5868b0f02c201946378c8d07b60f745888105064e0c32082c08f070a2c4c0498afd06e205845878c6f018609741bf8b0d00ca32341ee8b1107b601242ef8c670136005425b830100b62a6458384c90b122c0421f843d1c1606e424d83af1606071c1eb8e5f1609023e5878023011e0c2c25b830901260974637826116260f9c5888c99153213340828d9106362c142f48c110212319c2e28b0100a600140dd44cd8046023c184826116260f9c588809304ba04142f48c111b22319c18d85c5098a1214580426198de008c047830b096e0c241d983db01262bf412e80c302c20dd464685e7099a2c02047c09304c230442e28c991532023c5808109160a2c3c1bc84c598ba2dec6798b0a8213008408482130259023e64c8a9904c230442e285e918ce0c4c12e8485098a2c140478108898b024c19383231b2232ac5874485838e02c400281b484c30c4c0498afd0bae2c24262808d012205840ac810916262bfc5828c9901ae2a641308b01038e04142428b0e820b024c57e80c307b60f9c6c88104890b0424582825d0046031418884b716ee06e458a860b0a4a194c2424261843e0982262c09315fa030c26245d781262bf4061815f098b0404243cc9915320de61938d908213024c57e804904ba030c0118379042608541088b0116122c0c0af806302123e9c64343798036031465c426180360314053809315fa00840b0815916262bfc23f84cd037d04b67cf8ccd162904262f28605021232bc705409384ba030c01180d315fe0184049848704c22c5410b8221160a2c0462e804b098a3eac5898ea7161a04b41bc8c70898b098458a80d516ed098606a8c0d0126098458282131602012c24380d315fe018412e84c51ea23e9c2ec44c58126098458282111606084c5808195014a0974011861503ae13941a28b0c84c3175c5808b0701aa008413084c50381175e0498099002a175c0e38c891531175e62e809318462c4c1be85d718ae2a626ccc32b0615315e04c8c568baf121c0698aff00c2097404980a501aa008c2eb86c78626303a2ebc5d70bb612dc01686c698473e7c62e8f1f090e034c57f806104ba024c052802307ea0c4418484b709a70c4c2eb4487812602940698aff01aa008c243409381a62bfc06a80231b32024c243c15d16260fd460683108127006c0628d99014e363c7de8b1519b22c1429283771f7202a47488b0909a62c040698aff00c21b5c0498b0d1b32034c57f806104ba008c25b8df706160fac611831319920cac5888b1316162c3c28a8a9881273ef458a837b003603146cc80a70152134c580804b01a62bfc030825d0186121c61180931625121e7de8b1506f6006c0628d99014e02a42698b0101a62bfc12e80c31f76121c5894fbd9b323a4458480d516ee23a27ddc04b00c2024e0ae80930be604b27dcc01b018a36640538e911612134c58080d50046303c1958a99038e2c14583825f055611c26cccfa71d222c247dc8b0704be36627dcc37f01a62bfc030825d06e2134c580804b012617cc0618b0d025a0e145894fab87ea3eaa7dbc375161d3e9e6378b0e9ea3034c1be837b16262c346118df69d23034c146827e89a718647d344cd899a134c2a844c5818a044c2b58e9084bb097458a8f51098a3d440fd8021037d09767a881fb004206f41078b0904ba3d427d3c02103793d465808205160607fc582820b161209ec7334ea787060d12353c0c51b222c1c12f82ad0d4e044a668c1631b32097c5844cbb8626122c1ba8c6f0ca6068c1cc4c6585e22a64245837518de0c8c5858b7b0b92194c0d186ce96e305840ae816315fa2bfc6328b088a2f03140874515808e122c1ba8c6f0c721934367851503470d1c61041a18a2e1cd458981a31eba2c442458b1503422c0c012801716e20c2c67983131616307c5fcc377161a2d4c28a84e5057e3d425b8cb151606026c1bf82ff161a139465d89478636269a28bc025062237dc7d5830d161a145c58a46db83362c0228bc38516260dc4193832b06462c4454c8b0b1586122c15f86cf0c9e190c19e819d09ca2c0a058c1c7016114566378b0d16a60dcc1cc429389ca145a104c209128d031636d80c506262c3c63782931602028c18d831716222c2c6648d2d1d0212dc26183db07d62c4c58a8afd19a214541068fa716e22c240b78afe818b2c3c062837517f138f67be8cab96f62c2a0b6c3eb15f903165878c6f02da0a4c58081571932059c0b2816915322bf457f80c51612018410582570bae0da40e38b070a2a2c146558b1498df02cc78f416d896e05b454c832b0146025c753830a82db12dc58782931602012c0ab80a31f6e31bc18582f105822c345858065158605b45f685231c7a2c1a7dbc2931602082c0b48b0898df12dc051832702da1b1e6648b0a82db1b1c58782931602012c0ab802d16f631bc2df81b30bc618e4030800915fe04040b68afc99a30df41bc8b15161a0b247284c6f8d8e0a4c580804b02ae) (ReplayFast.packedGroup 6 0x65458081c718ba015402b8b0b06260b041844011961e326454c816d032a2c040e38c5d018a07545848d831606004425b8c8318e616fc04983eb162206e46754093818a004418181a115fa05640b08aff162601a41f78fa5014d00460ea8b0903422c3c64c8a9902da065458081c718ba024c57e816116260f9c5888d910636015c6648010812707545848b0f01260654580816d18ba326454c83eb07ea2c4458981b90636122c6328109161a19441cc80fd158507560d0815f02c6086a0d0cb0f012605b40ca8b0103fe326454c81c718ba0004062820916060684585802d062e01542ed85bf00ca002c6398b0d036a0dfc1298d83052506861048b0300d62c3c049816d032a2c040ff8c991532071c62e8047018a0b040d08c8700ca2c341bf8d83014e2c2410e81d5096e19e43008313180d07560328b0d06fe33220d0c209160601ac587816d018a07540d0830b1b06029c1848b09043a19e20d0c1d5161e024c64c8a9902da065458081c718ba0e1c1bf8b15161a1494032820d061a12dc0d086d7161108361ed816d032a2c040ff8c5d19322a64023809306fe2c3403282590cf6071c1c28b131b3a188c5878387162a149411982a108ea122470b4209961e024c0b68195160207fc64c8a99038e317402380631c6a368464384b70d52170c02a8b0b058207541788e1b161a2c54272851283ab326454c816d032a2c040e38b0f0b86015458583130642042202ac02d062e01520d0c09302da065458081ff19322a640e38c5d0002031436982530481024e5878fb7162605b40ca8b0103fe317464c8a99038e0684049808f16120ddc1b98b15161a01b4601409384c23a041f38b0b161e326454c802d012205b40ca8b01038e0dcc18b8055161a16fc0498df683430004062810f07ea098207bc2530002031407b8fa2832b0684587819504322c0c1108b15014a05b462e8c99153233cc2648b0b05e20de458641a1832a07ec10c8b03161e018c64c8a9909920c040e08b12832b2c3c26481a1099203141c38e0282db2c140b68b01099221620b6cb0f160a0314104816d06ee0dcc58a8b0d042e3b620b6c209160e2c14062816d162a085c65480a705560a020b6cb0502da08345818205161e31bc64c8a99008e06540318c870c0a382c1298209000203140ea8b0d00da029c10a82939612090612b8fa283ab2c140b6820d160608145878c6f19322a64023819500c609643178292832b08241068b03032a2c1c582816d018a024413e82150556029c6548249048201b458a852303c22c3427281d4841308345818195040a326454c8b07161e31bc582816d008e02941b8838506fe0e1c5898b0d162a0824668816115f90826272806304b2177c31786170a22082429181e1048908365838b05056a0e020b6cb0f1c260e046378e1319522c547d68b01096e0ca41788b0d06f601941068c9915322c0c0ca84e506f22c2c1608cc9061a23844c18b1303c208244a38617162238440b6437986f60c5c15f8cf51ea90ca61898fad1602384c6548b15041a0c8c5878b0b065203146618b0306f201b4053821504f90de658780c519622fe2194c38506fe2c4c586806506030c8c585832716220c4c64c8a9916e2145212eccc71109088e62481be84373e8457e42138002145a0d0c1a11989070606283850382084c0608e028383086c1c28b0504460c441ed83f50e6a2bf46c884c50b7e178c0e081bf04a6087c083815f1611088e10d8b11063631bc01282bd05820b245858b0d06e636ac3958b03162a14947aa421b864e10b20dcc3f90d4d04260e381ff18ba000406285c30c0a015c2428d9104a6043207ec2c118ba0e742928f7d1629024e0e381ff18ba011c25b8601021218e2008cb0b005a0c6c0e381c518fe2c34006c5c90ca6171c2db85bf0bc60c6c1fc81c703fe3174062837f05e237dc66483db161632ec58983f515fa023c58481c504660a8400680111a06366a008c0910345003601685bf18e6170418d81c703fe31740238a8d151e086c1118b03162a018c62f83770c72003407e8010811f2bf40af8cb6811b0b047be4001991e2a6400084b7011e024c57e825d0046006c1808b0104ae2c240dc808d02c2056407b8b1315fe0e1406b827b1b2e2c0c5828195038e06dc63985bf0d8e015a0dcc09315fa023c1808b01160e095c5848c8f153206e400084b704a60974062832906f238ec582437980020de426584cf070e097462e81b9096e323c54c81c71c6a2c0c0498afd011e095c5848023002a006c010827b1d522bfc184806109a50de612e8c5d0372000425b8c8f1532071c71a8b0301262bf4047825716120de436b80611f1d0de67d98b148653085410d8b05160631740e38e34860313240004261961e0dd458941b980022c3c084c377020b130c58a4001961e008c082830b06260c440498afd003631bc0848b1307ce06e454c8d91000202440af8b091b2e2c141918b0b16f6172432981c507360d1c6108b52838b148c292851f1629068e0168c6f18fe0e6c0d18b0c8003008c082831102122c4c1f3809303722a646c88c6f07b62bf40618103000230441bb85c51c7a2c520dcc023020a3662084cc6f00460414185809315fa05841ba800106562a62000c023020a0c2c189831107b6024c57e825d018604240818c771822000463641098046))) (q (ReplayFast.packedGroup 6 0x27341fc86cb0d0e35744e18429130a277425284f11e35088619a8781066a13cc23084670836154c1e5844b07f208844938d6112c20a1c7a18a510481088619a844b08c2119c20d8bf50d861b2c3478687149e124c2528bf082771184233821b0276088427983f9046626742148a310aba11846998a6284673cdc10d813b08c2119c11084f30796112c1fc823304c210a446d828712b235844928f4f146d09861fc83cb09e609842af890f1ac2354c4a042619a66268a120c999085228aa119c4f30aba2ee46998a4e844327344e9898508522ee44e1413b9e6e119c09d822109e22772110c46108ce274c1e5844b13ba129478d821987f2157c48a88db050e35844a4413b9e6e0f2c22583f904420e3409d8219149d08862798461089616842d18221071e29ac53184a505ae37d434686950d32192c27383590a1601c429a88e5047a354c4b3422189e6088210cc4f304310886230844b04420d5416b8a628443154c32386490d8a1aec14389671ac22f6a09dcf3708960fe41c684f30aa608cc1ab813b0a7e08842ba413b89e6361409d84930cfe2f8a119c6490d0a124a10dc83508c2086c41d84670ff6208419a882904661fbc2148bb9102908ce10d883b08c2119c3fd882908960fe41c6857b04433abc365421b88ce1fec410833508c220a422583f9086e10ac3f78f531029086616b84a51bde37d210bcbe90969084e2088f16841b2b645d48317174908262338fae83ab140c2d68be4838b13c469741c18aee08bc64e41bd85b639120ddc54117d506e62d0836e836f35640d4810b004d06d6152863708be16720d1c16d149106862bd811f0bd61b2a0cac4ff096205de772869682db1574515855b14a6293c3c0853d0ae621d477584d713321084027819505b205dc0b6419589661a54320831c82ef0eac502416d85a60b6450284271ad504b61388d611d7a09a2084c45d021104ae1158bb28213037c6a441058b3e0aea080ca5b02022cdc08e8abc8203046c08c8aaa81ff02840df40fd847a0aea07bc1650311031622884f3066a21e41a7409385121404769409185ce3aca047c3a105b6116c1de406585a612d2031c28516d90156404845d08b22822008c02717b20b94763400f8a0e0372006c5070da9002e1ba81630c71002601b8d12800b0dd4057834b088204ac2fb85f30c8a174419d800700e9000e0f58242800300440608b051d3e003400880a919322a6400080090006363c7ce837506ee00145898b1516020f9c0478b0702ee2c22001c00b160a326454c81c71602000c000400b8002004404d8f9f194e2c52004c01101820004129800316022c3c1ba8b130122003457e80110152326454c8b05038e3e7430483e71b21001664c8a9906ea0ddc5898b1509a20702001c19b002202640964001801231e4005801119322a6400080031b1e00142df80551616003c633809300c601945818efd1619024e64c8a990022003457e8d8f00aa2c2c6c880a91c223a04589400f801600440068c991532000c6c780050b7e01545858045001e002458382ad1b2206d41298cee801f326454c80551616004404a800103260b0401340058012326454c800d15fa000c00580110152011c63980c50c7203dc0ac8c5f0125000e0078b0500160024062800301fa16fc2e48c730ca600440068afd1b1e0584589815915fe002c004809b012a326454c800108fe001407f8b0b0346149408281c481ff01141608027032630240db83f3096e32d2002c011001a2bf46c781611626326454c8317000903f6008800d15fa363c0b08b130152326454c8b7b00ae0016585831b1d022c42001c00f160a002c0068afd002202a404d8c991532011c31c8c8718b6000c2df8605000a0f6c02b81b7062612dc18740c580c60184049cf8f1605003e06080108017004464c8a99038e0312004c011018a002464c8a990016071c36d80fc801700440548c991532011c0068afd1612057c0058c870c0a179431c85bf0136024c58581011602095c36980ff096e003c70483db19690406004801101323152005c0091612003457e801101320004031806500162c0c586819d1a7a2c2c07e80930b7e31cc07f8c55160103fe12b81b481fb004404c8c991532071c0de8b008127004464c8a9900aa363a004c00901262c02062c0c11609024e00880991c310026129800d15fa2c240af80110152026c64c8a99008e024c71781c7160a2c3c0048639190e0da42df8605001e2dec0dd8b0b096e3322004c011161e003457e80a919322a6403180091606040472f8c11161617145bd409384a6003457e8b0902be0044054809b19322a646c88d8f01822c140e38093018a34b458540c5805a015418b85db0b7e002c63981b4812700340d6856f04dd003600880c104260fac5888c991532003418d8b0e801b084c1fa8b1307d62c4464c8a99160a024c58081c7002202a40848651161e0dd42458399073a03f4561852516162c3458a805509860032049c001018a18640864011834200441c28b71162500460d08b0f032a2c040b68c99153203140dc8afd02be05640b08b0915fe2c4c6c1806918062c0c58a8525002203dc6c886d1092e332a008cc99153205b40ca8b01038e06840dc8afd02be2c240628d831606004404985bf18e6317c07f871e83730044109409380222c3c64c8a9902da) (q (ReplayFast.packedGroup 6 0x2c56012801903552c4e31282669623309c06e8bdc806f00dc1eb4b0f850e3c0a120c24113b92c3663083b485370a6c14e80a69617271413f4b0781de2c1a2fdc2870bf519662108996885b10b41ff840d0ed110162028a31083e1dda202c4050cb12c261388fb0960f039c0134b05881a0ffc3b14b0384fe27141374b018b1a29da57fc0cd04d92bf643088f895e70a1c7564af181a23c2a4bfc3b11f0d1fa606780f08fcf25fc3f387e880fb01f41794aef85b612d256bc2d30c93109c3244ac385122db255ec5750d92269c246c4f109190cce23583328ce319c41a74aad8aaa302a555cd19181d2a7673186dc914f229c73a49939326274a242c07109092a6e28880dc95330e141ab4a8f88b2325234cc9f9184d13a6346869909d12a361d58f8692ff114c22f897e8fcf11443f34a5b87ae29461d783ad143306a44d0c1a7004d16d604d80a3030d0d361a685b506960d2459445b5978e0d4c595435986b216d41a4835315390d365968bcb069a2f22008c469010605540988d1f0352069c008499387f21dce07687731cd601146fd474f93421d3c206899292fb10344be4a038f0a09ba4fccc61026927be73a8227114d274e726806e93130a1c15441b5850e06d24c3cbfd02f5260e12f8dae8a3f116c16d851f0a7a14fc6ed8e44928f131474948e985a638aa34ec41911d10cce041869d02aa0ccc79f48ab89fe13c4455410988320422482c55f192901ce19a807291d31314755414380e2050a31ac58d134d14de4cb840d0ea5065e4c681971341023e0de8537011d188e71b86350c4523960b28145030d0b961728c4c91730ac47cb476581d21d92459c0cd021d1e163c2810e86b30d6454d472d88b21cb2268c40d09a1226629d85431a950abe15785a490f3106406f86a890bb08bc6f648559b4a2d1a429c11d02362cd2428c0ed0ee521362c78b688a3f13f428f48438aca162a404c4611cfd1e36230849e8eff13c4459403f808600fa33ec4b90cfa14a23b9c46907b11db635583c902b101ce36f8d6300e51dae2728ba68ec323fc11389788ebb0cd477d4735844e08bc47e472b8aaa155c50746418aba190238fc37306960e6464d80768dc310cc23083d88dbb2f641eb46db94321dca19dcb1906762c6c1a98b748daf221c421822b109900be01781391b1514961bb852507391b560b5849e8da716a4217849e8da32d2457046c787060d02030c0610dc11af61ee80c88d5f0ddc75145fd9442104c536413f827e11642fe46a988b60b6c76581bc8d4f3e545f1468586d639241b246838d06276c28088ec8d0713fc27e88b88cff13dc247452b872214aa33dc411033119e6556811b1671036608580d88cc7011460c464b8ade31d46ac4649875635aa323c45917c119165df8ba30a4a2f1205bc02f015a02da105c20b0f1e13c43cc420b89ee13bc3c642078416081c5c246418abe24921c6c4671a0d0316237838d018918be2ae8a2a8c4713ec35744c589fa131230fc44f1e5904ee234813a869f11441a744bb8ab612ea30cc377199d185e219861e828311640a0460b83de3102304c4671ec918162338d688c03140c68b45f781563a0a2f9c0291d6d17a62d48bee8433053c10c4221828a08821a8c3ab06a113ae2c784ea8bcf13c44c345e589fa3d8a2edc4fb1ef5175e3b5877e8ba30ff435e45c78582280a2decc0706d516de2458bbe82b3010462140c982b20322298c21d1a7514b62d68eec843f087c0e1451f88ae0b6c2088d5a8a2f107c6158c468a2b3a942bd451388ae3ce21dec42b077914462828d1c89a72fcc06e44d181f60682267c3271ca113362348e7682ef05dc73a44cb8826389a262c45b1de104262ab8108834b10340d24491850e2cca247c2870c51121e22e80df0b7a3cd2242c0fb162d03f62d780fc88ff2a0c544850d150d11d636e810c885b27e420c877687f70fec3b689890ec2102c4f7441b80863c72111c26b04da087c11143f39c1a09f4141821f02de0a7a1e5c4a303790ef61d58d4f07a20e86021838f85820bca1bdc5ab04ee2c721bcc5310a5a16921b8cdad02162cea1b4c289050e22621accaf106962bba19dcb1916dd0c06180833b10b90d5e68c830886ab0264684433b90a60c0416a8854865303a40718e56863b010c67d430190a2214a178c041007a0552155c2db15ad03460688e8485273354474827c84c335fc7b6424189fa13cc53b4233819e04d2110c0cf02ca04d210cc0b9010f00ec043413b88ce04ec10c82330482088419a8a5f085628aa110c467027608cc1208461044229145368429135a0e3460a83431d1a396c579422187961184110424193da10ac4e1423382760f2c233846107f208cc4e689ed13a60ea4237875d1eee245461886630d063572119c461043204ec1198241066a0984536848f0f41098621b899d091e1d4a120c90514bd08ce1ed83cb08c20c4c21f822184a209dc0c5421b9a320c3210cc13b08ce11841fc8a6913d2296454384370856269c3cd8a3f071a11bc1d484910d021a0c3368663194230c409389391daa062a09dc46708c2112c09d8a6913d229643cd82190d021a0c34786c517ea24e45ef8a3f0852269c6ff84a11bea29da10cc3f91f0235744d38429147d04ee10d8f370796119c225813b044208cc4ee84f1043108ce1fc857508c2119c20d8f370442) (ReplayFast.packedGroup 6 0x11e418f8782836303d420c857308f206be7b38a1082872b5c5a240f5828624e40a1879b0286157c2ba86cd0c6e03d40d787e1097206c4146857304f2094413e80411cb906c640082a30f5a089c3df41af897203d42af81430ae609e412881a901b606bc07880cf04fe0a3440088050af2206a0d7c0f50352069c4f281af17b2062c5f28e9c835f14146b7818a81eb03d42af81430ae609e47d881af00de094406d8579149506be0378a0c81eb050c25c857304f208b407a8bf5035e286c0d881c109ee29da0e0c143045a2a120d8c8850abe020c28385430362020c28389e5034e2ea40c88e9c8363157c533822f194906be2af85750d8a154c4ec828f0abe15d43618a1b098a27a207ac1b50ae609e40a1855f0aea08b42cc8fb10972166c36686370d92184407a887f0dfa1bec4eb8a0d0dfe29cc1178ab504a2110c1c9838b034e036c3b281c1039e352c15e81af036201341d386be81eb166c2cc855f0aea1b0c347857304f203d412880db096215146a540f58286157c2ba86c30e2e166425c86c10cc21b24308868f0ae609e437986f5142e26dc12881a9045e2ad40d3876517a607240e78393071612c415e8a13035e06c40268545104603d41f089f2845b050c2828e4d17ea08b453b84fd13d2020c1488a6911260e8c52c422d97ea17e40a18e4d0a0a148c25c855f045a020c148854314d10a460a18a1a845b157c2ba86c50aa61d04116828f93ae2134525422d8abe15d436686370d961a1c3618717098a274437786ed1d1e132c22a82a909260a4414783751be208b23a0c553136e21344ff471790d2131442f45f98ae609e40a1855f0aea1b0c34785990b362fd412880db143617e42bc84b1149517e63618657028615141df8a1a8a87084c2a188928973050c4ba448f845e24ea0a1c1430af61b0c3478e331265110e14882a68287050c2af85750d8a16342a98bfd088612e42fc820b0e2e1d04490848e8bf3157c2ba86cd0c6e1b0c2c6881914f613bc2fc886715e61eaa40cc55f0aea1b0c32b894d0fb912e62218bfd1832050c25c855f0aea1b3431b8a7b110217e61178989105912e62af85750d921a6c2fc896b109612e44b445f98e8215cc13c8eeb12ae258c74e42b3834e2ea20dac46b010606a44ef8e2b001a069c4b241438ae609e42218bfd036a30643dd855f0aea1b0c2fc825103aa309c02080db024e397413e828d192e1eec3ee889b0566050c4a241b597fa157c2b984430aea1b0c32b82790a0a257460c8d6f0aa609440ea81a901b603c4067827f051a06d40cc881910030a1c64b41b58b1a200474b81b5136530665fe818a92bb14142af85750d86195c3ee8741031635bc4a6c94d0c3e25725fec44317ea2ff2605c1c71745300e715896500192ff62b9827904a2036c2af85750d862fe632b8a110332293a5fac57308f12fc622c88da9133037c22e88991d5926f640581d513792b0e3d3890492a70a1c14287b2912f163444b87d712ae2b0c22989528fcf1f9c3444133803604ca008c0ed0021147e208851e930f11ac4c3402f815e00ba292c0b50a4906ee29d81ba8e57154c3954609875a1822449c4551a810aae27e82aa8127117c049421388aa084a357c2030d5d149e2778526838b16340e241bb8b2206ea002c15d0009179e22d85e68f6b36d4128471191860a144a6470f8e1e1ed4206871105121c921b4c3690fb51ed644b82890fad1c3e14282870e1e10343da47d597e21f54144889297e30a1414387b0974b2e943f2828911451f865f8889f05121f825f8c285050e1efa5f7c54d06ad2fb62828d6e97d320b4143896c83230b840c842f797aa010c17b4be595e237523f3c1d50fcd2f864f2825101ce2a324adca1108ba20b248bc24f1e2a12d23e6c95b089a114c41447c98f92117422787cc8f93245c22987c8967324144944b379c6e232a412cf2f104a117c4e84af185d60b8c5838bd91e51271e3208c9493730f441ec83ad160d258e21987f503490cce1698332904709e412881a706522bc219cc823050e258a070c33901c126d62348b3692431d8c22e871690b7060c23c47f5822236d41d78e6a845b08b45f647a79672117c4e347a58fea1e9422887a68feb117c229885a8fbf1f7c4da87f48fef2484402845b0fed248622e845f136d1fe63fc89b88e732484206873897b72d9c08d8ae0937326e422f8806979710a46ab4bc984fa3cf414f4bc784fe09f40978d2b014d04ce13e827f03b204cc05349fd9df226cc22889fc966f03b44624a078746371244eca1108321e4a401ca1508321e5a3efc9b510051eee3dd8b370fb91ef644e87bd050a1f7a44ec287051222723c1ca070f052ece497841112352ea63b28250974f26f4405845b0ff526f622e845f13792e9614382850f892dee27a8a7696eb09446308f74904b3cbc4124b7185b62522159c94508be1f7203cc131147205541418079093a0acc70b8df296df335458d4b69817207e25a4c4590fdd22ae31a899d0fde3c0445648a9915622a427a899e9677141c6824b39903211443f94b378512226a4e3c453138d1fe622e845b0ff119ae05082970cd52cd605d80868d571aac0784b338b1a29fa596c58d11092ca63d78287109d2c6e76881f8960b30cc35549f1960a3bcc4f847bb850a0a1c3dd47f588b61fd23c1c78308221d8a58cc2e307a5))))) (q (q (q (ReplayFast.packedGroup 6 0x1ffc25e85788e2f34ec707461d8e7606cc3cb413b8276355a2bcc9e712fe009a1c6cb5316a22d3a082c02305e9015602a818300aa0e3413b81051f6210ea082c38d04ee1c5408284de871b138c082c5af020a01540c18dc101b90416082825102a20152082c05508d209dc27084bf098e130c2a88d190ffe2c3202ac1050af216bc13b80550c3a1c5c6e080550af218742d7838d1e491c5e2708467078e1c5c792461d80aa041412789e50c3a0f5c52d8c270cd62f7230ec105049e015413b8461087e387430e471796ee1ffa133c9c504cd1bfe3358698895714246984105820a09441108c26820b01542558bed020a137a255c10509be0e3e11e850501fa05a44af8188820b06a40d380550dfe04146e88bd90a0a2ddc72a4105820a12ac28381a9071d041637f80550956168c08281690e2e1ce473c84e28e7338e402a47178352069c0c4809509522f641e885510aca10fa255c0551ada12ac27187158b56210a255c055095610fa37fc23d0af33a742bc46fd8fd20a0a37dcb9302362d722f6c9831615139602182f480ab1bf427280550b462c5418485ed1829015637d86ff00aa364c72a4713982a197c290470f8e1e071c42a470f9686045c5af46ff80aa1bec72a84e516ee318458a83b489cb015427284e109861ffa272c055035209dc26a84e504a11bf602a843d087609dc24d8b750b5e370237dc055047a0ad45ba46f595ea2ed2379c1ef050506c637981c703611bce5d0876b17591bbe14488348ddb34dc17a46c18046006407846bf898e0d5a02ace9d00a9197e04c80a10311187660a83088bf306240508244805700ac01480008af301542bc84e28bdb0e146aa45798b5609dc2bc827709be12ae2b289e504a21874254c4a909560486583825080ab015409084e28a8726142f389a2872b03ec49b41218b6209dc26f85650b1609445ba804101e2033c14181f1093634c202ac3fb0a8609c413b86c1072a015437681210f4220ec2fc888a872b0fec4ca87ed131a1d444868de101be3b72090c787104e21ec35f8de101be013c32f85ed0241015602a8767141227dc48c886b072a3ea2376c775145e204c2fc886e8d830fec44389a90f3a20dc5208a1d009e037c7708de08a87150c4d686c10a8610ec1fd8bcf072a29b2360ca890a8710ec2d5858b0aca150c12846bf8f0e03ec496468b84a201045ff467582ca09fa30ec3c50aa117e61ca804f01be272c34581248af3162c2b284de8a870104272c0f100460c32265c0df0973128c35444559402114c40344438f66117c45743ff88c616b429686010daa32121f0c4611ad616b447186d518a10e9e39b840d11a50e5e51b840d0f250e2e21084090edd0da64e0840d0eb10ce63f2845d12a10cce3d4845310e507060e0841f0832252a049c2d301250af645a81d50ce90a8e03580671b650a4616a899e851f066471f80db066506c65728aeb09ca2b520d7c1db02870a0c79e823281eb1b840d38af081c303843cd80e101ea106450d814301ea107c21080e114d2269c32482d319fe0c0c4f48a7f1d8629da0a1c0f5081a28fc070c0e10e76038407a8419123606bc07a841f0842103407089070362050c487864905a6154c67f83031eae15dc5a286c30fa22c3c48941438b1a24a43e7890b028613c4143844b192a156c181892a836310343e581b108a624720d8c2870e7213c42c689c6835f03d420c8bf501c2246a0a1c929123e242c27883031cee0e5c49540e1835e03840a1858d03621da439b828509ea1d2c48241b18e8a06be070814301ea10640d881af051e232c27a89530b1a157c64a85770d9a18dc4de8b37143d0a3e2af85770d9a18dc20c841f1182183c43241af81ea10644a880e1835e03d421081430abe16342b985530aee1b0c347847901c20a3c32482d30dbe1eec14888a90fce3a72148c7bb19fe22d43d38688851f03842b980f508f2157c14785770d9a18dc361840d02861c3c7b38553119e203c7818e371382075451940e18ae603d423c855f051e15dc361841f084210340a1855301c20a4445488aa8523163467f88b505221eec4e78b388523157c2bb86c30b1a2d141698e770896018c48282870f7103862c680f5119a0384406806308a6288a147c0f5083e108420681430abe0fe42b985530aee1b0c347828f08f2225c32482d30dbe25b2147c93f12aa33fc61e894306d23c0c3ed407385b601ca116c71307fe1c520e0c73d08221cfa0a1c143035f3d9c3c9414381ea050c20c81ae828708b4230828f0abe050c2bb86c30d1e08b42a981c1050e3c0c148864919fe0b4c36f89dc852303d42068f67146d07062af85770d861a3c07a822d081a07042c682910546192467f82d31d9a1b7c56142a3863e203a148c55f0aee1b0c347822d03820a442cc80f5081a07042af861d101d050e116846102860a3e7258e9c8287157c0e080f5081a08b40a185770d861a3c2a982a31e060a3c3248cff05a61b7c4a2428f81ea10342af895709e20a3a151c5770d861a3c2cc828f0523192416986df17d10a3e30e895682871f5c0a187dc845b03d41168419083e282a116c0f5083e108420681c1133a157c2c6822d051e33fc76789050896273c7898e76851f0c7c516422d8b32187419c420b89e618720e4c75508121d1a0e0c1c1036239341058dd30f2507062af857301ea) (q (ReplayFast.packedGroup 6 0x23e206cc3b301b11bfe035806703f11bbe0ed827c8d171a2c2648ee6836f15bc0d382510d821a2c0db86e798a609b236ec0e31805148605080a30a411a6e58c899a8b2312cc25a84a309ee1f3a1e9c1a501c101fe235807f1d350ade235807f1d3106960288183056e014440c81a4856f01440c182b707a606a40d3805500a206947d88dcd08d203b45ec86dd118a0b4c3208b5b0aee1b0c3478591122d069629d82b70af61b0c3478e330349164627e89ea856f01441e98bf3056e0ae46f581a7035201ac5d48023180514ee4068f5a87a701440c183d289a30b9c42843d381ba01421acc68f1c66286a18fc2e507a5069641189e8821313fc3a3405181c2014402a81090a0e069429f855f0c821f4c67f87c9123633945d9857b0d86195c1df80df0e7506962bb86c30d1e38cc02881090a0e01540d2846705ce33fc1b68a5b01b624e43cd84d1147d069641a8a1b14b23a843cd410982120d6418f81a486b314f429d855f111e24bc3e9885f09fe11643a341a58212015402881a519fe10141ac86ef106a29a43968a8486b306946a38050834b1bbc08481a506b206ec64a881710162a3c50543598b22165c1ac41a58aee1b0c32b868f021201542b987fd09ae1cd40d284bb89fe1eca0d2c7290f8a237430f87368213015402885b1034a163427882cf063e14fc2af87d310be246c084873a859f0b9c4048dd50dc20b3c62c8366834b015402885b111f620d479589390f3613fc14481bb0976286c63082e719fe20242198d0d0dc228fc40d81a4897730143cd43338666116478c405181c2014425d85990dfd12ee373882700aa01444318915103a157c26b857713c61b240d9869b0975014602880e090cb25c41438830904f3c243d94805974a1eca1c7c4d7071d082e144874680a31b9c105882700a214f425285770f3620145424827925e209c534405189fa390c028855f083e1cea402c41f0f851bbe37788fa8417082c384c4d700a9082e27e8ee91eae082c53f46ff922a157c5f584a513d11b9e37389150abe0c7c4f446e78dce03821f0c43307c11b9e373855f00aa13f47218577094a1b0c34784b505b61bfc0d381a914361c243a546e780aa1bfc0d381a90dce1d2c402485f8fa60a24447480f913a236a3dbc6490f6e37fa1e0c2db078118ce2a986310c66203c344485580e237a2425c45f0f65110e221845b08ba1ec2172c3ad05c901e60108078908707544c9413f850e04fa41bc21511710aae22d82aa904f1294787482394d2147c50d481d89fa13dc4f5481b844225ca3d9c1bb0f6520662d78a9a8eef140420c87639ee61d8c7b042498182092238fc0af0e3d196632c840d08121d4a32cc6590eed204e2a7822284cf0a546bb8c2d04cd07260e4842112f9203e29d8e7c901b10447b748058fa6246c39d8879083214f44a347b38f66325239aca15142239d446546d78e6a1b5a3c8cbd50fb90cee4ed833b0f211fb622f87468f972f547ac4647850e191a39ac73512ee1cd43e547e993b6293419a8a748fcf14343a444e989d238ca3f1cf210f522f723f0c2831e7a27e23eecc0916a91f6e17889fa8faf37340768a5b05d60b8c4d047d1947606cc49147cf93c213f453747cb845222823e1c6cb0d0e144a3e0c31300a91eee0d3812085ab03bc546419785aa065a275c33509d51ee601380d1019a0fda01dc03b01e11ede2508d4484cf099c13f474f89fe1ec21c5c57307161d3a397c0e701de009c5ea872e8f6714f43a3445588aa1174227881c8da31b4422e8453117d1da66fb83648da31ecc22787b685630ac436847518ea222843a887688f5b140c3d5c2e71b4d1ea605081df1e7914e616d853903790d662bb86c306b232521c6cd271ace05cc13f435996da13dc47f433b871a0d6408b833a8f4f0f343c7479d948a1e8407d893c8cbf197c47e84f711d91e3e36084e48dab1b540c3478781de1d2a397c0ef1b3d0ac615884f70e5d1dd627b84ff0f811dbe1a689da8ed7051413f4769850e1f0a280c50109fa13fc45742d58ed20b545074501918614044d942d585aa0b644ed476985ae0b644dd476797b62f023b1c4ff1ee11d662aa85570ec51d4614482850fc51d2e5ec8be48e8f15546174741993e293a37acb1f16ca07945b046ed94be27b453e85e5144117f62fe87a0852f0a5c13f46d185621cca32fc4fb09fe29e22b5ca6d14be11bc5224305881a107c4df42b189f613fc3c7417d87ca09b202ac17d030605f432f82b100aa16bc6e0815104a101564f2817d00aa0ac432f82b3060a137a158c0dd02f908e63688b6682fb08e432f80551bba0ac42b582390562197c02a89e502fa30d46ee8675860e1382158c2390cbe01546ee84e2847f011437641b18362379211cc2390cbe08fc26f80550b561cf46d8423f89c608e632f823909aa01542d78c4b071e2dd211ccc150dea08e411f89e5014e19d415886f58cbe15aa34cc6990dea0c6418d8bae8deb2b7418a8ada8d331bd456f456b8b5e0aec0b4856b0a0a1a622b5c2510082015472a84e1097a15ac5f086aa8cbf015432f82770306279427082ad02fe0c1c5e3465f856a197a39fc28900e222ea39ec4bf1eb91ce62b58c1c8e2f0b04609465f80aa197c13b84e109c615ac2d884c3097e14d47ae85510b460fbc6aa465f8cbe279413b805509c2138c38b81a70352) (ReplayFast.packedGroup 6 0x2e54024848b17260c9c03d86bf061d01ee19383e907c62aaa030c1e103ca34ec5c24049972a01240548b8f0592018459080bb170e080c0fe8b97170a1b1c03d853080c32e545c88375044a17543298061018108965ca8049076202a45c78b9106ea0304164837b040601845cb86510d8e170c1a385f3044a1ab2054cb9106ea02a4327864301822e44100820303fa2e2c5cb8b85095e394c220827b16f902a61bd8b9101520e641a5834916422e3405d8b87040612f2024c049070d01861bd8b9101520e7429285230a3a2e5a024cb91172a0dd41bd80a900be01845ae804902c218e4326839900ef0d1c1a58c21171d018602f8b91172a0dd4054809b0132025405e8cd9159e2e1c0238449171e0b24296806100162df403b8b8a897b02345cb4077959e00a45c3837b172202a404a852f0bee17042e485cd0ca612f403b452f81a6349c4e2856f07d60fc45c98159023a2d02296c37b172202a43268399097b14941a98b97095f02345c64449959e00a40238b8700be2e441ba837b01520d2c38f839903ca19345c2806100162df413d8b8a86f72e441bd8b9306360ec605e8ace86f7026c1bd8b8d19921cf469640c181822e1a1c3c0b916410dee5c8831700ba2b3a168cca303c2079415dc531170901de03b81e504f62e1215bc229114d0a5626c8054852723a425742638ad209cc6f380fe84170c6c70f41e789f62ae47c681e683ff11a40768a5a83bf04c437989de838f07640fc40b18a0e0adc60140ad852a35dc056856f1ac209c46d58b12815b35dc14a82711b5609a2025c2730ad2015401784d901fd00be1bd8054805716b424f804b0056311402a846510ce3da41288eb102ca086c5ee856707ed00ae025802f005626b2025c4d7070e0a4a017c5ad06260ec4017402b805616b424f84650f1a14bc02580ad00a22272056c5ad04e20a5415d404b8b5a127c2d1852f08ca14b4025881d0fc1012e2d6849f08ca067410e806b005615cc3c681df035216d414984d7097a15e42e8402b8a5e15cc015802f8626130c270402b8b5a14b43c6802b10c6220443685e510e900ae2d6849f08ca14b42d18c6b0416148c244802b193223c4058804b049e2c9446c896f06e60e7432885c308921c3c7588972805731ac64c80b10b5a127c232852d18d6082c2b98523091223c4127802b00962c9405681c7164e2edc1ba839d0ca2193c2e185cd0bee1c3c2da802f04f102b629685ad093e119410584890a46012c59288f1049e15cc5cf8b2306ea0e74328864f0b8617342fb870f0b6a0b4413c404b95be2a8457c8ad3015a07fc025805f06ea0e7432680610c722b2c0b08eb1158900be7588263005e2e02168ceb104c62dfc017c2d1005e25ba058cb9d176a071c57b402b80022d645ab8ab1168e0dd4057802b073a19442e180b116860d547da43b18e8639446d8856700460ec41fb81671a360432315c459092505fe0bf80a68bfb2dec47745c780aa03822dcc4fb1efd156661f85b904363ec2263c273043512b6649849e889300ac02943578a7617f21a8c9c313c62454714886285e3015413c420b81723b420dcc59f0371003600680dd09ae210a006c0ed1b9a003441381a908d2135c2e382f2801b307c281800d03c5065e25184ff041501fe03f819701b90a463a08a36832f065c26b8dab09b6397402080450032067423286e103060bc41488d3b095a31f409380a504f20d442b7881704dd0d4623285ad19ba2c0c24f855907f2274c45a83510e2211241ab88d6889319bc69a86ec86af3afc53b8be313b90d464fe8f37192a1bb20cbc0dd032e01fe281807f1cb9065e2328e5d0082065c148c27b0fb5065e72e8019032e34ec052830b098e303c1f78356832f397401e804103060114232887f185a3a1c178812711260fe403781970c560d442a68b030edd065e1fc819713fa3cdc45a88db0af61c4446b86c30746195c3368e3f0892277419a8290832f065c3f48a4d186e283a3b7c0e119de1dba449c5ad110f119424f487f9cba006469d80a509aa0c2a43dc4a517c619bc3488e6e90f310cc04841f7807a07dc0d547438986364a399c37306921b3a392c7430e4a08bc113873290e721cc1178229112921ce4638227129d21be4728f688e8708a4113874290d3127c1c28f928437015413c85890b0a086c437856500aa21a470b835690d31594232886883eb07d4121486f80aa09e410d856500aa16d41ab486b9cda127a434ca99093d219e1108f6890bf0294659467980aa062a168c1d505a1100e2018679023a046455f482788d2296a3fec9c90e43028412443418b522f9a082c01502090b461688340842b09f410a8bc88437015413c858104351c7600a8cfa8e3715343fe403780b633a401b422b8e421c6c115871c904715a407f464b9b5623ac13e41bf8216206c32581be903b2da458d481b8ade295235ac5690d6920664b2836a85ab039c16a47298ada1ca240bc3f11bf920361d182aa8d6b16a473d40ff8d6a09440d380fe8d6b3184135c8f918a61ad413580a1021d202612880e901c6335c47c40ff81fe23ac1f2caff11f103fe135826901fe22ca133cbd705dd09961f2826481d73b8c2b78266807f11a4075803f1d8d0bae07582eb1d8d1ff62a78afc8f9f350c45e47c999e20bcc1ea473593da0b6c510472d88ce0d92394cee7019a))) (q (ReplayFast.packedGroup 6 0x3c9c043835d068e2e445c78373006e2b3c059831b0066194432785c30c86014c02b8007191607bc19e808d036100de0218049065d00ce01a8b910092021c0048b9300161224059831b006d00261938009171a0f34019400997220c9c0044035806a053c5904037868e0d740608398806b30045678029006e2e340218137001600140a28b7d00d62d746738625172201640238035068e0d2c02f404797222b3c18d804680d701ac5c88acf005202ac00285cb0b7e363403a85f7171e0d1c189831b05862e4c1258c0680d717bc6c44037826e012401c80051a222e4201ac5f70156343a005c035171a0c8c0054035809201ac0548b95006e2e4c5c8803516ba002c00286bd1822171477f832b159d00d6024816718f600d2054cc01009205ac5c88035959e00d40c4405b80920d1c1a98087164100de5c8800b006e0cb45c64037806e30045674037809200d40c5818902ca0a5a01ac005026e053c02d400b801600140248035171a00dc5a68acf08760f6c5c88eff0b7e178c1f58b5d019201ae5be814501ed016e6888b20806f2e4c005840f1726002c1fd8037006a2e34002804907b636c42d58b9101522b3c77f85bf0bc60fd45ae816b019206340a28b7c806f012405e8b95172600dc2458b90806f00145c98035171a0c643a640358086002c2e940338086174a005c005172200cc5c9800b00b61d3401a82c107922e440618acf00662e4c005803716ba016c002804909162e541c2816b11c20c2460983db00d62df40648c110b8a17dc590814f031101ae0218069019e396201ac0c3159e2e440198b93001600dc5ae805b076e00145c68eff0b7e178c01a806b07b602ea01ac0051dfe172432985c50cd2108c39983db0069030e00580a980922d3202dc049062a0c6c5c68acf0086016a01bc00b00662e4c5c8804901520c5418d8b8d159e0f241e78036815300cc5c98b910016305c5ca848b015102f65a68ace817703241108b7c815300143a6400b80662e4c5c8800b06462e34002832b159e3bfc2e4865300d61ccc5c78df71842130c1a38b9706ee1b3a035c48b08fa2e5202fc33f171d002e67f831317220edc002804906560c8c5678b8d099a00b477f8c21010e17045c7834d0c7a002a019c327006500e663d8ace806b301c5c7403397220f345c68009801200143a9400980920c5c0048ace80170afc16e40059722001401a800500922b3c0058033168208640a78c590a0e017c03086fb00720d7c2d2849d0cf1018602a8c8080bf00140198b4118b2053c10c804900be059c6408ce10311017e56783270df500e662c814f0432337c64586b680672b3c0058b8d022e04745ae8b9302ce0fac19389c516fa0c5c6038cfd171e0e145ca84411331002e002804900162d0408b811d16ba2e4c0b383eb0642044c38d8c0d0301002e1608219029e0d841b18e4702ce1bec190841a800b002c5c6800516ba00cc56780390df500ce0058b8d009233a2002c0330c4a2d0459089c516fa04e40b3810f0186002c5c6800506420c9402f8b92800b34946038b95000a2e3a019c16700162e340248033021a181c00a8b4107d62e4c08e832f159d017e08e8ace808f0fac5c94033808e00ca02cc2c5058e37f2023c8370db100ce0058b8d058200cc024800b171a33a45678047172604745a0832301da1392023c251008e2d741f58624808f01240058b8d19d22b3c01cc11716820f343314033964201240058b8d19d22b3c014803306260cb45c986fb023a059c5a08189030e1894673804317fe12242d883ab0ade0cc417384ad197a2e3c0f0871e806701240058b8d19d22b3c01c80330df500e6024800b171a33a456787a71682045c5ae803382ce01540c34031815e3d3403a400b8092002c189831719a62b3a005cb21007200c400588370501002e04c8acf008e0d4c057805f106e2e2c00581e11a4617542e686530d9e0e6c24485230ffa00cc65f81570bb207ac10340338572078469185cb171602640bc823500b2081c10781ed172e16946bc8389070605245a08b95171e00cc5be4059971602bc02f863902be056c5ae8b7d01a611d2005c83701320d4c0578049001604dc4c085d50ca60e6c2918245042209f2005c83717160264567804706a602bc02f804900b21934329806100d609140fd86390016057c0ad8b9516ba05c45be406b813202bc02f806b172e083c31c815f02b62d747588b7c80d70e241bc849b0055018641b8b8b159e011c02f8049197e055c12c820f1a162e5a02cc6cf0736122429185f8806300e45678b21170e018431f8039170e2c841a9803105a60164035806d170a2e3c1b381e5057e1ba438f82dd08260c9c5c9406186a6173c32886ad0c3207840f282bb172d01665c38acf06a6017c02c8b41008202a467386250ade01841f883eb181234643dc40a9808e2d7437d832701521abc5cb84cf0e860b347ae40a982c203e45ca83e7132d016608e811717262d7419383eb1d16008c06a8c0d061900e601c805881330ddc1ba8b9707122e5202cc04900b102561a98ed7130101861f383f50df501261c380bd159e02a45c98049012e018437d811d16820fd445940618176025404d8049013236545c380bd159e0dec0308ca281830dcc5c740bb80922e441a3834b06a62e3c6498b8c8153012404d8097092e120a024cb910136) (q (ReplayFast.packedGroup 6 0x6c3ee856704f208ac11e87130a6908ae09082e307561f742b384dc824339dc2d181210dfe2f2c12782fb0f75048618184290242022c11e84dc8243006c5e58e770b4208ac13c81a719fe2f2c2668b3518420bec1a6812101c21bc2115c24f1639055e76f8026821727940b280268037042c00d413b87560c0c3c8410b8ade0eac18182fb0fb901e62d785108037006c0ab84e0803706a411582350036093c40d401b8ade0eac6048d7f02762cec11a822b021609bc283846710360abc00d8dcb0315006e00d846701ca01e418f42358276141c2338dc7151904ee1d58d7f0ade055c179813b07ae039c54f823482770eac6bf856f0b4604ec073823582b201a473386fe82770eac6bf82f3027508ae2608dfe80fb01f476341578456368c215856f13ca055a115c22b085615bc1d583cf17aa1f7426c80450f9108ae2158f410b423112112c3ed1ab1083637780dc831b128c0844165833a3ae4614408b84ee05940458c910b561c546d88275041a01544f28e71031a08ac0c18be700a608945d38c3b0d2a197411a8077124a1f4c39d8de1123508d643887231b7e21b2115c5ab041a022c6d8827504562204423887110fa30ec34686610e463dac43a422b8e2a09d4738808b045600ec497422b8e2a09d4738808b044a16ac2c5871504ea08340458c910a9a36c461d869500ee1a1c32e8e7100aa24946b9891b189e1ed439d8351080e144a0c6c20d01161c5413a822b1266211c4478037031908ae11585ab04a2010472e871504ea022c6d882350c4a316403b8723108a21c443e80fb080e1bd211ac5ab162a1c546d88f4b062108ae2d5858b00aa15340c18b75189e11842554225926600ec440420d84ea1c54045893b1ce200ec444408b8e2a083450a85ab00aa136c2c5825104ea1c544f2822b030608942a68d6b046a014c6fc82d301160914125893110561e2c473848513a9092e2c886970c42220c4f1883111ea08a439f4245926a27844178795090a23ca11ac5ab1b6209d43fa422b8e2a29942d582250e2a36c413a89370f6a1e5c07d840716d508962d587151b6228f2106c5ab0e2a36c451e871519220894106413985b6264409c420d94e229940c1883108ba083434a865d1b7e1e5a112cd730cb61a4c538820d9c6629fa006c397041a003421684050cb20fe4112840d0dc6014a112c6f7039303d40d880ed035d0036252858d001a0e9c08481c9074e1964216840508c2148c14282250b620b3c25541c9880a129427881c90caa2faa0e4c42d03922d1420b84d70cb107261fc82d307c20ffc29b82d7039108963a2840d12b108363cd840d147d0036006824b046a114411583f9044a083420689c2841b1d6c3aa855d048a2d12006c22b07f20894122820d044a08ac12586170a6e108420485970ae638043b8800d09c5092e115820d044a092c30b838a849708d42288368848b0b4c4284235846a08340b685770d861a3c7198a27081a1df211aca25081a1dea115c9f105d2083412a83b9089e05b45a24225844a103438c8453081a1e02112c81508a628aa108c81108ba27d2106c7cd116e223410683f904221034511845109a20c12108c88d0ef211442688756841b15cc22685d6840f081c5548ade840f214c3874203952a2fda0ffc857135608a444841fd819e05147ba41fb885610dc26341ed850e318c4c441eb9b9a07fa0f2c56717aa0c74788820902fa1ce426f41c786260834263842f0d3106f62648e70836f155461241b188c22bc44dc40d1845e0342003c4ef000d063673a8de30b71002e139800a82fb15341d584c70b1505d621a81750ee61e920bac86308be1ebc0b8c5a908c2373407680f509b614242d2416589b60152032c06510a103ae13880ea82b709cc411415787563024397414f88a2281a09cc45b078103fe584885a81f311a43eb40f784a60f4a06ac44f1a2901e600d807881a7106444c40d189f214aa064c45b0a71030e21c80548183104c0de82db1bbd02f64c389a2817705f465e40b38b5209cc35a868b04c500e632b866d007102be2798dbc8157163476040a99c0e36ec1a48aac813308dc0e3409585ce0b3c62c81b8811b1d8444440878e4a08aa03bce71007501d62c48ad880db15a4564406b815e025202fcd4d1ed5016e2528aac80b3291c583405798162b82029c0f5034e1e1a024c4190c3d011e1b780851d6a1cb2021c3130c92301c300403b8366001201cc3a3051d00de49d89370a1a24e201ac5a71b6100ce1c08214801715a4019800b006a03fa005c1a904a2002c04e81a70db6137c194818a8067136401940358352069c128868b01c6027413082cb175100ce005826309be160c41181a90ad2069c128809d0db60344409837102ea385c241400b8ad209442d384d505f23114411800b1b7205440db400b90b20fac13640099ce20012003c50d045e19f2002c251001600d40038b8d000a2d740668b9100b600dc7308acf006600ec5904005800e2e3401a800b009200145ca84991722016c6008acf0066010c590400584422df40048b93000a012435e8c110b8a00e40038b8d000a3bfc5c840439e4e2f9c04340378c921892003c007006e2b3a003cb91000e2c8403b8033800a00245c9831b0bee172432980ab001612241cc837706e62e5c5c7806d05a202645c3400780122e4c01a80050092) (ReplayFast.packedGroup 6 0x83451c403b80ba297c027899900da012c4b084d900ba297c036804f1332136c150803b11ba293c10b80a1140901b6036805d14be013c26c899880db39c403688dd10ea249c52981b300121e04089896100ba297c02789990df20e3452780a1140a07ec0908a2b01f62d7c20381c9149101b6493811300ba297c027899909b600ea02ec05d00da23740758a4e80db01b42af89270c5e14fc02e8a49009e26640908a4f140a2234050841112c215ec6b083df0d8501d60d48bd880db15dc361868f0346293a02ec16d149d013e43a805d14be091c2bd86cd0c6e0c4c02a8961009e183c46e404f80ba0c4c02a896100da249c43a8a5f048e15ec36585eb0d9218443c0804f00ea20844008123051a03cc0e581ad1dde138203ac05d14be01b44938a4f04ce281400d862f03d60b4c140406d949e017407b8a5e80bb0c4c52787c112c20284502805d098e07ec61f81e50315017643a8781009e293c3e0896100ba29740508a05045e091c1898e8d15ce01d421a87fc80bb135443a8cc100ba0c4c26f405d949e21d452982470626017449381b300aa25840048e8d0142086c50285670b120eac6948ad280bb169c0e788dd149e0c4c10b827300da311402e8e231409073e527887514a60c4c73a86970c26073c113828e80eb01d456f428f80aa2582123c3f906261e041238421083a102c5028a5f149228ac0f2c6491b9616a40f240a18142099e1478a5e814321d405083b7052e266416c8295052620844cc8781009e1624746826715c50a5e26d80a0852b028443a82d905260a5432d86930966128c26a8a52852b0fe416c88c90f010a4e2d384d5188a294c49384a3036612cc34b86131982072a147c16d14921044147857a82db05b42bb828f8d861a3c0d1ce3314b102861db8a5d0142297c43a81a30b3622340b685770d9a071e31b8e208347297443a822f0142297c27b81a3139a071c41082870c6626220d1c0a114be147c16d81a305032d1452c41c794ba21d411780a114be13dc3c084190af6145436682d30c6e38ac66d88dc81433cdc52e8875045e13dc05081c71041028605083b7050222342d48986850329647c880a108d629642528a5d10ea08bc27b828511ba06a40ef834105261a5c31b82a7051a08346014279845e06dc79841c7850e3ab431889888143273477b8a5d09ee02844cc8875045e2ec435882471be1028652e8875045e273416d8e6509b2177201dc96103c2090c52e803b09f60a1443a8227055218c4050818b050a21d4113803b055218c434784fb038e2814446855704ef3cdc34441c781da07ec23483d905a612d452740a1952e2a54344818b1f62223201dc875044e00ec43a822704e6249c0508a53000e2962050c78109f621d426c8999009e293c0e7860d0d1e3a3425a82d3038d00ee3c085a910ea377401d8a530aca13642c58999009e3a3403a403b896e208c515878110ea249c07d803b01422d8a089c87504a609dc52f8295022606cc529427784a60694527411384ee0a5400440a1822602847c44203952e080a13ac1b30e7509be0f88e5c84cb298443b81b31251098e2ab8cf8831b0a140c6425985b62d2c35880d084ab0ab40c54245848a1c1a125c2d303d50916122870284433b541108d60848b38cc6b18d38846b10cc34d42338eca0552112c24f0565030e061808a8383089413286e680ff01fc5418f77008215a413989e50382069c325826d019a346401342178036056a0e0c07f15063ddc02081ab1cba30a475d82330ad209cc4048ddd01b901fe0e08235048a1b3431b86c30c36085c44188f511ee0a3413e81d111ea01fc3518a80848b15dc2bd841707f230f4401423594e202b410b87bd106223d427f87b308a6294a10bc23513c6085c11a8a71015a06ec12284fd10ca372441842458a7a3c34432883109fa1fb211ac217015a21944418a710382154c11a86c30d9a18dc7108b3314fe2a0427881d50f9a1a2211ac79717be15ec51e801b1005085e0da8a710f2e278c27e869d142a01a40f58a3d082e0b4c2068216838302b44b840eb848a03ac1e981c1046a13fc0f08ee9106215b41258ba50f9a1eca125c05518c209c46ec8cff11f103ae27f81e1048a014478487b301d62e92122c1e101b907060e081a503c203aa0e0c1e1048a2e942b98245050a070412585b312c225442f284d31291092e122824b0af61b0c34782851cea135c4b8424b8ae6103c2bd8245050a2504361888d09fe37c44a84245911a12ea11ac13700a20a2427f81e10f66114c22c823500aa35841388dd9048a068c5f54245911a112c0288ee90a7a15dc361868f096a0b4c73b872914c908d614484ff0f6611642298235034615da11ac6cd0c6e0ccc30787d882ff05fc27e8235048a0a24425424582fe20a427e8457100908d60bf87c509fa117c402417f91de22044b6882d044e183c424873e82f305e40bf4061983e006c0348dcb048a018423d82331acd0186324842700d2372c09083ab00c216d411a42458456141c230836a845708ac09083a100d219240c542358e2e0fda115cdcb00fb062c034c121075611a403480ed1d8e055404182c100f901a6076812100aa0eac763846900d2048411a822b1b960eac0d387ce846b0eac1608ec684573c1c179412193ca0c0c0d3812105c62c1c46285a10b4609441d58be5136a)))) (q (q (ReplayFast.packedGroup 6 0x50c042c60b0f55011e077846706da2c1c0d7804681031b2c343800d14c6311c41640679c662a1a01ec83b0512240200fc28911dd006600c850705ce33fc23387690032141c3d5808108ce0b9c1b68a5b003e29441e8401f81ce0f141304019812a006400f87ad17360d1404d803d01ba021200fc01902660254173846719fe007c1a280a309ba043c70b80599bae09c466b8ee6803f0064173846706ca02d42cf801f00b20254233806703ee005c04280971621019e173832710a10166173806700b2390200fc13309b900663048c59075a0064011801f02661eb413084dc826733fc26c815a821f22cc08783af07ad048e076843701f20ebc0a5411385d608d2074c00b0435025604a887881af1d3c3f940bd82fe1f5203dc4d90015002606b87ef00aa2504074800909aa26ac4d180bd0b5201ec42b85a5089618d405340d7817a01ec35980e8817b01544a0800901d213544d180bd10ae267400480e90aca26ac27b80d70ab206a44c78cfb04b238ac4c240d790ae268c4d5822f0aaa02f40748635115a0a142ac888d03cd02f6150818a8013269400489a700f603a402a89410016156442b890f0ea6263c01d86b3000e0e8c4ce89ab0826169c680854280131fbc004828701ad00264d384a7001218d44d184f10e8d029635980dc801312dc0058857121e06cc005844b00f603a400484c70b4a357c2c3888d133a30f45a4407b81d2168c03d89ab1f5e029405e8984814b02944d2811300f626ac07480b31346015431a8133031a240a089c07b1356141445640bd90ae02f403d89ab0a0a168c0748faf08b6117c0898123036604cc00288a5077a131a099c857134627bc06b4123814a03a44c585590fd5044e03d89ab01d202cc48485590f8d02f6074807b1356015405983f2814b03a403d84d5135501ee02a859f01d2002c0918565017a09442c58113008209bc2a88bc9014a01ea05ec0e90246268c2b280551282002c42b859f0c6a131c3a9838d097e154479d839f134e263c01d8c1f089e029c3f780bd1d1a261415585e7066a0474553412390ae01544a0800b121e269400389a68227279412884a90652010413786fc80f701ec5f740a9894a02a2037c00d00dd03de02a800b01c103a600585c7135903362c786648177163c2298688816b0b9c1b34075816a0dd403a40b389b6002a050c01d0d86154c13b401d8af600342bb855b00fe0c0c00e408d848a176203ac2450bbd01ae0468cad114608bc422401586ee01aa005c00b002a268c00e800d00ea265a021c0dd0315002e00582730175007600a89a7002a268c005827310ae015471986930d9226b4050857b00361052005cdb7001613842b6801d002a066c37584c10aa22f64021800b002a268c4cb89ad07fa01d62ae8abc80870054375801d0086066c12880e900161b6c26084e0808715bc00e800b04a2010c00d84e103521304355404384a23af400ec251003a010c4f2881b00163de416a84e0803b010c2b7826d003a094407483f11979010e128800b0e52138200ec00b04a2010427081a70ada3b9c13480cd13ca05cc0138e570d721e12005c055003a010c6ee801b0015010e2b4825107ca00740d382510ad2279432584d50982154403a804301661acc0f881fd0505010e2b480430b1600744f281a70c9613042a8807504a2010436d843a808700744f281a70ad2192c260855100ea015460d800a803b15a402a801d0486169c26a858b00aa26bc42c826d0086094200ec015003a268c2b4885700aa094c1288c61162a01040ac8e5d0356335c2a7827d0326001414680f709be07fc25b8ba11c160814301861503a6075c71986970c6e23dc4a040438082010c45940f78ad2169c26a858b03822bf206bc055128102ee00a89ac814f13dc2aa822f03d9028645689a7094a06544a04089822e2dca021c56f19ae02ea00ac043058239a400a80a101121ea4790813113f1028600a82c11cd2028404d837f01ae067c053855081af0b044f28e6909c63ddc0cf876d0cc5029e00b8cfb19da0f1c28181e30d09028600b82c106160c2452383ab05e900561608e69002a026c18481a700361c740444015858239a400a80a3053a3aec09981db0111005616089e51cd2005414181a71b02035c6068790802b27940ec80a7058239a40ed808901420054160860b04de1e4408282f3060e119c2de40a193ca01d438e408993ca3602021c04305960064011801f1a3209842b484e080873a34089804301360c2c39e83088087044c1fc80a101ee097c02a89e5051a09cc14e829b06fe138c33a830d087a10fc6068bed00860f14613808917ba210c091833b0aba15dc366863712da2cf44774123946a255c4678285192d044e07b8169014203dc12f8e690226048c0b6cda907ed048e050827309c6044c1f780a101ee048c2cf85a30a0a127c06e82548247028413984e1060e03dc02a81231ca205b42d085331836095452185e11e9209ec0fc80dc82db20dc29a4123849e0282089c055061233dc04d818f00aa306c443818681ef39a407b8309061a028c26484bf140503de05082730cea0c2c60684c907e23bba050ce6901ee02842708e690b4e1354622830d07d60f8c11140f789be39a4050cc0d097e13244308ec51dce05cc1f8810e80db25b45b8895080bb16a421a817d1ad5013e21a808a8097) (q (ReplayFast.packedGroup 6 0x29dc4778a6313ba10cc598401f802a0044009801e802f00540088013002e007e00f882c802f004c00b80391602004c40740398022004c4ad4017802a004c2fe40158022005401c801d0d86195c0098a11105a1e4c44e80168073004c00a8a11002220b4499855f0f2622742ba86c30cae005e30f803a802b004400b801500261c1402980f6802b00540098a63105a1e4c28b801301ee04841484015802620b4531845914ee154c50884110af61b0c36586570d3e1a1c00a89dd04823c0c5f4879301be23243158513077e0d2453d85451aca139a00ac01314c6284407b8313105a0d1c3c984110af61b2c34385eb0d86195c22c80130a2e187c06f88c91bc218ac09281a1077e0dd40268161074a0b7c23b86770c75004601c80130022158c53b8a7b008e004c49982310d8619b40c18a6301ee00ec00a8a11001e01a44ee8095146d0056009893304621b0c20880150f862772023c0130072060c00e8d6116121b0c02380db17f100e6009801701c200743668637007223bc307896c807300440248507054603dc0d4846b1c560b8401c40498022005c070801d0d9216ec009804914c627744b680d114f5012601d80f7026e11940ef80f913b2038400e86c90b761b0c336865700261c0453b89dd12da284444e8a7b066a08bc55a89b10332035429483750726057406381290a1e0232008c03b002216b4680801313ba119472588ef03c613b4580855308a2012400e86c504423d7c4b640498022060c0704011826e004c58080dd03c20124008805101c20a8403c803b126629dc4ee8a110abe13cc20882130aea1b0c32b866d0cf6053c4d880c708e604a414585f480a30374024801100760074361866d0cae27940098a7713ba0cd45dc8a3701ee06a40348047142206644d880db024e036417d81568023004c7a280e100760074361801500222842024c01314c5011e00983f9001a30f43c140179102004e00b8049008e0ebc1d680130352042a00bc01707a6007402480130d861a3c27e824b0969011e1e9801709fa0074361868f1c6612c42508d751afa29fa00bc3d3008e005c4f4404987a60074361868f1c66011c024810513d1012600e83590d85011e1e9801d0d861a3c71983d30026007436281b5044201240ea803b1e6e20d4229804680930f4c07b800f003a1b0c32b803b106a1e6c29d861f1435011e542809112e900e60d381df004d005622684110071004e02388fb008e005400981a5003a1b0c34784ff01ee35d426b8a7e808f004c0d28017803a1dfc3614015802606942b98d6109ba15b402c812d05323bac459401380260f4c00e86cd0c6e1b2c34386c304a603ac00b8553002a02ac06e87bf0e62227c37288df054a0aa420f8517092608040b1862d00e9005600980dd111a00541e9801d0d861a3c71988248027005c2a98013008e00ec070817b003a22d436186c50d1e1edc03f884d1c6626da023c06f0027014400e86c30d1e004c02382bd0f6d011e01d858f00a200743618657002e154c02480470d1213f406b85010eee187c3b140498076163c028801d0d86195c00b855300ca114c0ea80bb036e2db41588049118d01960ea803b00a2005c3ba80a100fe1b4405e8454802b003c07b4013802a004c0ce87e0802b014400e86c30d1e00540dd80d309fe35d4032895100c61f7c07b84d7017a1fe2069c05103760074361801705da110c06984c50e4e1ec424388b081a7140446d401583aa0054028801d0d86195c0878051003a1b3431b80170e6e1f14069895110e62622069c01d0d86195c0698de109ee2342087c7230f4620f46f0883e802b0754244801709fe1ecc028801d0d86195c3478015042238cc4198a171bc21e6200ac593002e13fc028801d0d8602f47568015083208b205ec01d0d9a18dc361861b12a204ac146827d03a21a8a00ac593002e03dc189805109fe007436485bb0d86186c3478ead00d60ce43d785db1bda389400a8de880ff113c0504065802e0edc028801d0d861a3c71988b50fee08ea00bc3d3003a1b0c34780170b32318458a8ee9096201fc250856d0aa20ed41e985991dd201fc18180f6802f166c2cc80f7001e005c1e980eb003a1b0c347866d017a26d407684691e0a00ec3ed81270ebe111200bc06501ee10cc00b801280cb03dc2ae8ba5136a3b2414288d2802703dc21980130361005e2cc80170aee1b0c34780651cba1f82082c4fd15dd02362f8808c81cf10e4045407784a601dc54140b5850a3e0c32f81d50d0502c60108a9c812f125424d802b0ffd025601d8291069d02462aa867e80cf0154033846b03be069c058406799c2019a042c1c70d2d019e01d883b00aa003c5108a7d0f420d5c30f865b0d26019a040c3c909c901ee02a825103fa3da2023c453089e1fc2022c2ef008a04142318507103100f603d815a803330043b3400f801e10dc04580190bd21814076818a8033003c30280ed086e022c2338cff08fa21042d486d4801f00f400c82e7001e119c1b7808301b9006601e801910b500f6173803d086621e404a82e50a0e011a01ec01919fe00f41e98641001a0a440408574807b021428384ed19fe00ec40f856b14fa155401e80b507f2025c04840b58b1e1a243408a6d188e20ea04bc08505ce141c23383d10fc6050c00b826e810b119c173836d012e296c04287e0812f) (ReplayFast.packedGroup 6 0x184023806f0aae3e12034c017018e01bc009801f00a201c40328227008e018406c80d310aa07a4310854104c5018606c84f1003900ae02d8060805300ec0418127003a016c01480d904fa0744015806900a213c40624069804a01a2015c02500d2016c0ea80d90aaa020c093802501720074278802904fa07442528d5100fa0cdc04681c5068e078402480b9019a16742ff8473003e019403c802b028204fc799820f016d01f61d483a300fa0132041c09100b7009405c80d900ca007c02d805880d3007c143806480b70234053806e802b17ec6f0400d802e006c02d806900c2016405680d500de011c00f8013002a08a400681b301ae037c15a80ad1ce2093c59f407d8036011a034c05b0172006c06c872b015600740468069018e123435d406986060152010cc2700421ea409a405b80b6018600d801d00de018427a801280c3031c0468047003e004c0328ead1f15016e04680d90e1201a406a403f803a023402d401b812600fc03e801a807f006c041805500c1006e01f80d90106006c02a82f11f6202e406380768127020c02a402180420592041c303007e048406c842901aa30f4041859500d1020e01f8429187a02e406c80d50946003c09080930076163c3a340779f220072034c0b90026065c00f405f9e7a04d4141403f8ace0eac02f80ef007e048465e403f80d210ac00d856700be0eac03b82c1007e31a203bc05f1e8216841278c4a80d30eac39c405f8ace10ac6ab8e2d1f3610ac6ab8567027500fe051860714ad006e2b7801b075600fc0778cbc807f15bc00d83ab00163c8c5e54017807e060c00b8051007611442c7806f00be03642aa8025016a019200bc025002d017e0128012807f0374012c01d004a017c0c1803f04f600ec097812713ca03640348d871bd601dc07e806100a201341d4887b013203b407a407780be393402c406981b20094098803b024e017c72689e5020201a407e8058807f0094098803f00d2017c0c18479007f009401d812700be39344f280d904fa00740e884a5007e040405786a50ce62f8c028403f8746011a012c05f13ca393403b80c1007e020c0588157004a044c27140b188ca008407281130161020e232808302aa30a40728c028183017c4f28e4d02020364069803b01b20a0c0e8801d094a02bc35086910dbd02be057805080ef153468c805f13ca0a0c0ed81ef08ca08ca034c0f90015017e06c807f00ee06d4028805f0052083400e84a5007609fc09881a904fa395c0e88579015e03fc338804c80bf00ec08781b500a2016402480d9003a129419a80d100ca3b5400a80d901ae017c060804d00d2011a068c05101b21294037828301a20744358869f015d043e01d8127036a014406c810f003903f6028804701a603f2087c3350216035c0878069008e0d5c3ae410f809203fc0268407088d01de03b803a812300a413f4077803a01dc0da805080ef012406c8347066a024404b8029021e08ac234804d03be03e403b410f81aa011c1d1834701a613c413f81270d4e38c2048c0d901aa128c02c810b0122149a085c05907220122080c08308d6141c0ef81a9034e009c0c884e281cf0e8c064404f809e0154073804700aa039c0c180d701be007a027c0e10216013c06d8dcb01ae043c02a86e108663ca44718185075e3e646748100821f042c06d80551e52238c1568e8904fd042e23080db00aa279400780f5095503fe024846f009903f61d1887a80eb0c4c03a4009862e002207bc319001103ae27e813881030b1404040e1809e03fa062c45109d502f606f80d6817300ec229801e81330b5c00440318d2238ca015c04900ca191c00f4029812e00a40b482371c9d00a60148097006205a4282802b053e3da40a38098805700ac0b485050016063c05c81f9049e09ec51485a10a6a135c70a40318056025c0c540298056025c0c5802b02d2025c062818f1c2e02e400e81a7026e025c2918471001609440d48fb106261b7401d8483068600a405e856f05ee0d340284029979a2f445748b2f066e0cd40148030818b00ac0b480971c0900ae2d685051b82125424d802b0a69025e02a801d01b208f42d78505012e14d428580c501c235ea062c4d7012e3d1411e85af0a0a14d429081d50311025e3ff80c5055a16bc282823d0a1603642d28097071e054c6e780e183a213a2062c4d71c2a03f42d7850509ae031405185a5012e06242d2814912e503166e8823d0b5e14145b7817902a6169410e8dce80ef007400482d7018a00ea006c00d00ed02d600680b481b3003453e4067801a019a06bc00d0f4103560068a8281a7003439a40c7801a1d4205ec00d0ad502ae006865e814300343ce4095801a1b5a049c00d0d050246006847e811b00347a3407f801a1c3203cc00d0e1501d6006842480df00344454065801a25ea02cc00d1511014600689ec809b00345224049801a29b2023c00d1441007e006883a803b00345434017801a05ec53e4015801a24f2009c00d1201004601081be801b004c008882d002a004c4778a77002e00341d580111602154c01d801d1db6277458a8071066a03dc19f8b2b0852093c04983d4803b00e400f8017002a003c00e85c68073114c01d400d801a03da00ec01d0d8a004c58085530bfa18a2006c00d003e005c00a8011162a004c580800f116a2fc476d803b067e))) (q (q (ReplayFast.packedGroup 6 0x155426c802b10da00a40b8803f1652222400c80a880570084440888510c6000426c84db007600640394029800200840ba402590c622142f388808043000423185a9001a13642d28009109e140c2838889108a0064311400f8002001400d800f098d00761aa8248802300e40088a10802b00041398004802321b40048951002200ec2c780a68023000450f84db0019002e0c5800980520002002c0010042000400a8005044202cc00584d9001200443cb879f0e8a1e4c3f3879a80130004002800b09b200540048221016629ac5348a6312ce3a543a44011800200440028025016600ac2098a1e80230004002800b09b2004401284311ef20884004809d1eee00540598569003a2f04629832b11e2090c68c822480570004002800b09b200540128221003a00ac4a88a11142a08bc61d8ef5054d00ae000800500161364008802508623de47bb80db002a0884059801d08262f04629802b12e225b419584b911e225240da824280570004002800b086200745e08015045e20dc5d5401580020094002800b016615a400e8889002a094439180db005610c426c886d08262f04629826d01e622044418c3b023e17ac34a402b80020086002802104a2038c005856909b209aa010c00504420082012c001000a006c01e4015801221f2002c001001a1364002800d002a00041288041086e07f42bf828304de2c146b8815101e10016012802b00090056000802500660016002802d002a00743cb8251005e36d45b3402f805a005400283951479001601a8025005a070c002800d0002136c017801d0492326402b4035805a0054441402d800213640064015801a002400a802d02d60bfc241402d80020054218802f0ace009417d802d0a36279414f82510a9605bc61480411d5100b600084b7002a01142188b1d005e006c01281c3000a00740048bc517822f0c17f832b19920df45708bbb177e00b42458a0b04ca0b6c1058057036607cc0dc8910802b002423e8001096e0c9c6fb808b004a007400a81150a362e0c5de8bc3088200ea00ac035064e007400a8bc116ce0f745e140458a3200fe26d8000806b00d4004847c806b00241938a31003a00545e185b717810056000808b002900ce045802b82d20a7a012c009004a015452140258002009401540318e8a08bc3cf402b8012290a014c055004b0c9c04540218012062a00fc48f120d0076000828d04fe0944006801d086e07f200ec00113ca0944146827f019e09f40ce8041004e00742be8d18803b0a3413e8251033a010413789e504fe033c01385a500260534360400980020024146800d04fe09f412889e5019e0674020874b004e09bc35986c0802f021473a4009802e002200cc25d1105005e06180008013005c004801588e221bc12840098002005c6ee85a9002a02fc00c801d086a00042bf8ae115922eec0048bbe803b00042c5856515c22f0407b8181177500660008017002a377426c84db10be027c0fa824304a2014c35986c10621005e00085a9188a10e4005401584a2000400f8017034e37742d48db5003210d421c8e8d17ce0864022801d0029007e39182511802007602b81bd0009005e0008ddd18c2044400b801d0e4600045d1808709aa39c4002805709b63a3200ecc990471005e61c819b002e00146008056802f000458a8ddd18c204443918019086a10e420d801703aa005200bc0011bba10e444487430c8900561808bba801b0004006858904a215fc00a8016801b0154005838d0002003407485811a32279400e85a3003e0ecc50c80a5000200340748581003e34644f283b31432008200fcd1902d9007600089e5001a03a42c08d19003a137c25f89e7143215441f786d300aa010a00ec001001a03a42c08d1909aa295c1d9801d0b46141401083ef0da6037200ec001001a160468c85850002135402a800b0616394404d80330a6900360008251002e00742d38035003e004c104800d1e49007e3c7823f17e60bba00ec00104a202044f284df17f615942548ac8802f000402a800b00f6156402e818a802b0f34564401388d2000404584610315003600080e90b16159417c84de8003005c0068013001a007404680d9094a000406380b90211003601480018442000400a800d003600042b88017162a309c3358bdd0fb9005604b84dc8003005402a8001007600340d3801d001e006c07f847d003e09442f6802500460cfc028833501422de2012c00d004a036400e84a5001e017c0e880af00621a8200fc00d13ca0bf45834001801a006c2d8805508661184435807f0142014c00680e1003e01540078051009e3b6c00980710002093c58b400d801a005606c8013002a005c00f828900ed005600b80b8801b011c0158051001a0364291806108b60b6c08286950cba0054085802506b6007c01f813d00f1005600a804f01d601261d1803a8057019c00a400d808e0164015800d0092005402a84d701ae036406a84a3009a100404781d500a1003600a8097001900ae06b80590056037c00b801e8057005402a84d701aa005406b8097002600ec6e1865b0d2639d406c401580d201640238017003e01942ab8017017201a40308287017a016c0158243012a005403784910406093c5484015851a09fc09380170172013400a80d680d300a4034407986ae0f0a034c06903aa004c0468065111a) (ReplayFast.packedGroup 6 0x11400f8177111d007e00f80110aaa003c00a89ef0f8a009422e81ed0236019c549401f801e005439d89ef0e6d002e002800f0012006c00a801f001e08bc27b80110aaa0084005802307960b6c34a88d500750086007822f09ee1554001811d0042002c011c0010ff60a1c4c4803b017618c2010c01109460124064401b8022003c2518015009a00f402982b701be010400d8413005e000401d80e700a9006e007804d002a00f415b804100a600442658055002f00040054009800a003c00a80030012008400d8017009e00f42b081b3056e01040da805500da116c25c83cb098a045c34a86270cba151c12d40178a46010c007822f004601140128285002d00960078015111e06cc0128b888047148c0078015036a008c0428915098a1ac401b885c804706d40078059008606cc003808313d2009416d808f173100860078015009a007e39d80070f35006e08e801b001e00540278085000e020a00dc00f002a104c00d802f125e001c534401b801e128c00a805f0092032400d8055007a141c15b80408037022c0078015122a001c4f44009800a003c25180150006002400d8071010224ec3cf89ef023a23fc0da801d8076039c4f5401b80320032004c00d0012006601f8038802700fc3cf4009800a003c0bb8071010223fc0da89eb150a01242f34005800600140388a80800b00cc0078009002600143188e20800b29c40028087098a022c4f14013801201640218a71000a00cc0438797002a0a1447a81b514fe023c4f18067094a0b6c04486a88013003c53880050066021c3cb811d00120a1447a81b5007629fc40689e2801300ec2c7844f04f100160068087006629c400780691062117401f8a8109ee388411d8630800701c4012800d008e000c3cb800300ca01ac001805b001e001400a80090e76095c566400380b2003c00d800500d6000c244801907f2104c030800b13ca09fc098807d1a32051401381a90025006e0018489002a00a2002c00d007e000c24480768007003400c83f9008e001401f800f00061e2400a802900f601dc00581c300d60bec4f2804b0ed606a4016820680070014031801b00060074011800d003e0064037803f001e015c55d8021034e06a45518d19011e2b041dd802b13ca28e2011c00d000a015c023803100460ecc3ee401f801a00fc0288167003d0076006803f002a017423d8001003a01460168aba803f005400ecc610219006e006803f003a01cc02f40038036003401f80028037003400d8019023203cc01f800f002a0fe4023805100422a941038257003d006e079806f00320fe400d406f802a01fa031c00d000a00fc1ed80150032011c03a86670bc60094033805b00c61e5c032c00f002a09d4568806f00122b32031c00d011a00fc00783db008e1e4c0af87970206041c251824d019606cc2b08a8b0a92184400481cc80b700340078015008e187455b400580320014032401b8042100a002c00d00e20164023805b00ba023c03180190042006c0018005004a003c00a8aa9045e01e40488aa315820eec0404091801a0064023811907ba1f44552407980322b1c08c8ab28037006c026405b801a00641fc8059008e125402d4063801e1e7c3c980090f2e13dc0314071807e0032032c091146210043c440639ce635d200cc043001e003400a80471ce20034031804700662b4c03180150031018e006803f001a011c007806515da01c400a821f15a6018c0d9893a80c70034023806515da01c400a8063126a01ac3ca8ac501f601e451e407180ca2bb4007822f15be00540374065801a003c0238015004a019c5698ac504ae01c41178adf00ca00dc57d4071802a24ea009c01300e101b6009806c8123004c505405b80b621a2047c0130f95023600987588117016c4c3404f8026013a043c01314290216009891a8107004c50d40818026287a015c013009e08bc015406b802a019a028c0151ce1000e00a80028023004c008401b8026013c2008050803306cc01e4003800601aa009c01900b6011c021801300b2006c19183d1075a21a4030831080ff018c03c40058bda001203ccaaf0009016602c80048087010c002407180e2081a037c06f00f100a6031802880fb083413e81dd1a7d0046008880a80b7016c0024031802a338a004c0090061007e004801e80db0024036407b8012290a03cc0091b0d01de00487fc80e700240fa400186820002038c00910e501be004872080d7002410a406980122192033c00907190196004848080c7002423840618012385a02fc6b3000101762f4800080b7161400040598b02000202bc56700010156004894880a700243f2405180122562027c00912a101360048744808f136400040458012090a021c5890001010600488a2807b00244834039801225e201ac00912d900ce0048970805f00244b3402d801201aa00ec009003900ae0088806805300246904025801200541f940038012000a00cc01b01d20012007c029001e00ec234886d07461c8c00c887d082611ac012400f910200ac431800f036a00a2007c001001200640158863001e223442788451f5e222471b86311e6e018a015c0090032010c0008885003221f422b8723001a0be444483910052048c4368413092611b434040298012062c00ccb2d003100861278004803300340008009110a0084431888109fa)) (q (ReplayFast.packedGroup 2 0x14000800f002a24cc01a803f14f6001c53b4001801a000c00c800d0006004c00180050012003400584a3000200fc41c40018022037c0388017082629ac000801c802f0044354801713d5002e006800f001627bc01f88fe8017003400a803f1275000e0048005001e0054001852309ee010c00d822f0016) (ReplayFast.packedGroup 0 0x32640068047001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23865 : (runProg 6 (evenMask 217) (s23865,get4 s23865 0) p23865).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  intro h28 h63 h64 h76 h80 h82 h84 h90 h93 h94 h99 h104 h109 h114 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u35 := (R u99 Z1765 99)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s23865 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5015 u114 114),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z1137 7),(R Z5765 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2246,Z3498⟩,⟨⟨Z292,(R (R (R (R Z5182 u63 63) u84 84) u114 114) u127 127),Z292,Z292⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5867 u63 63) u127 127),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,(R (R Z2450 u109 109) u127 127),Z3759⟩,⟨⟨Z514,(R (R Z5312 u63 63) u127 127),Z514,Z514⟩,⟨(R u99 Z1797 99),Z6888,(R u99 Z1797 99),(R u99 Z1797 99)⟩,(R u62 Z2792 62),(R (R (R Z4689 u63 63) u114 114) u127 127)⟩,⟨⟨(R u80 Z799 80),(R Z5659 u117 117),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u71 Z2018 71),Z7349,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u116 Z3106 116),(R (R (R (R Z4882 u63 63) u76 76) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1174 71),(R (R Z5788 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2262,Z3534⟩,⟨⟨(R u71 Z330 71),Z5245,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1606,Z6727,Z1606,Z1606⟩,Z2507,Z3805⟩,⟨⟨(R Z570 u28 28),(R Z5475 u114 114),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u99 Z1846 99),(R Z6961 u28 28),(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R (R Z2877 u117 117) u127 127),(R (R Z4765 u76 76) u84 84)⟩,⟨⟨(R u65 Z849 65),(R Z5696 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u57 Z2086 57),(R Z7633 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3202 126),(R (R (R Z4903 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z5066 u84 84),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1229 u84 84),Z5814,(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2310,Z3658⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z5270,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6756,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,(R u116 Z2643 116),Z3858⟩,⟨⟨(R Z676 u16 16),(R (R Z5597 u63 63) u127 127),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R Z1920 u117 117),(R Z7097 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u57 Z2942 57),(R (R Z4832 u76 76) u114 114)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5719 u114 114),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2161,(R Z7737 u28 28),Z2161,Z2161⟩,Z3352,Z4934⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5146 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1375,(R Z5838 u114 114),Z1375,Z1375⟩,(R u126 Z2386 126),Z3716⟩,⟨⟨Z455,Z5295,Z455,Z455⟩,⟨Z1739,(R Z6839 u28 28),Z1739,Z1739⟩,(R u116 (R (R Z2716 u84 84) u114 114) 116),Z3881⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1968,Z7234,Z1968,Z1968⟩,(R u57 Z3033 57),(R Z4861 u76 76)⟩,⟨⟨Z1076,Z5744,Z1076,Z1076⟩,(R Z2213 u35 35),Z3390,(R Z4987 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5019,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1145 7),Z5772,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2250,Z3505⟩,⟨⟨Z296,(R (R (R Z5191 u63 63) u84 84) u127 127),Z296,Z296⟩,⟨(R u62 Z1520 62),(R (R Z5872 u63 63) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2454,Z3763⟩,⟨⟨Z519,Z5444,Z519,Z519⟩,⟨(R u99 (R Z1813 u67 67) 99),Z6892,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,(R (R Z2821 u114 114) u117 117),(R (R (R Z4720 u63 63) u117 117) u127 127)⟩,⟨⟨(R u80 (R Z806 u76 76) 80),Z5665,(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R u71 Z2023 71),Z7584,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u116 Z3117 116),(R (R (R Z4888 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5041 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1195,(R Z5794 u109 109),Z1195,Z1195⟩,Z2270,Z3603⟩,⟨⟨Z334,(R Z5252 u114 114),Z334,Z334⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z6737,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,(R u121 Z2547 121),Z3823⟩,⟨⟨(R Z620 u29 29),(R Z5488 u114 114),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u99 Z1853 99),(R Z6993 u28 28),(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R (R Z2900 u52 52) u64 64),(R Z4774 u76 76)⟩,⟨⟨(R u90 (R u82 Z907 82) 90),Z5705,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u57 Z2095 57),(R (R Z7692 u28 28) u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3302 126),(R Z4914 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5120 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1233 u84 84),(R (R (R Z5822 u63 63) u109 109) u127 127),(R Z1233 u84 84),(R Z1233 u84 84)⟩,Z2320,Z3675⟩,⟨⟨(R u1 Z398 1),Z5275,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6763,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,(R u116 (R u99 Z2649 99) 116),Z3862⟩,⟨⟨(R u80 Z682 80),(R (R Z5607 u63 63) u127 127),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1925,(R Z7128 u28 28),Z1925,Z1925⟩,(R u57 Z2948 57),(R Z4839 u76 76)⟩,⟨⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R Z5729 u109 109),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨Z2171,(R (R Z7743 u28 28) u104 104),Z2171,Z2171⟩,Z3359,Z4956⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5153 u84 84) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1389 u89 89),(R (R (R Z5849 u63 63) u117 117) u127 127),(R Z1389 u89 89),(R Z1389 u89 89)⟩,(R u126 Z2393 126),Z3729⟩,⟨⟨(R u90 Z483 90),(R (R Z5299 u114 114) u117 117),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1751,(R Z6845 u28 28),Z1751,Z1751⟩,Z2741,Z4472⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5638 u114 114),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1973 u104 104),(R Z7249 u28 28),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u121 Z3048 121),(R (R (R Z4867 u63 63) u76 76) u127 127)⟩,⟨⟨(R Z1102 u18 18),(R (R (R Z5749 u63 63) u117 117) u127 127),(R Z1102 u18 18),(R Z1102 u18 18)⟩,(R u99 Z2223 99),Z3428,(R Z4994 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5026,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1158 71),(R (R (R Z5778 u63 63) u114 114) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2254,Z3512⟩,⟨⟨(R u7 Z315 7),Z5235,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1559,Z6127,Z1559,Z1559⟩,(R (R Z2479 u16 16) u64 64),Z3778⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5457,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z6897,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,Z2848,(R Z4738 u76 76)⟩,⟨⟨(R u80 (R Z810 u76 76) 80),Z5673,(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z2044,(R (R Z7592 u28 28) u104 104),Z2044,Z2044⟩,(R u62 Z3181 62),(R (R Z4892 u76 76) u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5050 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1205,(R (R Z5801 u63 63) u127 127),Z1205,Z1205⟩,Z2276,Z3615⟩,⟨⟨(R u7 Z340 7),Z5259,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u80 Z1640 80),Z6744,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R (R Z2582 u18 18) u52 52),Z3827⟩,⟨⟨(R u93 Z631 93),(R Z5494 u114 114),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u116 Z1864 116),Z7023,(R u116 Z1864 116),(R u116 Z1864 116)⟩,Z2913,(R (R Z4780 u76 76) u117 117)⟩,⟨⟨Z922,Z5710,Z922,Z922⟩,⟨(R u121 Z2123 121),Z7708,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 Z3306 126),Z4926⟩⟩,⟨⟨⟨Z162,(R Z5127 u84 84),Z162,Z162⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R Z5828 u109 109) u117 117),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,(R u62 Z2356 62),Z3691⟩,⟨⟨(R u65 Z422 65),Z5282,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1704 65),Z6809,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u99 Z2658 99),Z3868⟩,⟨⟨(R u80 Z691 80),(R (R Z5616 u63 63) u127 127),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1936,(R Z7147 u104 104),Z1936,Z1936⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z4847 u76 76)⟩,⟨⟨Z1023,(R Z5734 u117 117),Z1023,Z1023⟩,⟨(R Z2183 u122 122),(R (R Z7760 u28 28) u104 104),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3376,(R Z4960 u114 114)⟩⟩,⟨⟨⟨Z267,(R (R (R Z5164 u63 63) u84 84) u127 127),Z267,Z267⟩,⟨(R u90 Z1421 90),(R (R (R Z5856 u63 63) u114 114) u127 127),(R u90 Z1421 90),(R u90 Z1421 90)⟩,Z2403,Z3738⟩,⟨⟨(R Z488 u76 76),(R Z5303 u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1760,(R Z6858 u104 104),Z1760,Z1760⟩,(R u62 Z2777 62),Z4548⟩,⟨⟨(R u71 Z746 71),(R (R Z5646 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1977,(R Z7267 u104 104),Z1977,Z1977⟩,(R Z3069 u127 127),(R Z4871 u76 76)⟩,⟨⟨(R u82 Z1109 82),(R Z5755 u114 114),(R u82 Z1109 82),(R u82 Z1109 82)⟩,(R u99 Z2230 99),Z3443,Z5002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5030 u109 109) u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1167 71),(R Z5784 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2258,Z3525⟩,⟨⟨(R u71 Z321 71),Z5240,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1585,Z6713,Z1585,Z1585⟩,(R u80 Z2490 80),Z3784⟩,⟨⟨Z550,Z5471,Z550,Z550⟩,⟨Z1833,Z6909,Z1833,Z1833⟩,(R (R Z2872 u117 117) u127 127),(R (R (R Z4750 u63 63) u76 76) u127 127)⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5686 u63 63) u109 109) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2052,Z7608,Z2052,Z2052⟩,(R u62 Z3192 62),(R (R Z4898 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z5055 u63 63) u127 127),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1217,(R Z5807 u117 117),Z1217,Z1217⟩,Z2285,Z3620⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z5266,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u80 Z1652 80),Z6752,(R u80 Z1652 80),(R u80 Z1652 80)⟩,(R Z2635 u52 52),Z3832⟩,⟨⟨Z657,(R (R (R Z5505 u63 63) u117 117) u127 127),Z657,Z657⟩,⟨Z1888,Z7044,Z1888,Z1888⟩,(R u57 Z2936 57),(R (R Z4807 u76 76) u114 114)⟩,⟨⟨Z942,Z5714,Z942,Z942⟩,⟨Z2147,Z7729,Z2147,Z2147⟩,Z3333,Z4930⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R Z5138 u84 84),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1360,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z1360,Z1360⟩,(R u62 Z2364 62),Z3710⟩,⟨⟨(R Z436 u89 89),(R Z5289 u109 109),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1726,(R Z6829 u28 28),Z1726,Z1726⟩,(R u116 Z2700 116),Z3876⟩,⟨⟨(R u7 Z716 7),(R (R Z5624 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1949,Z7167,Z1949,Z1949⟩,Z3018,(R (R Z4853 u76 76) u114 114)⟩,⟨⟨(R u93 Z1051 93),(R Z5740 u114 114),(R u93 Z1051 93),(R u93 Z1051 93)⟩,(R Z2188 u122 122),Z3384,(R Z4983 u109 109)⟩⟩,⟨⟨⟨Z287,(R Z5175 u84 84),Z287,Z287⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5860 u114 114),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2432,Z3754⟩,⟨⟨Z500,(R Z5308 u117 117),Z500,Z500⟩,⟨(R Z1764 u114 114),Z6878,(R Z1764 u114 114),(R Z1764 u114 114)⟩,(R u62 Z2786 62),(R (R (R Z4648 u63 63) u109 109) u127 127)⟩,⟨⟨(R u80 Z787 80),(R (R Z5651 u63 63) u127 127),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u7 Z1992 7),Z7280,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3094 u28 28) u64 64),(R (R Z4876 u76 76) u109 109)⟩,⟨⟨(R Z1126 u94 94),(R (R Z5760 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2242,Z3452,Z5009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5016,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1139 7),(R Z5766 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2247,Z3500⟩,⟨⟨Z293,(R (R (R Z5186 u63 63) u84 84) u127 127),Z293,Z293⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R Z5868 u63 63) u127 127),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,(R (R Z2451 u109 109) u127 127),Z3760⟩,⟨⟨Z515,Z5431,Z515,Z515⟩,⟨(R u99 Z1799 99),Z6889,(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R u126 Z2812 126),(R (R (R Z4691 u63 63) u114 114) u127 127)⟩,⟨⟨(R u80 Z800 80),Z5661,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u71 Z2019 71),(R Z7353 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u116 Z3114 116),(R (R Z4883 u76 76) u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5036 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1175 71),(R Z5789 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2264,Z3545⟩,⟨⟨(R u71 Z331 71),(R (R Z5246 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1628 u28 28) u64 64),Z6731,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R u57 Z2509 57),Z3806⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z5478,(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R u116 (R u99 Z1847 99) 116),Z6967,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,Z2878,(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127)⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5697 u63 63) u114 114) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u57 Z2089 57),(R Z7688 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3207 126),(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5071 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1230 u84 84),(R (R Z5815 u63 63) u127 127),(R Z1230 u84 84),(R Z1230 u84 84)⟩,Z2316,Z3663⟩,⟨⟨Z387,(R Z5271 u114 114),Z387,Z387⟩,⟨(R u65 Z1692 65),Z6758,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u116 (R u99 Z2645 99) 116),Z3859⟩,⟨⟨Z677,Z5601,Z677,Z677⟩,⟨(R (R Z1921 u109 109) u117 117),Z7103,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,(R u57 Z2943 57),(R Z4835 u76 76)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z5724 u63 63) u127 127),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z2162,(R Z7738 u28 28),Z2162,Z2162⟩,Z3353,Z4935⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1377,(R (R (R Z5842 u63 63) u114 114) u127 127),Z1377,Z1377⟩,(R u126 Z2388 126),Z3719⟩,⟨⟨(R u90 Z472 90),Z5296,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1740,(R Z6840 u28 28),Z1740,Z1740⟩,(R u116 (R (R Z2718 u84 84) u114 114) 116),(R (R (R Z4048 u63 63) u76 76) u127 127)⟩,⟨⟨(R u7 Z725 7),(R Z5632 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1969,(R Z7238 u28 28),Z1969,Z1969⟩,(R u57 Z3034 57),(R (R Z4862 u76 76) u114 114)⟩,⟨⟨Z1078,(R (R Z5746 u63 63) u127 127),Z1078,Z1078⟩,(R u99 Z2217 99),Z3422,Z4989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5020 u63 63) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1146 7),(R (R Z5773 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2251,Z3506⟩,⟨⟨Z298,(R (R (R Z5192 u63 63) u84 84) u127 127),Z298,Z298⟩,⟨(R (R Z1521 u26 26) u29 29),Z5979,(R (R Z1521 u26 26) u29 29),(R (R Z1521 u26 26) u29 29)⟩,Z2459,Z3764⟩,⟨⟨Z535,Z5447,Z535,Z535⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6893,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,Z2825,(R (R Z4729 u63 63) u127 127)⟩,⟨⟨(R u80 (R Z807 u76 76) 80),Z5667,(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z2033,(R Z7588 u28 28),Z2033,Z2033⟩,(R Z3120 u122 122),(R (R Z4889 u76 76) u114 114)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5042 u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1197,(R (R (R Z5795 u63 63) u109 109) u127 127),Z1197,Z1197⟩,Z2271,Z3610⟩,⟨⟨(R u7 Z335 7),(R Z5254 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1637,(R Z6738 u28 28),Z1637,Z1637⟩,(R u121 Z2548 121),Z3824⟩,⟨⟨Z621,Z5489,Z621,Z621⟩,⟨(R u116 (R u99 Z1854 99) 116),(R Z6995 u28 28),(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,(R (R Z2904 u52 52) u64 64),(R Z4775 u76 76)⟩,⟨⟨(R (R (R u82 Z913 82) u84 84) u114 114),(R (R Z5706 u63 63) u127 127),(R (R (R u82 Z913 82) u84 84) u114 114),(R (R (R u82 Z913 82) u84 84) u114 114)⟩,⟨(R u121 Z2112 121),(R Z7693 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 Z3303 126),(R (R Z4915 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5121 u84 84) u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1234 u84 84),(R (R (R Z5824 u109 109) u114 114) u117 117),(R Z1234 u84 84),(R Z1234 u84 84)⟩,Z2348,Z3677⟩,⟨⟨(R u1 Z402 1),(R (R Z5276 u63 63) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6775,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R u99 Z2651 99),Z3863⟩,⟨⟨Z683,Z5610,Z683,Z683⟩,⟨Z1928,(R Z7133 u28 28),Z1928,Z1928⟩,(R u121 Z2955 121),(R Z4840 u76 76)⟩,⟨⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R Z5730 u109 109),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨Z2175,(R (R Z7754 u28 28) u104 104),Z2175,Z2175⟩,Z3372,Z4957⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5155 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1390 u89 89),(R (R Z5851 u63 63) u127 127),(R Z1390 u89 89),(R Z1390 u89 89)⟩,(R u126 Z2394 126),Z3733⟩,⟨⟨Z484,(R Z5300 u114 114),Z484,Z484⟩,⟨Z1753,(R Z6847 u28 28),Z1753,Z1753⟩,Z2744,(R (R Z4512 u63 63) u127 127)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5640 u114 114),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1974 u104 104),(R Z7253 u28 28),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u121 Z3058 121),(R (R Z4868 u76 76) u109 109)⟩,⟨⟨(R u82 Z1103 82),(R (R Z5751 u63 63) u127 127),(R u82 Z1103 82),(R u82 Z1103 82)⟩,(R u99 Z2224 99),Z3437,Z4997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5027,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1161 71),(R Z5779 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2255,Z3515⟩,⟨⟨(R u7 Z317 7),Z5236,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1579 u29 29) u63 63),Z6191,(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,(R (R Z2480 u16 16) u64 64),Z3780⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R Z5458 u114 114),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1818,Z6898,Z1818,Z1818⟩,(R Z2849 u63 63),(R Z4741 u76 76)⟩,⟨⟨Z811,(R Z5674 u114 114),Z811,Z811⟩,⟨Z2046,(R Z7593 u28 28),Z2046,Z2046⟩,(R u62 Z3182 62),(R (R (R (R Z4893 u63 63) u76 76) u114 114) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5051 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1207,(R Z5804 u114 114),Z1207,Z1207⟩,Z2279,Z3616⟩,⟨⟨(R u7 Z341 7),Z5261,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u80 Z1642 80),Z6745,(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R (R Z2584 u18 18) u52 52),Z3828⟩,⟨⟨(R u93 Z637 93),(R (R (R Z5498 u63 63) u114 114) u127 127),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1871,Z7041,Z1871,Z1871⟩,(R u116 Z2922 116),(R Z4781 u76 76)⟩,⟨⟨Z926,(R Z5711 u114 114),Z926,Z926⟩,⟨(R u121 Z2125 121),Z7719,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3315 u127 127),Z4927⟩⟩,⟨⟨⟨Z163,(R Z5128 u84 84),Z163,Z163⟩,⟨Z1341,(R (R (R Z5831 u63 63) u109 109) u127 127),Z1341,Z1341⟩,(R u62 Z2358 62),Z3696⟩,⟨⟨(R u65 Z424 65),(R (R Z5284 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1712,Z6814,Z1712,Z1712⟩,(R u99 Z2659 99),Z3873⟩,⟨⟨(R u80 Z693 80),(R Z5617 u109 109),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1937,(R Z7158 u104 104),Z1937,Z1937⟩,(R u62 (R u57 Z2966 57) 62),(R (R (R Z4848 u63 63) u76 76) u127 127)⟩,⟨⟨(R Z1044 u29 29),(R (R Z5737 u63 63) u127 127),(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R Z2185 u122 122),Z3378,(R (R Z4965 u63 63) u127 127)⟩⟩,⟨⟨⟨Z268,(R (R Z5165 u84 84) u109 109),Z268,Z268⟩,⟨(R u90 Z1424 90),(R (R Z5857 u114 114) u117 117),(R u90 Z1424 90),(R u90 Z1424 90)⟩,Z2405,Z3739⟩,⟨⟨Z493,Z5304,Z493,Z493⟩,⟨(R Z1761 u114 114),(R Z6869 u104 104),(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R u62 Z2780 62),(R Z4575 u117 117)⟩,⟨⟨(R u71 Z748 71),(R Z5648 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1981 7),Z7268,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3071,(R (R Z4872 u76 76) u117 117)⟩,⟨⟨(R u82 Z1114 82),(R Z5757 u117 117),(R u82 Z1114 82),(R u82 Z1114 82)⟩,(R u99 Z2232 99),Z3446,(R Z5006 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5032 u109 109) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1169 71),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2259,Z3528⟩,⟨⟨(R u71 Z322 71),(R Z5241 u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u93 Z1590 93),Z6723,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u80 Z2493 80),Z3789⟩,⟨⟨Z555,(R (R Z5472 u63 63) u127 127),Z555,Z555⟩,⟨Z1836,Z6911,Z1836,Z1836⟩,(R (R Z2873 u117 117) u127 127),(R (R Z4751 u76 76) u84 84)⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z5690,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z2053,Z7619,Z2053,Z2053⟩,(R u62 Z3193 62),(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5056 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1222,Z5808,Z1222,Z1222⟩,(R Z2290 u76 76),Z3632⟩,⟨⟨(R u71 Z363 71),(R (R Z5267 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1654 u94 94),Z6753,(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R (R Z2637 u35 35) u52 52),Z3833⟩,⟨⟨Z660,(R (R Z5507 u63 63) u127 127),Z660,Z660⟩,⟨Z1893,Z7047,Z1893,Z1893⟩,(R u57 Z2938 57),(R (R (R Z4812 u63 63) u76 76) u127 127)⟩,⟨⟨Z943,Z5715,Z943,Z943⟩,⟨Z2151,(R Z7733 u28 28),Z2151,Z2151⟩,Z3335,(R Z4931 u114 114)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z5140 u84 84) u109 109),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R Z1365 u28 28),(R Z5835 u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u62 Z2365 62),Z3712⟩,⟨⟨Z440,(R Z5290 u109 109),Z440,Z440⟩,⟨Z1729,Z6831,Z1729,Z1729⟩,(R u116 Z2709 116),Z3877⟩,⟨⟨(R u7 Z719 7),(R Z5625 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1950,Z7169,Z1950,Z1950⟩,(R u57 Z3020 57),(R (R Z4855 u76 76) u117 117)⟩,⟨⟨(R u93 Z1054 93),(R Z5741 u114 114),(R u93 Z1054 93),(R u93 Z1054 93)⟩,Z2189,Z3385,Z4984⟩⟩,⟨⟨⟨Z289,(R Z5176 u84 84),Z289,Z289⟩,⟨(R u93 Z1487 93),(R (R (R Z5861 u63 63) u114 114) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2434,Z3756⟩,⟨⟨Z503,(R (R (R Z5309 u63 63) u117 117) u127 127),Z503,Z503⟩,⟨(R u99 Z1793 99),Z6880,(R u99 Z1793 99),(R u99 Z1793 99)⟩,(R u62 Z2787 62),(R (R Z4677 u114 114) u117 117)⟩,⟨⟨(R u80 Z788 80),(R (R Z5652 u63 63) u127 127),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u7 Z1993 7),Z7289,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z4877 u76 76) u109 109) u114 114)⟩,⟨⟨Z1129,(R Z5761 u109 109),Z1129,Z1129⟩,Z2243,Z3454,(R (R Z5011 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5017 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1141 7),(R (R (R Z5767 u63 63) u109 109) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2248,Z3501⟩,⟨⟨Z294,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z294,Z294⟩,⟨(R u62 Z1515 62),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R Z2452 u127 127),Z3761⟩,⟨⟨Z517,Z5436,Z517,Z517⟩,⟨(R u99 Z1805 99),Z6890,(R u99 Z1805 99),(R u99 Z1805 99)⟩,(R u126 Z2813 126),(R (R (R Z4692 u63 63) u114 114) u127 127)⟩,⟨⟨(R u80 Z804 80),(R (R Z5662 u63 63) u127 127),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z7568 u28 28),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u116 Z3115 116),(R Z4886 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5038 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1183,(R (R Z5790 u109 109) u114 114),Z1183,Z1183⟩,Z2267,Z3550⟩,⟨⟨(R u71 Z332 71),Z5248,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z6735,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,(R u57 Z2512 57),Z3808⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z5480 u63 63) u127 127),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u99 Z1848 99),(R Z6987 u104 104),(R u99 Z1848 99),(R u99 Z1848 99)⟩,Z2888,(R Z4771 u76 76)⟩,⟨⟨(R u65 Z856 65),(R (R Z5701 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u57 Z2091 57),(R Z7689 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z4910 u84 84)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1231 u84 84),(R (R Z5816 u63 63) u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,Z2318,Z3670⟩,⟨⟨(R u1 Z389 1),(R Z5273 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1694 65),Z6760,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u116 Z2646 116),Z3860⟩,⟨⟨(R u80 Z679 80),(R Z5602 u114 114),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R Z1923 u109 109) u117 117),Z7114,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R u57 Z2945 57),(R (R (R Z4837 u63 63) u76 76) u127 127)⟩,⟨⟨(R Z969 u67 67),(R Z5725 u109 109),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z2166,(R Z7740 u28 28),Z2166,Z2166⟩,Z3355,(R (R Z4936 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5150 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1386,(R (R Z5846 u63 63) u127 127),Z1386,Z1386⟩,(R u126 Z2390 126),Z3722⟩,⟨⟨Z473,(R (R Z5297 u63 63) u127 127),Z473,Z473⟩,⟨Z1743,(R Z6842 u28 28),Z1743,Z1743⟩,Z2735,(R Z4237 u117 117)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5635,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1971 u104 104),Z7244,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u121 Z3046 121),(R (R Z4864 u76 76) u117 117)⟩,⟨⟨Z1079,(R Z5747 u117 117),Z1079,Z1079⟩,Z2219,Z3425,(R (R Z4990 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5022,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1148 7),(R (R Z5775 u114 114) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2252,Z3509⟩,⟨⟨(R u7 Z304 7),Z5215,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1553,Z6029,Z1553,Z1553⟩,(R Z2475 u64 64),Z3775⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z5452,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z6895,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,Z2826,(R (R Z4732 u63 63) u127 127)⟩,⟨⟨(R u80 Z808 80),Z5670,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z2041,(R Z7589 u28 28),Z2041,Z2041⟩,(R u62 (R u57 Z3129 57) 62),(R (R (R Z4890 u76 76) u114 114) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5046 u63 63) u114 114) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1199,(R Z5796 u114 114),Z1199,Z1199⟩,Z2273,Z3611⟩,⟨⟨(R u7 Z337 7),(R (R Z5257 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u80 Z1638 80),Z6739,(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R (R Z2556 u114 114) u117 117),Z3825⟩,⟨⟨(R Z625 u29 29),Z5492,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u116 Z1858 116),(R (R Z6996 u28 28) u104 104),(R u116 Z1858 116),(R u116 Z1858 116)⟩,Z2908,(R Z4777 u76 76)⟩,⟨⟨Z917,(R (R Z5707 u63 63) u127 127),Z917,Z917⟩,⟨(R u121 Z2117 121),(R Z7696 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3304 126),(R (R Z4917 u84 84) u117 117)⟩⟩,⟨⟨⟨Z155,(R Z5125 u84 84),Z155,Z155⟩,⟨(R u57 Z1251 57),(R (R Z5826 u109 109) u114 114),(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u62 Z2351 62),Z3689⟩,⟨⟨(R u65 Z415 65),Z5278,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6807,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R u99 Z2655 99),Z3864⟩,⟨⟨Z685,(R Z5611 u114 114),Z685,Z685⟩,⟨Z1931,Z7141,Z1931,Z1931⟩,(R u121 Z2956 121),(R Z4842 u76 76)⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R (R (R Z5731 u63 63) u109 109) u127 127),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2177,(R Z7756 u28 28),Z2177,Z2177⟩,Z3373,(R Z4958 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1391 u89 89),(R (R Z5852 u63 63) u127 127),(R Z1391 u89 89),(R Z1391 u89 89)⟩,Z2401,Z3735⟩,⟨⟨(R u90 Z485 90),(R Z5301 u114 114),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1756,Z6852,Z1756,Z1756⟩,Z2772,(R Z4537 u117 117)⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5642 u63 63) u114 114) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1975,Z7261,Z1975,Z1975⟩,(R u121 Z3059 121),(R Z4869 u76 76)⟩,⟨⟨Z1106,(R (R Z5752 u63 63) u127 127),Z1106,Z1106⟩,Z2225,Z3439,Z5000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5028 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1163 71),(R (R Z5782 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2256,Z3519⟩,⟨⟨(R u71 Z318 71),Z5237,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u93 Z1580 93),(R Z6493 u28 28),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u80 Z2484 80),Z3782⟩,⟨⟨(R Z545 u67 67),(R (R Z5463 u63 63) u127 127),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1829,Z6900,Z1829,Z1829⟩,(R Z2850 u63 63),(R Z4742 u76 76)⟩,⟨⟨(R u1 Z823 1),Z5678,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2047,(R Z7594 u28 28),Z2047,Z2047⟩,(R u62 Z3183 62),(R Z4895 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1210,(R Z5805 u114 114),Z1210,Z1210⟩,Z2280,Z3617⟩,⟨⟨(R u7 Z344 7),(R Z5262 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u80 Z1649 80),Z6747,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R (R Z2586 u18 18) u52 52),Z3829⟩,⟨⟨(R Z647 u109 109),Z5500,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1879,Z7042,Z1879,Z1879⟩,(R Z2928 u104 104),(R Z4782 u76 76)⟩,⟨⟨Z938,Z5712,Z938,Z938⟩,⟨(R Z2131 u109 109),(R Z7723 u104 104),(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3319,Z4928⟩⟩,⟨⟨⟨Z164,(R (R Z5132 u84 84) u114 114),Z164,Z164⟩,⟨Z1353,(R (R Z5832 u109 109) u117 117),Z1353,Z1353⟩,(R u62 Z2360 62),Z3707⟩,⟨⟨(R u65 Z428 65),(R Z5285 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1723,(R Z6819 u28 28),Z1723,Z1723⟩,(R u116 Z2697 116),Z3874⟩,⟨⟨(R Z703 u94 94),Z5618,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1945,Z7159,Z1945,Z1945⟩,(R u62 (R u57 Z2970 57) 62),(R Z4850 u76 76)⟩,⟨⟨Z1046,(R Z5738 u114 114),Z1046,Z1046⟩,(R Z2186 u122 122),Z3380,Z4980⟩⟩,⟨⟨⟨Z269,(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),Z269,Z269⟩,⟨Z1427,(R (R Z5858 u114 114) u117 117),Z1427,Z1427⟩,(R Z2426 u63 63),Z3741⟩,⟨⟨Z496,(R (R Z5306 u63 63) u127 127),Z496,Z496⟩,⟨(R Z1762 u114 114),Z6870,(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R u62 Z2781 62),(R Z4576 u117 117)⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1986 7),(R Z7278 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3092 u52 52) u64 64),(R Z4874 u76 76)⟩,⟨⟨(R u82 Z1115 82),Z5758,(R u82 Z1115 82),(R u82 Z1115 82)⟩,(R u99 Z2233 99),Z3447,Z5007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5033 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1171 71),Z5786,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2260,Z3530⟩,⟨⟨(R u71 Z324 71),Z5242,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u93 Z1591 93),Z6725,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u80 Z2499 80),Z3801⟩,⟨⟨Z561,(R Z5473 u109 109),Z561,Z561⟩,⟨(R (R Z1842 u35 35) u52 52),(R Z6912 u104 104),(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,(R (R Z2875 u117 117) u127 127),(R (R Z4755 u76 76) u84 84)⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z5692 u63 63) u127 127),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z2055,(R Z7623 u104 104),Z2055,Z2055⟩,(R (R u62 Z3194 62) u64 64),(R Z4901 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z5063 u84 84),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1223,(R (R Z5810 u63 63) u127 127),Z1223,Z1223⟩,(R Z2292 u76 76),Z3633⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z5268,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1659,(R Z6754 u28 28),Z1659,Z1659⟩,(R u116 Z2640 116),Z3839⟩,⟨⟨Z669,(R (R Z5508 u63 63) u127 127),Z669,Z669⟩,⟨Z1894,Z7052,Z1894,Z1894⟩,(R u57 Z2939 57),(R Z4828 u76 76)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z5716 u63 63) u127 127),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z2157,(R Z7735 u28 28),Z2157,Z2157⟩,Z3337,Z4932⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z5142 u84 84) u114 114),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1372,(R (R (R Z5836 u63 63) u109 109) u127 127),Z1372,Z1372⟩,(R u62 Z2367 62),Z3713⟩,⟨⟨Z444,(R (R (R Z5291 u63 63) u109 109) u127 127),Z444,Z444⟩,⟨Z1734,(R Z6834 u104 104),Z1734,Z1734⟩,(R u116 (R (R Z2714 u84 84) u114 114) 116),Z3878⟩,⟨⟨(R u7 Z720 7),(R (R Z5626 u109 109) u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1957,(R Z7217 u28 28),Z1957,Z1957⟩,(R u57 Z3021 57),(R (R (R Z4858 u63 63) u76 76) u127 127)⟩,⟨⟨(R u93 Z1060 93),(R (R (R Z5742 u63 63) u114 114) u127 127),(R u93 Z1060 93),(R u93 Z1060 93)⟩,Z2196,Z3386,(R Z4985 u114 114)⟩⟩,⟨⟨⟨Z290,(R (R (R Z5177 u63 63) u84 84) u127 127),Z290,Z290⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R Z5862 u63 63) u114 114) u127 127),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,(R (R Z2448 u109 109) u127 127),Z3757⟩,⟨⟨Z505,Z5310,Z505,Z505⟩,⟨(R u99 Z1794 99),Z6884,(R u99 Z1794 99),(R u99 Z1794 99)⟩,(R u62 Z2789 62),(R (R Z4679 u114 114) u117 117)⟩,⟨⟨(R u80 Z794 80),Z5654,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u7 Z1997 7),(R Z7322 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u116 Z3102 116),(R (R (R Z4879 u76 76) u109 109) u117 117)⟩,⟨⟨(R u7 Z1132 7),(R (R Z5762 u109 109) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2244,Z3456,(R Z5013 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5018,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1143 7),(R Z5768 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2249,Z3503⟩,⟨⟨Z295,(R Z5190 u84 84),Z295,Z295⟩,⟨(R u62 Z1516 62),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R (R Z2453 u109 109) u127 127),Z3762⟩,⟨⟨Z518,(R (R Z5442 u63 63) u127 127),Z518,Z518⟩,⟨(R u99 Z1808 99),(R Z6891 u28 28),(R u99 Z1808 99),(R u99 Z1808 99)⟩,(R u126 Z2818 126),(R (R (R Z4719 u63 63) u117 117) u127 127)⟩,⟨⟨(R u80 (R Z805 u76 76) 80),Z5663,(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z7578 u28 28),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,Z3116,(R Z4887 u76 76)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z5040,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1193,(R (R Z5792 u109 109) u117 117),Z1193,Z1193⟩,Z2269,Z3574⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z5251,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z6736,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,(R u57 Z2518 57),Z3822⟩,⟨⟨Z599,(R (R (R Z5487 u63 63) u109 109) u127 127),Z599,Z599⟩,⟨(R u116 (R u99 Z1852 99) 116),Z6988,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,(R (R Z2899 u52 52) u64 64),(R Z4773 u76 76)⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R u57 Z2093 57),(R Z7691 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u126 Z3301 126),(R (R Z4913 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1232,(R Z5821 u109 109),Z1232,Z1232⟩,Z2319,Z3674⟩,⟨⟨(R u1 Z392 1),Z5274,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1695 65),Z6761,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u116 (R u99 Z2647 99) 116),Z3861⟩,⟨⟨(R u80 Z680 80),Z5606,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1924,Z7124,Z1924,Z1924⟩,(R u57 Z2947 57),(R Z4838 u76 76)⟩,⟨⟨Z976,(R (R Z5726 u109 109) u114 114),Z976,Z976⟩,⟨Z2167,(R Z7742 u28 28),Z2167,Z2167⟩,Z3357,Z4954⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5151 u84 84) u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1388 u89 89),(R Z5847 u117 117),(R Z1388 u89 89),(R Z1388 u89 89)⟩,(R u126 Z2391 126),Z3725⟩,⟨⟨(R u90 Z476 90),(R Z5298 u114 114),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1749,(R Z6844 u28 28),Z1749,Z1749⟩,Z2740,(R (R Z4368 u63 63) u127 127)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5637 u63 63) u127 127),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1972 u104 104),(R Z7248 u28 28),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u121 Z3047 121),(R Z4866 u76 76)⟩,⟨⟨(R Z1098 u18 18),(R Z5748 u117 117),(R Z1098 u18 18),(R Z1098 u18 18)⟩,(R u99 Z2220 99),Z3427,Z4991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5023 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1149 7),(R Z5777 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2253,Z3510⟩,⟨⟨(R u7 Z306 7),(R (R Z5221 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1558,Z6031,Z1558,Z1558⟩,(R (R Z2477 u16 16) u64 64),Z3776⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z5453 u63 63) u127 127),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z6896 u104 104),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,Z2829,(R Z4734 u76 76)⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R Z5671 u63 63) u127 127),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z2042,(R Z7591 u28 28),Z2042,Z2042⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4891 u76 76) u114 114)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5048,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1200,Z5800,Z1200,Z1200⟩,Z2274,Z3613⟩,⟨⟨(R u7 Z338 7),Z5258,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1639,Z6742,Z1639,Z1639⟩,(R Z2581 u52 52),Z3826⟩,⟨⟨(R u93 Z628 93),(R (R Z5493 u63 63) u127 127),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u116 Z1860 116),(R Z6998 u28 28),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u116 Z2911 116),(R (R Z4778 u76 76) u114 114)⟩,⟨⟨Z919,(R Z5709 u109 109),Z919,Z919⟩,⟨(R u121 Z2119 121),(R Z7707 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3305 126),(R (R (R Z4920 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨Z161,(R (R (R Z5126 u63 63) u84 84) u127 127),Z161,Z161⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R (R (R Z5827 u63 63) u109 109) u114 114) u127 127),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,(R u62 Z2354 62),Z3690⟩,⟨⟨(R u65 Z418 65),(R Z5279 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1703 65),(R Z6808 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u99 Z2656 99),Z3866⟩,⟨⟨(R u80 Z689 80),Z5614,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1935,Z7146,Z1935,Z1935⟩,(R u121 Z2961 121),(R (R Z4843 u76 76) u114 114)⟩,⟨⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R Z5732 u114 114),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨Z2180,(R (R Z7759 u28 28) u104 104),Z2180,Z2180⟩,Z3375,Z4959⟩⟩,⟨⟨⟨Z247,(R Z5163 u84 84),Z247,Z247⟩,⟨(R Z1393 u89 89),(R Z5854 u114 114),(R Z1393 u89 89),(R Z1393 u89 89)⟩,Z2402,Z3737⟩,⟨⟨(R u90 Z486 90),(R (R (R Z5302 u63 63) u114 114) u127 127),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1759 u114 114),Z6857,(R Z1759 u114 114),(R Z1759 u114 114)⟩,(R u62 Z2774 62),(R Z4539 u117 117)⟩,⟨⟨(R u71 Z745 71),(R Z5643 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1976 u104 104),Z7266,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u121 Z3060 121),(R (R Z4870 u76 76) u114 114)⟩,⟨⟨(R u82 Z1108 82),Z5754,(R u82 Z1108 82),(R u82 Z1108 82)⟩,(R u99 Z2226 99),Z3441,(R (R Z5001 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5029 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1165 71),(R Z5783 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2257,Z3524⟩,⟨⟨(R u71 Z320 71),Z5238,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u93 Z1582 93),(R Z6495 u28 28),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u80 Z2487 80),Z3783⟩,⟨⟨Z548,(R Z5465 u109 109),Z548,Z548⟩,⟨Z1831,(R Z6907 u28 28),Z1831,Z1831⟩,(R Z2851 u63 63),(R (R Z4745 u76 76) u114 114)⟩,⟨⟨(R u1 Z825 1),(R (R Z5679 u63 63) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2050,(R Z7596 u28 28),Z2050,Z2050⟩,(R u62 Z3191 62),(R (R (R Z4897 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5054,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1212,(R (R (R Z5806 u63 63) u114 114) u127 127),Z1212,Z1212⟩,Z2282,Z3619⟩,⟨⟨(R u71 Z361 71),(R Z5264 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u80 Z1651 80),Z6751,(R u80 Z1651 80),(R u80 Z1651 80)⟩,Z2613,Z3830⟩,⟨⟨Z652,(R (R Z5502 u63 63) u127 127),Z652,Z652⟩,⟨Z1885,(R Z7043 u28 28),Z1885,Z1885⟩,(R u57 Z2935 57),(R (R (R Z4783 u63 63) u76 76) u127 127)⟩,⟨⟨Z940,(R Z5713 u117 117),Z940,Z940⟩,⟨Z2136,Z7727,Z2136,Z2136⟩,Z3326,(R Z4929 u109 109)⟩⟩,⟨⟨⟨Z166,(R (R (R Z5137 u63 63) u84 84) u127 127),Z166,Z166⟩,⟨Z1358,(R (R Z5833 u109 109) u117 117),Z1358,Z1358⟩,(R u62 Z2362 62),Z3708⟩,⟨⟨(R u65 Z431 65),(R (R Z5286 u109 109) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1724,Z6825,Z1724,Z1724⟩,(R u116 Z2698 116),Z3875⟩,⟨⟨Z705,(R Z5619 u114 114),Z705,Z705⟩,⟨Z1948,(R Z7163 u104 104),Z1948,Z1948⟩,(R u62 (R u57 Z2971 57) 62),(R Z4852 u76 76)⟩,⟨⟨(R Z1049 u29 29),(R (R Z5739 u114 114) u117 117),(R Z1049 u29 29),(R Z1049 u29 29)⟩,(R Z2187 u122 122),Z3382,Z4982⟩⟩,⟨⟨⟨Z270,(R (R Z5172 u84 84) u114 114),Z270,Z270⟩,⟨(R u90 Z1433 90),(R (R (R (R Z5859 u63 63) u114 114) u117 117) u127 127),(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R Z2427 u63 63),Z3750⟩,⟨⟨Z499,(R Z5307 u117 117),Z499,Z499⟩,⟨(R Z1763 u114 114),(R Z6874 u104 104),(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u62 Z2783 62),(R (R Z4620 u63 63) u127 127)⟩,⟨⟨(R u71 Z751 71),Z5650,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1987 7),Z7279,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z4875 u63 63) u76 76) u127 127)⟩,⟨⟨(R u82 Z1121 82),Z5759,(R u82 Z1121 82),(R u82 Z1121 82)⟩,Z2238,Z3449,(R Z5008 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5034 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1172 71),(R (R Z5787 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2261,Z3531⟩,⟨⟨(R u71 Z325 71),(R Z5243 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1604 u127 127),(R Z6726 u104 104),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R Z2501 u104 104),Z3803⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z5474,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R Z1844 u52 52),Z6913,(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R Z2876 u127 127),(R (R Z4759 u76 76) u84 84)⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R Z5694 u114 114) u117 117),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z2083,Z7627,Z2083,Z2083⟩,(R u126 Z3201 126),(R (R (R Z4902 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5064 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1228,(R (R (R Z5813 u63 63) u117 117) u127 127),Z1228,Z1228⟩,(R Z2293 u76 76),Z3635⟩,⟨⟨(R u71 Z366 71),(R Z5269 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u1 Z1666 1),Z6755,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u116 (R u99 Z2642 99) 116),Z3854⟩,⟨⟨(R Z675 u16 16),Z5591,(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R Z1919 u109 109),Z7096,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u57 Z2940 57),(R Z4831 u76 76)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5718,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z2159,(R (R Z7736 u28 28) u104 104),Z2159,Z2159⟩,Z3351,(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5144 u84 84) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1373,(R (R (R Z5837 u63 63) u109 109) u127 127),Z1373,Z1373⟩,(R u62 Z2368 62),Z3715⟩,⟨⟨Z453,(R Z5294 u117 117),Z453,Z453⟩,⟨Z1735,Z6835,Z1735,Z1735⟩,(R u116 (R (R Z2715 u84 84) u114 114) 116),Z3879⟩,⟨⟨(R u7 Z722 7),(R Z5630 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1959,Z7223,Z1959,Z1959⟩,(R u57 Z3022 57),(R Z4859 u76 76)⟩,⟨⟨(R Z1072 u117 117),(R Z5743 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,Z2212,Z3388,Z4986⟩⟩,⟨⟨⟨Z291,(R (R (R Z5179 u84 84) u114 114) u117 117),Z291,Z291⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R Z5865 u63 63) u117 117) u127 127),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,(R Z2449 u109 109),Z3758⟩,⟨⟨Z512,(R (R Z5311 u63 63) u127 127),Z512,Z512⟩,⟨(R u99 Z1796 99),Z6885,(R u99 Z1796 99),(R u99 Z1796 99)⟩,(R u62 Z2790 62),(R (R Z4680 u114 114) u117 117)⟩,⟨⟨(R u80 Z798 80),(R Z5655 u109 109),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z7328,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u116 Z3105 116),(R (R Z4881 u76 76) u109 109)⟩,⟨⟨(R u7 Z1135 7),(R (R Z5764 u109 109) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2245,Z3458,Z5014⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23865 ok23865)
