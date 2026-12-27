import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s24484 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1138800) (lf 57349) (lf 57349)) (node (lf 6862972516324592599178) (lf 112163608428616) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1679437) (lf 101166210785318) (lf 1679437) (lf 1679437)) (node (lf 13577312604388730732592) (lf 8191237171017337569328) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 221195) (lf 85769020735512) (lf 221195) (lf 221195)) (node (lf 3691405331) (lf 864785693569187884) (lf 3691405331) (lf 3691405331)) (node (lf 941365585509941392) (lf 6493929530858903093260) (lf 941365585509941392) (lf 941365585509941392)) (lf 3260675)) (node (node (lf 1728659) (lf 123152819290136) (lf 1728659) (lf 1728659)) (node (lf 4362592311) (lf 9150593966940080570422) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 7010510428015306260502) (lf 1826911) (lf 1826911)) (lf 3522871)) (node (node (lf 6375596055) (lf 9150539909450900865052) (lf 6375596055) (lf 6375596055)) (node (lf 125907571876035) (lf 109958277021768) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108608413863) (lf 114361557975072) (lf 128108608413863) (lf 128108608413863)) (lf 3441003))) (node (node (node (lf 1138823) (lf 864791188308672523) (lf 1138823) (lf 1138823)) (node (lf 97318390292621) (lf 14227783764) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886871693) (lf 7231817306008113594376) (lf 130305886871693) (lf 130305886871693)) (node (lf 991349) (lf 999907981276201030) (lf 991349) (lf 991349))) (node (node (lf 95118293049477) (lf 918828887084204056) (lf 95118293049477) (lf 95118293049477)) (node (lf 34638307581975) (lf 94565114232876) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531287651155091538) (lf 7010510422517748121612) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 3195149)) (node (node (lf 47830836387863) (lf 123155772080156) (lf 47830836387863) (lf 47830836387863)) (node (lf 864796144299327646) (lf 900822187169611834) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1585320401323032608) (lf 8560145016600784257046) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3522881)) (node (node (lf 87046200935750735069642768) (lf 85769424027676) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8412670172896167501956) (lf 112157300277324) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66528037642341) (lf 8560081973902582349860) (lf 66528037642341) (lf 66528037642341)) (lf 3539321))) (node (node (node (lf 1122437) (lf 1026930672914726923) (lf 1122437) (lf 1122437)) (node (lf 3288719399) (lf 15033303136) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 7674593206973476683784) (lf 5302214727) (lf 5302214727)) (node (lf 16577781943) (lf 8560289157077627813956) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433739) (lf 102262098051096) (lf 1433739) (lf 1433739)) (node (lf 12953526455) (lf 7822257256844736544822) (lf 12953526455) (lf 12953526455)) (node (lf 16711950537) (lf 909828289194442764) (lf 16711950537) (lf 16711950537)) (lf 3244315)) (node (node (lf 10404098780955983101962) (lf 774704904928591900) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 140750441922736) (lf 1008908578226700346) (lf 140750441922736) (lf 140750441922736)) (node (lf 15369789603) (lf 828755800259641370) (lf 15369789603) (lf 15369789603)) (lf 3375437)) (node (node (lf 15235113123) (lf 102266795671606) (lf 15235113123) (lf 15235113123)) (node (lf 40136939708425) (lf 116555346788436) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 936849888703545382) (lf 1941613) (lf 1941613)) (lf 196619))) (node (node (node (lf 1630343) (lf 7516897291) (lf 1630343) (lf 1630343)) (node (lf 62126769446957) (lf 7084387488397454164012) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192781) (lf 7305766411889671651336) (lf 62128917192781) (lf 62128917192781)) (lf 892989)) (node (node (lf 3288604689) (lf 1008918473160097816) (lf 3288604689) (lf 3288604689)) (node (lf 104466155454634) (lf 8412634131997808754742) (lf 104466155454634) (lf 104466155454634)) (node (lf 6510321749) (lf 6272586621870053474326) (lf 6510321749) (lf 6510321749)) (lf 3211559)) (node (node (lf 51129505521677) (lf 864776897878818844) (lf 51129505521677) (lf 51129505521677)) (node (lf 8338874188302428700867) (lf 8412724209487914467392) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108474179749) (lf 7674755346455666966554) (lf 128108474179749) (lf 128108474179749)) (lf 3178845)) (node (node (lf 10846928735012479320070) (lf 12482953274) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15638012103) (lf 1117018059967332438) (lf 15638012103) (lf 15638012103)) (node (lf 925803) (lf 7453340383171314171946) (lf 925803) (lf 925803)) (lf 12483387450)))) (node (node (node (node (lf 548869) (lf 837764092583575563) (lf 548869) (lf 548869)) (node (lf 837765199679471754) (lf 126457259802696) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 42336231399437) (lf 6272523563778688778248) (lf 42336231399437) (lf 42336231399437)) (node (lf 974931) (lf 8560199074089963962416) (lf 974931) (lf 974931))) (node (node (lf 1269899) (lf 12214255640) (lf 1269899) (lf 1269899)) (node (lf 1466531) (lf 900814490588217388) (lf 1466531) (lf 1466531)) (node (lf 1728595) (lf 7305586270103599759372) (lf 1728595) (lf 1728595)) (lf 3449251)) (node (node (lf 12013756563) (lf 1117018059967332376) (lf 12013756563) (lf 12013756563)) (node (lf 4228309039) (lf 1035927977370370102) (lf 4228309039) (lf 4228309039)) (node (lf 6376054863) (lf 7305676347593705472022) (lf 6376054863) (lf 6376054863)) (lf 3506491)) (node (node (lf 12819095703) (lf 85769423863836) (lf 12819095703) (lf 12819095703)) (node (lf 117111747322053) (lf 1026930673720262728) (lf 117111747322053) (lf 117111747322053)) (node (lf 1108013067185963174) (lf 891820483057057824) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3408241))) (node (node (node (lf 1597579) (lf 918836583665713163) (lf 1597579) (lf 1597579)) (node (lf 130303739125901) (lf 14227947604) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510062301325) (lf 936823494652723208) (lf 121510062301325) (lf 121510062301325)) (node (lf 991351) (lf 999913478834339920) (lf 991351) (lf 991351))) (node (node (lf 6346382602072256233604) (lf 1026915279751708696) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105015777091751) (lf 1008900881645305900) (lf 105015777091751) (lf 105015777091751)) (node (lf 1745107) (lf 7010528436916257636364) (lf 1745107) (lf 1745107)) (lf 3162383)) (node (node (lf 84023517438318590189256710) (lf 10469900316) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1581121) (lf 918836585679126586) (lf 1581121) (lf 1581121)) (node (lf 17248821471) (lf 8560172038198548529174) (lf 17248821471) (lf 17248821471)) (lf 3227973)) (node (node (lf 2617548835) (lf 102266124582956) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 1008918473831350348) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282196222757368004680) (lf 7674701308757696561188) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3391869))) (node (node (node (lf 11074117765) (lf 112155958018059) (lf 11074117765) (lf 11074117765)) (node (lf 4228243499) (lf 15301738596) (lf 4228243499) (lf 4228243499)) (node (lf 647239) (lf 828759097586614280) (lf 647239) (lf 647239)) (node (lf 1693419988264583272) (lf 8191291228506517274698) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1433759) (lf 1026926274868150296) (lf 1433759) (lf 1433759)) (node (lf 136352328261814) (lf 837769593765707830) (lf 136352328261814) (lf 136352328261814)) (node (lf 16644833480) (lf 7231979437793722482700) (lf 16644833480) (lf 16644833480)) (lf 3440925)) (node (node (lf 10671595675) (lf 7084387479601361141788) (lf 10671595675) (lf 10671595675)) (node (lf 5033730115) (lf 1026922977138868282) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 7453250302382673575962) (lf 1876069) (lf 1876069)) (lf 3178833)) (node (node (lf 55528357404677) (lf 116560447045686) (lf 55528357404677) (lf 55528357404677)) (node (lf 57729796874309) (lf 1008922872280514644) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742765) (lf 8191210143922015158310) (lf 7315742765) (lf 7315742765)) (lf 7516389383))) (node (node (node (lf 79791760533807327459983364) (lf 125351842578439) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 91882494649641645491191824) (lf 8412553061706957799468) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 101553901283135817486237712) (lf 7674728314962298044424) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2105565)) (node (node (lf 11879456909) (lf 1117004865827602456) (lf 11879456909) (lf 11879456909)) (node (lf 4362575931) (lf 8265096208204882935862) (lf 4362575931) (lf 4362575931)) (node (lf 6241820701) (lf 747680004065984534) (lf 6241820701) (lf 6241820701)) (lf 3195179)) (node (node (lf 85837127663781805736280076) (lf 900805694495195164) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 46734412161093) (lf 9150593972437638709312) (lf 46734412161093) (lf 46734412161093)) (node (lf 1044961022799544484) (lf 101166210138144) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3408225)) (node (node (lf 127005875298467) (lf 12483166266) (lf 127005875298467) (lf 127005875298467)) (node (lf 15638012101) (lf 136347495776342) (lf 15638012101) (lf 15638012101)) (node (lf 876647) (lf 8560181056392919564330) (lf 876647) (lf 876647)) (lf 13690830859)))) (node (node (node (node (lf 286739) (lf 94563771711499) (lf 286739) (lf 286739)) (node (lf 24741897609229) (lf 116561923440716) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947084) (lf 7305541231908302716936) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13651122103079349665842) (lf 999903583229689918) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 42334217805837) (lf 13690830872) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282388627) (lf 918828889097732140) (lf 12282388627) (lf 12282388627)) (node (lf 1745107) (lf 6272586616372495335436) (lf 1745107) (lf 1745107)) (lf 3383707)) (node (node (lf 1286277) (lf 94568469331996) (lf 1286277) (lf 1286277)) (node (lf 106115691405487) (lf 7527136375461634375738) (lf 106115691405487) (lf 106115691405487)) (node (lf 123160269275294) (lf 7674638250666331865110) (lf 123160269275294) (lf 123160269275294)) (lf 3244351)) (node (node (lf 53328528793625) (lf 1008892085552283676) (lf 53328528793625) (lf 53328528793625)) (node (lf 125907571875973) (lf 1117002666804641864) (lf 125907571875973) (lf 125907571875973)) (node (lf 1108012517094375590) (lf 1044943972181000224) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3391859))) (node (node (node (lf 7158066364012550996100) (lf 918839882200645643) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 15301640278) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 6493992579054663139336) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974951) (lf 8560172060188781084734) (lf 974951) (lf 974951))) (node (node (lf 253963) (lf 837769590141796376) (lf 253963) (lf 253963)) (node (lf 105015642841255) (lf 1026915280557473836) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232641372183) (lf 8560054939110678544396) (lf 52232641372183) (lf 52232641372183)) (lf 3293455)) (node (node (lf 100065692762246) (lf 7084324429206577840156) (lf 100065692762246) (lf 100065692762246)) (node (lf 1441187619047604256) (lf 8486457139288823463994) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1153045214564942032) (lf 8560226081394077073430) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3227975)) (node (node (lf 11208532131) (lf 116559775957036) (lf 11208532131) (lf 11208532131)) (node (lf 127007083520195) (lf 1026932872743518284) (lf 127007083520195) (lf 127007083520195)) (node (lf 136904835915977) (lf 7674737337554715590692) (lf 136904835915977) (lf 136904835915977)) (lf 3506557))) (node (node (node (lf 13221798021) (lf 112157702848519) (lf 13221798021) (lf 13221798021)) (node (lf 516143) (lf 136354877866086) (lf 516143) (lf 516143)) (node (lf 14966989007) (lf 8560081958509419560968) (lf 14966989007) (lf 14966989007)) (lf 16712130793)) (node (node (lf 1187857) (lf 1116998268757737496) (lf 1187857) (lf 1187857)) (node (lf 11584834534455804051498) (lf 8412580088802280210486) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 14966939803) (lf 8560145011103226118156) (lf 14966939803) (lf 14966939803)) (lf 3178785)) (node (node (lf 12550660251) (lf 9150422815860589019164) (lf 12550660251) (lf 12550660251)) (node (lf 13624713411) (lf 918839884214009920) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304034852) (lf 909828290133966874) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3342675)) (node (node (lf 11611185315) (lf 126456051843126) (lf 11611185315) (lf 11611185315)) (node (lf 12101532530700077023300) (lf 1035944469642133588) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7315693645) (lf 8560172046994641551398) (lf 7315693645) (lf 7315693645)) (lf 85769020735499))) (node (node (node (lf 79174032212100) (lf 10469212184) (lf 79174032212100) (lf 79174032212100)) (node (lf 864788446912544912) (lf 9150422824656682041388) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 114912858317001) (lf 8560181037701221892104) (lf 114912858317001) (lf 114912858317001)) (lf 778303)) (node (node (lf 14027202705) (lf 116555749425176) (lf 14027202705) (lf 14027202705)) (node (lf 4362575901) (lf 9150539923744552026166) (lf 4362575901) (lf 4362575901)) (node (lf 1810645) (lf 1044917583901622294) (lf 1810645) (lf 1810645)) (lf 3457325)) (node (node (lf 2214846491) (lf 8412634117704157593628) (lf 2214846491) (lf 2214846491)) (node (lf 55530505150469) (lf 105560633327680) (lf 55530505150469) (lf 55530505150469)) (node (lf 7047274567) (lf 101166881308704) (lf 7047274567) (lf 7047274567)) (lf 3539297)) (node (node (lf 1035927981531652230) (lf 116561118134336) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15638012041) (lf 1035951066711900256) (lf 15638012041) (lf 15638012041)) (node (lf 13503521123394619293742) (lf 1044936280431722544) (lf 13503521123394619293742) (lf 13503521123394619293742)) (lf 15033171975)))) (node (node (node (node (lf 1138821) (lf 94565516541959) (lf 1138821) (lf 1138821)) (node (lf 90673421238059478307651620) (lf 126457528238156) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121510062301387) (lf 828744803935240200) (lf 121510062301387) (lf 121510062301387)) (node (lf 1859795) (lf 936856486981271620) (lf 1859795) (lf 1859795))) (node (node (lf 81000834017453136196747268) (lf 868376) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1466533) (lf 8412670155297269645356) (lf 1466533) (lf 1466533)) (node (lf 1728659) (lf 1044912086343483404) (lf 1728659) (lf 1728659)) (lf 3260681)) (node (node (lf 1237015) (lf 109961632350236) (lf 1237015) (lf 1237015)) (node (lf 105015911309487) (lf 8486367067296275890234) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332555735073) (lf 891813891356016662) (lf 53332555735073) (lf 53332555735073)) (lf 3408193)) (node (node (lf 35736342700049) (lf 1026906484061798428) (lf 35736342700049) (lf 35736342700049)) (node (lf 125908377182341) (lf 954875278302806092) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731273498697) (lf 6494019616045590200356) (lf 57731273498697) (lf 57731273498697)) (lf 3424633))) (node (node (node (lf 2483134469) (lf 105562445267008) (lf 2483134469) (lf 2483134469)) (node (lf 1062944631225090188) (lf 16643981398) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436465227) (lf 8560027915313891016712) (lf 5436465227) (lf 5436465227)) (node (lf 7986798647) (lf 7674737355146901635140) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302673) (lf 1116992771199516696) (lf 1302673) (lf 1302673)) (node (lf 9076653869361651925142) (lf 94565517049900) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104422856248573974) (lf 8560081960708442816524) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3293463)) (node (node (lf 153933775577110) (lf 774704903586414620) (lf 153933775577110) (lf 153933775577110)) (node (lf 141300197695665) (lf 1026922976333447226) (lf 141300197695665) (lf 141300197695665)) (node (lf 6778806339) (lf 828753601236353050) (lf 6778806339) (lf 6778806339)) (lf 3457353)) (node (node (lf 11476983971) (lf 126455380754476) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177349128326) (lf 112157703094348) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355080093896) (lf 855785095410728998) (lf 136355080093896) (lf 136355080093896)) (lf 3408255))) (node (node (node (lf 581639) (lf 116555346771979) (lf 581639) (lf 581639)) (node (lf 11745452199) (lf 6863008545114027376684) (lf 11745452199) (lf 11745452199)) (node (lf 1712209) (lf 936849886690279432) (lf 1712209) (lf 1712209)) (lf 17249018041)) (node (node (lf 5435957261) (lf 1008916274136809496) (lf 5435957261) (lf 5435957261)) (node (lf 11584834533905444192282) (lf 900819988146356278) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 122060556288154) (lf 8191246158425383026700) (lf 122060556288154) (lf 122060556288154)) (lf 3326241)) (node (node (lf 18143888236557) (lf 864776896133988380) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161600707) (lf 954868681635692608) (lf 14161600707) (lf 14161600707)) (node (lf 130307497681061) (lf 7453340374375221149722) (lf 130307497681061) (lf 130307497681061)) (lf 3473749)) (node (node (lf 15369347237) (lf 105565599039546) (lf 15369347237) (lf 15369347237)) (node (lf 128106595147973) (lf 1117009263874408532) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676909) (lf 936849888971980842) (lf 15906676909) (lf 15906676909)) (lf 11543863340))) (node (node (node (lf 109960827576454) (lf 900805692213133336) (lf 109960827576454) (lf 109960827576454)) (node (lf 105564995944592) (lf 864785692227010604) (lf 105564995944592) (lf 105564995944592)) (node (lf 114912724066449) (lf 5682272791614206427148) (lf 114912724066449) (lf 114912724066449)) (lf 17248821441)) (node (node (lf 5570256915) (lf 7516897304) (lf 5570256915) (lf 5570256915)) (node (lf 35738356244535) (lf 100063075024950) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305037) (lf 7231862349700968775702) (lf 15101305037) (lf 15101305037)) (lf 3309873)) (node (node (lf 2080595991) (lf 8265096193911231774748) (lf 2080595991) (lf 2080595991)) (node (lf 97926681115941660810297348) (lf 918844282260521032) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108608643271) (lf 104465953177632) (lf 128108608643271) (lf 128108608643271)) (lf 3506533)) (node (node (lf 90067113590792198824411146) (lf 126456722931776) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893214411) (lf 1117018059967381604) (lf 13893214411) (lf 13893214411)) (node (lf 62129722695761) (lf 7674701315354766327856) (lf 62129722695761) (lf 62129722695761)) (lf 868363))))) (node (node (node (node (node (lf 90117) (lf 16643981323) (lf 90117) (lf 90117)) (node (lf 783720904639398026) (lf 116561655005256) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535388921925) (lf 101166881873968) (lf 44535388921925) (lf 44535388921925)) (node (lf 974965) (lf 8560172052492199690288) (lf 974965) (lf 974965))) (node (node (lf 352267) (lf 85769423388696) (lf 352267) (lf 352267)) (node (lf 3959840787) (lf 864785693971841068) (lf 3959840787) (lf 3959840787)) (node (lf 1008921229322190992) (lf 828744804203675660) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3318163)) (node (node (lf 10403111059) (lf 1117015860944044056) (lf 10403111059) (lf 10403111059)) (node (lf 4362592303) (lf 1026920777712959542) (lf 4362592303) (lf 4362592303)) (node (lf 53332690001999) (lf 7305658333195195957270) (lf 53332690001999) (lf 53332690001999)) (lf 3359035)) (node (node (lf 10671579287) (lf 1026906483659030556) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289283) (lf 109958679674952) (lf 117111747289283) (lf 117111747289283)) (node (lf 127008828350631) (lf 122058139484192) (lf 127008828350631) (lf 127008828350631)) (lf 3457387))) (node (node (node (lf 1335431) (lf 918834388870463542) (lf 1335431) (lf 1335431)) (node (lf 130304007577771) (lf 123159530176596) (lf 130304007577771) (lf 130304007577771)) (node (lf 121510062301381) (lf 101164196823048) (lf 121510062301381) (lf 121510062301381)) (node (lf 958565) (lf 1044943977549987910) (lf 958565) (lf 958565))) (node (node (lf 112710479093893) (lf 954857684640038936) (lf 112710479093893) (lf 112710479093893)) (node (lf 11437512784544503578662) (lf 94565516886060) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1531287650685304900) (lf 8191102043237306908684) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3244301)) (node (node (lf 47832447000599) (lf 125354795368476) (lf 47832447000599) (lf 47832447000599)) (node (lf 864796144299262110) (lf 900822187572265018) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101321437) (lf 7305793441184017317910) (lf 15101321437) (lf 15101321437)) (lf 3547567)) (node (node (lf 87046201075363972919820304) (lf 1116978477548781596) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1630279) (lf 112157702930508) (lf 1630279) (lf 1630279)) (node (lf 62129454227529) (lf 855785095276511268) (lf 62129454227529) (lf 62129454227529)) (lf 3187075))) (node (node (node (lf 11074084997) (lf 109958276907019) (lf 11074084997) (lf 11074084997)) (node (lf 4228259887) (lf 136354475212896) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 6494019600652427411464) (lf 6375989323) (lf 6375989323)) (node (lf 136356019617974) (lf 8560199086184591867974) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1695883) (lf 1116994970222805016) (lf 1695883) (lf 1695883)) (node (lf 16711622839) (lf 837769592020877366) (lf 16711622839) (lf 16711622839)) (node (lf 15034122440) (lf 936849886958714892) (lf 15034122440) (lf 15034122440)) (lf 3277083)) (node (node (lf 10404224882845128286218) (lf 774704905331245084) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 140750441873584) (lf 1008908578629353530) (lf 140750441873584) (lf 140750441873584)) (node (lf 15504007363) (lf 7010528444612839030810) (lf 15504007363) (lf 15504007363)) (lf 3391821)) (node (node (lf 8338730055520019054755) (lf 105565330604086) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874311) (lf 116555749441620) (lf 57729796874311) (lf 57729796874311)) (node (lf 7584194667) (lf 999900283486847014) (lf 7584194667) (lf 7584194667)) (lf 94560952975371))) (node (node (node (lf 1122313) (lf 123152416636939) (lf 1122313) (lf 1122313)) (node (lf 62126769446929) (lf 7527109346167288709164) (lf 62126769446929) (lf 62126769446929)) (node (lf 62127843418129) (lf 7674701293364533772296) (lf 62127843418129) (lf 62127843418129)) (lf 761917)) (node (node (lf 5436088337) (lf 1026932871938015256) (lf 5436088337) (lf 5436088337)) (node (lf 104466155454618) (lf 918834386655871030) (lf 104466155454618) (lf 104466155454618)) (node (lf 6510321741) (lf 7010456384819777716246) (lf 6510321741) (lf 6510321741)) (lf 3227943)) (node (node (lf 10478020867438799962124) (lf 9150449837458353291292) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1613893) (lf 8486511185782886891584) (lf 1613893) (lf 1613893)) (node (lf 130307497435301) (lf 8560226083593100328986) (lf 130307497435301) (lf 130307497435301)) (lf 3277151)) (node (node (lf 10847144907794593103878) (lf 123157785346106) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490512009) (lf 126451354222678) (lf 13490512009) (lf 13490512009)) (node (lf 925799) (lf 7674701312056231444522) (lf 925799) (lf 925799)) (lf 12885426187)))) (node (node (node (node (lf 155659) (lf 864785690750451723) (lf 155659) (lf 155659)) (node (lf 1417261) (lf 13422641224) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 6493884492663606050824) (lf 44535388872717) (lf 44535388872717)) (node (lf 811091) (lf 882809992917844030) (lf 811091) (lf 811091))) (node (node (lf 1400971) (lf 12482723864) (lf 1400971) (lf 1400971)) (node (lf 1466515) (lf 7822338316140471222316) (lf 1466515) (lf 1466515)) (node (lf 5839167571) (lf 7453160222693544607756) (lf 5839167571) (lf 5839167571)) (lf 3482023)) (node (node (lf 14161240211) (lf 126450951569432) (lf 14161240211) (lf 14161240211)) (node (lf 4228309023) (lf 9150620988537844842550) (lf 4228309023) (lf 4228309023)) (node (lf 12913153249393488019486) (lf 828759098526138390) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3522875)) (node (node (lf 14966579351) (lf 1116978477548617756) (lf 14966579351) (lf 14966579351)) (node (lf 125907840344261) (lf 1035937872572366920) (lf 125907840344261) (lf 125907840344261)) (node (lf 1044962122311188646) (lf 936856480001851424) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3457393))) (node (node (node (lf 1335443) (lf 102260353220619) (lf 1335443) (lf 1335443)) (node (lf 97318390243469) (lf 14227996756) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 1044909887320227848) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121147495) (lf 1044949475108126800) (lf 8121147495) (lf 8121147495))) (node (node (lf 7526974222789667537028) (lf 94565113888792) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105015777091735) (lf 1008900882047959084) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295916741) (lf 7305676342096147333132) (lf 14295916741) (lf 14295916741)) (lf 3211535)) (node (node (lf 84023517546408279781031942) (lf 136349911810076) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356162593) (lf 918836586081779770) (lf 35738356162593) (lf 35738356162593)) (node (lf 141302345490641) (lf 7674737329858134196246) (lf 141302345490641) (lf 141302345490641)) (lf 3342661)) (node (node (lf 2885984291) (lf 105564659515436) (lf 2885984291) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 1008918474234003532) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196226605860044872) (lf 8560145024297365651492) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3416479))) (node (node (node (lf 13221601413) (lf 1008918476045942860) (lf 13221601413) (lf 13221601413)) (node (lf 385067) (lf 136354743648356) (lf 385067) (lf 385067)) (node (lf 778319) (lf 7231916385199915925512) (lf 778319) (lf 778319)) (lf 206716307161204)) (node (node (lf 1695903) (lf 1035933474257109016) (lf 1695903) (lf 1695903)) (node (lf 1531963) (lf 9150422830154240180278) (lf 1531963) (lf 1531963)) (node (lf 136354475966664) (lf 7305766414088694906892) (lf 136354475966664) (lf 136354475966664)) (lf 3473693)) (node (node (lf 102814874558611) (lf 8412553052910864777244) (lf 102814874558611) (lf 102814874558611)) (node (lf 5570601027) (lf 9150611983537613340730) (lf 5570601027) (lf 5570601027)) (node (lf 57731139018789) (lf 7674611231267590848538) (lf 57731139018789) (lf 57731139018789)) (lf 3211601)) (node (node (lf 1315075282931302404) (lf 12214517814) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 44535120437257) (lf 1026937270387376212) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584194661) (lf 8560145025396877279270) (lf 7584194661) (lf 7584194661)) (lf 7516389387))) (node (node (node (lf 9740205138888510980100) (lf 125351842578443) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11216124835161333678096) (lf 8486340038001930223660) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 101553901350691461298487312) (lf 8191237149027105013768) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 1941725)) (node (node (lf 14026940557) (lf 1008922871206674456) (lf 14026940557) (lf 14026940557)) (node (lf 4094124077) (lf 8412670160794827784246) (lf 4094124077) (lf 4094124077)) (node (lf 6241755165) (lf 101165136347158) (lf 6241755165) (lf 6241755165)) (lf 3244331)) (node (node (lf 10537361549) (lf 900805694897848348) (lf 10537361549) (lf 10537361549)) (node (lf 55530505183301) (lf 8486529200181396406336) (lf 55530505183301) (lf 55530505183301)) (node (lf 1062975421309026468) (lf 936839987327189024) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3440993)) (node (node (lf 819750800901554310) (lf 136351925076026) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13490495625) (lf 1026943867457142880) (lf 13490495625) (lf 13490495625)) (node (lf 876623) (lf 855785096081817648) (lf 876623) (lf 876623)) (lf 14227767303)))) (node (node (node (node (lf 548883) (lf 1008900880973791243) (lf 548883) (lf 548883)) (node (lf 33538393350181) (lf 13690912844) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827939107644646129676) (lf 7453115184498247565320) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2023651) (lf 1044939579503476798) (lf 2023651) (lf 2023651))) (node (node (lf 80999653353768227677749252) (lf 14227767320) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550824099) (lf 918828889500385324) (lf 12550824099) (lf 12550824099)) (node (lf 14295916739) (lf 828747003226963980) (lf 14295916739) (lf 14295916739)) (lf 3178761)) (node (node (lf 1745053) (lf 100066027552796) (lf 1745053) (lf 1745053)) (node (lf 106115691405471) (lf 7822284280641524072506) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843297) (lf 8560081966206000955414) (lf 1843297) (lf 1843297)) (lf 3277119)) (node (node (lf 35736342732825) (lf 1008892085954936860) (lf 35736342732825) (lf 35736342732825)) (node (lf 125908377247941) (lf 954875276960628812) (lf 125908377247941) (lf 125908377247941)) (node (lf 1908841) (lf 1044949469739221024) (lf 1908841) (lf 1908841)) (lf 3252619))) (node (node (node (lf 872488965) (lf 105558888153099) (lf 872488965) (lf 872488965)) (node (lf 792728653582860428) (lf 15435874390) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854109071898132620) (lf 7231862342004387381256) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974935) (lf 7674737351848366751806) (lf 974935) (lf 974935))) (node (node (lf 385035) (lf 864791188308672536) (lf 385035) (lf 385035)) (node (lf 105015642841239) (lf 9150611975841031946284) (lf 105015642841239) (lf 105015642841239)) (node (lf 12618104422856248672326) (lf 828759097855049740) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3326223)) (node (node (lf 100066162565254) (lf 7379472334386467536924) (lf 100066162565254) (lf 100066162565254)) (node (lf 1441187618913386528) (lf 954865382698156090) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1859683) (lf 747682203089240090) (lf 1859683) (lf 1859683)) (lf 3260743)) (node (node (lf 11476967587) (lf 11543429164) (lf 11476967587) (lf 11476967587)) (node (lf 927851487757353094) (lf 9150611993433217990732) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 136904835899593) (lf 828755801064947750) (lf 136904835899593) (lf 136904835899593)) (lf 3539325))) (node (node (node (lf 73735) (lf 112157702848523) (lf 73735) (lf 73735)) (node (lf 11879702699) (lf 917610) (lf 11879702699) (lf 11879702699)) (node (lf 13893198023) (lf 855785093397463048) (lf 13893198023) (lf 13893198023)) (lf 16712130745)) (node (node (lf 1140957193) (lf 918844280247222296) (lf 1140957193) (lf 1140957193)) (node (lf 11584834534455804051482) (lf 8486367065097252634678) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14161633435) (lf 7453367388276404027404) (lf 14161633435) (lf 14161633435)) (lf 3211553)) (node (node (lf 12550627475) (lf 7379562406379015110684) (lf 12550627475) (lf 12550627475)) (node (lf 14161584323) (lf 918839884616663104) (lf 14161584323) (lf 14161584323)) (node (lf 130307766132963) (lf 936849887898239002) (lf 130307766132963) (lf 130307766132963)) (lf 3375445)) (node (node (lf 125905692565667) (lf 12214681654) (lf 125905692565667) (lf 125905692565667)) (node (lf 12101532530700077023240) (lf 1035944470044786772) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7315693613) (lf 7674737338654227218470) (lf 7315693613) (lf 7315693613)) (lf 85769423388683))) (node (node (node (lf 900799099506311300) (lf 774704900767711256) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 105564995961004) (lf 7379562415175108132908) (lf 105564995961004) (lf 105564995961004)) (node (lf 123709085573325) (lf 8560199052099731406856) (lf 123709085573325) (lf 123709085573325)) (lf 210014640521278)) (node (node (lf 936845489248239752) (lf 1117009263874179096) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 4094009373) (lf 1026920777310191670) (lf 4094009373) (lf 4094009373)) (node (lf 1810637) (lf 6272631657866327261206) (lf 1810637) (lf 1810637)) (lf 3178801)) (node (node (lf 2214846487) (lf 918820093004709916) (lf 2214846487) (lf 2214846487)) (node (lf 55531042021381) (lf 1116998268758081600) (lf 55531042021381) (lf 55531042021381)) (node (lf 7047274535) (lf 891809487940616224) (lf 7047274535) (lf 7047274535)) (lf 3391845)) (node (node (lf 1400875) (lf 12885606464) (lf 1400875) (lf 1400875)) (node (lf 8560226109437932765320) (lf 1035951067114553440) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7584161873) (lf 7231979457584931782704) (lf 7584161873) (lf 7584161873)) (lf 15033171979)))) (node (node (node (node (lf 1204357) (lf 94565516541963) (lf 1204357) (lf 1204357)) (node (lf 90673421238059478307651596) (lf 13691076684) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306155323595) (lf 7231799291609604079624) (lf 130306155323595) (lf 130306155323595)) (node (lf 1859763) (lf 999906881764573252) (lf 1859763) (lf 1859763))) (node (node (lf 95118293082253) (lf 917528) (lf 95118293082253) (lf 95118293082253)) (node (lf 1515685) (lf 954857686116761644) (lf 1515685) (lf 1515685)) (node (lf 1744981) (lf 7010501415318493364236) (lf 1744981) (lf 1744981)) (lf 3293449)) (node (node (lf 30238247673875) (lf 112160655638556) (lf 30238247673875) (lf 30238247673875)) (node (lf 105015911309471) (lf 864793390150582330) (lf 105015911309471) (lf 105015911309471)) (node (lf 1585320401457348688) (lf 999900282413105174) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3440961)) (node (node (lf 53328528744465) (lf 1026906484464451612) (lf 53328528744465) (lf 53328528744465)) (node (lf 8412670172896167502018) (lf 954875278705459276) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66528037642343) (lf 7010528450110397169700) (lf 66528037642343) (lf 66528037642343)) (lf 3449251))) (node (node (node (lf 4630618117) (lf 105560632983563) (lf 4630618117) (lf 4630618117)) (node (lf 1062946280693858444) (lf 125359358771296) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436465223) (lf 828753600028393480) (lf 5436465223) (lf 5436465223)) (node (lf 7986667575) (lf 8560181070686570725444) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433745) (lf 864793387331960856) (lf 1433745) (lf 1433745)) (node (lf 9076626847213796245654) (lf 1116987273641803820) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101239497) (lf 855785093665898508) (lf 15101239497) (lf 15101239497)) (lf 3490073)) (node (node (lf 153933305790472) (lf 8264916049926136627228) (lf 153933305790472) (lf 153933305790472)) (node (lf 106115624272048) (lf 102261695627322) (lf 106115624272048) (lf 106115624272048)) (node (lf 7181492323) (lf 7010510430214329516058) (lf 7181492323) (lf 7181492323)) (lf 3162443)) (node (node (lf 12013854883) (lf 11543593004) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 1117004865827848268) (lf 1646665) (lf 1646665)) (node (lf 136355080077512) (lf 882806693175001126) (lf 136355080077512) (lf 136355080077512)) (lf 3441023))) (node (node (node (lf 1122439) (lf 116557561544788) (lf 1122439) (lf 1122439)) (node (lf 12819226795) (lf 7084369473998944649260) (lf 12819226795) (lf 12819226795)) (node (lf 62127843434573) (lf 999900281473581064) (lf 62127843434573) (lf 62127843434573)) (lf 16712016057)) (node (node (lf 2214731785) (lf 109958276907032) (lf 2214731785) (lf 2214731785)) (node (lf 105015911276715) (lf 900819988549009462) (lf 105015911276715) (lf 105015911276715)) (node (lf 120960373571738) (lf 8560226075896518934540) (lf 120960373571738) (lf 120960373571738)) (lf 3195173)) (node (node (lf 33537319477275) (lf 8412580074508629049372) (lf 33537319477275) (lf 33537319477275)) (node (lf 15235342531) (lf 1026926274868330560) (lf 15235342531) (lf 15235342531)) (node (lf 125909316706469) (lf 7674701303260138422298) (lf 125909316706469) (lf 125909316706469)) (lf 3490133)) (node (node (lf 125905692565637) (lf 109963645616186) (lf 125905692565637) (lf 125905692565637)) (node (lf 110514274869385) (lf 123152416637014) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906480301) (lf 1044936280029069354) (lf 15906480301) (lf 15906480301)) (lf 12214255627))) (node (node (node (lf 109960827576452) (lf 85767678558232) (lf 109960827576452) (lf 109960827576452)) (node (lf 1466419) (lf 8265006130714777223212) (lf 1466419) (lf 1466419)) (node (lf 123709085556881) (lf 6051207673089068548108) (lf 123709085556881) (lf 123709085556881)) (lf 141303889002688)) (node (node (lf 1237139) (lf 1026943867054456856) (lf 1237139) (lf 1237139)) (node (lf 35738356244527) (lf 1116992771199778870) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101304989) (lf 7305649325995941199894) (lf 15101304989) (lf 15101304989)) (lf 3359031)) (node (node (lf 4228112411) (lf 8412670146501176623132) (lf 4228112411) (lf 4228112411)) (node (lf 97926681115943859833552900) (lf 9150503904843137646664) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 128108608643239) (lf 107764488110112) (lf 128108608643239) (lf 128108608643239)) (lf 3228009)) (node (node (lf 90068884478223274941366282) (lf 12885770304) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13758980291) (lf 1117018059967430756) (lf 13758980291) (lf 13758980291)) (node (lf 62129722695729) (lf 8560145030894435418160) (lf 62129722695729) (lf 62129722695729)) (lf 917511))))) (node (node (node (node (node (lf 155653) (lf 16644137080) (lf 155653) (lf 155653)) (node (lf 837765199746654346) (lf 13422477384) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 44535388921869) (lf 122058139672670) (lf 44535388921869) (lf 44535388921869)) (node (lf 958563) (lf 7674737344151785357360) (lf 958563) (lf 958563))) (node (node (lf 614411) (lf 1116978477548142616) (lf 614411) (lf 614411)) (node (lf 1499315) (lf 900814489246040108) (lf 1499315) (lf 1499315)) (node (lf 1008921229322158224) (lf 7010438364923710062604) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3326211)) (node (node (lf 12013723795) (lf 125351439925272) (lf 12013723795) (lf 12013723795)) (node (lf 4362592287) (lf 1026920778115612726) (lf 4362592287) (lf 4362592287)) (node (lf 6510338135) (lf 6494019608349008805910) (lf 6510338135) (lf 6510338135)) (lf 3391803)) (node (node (lf 12819095707) (lf 1035913683047989276) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311491) (lf 1008916274808094792) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805189808295) (lf 127555697704992) (lf 135805189808295) (lf 135805189808295)) (lf 3285391))) (node (node (node (lf 1204363) (lf 100063074762763) (lf 1204363) (lf 1204363)) (node (lf 95119232770189) (lf 125358553464916) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323589) (lf 882780298318970888) (lf 130306155323589) (lf 130306155323589)) (node (lf 958549) (lf 936859785516154954) (lf 958549) (lf 958549))) (node (node (lf 112711552835717) (lf 94563771711512) (lf 112711552835717) (lf 112711552835717)) (node (lf 11437512784544503578646) (lf 1116987273641639980) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1531287651155091524) (lf 8560036924712169029644) (lf 1531287651155091524) (lf 1531287651155091524)) (lf 3260685)) (node (node (lf 47832447049751) (lf 126454307012636) (lf 47832447049751) (lf 47832447049751)) (node (lf 864796144030826654) (lf 8412634134196832010298) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025212113) (lf 7453367393773962166294) (lf 123710025212113) (lf 123710025212113)) (lf 3178821)) (node (node (lf 87046201075363972919787536) (lf 1116978477548830748) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 56630151028807) (lf 1117004865827684428) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500738633) (lf 7231979450987862016036) (lf 66527500738633) (lf 66527500738633)) (lf 3219847))) (node (node (node (lf 13221568645) (lf 109960491778120) (lf 13221568645) (lf 13221568645)) (node (lf 401455) (lf 126459138850916) (lf 401455) (lf 401455)) (node (lf 647243) (lf 7231889363602151653384) (lf 647243) (lf 647243)) (node (lf 2039929) (lf 8560226107782356140102) (lf 2039929) (lf 2039929))) (node (node (lf 1302663) (lf 900825483422728216) (lf 1302663) (lf 1302663)) (node (lf 136902151184567) (lf 8412553067204515938358) (lf 136902151184567) (lf 136902151184567)) (node (lf 16644833492) (lf 999900281742016524) (lf 16644833492) (lf 16644833492)) (lf 3375389)) (node (node (lf 10404224882845061103626) (lf 9150359765465805717532) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1597507) (lf 9150593969139103825978) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 7231889373497756303386) (lf 15504007331) (lf 15504007331)) (lf 3457357)) (node (node (lf 1351717) (lf 109963377180726) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 1117009263874195540) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742821) (lf 1044936279760633894) (lf 7315742821) (lf 7315742821)) (lf 109955994812427))) (node (node (node (lf 40133852209157) (lf 123152819290123) (lf 40133852209157) (lf 40133852209157)) (node (lf 11215908654132681342992) (lf 7822257251347178405932) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 62128917192777) (lf 8560145008904202862600) (lf 62128917192777) (lf 62128917192777)) (lf 1711431637323710524)) (node (node (lf 5436219409) (lf 112157300195352) (lf 5436219409) (lf 5436219409)) (node (lf 104466155389082) (lf 918834387058524214) (lf 104466155389082) (lf 104466155389082)) (node (lf 6510321693) (lf 7674539171474529533974) (lf 6510321693) (lf 6510321693)) (lf 3260711)) (node (node (lf 10478164982626875817996) (lf 7527172387765978988572) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 55530505150531) (lf 1008911876761583680) (lf 55530505150531) (lf 55530505150531)) (node (lf 1062977070778040516) (lf 891802890870751264) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3318163)) (node (node (lf 10847144912193109417990) (lf 125356808634426) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14027399365) (lf 1117019159478976598) (lf 14027399365) (lf 14027399365)) (node (lf 925775) (lf 8191237167718802685994) (lf 925775) (lf 925775)) (lf 12886040640)))) (node (node (node (node (lf 286731) (lf 900814488306286603) (lf 286731) (lf 286731)) (node (lf 26941055131685) (lf 13422690376) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928820162573) (lf 828739306377019400) (lf 59928820162573) (lf 59928820162573)) (node (lf 811059) (lf 891817192172601406) (lf 811059) (lf 811059))) (node (node (lf 1663115) (lf 12885426200) (lf 1663115) (lf 1663115)) (node (lf 12550856883) (lf 918828887755554860) (lf 12550856883) (lf 12550856883)) (node (lf 5839151171) (lf 7674521151578461880332) (lf 5839151171) (lf 5839151171)) (lf 3514795)) (node (node (lf 1286291) (lf 126451354222616) (lf 1286291) (lf 1286291)) (node (lf 96111964126363120197550110) (lf 100063075188790) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321423) (lf 7231916392896497319958) (lf 15101321423) (lf 15101321423)) (lf 3277117)) (node (node (lf 14966841503) (lf 8412724189696705167388) (lf 14966841503) (lf 14966841503)) (node (lf 112713432342661) (lf 1035937872975020104) (lf 112713432342661) (lf 112713432342661)) (node (lf 9076843046387410583718) (lf 1044942872669356064) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3482023))) (node (node (node (lf 1597587) (lf 102261695397899) (lf 1597587) (lf 1597587)) (node (lf 130304007577765) (lf 136353669906516) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132676) (lf 6125057697579801018376) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8121147479) (lf 7305793463174249873470) (lf 8121147479) (lf 8121147479))) (node (node (lf 7527046280383705464964) (lf 94565516541976) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 135802505339063) (lf 9150593961442522431532) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810645) (lf 7453250294686092181516) (lf 1810645) (lf 1810645)) (lf 3244303)) (node (node (lf 819742003734659206) (lf 6715389547731715719196) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1441187619047702576) (lf 954865381355978810) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101305041) (lf 8191246163922941165590) (lf 15101305041) (lf 15101305041)) (lf 3162439)) (node (node (lf 3422855203) (lf 109962706092076) (lf 3422855203) (lf 3422855203)) (node (lf 98531217821735768226848774) (lf 9150593979034708475980) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136904835916005) (lf 7305793448880598712356) (lf 136904835916005) (lf 136904835916005)) (lf 3441021))) (node (node (node (lf 1351813) (lf 112157300195339) (lf 1351813) (lf 1351813)) (node (lf 4228243495) (lf 15435907174) (lf 4228243495) (lf 4228243495)) (node (lf 14027448523) (lf 7305703361494888349704) (lf 14027448523) (lf 14027448523)) (lf 141303956300009)) (node (node (lf 1695919) (lf 105560230330392) (lf 1695919) (lf 1695919)) (node (lf 34638710399019) (lf 7822284278442500816950) (lf 34638710399019) (lf 34638710399019)) (node (lf 14967005387) (lf 7453340366678639755276) (lf 14967005387) (lf 14967005387)) (lf 3490077)) (node (node (lf 10537361555) (lf 837755299711893532) (lf 10537361555) (lf 10537361555)) (node (lf 5033746499) (lf 1035930175990972474) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076773038304280644) (lf 828759098794573850) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3244369)) (node (node (lf 1315106069256880132) (lf 123157516910646) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 57729259970569) (lf 1026937270790029396) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584194637) (lf 7305793449980110340134) (lf 7584194637) (lf 7584194637)) (lf 10469212171))) (node (node (node (lf 9740205143286557491204) (lf 7517061131) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 106114751783085) (lf 837764095804915756) (lf 106114751783085) (lf 106114751783085)) (node (lf 101553901350691461298454544) (lf 8560172030501967134728) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 17181802716)) (node (node (lf 11879456905) (lf 1026937269984591896) (lf 11879456905) (lf 11879456905)) (node (lf 4094124061) (lf 954863183674900534) (lf 4094124061) (lf 4094124061)) (node (lf 12839366271999003951132) (lf 855766396733489174) (lf 12839366271999003951132) (lf 12839366271999003951132)) (lf 3260715)) (node (node (lf 14832345229) (lf 7822338307344378200092) (lf 14832345229) (lf 14832345229)) (node (lf 55531042054213) (lf 1026926275271098432) (lf 55531042054213) (lf 55531042054213)) (node (lf 1062977070777794724) (lf 1044926379994693664) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3490145)) (node (node (lf 1035923583015338118) (lf 109964048269376) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638077641) (lf 1026943867859796064) (lf 15638077641) (lf 15638077641)) (node (lf 876591) (lf 882806693846089776) (lf 876591) (lf 876591)) (lf 14227767307)))) (node (node (node (node (lf 548899) (lf 94565113888779) (lf 548899) (lf 548899)) (node (lf 26941055082509) (lf 123158993305676) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114897932) (lf 7674476113383164837896) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2023635) (lf 891820490707484740) (lf 2023635) (lf 2023635))) (node (node (lf 81000833945388945089052676) (lf 15033171992) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550824083) (lf 9150503889449974857772) (lf 12550824083) (lf 12550824083)) (node (lf 14295916691) (lf 101164465258508) (lf 14295916691) (lf 14295916691)) (lf 3211529)) (node (node (lf 1745029) (lf 102265050841116) (lf 1745029) (lf 1745029)) (node (lf 106115691372719) (lf 864793388808405050) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690051105) (lf 855785094336987158) (lf 53332690051105) (lf 53332690051105)) (lf 3350935)) (node (node (lf 53328528777241) (lf 9150593952646429409308) (lf 53328528777241) (lf 53328528777241)) (node (lf 117111747289221) (lf 8265096220299510841420) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129454243941) (lf 828753601907441700) (lf 62129454243941) (lf 62129454243941)) (lf 3375481))) (node (node (node (lf 2483101701) (lf 1008911876090232843) (lf 2483101701) (lf 2483101701)) (node (lf 1062946280693907620) (lf 868438) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854107422429315212) (lf 7305649318299359805448) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974903) (lf 8560181067388035842110) (lf 974903) (lf 974903))) (node (node (lf 81605370723245044590002182) (lf 100062672109592) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7010591510958326464662) (lf 1035922479409578028) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12618104422856248672278) (lf 7010555458514021908492) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3162391)) (node (node (lf 819742003734659206) (lf 7527046286976412385308) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691389105) (lf 954865383100809274) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913040483) (lf 855768595756744730) (lf 6913040483) (lf 6913040483)) (lf 3293511)) (node (node (lf 12013838499) (lf 123156845821996) (lf 12013838499) (lf 12013838499)) (node (lf 1035937878814244998) (lf 1035940071595622476) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136355080093924) (lf 828759099599880230) (lf 136355080093924) (lf 136355080093924)) (lf 3359103))) (node (node (node (lf 188423) (lf 116554004594699) (lf 188423) (lf 188423)) (node (lf 11879702695) (lf 16643981418) (lf 11879702695) (lf 11879702695)) (node (lf 14966972619) (lf 882806691161735176) (lf 14966972619) (lf 14966972619)) (lf 17249018089)) (node (node (lf 2214731789) (lf 954873077803057176) (lf 2214731789) (lf 2214731789)) (node (lf 11584834534455803985946) (lf 864791191127326774) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 122060556353738) (lf 8560172032700990390284) (lf 122060556353738) (lf 122060556353738)) (lf 3244321)) (node (node (lf 6862900449933387776138) (lf 7527136358968959959068) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15235326147) (lf 8412670166292385923136) (lf 15235326147) (lf 15235326147)) (node (lf 128108474425541) (lf 1044936278955327514) (lf 128108474425541) (lf 128108474425541)) (lf 3391829)) (node (node (lf 15369281699) (lf 12214730806) (lf 15369281699) (lf 15369281699)) (node (lf 114912455614661) (lf 116555749605460) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315497005) (lf 7010555475006696325162) (lf 7315497005) (lf 7315497005)) (lf 11543085063))) (node (node (node (lf 900799099506311300) (lf 837755296490422296) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318457409680) (lf 7527136367765052981292) (lf 97318457409680) (lf 97318457409680)) (node (lf 123709085573321) (lf 8560226073697495678984) (lf 123709085573321) (lf 123709085573321)) (lf 17249018081)) (node (node (lf 1204243) (lf 123151745466392) (lf 1204243) (lf 1204243)) (node (lf 11658630518499585654812) (lf 1035927976699150390) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 1810589) (lf 6493992586751244533782) (lf 1810589) (lf 1810589)) (lf 3211569)) (node (node (lf 4228128799) (lf 918820093407363100) (lf 4228128799) (lf 4228128799)) (node (lf 97926090784102505085681668) (lf 7822338331533634011208) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273252903) (lf 936845484885409824) (lf 57731273252903) (lf 57731273252903)) (lf 3424613)) (node (node (lf 58827831877675) (lf 123158187999296) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663051) (lf 123152819372128) (lf 1663051) (lf 1663051)) (node (lf 7584161841) (lf 7305766433879904206896) (lf 7584161841) (lf 7584161841)) (lf 15435874315)))) (node (node (node (node (lf 1335429) (lf 94567329038380) (lf 1335429) (lf 1335429)) (node (lf 90673421238057828838834188) (lf 13691125836) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724082829) (lf 7305586267904576503816) (lf 114912724082829) (lf 114912724082829)) (node (lf 1728691) (lf 1044942878038360132) (lf 1728691) (lf 1728691))) (node (node (lf 112710479126669) (lf 16643981336) (lf 112710479126669) (lf 112710479126669)) (node (lf 12349489316) (lf 954857686519414828) (lf 12349489316) (lf 12349489316)) (node (lf 51132995625029) (lf 8560027917512914272268) (lf 51132995625029) (lf 51132995625029)) (lf 3326217)) (node (node (lf 47830433718291) (lf 116558702215196) (lf 47830433718291) (lf 47830433718291)) (node (lf 7084410014100092207262) (lf 864793390553235514) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1585320401457348640) (lf 1044936278686892054) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3473729)) (node (node (lf 53330676293657) (lf 1035913683316555804) (lf 53330676293657) (lf 53330676293657)) (node (lf 7822338331541218279556) (lf 9150539935839179931724) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129454243913) (lf 8560054952304818077732) (lf 62129454243913) (lf 62129454243913)) (lf 3473785))) (node (node (node (lf 4630814725) (lf 918844280247222283) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 126458870415456) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 7231871349203642138632) (lf 6376005711) (lf 6376005711)) (node (lf 16712130791) (lf 8560199085085080240196) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695889) (lf 1026922976333217816) (lf 1695889) (lf 1695889)) (node (lf 9076653869361651826838) (lf 1116987273641852972) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711950549) (lf 882806691430170636) (lf 16711950549) (lf 16711950549)) (lf 3162395)) (node (node (lf 1269787) (lf 8412490002516081475612) (lf 1269787) (lf 1269787)) (node (lf 1153027620231119024) (lf 102262098280506) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15504023779) (lf 8191102050933888303130) (lf 15504023779) (lf 15504023779)) (lf 3195211)) (node (node (lf 15235080355) (lf 11543642156) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453701) (lf 1117004865827897420) (lf 44535120453701) (lf 44535120453701)) (node (lf 7181262891) (lf 891813892429758502) (lf 7181262891) (lf 7181262891)) (lf 3506559))) (node (node (node (lf 1237127) (lf 125351037157387) (lf 1237127) (lf 1237127)) (node (lf 12819226791) (lf 819749697698054188) (lf 12819226791) (lf 12819226791)) (node (lf 53331750395977) (lf 1044936277747367944) (lf 53331750395977) (lf 53331750395977)) (lf 1153058410315186360)) (node (node (lf 3288473609) (lf 109958679560216) (lf 3288473609) (lf 3288473609)) (node (lf 105015911211163) (lf 7822338321638029361206) (lf 105015911211163) (lf 105015911211163)) (node (lf 122059885199514) (lf 693636808134836246) (lf 122059885199514) (lf 122059885199514)) (lf 3227941)) (node (node (lf 51129505521691) (lf 8486367050803601473564) (lf 51129505521691) (lf 51129505521691)) (node (lf 14161633475) (lf 105560230510656) (lf 14161633475) (lf 14161633475)) (node (lf 130307766132933) (lf 7674737332057157451802) (lf 130307766132933) (lf 130307766132933)) (lf 3359063)) (node (node (lf 15369281669) (lf 112162668904506) (lf 15369281669) (lf 15369281669)) (node (lf 14027399367) (lf 125351439925334) (lf 14027399367) (lf 14027399367)) (node (lf 130307430383788) (lf 7231979454286396899370) (lf 130307430383788) (lf 130307430383788)) (lf 12482723847))) (node (node (node (lf 1138699) (lf 1026906483658555416) (lf 1138699) (lf 1138699)) (node (lf 3959873587) (lf 8412580083304722071596) (lf 3959873587) (lf 3959873587)) (node (lf 123709085524113) (lf 6124994649384040972300) (lf 123709085524113) (lf 123709085524113)) (lf 3162371)) (node (node (lf 1269907) (lf 1035951066443415576) (lf 1269907) (lf 1269907)) (node (lf 4362592315) (lf 1008906379203444790) (lf 4362592315) (lf 4362592315)) (node (lf 14832804045) (lf 8560027923010472411158) (lf 14832804045) (lf 14832804045)) (lf 3408183)) (node (node (lf 6375596059) (lf 954848890023739420) (lf 6375596059) (lf 6375596059)) (node (lf 97926681115943860034904068) (lf 8412670170690432434248) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 135805324288199) (lf 108863999754272) (lf 135805324288199) (lf 135805324288199)) (lf 3309929)) (node (node (lf 102816082665643) (lf 12885819456) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893198019) (lf 126451354255462) (lf 13893198019) (lf 13893198019)) (node (lf 62129722499121) (lf 7305793455477668479024) (lf 62129722499121) (lf 62129722499121)) (lf 1106032))))) (node (node (node (node (node (lf 286725) (lf 819749693805658123) (lf 286725) (lf 286725)) (node (lf 837764100167843978) (lf 125357748158536) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 51132458688581) (lf 6051162634893771505672) (lf 51132458688581) (lf 51132458688581)) (node (lf 974947) (lf 8560181059691454447664) (lf 974947) (lf 974947))) (node (node (lf 1155211) (lf 11543085080) (lf 1155211) (lf 1155211)) (node (lf 1532083) (lf 8412616112101741101100) (lf 1532083) (lf 1532083)) (node (lf 1008921229187940496) (lf 7231799293808627335180) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3350935)) (node (node (lf 14161207443) (lf 125351842578456) (lf 14161207443) (lf 14161207443)) (node (lf 4228341815) (lf 9150611981338590085174) (lf 4228341815) (lf 4228341815)) (node (lf 53332690001951) (lf 7231889371298733047830) (lf 53332690001951) (lf 53332690001951)) (lf 3473723)) (node (node (lf 14966579355) (lf 85769021210652) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182403) (lf 1008916275210747976) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108013067185963206) (lf 1044939574134423584) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 3309935))) (node (node (node (lf 1335435) (lf 864793387331960843) (lf 1335435) (lf 1335435)) (node (lf 130303739125925) (lf 126458065109076) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724033677) (lf 891787497707929608) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023543) (lf 1044946176573243466) (lf 2023543) (lf 2023543))) (node (node (lf 112711552966797) (lf 1008900880973791256) (lf 112711552966797) (lf 112711552966797)) (node (lf 11437512780695877238806) (lf 8412724198492798189612) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832804051) (lf 828755799320117260) (lf 14832804051) (lf 14832804051)) (lf 3326221)) (node (node (lf 84022336846697872777953286) (lf 10469851164) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 860289795624386718) (lf 8486421110491804434490) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101321425) (lf 7674728322658879438870) (lf 15101321425) (lf 15101321425)) (lf 3195205)) (node (node (lf 1335331) (lf 100067101294636) (lf 1335331) (lf 1335331)) (node (lf 56630687899719) (lf 8412724216084984234060) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642313) (lf 7305766427282834440228) (lf 66528037642313) (lf 66528037642313)) (lf 3375485))) (node (node (node (lf 1155205) (lf 954875280517398604) (lf 1155205) (lf 1155205)) (node (lf 3154468903) (lf 15301689444) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 8560054936911655288840) (lf 6375989319) (lf 6375989319)) (node (lf 1693419988264583272) (lf 8560289158177139441734) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1695879) (lf 105558888153112) (lf 1695879) (lf 1695879)) (node (lf 16711688377) (lf 8486340043499488362550) (lf 16711688377) (lf 16711688377)) (node (lf 16644735176) (lf 1044936278015803404) (lf 16644735176) (lf 16644735176)) (lf 3391773)) (node (node (lf 102815008792731) (lf 9150404801462079504412) (lf 102815008792731) (lf 102815008792731)) (node (lf 4765294659) (lf 1026922976736215098) (lf 4765294659) (lf 4765294659)) (node (lf 1035953273856082082) (lf 7305676349792728727578) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3490125)) (node (node (lf 55528357404707) (lf 112162400469046) (lf 55528357404707) (lf 55528357404707)) (node (lf 57729259986953) (lf 1008922871877861460) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742797) (lf 7674701309857208188966) (lf 7315742797) (lf 7315742797)) (lf 7113736203))) (node (node (node (lf 9739988966106397196292) (lf 125351439925259) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11216124826914795126800) (lf 837764094462738476) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 101553310987325458780586000) (lf 7305793433487435923464) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2105581)) (node (node (lf 9731940489) (lf 112157702848536) (lf 9731940489) (lf 9731940489)) (node (lf 102816283967642) (lf 9150503894947532996662) (lf 102816283967642) (lf 102816283967642)) (node (lf 6241820749) (lf 8559982887014198624278) (lf 6241820749) (lf 6241820749)) (lf 3309863)) (node (node (lf 10478164998020239958042) (lf 7822320292945868685340) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 55531042021443) (lf 1008911877164236864) (lf 55531042021443) (lf 55531042021443)) (node (lf 1062977070778040484) (lf 1044925280483049504) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3342687)) (node (node (lf 88859811120685952352403462) (lf 12483117114) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455598217) (lf 7517061206) (lf 114912455598217) (lf 114912455598217)) (node (lf 925743) (lf 8560172049193664806954) (lf 925743) (lf 925743)) (lf 13690830855)))) (node (node (node (node (lf 548875) (lf 954857684640038923) (lf 548875) (lf 548875)) (node (lf 26941055131661) (lf 136352864600136) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827885064449117683724) (lf 7231754255613330292744) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 679987) (lf 936853188446388286) (lf 679987) (lf 679987))) (node (node (lf 1155085) (lf 13422362648) (lf 1155085) (lf 1155085)) (node (lf 12282388643) (lf 8412634126500250615852) (lf 12282388643) (lf 12282388643)) (node (lf 12470386349580669698066) (lf 8559964867118130970636) (lf 12470386349580669698066) (lf 12470386349580669698066)) (lf 3547567)) (node (node (lf 1745043) (lf 7517061144) (lf 1745043) (lf 1745043)) (node (lf 106115691405495) (lf 1116992771199991862) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101321375) (lf 7305703369191469744150) (lf 15101321375) (lf 15101321375)) (lf 3309885)) (node (node (lf 35736342749209) (lf 8486511165991677591580) (lf 35736342749209) (lf 35736342749209)) (node (lf 125908377215173) (lf 1117002666804592712) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108013067185733798) (lf 936857579513495584) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3359091))) (node (node (node (lf 1597603) (lf 102262098051083) (lf 1597603) (lf 1597603)) (node (lf 130304007577741) (lf 15033172054) (lf 130304007577741) (lf 130304007577741)) (node (lf 8117504253868195217548) (lf 6272631650169745866760) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8121147447) (lf 7674728344649111994430) (lf 8121147447) (lf 8121147447))) (node (node (lf 7527046286980775231620) (lf 1116987273641295896) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101717107859607) (lf 1026915280154820652) (lf 101717107859607) (lf 101717107859607)) (node (lf 1745093) (lf 8191120057635816423436) (lf 1745093) (lf 1745093)) (lf 3260687)) (node (node (lf 86871553228934) (lf 6862963500321660567580) (lf 86871553228934) (lf 86871553228934)) (node (lf 1441187619047702560) (lf 8412670162993851039802) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 17248821457) (lf 8560181045397803286550) (lf 17248821457) (lf 17248821457)) (lf 3211591)) (node (node (lf 2886000675) (lf 112161729380396) (lf 2886000675) (lf 2886000675)) (node (lf 113812943986883) (lf 1026932872340865100) (lf 113812943986883) (lf 113812943986883)) (node (lf 128108608659657) (lf 8191237164420267802660) (lf 128108608659657) (lf 128108608659657)) (lf 3473789))) (node (node (node (lf 1613957) (lf 112159515033676) (lf 1613957) (lf 1613957)) (node (lf 385063) (lf 15435956326) (lf 385063) (lf 385063)) (node (lf 14027448519) (lf 7674638242969750470664) (lf 14027448519) (lf 14027448519)) (lf 141303956299961)) (node (node (lf 7600842271574581133446) (lf 105560632983576) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 34638576050203) (lf 864791189785149494) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967005339) (lf 7674701295563557027852) (lf 14967005339) (lf 14967005339)) (lf 3522845)) (node (node (lf 12550643867) (lf 837755300114546716) (lf 12550643867) (lf 12550643867)) (node (lf 13356277955) (lf 102262098444346) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280612) (lf 7674638252865355120666) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3342673)) (node (node (lf 1315106069726666756) (lf 125356540198966) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 57729796874249) (lf 9150611997831264501844) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584194605) (lf 7674728331454972461094) (lf 7584194605) (lf 7584194605)) (lf 918820090991050763))) (node (node (node (lf 9740205143287027277830) (lf 9329049706) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 106114751766673) (lf 837764096207568940) (lf 106114751766673) (lf 106114751766673)) (node (lf 101553901350691461164236816) (lf 7674737322161552801800) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 974911)) (node (node (lf 14026940553) (lf 116555346771992) (lf 14026940553) (lf 14026940553)) (node (lf 4362575917) (lf 954863184077553718) (lf 4362575917) (lf 4362575917)) (node (lf 1843421) (lf 936831191234117654) (lf 1843421) (lf 1843421)) (lf 3391789)) (node (node (lf 120956816408716) (lf 8265060165114212745244) (lf 120956816408716) (lf 120956816408716)) (node (lf 55531042086981) (lf 1026926275673751616) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 891806189405683744) (lf 1892455) (lf 1892455)) (lf 3514795)) (node (node (lf 1035927981061849222) (lf 112163071557696) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027399305) (lf 9150612004428334268512) (lf 14027399305) (lf 14027399305)) (node (lf 843823) (lf 936849889374634032) (lf 843823) (lf 843823)) (lf 704523)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94567328989228) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538124849165) (lf 125358016593996) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724082885) (lf 8559919828922833928200) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023603) (lf 909834889216999492) (lf 2023603) (lf 2023603))) (node (node (lf 81000834017446539126980612) (lf 15301640216) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1515699) (lf 954857684774584364) (lf 1515699) (lf 1515699)) (node (lf 1728707) (lf 909804095509102604) (lf 1728707) (lf 1728707)) (lf 3227913)) (node (node (lf 116558702723204) (lf 105563585773596) (lf 116558702723204) (lf 116558702723204)) (node (lf 106115691372703) (lf 8412580091001303466042) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332689952801) (lf 882806692101259286) (lf 53332689952801) (lf 53332689952801)) (lf 3375425)) (node (node (lf 53330676293661) (lf 8486529180390187106332) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840311429) (lf 8412670172889455689804) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500755045) (lf 7010510435711887654948) (lf 66527500755045) (lf 66527500755045)) (lf 3408249))) (node (node (node (lf 4630585349) (lf 105560230330379) (lf 4630585349) (lf 4630585349)) (node (lf 1062946280693907596) (lf 917590) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854109071898083468) (lf 7674584199774221926408) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986798679) (lf 8560226103384309628990) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187979) (lf 100063074762776) (lf 1187979) (lf 1187979)) (node (lf 9076653869361651925158) (lf 1035922479812231212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104419007622332438) (lf 7453277316283856453644) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3277079)) (node (node (lf 18143619768329) (lf 7822194192156302082076) (lf 18143619768329) (lf 18143619768329)) (node (lf 141300197744825) (lf 9150539925943575281722) (lf 141300197744825) (lf 141300197744825)) (node (lf 7181475939) (lf 6272640667264605274138) (lf 7181475939) (lf 7181475939)) (lf 3342663)) (node (node (lf 15235063971) (lf 125355869110316) (lf 15235063971) (lf 15235063971)) (node (lf 1035941177416278150) (lf 1035940071998275660) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 128108541542600) (lf 7010555472807673069606) (lf 128108541542600) (lf 128108541542600)) (lf 3383707))) (node (node (node (lf 319495) (lf 1008922874092453972) (lf 319495) (lf 319495)) (node (lf 12819243183) (lf 16643981424) (lf 12819243183) (lf 12819243183)) (node (lf 14966972615) (lf 891813890416492552) (lf 14966972615) (lf 14966972615)) (lf 141303956185273)) (node (node (lf 3288473613) (lf 109956934729752) (lf 3288473613) (lf 3288473613)) (node (lf 11584825526706189451290) (lf 9150449851752004452406) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 122060556353690) (lf 7674737324360576057356) (lf 122060556353690) (lf 122060556353690)) (lf 3277089)) (node (node (lf 1286173) (lf 7822284264148849655836) (lf 1286173) (lf 1286173)) (node (lf 13624729795) (lf 954868681233039424) (lf 13624729795) (lf 13624729795)) (node (lf 128108474425509) (lf 7305766421785276301338) (lf 128108474425509) (lf 128108474425509)) (lf 3424597)) (node (node (lf 11611185285) (lf 136351656640566) (lf 11611185285) (lf 11611185285)) (node (lf 13490512069) (lf 1117009263874359380) (lf 13490512069) (lf 13490512069)) (node (lf 15906676941) (lf 8560081977201117233194) (lf 15906676941) (lf 15906676941)) (lf 11543085067))) (node (node (node (lf 109960357789828) (lf 864776894657298456) (lf 109960357789828) (lf 109960357789828)) (node (lf 105564995960976) (lf 7822284272944942678060) (lf 105564995960976) (lf 105564995960976)) (node (lf 123709085556937) (lf 8560289124092278980616) (lf 123709085556937) (lf 123709085556937)) (lf 17249018049)) (node (node (lf 1812127763) (lf 7114244120) (lf 1812127763) (lf 1812127763)) (node (lf 1564735) (lf 100062672371766) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 7010501420816051503126) (lf 15101305045) (lf 15101305045)) (lf 3260721)) (node (node (lf 6375612447) (lf 9150503880653881835548) (lf 6375612447) (lf 6375612447)) (node (lf 97926681079912863791333380) (lf 8412634141893413404744) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 1044931877552914464) (lf 6912794663) (lf 6912794663)) (lf 3457381)) (node (node (lf 58827831861283) (lf 125357211287616) (lf 58827831861283) (lf 58827831861283)) (node (lf 12175202411205714526218) (lf 125351842627684) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 7583965233) (lf 7453340386469849055280) (lf 7583965233) (lf 7583965233)) (lf 1106026)))) (node (node (node (node (lf 1597573) (lf 837769590141796363) (lf 1597573) (lf 1597573)) (node (lf 97318390292645) (lf 136353133035596) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713566560397) (lf 7674521149379438624776) (lf 112713566560397) (lf 112713566560397)) (node (lf 135255098540210) (lf 936857586492899398) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 112711552868493) (lf 864785690750451736) (lf 112711552868493) (lf 112711552868493)) (node (lf 1499191) (lf 1026915279752052780) (lf 1499191) (lf 1499191)) (node (lf 12544308438262509879364) (lf 828753600296828940) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3178765)) (node (node (lf 30238650343447) (lf 10469687324) (lf 30238650343447) (lf 30238650343447)) (node (lf 864796144299327662) (lf 9150449853951027707962) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 12986944728738600452128) (lf 7674701301061115166742) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3506497)) (node (node (lf 87045020344130017658339344) (lf 1035913683719208988) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8412670170696942895236) (lf 1026932871938097228) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500755017) (lf 7010555471708161441828) (lf 66527500755017) (lf 66527500755017)) (lf 3506553))) (node (node (node (lf 9463472261) (lf 954873077803057163) (lf 9463472261) (lf 9463472261)) (node (lf 3288719403) (lf 15033253984) (lf 3288719403) (lf 3288719403)) (node (lf 663631) (lf 7305658325498614562824) (lf 663631) (lf 663631)) (node (lf 16712130743) (lf 8560226106682844512324) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302667) (lf 102261695397912) (lf 1302667) (lf 1302667)) (node (lf 9076653868811560468630) (lf 7084387493895012302902) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711852233) (lf 891813890684928012) (lf 16711852233) (lf 16711852233)) (lf 3195163)) (node (node (lf 85231410240267290920763402) (lf 8486276978811053899804) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140750441922744) (lf 1116994970223034426) (lf 140750441922744) (lf 140750441922744)) (node (lf 15369789635) (lf 6494019610548032061466) (lf 15369789635) (lf 15369789635)) (lf 3244363)) (node (node (lf 12013887651) (lf 136350985551916) (lf 12013887651) (lf 12013887651)) (node (lf 57729259987013) (lf 1026937269984608340) (lf 57729259987013) (lf 57729259987013)) (node (lf 13355929156955920744490) (lf 909828290939273254) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3539327))) (node (node (node (lf 1368199) (lf 7114244107) (lf 1368199) (lf 1368199)) (node (lf 1450033) (lf 9150404810258172526636) (lf 1450033) (lf 1450033)) (node (lf 62127843418185) (lf 7231979435594699227144) (lf 62127843418185) (lf 62127843418185)) (lf 893021)) (node (node (lf 5435957257) (lf 954875276826345496) (lf 5435957257) (lf 5435957257)) (node (lf 102816351084699) (lf 8265060179407863906358) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810525) (lf 6125012669280108625942) (lf 1810525) (lf 1810525)) (lf 3162407)) (node (node (lf 33537319477261) (lf 864776897476165660) (lf 33537319477261) (lf 33537319477261)) (node (lf 15235375299) (lf 105560633163840) (lf 15235375299) (lf 15235375299)) (node (lf 130307766132901) (lf 8191246166121964421146) (lf 130307766132901) (lf 130307766132901)) (lf 3490135)) (node (node (lf 1026915284114751620) (lf 116560715481146) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107132035271) (lf 125351842578518) (lf 128107132035271) (lf 128107132035271)) (node (lf 7584178279) (lf 7305766430581369323562) (lf 7584178279) (lf 7584178279)) (lf 12482723851))) (node (node (node (lf 106507) (lf 1035913683047514136) (lf 106507) (lf 106507)) (node (lf 3691405347) (lf 8486367059599694495788) (lf 3691405347) (lf 3691405347)) (node (lf 1008921229322191048) (lf 6272568601973985820684) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3195139)) (node (node (lf 1466515) (lf 123152416636952) (lf 1466515) (lf 1466515)) (node (lf 35738356211743) (lf 1008906379606097974) (lf 35738356211743) (lf 35738356211743)) (node (lf 14832738461) (lf 828753600967917590) (lf 14832738461) (lf 14832738461)) (lf 3424567)) (node (node (lf 4228112407) (lf 954848890426392604) (lf 4228112407) (lf 4228112407)) (node (lf 112713432342723) (lf 954873079682203720) (lf 112713432342723) (lf 112713432342723)) (node (lf 135805324288167) (lf 111063023042592) (lf 135805324288167) (lf 135805324288167)) (lf 3391851)) (node (node (lf 102815948431523) (lf 136352327729216) (lf 102815948431523) (lf 102815948431523)) (node (lf 927853687049044106) (lf 1117019159479058534) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129454063665) (lf 7674728336952530599984) (lf 62129454063665) (lf 62129454063665)) (lf 917515))))))
set_option maxRecDepth 524288 in
private def p24484 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d9a3a7c7150e9d1cae38a872a8d0b1d9434247858eca1e1a3bec7650ef90bd63c282f48ec71e143b146d78f0a1b5a393c7a50e4d1b6e3d286da8ccb1ecc332478f8f6219923b0c7a90cc91d463d386648e1f1ebc332470d8f5a1992308c78f0c2113b63b084ec891f1d4424742f58e1a0bd2342c70f05e9005e34280168d031a0400b467d8cfa005a75fc0571d7d3a5607b80551da539a602f8f0287ff022c74a40af810e02ba056c087015907ae02f81ea876b02341ff41ef80be07ba0f6c05f03d907c602f81f08413022c104420181160802101c08b040508160458204840f022c73441358116081a02ec05d026901e602d80788157021c05540a9810e02a2097c05d025d01d602d807482ab02240aa406180c20ed21dbc061076d39fe1ab8e7e9e8b03ec098c05d02613c3633d866c8de31e34378447d8cf211f237ac5db04691ba637a86e88e23176c21643b980c20ee2361cf0d0d851b8e37187930e211af63d186bc9db3016c76c4f438362077a357c05b008601d205ac05b01de3b62038c6af016900fe01f805b00e13d060218e8a9e7f1a7c04b4f3d80ba3b6203dc04500f53cee39686929e7317dc2344ebf848e3afa39ec7a50e793cde0458253019d3cd652785e914a53cce52685e1149d2c9e59485e9164d3cc61e584669e5f02f413b46ad8d5a02d2796c74908d13cae34f80928d5b1ab434b806a9e53014c09b81289e4f02e406482748a4b145c2924f258d2e1d32791c3850ad51aa635480b49d8b3b140f147918f561e443084f2185fa2702766c30115851ae602986b88dcf036c037c05300dd1ae601a8066800f04dc06d8241000d09ae0298037079a01a2093c32b04d5004628b846c800f014c09387650dce078400880071d99049e029869b0d72049a389c7850e253c7e05c80c904ed3c7618388269da3095c77a467f802e02d4768867e9e3701740c5812e8e531e4c39447378e2a1cda34fc69f01691aae35580b48a4b02d423685250d513c66782833284e303a41384f178d2e1a8a380c05f0e013c5612b832283f3020c0fc4f13830a0afa77ec6211df93c4617482fd06593c3e3dc87058f561c12786c7850dd93be602d8ef89e170b0415c4f098e9e1c543534f0781d208ac1384ee7810e03a41158ee69e0b1e6438d46878d0e1d3a781c25503d519263248f018cca1e5c3d587a8818b02e40628ed88d1b1a343ad470184aa1c0277fc4870a393bf631486488f370f7c24047998f361e62358c6b101693bee3af876f0f791d563d587549df303b476c4ef78c6614143394ef5830a0c9a779c5971ccd3bc613e830705a53bbe4dd8eed8bc226f2770c0e71dc13a260218e889dd71e4c3714ee98daa1a5e3c9869682670174099412d80ba0624155812c80e3039c0384703826e067a379c7b70e051a863d286a084cf1bcc1334e6b8c221994735878e9dcf01240544ee58dc23b8e3d286e88d3f1aa43d1869e9dc3021c01f80a88d671cdc343c0b50d0e1aca76fc6ad01693b7605a83ab0d5a1cc63c987309db71b9c3b28734824f019c00281268deb1e9437a4ed9808201c276bc9fb0bc227f276ac8990df3178444d46838d061be235ac7a30d693aee03380b51d761a4a765c7850d851b7e76586de9da705e409346bf8f4a1afa396c7a30e593b463d286aa9d9f1b440d0412d81f604b235bc6b70f0a1b92766c12700ce1ad4765c7a30d253b0e0458ec29d931a0c373477f8f561dfa763c0e904e93b1637380b50d061ac2761c25b04093b061f580769d7f06bc0f04ebd84ca1bce05a86f31d771e8c354478b80be0974380c1b103d501de02d80768d17017c12e81b103d90c86345878a80e70114039431f8642032418f468f81960c8a0dec68f0e0106ee0dd81bd0c3d1a36346879e8f6b13940ca851c8d231e5434887b51d7318a43394ea19d421c0a344c7990d121c6c1964ead831a3ab41914eb79d0200c275ac1b30092077a759c6350ce53ac619782a51d5f1c5c37dc7b70df53ab606685109d5706341924ea9819a0c92325c6210c953a9e279866c9d4b048c15246c98d921d5e3cd87568d771a3435d4ea3809a077a750c7b70f291bfe34486ff05493a7e3a9875d8f6e1d7274ec2e305ca0a4c1014e9b805600b42a3409d89fe02740b74e998c763a5e09184b484c7098c0cc83329d2b0964101476b8a36121e3cc879b0ed511fe23f80bd090d3a4e31a830105453a46312848b093d3a3e00d802d073906d60da81b305cd3a3617182e7011606cc12d82029d17016c07680709d13016c1f88076876701841d94e878f0a1ada742c5790afa187a741c2870539031e06180c700611dd633287750f361eb2740c1b5036e187a73fc06108a60eca73ec4f9086539ee02d80709cf303ec08b4e7789f210da73ac5db0cd939ce22884848a57119c39685258f461d221f3c52b0a4a19b2039c05b01de0f9c0394e718cca0cb43d487ab0e3139be0ee81d5006139b627f866c9cd71edc3d34e6983720802733c6210c92153c732c7970ee71eac3b942198432398e33286f10f1a1eba730c5db08fb13e4336447588ea11f40674e5f8f2a39763db87b49cb71884316864a9cb3186430a85869caf188472ac62f0c95394e72982e905e2253a729c96105da2c72728c493092a00c2727c5c914a539362e782610c01392e13e82f905d20b42323c6210c8d) (q (ReplayFast.packedGroup 6 0x349a82ec0c3016e121282dd00d0a3941468229051208d212e310884aa0b31d6c24f5057a09e3e5a82ac4e72099414e27f84328fc31d843ecc7971df9008601087e10fb141460438089209313d40b747e18fc24122821c087011640ee2ec903a8fc30a6c821402180421f82827c0870112208a6eacdd5042a32a2826cfa10e19412e108820d1969008616388050042412682290469f2f030c05f808d0112144426c4f019936083c6cf48478a6e153a010c08701120084411c4fb02dd008606080c3017e008404488471f2e208a423c2eb0c4217544238e558e1a215e3cc8fb890973c0472a484789ce138c089885690470bac3108823109639543cc90490e1a13840898846a09317244275045811a022427890449d4b18ec7524e9f89d218ec09184b51d3e1282823c0250032045a822c49109b5410e043808b011208e4820c66b02dd40fe38787150a9940ee0ec8238a0670a9481d864690df0bac819481d903a21bc2e78816903b170c2e4881ca07b18bc81e46ff8dfe1eea81ec2a50c9640ee0de87a0a0731a342504fbb9f761c327eccfd9093d19263108648a06f09640dc81eca06b2894508836b140540ce2e481f50ea21bcc1685031837e070430f502f8c3e0704173502d836207b2815c5110172120a814c0f10905409e159805ca04b061416e8154a047113c240502184a6087c0d98200a03f00b48018e51022d40762e58ff0a0373994323501985de0cba80bc0511e95405617782611ce1404e190879c9f0f3e1c1d44d039a5e15cc68150118066101404a4c898aee3222807cf17012540363b6878ea01709740f5500988563f7a803c20f035e07e2802c0510061400e2a190018c82187a374c23f04ca1ba40fc4fff889215c41d54ffd8306040c02e4ffb88ae0eda18ec18505ba096c18e4ff983e60b827fbc22f04f303a4056427384f202ec1394ff5861e0a341704e5f860e395c72f86729fe7095c1934ff18a6a153a7f7c48b09413fae2458fea9fdb14743dec76d0f793fae77b84a10eae1eea7f4c6770cd93f9e27b8f9c9fcb03f40aa4fe384b60c927e8c2e91fa13f86075848287433f64252439b8736007c1d04fdf81d602b27eec04b083e0d441ce4fdb8c3615aa7ecc75b0f1d3f5e33a866c9f4f17147d34fd5829e3a527e9c7550ee61534305849e8827139c1b784129fa30bf416a4fcf8e1e1d9c2df4fcd8a023ae27e5c3930ad53f2628084d69f8f19e419f4fc589ea3f0e0a784d69f8315040184fbf8eb63ef63cf864a9f771d5c2504fb98c52192a7dbc25b06453ed62308fb38b9a10427d8c5410a7e00c27d1c4e51f453ebe24884d49f5b3c14197421b84c2086a7d5c28705c13ea60d982029f4b021403f8fa49f4f02140418f9e8f031e643c04fa588c210427d1c08100fe0bc40cb81689f431e643254f9f8a6e16fa7cec6790cd90b6613e830705b13bd612d82dd1de93e6e02b87350e623b2476f800d03c53e6604284450d513e5e27f809d019e021c0b74f9589e6136a7c9c34f07ae0eca7c8c04b01553e3e350872e9f1b00dc06e83cd00d53e2e204803b0f053e2601b83c107563e1e79d80689f0b060c08181549f07176c21a4f8184ae09d27bfc109050e05527bec0d90076102c04b410b82aa042c26a4f7b84ea03342404f79895e131a7bbc189025d3dd60c685109ee70fb415e4f7181e209d27b7c03500d53db622885109ed703ec78d435b86b60d6430f4f6986aa0e723d7c22f0f5d1b7e19c866c83c31b7c0f04f67850a0a7203ac3e300e93d9607882769ec7115c1dc4f61887a1aa27afc0e904ed3d7601980669eb700cc1e5840b00d23d6678b80949d9f1ad476742cf89fa19b209fc2cf02f604fa7abc28d05cd3d5612b82769ea70c4c0674f51822e03fc14e4f4f868e0ea27a6c12f005a0eca7a5c355073d3d260c48f4781f604ba79fcee903413cc620580948397072c3514f2d889e0eca794c0bb01720c8a214c2310cd905b6075816d085202aa781ce8103bd3b6e3548ece9da71aa47964ec58da2068a75fc34f07713a5614382e68f6f1a5c03547b3808639ea3d8c34707551ebe21580ac8f5b062409947ab8b961d821ecc34f07b20e7a3d4c69700dd1e9e075842701591e961a7839e8f471994390832e86ab0d541a9861e8dbb05f435441cb8dba072a3c9c6eb1dd63afa3c6c1371d290af632d85b8856b0ad430b82bc8f0f3b6c1d5478380fe3cfa3bdc0571d891dde06f8f30802310f400841278486049a3b7c1731e51001e0b9800680d7014c035406780a6019a036c05300d901a60298068827f020409f41e180ae078204bc07f012d026603f809883f7020c0fd4141810205020a2c08102890eae02c83aa812701fc04943a980b20ea21d6c0590759050e040814283cf015c0f341e380ae078a0f2c05703c904ae02a812a8253015409443f7810a0fda04ac07f0129128e31284a2894b189425244a18c4a128224fc625093d154631185508a9b188c2a6454f8c46153a3b0c7ab0ec11d0e3d587428ddf1eac37746c78f561b1a39dc7930ef51b763c986dc8d531e8c354467d8f4619f2391c7a30e751c8639187208e171c8c38546cf8e461b3a3b6c76f0ed91d7e3b7875e8eb71dbc3ad47478ede1d1a366c76f0d991d9e3c687828e8b1e343a247398f1a1ce238ac78d0eed18463db8610891f1c5424747658e2a) (ReplayFast.packedGroup 6 0x188472a517783fe08e28bac28d06320b825d6cbad12ee138c4ca4bad89d613945d65171a2e2138c2728970a2e713ac4905171974e13ac4c6516f851a18fc30f516d8ed63bf280dc5c5203641ea8b5c5d30ec145a63bc907aa0b3122c1b6907d0ef341643bc516786de0db45bc515d86de3f62887c36f1fa53f060f98f9e9de745743bc45358a6a18ac77943978ada159c1cb8fc0a123190415d4fd98c4a3f62731c049015d2ebe27a910e86bb0d748484a8f8b8a2a3a5cec28d061e0b8a5cacb950ba617445484b95955e17545d74a8f8b92171c5474979891212824b7ce63043925b64b78b9512da138c4bc4b9589ca13ac5ca496f89ce1384274896e930326042758b9ca2cb065c3d1516386020cba8b0c25f0469457e07580aaa2bb1d6c252515b86be151a8acc49902a6135a8abc44d076942ae28290ab222545561b484a4a2a70a3480151518a0a416a8a7c35708a60ed23bac7750a9d45362268484a29718f42c85149832e064c47d48c99192256a440c1971101121e28e84870c8d45160c99144874b035c1d2514785f244728a2c3012239450e85c856ca283094c104513f84b644f60c28322a267172c899513b827a05ba89cc479019d3c6678c864a9f3f17147cf513788b2060a89ac38b20c544ce2d087e0a07f14d42ca85cb207d1e0e02c8782a25f44bc5ea51318c7a161a897c5e317a12e362f085e917192f4e2f085e917a544b672e8ef6a25739ec1f94fbf9f7e1292894c4871df91a46348864aa24f141428e51258b2216242d883b2a24716c42c45121871615aa88fc38d086d44767d68e56a23714dc88cc6291ccd445e3cb8646919306544644fcf8c463f3a0b3c19702cd42660dc825904113f3e2e285371f9d3cfe06d8f3e8e1f13ac3874e5f8c6a397a3c6c0db0f1942062cb90808013037c004504b86924262780d04b1e01425603f9094a057114481551118c360b8a87ac45921e9432e01c90ca98d30f1c634507d8b8a41f2798c0d91e613a7e2458e9e9f4b17347d24f5b81b23d6a008c0e30021049e0708126a20f13d488850b389e2441a767c4391d9d060e27f90b28207040c0c1501d8b2a407288ac3011d65444e2708fee8f5f03ac3d7416d808e05b2103c259040d44362108229015b443488980ac9f870ed4017835d1f8604d2889c01d003e080c06683b4a223053c26c510f829e135c30e82e6a21b02ec05e8203005e0ed2885c4571f254426230851a8d1b1a3472d5107829e438a882c5ad0cba16242c3825d0552115c7c98569108306c40f5483f898212f4420836f107d440e031836307e544060d881ee9e2f034c04a8f1700d543fe14382e2a11f06bc8474e279c4e16f46ed50fda1fa43fc2e685cb175d43fe87e8bf70ba22ee287ec5c30b8e17145d850fb920e239c1b788f0a1cf168c87350f98c82018287bc5cb203a153c29b8bb4a1eb0f143af50f38bc617845c550f18c8243be29e8586a1db283c2cd8a08a1d70b9c10f8e8ca1d3281c873c5a7149533561b7836d1401019e66a8c6d0066019a872c1b303bd438e24884d6a1c3061c7f250df81b210fc3c150dd8a8a00c2807c34f1e593b3e1a4840307ed0ffe0dc83fe80cf034c80780668f1b05e409b8ecf0f19436e01e83c90a960dda090c3470876102c01d8f7d0f061a8c090873107511cce0768732a1b301e403b80bd003e0eca86bc5d10a99420631585352102191a86ac5d11ccd426e2bb909a8d131a2477e500da01a1482869c3330a421db438f50d18bae39b2867c4bd0b753ef617b90c09c7714bc296866c8253060425881289c73098417783328ebf1d7c1e583cd1c891d7e71c83cf1c7512ce31684b30ebe3ef2866cc2518520ef46134c1f877a307a634c3c318d1001e15080069e7f04dc79f8066a197085404b46878d0e11aa864c1f51c95431e3468efca18b06bc3bd50c382421e0a860c6911df90e9612081a9042a1e0c04b83a50d463bac0f150bf829e42726c5cd89078a362a634c3bf18d142f629b85c50a9d42ee29e8566a17316ec2dc853d0ad5163e29a854c8b17163c309858a9a6705cc69950b79a2e04dc6bd50b587823862859c5db014e10da858c2fd1d7142be1a683f6a15b385462b50ab8eaa1da4270851ca15300dc03483770e4e1a5208fc7551fdd046e08f811b0cfd38561e283cb1c290b1631f82c520d9429e2ec866c9f130d1c7c446b78e4e0dd2095c1e70d6e04aa6c1c1371b05429639087bea14713d43364fdb8bb207647ed829ca14314f42c6473387e201e2004c6990e660f141d4800900d13ac60bc817b1d61427e757832ea13b0a341714183830604ba84dc24f03c51ede3db874c9d83011476050998872100c84bc3f706ea1ca439f5095848a035c76f5093837607aa848c35f0c3d423e12381e6a11b0674845cfad1df942263ab871aa10f11ec2985085895e10da841c12f057d42063cb87730a9941de2e89076a0ff010403b507d86da41ee29b854ca0f313ec298507786d616942a6507586da3f4a7f5c4e11fd51c3e179870ea0c714f4831470f8baa02443878745082941ce1c08391006140661809018a0e330ec6dd83c11b7941be31e906d8cee1972835c62109ca4132834cddb198e083c6f850678eba12d2832c4e91fdd418e2d78564a0c3159c30d829ca0bf023404484f509b1321e82f8c8d0806321a82fc4050812))) (q (ReplayFast.packedGroup 6 0x40e432351078952187a831c38f20c5059e1788166a20b029c8ef50cb89ea441a84dc67920f141ee2e2907a9f97175c7e5501f81ae432a7d2c4e31f49053627a814c9f0f176490f4eb1805e407a090c05502410e9602c83a48237015408d429385260b82743c1711d6110c631e9104885f10c4335842e8f0f15dc3c3909a8edf0f2c01b8068801304dc00483c51d0e1dbc00980051f0d45ae311916a8f7b146c3de8672a473188c3b04e8f809e3a3c08b4e9189ce3a4291bc04f07393eb67d68646a46b065c272851ca46708ec11c826d041148c6043808d086948be044808d09b548b6156861ea4570be419652298a7e0e1c2b252278ada159c29f839c91630bf44585225831a0c8a911c6410b1948867db818502dd487e2a081d30acd052e018814b05c9437e01d90de90df21bc5f4521d850a400a90dc1f51fa148160469204a4330634171521793ba139c4ef52159eda1362909c6150b11484673f858a829b05348e3520f84a60812906c1f505a101160228076a41737ac65d82151b45482615682e2a40f1a84798c03b1e6148161a88030a407096c104520185763ddc15b51ff84ba07b28fed19309b547ee31087e0a3f30ba417e832e9c0b0ba47784dff87f610b2627cc4f1bfe0f0470251dd89ea12640a691dd2342136a8eec4f523ba135c1da814d018d47de0a484d69e4304347374ad78c8247b430f4acb95962b5a58fcb1f1e42270a083c2bb020e187a8fac3c3079e315a8f9c5670a7e15048f8c10d006147be144828b006147b614791ec8f4f012c3d351ed852200c258fc301060e276256bcb1f060e2b5a8f5c2fd05d219cc78782d4a23b0be4174911ca3d3076411d5053814e414a8f3c61d056d3b3617e8ecca3cb190c30f4acd96260c1c5664acb86020bf456551e389f63f5a8f0c0ff0202187a8ebc62923ad477e27f8f82a1db43b450651dd89ea13528edc09b02dd3ece22f8fb2a38f126426b50558c4241527a9c3111ea546c627d8f9ca35f125c1da51ad8c52406a691c41b0cd9306e6938c1b078a348a56acad5119a048c5ae50778a6e41da899c1f3205d441e0a784daa05f0fd42df4fc3869e0182011c11300453a762d285a114192ffe52a85e10bd22ffa011c0ad004619e427d82870cda3a742ee4eb98bc22752011c28700452f5e320858896e746bc51441478c4644ca011c14700462dcc75c91c709ce286a5b9ceb91451008e0a78e8d053a0b8c173825b0c8a008c18d82c8828f0a1c0a3446b9e1211aa0a3c0ad028e2a3c8ed8b73177719e427d91ac96e72f5c7e18abb17d22eec24584e716e53f0e0a782e71f863f8c5eb82e707fe45e40e082e31d1a0a74156902f091217a42f08bff177a1624273859322d13f0e05684fb0196143c7e1910697af46c45eb51db815a13ec2ee8fd6828f051c74e814f1d1a0b8c173825b00460c6c8ecc2c90539475e319863515f54756163833ea3a71cf43a54147828e3a760a782e306220c4c0114147815a13ec7eb8e9d028e463e18c831b0047463c056814f22f2027401180cf07f21434883515d9a2e196c6944b7397ae2dcc5dd82ef22b9474623d8473019d43762a190dca39f45fc01851cd829e0b8a75cc629029e13d417182e705ee07cc75c51cb8c66048c88a8efb9df612d28e4c30901c63b4a348c6290d21215e77b88570f753ae632587970f2a1dfc72e8f9f1d720fd428084d8a0cf419c3ca40ad822602b2423c5c5108d471e314814f05c60bdc32587970f2a1d5472e84a1238e3ae2056c0ad0989471e28084891f89471678484669ccb40e477e48478c8e399442351c385923a0a8dec30106591d8e03887630a1546b62ee866c815b02b40a791ac9fdb3fb4339519b852a45e28cac04d1e854036230900c95630bbc8cd4aaf955e170c2e485c5156140be8179178815b46f48ca861d0159465627a814f1f8a136c8ca9192815b053c1738e8d015a3a0c8ca82c31fc546f60a791bd051a3a341618e82a37b46f40a782871d1a196474151bd89ea19b474ec4f5029e0a1c8c78fe31d3a1364210816ea273098472691bd06592e562389138951f2a3c5ca51c195d623b40918bbea2d30dbc8b451ad850e0b1c8d651bf8a024302056c4f509b202b40b751bd86421c72882c53d220946ee0838130a373032c24151b784c227c28dac2f703e63eaa8d9c113098946c62f08bd8a35f178451551ad9d1a0a728d5c113098546a61ff82a905c13f8e1738fe305c5469e1c88568a34b26d413089f4a34702f428851a188aa0ed2748c3691d21467e0d98a92a33b14f42b4519b833a0cca340cecb0d011dae3b5864aa3330074017839ca32f14f480046e38dc60c32863d0c70945465605f8e9ca32711542885191a3120b828c7c089004e45e28c6c12f05694136310904c85cb0b8c172808b2311462e044808b05c9462614982950061461e317862d159d2a4e129820295232a442e385c90b862a4a8c2d1850b8e172454a5185957617545dd513583d2162274ec0c9031a3a72841c5d72269051e31f828d05c20b8c1ff81470296420a6d6c4610122104267ccdad096233e28c1c5050f692a465488bb90baa2ae25fbc4e509c625ca548c5cd0b9e2a42557cbf70b9e172c5574bf797ee174c55c5181808e02a20b3c4e502cd45fe32085450c3d45f607480a8a2f70e5421b517985ce0b8c12d82029cab) (q (ReplayFast.packedGroup 6 0x4baa8afc04722bd02ae02380aa959f0d6c0304a098932125c73745a39d9a2b3a2cac5a30b2a167450345a39412168c52245998b3229228fbc50f23ed4bfe01781348d673ffc22486b2a5fb00ac00d81de80ef010c03b52fb85da413297ccfb10ad11b8e17c81930dc54bde1b790d6a34f14f42d791a6a5eb19a421b52f3809a491a978c19321154a263048cb89b3b3bf409c86bb0f3d32e62748fba996309849444c9d957a2ab42308a94841b367465c8c9d041a32c2977c4771ced4bb606481ec87b7176c240405f80be0f6a862c247218925be17985d5012213ac4b75193851a464a975c5d90ad54ba610580aca5c7044c97146c3a4e63bc40fd86c302814b9e183827d25cb048c81e42d183ea09f418382eb05a14b8e31e84c4a5c3122c24fc36f09ce127a8c9cfc5219648648c952df85de45aa96ece6f070e175c1fd8434a2ef07448bb52d981d602a2829c5db20a5375e30d8613056d368607092d8916322c41808307117501d602080749b3b36746eb82111b41367610a820f1b393d860718f608097012c90243db83620f6a96dc34f076501ae01b83cb00d51ede01b83cb0f6d06ee0dd81eca5b3091476f47b188760ef43d852d78d3201ba96ac2e3041116162c185850c3d14960bb852487bf0f7c79652d3889215dc1d552d187c639fa967c74f08cd3d3e1de8f4ea59b40c410452cb81ba1ae21d6c4b1075904ae0c4805c801b0f14035400b8016003409552c987c603ca292c43d0a4940160ba82430d510f6e1aa900480d7037c035407b87b601ea862c083218916ae34885aaa58f08ac3d34cf58b5e176485c4c81853a2b4e026811695a30bf44ef4ac5958a2b441838b16958b0c0417e8ac4958f2b4c18082fd158d1c0e06d870298f731ec108820d190131ee63d820f19e947de27a91f6a58b42dc62a4d99a58a36641218d9aa58b08fc1248d9ea583090c35647b781be1edc9274fff868e3ffa927c403249d0ea60a890fe8027004c1d448b385ce061417048b1916222ca95fd2c1257d4b0e27084e512394b06960819d032a245a960c9f50326248295fc895111a065c43852bd9f2e033a95dc0ef00f124ce17782f112654ae61e283bd18d94ade0768078a0ab18b482a500d89c6403295ac4610a413a862eb92b49c97395c7508e4aa56b13f41c99230a5671994958c72123f1415e3349056a55f176c73650158c2e186c2c34f578b9e4052621cd79026e34523afc593078e1d7a618c63f018202dc043808b058609dc621865c817f030405f92ae9817022c0448f56981330246188c07041a302a618c20f042230c2957cc2f06454ab60ac81a09d2b12bc1cf4c438cce08da617c08b01123a52604cc09185e085462143978bae0e5a955c61705394aa62eb8564a43f487c67552a7805a125c7ca815582aa1352754c67b0a2218fc754517b813e176c11c823b03fe03c48bd8030a3230b940ff919085cb00c40a982e49f070e0c1fd8f82a54b0fe428684d4a54708e407480aaa543170c826529f85e613943b0529d86de41ea94dcf4106854a660fe82e0a52f053c5ce448f883a03ac2268480802f123c00b4fad8e5a1c923b7c0df0edd1b8e3178fac83cb093415086e303c94a5632082bea2c30ba417c8e4b065a07cc8b04e7185d239c2949d1e100614a4615b82bb0312041c09750e19f2a438426a528f9fa6445a158c61f0b2206ec158528d83fe0b9a158c25d056207aa945c047015d4a26177832ca50f0a2414e52858bb2076485d52838bb2159a90cc187243149fe029927ea503037407080e5185149fe02a8059183936c6224843f1b6149f628b81a2a4f7014c06e823f00e13bee14b82e68ce718cc77d8672a4f3122c3198ef70a0a3bea93bc0491fbd49d61118272a4e70c1c13e82d0a4e3175c2b651c781fa471a937ce0d0aea36e2936c3fb06c1479e30a91e695a72c641838ad2a4d7113c1db52698c4a13a43b05267a4ce292c52b859514a1404e8098600a4cf499c524859b1489499e2cb85a1149d499614d83428def1b5c37b5263806600e461c526181ee0502100d03104013cfe0b98f3e99c705d4671525f87aa403a1a6c34d08820eaa92ec03300d12a1e2e785cb150d2e4605c80cb09012e3e5c785e117210b4e13e82d282ab061c0aa4f9b831604ca648c083010232425d2c1ab041a1ba2463c8e9174a048c573487f82b200e404a472b8e561a9a420c98f10fe06744ae4259837209640f5477b81f6031402e44539082010c05d8e7a8773114c1ab83b8801f3e6c1d5800f002a1dea43dc8c7033a065c43d48c7918e06544ac42bd87d20af292dd24d09b6135c2b4925986a2468292bc44b087e146a153c05500ae0a9a92acf531f563cdc19e525389d24132928c25f0c01493e21c8468a0b7139482d4e65891639923bac6230c92181c3ba524d8c32135c26d835f2341458e1789162a49713f421b524985da1d823f0c62105da13ac3f0524785823d9a922c62109d60bc43f04fe1883a3f82921ca091416177c50652418aee15cc711523f8b9a286a91ec5c30b8e287237fc6350dfe3aca91dc5db04e53ce60728f388d5b014c35650e389e2438a90fc65b19e1429631986ff1ded3b2676481e69b0742948fc4d1b89c61d8262dcd1b1b06316a3c3c44903521e1a884c4e322113ba606d819f1dd201a271fc3c11c7d404e8098646a3bf) (ReplayFast.packedGroup 6 0xfc414c829b07c63d0432086b319c63d0c105856f01a202f401f83ef0776016c28991730f06161c2a183b50232031426e86a71bda3df465944dd887e1cdc3a7846d0be6381c1a68e08818b10fc1228d330e92015426e8173018a35fa26ecf990d5202046a8411980aa37bc1228d811c4a38646618173088a3e2a062cd7b192a34346c0405b80860fac2298e7b017640b41f883e30c8200fc08c80bd016e03141f7805b0b0e18642a189810d020ed428884dc8233010c0d884531cf602ec81683f105320a6c7a086410d66046415c8ce31e86199c11383430f060b9c7944ce3816e0fc46714bcf8c4618945e74d0d8076025e21c840508ce3c2404b4cad810601fc0428cac99df09844884ced8b4227f2674c6450989339e1a38c8e99cb33c4690832b1a25323e02c84491db9106620c8d22991b187c643c499092e00c2359cced05361acc7448783808639ec05d902d016e016c3c1898181fa43723c1c0431cf6114c05d902d0c8202dc0d889810762161a359cce50d66114c0218e7b017640b432083eb25263d0c10587830a863a242c3478388a6010c73d80bb205a190407780d1017a02dc01f8f41036226042bd8d291a62344c6478cf119ce34bc643803b02e210fc12287828d67114c0218e7b017640b432080ef01a202f405b803f1e820fac1dd805b0b2633942c386b30a864374643810d1919321e2008c87076a34942058c8a99cb114c0218e7b017640b432080b70362160c1d88980991b164c22980431cf602ec816864101de034401f8f4107d60eec94990151e860ae43598c8d19ca176c3404ce599d6339428992be991b114c01f8f41061e33a2359cc8d00fe1aca672cceb087e119c3a6873119ca17fc4fe88e7032625d2672cd0f1ffe3432359ccef1a2234ac6728d27048a01640b886b2a2e7176c97747a386020bc43d14d3594ae26fc13089fe9a6710fc2fb846c99db03ec062812e99d30d0c3339099046d338e32090f10a7a0d6c4c04cdf89c645ca123cbed0a0a2f7a0fdc1af048e07ea66eccdd02e205e46744cdd9a66337a0bdc17b02f205cc0bf8d3482f733740b8817b19d933766718cdca6a3149c23f4baba6a225d42728baaa52716bc8784f8f9f1e3df236ec0810db938f605c80cb0909379e6f385bd1c7906060bb818119e1260602d80412525259e27584e712cd25de4c084e909ce25da916c4910932045a8f6d1ed24594d5e1bf8dfe9957020c11f8ede9567020c03f8caa952b2a545d985d515652a562e985d115294d562e889ae8b234c242c853538c46172c924460188c21802845c5af21751e3617e908a8def021c11943d982b21e32028c0510ac20f62132c0e104ca1bdc0d24f5d81a63d728b2c4e522c94d4627184eb132509de13b8232a69f0be4169534d833a47e26bac5f30bea35d29a5ce0f0bee37aa5b7cb6f0b8a2dc29a4d349120e171448753498b96170c4824249849a09246d9488191022d944c8819311fd4d1e48088cf032e220a9a2c2fd0d213f2609e8fc8a687185c30e92cc82570414095415582aa136a9a0c3071ded4cfe1838eb2a55b05c4956510f8ba2443a2ccc59d0b31401e1209006875b111c1d652b987864ae27c1c4f11f054a9e1fd92a68e0705cc381527b810649ea43fc0d510fd01be06e806e9e7310fc79c521382fa05028eec02b23b942be30c9212804715240114441888242ba7a7c43b1e9d4a962ed8ea69d6b089475a525d89de4a92843c0d324b93f862268fe09f5f13e48434eb189e23eba648c07f19210a460148eb082430ef409041078522041a89cc2ef227136b62728daca24b18f489251dd803647726ffc4f31bfd3ed62718fb4a2ff0a3c8bf50878cf2421a807ce7f201e10ca75bc04d1d6d4ab606a92ac9d8f08ac76351d38886100c28b8ecf23a61dda7ffc3bf1ffd42b68568e1ea67b0e2c216533b84ba07c2440c881032a06744af488191022332947c4e306de4a3a894d1290f693c168fc8f051f714ad627192b48f7b14143de533985f24cba99bd2af015936760918d9c9dff3bfc72d53358c5a1384325811f0f2d4cce2fb83329ce716c483744519ce6114405c8510a66307a40e1532f84fa3a927ddc6251f7515363b985330a99419e83386468e2339fc388532d832647e2887c4e7221d32e63128cb8a4a319849288342a6570bcc2e7870c8d1b13a43468feea65302440b44f03892201347814c439886314a993c4f30bae0fec1c28434a64b463402e532382ee05d48604b7d8c4618945be4e958baa4a7a679c04f1d2931ee6798c7b18fd4c860a7917883770ae415d825d03754c7e12b827501723fca98ecd6919fe04dc61d531b84b23eac173825d030a0c9298cc2c31ecd4c5e32a866ca62b09f43c85313887611a2395c03b06ea1cac04a52b185fa39547dc86910f421454958502f8c1a40ba988c2fd1ded4c3e0a78326801310ec004530d82e606828eac67723a925261c59270925f252449882e9125d252617782eb1291341617982f114f529c617982ed14e10e8631283a099ab33545038a1699e7023c63d8cf3042a3412985c033007200ec619530986b60eca8ccc01d0056045a81ac02b005e46641cb839e940f40d466a8369140d4c1e088810d21b94c160278f4a99ab335481a5303898241fa340c4f3086d04fe04081ab0d0204fa8e7c285243a473a980cfb103b2)))) (q (q (ReplayFast.packedGroup 6 0x474674838f0996164c1f983b10a7a15a482881e903ba0c6a9afc2eb13554d7602d8588a1df442c87751358c8a13221ccc53d0c8241442c9919d07320e1c89a831aa6b714f41cc831a8997164c08e864509960f748785029a0520d0a265c53d0b2611fc954839309954d3e4ef82eb136115962c9922920a2159430c86131d6d489e2b6804f244d4d0e2c992848fff1ffc27084e314211ffe3ff8a229baf15040f68dd691fb21040c9819711f94ca62a086869d373a6c8f0530785de0bc449e529194fa0bac58b4b1994fe0bac58c5213832a0bcc82d4d1b85ee3f32497c5d11a35141e497850705da0bcc53051a3805e007c0ef4fed89d62e5a78cd0e308aa347a74ece9d0d213c2e14282c1248e465415b4f05a48e4bcc0ef4ed3850a3c2a68fc49109e233b60aa80fd09b532e68ca8b9d9e8e0aea3ffc4e109ce28523fdc0b923451e160238238863729cc56b431986320c6c0674291803e0a42358c10321fd1a1e08a934e8be314442cbc18709b5141e178892e8a07113c984411d8c8a499c99e85a10a06191426e8199267a168408e86410a0e27a4146830f173a040c7854507a67a168451b848b0a060474828930712520bb465c82678b8a294a08ed33d0b42191426e8503023a066625d8a2a823b191499e850309ba16844fe8a371136396c3cb875520a2164c34692e11252287427d84770a0e04744f48199055242fa0ccc64121a60bdc348814f0a024d0c26b411d8b421a3449487ff0ff6144c67682a9055e396c3cb875525c21a343d087210e0a16842cb82fd1e0a3c449a28199031e091428486b10d561a1c13387850d7e347c2f8811d2426486a676c64120a2164c89b85888a0f28dc24582850c820a74088913709460d8c0c18f432521140e32292670c824cf42d085a520a24d6c0ab8a41146e226c272862d032a140c67682850582491c97985051fda0bdc15c922d01f60a4475b4503832a18b427287ff0ff61a341788e5b14561e5c3cf87a11dfe3c64363876d0e42140428385030a420cbc87180e5048604f413393291da54d6e99e85a1125228dc99e85a126b6044c515535ba67a168499a8a40a6b327a48f689bca69f043c01853438c32162299ed25d14914c1e33c8641050a0b04979833f021a44dc18b812f057607a4646525d8bc2291a869c28d21a60b8a911c50d09aa497484d83fd22ad434e08182be8bf707a491145f98bf217ec8695301990e445a97cc0fb05754b7618b80ce96eb0bc49344a0b941628324b3c0fd022d25964b2896716e94af60ca92b494171784505528f829e0a1c6868e6b24ab06347f1520583ae00c28f9c4ef1f3947c6179916aa3db0bac8b54763a5ce397c7828177089617b40cc87629d67029c27f816e9643048c13e830716423a92169c3071cba1bcc1698eb2a14b048c8524b218dfa1bfc38282d38a0247b416949db941e13744e284c713b62c848f7c62f0c8e1e5c382830721823bc428091ed827a438a8e8c67b1cd92c868a38a8905da2c844b54a8995122c8a8a3c113098d4316183827d0c52395c8a387970f2a1e8472f81770e0a1bec390844b24e60a8c78880e121892c862f08968951317845904a8795122a1c5c451cfa06204d274cce990c1e3a92743c4a9021e437430f4e7784e635c25bbce771d0e2dda661ccc31c2f385c20284031979385e70b840b1981330e6618e250812386284fc2f9033a427c99747f7846a3d7c11c45918c3218742c846b38fee1aca646c7f71919321e3fb8c869d6f1fdc75b51918fee47b28c4c7f725f128263fb8a08a2f71fdc98050358fee40d286ec7f721b944de3fb9306a22f1fdc8e750f58fee4b72025c7f7009543a63fb919095af1fdc56b42e58fee0b927d8c7f71f61439e3fb92bca0e71fdc8bd503f8fee49520a5c7f7029540f63fb91f2a00f1fdc9024f218fee3c827a9c7f71ea53ffe3fb91ee9f7b1fdc8e84b958fee2e527d0c7f723110e5e3fb83969e6f1fdc8394e6f8fee3cda148c7f7052139463fb8e6e819f1fdc06744758fee11d2018c7f7006129ce3fb8e5092a718b47d049339266254c1798a729f5b39d40114e878ba217145bc496589d2139c4b24779838a42f2085c10b09b113b621e846682bb09f49a782f9207a3a1c19780f702ba050435e84ec8c0f139c1b78d130c0e18243bc90d69f33443c88b4f8f86c644dc2904a898ba617145444f8b84f60a72784c5db014e08e276ec62f0c911f6688787d89d3b140484d42df85d20b7a73bc5cd0ba22e22735c111175f1fdc5d78fc503fe321a724c5d71ced1e4e3c990069c8b1fdc08891f09b9f07a45eb4c898782373a63ecc8918f938fe1a383748f0f0d1c3c34e0989163eea703c1d90bb2418223ec5d708f937be1a08ded8a023ef26bfc679068534c624593149a4f0bdc6864337866e19b23fec5d726791fde3fe85e10fed34962e18e6a9a47029c2ed823a9a4317648f14d138ba24a3a688c1770341343614391cc99c7116480942df8c4640fa100c61f05be0802659c2eb05da251264ac73718ea38fc7224c718a0a121a4c0c25b26851e0e06683268e6f43d495c8c708d6747842558eb689bb137474e90e91491137652b90e7141d114e21f844b088a39221cec39f073a175c85d405b80b601da08cc40b00760ef41a387b11f5a0dda062cf8f0f61016e02181b107d6114c73d80bb205a) (q (ReplayFast.packedGroup 6 0xfca55bc3a3023a164c32282c91c0e191408e824714fe2adc58bc28723862b7e0a78e8c956f2adc9af89d894df198c7df49cb92fe0bc45ac484b9cde0b820ccce5b0f2e1d5483281988747091c42589cb0c52198c2cf84bb14560e8c32549cf8eaa3fbc51b49cb93964dec4e589ce94d326341798aa6929729bc4a582f314d129be17582ed127925ee54c82f312f5099e133894b05e22c5a4e5d05114de226c5208e570f2a1e7c37d875d0eda28dc97389e92306272c4944a6fa0a2168451d88971cae1e543cf86fb0eba1db451892e713ca460c49189cb815a343473582f70a023a624bcc9790c3d254e5ad8fef16a9250e0568fec911322244a782eb1285222617682f314dd099e17482ed12b5091e08e8267048e166c4e8811d0b3e091c1338bb70b36415444484bb210627244e384e72719222608e8267048e166c4e8811d1112099c5db859f21062b7c123859b20aa18843868953139522265db859f048e166c82a8267023a188408989cd122627444448195210640344e349cf8b4204744e7526d8bc22662929c4e5133148fe2f08904a26b150c1d8837f092e49b2133c267176f091c425c5a124b9099e425859f176e420c123859b20aa099c0898cdf023a4e32425c59f176e420c13387ff0b3e091c2cd905510952ede123859b0b3e41541338a3d0c5e2edc82684e502264da282ac5c3149a420c91f426784ce167c25d82470b3e212c9b0908320aa440e2f08a28a0ab139c2f08a1a84f32f5454e82d11669091e123811304f140e60a78fe295f321b47d3886a896f44d4252427995f228ac9bd82791482138472b83a3a072122c51b4279946e226c9bd859f1cae1e7c35d87950eba1e5c3aa862f0b26122c09184b7074609e423b84a3220604ea13cd0fd20aa2872115c22b04f12be6314859f15f2420c133904d143a139c51551358946139c2458ba295f32be49b34bb7a26a413257cd37b0c5e091c2cf90510b26099c82684e7143a0e2c95489490a7e3c822b1c4fb1f3a07549428563053649947228fc704ae09d407683b101e20fca1d0c3e521350e6627c85d70cd9091e12383990b3e0e3c99484bb0742047457c826720990e865d585d707410e6612382670b3e18a41cc936921064dbc82643998c52091c133839924a64d9a1ccc24704ce167c841936f1ca9099e2cf859304ce0e645db81d91291099e84192851521091e44d8929271e091c25d859e848f4dec3178a4109ca395c826879f04ce1db412387b4a727437488353918b820b3c87e538f8c5224a451584e9209a099c5245389a0a2164c9c4538d8c421c343cc8e5b209a18bc4e5538b83ba469a9c4d01507623ffa9c3cfef17bd4e1627985db086e10b4052809f07f23d4c8745377a6ee25f42738972a6ef13a42758b98a6df4ddc9b75383924613ac50b523f8b8648fa9bdc11d13a94dce4bd8fef13052f269b9897f09ca2f229b9c4e109d2264a579c62d0c5e2bca57cc62d0c5e2be294cd299019d4dbe5cd84eb12fd1e8e0c987a2a5233eac45983249633054426d4a6b96320bbc1748a6a964b2cbc2738b249fdb4dbc948462ba7063fb22b2c62b0ac93fb67f6897aa60f4c1c9bd895a94ff4dcc48b82ef1221257653f893f05de257253fc2f105e629fa8cdc153233542be48982f3134d2ba60c28fe495bf42bc56f84e715d142be27184e115b9296e2c5914f14b52afe14e81111ffd296e85784d494b3296c17782e914b1296e55f82eb14b5337e66f8a1509ca246a9c1c4e909ce25c29bac30110ad4d962468c8e95a70a7497e8ad286270c4c7d5536397ee2642961d36509d24d8a634ca1b09d6249a2d2d3752586288a2cfc5a50b3d2bd649284eb14311596316862f15e90e86087856486d30da41d045a5941616942c9928518d11c3e2ed82ce8b4f28744de870f1251169658e81130b4a2a442d38a1d26f224a42758e548b4b169c2d28b1d0b26292455ac53d15694e061c38c6f85121a1a634c5a70b4a29223afc75f18d2319c1e48c6ea3eb47d462c83c71c3d4dfe07e8fe2a6fb26cc48f870f14254dee1798a7c963b19142634ac995920ba41778a6e95932a0c1758b1c94bb29741758ac8a6f324a417989bca6ef13a42738974a6eb13a42708920a6e70bcc17889aaa6e30bb41758910a6df0ba41778a68a6db07d4725536ba1ba16227efcfdf20814d761c292a8a6b708e411a80e9015548f681b935c97fb478408b4bb78996166c7274ab785de0ba44d444cb89962ada1ccc3990b3648f4529439987322ff42e38bb697af0e1c9ad4ab587264aa2265c5c30b9e2ad224ac90f0b9222b21ccc5c30b9a2ed208ec4cb17ae047425d859e823b04745eb9051050a465c24984951ca20e625ebcbd726c14da6494859b12492f5e142811d0c8a131c8cb90510c82164c5eb81e9141214f482891a719194d9e513859b145543be2f08f3497af14f45eb50bba33a0f9485d866b0cce46748778530a6cb2844275891ca6c7139c48d51e98bb247a2265c4cb26c14ca682885930ad2375e29f932883774aa4309861b0c3206ec07d812f019206246eb53619e6a17842cd8a4ca6bb07b412a8234a26b43b42cd8a3d09c2289a876ca4109c228aa727ce4f13792ade5fe85c9156d167e2cf864521d9167e2d3859f149d132e08e85930c8214f489a8ce9071e15a49ae811d0b2614f43208589226a) (ReplayFast.packedGroup 6 0x44c8e180170696211c45e434b8c5e0be64498f991121005e123811f0c5e191c3cb8773217a071432282c90226470c14e827b0bc2171431786470f2e1dfc00b904d1592211c17c40178c5e191c3cb877320f6188429b8791069642f401e877f1f4e1e5437d849d166a4ce400b411f93ee091c31786470f2e1dcc85e81c50c8a0b2408991c3053a09ec32387970ee641ec1b190bd038a14dc2e2877f0f2a2a5c4f889d912b61274725406b8c8a091c164811f00d52d6611c9141047501ae95f8d850b7616d41f883ed07d20f842b78c231b0235ec6be806b1e761ec208fc2470c5e191c3cb87731cae047c9a4811316b1390691f890696b3191444b8895112642f472081c505d2470c445411f8226047a17cc2e916b23e64595411f9cae1914123862f0c8e1e5c3b98e9b015a0be485e81c523b209ec08f4e9b8c8a18bc323879f0eda3a6c5248a3b144a067427092b5223a148450b89e508b2470c088810d0306414c0e890069d37191c3cb877f0ee619142e290bd108e07143ff91c3209a0ba44ef8f9913b9395e123862f0c8e1e5c3bf87730c8a27dc4fa90bd038a044c8e189f1152e276427088471c9747b44d54943a3320a1c741917903ba259a45ec88b26da221a17cc2470c5e191c3cb8705015a250c45e82f913c9228e0c1900720a5047e72b87950df61e5c382862f0b8a047c76e849d114643244ef4e0589ca47ea54bc9f11f3227ba2cfc2470c5e191c3d087210f3a0c842cf8247121e2a5c4d04bc7808e259a588cbc7133129d674d811694c72d1c7cc8b28917722ec5a342a7a51e2cca0fbc2e905de298a07cca7505d62c4200bce570f2a1bec3cb87050c5e188413e8e051c9607dc98a82a701f2005a17cd36d05f2423455348bd9152432445e4fcba5763efe1e08c5c908f17144234281a08617641404847908e14dc80d8fad838a0d8c4ad467d85e20bbc49b4281822240f213fc28104fe19f27c7c5c9253d375e7e58ea11bad207640e8a911bae3f2a5b0c2f1228925864b0819d13252c4e08781151625232682185d924523e1c343487d90fa45244648b609ec30ba484f4bafa0be2eba735d05f1cd534ce27f8fac8167039469940b1804e02c2005c0b30015079607181e48013036c004439793020e5a6e7c5451b9d3c8627992a6979f00b48ee49818a7e4d7216dc621179d0ace16d898082570acc0954ebb80a63aea78cd04521e93aa605b90729c8f17448b446e385d21b8a301c60325113906270864899030a146404c31858a30c26d6cc2f207d048606c8120874b00e41d24a078802281a058c01d2069002e058800a9a6303848024ce382ee3d82632c18d1d510b968c582e496cb13cc87041e582ee49f20bfc17f03c92d762ea8dac9627410c8bd4a9ba31643a24c6cf21157d256e7849133220921f64ad887d033a263253cce1d1c460ef47154a7785e62a6a532c04f1ea121de43b8a7705d62c4a43bc2ef05d2299243ac87705e20ba443a46e983561ba24acca7905e6256245dc2e90cc619841238b4118ca22fc3038fd3033a3e3c594487790ee0bb445d4ac3832a3672533c97d1fde261a52cc247119b2d944af88cd16ba1414894411f9586191c3ca86fb0f2e296428386630a6e044c5338ce305d62c4c08f8b1499c718844518a791a622982533c5071586044c32387950df61e5c52c866305de0ba4451811f14cd2a065368a8105d62c6a536c2ef05d229b24abca7705e6255a4aacce312aa0bcc53a4ce385de0bc449a4c7798ee2a04179895e98ef0bbc1788940958718b4317918705d22b0a632cb3305d22d5a4a6c94d16360bb44af4b59966a0ba45ac4bf78c2a16424a6c2f105d225325e3c24712e63e644be4bc18bb60294027823b086e097c6714b93822e00b407e91c724aa43a256ec19322c5237e1b6836b15ba237c0918b9296b7390472383c118ed2bfe71a8c65078238c255bcd1f076a032c7f28f18953b187c1aa84ab246d18468e084e715c22e7c09188e2893b188429b901b093a184213cc27915dd2a5e18092f094df2aac5fa8aff05a22d0a52ecbc709ca25f22cfc2470602167c726894125e222aa4e0d25317d5228e53b8a65152e4ce44514889860e4cba2cfc5f72379166e5e0812311dd158e0ca900c87472fdc9b184eb1751091e2cf82470746158c44485d90b2607642b68363071e166c9bd89c126cd166e08e859b13a2289c4e0c62f14dd22261d193430ac74d844e0811d0b3e0e8c8418ab7048e41442c9888914ba19e425d86290ac6192c8ce90bb0f2e0d8c1c083a10c2a1c148d08a6f15de432c13c4a5d911204744e0859f07464e2c9c48ab7048e164c0568b5b14ba18bc7df81d5233a0d8c5378a9d05d62cd27dfc3a30a7a41449718c8c911327042cf83a327164e2412388891f7e12ec8cc917902a6045a4e0c59f0746420c55b824720a2164c7f689c10cf212ec2b18629233a42ec1b18381074218548d08a6f21964d3a4e0c2471fda02b408e89c12052415417592e7136541562f089e6a053221c175888a9383270417589a69fdb04742cf8247215e18bc7df84bb1c0e192c3cb87551fda0bcc74c4fed8bc2249a7dfc59f07462adc3228b5b09893a6683289b29c0f247417989b0976f4dc448a82f313512d6e9c590830a7a41442c9838f20c64ca433381d514e61a1c14d83b106c20ff45aad0292536))) (q (q (ReplayFast.packedGroup 6 0x16dc8368617053a12b449b8fe895bb2ba41638783185e3a0c03b81150952043c25684af1fd22b742af86f908fe2a5c95c90ad1cfe3fec26a4add8b6e2b72574c2c7248e0a1431f8315062e40b45ce478395d21e0c8714b1b8a861514343475389861d4c2634adb93ae048c51c459d8b3a29423a9c5e10ea525a633c889892871d54832488b89d225a23a9c2c71116250c46e896b15b62e0c5bf90651d3e1d4c28086fb09de471c8ea811705ee01347c58ea49287250c51b496986da3bcc83e4943925228ac16384e920ca1d4c37d89430b2641bc79a4943858e475417b888b113625a458d834b12852c6e4f4932f13a92c5e70a83bd18a91e0e0c687831ee925a65158a4920b228da1c0c9fb070225a256fc29d009a39e256cc38f0b5e0a6c8ce438194aa12fc260888b0702243c5fa89a1161a2f9c5ea85051d3d0e061638e73070222ee2f1899c87030b1c33b84bf11162b641c088ba95b319dc56f8a2915b20b1c33b82871d06013408b80fd21d6499256fc5c11d4e43f256cc9e715b2122c51a4ad989d20bb47dd4ad599862de24b4c9fb0e662952478c04f19e600b408b48bd836a16ea399c73314a52116336855f0b6d1cce16388bd0e6641bc8794733908a23c42c9873325e60a14254810f10d2178c5c5473392d21ccc5c288db032a2e047a28ad90246487a45ec2c70cee23c445e92470c7e0b1425484ad1d0219b42af8f05126f08b41a148bd858e19dc4788733126e197430b829d095a12bc56a8e7511792b5616387330cee197430b829d11e212bc256866d15aa04548378add8bba114403b81df005e01848fa8a7888a3106c2288eb095ab175c45ec07708fe22f454bce2b18b20f3470c42cfa72206d41674a5d924e0bb44f34937926e194447885b714ba29b6617828714cb04547434a5d91e20b1c33b8343067e3fcc574818d21c529667818e82926f1944163867711e224dc0da8898859f17041678a90926f0a1c7418557220d23c639984c2917b119422f8ba88e671ccc52948bb928622661a1931f067d1cce39987898bc62932399c4bd14520b1c83785ad113243f452382c720de16b425e889907364ddc4458f450cee164c8b38fd30f120d0c3998c55216e23dc46d88e50916117c9288fd8913313e425e82c720de16b4445867706860cfc73a8f8115a602e41438ff291170b1c142863f19020b148cc810101f63b4c15d861f0af647fa43ac93709d62a2a434d00321ba2b5a423cd231e12094c96644459f3e0d2422290968c07180c3244839877210b23f2ca5d09c213a44c847639fde2e821c8c53720363eb485e42ff81764b520b3d2351f92059a092c2ff024a0a921c0c1d920863f6c14e838107223ffa37cc9811ca20e5a2cfc5d7217249c2153c38f1625051e32291c2802f005c4e980171132005c153814718ee167c37c4147802e0a9c0a382470c5e191c3d0872115ba249a0a3c2a7048e18bc32387970eaa005c32282c912be1d8c4a68b1b0fca2d5c27484a506c63f6c5b6814716e11f9612391ee8ec7005c123862f0c8e1e5c15388390c8a0b241438e8303b2075c5b6876316ae443c5a884f317251d8e00b8247054e19141648e8303b22b547a28a591a3a12ec2dd42a7802e1be415387e514da091c31786470f421c843b147e58c8a0b24153828715be3a0a3b1c9bb14a6279c130922a854f1be4123862f0c8e1e8439087970eaa1c1400b864505920a9c2ec9043022607647ed898d1d0645841b1838516662ca427384a4854f005c37c82a70ec51e4652385cb14a51d8e123862f0c8e1e5472e8a53222a178c28090c51cd6279a153c0170df2091c317864702261d8c52386450592005c51480a70bb613fc17486630cc21e7c3b687970ee6091c7e9907506c6282c977923111763a0c0e282a70a9d1d8e00b8113148e091c00b862f0c8e1e5c514910f14350a9e3cb8755002e182c25082a68df3005c4fd46e38bae0e146ff40179d721be42f0801682bb065453d401793fa057400b82470c5e191c3d08721125226f40c99018896f21947d187d2802f057400b8645059206d41a5c1d914ca3f6a198c19312c106d682181d91fb64e0414e415d8bc2226c2f0815c831f063c198415d82ba091c31786470f2e1c140da8645137a432458b89e8836b05740898017048e18bc32387a10e421e5c3aa87050c8a0b242ec904303b23f6c4c68e8322c20d8c1c284b7166905761238017022627f432282c90fca26340168645059204c44f98123098e34742d785df13f1047e0ea91d880d734c4762401780d6005c72089f70bc22d844cd406b802e091c31786470f2e1dcc32282c90b8a42f40e2806b023e223474188751dba137c0da834b02ba22f20dac8f116ea220a0aecbc11ea101ae123862f0c8e1e5c3b990bd038a171400b806b0a261914164849b023e22340da8e8310ea4a8431786470f421c843cb870510e2222c922815c836b18bc32387a10e421e5c38288831d060bc492288c102ba3b7208fc5e1048e18bc32387970ee642f40e280170c8a0b244fe8e8312521b8c4f44017802e39042f08113002e047c0358513048e18bc32387970efe1d543228af9179a21a43c881b50ec62d220dac2c923860a1c0868111029e2f7c7a28e8d036a048c68e88a307da16ea3c8cbb109ce4e1a00bc11f048e18bc32387970efe1dcc32290bd038a) (ReplayFast.packedGroup 6 0x1842e084dd005604c459485650c8e0c341bd836b0387286450e85df143505fe0bd81b5058e02bc399802f099212a4144817f0b0a1d7c29383d90e6505fe057828902f606d400e8021005646242a281c30e6602bc09f802f0bba07fc55b417b836a0b1c2dd83810e66375c05785b919ea42e433586670ade154c2c9802f058200ac14484c9220e15fc2be81c302620ca40bd8b23241e14c45bf8343059614040bf90c082f705ec29383d9a2ae3ac21e9c8dd11a6118446c43d19692241c58292e717bd02be39984af015d0dee3cb8773061a163c83d8a4c861b291452485df148d0a861c38686815f02bc0f3d0ef0f123cd2057c733036a008416780af058e467426e8a0b03ce045434384c9027e0e041508733036a00840f3813f0bb61a1c19a8a931f563c82150c5db0cf202a423d847308560d047a992ff041a3bba054c6790ebe39fc21780a91bde3eba0f3c0af036a0b1c16787330042068c160810f0992079c27b8e69066a1b7c15082231f56162c73f8154854346742ee427f89d647c20f3c0af036a0b1c167919d09ba1ccc16084c90cf213dc1c08341182a0bdc860850114b5068e2498686827f06d41638c470e6502be39982cf021e06d401082c70582164c2dd85b9217215246eb8cf50aa6199c3358115052e1a1c5398b89015e0d1430f83610992189c2bf813f138a068c19a8b23152614c47d58501171e397c54441a3938a1324098927f0ade126c50786470f2a1e7c37d86bb0346149c22684d70682120477a82f701a20a8418681e7181204ec0918a8483cf00dc0f3837918f60a94392880d04fd0c361868c3d181e31ac6338c25049e01fc0bb8c8e861b079c63d89ac8543236c2f088dc83cf04dc6ce8a048347283c0bd84c8827f06d416385b90e6600842dd82cf217219ac14b8553022a29cc30f857f0c4e13240878b890d0e0d841a28dd719ea02bc33385c10ade15242c982c10262126c1c083d1027e05ee1a08ded0a6104fe1a18b7f0a2649fc1948335152614c412784d102f604fc1e98b791706433498581a901aa0f6415081e70dc21b9439386d70e260dec0d187e106190f6663083bd18c50f4e1e083cb1c66335c6ae8d8f05420f6209fcc9116fe093c1e98b7918be30846228b83219a4c2c07b8159027d0f4e6c580db026e069436a86d10d2e1aa435c8db087a3191c3cf86bb0f3a1ce4194845916462e44293844d09ae0d042408fe51dea0bdc06882cb07a211941e98c090b4e04ec35884b121811ac655085e11545169e45585e1115911961e08ed508ca04dc63d8cfb1a121ba468744659ae635945d28d6e87a30f446d78e01174a37921e8c6470f3a1ce41e886210b4e4df48098cf909622e946834381865229b41c042cf853606d683f81b485231194480845f11c106d60da8291059e491c74189688ab31ac461d434398362d8445e42cf8e6612bc4ed873317162c5c14884f7095212f40da867906860a643808c1f03aa0b3c7ce855923c90b3e0da82910cf230b439984f7183e392452c921115aa389c1678e17048e2dea616c203026a02ec06480cd1b59307e7ce85dd085e39fc3af8a0a97172c5c39984a9036a0a644ed8b8b232e312c60ecffb1cfe3ac25c5d1a3232a2e2c0308c4a93b706d44ed8290962f1ccc14884f7219e157c7ce43439dce0d0a4edc67906860cfc12b8f70917b307c60e4327989a2c5a0dac733187e491c74188bd036a19e427b8e61214e16dc61689db068612bc33c833f0cf20c9c2988ffb0ebd06d60da84c90b6e30b245ec733187e0a741449247052219e425e88bd0686186c30b8e690b110a4626486450e660ca41488380987f1ccc61f8fe7045a35fa626ce7f0ebd312e3af9242987f1ccc625822d187e1322232c45d08ca239a625cc330991311e7f384c8988313f421a4c3f895a3fa261bc96705cd15c62b985711b7930d67158e1d0816331a358cdbd078a3702096c12d0d6130ce1638677068530b616392ab20d93056734900b068130460278bfc970f013c1cf488b936e26ec488888b13610f7e9358b8707bd2e060268e810c3e3adc29f81de96ff2dfc5c04753921e173c45547338ea61ccc26347018e021e2c19e4c07805a007c08b4bc1850e45e4027896692f30a5c4bc4bb18afa4c22193c25717220c9a5cec47f20ba1be25c9cc2f050e323254bcbb70c9116f62de8de707822a5a5c6c21f233d2e2e1428641056e0c5c142864117392e262be80c786b6031c9844b878afa0d6a5c2cb2306852e0e61a8c07185a30dc619857702312e066208c3d077a30fa5bfcb7f07960f146e64b7f9912374a5bccc0f182a0ef46084b7198960ef462641a581b606923afc75f19292d861e583c11a5516f663985bd188d00861608c2f00412ca644e8a3913ae2ca40918d2e965328e41d38a50964703c47bd4a6d8ea60a445364b178bba45f42174add8c86441a54bce430b7a37a2536c5e114ad296654b8a59079e0f2462a4a5998ba0f2c70e4783a3ea1e0a49bd0ad162e42d462c42cf9c4a16f46ec4291897a0a4425e82c7171a41bc2d68677059e18f453685e1170e23744b58b8317122c8c0ca85050c460bb482d478398ba38ac1e28e228523475449b863d14da18f4163906f0b5a29643c19247050a0a440e890450d0d296633b82c715ba296444c4adda48e0a1418b8cb8926f19dc1638add036a)) (q (ReplayFast.packedGroup 6 0x414432291c3021e045404e8fb115b22b722b1d0510c8a091c0108dd7002e0274841847d176e16948fd84cb9c9e178c26545538c523bf432487970ea645ac9aa42dba7162ff20deca9123f500862b185530ea2008421782db152a25dc3c7875b110a09ec21782db152a25dc3c7875b0cca06f48eb8889148a0c1c15288bd118e4b84370488592a22cdc8328b3e8eaf13bc26b47518aa6158c3ab809d09762a5421787510c4624245838be116422d2a3a8cbad0ea21e3c3b6889905a6221457d88b923062c0244cc95111862cfc8c18b448eaf158c010828b15960c7c09882c912c5154e2b180210aa62aea3a9c9b70baa285a2b1c7530ac61d4c54c80168ea7008400b85538c360a2c144809d1e6e15ac333853b852e2262010c0210aa614ec8ec8757013a040407e8753211616bc335925a8ea725dc21789688a77154c3a940218a76154c468811700421d5e54a82db12ee10bc386875711b922264798bc511122bc246ec92b147241945164021a34e008455d48d18aa614ec08b91d9013a4e2c2b1d2c3151e2edc72a45538a762adc54b89eb152a10bc46e83f5157629b45d688850ac62af41838c9d0aa5221644288d1128d2af62b182d30e821d443118bef17662d745fd4563961e2b9c58388b91602188c2b14abb863e0b241398abc956f2adc2d78021063e0b241398abb157b34d45658dea957716bc0108016956f46741c3c387156d2a5e54b91d9153302745db8a8f1caa12ec66f4a978a76476404e8ad90539258e0578d148a77190c4b18753085e25dc29d4753952218a412392c3152d125624a85c30ea52a4e05c91b895173d94544c4d320a51e463169066859f0b3c3c842ff8bb2466417f935b14eb480c12992d485ff46648f48a750156480c17f4a858bae14f4608856a94eb08d411985d9008e29d213bc08b010e02dc060827694e700fc77c82328acf175c539856683f73b940fd49a39256287c04889be86ff2a6c1bf89a295030bc48b24a7985e23822539d1210b71047e144811e94e32f0c0918aee94db12ec04e4a6b93ee27bc4fa860713e1298e4ef89e31a2627724a7cb43129e44a44604a5f8c5e09f48194a5b854e16e44644a518b5e4a124c9cb4305da264a523c9bb147e4a7c4934a4595f641944a34a19a0ca2f7231bc24714c62cca29dc63714aa29444eb89eb147228b452b853b04fa122c3128d2486970b241a54a0f83de44049434a018ba22e6a31cc29d03a21a1a31bc63915f618dc58546398c7218ec5f2496994ae26fc4b48a2c93b7381482684e31269273e6b38cfd026e30e24d2c9cf14550dee627837b16e1268e2ed8c2f1f562a6c1d481fd172a37fa4cac94509ca2ab24c5ce231c3a3f2c53c49698b9e38245f285df17d113362668bbc92c72adc1ae8d1e87a7410c7d84291852e2a7201ac29107a5003601a800c92af44f491284d691b3067446c48e1823a47ea45dc8e10e6613a42f088ba92074b6421648e18e6613a44d085e9133d237624884f1022633b246dcaeb09ce2b8246cc19312752346590898a8d731ae4468819d1329234646886b912c5234e1c4924a9167032410188b291973ff47f1818905c522f65a58909160e4cbc5f04897a132162a437c0a706fe45ca406d1f7019d1ef625788f08f5b38ec293841b09a91ac635888848f132bfc3c48c5f078e38b23c4c3cd077e318239cc437229a10d22d3cc230b4e35ea108cddd1b4a0844664473397a644ba392cac91502177c53547138c2a184c1b041f799a238dc2058e3081f307dc07c45a38b460c1c7668b148dd31ba42e885d315151c0695182348dd32a642ea8b968dcb2b3417e830115811b8659f886f154919f633e89568d7306540c98b688d63240c0cb88d08c4f152c08c45a7878235f22cecffd0f5a0b8a2c7c8fd119515fe55d82f3134515f655e82f31349159679084f31f2e00c22a9caa5155a297c31d87bc89ef47f426b44cd86de2f62249c6690cce3b8405a83eb086d11ee334816e88e731746c281371a39119655f843183a23912217ccb314e225421ecc4af1d1d0e062ce8a5685f3225c17c889c86f70f2c1e28dfc859f17142e18a48845700b41cf41b59b1a31b409b8d28813b41fc01081b50cee08ac8688021036a08ac1638113098602747e38d7f04ae3b1c01081b5045619dc16381130986044404e8d7f09fe3f1c12b8299021a413c0b781851f7a398429882cf20de3fec1a1c78324850b3e3288f4b17021334217409d858e3f1c6bf8257209e491c55f8e83005e480c7848ed1013a09d2115c021036a19dc16382cf09f635fc7e3811106f60d0c0ec822b170a05bc298843115d2053c44c43438222491c1a1437b804206d416382cf1afe413c08681110702491c14282c504560dec86e85b68703008408881b5059e0b1c7e38d7f04ae13ec1a1822b02de0614987437b8cee19446bf84fb02de19b430f822d170a133c2984343858e3f1c6bf8e8323c63fdc7689040859f46ac01041b5a28e00820bfc56902f7150429f8e44827f113c2424021a0fe0082057cadb113900860108a0a815328044d68a0f123213ac17991fa80430b3c39984af0e6606d416384c902fe0e040bd80af003a0084015918909ba04fc00e802b231202a4293841b1d610c9e2f089ba8153176c19380a882ff05ec0da82c7015e0074010802b231204fc160817f005e) (ReplayFast.packedGroup 6 0x1db40e485052306442445641c9914a4af455141c78c5202a431086470f2e1e7c3b681c70392084c74a89228427238c4b89183173d07268b88ba714d20d2a0e3caa7115224f48c18a9e8277046c09d87ff015218a42a983ff05d612940568a628277046c3ff80a9136e154c17582f313ca02b4491411b813a12ec1d083ff0b4a02a42528efd0f2a1bec3cb87730c522a3c09d91ed023643542a8860d06de272444989df1442349c752413b89ce2dca08dc1c7039202a42528efd0f3e1aec3ca875d0f2e1d0c3b98629013a0eec5478553042e084c17c836506de1fb44e488931456404c22d84630bce288408d8d9d02764c8c35642f98c8a435c20a860b08b2426c28082f91f32272474b8a20894b3bf43cb86292586154c8f88e071f32246a1ffc9af0fb226c21d0c0a9136e0e8405483ff15d623b42528bbf25ce2cbc8f98d0d029e044417b8fdf1d3912964bd862b23f50ffe1d080a907fe129427388db23e6238c5cf861125ce122c59287910222053c2808fdf213512960e190511dfa1e5c3aa83a107fe02a48fd82eb094a399459c44a589f63a0c7ce913712f218540a790cb02de443477d43ff9dfa1e5c3aa80a90c5647ec179937287a70dbc2a841c38152191493381c301520f4c0898cdf151e3bf42a9879d06420ffc17989231242246c4928535042618049bc43ff9dfa1e7c3b689b90bd22aa4455894123062a821e9ca6d038702a4322926701523bf43cb830d0e66443c0e143a181522a3a1c3c0bd0b21025e06c8096825b011c096434b8baa47ea19bc0cd0d1d0bfe28883b51d610a3e1479330857b19041ff8205239e03342c8418b8316438a132c5e115da139c5714209871e16bc8ce414784860cac13240a98152410c058828102f64bac0a383e90139051e0548017050a02c4088904302f64bac32282810226051c10485af0c823da2104c0a90162005c7b3904302f64bac15e8280828f0444821817b021a13fc0538d230ace3c240b782531eca2a2488b412d8e0202ac05d8208816302a42ec80b116263f6c975861b028e04b419b84f305fe02a42ec80b116263f6c975861b028e04b419b84df048e3bf43cf876d0f2e1d5429e87331fde137c1a585e1146d0d2e5ed8a6711ee2f9c95e8ba0866f1b7c19b823b178e0b8a17fc0a9025a17648f942db8c8a0a8633d92a4825b02a4058864516260d2c67480a901623f6c1238b1325d614f40a385410c36176491e86130c3204b417b90c10a021d5c4b380fd204a1e12096c12d057d051e32280a901622c4c975861b0c2614f42a081470bb248cc023896705fe11f426241478bb248f41a5814705fe0b6c15f80fb022e011c8f48a750471051e7c28f131fc902c6054824706c602c404e82a714a20e2c96183a0816319141b180a9048e013c05882871d06051c150811712ce0e1c171853d05ee3bf43cb87552182140439984a509be45621d0cefd0f2e1d5425287328543410c52d82a1095645fa1c3c04f12ce482460840b18c8a02a402785d90162186c309853d07a6150452d80fb01fa005c91e82ff057e0b6e79492031eaa1bd2058c64501524a0c05885af05b6375c1c342db86963a3c3208a84816302a4941864507d216e2054c0a90226191412380b1185e0a1c741817b05b615a42b585d7099616bc04e91d91dfa1e5c3aa8b730d120e82265c0a9016230bc0bd82db0ad6175c2b486450226091c37080ad050e132c29d85638a02430417b91cc8a770fb484d44cb9d060a1c32291d91dfa1e5c3aa87330ac60e864bc82ad217d0b6e05880a9099602b4617810d05b616bc8418f371b9e051c1d090bb24b2185486542db8c8a02a405884cb06c60a1c0898247013a47648cb8489218e2dca058c0a90226091c29d853d05b63d9c32080b10ad6175c77e87970eaa2dcc344897881630d8c05482db050a14ec9238113048e02c424491968163431c43b80b085b714ec16d919d002e16bc04e42db8a7602a40898247002e027484183631dfa1e5c382875505b60b4229dc645099602a408982470a76491c3a984ff0bae159c918817a8ea71ccc3448a910e4a47ea344c4e70b4b286c2f08a1c8a7702a4322905102f6159c265856b0cce169429d80168b4b18a412380a9053a191c3cb87550e0a044c16886450c8625e42b1c4e70385132e2b1838b06c602a408982471dfa1e5c3aa84ca8ac702a40898b1c89971ccc16dc4a50946139c2458a1285a327244d889df05a228a2058d0c713e226c45688a2b236e1a22054c0a90a7a158c320878f05b619143c784c681531e3c2b19247050a191412386210152132c8cc8bc122f2259c0238efd0f2e02c42d287530ec1169696185a50bae4bba058c5c1152213cc9778f0c8153158c92386450f1e091c058859f0f6a191477e87970eaa18a496180a90c9219f48aa89548f6b17048a140b18f1e19142dc80b11782132e3c78563248e091c28386211dfa1e5c26588bb0ec11e3e2b182850f1e190429e91068f1f375c2b19247048e20743a891fb0ea725742f48c768ea32bd42f48c688dc316e42b445638ac60a1c74186e1028e02748cc875122f2259c8d380470ea6175c4a484f31ee610da3a9c563050e051c3709199048e02748bc8967234e2a44961875323f51d6e2f085e312162fc43da899c8ea7381c7328a350bd228ca3a8d19917811b862b18e83050e))))) (q (q (q (ReplayFast.packedGroup 6 0x85c4b94155802e091c0aa862f013a174408d81c521aa191c30685370f2e1dcc2a8836f04ce1dd415184bb0f2a1bec317897d05da2ccc14391f3044e0b8417b859b05490a8e04e84bb14ee25f2133c4bb26ed055604e811b038a17443148efd21aa1e5c29b87730aa212ec1b78aec8237046c01080a902aa198c1338c2f0c52005c12386470f2e1d5417a82f113324dcc2f4810f022a0a8c4cb42f5848e18a432387970eaa005c6178b6d12a617a4087811516d60a8e9169116823702a40aa93830546055405493830152055408d8af320990a8e08e811b23f505560aa82f500420ce417882fe82ab008415182f502aa0c4c0878285022a0d94617849b05e2198c08e86291dfa0e841dd84bb07a2178480d85e906e2262417c8311131d0f4631489871322220463843a185460bd408e8efd02aa0bc43cb8773124e178483b896a86270bd41d0815580420a8c08e82f507a22334142815509360d9418983bb185e045408786630c523bf42f0901b06e217a45af82f906222d8a1e8c313097605521b2c2f5004225342f08e5282ab0bd4151811d004205541b243a185e20a8c08e8021074205560aa85e113950e863ec897c825b04b45ac415586de0554304901a86cb1f645ab43138546047401089fb235a0dac4f642f98f2a39743cb877f0a0a3bdc8b6904b05ee3fe47cf42f585f20bd408a810f185e046c1518285023a0c4c8fd433996a20cd62f08b5285ff0bfc4b943138ea20c46320939285eb0bd448d82a305ea008408e89ef13ba1e340c9889085f30a8c08d82f885ff17844ba42f9823a4b0c8fd42f585ea337c18842f585460bfc17c828509d6174417a84bb06d6246217fc2ff05450c4617c82a285ff4b0c17cc5d111c10bd6840811d235a04744ce8efd0c821e5c2a6910685bb13ac3ba42cd8b422872151c021002d0a3e43a84e709d224d20e1c1c31bad0a062a2828e84cb076414041bb872606ea125cc2f251d085e27491de84270ba495841c389fa3c620d5c0e30a4905f627e8ea882cb0ca447e415589ce391a0a8c0e319cd04ee4f385e113d1033e82784fb24462032010c247027600840674139822609fa010c151022602a477e87970ee6491c010907b0bc243ec09c929d15ca2cac9738ba282732cd45778a71060e297a010c1510226055c0548efd0f2a1bec3cb8705248e18a4010820b027218dc0aa866304ca49cc778830704fa397c52f824b02fa03dc15181af0d85055651a8e65145105460e1802082732f547cc8bb8819f02a409d90fd248e04e40678151021e05542f080a921fa04e41d18a5d23f5055677e87970efe18845d591fb092213c44c9815507ea0b747cf81650a0a26249248b3c82cb4304166894e82a343f410985e112da18a431b92fb1621033e01082870276085c08a8c2f021e04e40d5816505ea43742b785e1248e167404e83bb092213c40a882331f560c4c0558311017a1fec17f83450762033a0a8c4af09e212442b782870b3a30bc1dd81ff03fa1a1c1a283b106c20ff406792190a21033e77e879f0eda135c0a880cf01a20be451f8505174223dc95e898685f33bf43cb874305f20e8c3cf876d21820cd4884851d12e60654472433584a22bf447f8bdb0616048c6478d2c85eb008409c82170c8a02a492385b50c860a1c04e80a9220e12bc17a85011d62453c8ad835f03fe455c53983f285eb3bf43cf876d0eb506ae7418339066a3eac11184ad0cd9059601082870276085c08a8c2f021e491c09c8efd0f2e1dcc05490fd0efe1e7c3b6834b0bd20d9486e907b06c642f45d591fb15f2167416586c7013a082c194849109e2441c1d082331f560c4c1738a73011e02ac17b813d017a03443fd90c105fe13542f685eb06ae0fd493f8f9f035607e43768ee305ea1aac0bb8164874330bc0f981ff1f3e1a1c1fa83b10e250d965f18b0917e62434561899e86972fd44d0890f23062f9a10bc139042e178413f42f990c63e94426427f947e286c3038a288273027413f802102723a0c19a8fab044647ca09cc09d027209fe25d827e85bb2c344878b4f25ce2f9a13fc0a921fa084c77e87970c5217849bb8b1126a618da109cefd0f2e1dcc310936f042609fc3f08b4f253a2cd213fc9a1253a25fa09cc09d09760a1c92380210b3a19e405490fd1dfa1e7c35d87970eaa18a417c827f0bc24ddc8fd91f304524ddc53381391f321d8a09cc8ef15da166c09c815f02b60d0416e8c7884ff3bf413f879685f308cc5e382e684ff4dbc4d242178c5228ac7cc8a1c842725d49248b2a8277091c92380a9142e04ec77e879f0eda02a41098a49221217842828bdc84272fac0e4c5e117d9071e936899a8277027425d8021015204ec0e183d10bc22c0c4828b4725ce2f720e1c2870ac639aa0c8c5e1133504ee0548efd0f2e1d5409d862b0bc24e1c5e6413b979628644cc411b815243f2010d247048e070c08d809d0276044c0e386290c423bf43cb80210ba6072494f891b1dfa1e5c31085d3253e1e543ae83bb0ade138c8fd8871215e247c3e68d9d0336048c282885703221e4425c825126c9072650a827f1241008677e879f0eda41443228113004226d40e488a1126a460c54641c99dfa1e7c3b687950eba0b2c04e83bb0ade0ca42e884e313b6495c0e48873125a24e434281230a0a1cd425a84b9091a0eaa0e4cefd0f3e) (q (ReplayFast.packedGroup 6 0x30630c91370182424a085c58920a244da033d051052e027416480070c7a196c32c829314ca1ef460384c300ce0c3479685270a5a39643d6863d180e3cb472c810b09a90c766c483c718490c36603907f0ebe0ecc22b84ef0a610a4e14d8591233906061398f6501e20602033c4c3013a019c11584a480cf25945be809d16ee019c46288d711aa29e443c4291819a3cba003d051000d07be4da89b3134e26ac7b089a882170d748ab4067923227143d189ec800f042c1488007013a0b2414b81130ca64c12003c10b05220a6c04e82c90b6e044c83f92430986478c14b8f45000e08ac3298acf0ebe019c0f880bb030303341ed40678b6e1d7c2ca8067063e1e244588ac70b462b140da83a711be340a033cb910416055c7f1816b19aa06d40334007a486165483f81130b6e027416482971e8a194c2618acf23c6001c12c933b03de0a4c3c488b10dca2b141b681b4800f165408984c320fe16dc3af852716b6060439b809d04e6001c66a8a07074210ac186831f0f120e94458430d80460c32085c2910f7a042a115c6751cc1080e00d822a82170a6c085414785c2095c948410b88a20a442618513013a0b2432986590b6e0a5c7a2907f180e466456781ef24861d7c293852d1c76080c1058e6122be2e448ab810b09b20ce4119859519aa0c745ad8d8d036a380c3c48181028d0ce693a8f6504ae0b82101c4c3159e16dc3af8e3b0b82149c22c809d04e616545ad8181000e3354503842b0a8e0ce430f820d091216641d0859b0406096c1d287888b3721c42748892874b273c2cd83a487430e844fb459b99ca0cac09b8c508b3329fc7dd87328acf188c3128a24874b35dc6c88d6d074a3262003c2731b1a06d48ae8c6d1c0637440038566894b24cc54389191406129450245958b3216545274451813a0b2425e86530cb20a442db829720fe12b4567866d24861d7c228847e8a7f27340918a2e852314fc04e82c90b36196432990d102f60a422cdc53f013a0b2432c8591895e0f641cc84c28af702e47bf45698bc228d229fc29b20fe0a5c04e82c90cb6194c2b6856924e22b3c33586190a7e312c9a8915709a9159e443888d2272226a2b1c9c3024627ca2a9ccef1251153665f8c0d078232f22a0cdbd088e370a11bcfb71e2a08da292c5ad0cb914764db82611491146e6ba8d930bee35da27bc89b110e098444644e183b23d9a26fc2850c7e0d2c087837f1ecd132e81b91ff05c112e67c3803103b60e5a162c5b3058912962748e08891b295c2f08a5488c718fc33a865c886b0fec21a445b9c9e173c2e189ba886b125c6ff84f31eda135217ac64105e9105649582ed13d50ffe44e8a431256460c51c43d18c4624ba1d4ca4309ca24aa1c6c1d119190d2e142838d069607447b343a193e20db44f6438d850a0dc41b2437fa4021a2c81682b9019204ba1b8c2851ece04440868f4324010d968cc834b869647fc97c920086970ae415b92ed1e8d0ce644589ac862700ac00d802d0636130a188caad115e06544a242f9862e0cfa0c5c10303160be2024c04925b10c2673f900f08690be627882f885ff13f44818c4085f3124427b42f5a12203ec900422d8bb608b408d42b18c820a146408adf0202424415c85810af60ac2168c0a5071a45ca13fc1e92401006600c8029073e48c2045c08b0ded028e27f80a3223d09e600b8139848e09e4010813904fe19e48f9822d24c909fe0a8811304f200840e28efd0f2e1dcc85e827e827309e40a885491776054413c8549151e00840e291190a6e04e213cc64502a209e415191b284f3054404e82790cf211dc84d850121820544699813b82760c1c166c9d50bc2274a13cc151022605440568efd0f2e1c14166827914de13849ac42cd82a202b477e87970e0a0b443cb8327054a47b482a42a589c2085e2f08a3e82a3005c123815082ab0fd47e0415182a218a410b82a520360d8c1338151042e18a4152901b02aa3bf43cb8773217a00f40e2877f0bb60d8c27e9231093602741dd84011e42111463781f3053a1b7c11a415582a2085c152862920360d8c2ed85e102aa099c77e87970b8a188c8f98bc9249227a20aac155054b085c0a8809d054a0bd41c48267985e02742ed82cd04cd0bd6617809d0bb613cc1669357270a0e341bf82f721821404169d1c7022d0b366178287013a11c423c8f5307524a62152c151042e249c15182a51dfa1e7c3b68795059a0b4c5a088bf23062cea169c2ed05a50b363f28efd0f2e279c9a98a52854b0a8c77e8afd0f3e1db445a918315ed0a8e33c8e6084cf4d5c9c2421784ce085c77642679376085e04e82170a922abc77e87970c460bcc94f926904ce178451584bb1481099e77e87970a922abc3118a47042e1524557809d09763bf43cb82f324d228a210bc92702ab178449441518a92085c16680170236071413386610a6a198c2a4809d0776085c0aa86291dfa399c3cb879f0c1614dc3b9876d109a2ea457185511742215c28283090616146c28e81510965099e2a4811b038a055415182670ee90a8e2a490fc84cf046c0e2911b0745085e123811b038a05543148efd21aa1e7c305860d0a6e1db449382170696442495a8505032a23da10bcefd0f2a1d743148afd11fe2f6c97281230ce212d20aac155059a005c04e84bb02aa046c0e290fd0c52399c30585371732) (ReplayFast.packedGroup 6 0x370421e833101a202f41c2869d0e9e0d2a1c2c063066202e41634377993e08560748097848a36d2000cdc30002327c07380e91b6a025c61d80531ad203ac6e0843d066203443a4800380061b7498e820f820634e2001c0530e9a1d2434b8ce3000601a204bc33101d602cc6e040019ad201fc0758dc11b8610f419880bb06ee338c0298001187603b46da83851b7e025c1058215041e36547d48db2870b014c9688c3a86ef0cc40758dc101a202f43a4834b88ce102c1a54341852636fa198c0eb1b8202f41a083311b8a0f241a54331868202f4198834b9f2636ea198c34b1b8603ac6e0843f01a20f2c61d80ed01ce36d464f8d690bee102c198851708d50d2e0758dc1087e0d041dd80d1017a02e48858e7f1b7636fc1d983cb010a100c0168c3b01da039c0978d691b6a327c67f8331048a01540b9869e86830eec0758dc10ab236f41de80451b750cc680f8e891b290a4e0ac84d11a71099605c82a481df3dac98e40eb84ca0a4c6dd80f11b6a09140778c3b00a603ac64f803300fe35a406880b9089605dc84a86971f1a37141f6830f20e23aec07780bd01723d3498e430f98760b1e15290868527497c6de844901e236d412280ef187603ac64f803300fe034405c82931d760a967a3931c852735a40bb82659b86149c3fd42598f164874345424185ee475210cc14f1d6508461638e73013907de2ed91d0837343b4152910321d905ee72880b082cb18fc161834a823f0cc49a340c382ca163a046d2af02f63acc07e8089014e030c69182531d66047c046814f15164b3208fceb301fa02240dc83970c9a047a0dcceb301fa022405380c282f73acc07e8089014e3c24061d32700810236132808d023e16cc04e408d811a02dc061904f20a644141c58484823f029c2ec81d9021a09948f48f0902f615ac088838b070a02742dc80310522047c0dc8bf715ad07c62e78f57236a08620f7c1d9244d07ae1878ff50582491c5c6833a83b70b0c31f809d1ce612fc1a541d3850e4a420a3c287028d06562f9846882ff3ec4954414b82b2331a094c5d71f623c8c0a541218c7a149208ccd83262103160ec80a880b70b0c00340578c822f5c1468f68808714744fb404183b6074c0184039813a0b22007c00f07e241fa007c00f00820b0401c800f008202d471b811d20a23b04717804313fe0a6c0c98da91256152c0bf8a4a8073010400782c1008600e47608459001e015c01f81f700b600e409080c50bee27f2062c03f08b23b040628039033a04642fb8a40824317dc50e411989f246fc298405b84be00fc50f80c5068227fc0ce8a431cc234d202bc5ff023a295a01cc03f016a3b0483f83bb07e20f8c01c8f4100b637e465a8df31bf637d46db80e3087615d414987b1032a481c3974039a0fe00e477c8d9e807302d401c8ef91bf100e61f183f107763b0402080b5001e00fc0908ef9196a37cc6fa80390a96102c1a3811906ee15bc2ba87291b6e1a8c157903700ae3df2090cef91bf5031633392f4801f0104021803f0592027477c83410cce19a414d8ed901de003c6cf8df9196a3b041f884370ada37cc6fd80210a96102c5d9400f8082010c14d82c9013a04840898ed901de034477c83410cce00fc11d877b0cd20eec76083f107c610dc01089bf00ae096409480c519a2332c6678c850482003a094c2151b5636a46d38da51b2e17fc2ba84cd023104860208ed901de034402182c91df20d04333803f053608ec3bd8679013a0eec76083f107c6124c08d831100ae09640628121134632d2090c241024233446658ccf190a003e2ba843b02e6003a090c11b134503166cb8ca1042a36da02bcf011baa0482020c03f1976035405a8e0f007e32ec7608e0b081641fc02083bb07e20f8c73d8e131c1a02ec076843b068e37ac2ff81290e9a1cc439483ab21b615bc937902d1b45010e0628ed901de383c01f804301da482c65d8da31d82382c7be840b0d461ca483f83f107c6384c706834721b5010e062803f1e82010c02d80771cf60eec07781eb09821fec7078deb197636e470885ff00fe015a0f5c0c51d12384a062c1f1018a01dc2d8805b07c6162a02bc057048206aa062c2c30ef607c406285931d8202d432c90510c7a15bc01f930320fe010476c8ef907c612fc05d901503d616342a290dd01fa444496a8233024208441a081ee83d74c0c2b7803f04b207ac1198121233234341d281ef04233c041088de31bbe189c65440c58cb607c42b7803f19a236ac77c8dfb042a031471a83e321b1031601f8cd1016a3b0471b80c51c6107c632d80b51d820b0c3bd930320fe0eec1f1829b1db23be405d81f10ff60efc1d38d9f1b6e37cc3c38df4874f0f6c68083a70a7d0f6e2fa8573149d0efe6e58dab1c621e1c71a43a79b92145c6e343a58cee0d02090cda91b36369c64d8cf71b4a3664780812082cb21040b2819516c50cc64b0819506622d9a1d0c5ad25050ce6553819714f908160568204863b021c0468432861b04743ba4297863a0efc1e68c26846349dc11883e68527102c29587b0846b0f1c2d44129877a4c4a009c6b50e5a12c422380130251042e01b80690ede036c6b540c1936627cc1308a3680cf2d6411a80e91ea9001e04e82c9000e0a5c033865b0cb2044c261863d02160304149850322610a4e31e810b018244c4984845720f1))) (q (q (ReplayFast.packedGroup 6 0x41de83cb1b7a01d461d4003895e36ec05b8dc10936012c01a83bb000636f41a380e701d630ec01b80b90edd03ae0008ed881cf12bc6dd80010816327c02380ab1ad2055c0b58d3901ce39ec61d40e782e2038c025876f0d261a6435e86d701a3068428b8dc31ed603ca001c4bf077612bc6dd849b00960f8c1f08c3b1b8a00dc3b786950e4e0344201800281a3012c474837d0b42239a01ac0b7006a370205cc6b70d2900d60258034816f02dc25484ad01723ac205bc0b70177000422684828173165c7b640b78802126c2578dbb016a30ec0008d6901b602dc05c813f20e102e606d80b7006e012c03486950e4e38fc1ba8dbd068a3cb205bc03700960eec1ee80691b7a1a543938e3e809735a4000804b01673b6461d406f800239ea035c40b0e55012e031931d01f603bc6e1804b00d604c409782f501963afc1dc83b71b7636fc1ee91d31b8101ae025806301de370c98e854100de02cc0358adf095e36ec8388037031236e469c808102ee036c02990ff053a02dc7738f272042327c105824902b23caa05bc037010205dc06d92c11b6901ae0c480c90a82370c0bb80fb01b6014c14e811300d604c4262863f056d01ae0ab8db91a72020428984fb1f8e05bc7838db5065601aa059c063054901be03181032639012e031931d050a3d12002c05302ee10f465586970dcd0006002804b1a72000464f800d82b235a2000c00d0002187402584d709e619ac002815725160a6414382890259012e000800502ae15ea002cd69000a327c0758dc1001a370c21e80010662034405c851702ee01bc6dc804b19fe025c6dd80b30a161d9436c81a11d824c72059c00d1b8602f42588f931b79025e20591c51e6101be00686711b8500160758dc1001a370c21e800101a202e407380e9187636d46b48053000a012c6dc832b0486079436886dd041d012e0829026800b03ac6e0800d1b8635a428b80e701a233fc98e930d0daa1a5c002400d80020cc40758dc11ad2012c0068dbb012e30ec132810b006e1a4c34a86bd0d4201bc69c80b31e623ba407b8c9e816702cc64f8047000200346dd809704ca06ac19880eb1876042c34987231b8202dc7678dbf06ae3ffa037c00d1b760cc4075809704ca30ec08586930e463704268806e816700346dd833101d6025c1328c3b02161a4c3918d691b820a4c0374097816635a400080b901ce327c04b80ec816700346dd833101d637040ab80b3017634e40ab800d1b7600046b4804b066203ac6e08c3b04ca042c01b8f5b0d263ba464f86bd01ef03a46da832b1b7204ac079c14101ee33fa05dc157001a36ec0008d690096186c30b861d066203ac6e080d1017603cc61d826500a6042c7ad8697193e03a404d8db5040213446d98dbf087232aa079c15701db00346dd833101d63704059c0ed01ce36d464f840b1e621a9c3a78f38801b00347608c3a812f05647bf8d38809705d40b98db9025633fa006cd69016633fc0b9806300a600040758dc101a2442c6de843b012e03a46da800d0d2e32ac6d981bf01e602140408dbf1a72042402540f38002018c6b4910b1b7a025c0748db500a602cc67f817301d6370421d80d1001a1a5c6558db301e60acc6dc400d80c600040758dc105320032079c0631ad2442c6de809701d236d40758dc1087602cc67f817304ca014c1958d310da20b1c0d240b3800202e4082828500b901be7678dbe800b30ec19886e6800300040598dbd00de327c0798dbb01d63704205800481e73b0407940059ad203ac6e0843b066203443fd851308ce1d2c35f873d0d42057c22080051b7e13441498f6b1a7233740a040f380de02cc6de80011ad2025e64f8c3b006603ac6e0843b0662034404b80f301de1a8c36086d50e7e1d3412f90870d26050c23392ad080a058669c84d11b7d050e03f80eb1b8210ec02c80d1180214640af8405081a36fc2688d3902b205c40cf81430d520bec738415f81a202542208340824f421c34a87270d261cb4019843b08163d6c7be8f4f08d238fc0af81610b9e3822037c0010662039c0748c3b1b6a03bc03780eb1b8200040598dbd1ad203a46da843b0662034405e869b0d3a1a0c3a7821508da144c0938f751b7108560748db501d617dc6e041ab81d236d40738c3b01d637046de833101a200dc034869d0d2e1d3c2fb80eb1b8235a40748db50876016419880d1249e36fc2688d39010205c46d040b38002140419880eb1b8202f48858dbb016637140d58c9f01ce03a461d8db51ad23e342ff869b0f6e1a0c3be8dbf024e0ee42b785aa835702f400080b31b8a442c6dd833101d63704068840b035636d40768c3b042a065621f8194858f144c3fd4215812e1d320d5c00101d6370404780bd01663714198825f0bfe4b2450640b387c22ec47fd400181d637046e180010a2e35a2008c3e106ae0eca001d14f1b7d00066e180011b7a000c0088c9e812f018c19880b90d2e0b1a008c0971b6a03b46b48059066203ac6e080b30bce00443a685ef066202e439883ad1e8e33fa059cd6900fe03ac6e083310172338c349830e812f01fc02c80eb1b820cc412285f7035635a2001c0011b7a000c6e1400d987600346ca400381d236d40758dc1066202cc6b480e7187601640758dc1087a0cc40688749042a000a000c00106ee370c000834b187603b404b434b81d6) (ReplayFast.packedGroup 6 0xd400a873e806b0fdc6df40158d2e3d72008c00d1b82004c22780011db230ec00a83cd0022371200ac0090096223a006c0090026000476c8c3b001a10e405c40098002002476c8c3b000a327c01980d30026012c1dd83dd07c20f5c0348dc11b8a36ec34e80ef0e9e0652002c001000600248c080ab0bb6001471d8dc0800b000c0008009015613e48c0801308b2001425d84af0e2100160018001001202ac27c91811db230ec0028dbb001a10f46e185291ce900160028009008e004c1a783d700e23f0c073839c800b000c0008009015646042ed80131db230ec0258ee7044a014c6da8db31c76370c9408dc1087a35a400680051b760f3c25780511b89004e00080031db230ec2898dbd002a004c6e085590876037c0068dbb095e00dc2008467006a1d32029c5230a5210a201bc00d1b76037c00480030a26012c0008f91246e327c1a890871b7e1a7420292ce8027004c6dd8009095e013c00185270a5a0b4a009c0031ad2149c6e1817700023b6461d80db0a8200546de80590a26012c1e0803700d21a4c34c869700261b5c67f81a51e921f146dc83031dbd00566de800100063b6461d804b002a37041f2852707da35a46dd85411b8a036c2b88f88802b000c1dd80011db230ec289843b01be00346dd83e91b8a00d43a685f308d9003600480030a26012c077876f1e4a1dda004c0030a26012c0ab8009193e011c0b58d691a7205c40068dbb002a370407181a10daa1a5c3b7806f187500560068dbb0012327c6b4816b1a7205c400181570a26012c00080b5187600dc06d81a10daa1a5c03483bb20e2113c240842b1c7500360048c9f1ad205ac69c8171008e055c0018001001a109c03a801500e630ea00ac5130096036c0d086d50dae1a5c00a8d95259636d43d78e3a802b1e9c21392c7044a08c46da8db30a8249ea006c009193e35a40b58d3902e2055c00185130096370407181a10daa1a5c0068ec118761564373400d8002003403d8c3a801b002464f8d6902d634e40b880030a26012c0ab8dc101c6068436a86970dce018c1a78009193e35a40b58d3902e2000c289804b02ae370407181a10dae0eec00a83cf1b8a12bc294923700a23acc02940098006055c28980091b76003461d8d6900da34e404480911b8202541dd8559069e2634679409581a6012c84380b70d32370c36b8d10812335a40068c3b01a600246dd800302ae144c0258001095e0f942938e3b1b8610940bb8075073606846de85490aba1b546e282470e7615c411a407587aa408a036c08f000613ec89d4015a0f2442c2ac400d80123b046dd4009801203546b4400982ae000c2898001001a33fc00480b500ea01e46e08dbd077610ec04b400980760d8c0ab85130096000461d8f5b1b8235a4004930c801b00ec1b1800302ae144c025800101f63c6c6e18f3d18763d6c6e08d6902ee0684004c6d50da61a5c350908704d602548388dc50802113c3cd4003809603ac1dd800901a236ec036800302ae0034200841d193e00ec00a80b51875005684380d31eb1003600480bb00d9000e03680090002000c20e80aa80070004059800301d60fb40044003993e000c07e8d3901d60eec02590870d2a1a8406980d11b7600ec004806d089a00042418401001a0252001cdc5193e03ac1dd804b210e1a5436d80d301a236ec01d8003022e01346ca88710a96073c0e68091002a42a2036c00901d60fb46df800901d60f746de80d11b7602d461d80371b8a0eec03686930e5a15c41a6406d9876012c03640d180120f9407540b781c6012c84386950d321a8436b9011255a058201acc3b00961ea2004cdc1000202cc0048dbb1ad2038c07583bb00961dbc34e874f01a203bc01a8dc30a2e13b201ac035016d03be0008401081602ac64f40358006301c0258dbb0ede1a4c39680eb098a00d47a788f510f636f47398f62806b000c0b9804b1b761dbc34e874f0d321b5c07180eb077606e400080ef01e6327c8c080ab006a3f6c20088eb034a23ec23782f10b963822079c04b0ede1a743a786950d42038c1dd812702b236f469c8457030e144201ac1970006411c603804b1b761dbc34d868301c603ac0dc8001008e460405589671ffe082c7ed84011a720a7475a803502b63b9c6d98e091b6a17f411f826881df012c3b786930d7a000c7ad8c9f008e045c4b380f5028234e2068c04b001236ec3b786990dae1a4c35e8d6901c6055c7ad8c9f02d634e40b880d0801335a402580ef001233fc07d8f1b1b86145c44a400981d60f5c6de83eb1876038c1dd804b001212c46e192d702e6055c0258ecb0dae49843818d39065203f40c3814f1d5a46344588db881df03ac1f5804f1ad2038c1dd80030002045c4b380f5020203ec69c8cdd01de3b2c0a08159193e3e4420f8f9481df30ec02592d681db16ec26e8dc481d7000c26140e7820203fc1a78e8500c101c6823804f01ce1e92029c6990d4a036c02980810802012c0008d9510fe4b2c64f8db5084e3f7413a8453047a01c2073c34f1ffe394414e40b79ed633fa001c0b71b82126c00084af1b76039c0018401016600d601a804b01be00dc3b786950d3a1c9c3a78e3f1b7a0f840ca8dc481cf02dc6e080eb0802039a075c0b71b8212bc6dd80350936012c0008079187600dc3b786950e4e38fc1ba8dbd069202e673f8dbe806b)) (q (ReplayFast.packedGroup 6 0x2c7405989fd1136044c515809113aa00e43cb877f0eaa1c1408e84fb146e122c05d8a1d08ee3fbc863865f06c6060c529804b137902ee2738fee816f02dc05cc9d5016627f4049c093113502de05c80b7137a13ec05989fd0586295c01c87970e0a1dfc05d865f14a6012e06889e90046012c52440d185de4d1417e81f524361404906813d205e136205dc11d016627f44de82ef08b647ea05cc0b313fa02dc4de82ef022628ac50e8a9109ce0b0c4708a56816f0b0c52b80c50586295c08e81131456292405b87d9143902de52482c314ae04743148fb90f2e1dcc3bf8a53059e0e42059c0b114ae02cc33c809d097628ac44d8a370916396c3ca875d016e0474160924705f23f1c94d8f4705ee11cc34885010a7502de314880113aa04e409192e7149212d44f480a90a0228247e240b39136025c058c4c10139025e52b8929012e28ac7dc87970ee602cc5248151023a294c16790bd16ea071492389fc812f295c49480b11492054408e80390f3e1db451b91831482025c4fe819305e21e344f484bb001902c652b8fb900d303144de80b103aa0774310892910021e640348a1d0bae0e4c34383fb05fd02ce49484e9018a091c9bc845b0c05025e52b8a371252066404e4093946e024451580b3222a1eec3cc8097033a290472d809281230ca414f8a37002e024452b40b38a02025c0c98929146e42cc4f482e91641025e51b8301012e2904282809fa14a183c8e5409786020ca414f8a370246025c05989e9013e140428786ff04f640e2059d1f91d5e4ce204fc097146e048c14f84ef00220ca48598a2b19d602441644097946e24a48b187190e361d543cc90651cb628ac049c4bd14ad024603689fd06020a7c24d812324f2290433a84ef002202bc527863d0982282c0038d1502420c7c524828706da4c1468b406d8422079a031c65d00af0b0c26080068073047477e40338c7e0b0c1b8401385620592006d147001a0454263400da0fe015c143809d245a00cc03180390536003446580171a6a35c46248d0b026e2272006d22d0066018c08b803905360a1c617809d222e16e460e806d005e468c2658981001a2bd44dc89f90026293a036c03300c6045c617922d222e30742dc829f00720a6c83f805705961a1c72881b30122490c96c878280730a1c617809d03ce21a48e14033a45a00cc741803903ce45fc8a980331d0600e49168057050e30bc3438a9b12ce46440f391970b7613745c3806d047619ac2ed924c80db00e4155896720fe01b402c811b143d016602c809f07f20c62036c401140e046c0da889c8067082c916907f00ae0a1c61782cb053607640e885bb09ba31746f880dd01663ad40fe8cc70066025c343803112ce2b7c07a8d551a3a05e40a28ecb0d4a01b404940978b7630bc0168c07012e4c040f68c1d001a3cca059c29b1be20a1c61782cb1f560b9c6ed80fd047e00c412c8001035e07e43758eeb03c602be2b781e681571a1c2634097850e027446585bb09ba347400b80ae812316ec26e8f431bb637c4663879301d9015e143809d256e09cc02b8e83043e076417381470b760244741804d185e074407e814f2602000c60e834280af0a6c04e8273185e0a1c78f82910072025c0748057207616ec17082a9055a0b9c11c80fd098e044c08a822d26d62ffa02bc039013a09cc1438c2f0446087c0ff80ab05c603f405985bb217216e45eb804f00ae04a408b40b3850e02ac1718039098e02741398291012230bc1438f1f012e03a4111821f03fe03f405980b70226068c343811b22a62ffa05bc0b709fa421205bc0b7003e228c60340b7970e1a02059c8c903de260425c40ab813a0a4461782871e3e00e404b8273043e088c15682a90156027414881e70b12162c2a183b281570a1c2dd90b90aaa16e41c3861e812f0c64425409185223c7c0788f651cde45d2034c2f300d101d62d6928480e73adc818823880df36446c683c1185500f601e84bf113900f6037807311f218b403a82470c8e1e5c3cf86c70eda00f445b8113110612a4256816703d6233a01ec06f11f218b4039803d120e091c323879f0eda1e643e487cb0c420eec08980a903b2220c456850521821394179806922da121c92b830b239100f603788f90c5a01ec32387970efe1dcc03a83bb093609e40488ff5121e07cc83d90bd007a07142229297012b100408d409180de23e4316807300f6191c3cf876d0976044c441811f09ca449a03dc11d04f101d6089806f118201cc44182ed00ea241c0a8811d2692381203ac06f1182220c176807309ca23e431682470c9202a40ec849480e701bc25d890080df12ec44a806f00e617842f188e52106242a039d23f00de17842f19045092223944858279226a01c68bf868680df1184271824722da178428288f680db35540a58d8480d313ac2ea870c80c700ac8cd40599f2a18749468c8680a7035406b8d768097175c04680ad2362005c146918f217d011e22c86e2806f4b4c2bb8ec90e6900d618f878b1d050056507800080270984177832904163a0c13981c5180607c2008cffd1f3646ec26b400da4820002004cacb1af100162f185e11499000e08b804d1d0500060018013000a00240008dbb009e12bc1a787a5246e13e42eb8308800300040018ed91876001464f804b001a37042938dc3002236fc22183490812) (ReplayFast.packedGroup 6 0x15dc66541358c7a448a017c09b0286081c0408205026a033401781c1224a1fd41dc815d1d86081c040815f0aee19c469d415f9d8602043388d5682bb34f42bb8d5e8287020c0408c9101363f841398d4b02be34fa090c08100fe020c41a89e310263f4438386f1012e219206ac2c31925026e04d84f501aa053c0b740d581aa026c759807d021a176c9578149046e048426983fb08ca193c4238e8124090486042807f199a19c433781430bc2048441d41438102020c41691eb106d048617e882e81ab026c824816502e5028606a87f4813705ac05384f502e6060c0b0883b10a6026c506845d02ce0bdc18082fd104a4274417409b82d605cc05384f50306058441d80810106050c0b58173014e13d40c181610136028403e8bcf10da04842f484970fea136c2d8815c82cf029c27a8183013602840408085010635846a58d5b04b605c45d78455031a439a0b0c4f50142029c0408085010605e40b3818702c235846a58d5b04b63edc4ab80cb235d05862308160830f029c0c3846105fa20a20c3c0810106352c11482212146353c2fa8d530cae358a0c1cfe1152648520b3c167106105e627a807d179e4934090849722de092a0b2c1650102020c0a781671076050e4178fd105fa050a0b9c8630bc221920b8c4e30102021403f808302ce20ec436882f0b8e3f4420887470e11059e040808500fe020c7da87410de617844168fd1106d059642981618bc221320aed14f1fc20d44895413781ea02040428083026e478c0ae822902c205ac6a441618cea4abc8a791e304523484040808302ca134492c8d47010602046a284c10102020c2478d4b077a05820b2c67520f21304247415d8cea4abc03f808302ba3244656914f15661344657810318fe12c443085e110bd058641f883c82bb19d49578d21010a01fc0ae84c1097a0e6c66a8cd282bf17dc034415d9046053c33a92af1a4242640a484d11f6e040c83c84bd089a453c03f83b506be452c3fa815b02ba31f403f84b10ce2332a0aec83310ba20ac424886110aa0dbc27382de82b7328c2bb8cd8826f03d408991e30b82130409b8a0b0fae1fa43f687e305de139c1b441598782282a09bc4c120fe478c33a8081010a48ec02d8137104610846a8413782d6040c09b841909a241e209bc08500fe325c6098cb7191604dc27b414b900e18d48f540f581ea02c440140f59006027425f87ef0fe603d43f641458bc61fd20a1c70b0f7e3bdc430414189ca138c3e7413f804a00b431c92fc827b29342f0804a82630ba44ef412b850e4c6a01bc13d0272047414f86290256174c10585490262491c04e82c125e60a140e2919503be0eec29a8e6705ea00040d38985131e182c29c8505006e12ca09ec13d0263044c098413d827a04ac48b812b0ba624841098914827b04c4095864525d2054401c87a10e42245c006803d1242082c2a98ab0826304c409c820b0a92491c16092f3038a46548728ff5050a04740dc85d30c5200e48fd8e670a6a1e5c175860b0eaa128417a8b30826309e4095813105de245c322827902620bbc33d82eb023a1524535933713b104c608e81b9025b174c8fd412b82ae05442e9812b05e604740e291fb02ae139492392bf13ea00e43d087211c7201a2095c15702a2047417985d30eea139477e87970ee642f451f4095812a071409581510ba20474096813105e60b72098c12b124202540e285d10a6a054408e84e30c0e0c3433e895d0c823c0a096c095038a04ac0a8811d0ba214d4096893b127e18a427186070c821924781867c825b05442e88095038a13ac1868d0505e200e43cf876d113e460c4ac412b88024c1c8b8812b127a29f419c8043080218841998719151e1d82095c5d5080245c49838e5482530c5496e406580ca282a02acd1d198e37c46c28e1d186a38ac02a8173048a437a093c2c91b0a04640a8887c80130c7c0044125854e16d2090c0311f424a3206dc0db01c2314208fca591415046635c86b082172a9409c8a9e82134bdc305849e820b158480b40ff884a11fa07bc22b15a503d61208fea806f093c01b40f381e621cc44f8197114d03ce46c815d126103c61cd8ed519aa4b12077c5e117f103b631187aa81d7074411d40e983b24c62073c5cb00d1037616184de80df0a5c0374093833a0462034c06913fa012c04989d480d301a40368a56809701a452b804b016f027416281da809727f451b804b148202dc494819705e20374197912d0e2d03760348a570c7e0b0c142880105ee0adc05c82fd13d102e614282e121fe3a0c0d9903702a6013498040b780d2295c31f82c3050a20047b38111021a48041bf81b1260101a6322806900721e5c3aa8a37009629048898a2b022602da034ca3713aa037405c81391492091c089862900d2191a06ec04b14824dd44fe40b99456012c5209335146d012e02580b8812f0bbc04b40d78a8a17ea06ac53d0741034e1dd898a81a32ad40dd40b38b9a180204bc5cf0435024631d81248097226c05989fd009624a404b8193012227a451b91f9097a1c644a18a2a816f025c44d4091851a012c31f82c3097a118c1588364809703443ac87150096295c05b80b313fa044c515889b012227542608a0b08c6164c5298f3520fa16b452440d18096295c0898a2b0982282c51b848b0cea128c748836d143a4344524404b8226)))) (q (q (ReplayFast.packedGroup 6 0x1441a78dcf00c101461a78c2f21f2003498c81b70d660142016c34f001a30bc14282c301d2119431c88f0805330bc0278030803f0a1403c8029005a007c1ac835b10d218fc60e84c680f301e4161800d00fa027419b83b280fb0ecc0658f4700f20b0c263806121f20a1415f84a90b0901e6796807d00f202f41d9407d80c2296487c82851d0a15e42c0810723ce3ddc84840759daa01664e88a33147a048c85285050c1e19ca029c22721c9011e82284a900b214041c784bb02260a9c27884d500a60fec1fe8357008e0a6c5ff90630b5e199c5aa81191a6a39da029c10f00a501660878053021e04547d88047071e12ec0c584f11daa044c1538549053601643fd9181038640ac03a8361075e17c203ac38f09761fec3d9835707e616bc5ff4059868a13c425d83bb093613546028e1b07f60d5c8c2928b1c42331401d83790e521a8c3a680591c52327421d80d908163cc4909846680b30fbc62d40539ca2011e1048bfe8083036c0298c98801701f40408041109a002c3cb8743008e01d442c400b80b2002a023c743008e01f40408041109a1744042807f0976210c1b5840f08be21b2023c07d01020104426800b008e091c431860710b23bf43cb86c71f46044c3e8404180fa002c02383290082005a040c07d0016011c1948017008221b400580470652005c040808300721e5c3828fd1105a01fc3778097102a026c10c87d08137002c0238329002e020401c879700fe1b1c17887c70326058a03ec00b008e0ca400b807d10ce00e43cb86ef02e2031440a407d8bc2002c0238329002e17a43fa807d10d602a401c87970e0a026c1468a09232d011e005804700b3192c314800a808f1f8c3cb877f008e016457c4075810a01fc2e8841280b31e5c0058059018a02a414381c503aa01d4432881b0016188443680ad1f1e1f4a03ac81b00161884041847d10a625bc99087d280b320bc005879700b21bbc03f8083018a491c0e2881b05d608742e4886c80b3002c0628705105e01d402c880680eb020404182eb05ae09f441240598102020c16c404180721e047d3400b81ea1f8c02c804100161f0c0c982f11006020403f8075102612f4407881109d2122c25086c902d101d6020800b0f8601647d186cf0ee2460c408400b80b2002c0c987c0801701641788803010201fc0058fa302d21fcc274807480171b3438f800b0fb6458c02c400b80b20bc40208803001603d403e808100fe020c31f806904c2025c13986f10e3a0cb417b82c3050a353415c82b701723e1203ac4bd0fd9016600587d10bc21f4a020c05910da010402c80f500ea026e0408083105e3f4441d407580b21c1c3b38fa70bd21fd4401807510d50166020800b00b2026c2f087d081370204041809b1f461b1437985e11fa220b204dc0f502c101662f080f50082200c005808101061f44416883710c63f4438387450982210c02c822b10990166042807f09d63eca020c041008f17843fc4041808e0104436805910a6200c04d800b010a020c3e9886505e213ac2778fcf214e21aa04dc67510c90166005814100b21f4c042808305e23e8c36586cf0ece057202cc5c710a5011e07a8164808303d43f1880309e6002c2ed8fd7008e126424b8491008206e42f0886310be141409b40478242011c40180f500fa020403f802b003600b414a815305ca48647f1805901a9011e0908501100613cc73a85db1fae03d403e80470372050c020809b153631940508144828713cc1fd8383163210d2023c00b010a020c09b87d310ca21b425b804105e2065c3678fcf0ee221ac023851e826f17843e8886305e2065c09b4121900613cc00585db1fae456426a83fb008204842f087d110c60bc40cb84e5026f3e8c36786cd0ee21c7c999851e824313cc40185db1fae456426a83fb02420102050c09b1f424e4a020c803001601f404280830fa6219443682f109ca3f3c43585e900820282090c4f31006176c7eb85e110c6141442f409b814a176c27984bf009a0e540be8738805f3f5408881ff190e464a005c80301ea04dc04d80ad005e0b0c0058081010a01fc660816b1aa100be005809b010a01fc041831f005e0484404881f06023784666882f04c237dc12982708243026c005802f063e0204042807f05fa35640b58ccc805f02044058827106a20841758ef10e161efc9a088328017026c040802f0a02002c090880b104e20841758ef11e1e4cfa090c00b005e140404d808100fe020c09087df1fa247ac38386350de2025c41241218102020c0a588088017002c01784d10c7e01f4040807f021a0b0c142931919260d747288eb4801700bc26880810106002c09082c31a810486413808101060c7c41083071a85002e01784d10fbe1404040808323d60bf431886350c66350c18f818d064609746a08d370556002c670402f810604840a1802f00fe05ac65741218136020404181211026202c4048fd10e0a1c649a687c28243048441785e11059048604d812102b6020404182eb05aa1c1438c87070ece1bc4385816702be05c603f808310da025c41b41678a2a0cbc0b2c83b02c3178441b415f810a020c2e4815d8b7e1814332415b828600bc0b5815f02b605720afc3011e39057641082fd103d056e03f80830586329a0a1c02f013601fc103913f09a6473c31e83b90fea05ac0ad86711942) (q (ReplayFast.packedGroup 6 0x12c2008151009201441dd80390f421c843ce8321023a27c46588e4d1c72094421f80e308ce05d43a487eb0059012602a854902a20a3456985d300721e5c93481510bc2178c09e864100721e84390828d12be012417b8cb080e3015424d815100721e5c961923880ab01c4392805500e221dc283827900721e5c08e910f01f213fc3aa8663022204342508489245e445a038c02314fd01562a4805100120204089807e808f17441e94043818a26e2020c09d09820a8c020802109190106020829b1afd010627d8f9d045e0274137826d02de413c0a480cf08ea133c84d402f89ea053c686824b1cd600bc28691db063100f625f800c807745d43fb402b89562e1a014d1090166112c122802a801312fc0898043210612ec01d8041007a011c02a82c90052002202ac0550c4610bc557807300fa0152023c279129601c201ec03b008e00f400b40478086420c0898041012e013487284bb0076011c1648029028e34d46b840478976010c841811300aa188c0208aaf0076011a04bc043210601045578113097600ec8e1803d00aa188c023c04700e601f61d4916b0ed20ffa039c10b062226548a88aac808f15fc2f0857c807b010c8418041155e12ec089803d0076091c13c8efd0f3e1e643b680710cc6011c0e34071848e18a4557864913820724702819080ab03bc5fd404780fa47ec8c18a68808312ec1c484fd0bb63c34133803b0086420c0208279267901060898043210600f401d804113d6275c20a8b208087010c1f6805507f641142da8113021e05ec023405589fa1ff42da404389760e2427e8043007e015404d83f280ab12ec24884fd08e210742f88eb0808712ec2488389208a00ec0898115021e190c0bf9267024e010c2ed82671f0601cc2b2404387120454822810f02fe044c01d84bb155e499c5ff86211dfa09e43cb89b714764a7c4914041947209e4518403b8712100402a847908ee01c404b82730156411424884bf016a00f41ee83ed050a044c08a810f031621a48c0802924fe499c5ff8d91193201046bb8d8d19e200ec02180c1048a112401b90c281570154055829b07120fb493840ab80aa0fb4068409780e2015423884790712045408792470582025c75083ed02fd025e0ef9195004e04a48c68f27067501c602a84770226045408784bf00e2491c0e881eb0ac901c633d870e80ab01542ed88d3007e0e24038809707e612fc092407180aa176c27e8389246212449ab8070813712441dc8eb108ae17c202ac055097612fc2489045050a375c0899247022a043c139802910d216d404d4055807a0e2425d84bf0922411402682850536043c0c58869015643942da926708e600fc7a0906900a902ae3718e5081430a14979924705823d0c848409b8a3601a204bc38909fa0f7441c40958bc62cd2048c5cb140101f609c86450c42260c085932b17bd00ae2719109256a01f40bb802a811f18fc32e400f801e35e2046ced5163e310a045c9371415018e31e867500c50216182818e800f00340034083850a0b0c25f8ad2810312ec028407f812a255203ec0e50336148203cc1a903c23dba03bc2e9256501860c990652112458a005c3010dfa1c643dc8e931d4a02441969115049e0384284800a80bf30bc1438e83163644dc0268053186d014604e800d002d006627c801908ee0c72027c1fb211d0076054801d001901268d490d28017002c76d4033801619fa016c00b0d5100ae0058ebc803f3d9c00ec53d20a2190494983b123c2394200dc10d0061004e086837e801b282c0f3809d002600ac0168e3b030214bc14d907f0586007c00d80330856106c1cc8e61003a003415e84dd01ae083402285430b7a205c05540458c82161a019c641002600ac0168e3b05360b0c00d8285001a00cc88384c6806702740c085450a8614f42ee85bb0116225c722915f046500b6009829b20fe0b0c00f801b0ebe02742dd90b90152176469a827306f500ae00982c3099100762cf85ba8027007c00d802d0b4e3d9c026801f003600b449b801d0a9a05b4015801323560122009cf67005a007c00d8937003a153401980a7002500ce026816d08fe00ae2978e3b0852402200ec02b003a00b40158013011e13ec0b781130206131c019822b01e100ae8d58013813a4afc00e801b003e00b40158463097a004a00ec02d003e006c49b8f671c76157c069846321e20072015c5bb09ba00aa016c0771ecd00ae70e8fbf1c45007e00f801b050a00ac320802d0a7a011416182af214215848cb83550152003454e84ab182202344028e45057a0a02022c53d0c820a148cb828506aa12ac6089051131900b601582850c820d54679402b805603747bc402b808a00ac00f8f7900360b0c231878301f62e72015c5b90ac24c62014c119004b03cc01b887c803f12bc0168285013a007c3209091057207a405f829d00be00a40128203020a156c2318312805307a4320828500be131c012c28517ae04fa00fc285003e0ae431f8f78803f0a147bc863f05761a2c98c401d823a0e0200dc01f003a00ac00d834f21f20a1402780c680370d3c01490f9050a0274012801b25b63f0c19b82bf0572160c161831b098d00ae00f80fb0055007600e801e80574b6c065812e803b00ac013801d069e12bc1cf8e511ece00b616184c680530d3c142802d00a200a407e917880a3) (ReplayFast.packedGroup 6 0x6e472a82f305d62484010c0ad13c5006e02884bb048e006a00ec0690002497200dc0690ad201a4000925d1daa02a400d829f024647cc27780110abe0a6c68e401b9dfa1e5c3aa847d000a272405d89c6800b01a400e800480332494841891a8003006424882790002174400c801b0a92191408e80390f2e1dcc0108051050a044c08d81c50a9e3fc429984bb0046400406185b51b09008e00c811300360a6c08d40218032044c00085d1023a00e43cb8773003600840e290bd0a9e14cc7f8811d03d6008c4ce87e11699008e14290008003008c2e585a10032006c000802502a2046c01c81c50f2e1dcc2a790bd0a6643dc4278641050a04541c6402582260062011c01b177201ec77e87970ee6006400d90bd038a044c08d401984f2006c08e854921fa00e43cb87730046009c00c802d0a9e071408d8001004a09dc0179216804b000400d811d0a9243f401c87970ee6008c0138019005a153c0e2811b004a1d540888277021a1284244802f222e2c9a016c025003614dc50d4027804600e43cc801b0a92188487e8019004a286c013870d05d20cd2013c11d00721e5c3b9907b06ce0dcc85e86290f2a006c24e81ad05060cd401c87a10e421e5472e90b123f23c442f0844b01c205dc12288510065009601c87970eaa1dcc08e81088033006c01180390f2e1dcc08e8019248e0714023800103a24bcc142811d0a9243f401c87970ee607142a785331772213c2f18bb50c823232011c02300362842011c023004a00046059297005d0096011801b012200e43cb8773023a0094013802d13e20ba404a8a26805b491c0e290bd1fe22f42013c001022200e43cb8773023a009c923810d038a074485e885b2601009e09889f0804b008c00081110036024401c87970efe1dcc08e862107a21d845118041179e28a483d90bd080e07147cf827703e61ccc14093008047006c04880390f2e1dcc08e86210236071485e802326ee1d82011c01b0236008c08e80390f2e1dcc0e290bd0cc60092011c11d0036024401c87970ee6046c0e2854f0a663fc400081d703a204f43208b928037006c02880090c8a0004603800910de131200dc279004e0144004800100721e5c3bf8773023a176c322801b0b8a14dc83d90bd06c607144ad9199005a2d64052803102022d9414280fb0bb6171429b895b001246645ac92470a920fd47cf81f30dea019c7af8255252a16d4011402d8c8a09e408e80390f2e1dcc85e81c5248e0004028877f20f60d8c15092470bb613e423b842d02aa00ea00dc279004e0144004800100721e5472e87970ee60474322801b233200b401b827903d60b6c000403789e60b440188a9b1a364562016c645000209e408e80390f2e1dcc0288027003600243d087210bb6188401b91f3129a00fc32f892724d200b201fc94d0f421c843cc87970a921c340768b6f269226849968b4e806f01440048ce8805b23bc599932d16ad006e1dd829f0bb61004105854902ae13fc053846502220b0401f84771cfa45cc1b1801b021a00c414d81a701d63c247458f1f244242640b784d3025e45fc2da802d0aa2273c9a4402d806e00b493181cb0131006e8bb801a807f0b040fb403799b631d49318f16805b334460b8ca5049a037c03c402780a2002400085db0112021c823847b1cd90096599897d26a62f52011c0090772131423b83f3007e45ca00cc0390f2e1dcc08e80228003006409c80390f2e1dcc08e80010047009485e4001804e008c00c813900721e5c3b9811d053e1524322924725e60b040e2919521ca4074000804f1bb616d432080a11e160c5c7a340278046006409c80390f2e1dcc08e8025217a2ae2012c1c5248d008e01b8019027200e43ca8e5d0a92014492392f300464bf40ef82f7062e0c5401384751f9a0b0484d84bb1901008e33c924705820cf48ca92fd056a3c9c992401984f200e43d087210f3a0c8400c80370a2601242008051077601ec76b802300aa01f476a80691c9a09842f385e504c6119c04287490fba00b200cc0550a92188402880190a2609e401c879707a226bc00481b900e100664d5802500e601ec02a8efd05fa1e84390832d00fe0064024407fa34a2aaa00cc05500e60bf403d8efd0f421c841968051001226c42a482450f1a0384860844b02ee14043ca87970ee618a4073847720f247ec33380a300324d5c0a68031034e0c9c55c907b093a0d9c1b98283103200ca039c0231351012613c808100721e84390879d06421e5c03d804913e2443c4f7404980f601a402883bb009226bc7268cb11c7210fc071846704a205d43a487e700590126011910f13622b446584025804a020402489170092008c488815100fa2452024c15100721e5c011804900e64b7c27489df00fb00e43d0872105fa32c4025407382a201cc27489b080e700e43cb80550a921884038caaf0ec1012601c8797004627c4274804914c24d4c5414049823a0154096402582a2047401180550a9200dc53d89e3004a1e32011c279023a152402a8023155e47ea011c023015a06e4038827900721e5c3b9811d02361de41d1402380460122038c00900a10126040815100721e5c02480730ba601c44f892c325bd01ce0a8811d00721e5c02a8549051e01cc88789350d1a2a32039c6e923f50126024815100721e5c3aa89111d3226c2024c51302a2))) (q (q (ReplayFast.packedGroup 5 0x184c954802d097a03da016c015013a4afa005c001002a027400540298002009c00a809d005e002e33a92be800b00040138029002e0a1c617809d001a0014016802f082e108c33a8e3d1fc63db407e86f900161352017c425084619b2013c00100b600ba010c00100b600a400b8021004e388a010c00100b6005c01080270002016c0148c568043000402d8029003a008470f402f805e0054014907f07b2022a017c001002a0a1c04e800d00b60a74026847f097a38ec8cc896705ce3f8c11388b2802b000476a907f050e003404e88cb0226055c014801700b611cc261851300c600540178c1918ae15d4519812313a100be00e8065005d00a60038001050e0a740268017013a00340958c2f005218f41db8fc324d602f4357811e80532b3c98480cb26fe4daa00bc001050e196c14e804d0ca200a4617809d001a41fc01b80310072187c7428b1b002e022c4b38e3b1c7a3f8a018c001006e16b432d8287053a194432a809d001a04ac6178113226e187c01d866d0062074c0668bf6806f000432d8287053a195401b8113108a00ee27d84c2806f00dc2db40398c3212a45fe403780020a1c32d829d009a194432a855f0aae19b430f84a717f900a62578104804f00a400e802718b100a60148c5c806704cc6214031809a014a017cd7d1e7e3462016c02d1b1e364c00e8c28805b00b40128027185500b661380211b2100ae2828301013d00a60128e2a804f0f0c5054025878a282a011c3cb141500861e78a0a803b0f1c505401b879a282a00cc0830019005e29e805e80230f741ef400b86a600aa004c3010e32002c197400580de282a000c48d003a031400e8001000a144c00b8009080202b403480510032177c4934009800a002400b80010a2602b499a891e801300040028513015a01441dd801d015207540008c2f002e18a4002851319be398c48e800909e20e3c53f8ed503d6247c008829b0d0e244c28281231dfe320c1a2876b1a2e038c035401788b60014314906b002e00741798051210602bc0214017802e0bc417987d5135e3ee43cf876d0f3a0c8400282471daa00a40344017800a139472a40018002005c0628113176e00260288009000a144c0898cdf048e03140de4001802e00044f281130002248c00280510012285c271862921fa4bea00bc0050002005c51293351461005e00b800513be4cd44f04017818a001400b82eb13624cd44d940178c52031400285130372091c22d8648800b006c00b80050039006e028800100d2006c51d80c5136a173c01180211242337c1798e54804301a400d8001147603144da85cf022606e472a82eb0041008e4da85cf0012) (ReplayFast.packedGroup 4 0x560008011001e0a1431f83650002003c006801f00310046000803d001d002e007804b0016085a007c001002a0044057800f0006002c76a801b006a0c94755818500b218f42d8865d0cd2135c30c8134803700041088058802b002c00a80af000601d200ac00100063b54108800b1e8a345429f8563033a35e2008c015000600447058001000641fc629800b00d2008492f847f01fe3834211801d262e384a008c015000641fc6298005013a002c0ac8023003638347078e13002238f4145805d01190086001907f18a6027470780251c1a3e4c148934a801f0004007825718660004007801501920c7c74182871fc6054c026814f097e045a00ac09d000a0c7a007c0c91daa000c00780328007000417b80030cee0cfa009c0b70001000e00082f7000618fc142800d056e0ae400981e90b6212fc047931915be013408690571c8a43741d8804480270004001828505ee18fc15c800101ba000400682850c7e007c2d984bf011e199c830801315bd000e58f800105ee43fc00280fd097e053c001400b800213040058021002a001458f400b8016008605880008017000400a800b063e1304002400b802a002a00bc4c10001005600084c10019002e0008ed51e8a130483f8c42800b41fc01080050002016c0138015002e0a1c014800b0cba)) (q (ReplayFast.packedGroup 3 0x44006813b1fd6006a001c00313c6003400382e9144606e44e687f1145e09f40308fef0eaa0022001c003000e00340058ac100562cb2005c00701262882001c19d2156001c0dc800d002a01a40058625033a278417480770bf2361a000c0010005002e00585a28037002c4f94019801627c200ac00b063d004e00589fa8023002c4fa40018cb60002003c001097e001c001400f8002015c001400d80020b0c001400b80da0002001c001001e0a140019319009a0434006863f06fe09fc00f85b11d4630c4218849710d1000e005800f009600440098003002a13842b3933d0b9600642f089fa80332a0448e8feb123d) (ReplayFast.packedGroup 1 0x8ed500d2000c0028017001a00240038019144627240158a208013085c2b48feb0bc20b3418080128007003c00380030032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24484 : (runProg 6 (evenMask 217) (s24484,get4 s24484 0) p24484).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h20 h28 h55 h63 h64 h74 h76 h80 h84 h90 h94 h107 h108 h109 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u45 := (R u109 Z2295 109)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s24484 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4180 u20 20) u84 84) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1070,(R (R Z5127 u20 20) u84 84),Z1070,Z1070⟩,⟨Z1924,(R Z6409 u28 28),Z1924,Z1924⟩,⟨(R Z2904 u64 64),Z7709,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4747 u76 76) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1251 57),(R Z5243 u117 117),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2079 u120 120),Z6906,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3323⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z4886 u76 76) u120 120),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u63 Z1560 63),Z5492,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2401,Z7218,Z2401,Z2401⟩,Z3579⟩,⟨⟨(R u7 Z723 7),Z5019,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1741,(R (R Z5676 u107 107) u117 117),Z1741,Z1741⟩,⟨Z2649,(R (R Z7448 u28 28) u80 80),Z2649,Z2649⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4319,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1105,(R (R (R Z5148 u20 20) u84 84) u107 107),Z1105,Z1105⟩,⟨Z1960,Z6771,Z1960,Z1960⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7751 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z290,(R Z4773 u76 76),Z290,Z290⟩,⟨Z1358,(R (R Z5281 u107 107) u117 117),Z1358,Z1358⟩,⟨(R (R Z2159 u10 10) u44 44),Z6962,(R (R Z2159 u10 10) u44 44),(R (R Z2159 u10 10) u44 44)⟩,Z3373⟩,⟨⟨Z500,(R (R Z4914 u20 20) u84 84),Z500,Z500⟩,⟨(R Z1602 u127 127),(R Z5528 u117 117),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R Z2480 u44 44) u64 64),Z7263,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3619⟩,⟨⟨Z780,(R (R Z5051 u117 117) u120 120),Z780,Z780⟩,⟨Z1764,(R (R Z5721 u107 107) u117 117),Z1764,Z1764⟩,⟨Z2677,Z7520,Z2677,Z2677⟩,Z3864⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4491,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u7 Z1135 7),(R (R (R Z5175 u20 20) u84 84) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),Z6813,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3059 121),Z7815,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4823 u76 76) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u90 Z1421 90),Z5421,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u108 Z2285 108),(R Z6995 u28 28),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3445⟩,⟨⟨(R Z621 u45 45),(R Z4933 u117 117),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5568 u117 117),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u121 Z2542 121),(R Z7333 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3671⟩,⟨⟨(R u65 Z856 65),(R (R Z5088 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1822,(R (R Z5757 u107 107) u117 117),Z1822,Z1822⟩,⟨Z2772,(R Z7592 u28 28),Z2772,Z2772⟩,(R (R (R Z3979 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4611 u107 107) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1197,Z5222,Z1197,Z1197⟩,⟨Z2044,Z6849,Z2044,Z2044⟩,(R u62 Z3192 62)⟩,⟨⟨(R u7 Z342 7),(R Z4852 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5458,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u62 Z2360 62),Z7176,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3500⟩,⟨⟨Z667,(R Z4988 u120 120),Z667,Z667⟩,⟨Z1706,Z5632,Z1706,Z1706⟩,⟨Z2602,Z7383,Z2602,Z2602⟩,Z3742⟩,⟨⟨(R Z938 u20 20),(R (R (R Z5106 u20 20) u84 84) u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u108 Z1852 108),(R Z5805 u107 107),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u63 (R u55 Z2827 55) 63),Z7654,(R u63 (R u55 Z2827 55) 63),(R u63 (R u55 Z2827 55) 63)⟩,(R (R Z4136 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4199,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1075 u117 117),(R (R Z5133 u20 20) u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1931,Z6719,Z1931,Z1931⟩,⟨(R u57 Z2940 57),Z7721,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4753 u20 20) u76 76) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5254 u117 117),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2083,Z6910,Z2083,Z2083⟩,Z3333⟩,⟨⟨(R u65 Z430 65),(R Z4892 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u63 Z1571 63),(R Z5500 u120 120),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u63 Z2418 63),Z7231,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3595⟩,⟨⟨(R u71 Z748 71),(R (R Z5026 u107 107) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1749,(R Z5695 u120 120),Z1749,Z1749⟩,⟨(R Z2661 u119 119),(R Z7461 u80 80),(R Z2661 u119 119),(R Z2661 u119 119)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4379,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1112,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1112,Z1112⟩,⟨Z1965,(R Z6788 u80 80),Z1965,Z1965⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7760 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z294,(R Z4778 u76 76),Z294,Z294⟩,⟨Z1372,(R Z5294 u117 117),Z1372,Z1372⟩,⟨(R u108 (R u74 Z2166 74) 108),Z6973,(R u108 (R u74 Z2166 74) 108),(R u108 (R u74 Z2166 74) 108)⟩,Z3382⟩,⟨⟨Z515,(R (R (R Z4918 u20 20) u84 84) u120 120),Z515,Z515⟩,⟨Z1606,(R Z5538 u117 117),Z1606,Z1606⟩,⟨(R u108 Z2486 108),Z7270,(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3635⟩,⟨⟨(R u1 Z814 1),(R (R Z5059 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,(R Z5734 u117 117),Z1787,Z1787⟩,⟨(R Z2690 u20 20),Z7534,(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4519 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1143 7),(R (R (R Z5180 u20 20) u84 84) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u55 (R u7 Z1996 7) 55),(R Z6829 u28 28),(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7834,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4832 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5428 u120 120),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u108 (R (R Z2293 u76 76) u107 107) 108),Z7001,(R u108 (R (R Z2293 u76 76) u107 107) 108),(R u108 (R (R Z2293 u76 76) u107 107) 108)⟩,Z3454⟩,⟨⟨(R u109 Z629 109),Z4966,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u1 Z1666 1),(R Z5574 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,Z7337,Z2560,Z2560⟩,Z3689⟩,⟨⟨Z883,(R (R Z5092 u20 20) u84 84),Z883,Z883⟩,⟨Z1830,(R Z5771 u120 120),Z1830,Z1830⟩,⟨(R u62 Z2781 62),Z7602,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z4037 u76 76) u120 120)⟩⟩,⟨⟨⟨Z163,(R Z4681 u120 120),Z163,Z163⟩,⟨Z1206,Z5229,Z1206,Z1206⟩,⟨Z2053,Z6858,Z2053,Z2053⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z363 71),(R Z4857 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u62 Z1504 62),Z5466,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u62 Z2367 62),(R Z7189 u80 80),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3519⟩,⟨⟨Z676,(R Z4998 u117 117),Z676,Z676⟩,⟨Z1723,Z5636,Z1723,Z1723⟩,⟨(R Z2610 u122 122),(R (R Z7413 u28 28) u80 80),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3759⟩,⟨⟨Z958,(R (R (R Z5112 u20 20) u84 84) u120 120),Z958,Z958⟩,⟨(R u108 Z1858 108),(R (R Z5812 u107 107) u117 117),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u63 (R u55 Z2836 55) 63),Z7671,(R u63 (R u55 Z2836 55) 63),(R u63 (R u55 Z2836 55) 63)⟩,(R (R Z4147 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4219 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1082,(R (R Z5138 u20 20) u84 84),Z1082,Z1082⟩,⟨Z1948,Z6724,Z1948,Z1948⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7738 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z267,(R (R (R Z4757 u20 20) u76 76) u84 84),Z267,Z267⟩,⟨(R u121 Z1277 121),(R Z5264 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6920,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,Z3341⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R (R Z4904 u20 20) u84 84),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨Z1581,Z5510,Z1581,Z1581⟩,⟨(R (R Z2452 u107 107) u127 127),Z7243,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3609⟩,⟨⟨Z765,(R Z5038 u117 117),Z765,Z765⟩,⟨Z1754,(R Z5705 u120 120),Z1754,Z1754⟩,⟨(R Z2665 u119 119),(R Z7472 u80 80),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4427,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1121,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1121,Z1121⟩,⟨Z1973,Z6795,Z1973,Z1973⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7774,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4799 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1378,(R Z5300 u120 120),Z1378,Z1378⟩,⟨Z2207,Z6980,Z2207,Z2207⟩,Z3388⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4924,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5546,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2504 u80 80),Z7285,(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3645⟩,⟨⟨(R u65 Z840 65),(R (R Z5063 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1794,(R Z5740 u120 120),Z1794,Z1794⟩,⟨Z2700,Z7547,Z2700,Z2700⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4541 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u55 (R u7 Z1149 7) 55),(R (R Z5185 u20 20) u84 84),(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,⟨(R u71 Z2012 71),Z6837,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u108 Z3105 108)⟩,⟨⟨Z334,(R Z4836 u76 76),Z334,Z334⟩,⟨(R Z1469 u61 61),Z5437,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u109 Z2336 109),Z7007,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3469⟩,⟨⟨(R u109 Z641 109),Z4977,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u65 Z1692 65),(R Z5604 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2586,(R Z7356 u28 28),Z2586,Z2586⟩,Z3706⟩,⟨⟨(R u90 Z895 90),(R (R Z5097 u20 20) u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1839 u44 44),(R Z5779 u117 117),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u62 Z2789 62),Z7610,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4733 u20 20) u76 76) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1229 u84 84),Z5233,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2057,Z6867,Z2057,Z2057⟩,(R u63 (R u55 Z3231 55) 63)⟩,⟨⟨(R u71 Z370 71),(R (R Z4865 u76 76) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u62 Z1516 62),Z5471,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z7200 u80 80),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3531⟩,⟨⟨(R u7 Z707 7),Z5006,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1731,(R (R Z5647 u117 117) u120 120),Z1731,Z1731⟩,⟨(R u55 Z2619 55),(R (R Z7434 u28 28) u80 80),(R u55 Z2619 55),(R u55 Z2619 55)⟩,Z3764⟩,⟨⟨(R Z968 u84 84),(R (R Z5117 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u108 Z1864 108),(R Z5843 u117 117),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u55 Z2848 55),(R Z7695 u28 28),(R u55 Z2848 55),(R u55 Z2848 55)⟩,(R (R Z4161 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4241 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1098,(R (R Z5143 u20 20) u84 84),Z1098,Z1098⟩,⟨Z1952,(R Z6754 u28 28),Z1952,Z1952⟩,⟨(R u121 Z2961 121),(R Z7743 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z272,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),Z272,Z272⟩,⟨(R u90 (R u74 Z1322 74) 90),Z5271,(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6944 u80 80),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3355⟩,⟨⟨Z493,(R (R Z4909 u20 20) u84 84),Z493,Z493⟩,⟨Z1590,Z5516,Z1590,Z1590⟩,⟨Z2469,(R Z7250 u28 28),Z2469,Z2469⟩,Z3615⟩,⟨⟨Z775,(R Z5043 u117 117),Z775,Z775⟩,⟨Z1758,(R Z5713 u117 117),Z1758,Z1758⟩,⟨Z2669,Z7501,Z2669,Z2669⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4456 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1127 u94 94),(R (R (R Z5163 u20 20) u84 84) u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1981 7),Z6804,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3033 57),Z7798,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4811 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1390,(R (R Z5307 u117 117) u120 120),Z1390,Z1390⟩,⟨(R Z2214 u44 44),Z6990,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3428⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R Z4928 u107 107),(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨Z1650,(R Z5553 u107 107),Z1650,Z1650⟩,⟨(R u57 Z2515 57),(R Z7322 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3656⟩,⟨⟨(R u65 Z849 65),(R (R Z5068 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1817 u107 107),(R (R Z5747 u117 117) u120 120),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7588 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4575 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1167 71),Z5208,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2030,(R Z6843 u28 28),Z2030,Z2030⟩,(R u108 Z3116 108)⟩,⟨⟨(R u7 Z338 7),(R Z4842 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1473 u61 61),(R Z5450 u117 117),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R u109 Z2345 109) u125 125),Z7019,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3475⟩,⟨⟨Z654,(R Z4982 u107 107),Z654,Z654⟩,⟨(R u65 Z1700 65),(R Z5614 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2593,Z7364,Z2593,Z2593⟩,Z3712⟩,⟨⟨(R u90 Z908 90),(R (R Z5102 u20 20) u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1847,(R Z5786 u120 120),Z1847,Z1847⟩,⟨(R u126 Z2816 126),(R Z7647 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4124 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4739 u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5238 u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2069,Z6901,Z2069,Z2069⟩,(R u126 Z3306 126)⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4873 u76 76) u107 107) u120 120),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1554,(R (R Z5478 u107 107) u120 120),Z1554,Z1554⟩,⟨(R u126 Z2388 126),Z7207,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3550⟩,⟨⟨(R u7 Z716 7),Z5014,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1736,(R Z5659 u117 117),Z1736,Z1736⟩,⟨Z2642,(R (R Z7444 u28 28) u80 80),Z2642,Z2642⟩,Z3782⟩,⟨⟨Z1044,(R (R Z5122 u20 20) u84 84),Z1044,Z1044⟩,⟨(R u109 Z1899 109),(R Z5858 u117 117),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2890,Z7700,Z2890,Z2890⟩,(R (R (R Z4175 u20 20) u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4183 u20 20) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1072 u117 117),(R (R Z5128 u20 20) u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1925,(R Z6493 u28 28),Z1925,Z1925⟩,⟨(R u57 Z2933 57),Z7710,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4748 u76 76) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1254 57),(R Z5244 u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2080 u120 120),(R Z6907 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3326⟩,⟨⟨(R u65 Z424 65),(R Z4887 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u63 Z1562 63),(R Z5495 u117 117),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2406,Z7220,Z2406,Z2406⟩,Z3589⟩,⟨⟨(R u71 Z742 71),(R Z5023 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1743,(R (R Z5677 u107 107) u120 120),Z1743,Z1743⟩,⟨Z2655,(R (R Z7450 u28 28) u80 80),Z2655,Z2655⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4328,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1106,(R (R Z5150 u20 20) u84 84),Z1106,Z1106⟩,⟨Z1961,(R (R Z6783 u28 28) u80 80),Z1961,Z1961⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7752 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z291,(R Z4774 u76 76),Z291,Z291⟩,⟨(R Z1363 u28 28),(R (R Z5282 u107 107) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2160 u10 10) u44 44),Z6968,(R (R Z2160 u10 10) u44 44),(R (R Z2160 u10 10) u44 44)⟩,Z3375⟩,⟨⟨Z503,(R (R Z4915 u20 20) u84 84),Z503,Z503⟩,⟨(R Z1603 u127 127),(R Z5529 u120 120),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u108 Z2481 108),Z7265,(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3620⟩,⟨⟨Z782,(R Z5052 u117 117),Z782,Z782⟩,⟨Z1765,(R (R Z5722 u107 107) u120 120),Z1765,Z1765⟩,⟨Z2678,(R Z7522 u28 28),Z2678,Z2678⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4499 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1137 7),(R (R Z5176 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),Z6818,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7821,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4824 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u90 Z1424 90),(R Z5422 u107 107),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u108 (R (R Z2290 u76 76) u107 107) 108),(R Z6996 u28 28),(R u108 (R (R Z2290 u76 76) u107 107) 108),(R u108 (R (R Z2290 u76 76) u107 107) 108)⟩,Z3446⟩,⟨⟨(R Z623 u45 45),(R Z4934 u120 120),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5569 u120 120),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u121 Z2547 121),Z7334,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3672⟩,⟨⟨Z859,(R (R Z5089 u20 20) u84 84),Z859,Z859⟩,⟨Z1824,(R (R Z5758 u107 107) u120 120),Z1824,Z1824⟩,⟨(R u62 Z2774 62),(R Z7594 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩,(R Z3983 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4659 u117 117),Z141,Z141⟩,⟨Z1202,Z5224,Z1202,Z1202⟩,⟨Z2046,Z6851,Z2046,Z2046⟩,(R u62 Z3193 62)⟩,⟨⟨(R u7 Z343 7),(R Z4853 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5460 u117 117),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u62 Z2362 62),Z7179,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3501⟩,⟨⟨(R Z673 u10 10),Z4989,(R Z673 u10 10),(R Z673 u10 10)⟩,⟨Z1712,Z5633,Z1712,Z1712⟩,⟨Z2605,Z7390,Z2605,Z2605⟩,Z3754⟩,⟨⟨(R Z940 u20 20),(R (R Z5108 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u108 Z1853 108),(R (R Z5808 u107 107) u120 120),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u63 (R u55 Z2830 55) 63),Z7655,(R u63 (R u55 Z2830 55) 63),(R u63 (R u55 Z2830 55) 63)⟩,(R (R Z4139 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4203,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1076,(R (R (R Z5134 u20 20) u84 84) u117 117),Z1076,Z1076⟩,⟨Z1937,Z6720,Z1937,Z1937⟩,⟨(R u57 Z2945 57),(R Z7733 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5258,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u57 Z2086 57),Z6911,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3335⟩,⟨⟨(R u65 Z431 65),(R (R Z4894 u76 76) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u63 Z1572 63),Z5501,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R Z2423 u45 45),(R Z7238 u28 28),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3596⟩,⟨⟨(R u71 Z749 71),(R Z5027 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1750,(R Z5698 u117 117),Z1750,Z1750⟩,⟨(R Z2662 u119 119),(R Z7463 u80 80),(R Z2662 u119 119),(R Z2662 u119 119)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4387 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,(R (R (R Z5154 u20 20) u84 84) u120 120),Z1114,Z1114⟩,⟨Z1966,(R Z6791 u80 80),Z1966,Z1966⟩,⟨(R u57 Z3020 57),(R Z7761 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z295,(R (R Z4780 u76 76) u117 117),Z295,Z295⟩,⟨Z1373,(R Z5295 u120 120),Z1373,Z1373⟩,⟨(R u74 Z2171 74),Z6975,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3384⟩,⟨⟨Z519,(R (R Z4919 u20 20) u84 84),Z519,Z519⟩,⟨Z1614,(R Z5539 u120 120),Z1614,Z1614⟩,⟨Z2488,Z7273,Z2488,Z2488⟩,Z3641⟩,⟨⟨(R u1 Z817 1),(R (R Z5060 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1788,(R Z5735 u120 120),Z1788,Z1788⟩,⟨(R Z2691 u20 20),Z7537,(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4528,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u55 (R u7 Z1145 7) 55),(R (R Z5181 u20 20) u84 84),(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,⟨(R u55 (R u7 Z1997 7) 55),Z6831,(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨(R u71 Z331 71),(R Z4833 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1447,Z5429,Z1447,Z1447⟩,⟨(R u108 (R Z2294 u76 76) 108),Z7002,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,Z3455⟩,⟨⟨Z631,Z4973,Z631,Z631⟩,⟨(R u1 Z1668 1),Z5575,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2576,Z7338,Z2576,Z2576⟩,Z3690⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R (R Z5093 u20 20) u84 84) u107 107),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1831,(R Z5775 u117 117),Z1831,Z1831⟩,⟨(R u62 Z2783 62),Z7603,(R u62 Z2783 62),(R u62 Z2783 62)⟩,(R (R Z4039 u76 76) u120 120)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4683 u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1207 u20 20),Z5230,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2054,Z6860,Z2054,Z2054⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z364 71),(R Z4861 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u62 Z1509 62),Z5467,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2368 62),(R (R Z7192 u28 28) u80 80),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3521⟩,⟨⟨(R u74 Z683 74),(R Z4999 u120 120),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1724,Z5638,Z1724,Z1724⟩,⟨(R Z2611 u122 122),(R Z7418 u80 80),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3760⟩,⟨⟨(R Z964 u84 84),(R (R Z5113 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 Z1859 108),(R Z5839 u117 117),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u63 (R u55 Z2839 55) 63),(R Z7688 u28 28),(R u63 (R u55 Z2839 55) 63),(R u63 (R u55 Z2839 55) 63)⟩,(R (R Z4149 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4227,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1087,(R (R (R Z5139 u20 20) u84 84) u107 107),Z1087,Z1087⟩,⟨Z1949,Z6725,Z1949,Z1949⟩,⟨(R u121 Z2955 121),(R Z7739 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z268,(R (R (R Z4758 u20 20) u76 76) u84 84),Z268,Z268⟩,⟨(R u121 Z1279 121),(R Z5265 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2117 121),(R Z6922 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3351⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R (R Z4906 u20 20) u84 84),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1582,Z5511,Z1582,Z1582⟩,⟨Z2454,Z7246,Z2454,Z2454⟩,Z3610⟩,⟨⟨Z770,(R Z5039 u120 120),Z770,Z770⟩,⟨Z1755,(R Z5708 u107 107),Z1755,Z1755⟩,⟨Z2666,(R Z7481 u80 80),Z2666,Z2666⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4435 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1123 u94 94),(R (R (R Z5160 u20 20) u84 84) u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1974,Z6798,Z1974,Z1974⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7777,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4800 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1379,Z5301,Z1379,Z1379⟩,⟨(R Z2210 u44 44),(R Z6982 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3390⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4925,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5547 u117 117),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2507,(R Z7294 u80 80),Z2507,Z2507⟩,Z3647⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1813 u107 107),Z5741,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2706,(R Z7568 u28 28),Z2706,Z2706⟩,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4543 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1158 71),(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2016 71),(R Z6839 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u108 Z3107 108)⟩,⟨⟨(R u7 Z335 7),(R Z4838 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1470 u61 61),Z5438,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u109 Z2339 109),Z7010,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3470⟩,⟨⟨(R u109 Z644 109),Z4979,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u65 Z1694 65),(R Z5605 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2587,(R Z7357 u28 28),Z2587,Z2587⟩,Z3707⟩,⟨⟨Z897,(R (R (R Z5098 u20 20) u84 84) u117 117),Z897,Z897⟩,⟨(R Z1843 u44 44),(R Z5780 u120 120),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u62 Z2790 62),Z7613,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4111 u120 120)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4734 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5235,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2058,Z6872,Z2058,Z2058⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R Z386 u80 80),(R Z4866 u76 76),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u62 Z1520 62),(R Z5475 u107 107),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z7203,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3545⟩,⟨⟨(R u7 Z710 7),(R Z5008 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1732,(R Z5648 u117 117),Z1732,Z1732⟩,⟨(R u55 Z2620 55),(R Z7437 u80 80),(R u55 Z2620 55),(R u55 Z2620 55)⟩,Z3776⟩,⟨⟨Z1023,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1023,Z1023⟩,⟨Z1867,(R Z5844 u120 120),Z1867,Z1867⟩,⟨(R u55 Z2884 55),Z7697,(R u55 Z2884 55),(R u55 Z2884 55)⟩,(R (R Z4163 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4243 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1100,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1100,Z1100⟩,⟨Z1953,Z6756,Z1953,Z1953⟩,⟨(R u121 Z2962 121),(R Z7745 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z287,(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),Z287,Z287⟩,⟨(R u90 (R u74 Z1328 74) 90),(R Z5273 u117 117),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨Z2136,Z6950,Z2136,Z2136⟩,Z3357⟩,⟨⟨Z496,(R (R Z4910 u20 20) u84 84),Z496,Z496⟩,⟨Z1591,(R Z5517 u117 117),Z1591,Z1591⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z7254 u28 28),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3616⟩,⟨⟨Z776,(R Z5044 u120 120),Z776,Z776⟩,⟨Z1759,(R Z5714 u120 120),Z1759,Z1759⟩,⟨Z2671,Z7503,Z2671,Z2671⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4459 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1128 u94 94),(R (R Z5172 u20 20) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1984 7),(R Z6808 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3034 57),Z7801,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4813 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1391,(R Z5308 u117 117),Z1391,Z1391⟩,⟨(R u108 Z2279 108),(R Z6992 u28 28),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3437⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z4930,(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5555 u107 107) u117 117),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u57 Z2518 57),Z7323,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3661⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,(R Z5748 u117 117),Z1818,Z1818⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7589 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4576 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1169 71),Z5209,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2033,(R Z6845 u28 28),Z2033,Z2033⟩,(R u108 Z3117 108)⟩,⟨⟨(R u7 Z339 7),(R (R Z4845 u76 76) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1484,(R Z5451 u120 120),Z1484,Z1484⟩,⟨(R (R u109 Z2346 109) u125 125),Z7029,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3489⟩,⟨⟨Z655,Z4985,Z655,Z655⟩,⟨(R u65 Z1701 65),(R Z5619 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2596,Z7365,Z2596,Z2596⟩,Z3713⟩,⟨⟨Z909,(R (R Z5103 u20 20) u84 84),Z909,Z909⟩,⟨Z1848,(R (R Z5798 u107 107) u117 117),Z1848,Z1848⟩,⟨(R u126 Z2818 126),(R Z7650 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4131 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4742 u76 76) u107 107),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1235,Z5240,Z1235,Z1235⟩,⟨Z2071,Z6903,Z2071,Z2071⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4883 u76 76),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1555,(R Z5479 u107 107),Z1555,Z1555⟩,⟨(R u126 Z2390 126),Z7208,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3572⟩,⟨⟨(R u7 Z719 7),Z5015,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1737,Z5661,Z1737,Z1737⟩,⟨Z2643,(R (R Z7445 u28 28) u80 80),Z2643,Z2643⟩,Z3795⟩,⟨⟨Z1046,(R (R (R Z5123 u20 20) u84 84) u117 117),Z1046,Z1046⟩,⟨(R u109 Z1902 109),(R Z5860 u120 120),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2891,Z7703,Z2891,Z2891⟩,(R (R (R Z4177 u20 20) u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4184 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1073 u117 117),(R (R (R Z5129 u20 20) u84 84) u107 107),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1928,(R Z6557 u28 28),Z1928,Z1928⟩,⟨(R u57 Z2935 57),Z7713,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4749 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5249 u107 107),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2081 u120 120),Z6908,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3327⟩,⟨⟨(R u65 Z427 65),(R (R Z4890 u76 76) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u63 Z1563 63),(R Z5496 u120 120),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u63 Z2407 63),Z7227,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3591⟩,⟨⟨(R u71 Z745 71),(R Z5024 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1744,(R Z5689 u117 117),Z1744,Z1744⟩,⟨Z2659,(R (R Z7451 u28 28) u80 80),Z2659,Z2659⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4359 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1108,(R (R Z5151 u20 20) u84 84),Z1108,Z1108⟩,⟨Z1962,(R Z6785 u80 80),Z1962,Z1962⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7754 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z292,(R (R Z4775 u76 76) u107 107),Z292,Z292⟩,⟨(R Z1364 u28 28),(R Z5283 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2162 u10 10) u44 44),Z6969,(R (R Z2162 u10 10) u44 44),(R (R Z2162 u10 10) u44 44)⟩,Z3376⟩,⟨⟨Z512,(R (R Z4916 u20 20) u84 84),Z512,Z512⟩,⟨(R Z1604 u127 127),Z5536,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2482,Z7266,Z2482,Z2482⟩,Z3632⟩,⟨⟨Z783,(R Z5054 u120 120),Z783,Z783⟩,⟨Z1771,(R Z5723 u107 107),Z1771,Z1771⟩,⟨Z2680,Z7531,Z2680,Z2680⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4500 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u55 (R u7 Z1139 7) 55),(R (R Z5178 u20 20) u84 84),(R u55 (R u7 Z1139 7) 55),(R u55 (R u7 Z1139 7) 55)⟩,⟨(R u55 (R u7 Z1993 7) 55),Z6821,(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,⟨Z3071,Z7825,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z327 71),(R Z4826 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1427,Z5425,Z1427,Z1427⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),(R Z6998 u28 28),(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,Z3451⟩,⟨⟨(R Z625 u45 45),Z4935,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1659,Z5570,Z1659,Z1659⟩,⟨(R u121 Z2548 121),Z7335,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3675⟩,⟨⟨Z864,(R (R Z5090 u20 20) u84 84),Z864,Z864⟩,⟨Z1825,(R Z5759 u107 107),Z1825,Z1825⟩,⟨(R u62 Z2777 62),(R Z7595 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4003 u76 76)⟩⟩,⟨⟨⟨Z156,(R Z4663 u120 120),Z156,Z156⟩,⟨(R Z1203 u20 20),Z5225,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2047,Z6854,Z2047,Z2047⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u7 Z344 7),(R (R Z4855 u76 76) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5461 u120 120),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u62 Z2364 62),Z7183,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3503⟩,⟨⟨(R Z674 u10 10),Z4991,(R Z674 u10 10),(R Z674 u10 10)⟩,⟨Z1718,(R Z5634 u117 117),Z1718,Z1718⟩,⟨(R Z2607 u122 122),(R Z7404 u80 80),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3756⟩,⟨⟨(R Z942 u20 20),(R (R Z5109 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u108 Z1855 108),(R Z5809 u107 107),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u63 (R u55 Z2833 55) 63),Z7664,(R u63 (R u55 Z2833 55) 63),(R u63 (R u55 Z2833 55) 63)⟩,(R (R Z4140 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4207,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1077,(R (R (R Z5135 u20 20) u84 84) u120 120),Z1077,Z1077⟩,⟨Z1940,(R Z6721 u28 28),Z1940,Z1940⟩,⟨(R u57 Z2946 57),(R Z7734 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1274 121),(R Z5259 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2097 57),Z6912,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3337⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R (R Z4895 u76 76) u120 120),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨Z1574,(R (R Z5503 u117 117) u120 120),Z1574,Z1574⟩,⟨(R u109 Z2429 109),Z7240,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3602⟩,⟨⟨(R u71 Z751 71),Z5036,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1751,(R Z5699 u120 120),Z1751,Z1751⟩,⟨Z2663,(R Z7466 u80 80),Z2663,Z2663⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4407 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1115,(R (R Z5155 u20 20) u84 84),Z1115,Z1115⟩,⟨Z1971,Z6793,Z1971,Z1971⟩,⟨(R u57 Z3021 57),Z7769,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z296,(R (R Z4781 u76 76) u120 120),Z296,Z296⟩,⟨Z1374,Z5296,Z1374,Z1374⟩,⟨(R u108 (R u74 Z2175 74) 108),Z6976,(R u108 (R u74 Z2175 74) 108),(R u108 (R u74 Z2175 74) 108)⟩,Z3385⟩,⟨⟨(R Z540 u76 76),Z4922,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5542 u107 107),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u108 Z2491 108),Z7275,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3642⟩,⟨⟨(R u1 Z819 1),(R (R Z5061 u20 20) u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1790,Z5736,Z1790,Z1790⟩,⟨Z2694,Z7539,Z2694,Z2694⟩,Z3876⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4539 u117 117),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u7 Z1146 7),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2007 71),Z6832,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3102⟩,⟨⟨(R u71 Z332 71),(R (R Z4834 u76 76) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1449,Z5433,Z1449,Z1449⟩,⟨(R u109 Z2332 109),Z7003,(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3456⟩,⟨⟨(R u109 Z632 109),(R Z4975 u117 117),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u1 Z1672 1),(R Z5577 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2581,(R Z7343 u28 28),Z2581,Z2581⟩,Z3691⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R Z5095 u20 20) u84 84),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1834,(R Z5776 u120 120),Z1834,Z1834⟩,⟨(R u62 Z2786 62),Z7605,(R u62 Z2786 62),(R u62 Z2786 62)⟩,(R (R Z4051 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4711 u117 117) u120 120),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1210,(R Z5231 u117 117),Z1210,Z1210⟩,⟨Z2055,Z6861,Z2055,Z2055⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u71 Z366 71),(R Z4862 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u62 Z1510 62),(R Z5469 u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2370 u45 45),(R Z7193 u80 80),(R Z2370 u45 45),(R Z2370 u45 45)⟩,Z3522⟩,⟨⟨(R u74 Z696 74),Z5002,(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1726,(R Z5639 u117 117),Z1726,Z1726⟩,⟨(R Z2612 u122 122),(R Z7421 u80 80),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3762⟩,⟨⟨(R Z966 u84 84),(R (R Z5115 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u108 Z1861 108),(R Z5840 u120 120),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u63 (R u55 Z2840 55) 63),(R Z7689 u28 28),(R u63 (R u55 Z2840 55) 63),(R u63 (R u55 Z2840 55) 63)⟩,(R (R Z4151 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4239 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1088,(R (R Z5141 u20 20) u84 84),Z1088,Z1088⟩,⟨Z1950,Z6726,Z1950,Z1950⟩,⟨(R u121 Z2956 121),(R Z7741 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z269,(R (R (R Z4761 u20 20) u76 76) u84 84),Z269,Z269⟩,⟨(R u121 Z1280 121),Z5266,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2119 121),(R (R Z6936 u28 28) u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3352⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R (R Z4907 u20 20) u84 84),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1584,(R Z5512 u107 107),Z1584,Z1584⟩,⟨Z2458,(R Z7248 u28 28),Z2458,Z2458⟩,Z3613⟩,⟨⟨Z771,Z5040,Z771,Z771⟩,⟨Z1756,Z5710,Z1756,Z1756⟩,⟨Z2667,(R Z7491 u28 28),Z2667,Z2667⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4443,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1124 u94 94),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1975,Z6799,Z1975,Z1975⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7780,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4809 u76 76) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1388,(R Z5303 u117 117),Z1388,Z1388⟩,⟨(R Z2212 u44 44),Z6983,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3422⟩,⟨⟨(R Z545 u107 107),Z4926,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1637,(R Z5548 u120 120),Z1637,Z1637⟩,⟨(R u57 Z2509 57),(R Z7298 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3649⟩,⟨⟨(R u65 Z845 65),(R (R Z5066 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1815 u107 107),(R Z5743 u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7578 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4555 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2018 71),(R Z6840 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u108 Z3114 108)⟩,⟨⟨(R u7 Z336 7),(R Z4839 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1471 u61 61),(R Z5439 u117 117),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R u109 Z2342 109) u125 125),Z7014,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3471⟩,⟨⟨Z646,Z4980,Z646,Z646⟩,⟨(R u65 Z1695 65),Z5611,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2589,(R Z7360 u28 28),Z2589,Z2589⟩,Z3708⟩,⟨⟨(R u90 Z899 90),(R (R (R Z5099 u20 20) u84 84) u120 120),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1845,(R (R Z5783 u117 117) u120 120),Z1845,Z1845⟩,⟨(R u62 Z2792 62),Z7634,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4121 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4737 u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5236,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2061,Z6876,Z2061,Z2061⟩,(R u126 Z3302 126)⟩,⟨⟨Z387,(R (R Z4869 u76 76) u107 107),Z387,Z387⟩,⟨(R Z1521 u26 26),(R Z5476 u107 107),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z7204,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3546⟩,⟨⟨(R u7 Z713 7),(R Z5009 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1734,Z5653,Z1734,Z1734⟩,⟨Z2623,(R Z7439 u80 80),Z2623,Z2623⟩,Z3778⟩,⟨⟨Z1032,(R (R Z5120 u20 20) u84 84),Z1032,Z1032⟩,⟨Z1871,(R (R Z5847 u117 117) u120 120),Z1871,Z1871⟩,⟨(R u55 Z2885 55),Z7698,(R u55 Z2885 55),(R u55 Z2885 55)⟩,(R (R Z4171 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4244 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1101,(R (R (R Z5145 u20 20) u84 84) u120 120),Z1101,Z1101⟩,⟨Z1954,Z6757,Z1954,Z1954⟩,⟨(R u121 Z2963 121),(R Z7746 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z288,(R (R (R Z4766 u20 20) u76 76) u84 84),Z288,Z288⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5274 u120 120),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2141,Z6957,Z2141,Z2141⟩,Z3359⟩,⟨⟨Z497,(R (R Z4911 u20 20) u84 84),Z497,Z497⟩,⟨Z1600,(R Z5518 u120 120),Z1600,Z1600⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z7255 u28 28),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3617⟩,⟨⟨Z777,(R Z5047 u117 117),Z777,Z777⟩,⟨Z1760,Z5715,Z1760,Z1760⟩,⟨Z2672,Z7510,Z2672,Z2672⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4471,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1129,(R (R Z5173 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u7 Z1986 7),Z6810,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3046 121),Z7806,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4820 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1392,(R Z5310 u120 120),Z1392,Z1392⟩,⟨(R u108 Z2280 108),(R Z6993 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3441⟩,⟨⟨Z599,Z4931,Z599,Z599⟩,⟨(R Z1654 u94 94),(R (R Z5556 u107 107) u120 120),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2535 121),Z7329,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3663⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5070 u20 20) u84 84) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1819,(R Z5750 u120 120),Z1819,Z1819⟩,⟨(R u55 Z2735 55),(R Z7590 u28 28),(R u55 Z2735 55),(R u55 Z2735 55)⟩,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4599 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5219 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2041,(R Z6846 u28 28),Z2041,Z2041⟩,(R Z3119 u122 122)⟩,⟨⟨(R u7 Z340 7),(R (R Z4846 u76 76) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1487,Z5454,Z1487,Z1487⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z7173 u80 80),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3491⟩,⟨⟨Z656,Z4986,Z656,Z656⟩,⟨(R u65 Z1703 65),(R (R Z5621 u107 107) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2598,Z7378,Z2598,Z2598⟩,Z3716⟩,⟨⟨(R u90 Z910 90),(R (R Z5104 u20 20) u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u108 Z1849 108),(R (R Z5803 u107 107) u117 117),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R Z2821 u117 117) u120 120),Z7652,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R (R Z4133 u20 20) u84 84)⟩⟩,⟨⟨⟨Z194,(R Z4745 u76 76),Z194,Z194⟩,⟨(R u57 Z1248 57),Z5241,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2074,Z6904,Z2074,Z2074⟩,Z3317⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4884 u76 76),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u63 Z1557 63),(R Z5490 u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u126 Z2391 126),Z7213,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3574⟩,⟨⟨(R u7 Z720 7),(R Z5017 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1738,Z5666,Z1738,Z1738⟩,⟨Z2647,(R (R Z7446 u28 28) u80 80),Z2647,Z2647⟩,Z3799⟩,⟨⟨Z1051,(R (R (R Z5124 u20 20) u84 84) u120 120),Z1051,Z1051⟩,⟨(R u109 Z1908 109),(R (R Z5863 u117 117) u120 120),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2894,Z7705,Z2894,Z2894⟩,(R (R (R Z4178 u20 20) u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4195,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1074 u117 117),(R (R Z5132 u20 20) u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1929,Z6717,Z1929,Z1929⟩,⟨(R u57 Z2939 57),Z7716,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5252,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2082 u120 120),Z6909,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3328⟩,⟨⟨(R u65 Z428 65),(R (R Z4891 u76 76) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u63 Z1566 63),Z5497,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2408,Z7230,Z2408,Z2408⟩,Z3594⟩,⟨⟨(R u71 Z746 71),(R (R Z5025 u107 107) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1746,(R Z5690 u120 120),Z1746,Z1746⟩,⟨(R Z2660 u119 119),(R Z7459 u80 80),(R Z2660 u119 119),(R Z2660 u119 119)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4371,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1109,(R (R Z5152 u20 20) u84 84),Z1109,Z1109⟩,⟨Z1963,(R Z6786 u80 80),Z1963,Z1963⟩,⟨Z3018,(R Z7757 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z293,(R Z4777 u76 76),Z293,Z293⟩,⟨(R Z1365 u28 28),Z5292,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2163 108),(R Z6972 u28 28),(R u108 Z2163 108),(R u108 Z2163 108)⟩,Z3380⟩,⟨⟨Z514,(R (R (R Z4917 u20 20) u84 84) u117 117),Z514,Z514⟩,⟨(R Z1605 u127 127),Z5537,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u108 Z2485 108),Z7267,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3633⟩,⟨⟨Z811,(R (R Z5058 u20 20) u84 84),Z811,Z811⟩,⟨Z1773,Z5732,Z1773,Z1773⟩,⟨Z2683,Z7532,Z2683,Z2683⟩,Z3873⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4516,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u7 Z1141 7),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),Z6827,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7830,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4829 u76 76) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u90 Z1433 90),Z5426,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u108 (R (R Z2292 u76 76) u107 107) 108),(R Z6999 u28 28),(R u108 (R (R Z2292 u76 76) u107 107) 108),(R u108 (R (R Z2292 u76 76) u107 107) 108)⟩,Z3452⟩,⟨⟨Z628,Z4964,Z628,Z628⟩,⟨(R u1 Z1663 1),(R Z5573 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2556 u117 117),Z7336,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3677⟩,⟨⟨Z871,(R (R Z5091 u20 20) u84 84),Z871,Z871⟩,⟨Z1828,(R Z5770 u117 117),Z1828,Z1828⟩,⟨(R u62 Z2780 62),Z7600,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R (R Z4035 u76 76) u117 117)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4679 u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1205 u20 20),(R Z5226 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2052,Z6856,Z2052,Z2052⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z361 71),(R (R Z4856 u76 76) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5462,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u62 Z2365 62),Z7186,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3505⟩,⟨⟨(R Z675 u10 10),Z4992,(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1720,(R Z5635 u120 120),Z1720,Z1720⟩,⟨(R Z2608 u122 122),(R Z7409 u80 80),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3757⟩,⟨⟨Z943,(R (R (R Z5111 u20 20) u84 84) u117 117),Z943,Z943⟩,⟨Z1857,(R (R (R Z5811 u107 107) u117 117) u120 120),Z1857,Z1857⟩,⟨(R u63 (R u55 Z2834 55) 63),Z7665,(R u63 (R u55 Z2834 55) 63),(R u63 (R u55 Z2834 55) 63)⟩,(R (R Z4145 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4215,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1079,(R (R Z5136 u20 20) u84 84),Z1079,Z1079⟩,⟨Z1947,Z6723,Z1947,Z1947⟩,⟨(R u57 Z2947 57),(R Z7736 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z247,(R (R (R Z4756 u20 20) u76 76) u84 84),Z247,Z247⟩,⟨(R u121 Z1276 121),Z5262,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2105 u45 45),Z6915,(R Z2105 u45 45),(R Z2105 u45 45)⟩,Z3339⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R (R (R Z4898 u76 76) u117 117) u120 120),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨Z1580,(R Z5506 u120 120),Z1580,Z1580⟩,⟨(R u109 Z2431 109),Z7241,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3603⟩,⟨⟨Z764,Z5037,Z764,Z764⟩,⟨Z1752,(R Z5703 u117 117),Z1752,Z1752⟩,⟨(R Z2664 u119 119),(R Z7469 u80 80),(R Z2664 u119 119),(R Z2664 u119 119)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4411 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1118,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1118,Z1118⟩,⟨Z1972,Z6794,Z1972,Z1972⟩,⟨(R u57 Z3022 57),Z7771,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z298,(R Z4782 u76 76),Z298,Z298⟩,⟨Z1375,(R Z5299 u117 117),Z1375,Z1375⟩,⟨(R u108 (R u74 Z2177 74) 108),Z6979,(R u108 (R u74 Z2177 74) 108),(R u108 (R u74 Z2177 74) 108)⟩,Z3386⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4923,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5545,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u108 Z2497 108),Z7276,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3644⟩,⟨⟨(R u1 Z823 1),(R (R Z5062 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1792,(R Z5739 u117 117),Z1792,Z1792⟩,⟨Z2695,Z7543,Z2695,Z2695⟩,Z3877⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4540 u117 117),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u55 (R u7 Z1148 7) 55),(R (R (R Z5184 u20 20) u84 84) u120 120),(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,⟨(R u71 Z2010 71),Z6834,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3104⟩,⟨⟨(R u71 Z333 71),(R (R Z4835 u76 76) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1461,(R Z5434 u107 107),Z1461,Z1461⟩,⟨(R u109 Z2334 109),Z7004,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3458⟩,⟨⟨(R u109 Z635 109),(R Z4976 u120 120),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u65 Z1689 65),(R (R Z5581 u117 117) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2582,Z7348,Z2582,Z2582⟩,Z3696⟩,⟨⟨(R (R Z890 u20 20) u26 26),(R (R Z5096 u20 20) u84 84),(R (R Z890 u20 20) u26 26),(R (R Z890 u20 20) u26 26)⟩,⟨Z1837,Z5777,Z1837,Z1837⟩,⟨(R u62 Z2787 62),Z7607,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z4079⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4712 u117 117) u120 120),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1222,(R Z5232 u120 120),Z1222,Z1222⟩,⟨Z2056,Z6864,Z2056,Z2056⟩,(R u63 (R u55 Z3229 55) 63)⟩,⟨⟨(R u71 Z367 71),(R (R Z4864 u76 76) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u62 Z1515 62),(R Z5470 u120 120),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 (R u109 Z2377 109) 126),(R Z7197 u80 80),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3528⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5005,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1729,(R Z5640 u120 120),Z1729,Z1729⟩,⟨Z2613,(R Z7427 u80 80),Z2613,Z2613⟩,Z3763⟩,⟨⟨(R Z967 u84 84),(R (R Z5116 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u108 Z1862 108),Z5841,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u63 (R u55 Z2843 55) 63),(R Z7692 u28 28),(R u63 (R u55 Z2843 55) 63),(R u63 (R u55 Z2843 55) 63)⟩,(R (R (R Z4155 u20 20) u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4240 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1093,(R (R Z5142 u20 20) u84 84),Z1093,Z1093⟩,⟨Z1951,Z6729,Z1951,Z1951⟩,⟨(R u121 Z2957 121),(R Z7742 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z270,(R (R (R Z4762 u20 20) u76 76) u84 84),Z270,Z270⟩,⟨(R u90 (R u74 Z1317 74) 90),(R Z5268 u107 107),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6940 u80 80),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3353⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R (R Z4908 u20 20) u84 84),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1585,Z5515,Z1585,Z1585⟩,⟨Z2463,(R Z7249 u28 28),Z2463,Z2463⟩,Z3614⟩,⟨⟨Z774,Z5042,Z774,Z774⟩,⟨Z1757,Z5711,Z1757,Z1757⟩,⟨Z2668,Z7492,Z2668,Z2668⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4455 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1126 u94 94),(R (R (R (R Z5162 u20 20) u84 84) u107 107) u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1976,Z6801,Z1976,Z1976⟩,⟨(R u57 Z3032 57),Z7789,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4810 u76 76) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1389,(R Z5304 u120 120),Z1389,Z1389⟩,⟨(R Z2213 u44 44),Z6986,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3427⟩,⟨⟨Z551,Z4927,Z551,Z551⟩,⟨Z1639,Z5549,Z1639,Z1639⟩,⟨(R u57 Z2512 57),Z7320,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3651⟩,⟨⟨(R u65 Z847 65),(R (R Z5067 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1816 u107 107),(R Z5744 u120 120),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7579,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4564,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5190 u20 20) u84 84) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2021 71),(R Z6841 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3115⟩,⟨⟨(R u7 Z337 7),(R (R Z4840 u76 76) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1472 u61 61),Z5441,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R u109 Z2344 109) u125 125),Z7017,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3472⟩,⟨⟨Z652,Z4981,Z652,Z652⟩,⟨(R u65 Z1698 65),(R Z5613 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2590,Z7363,Z2590,Z2590⟩,Z3710⟩,⟨⟨(R u90 Z907 90),(R (R Z5100 u20 20) u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u108 Z1846 108),(R Z5784 u117 117),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u126 Z2815 126),Z7641,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4123 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4738 u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5237,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2067,Z6881,Z2067,Z2067⟩,(R u126 Z3303 126)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1553,(R (R Z5477 u107 107) u117 117),Z1553,Z1553⟩,⟨(R u126 Z2386 126),Z7206,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3548⟩,⟨⟨(R u7 Z714 7),Z5010,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1735,Z5657,Z1735,Z1735⟩,⟨(R u55 Z2632 55),(R Z7442 u80 80),(R u55 Z2632 55),(R u55 Z2632 55)⟩,Z3780⟩,⟨⟨Z1041,(R (R Z5121 u20 20) u84 84),Z1041,Z1041⟩,⟨(R Z1893 u45 45),(R (R Z5857 u117 117) u120 120),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u55 Z2888 55),Z7699,(R u55 Z2888 55),(R u55 Z2888 55)⟩,(R (R (R Z4174 u20 20) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4315,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1103,(R (R Z5146 u20 20) u84 84),Z1103,Z1103⟩,⟨Z1957,Z6759,Z1957,Z1957⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7749 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z289,(R Z4771 u76 76),Z289,Z289⟩,⟨Z1341,(R Z5279 u107 107),Z1341,Z1341⟩,⟨(R Z2157 u44 44),(R Z6961 u28 28),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3372⟩,⟨⟨Z499,(R (R (R Z4912 u20 20) u84 84) u107 107),Z499,Z499⟩,⟨(R Z1601 u127 127),Z5519,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2478 u64 64),Z7260,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3618⟩,⟨⟨Z779,(R Z5048 u120 120),Z779,Z779⟩,⟨Z1762,(R Z5719 u107 107),Z1762,Z1762⟩,⟨Z2674,Z7513,Z2674,Z2674⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4475,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1132 7),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u55 (R u7 Z1987 7) 55),Z6811,(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,⟨(R u121 Z3048 121),Z7810,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4822 u76 76) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1393,Z5418,Z1393,Z1393⟩,⟨(R u108 Z2282 108),(R Z6994 u28 28),(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3443⟩,⟨⟨Z620,Z4932,Z620,Z620⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5557 u107 107),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u121 Z2541 121),Z7332,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3665⟩,⟨⟨(R u65 Z854 65),(R (R Z5071 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1821,(R Z5755 u107 107),Z1821,Z1821⟩,⟨(R Z2744 u61 61),(R Z7591 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4607 u107 107) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1182,Z5220,Z1182,Z1182⟩,⟨Z2042,Z6848,Z2042,Z2042⟩,(R u62 Z3191 62)⟩,⟨⟨(R u7 Z341 7),(R Z4849 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1490,Z5457,Z1490,Z1490⟩,⟨Z2348,Z7175,Z2348,Z2348⟩,Z3498⟩,⟨⟨Z666,(R Z4987 u117 117),Z666,Z666⟩,⟨(R u65 Z1704 65),(R (R Z5622 u107 107) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2599,Z7380,Z2599,Z2599⟩,Z3722⟩,⟨⟨(R Z913 u84 84),(R (R Z5105 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1850,(R (R Z5804 u107 107) u120 120),Z1850,Z1850⟩,⟨(R u55 Z2826 55),Z7653,(R u55 Z2826 55),(R u55 Z2826 55)⟩,(R (R Z4135 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4746 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1250 57),Z5242,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2077 u120 120),Z6905,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3319⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z4885 u76 76) u117 117),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1559,(R Z5491 u120 120),Z1559,Z1559⟩,⟨(R u126 Z2394 126),(R Z7217 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3575⟩,⟨⟨(R u7 Z722 7),(R Z5018 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1739,(R Z5669 u120 120),Z1739,Z1739⟩,⟨Z2648,(R (R Z7447 u28 28) u80 80),Z2648,Z2648⟩,Z3803⟩,⟨⟨Z1054,(R (R Z5125 u20 20) u84 84),Z1054,Z1054⟩,⟨(R Z1920 u117 117),(R Z5866 u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2897,Z7707,Z2897,Z2897⟩,(R (R (R Z4179 u20 20) u84 84) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24484 ok24484)
