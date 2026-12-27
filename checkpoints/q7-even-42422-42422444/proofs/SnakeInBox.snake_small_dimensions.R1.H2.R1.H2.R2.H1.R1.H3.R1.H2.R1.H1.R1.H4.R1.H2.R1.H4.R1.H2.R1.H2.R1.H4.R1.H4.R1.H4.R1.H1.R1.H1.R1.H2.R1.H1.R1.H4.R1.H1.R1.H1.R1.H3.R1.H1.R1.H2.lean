import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s38510 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424615) (lf 7453376409769309945894) (lf 90117)) (node (lf 127005875364007) (lf 1008911880117026880) (lf 127005875364007) (lf 127005875364007)) (node (lf 6375989323) (lf 981901273039798330) (lf 6375989323) (lf 6375989323)) (node (lf 7584211051) (lf 138001461313572) (lf 7584211051) (lf 7584211051))) (node (node (lf 106507) (lf 10470121578) (lf 130857454469230) (lf 106507)) (node (lf 11879702695) (lf 4832313384) (lf 11879702695) (lf 11879702695)) (node (lf 119311441748167) (lf 8855446067257749012544) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 138004280361054) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 123151745236999) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322663) (lf 981879282807029804) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321749) (lf 1080980466318524500) (lf 6510321749) (lf 6510321749)) (node (lf 3482023) (lf 7305577262904345001996) (lf 3482023) (lf 3482023))) (node (node (lf 981871590588432522) (lf 1080987063388209163) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 46734143692867) (lf 8043645207327418089526) (lf 46734143692867) (lf 46734143692867)) (node (lf 128108474179749) (lf 1130522262853320712) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408183) (lf 882806692101259286) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1204359) (lf 3391859) (lf 127556100898858) (lf 1204359)) (node (lf 58827831877675) (lf 981901277469032532) (lf 58827831877675) (lf 58827831877675)) (node (lf 16175079569) (lf 1080983764853276730) (lf 16175079569) (lf 16175079569)) (node (lf 131957436235950) (lf 1130500274902138922) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 774704907479523466) (lf 126453166161960) (lf 7453376426261984362564) (lf 774704907479523466)) (node (lf 62126769446953) (lf 117653516124200) (lf 62126769446953) (lf 62126769446953)) (node (lf 9076798002144061472918) (lf 1117009263874179144) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577650871) (lf 8191020976244990836744) (lf 16577650871) (lf 16577650871))) (node (node (lf 14295408787) (lf 105562444988480) (lf 14295408787) (lf 14295408787)) (node (lf 2039993) (lf 9150449846254446313516) (lf 2039993) (lf 2039993)) (node (lf 6510338079) (lf 8855473100950141190230) (lf 6510338079) (lf 6510338079)) (node (lf 3244303) (lf 7969759128750899150860) (lf 3244303) (lf 3244303))) (node (node (lf 10671579287) (lf 94568469332008) (lf 10671579287) (lf 10671579287)) (node (lf 1026937276495052932) (lf 8265096208204882935862) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407277777063) (lf 1130525561656688652) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162439) (lf 101166210138144) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483134469) (lf 3473789) (lf 8191237171017337569328) (lf 2483134469)) (node (lf 26941055082509) (lf 119857237278810) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698602707) (lf 963875879145504832) (lf 14698602707) (lf 14698602707)) (node (lf 132507057856689) (lf 909823889604427824) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1302673) (lf 954857688331354156) (lf 1044953874362466378) (lf 1302673)) (node (lf 8855301943827497320592) (lf 981902372551442472) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 136903762043093) (lf 1117015860944044104) (lf 136903762043093) (lf 136903762043093)) (node (lf 892989) (lf 7231916385199915925512) (lf 892989) (lf 892989))) (node (node (lf 12282159251) (lf 125353386082376) (lf 12282159251) (lf 12282159251)) (node (lf 864796144030826654) (lf 8265105209906579554348) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690018337) (lf 9150621008329054142554) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277083) (lf 7453376395475658784780) (lf 3277083) (lf 3277083))) (node (node (lf 2886000675) (lf 963864888726962220) (lf 2886000675) (lf 2886000675)) (node (lf 1035945575395639430) (lf 9150566945342316298294) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136904835916005) (lf 1130514567211335702) (lf 136904835916005) (lf 136904835916005)) (node (lf 3342675) (lf 828753601907441700) (lf 3342675) (lf 3342675)))) (node (node (node (lf 73735) (lf 10470121530) (lf 909834889216999492) (lf 73735)) (node (lf 130304007577765) (lf 94561892663336) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510599237829) (lf 8043744292016778559552) (lf 121510599237829) (lf 121510599237829)) (node (lf 679987) (lf 138002266832970) (lf 679987) (lf 679987))) (node (node (lf 3288473613) (lf 963870384875814966) (lf 3288473613) (lf 3288473613)) (node (lf 12349489300) (lf 1080990361923141672) (lf 12349489300) (lf 12349489300)) (node (lf 12765570287955624935450) (lf 9150548947436481200212) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 17249018049) (lf 1044943974328483848) (lf 17249018049) (lf 17249018049))) (node (node (lf 101165137297544) (lf 1035945568885194763) (lf 101165137297544) (lf 101165137297544)) (node (lf 5033730115) (lf 9150620983040286703660) (lf 5033730115) (lf 5033730115)) (node (lf 6913024035) (lf 1117024657037197418) (lf 6913024035) (lf 6913024035)) (node (lf 3522857) (lf 909831588266197012) (lf 3522857) (lf 3522857))) (node (node (lf 125905692565667) (lf 1116992773615976502) (lf 125905692565667) (lf 125905692565667)) (node (lf 113263322349706) (lf 981890277923356730) (lf 113263322349706) (lf 113263322349706)) (node (lf 1941613) (lf 1130534358689366042) (lf 1941613) (lf 1941613)) (node (lf 3539291) (lf 828755801064947750) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 155659) (lf 3457387) (lf 7969903258232626429990) (lf 155659)) (node (lf 1035927981531652230) (lf 1080969474155085888) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449862223) (lf 1080980466318344250) (lf 7449862223) (lf 7449862223)) (node (lf 62129856897103) (lf 1130534359360454692) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1155211) (lf 136349911933048) (lf 909835989131280454) (lf 1155211)) (node (lf 12819226795) (lf 7114014760) (lf 12819226795) (lf 12819226795)) (node (lf 119311441649815) (lf 9150611986836148224064) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147447) (lf 5682227753418909384712) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403111059) (lf 125353654517818) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925142) (lf 94565114003500) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853205) (lf 8486484176279750525014) (lf 14832853205) (lf 14832853205)) (node (lf 3178761) (lf 1044916486805815308) (lf 3178761) (lf 3178761))) (node (node (lf 86321998758028) (lf 1117018059967332363) (lf 86321998758028) (lf 86321998758028)) (node (lf 55531042021443) (lf 9150449851752004452406) (lf 55531042021443) (lf 55531042021443)) (node (lf 1044961022799544484) (lf 1130484879725854732) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3391803) (lf 8191246163922941165590) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335435) (lf 3408249) (lf 8781541985277836836906) (lf 1335435)) (node (lf 90068884532267569981440010) (lf 116558702395476) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 131956429406352) (lf 123152416636986) (lf 131956429406352) (lf 131956429406352)) (node (lf 131407076245678) (lf 1130512369530224682) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 385041) (lf 131950724382760) (lf 1044946177378304068) (lf 385041)) (node (lf 91882494649641645491191824) (lf 126450682888232) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 48934106603593) (lf 1035945568885194824) (lf 48934106603593) (lf 48934106603593)) (node (lf 1693419988264583256) (lf 1044917586049024008) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1220741) (lf 981890277923356683) (lf 1220741) (lf 1220741)) (node (lf 1414163272303001626) (lf 1026915279751938092) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 105784551419033653416149022) (lf 9150666042126304673878) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178773) (lf 1044931879968833548) (lf 3178773) (lf 3178773))) (node (node (lf 14966579351) (lf 10469572648) (lf 14966579351) (lf 14966579351)) (node (lf 47834058006599) (lf 8855392018564662329398) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407143526599) (lf 1130496974890811412) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293511) (lf 891809487940616224) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 1044943977012838448) (lf 9463472261)) (node (lf 90673421238059478307651620) (lf 1035951070067343456) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698569875) (lf 1035933474257174592) (lf 14698569875) (lf 14698569875)) (node (lf 16175145137) (lf 138004279984176) (lf 16175145137) (lf 16175145137))) (node (node (lf 1433739) (lf 1008900880973791243) (lf 1433739) (lf 1433739)) (node (lf 3959873587) (lf 1117010363385823272) (lf 3959873587) (lf 3959873587)) (node (lf 16711885015) (lf 1117018059967332424) (lf 16711885015) (lf 16711885015)) (node (lf 2056429) (lf 891813890416492552) (lf 2056429) (lf 2056429))) (node (node (lf 118209782145171) (lf 131950455947336) (lf 118209782145171) (lf 118209782145171)) (node (lf 175926223011888) (lf 9150548925446248644652) (lf 175926223011888) (lf 175926223011888)) (node (lf 15101321437) (lf 1026943867457142880) (lf 15101321437) (lf 15101321437)) (node (lf 3277089) (lf 6493992585651732906004) (lf 3277089) (lf 3277089))) (node (node (lf 12013838499) (lf 94568469839916) (lf 12013838499) (lf 12013838499)) (node (lf 40136939708425) (lf 8855446061760190873654) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117024664621465828) (lf 137999044313114) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3473749) (lf 1044928583044513828) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1122439) (lf 10470121544) (lf 909835988728627270) (lf 1122439)) (node (lf 1062946280693907620) (lf 981879282806915112) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 990910679573217428) (lf 963875880487796800) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2023635) (lf 130854635348078) (lf 2023635) (lf 2023635))) (node (node (lf 9731940489) (lf 100062672109579) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 1117024657037197352) (lf 1499191) (lf 1499191)) (node (lf 122610245066907) (lf 981901274113589332) (lf 122610245066907) (lf 122610245066907)) (node (lf 1157561459784024256) (lf 1044953869933281288) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 118759605059720) (lf 1117010364661170262) (lf 118759605059720) (lf 118759605059720)) (node (lf 6644392003) (lf 864791188308705334) (lf 6644392003) (lf 6644392003)) (node (lf 15504007363) (lf 1130480481410842632) (lf 15504007363) (lf 15504007363)) (node (lf 3260715) (lf 1044942875622146068) (lf 3260715) (lf 3260715))) (node (node (lf 15369281669) (lf 117658213859386) (lf 15369281669) (lf 15369281669)) (node (lf 5033730061) (lf 1080969471201902650) (lf 5033730061) (lf 5033730061)) (node (lf 7315742765) (lf 138000520839200) (lf 7315742765) (lf 7315742765)) (node (lf 3408225) (lf 104465954029606) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548883) (lf 3342703) (lf 7305703380186586021930) (lf 548883)) (node (lf 26940786663433) (lf 119857237147720) (lf 26940786663433) (lf 26940786663433)) (node (lf 1958095) (lf 1035945568885194810) (lf 1958095) (lf 1958095)) (node (lf 7449960551) (lf 138001058676774) (lf 7449960551) (lf 7449960551))) (node (node (lf 1155085) (lf 94560953106443) (lf 1071965575716913222) (lf 1155085)) (node (lf 16040583343) (lf 954868679756480552) (lf 16040583343) (lf 16040583343)) (node (lf 135804653068487) (lf 9150666030031676768320) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986798679) (lf 1044912088490803208) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161240211) (lf 9329000506) (lf 14161240211) (lf 14161240211)) (node (lf 12953526455) (lf 7822284272944942678060) (lf 12953526455) (lf 12953526455)) (node (lf 14832803997) (lf 8486511197877514797142) (lf 14832803997) (lf 14832803997)) (node (lf 3293449) (lf 7453178237092054122508) (lf 3293449) (lf 3293449))) (node (node (lf 120956816359564) (lf 1080990361923141643) (lf 120956816359564) (lf 120956816359564)) (node (lf 46734143692805) (lf 1008906378532159542) (lf 46734143692805) (lf 46734143692805)) (node (lf 61029808136231) (lf 1130493675819008012) (lf 61029808136231) (lf 61029808136231)) (node (lf 3522875) (lf 7453250302382673575962) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597603) (lf 3506553) (lf 972878686393663536) (lf 1597603)) (node (lf 94569476931722) (lf 1008923974744932438) (lf 94569476931722) (lf 94569476931722)) (node (lf 5839167571) (lf 1080989262411497530) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792662171696) (lf 138004279935018) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 385035) (lf 819749699509993516) (lf 1071984267817238596) (lf 385035)) (node (lf 132504104607919) (lf 963886874261880872) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526426882121) (lf 1008926169741606984) (lf 66526426882121) (lf 66526426882121)) (node (lf 136904835801273) (lf 7305649318299359805448) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14295474325) (lf 105560230330375) (lf 14295474325) (lf 14295474325)) (node (lf 4362575931) (lf 1116987273641525292) (lf 4362575931) (lf 4362575931)) (node (lf 1008928926708973774) (lf 8855446081551400173658) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3211543) (lf 972878683977744396) (lf 3211543) (lf 3211543))) (node (node (lf 1297071879269629968) (lf 10469851176) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 98531217785703672605851654) (lf 8412679167994082541622) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805189808295) (lf 1130493676490096662) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457353) (lf 111063425695776) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10000375941) (lf 3506559) (lf 107764891713604) (lf 10000375941)) (node (lf 90673421238059478307602444) (lf 1035953269090599012) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 51133264076869) (lf 7896161332227578953792) (lf 51133264076869) (lf 51133264076869)) (node (lf 958563) (lf 138002266783818) (lf 958563) (lf 958563))) (node (node (lf 1695879) (lf 94567328989228) (lf 1695879) (lf 1695879)) (node (lf 1466531) (lf 119853881704488) (lf 1466531) (lf 1466531)) (node (lf 16711950553) (lf 131948912394312) (lf 16711950553) (lf 16711950553)) (node (lf 1941725) (lf 1071957875511640072) (lf 1941725) (lf 1941725))) (node (node (lf 14563860629) (lf 963886877550231636) (lf 14563860629) (lf 14563860629)) (node (lf 141300197695665) (lf 8855419034664868462636) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101305049) (lf 1117015860944126048) (lf 15101305049) (lf 15101305049)) (node (lf 3162407) (lf 8781397857995132813332) (lf 3162407) (lf 3162407))) (node (node (lf 15235080355) (lf 864791194482769974) (lf 15235080355) (lf 15235080355)) (node (lf 12101460469257547055112) (lf 9150611981338590085174) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 136355549880548) (lf 1130500273828397082) (lf 136355549880548) (lf 136355549880548)) (node (lf 3178841) (lf 1044931881579446308) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1122313) (lf 116558702665812) (lf 1071965575314260038) (lf 1122313)) (node (lf 1433647) (lf 1116987273641295912) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 8412697187890150195264) (lf 1761367) (lf 1761367)) (node (lf 2056371) (lf 1130514570432561222) (lf 2056371) (lf 2056371))) (node (node (lf 1187977) (lf 105557411708939) (lf 1187977) (lf 1187977)) (node (lf 11437512780695877238806) (lf 8043600165833586163756) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9224371956933029675162) (lf 8486511196778003169364) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3219847) (lf 666609712812425228) (lf 3219847) (lf 3219847))) (node (node (lf 50031738707987) (lf 1035947767908483083) (lf 50031738707987) (lf 50031738707987)) (node (lf 15235326147) (lf 981884780365168694) (lf 15235326147) (lf 15235326147)) (node (lf 13134604257418382426148) (lf 1130493675550572552) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3391789) (lf 8191327227616722354196) (lf 3391789) (lf 3391789))) (node (node (lf 30239724216359) (lf 126454307012666) (lf 30239724216359) (lf 30239724216359)) (node (lf 7315431437) (lf 119852807815226) (lf 7315431437) (lf 7315431437)) (node (lf 893029) (lf 138002265882656) (lf 893029) (lf 893029)) (node (lf 3375461) (lf 972878685722574886) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 999900283755282474) (lf 1138821)) (node (lf 1333091880732508168) (lf 10469851208) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 14966972615) (lf 1008926169741606970) (lf 14966972615) (lf 14966972615)) (node (lf 7449927759) (lf 1130522264866586662) (lf 7449927759) (lf 7449927759))) (node (node (lf 95118293049477) (lf 9328721960) (lf 127557845893208) (lf 95118293049477)) (node (lf 35737416605737) (lf 105560230330408) (lf 35737416605737) (lf 35737416605737)) (node (lf 9076798002144061571270) (lf 1026937269984591944) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130775) (lf 6493920521460625080328) (lf 16712130775) (lf 16712130775))) (node (node (lf 1243039678052057092) (lf 136348770959418) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 136902151184567) (lf 8412580083304722071596) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510338139) (lf 8486529212276024311894) (lf 6510338139) (lf 6510338139)) (node (lf 3260685) (lf 855775198061051916) (lf 3260685) (lf 3260685))) (node (node (lf 6375612447) (lf 131948912394251) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182341) (lf 1080963973643829302) (lf 125908377182341) (lf 125908377182341)) (node (lf 13208400242012120989734) (lf 1130500272888872972) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3440961) (lf 1044942876024799258) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409359877) (lf 3375485) (lf 909831590145245232) (lf 1409359877)) (node (lf 26941055131661) (lf 1117010365802020950) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430150867) (lf 131948912394298) (lf 14430150867) (lf 14430150867)) (node (lf 132507192074417) (lf 104465416757296) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 647215) (lf 864785690750451723) (lf 8191327255104513048646) (lf 647215)) (node (lf 132504104607889) (lf 1035944469373550632) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526963769417) (lf 1026943867054456904) (lf 66526963769417) (lf 66526963769417)) (node (lf 1121531562716496056) (lf 7305658325498614562824) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10256777031044682629126) (lf 1116998270033264704) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 864796144030826654) (lf 954857686116761644) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1004422578034032798) (lf 8855464095949909688410) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3326231) (lf 909831587729326092) (lf 3326231) (lf 3326231))) (node (node (lf 1335331) (lf 94568469446700) (lf 1335331) (lf 1335331)) (node (lf 127008023044291) (lf 8265123229802647207990) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076843046387410583718) (lf 138001058545686) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391821) (lf 909835981346619424) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221666949) (lf 94568470110252) (lf 122058542874718) (lf 13221666949)) (node (lf 95119232770189) (lf 126454307045478) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726248130400632852) (lf 8486457142587358347328) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974931) (lf 138004682702958) (lf 974931) (lf 974931))) (node (node (lf 7600842271574581133446) (lf 864791188308672523) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12416606373) (lf 1080987063388209192) (lf 12416606373) (lf 12416606373)) (node (lf 51133398212635) (lf 8265105231896812109908) (lf 51133398212635) (lf 51133398212635)) (node (lf 25636552798) (lf 8191237149027105013768) (lf 25636552798) (lf 25636552798))) (node (node (lf 12416360585) (lf 1035944469373550603) (lf 12416360585) (lf 12416360585)) (node (lf 140750441922736) (lf 8855446056262632734764) (lf 140750441922736) (lf 140750441922736)) (node (lf 6913040483) (lf 1117018059967381604) (lf 6913040483) (lf 6913040483)) (node (lf 3309863) (lf 104465953882132) (lf 3309863) (lf 3309863))) (node (node (lf 55528357437477) (lf 981884784794615862) (lf 55528357437477) (lf 55528357437477)) (node (lf 6107553867) (lf 9150666024534118629430) (lf 6107553867) (lf 6107553867)) (node (lf 13355938164705535475754) (lf 1130512368456482842) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3391835) (lf 7453376408669798318116) (lf 3391835) (lf 3391835)))) (node (node (node (lf 79791760605864921497911300) (lf 123155772432480) (lf 127557845844056) (lf 79791760605864921497911300)) (node (lf 3154468903) (lf 100062672109608) (lf 3154468903) (lf 3154468903)) (node (lf 52232641372183) (lf 9150566950839874437184) (lf 52232641372183) (lf 52232641372183)) (node (lf 1126035161941164210) (lf 1130522267282505802) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1812111379) (lf 116557561364538) (lf 1812111379) (lf 1812111379)) (node (lf 101717107859607) (lf 9150404810258172526636) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 1026937270387376212) (lf 1810525) (lf 1810525)) (node (lf 3285391) (lf 6493920523659648335884) (lf 3285391) (lf 3285391))) (node (node (lf 711654513434574986) (lf 1080983764853276683) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 14161633475) (lf 1116992771199549494) (lf 14161633475) (lf 14161633475)) (node (lf 128108474425509) (lf 138001058430984) (lf 128108474425509) (lf 128108474425509)) (node (lf 3244337) (lf 127553415413782) (lf 3244337) (lf 3244337))) (node (node (lf 88859811120682653817520134) (lf 105563585839168) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12249124504285399777292) (lf 7114129466) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 16175177901) (lf 1130494776941264932) (lf 16175177901) (lf 16175177901)) (node (lf 3506533) (lf 882809991709884454) (lf 3506533) (lf 3506533)))))) (node (node (node (node (node (lf 155653) (lf 3457383) (lf 8191246172719034187814) (lf 155653)) (node (lf 819750800901554310) (lf 1026926278626541632) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449731147) (lf 1008922871206674490) (lf 7449731147) (lf 7449731147)) (node (lf 62129856929871) (lf 1130514568150859812) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 221195) (lf 131951865233419) (lf 972885284402954308) (lf 221195)) (node (lf 12819243183) (lf 119852807700520) (lf 12819243183) (lf 12819243183)) (node (lf 122610110881991) (lf 9150593972437638709312) (lf 122610110881991) (lf 122610110881991)) (node (lf 991351) (lf 1130534363252768862) (lf 991351) (lf 991351))) (node (node (lf 10403094675) (lf 123151745237003) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322647) (lf 1008900880973905964) (lf 135802505322647) (lf 135802505322647)) (node (lf 794717) (lf 1117009263874359380) (lf 794717) (lf 794717)) (node (lf 3514795) (lf 7453151215494289850380) (lf 3514795) (lf 3514795))) (node (node (lf 86322065875085) (lf 1117015860944044039) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530236715075) (lf 8265006136212335362102) (lf 55530236715075) (lf 55530236715075)) (node (lf 130307497435301) (lf 1130525561388253192) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424567) (lf 127555698081814) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335431) (lf 3424627) (lf 7969876238833885413418) (lf 1335431)) (node (lf 58827831861283) (lf 1008922875233304660) (lf 58827831861283) (lf 58827831861283)) (node (lf 16107962574) (lf 1117012562409111610) (lf 16107962574) (lf 16107962574)) (node (lf 1080995317645164718) (lf 138001058709546) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 774704907278172292) (lf 7113867271) (lf 8191246189211708604484) (lf 774704907278172292)) (node (lf 62126769446929) (lf 119852807815208) (lf 62126769446929) (lf 62126769446929)) (node (lf 9076798001593970114710) (lf 981902372551442504) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 1044916486537379848) (lf 2039929) (lf 2039929))) (node (node (lf 10537312389) (lf 954868679756480519) (lf 10537312389) (lf 10537312389)) (node (lf 16711688377) (lf 954857684640268332) (lf 16711688377) (lf 16711688377)) (node (lf 6376087639) (lf 9150621006130030886998) (lf 6376087639) (lf 6376087639)) (node (lf 3260687) (lf 1044928581433901068) (lf 3260687) (lf 3260687))) (node (node (lf 12819095707) (lf 100066027552808) (lf 12819095707) (lf 12819095707)) (node (lf 1026937276495052932) (lf 8412670160794827784246) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 135805324288199) (lf 138004279689228) (lf 135805324288199) (lf 135805324288199)) (node (lf 3211591) (lf 882796790993436704) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630618117) (lf 3506557) (lf 7453376415266868084784) (lf 4630618117)) (node (lf 33538393350157) (lf 1080983767806247002) (lf 33538393350157) (lf 33538393350157)) (node (lf 14430134467) (lf 981890277923422272) (lf 14430134467) (lf 14430134467)) (node (lf 16175177905) (lf 1130514568956166192) (lf 16175177905) (lf 16175177905))) (node (node (lf 1433745) (lf 963864884028997643) (lf 1071984268219891786) (lf 1433745)) (node (lf 1080969475564880016) (lf 1008923970718318632) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14564384981) (lf 1035953265466703944) (lf 14564384981) (lf 14564384981)) (node (lf 761917) (lf 7305703361494888349704) (lf 761917) (lf 761917))) (node (node (lf 14429642899) (lf 126450682888203) (lf 14429642899) (lf 14429642899)) (node (lf 105015575691422) (lf 8486466138791496826924) (lf 105015575691422) (lf 105015575691422)) (node (lf 53332555800609) (lf 1080983764853407834) (lf 53332555800609) (lf 53332555800609)) (node (lf 3178785) (lf 7969903243938975268876) (lf 3178785) (lf 3178785))) (node (node (lf 3422904355) (lf 981879287236476972) (lf 3422904355) (lf 3422904355)) (node (lf 1035945575865442438) (lf 8412724203990356328502) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 136905372803303) (lf 1130525562327777302) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375445) (lf 855775199671664676) (lf 3375445) (lf 3375445)))) (node (node (node (lf 188423) (lf 105563585773579) (lf 972885284000301124) (lf 188423)) (node (lf 130304007577741) (lf 864785690750451752) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311307415701) (lf 8265105220901695832128) (lf 119311307415701) (lf 119311307415701)) (node (lf 13651122103079349665842) (lf 138003206357080) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 2214731785) (lf 963870381587218443) (lf 2214731785) (lf 2214731785)) (node (lf 101167016476820) (lf 1117019159478976552) (lf 101167016476820) (lf 101167016476820)) (node (lf 12765561280206010400794) (lf 8265123246295321624660) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 17248952545) (lf 8781541966586139164680) (lf 17248952545) (lf 17248952545))) (node (node (lf 118757323341960) (lf 1035945571368353878) (lf 118757323341960) (lf 118757323341960)) (node (lf 5570601027) (lf 1080958476085968940) (lf 5570601027) (lf 5570601027)) (node (lf 15504023779) (lf 137997837049864) (lf 15504023779) (lf 15504023779)) (node (lf 3162411) (lf 127556100718612) (lf 3162411) (lf 3162411))) (node (node (lf 15369281699) (lf 105563585773626) (lf 15369281699) (lf 15369281699)) (node (lf 119860593516682) (lf 1008911876090232890) (lf 119860593516682) (lf 119860593516682)) (node (lf 7584194667) (lf 137999715434528) (lf 7584194667) (lf 7584194667)) (node (lf 3211615) (lf 828759099599880230) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 286731) (lf 3506539) (lf 1044946175365038118) (lf 286731)) (node (lf 8486322024707295297670) (lf 1116998271174115392) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695947) (lf 1117009263874179130) (lf 1695947) (lf 1695947)) (node (lf 62129856897071) (lf 1130496976098770982) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1269899) (lf 136349911810059) (lf 972886383914582086) (lf 1269899)) (node (lf 16040452267) (lf 131948912001064) (lf 16040452267) (lf 16040452267)) (node (lf 122609976631495) (lf 9150620994035402981440) (lf 122609976631495) (lf 122609976631495)) (node (lf 974951) (lf 828739306377019400) (lf 974951) (lf 974951))) (node (node (lf 12013723795) (lf 126450682773515) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 1080958476085575724) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853149) (lf 981902373625217110) (lf 14832853149) (lf 14832853149)) (node (lf 3211529) (lf 8781316788803793485836) (lf 3211529) (lf 3211529))) (node (node (lf 120956816408724) (lf 1117018061242564708) (lf 120956816408724) (lf 120956816408724)) (node (lf 5704851525) (lf 954863182198407222) (lf 5704851525) (lf 5704851525)) (node (lf 1062975421309026468) (lf 1130485979237498892) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3440955) (lf 1044953870872805398) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597579) (lf 3424633) (lf 104465954111536) (lf 1597579)) (node (lf 783720904639398026) (lf 1080980469271363668) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 131956429406352) (lf 1080987063388209210) (lf 131956429406352) (lf 131956429406352)) (node (lf 1974385) (lf 1130514568553513002) (lf 1974385) (lf 1974385))) (node (node (lf 647185) (lf 136348502523944) (lf 8191327254005001420868) (lf 647185)) (node (lf 91882494649641645491159056) (lf 7114129448) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 66526426882133) (lf 117654858416200) (lf 66526426882133) (lf 66526426882133)) (node (lf 206716307144792) (lf 891787497707929608) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 14295408773) (lf 1008911876090232843) (lf 14295408773) (lf 14295408773)) (node (lf 1414163272302936090) (lf 1035922479140896812) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 123710025195735) (lf 8412724223781565628506) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195157) (lf 104465953816588) (lf 3195157) (lf 3195157))) (node (node (lf 14966841503) (lf 116558702215208) (lf 14966841503) (lf 14966841503)) (node (lf 56630151028807) (lf 9150539923744552026166) (lf 56630151028807) (lf 56630151028807)) (node (lf 127008828350631) (lf 138001461182484) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342663) (lf 12752191520) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000343173) (lf 3408255) (lf 8781541988576371720240) (lf 10000343173)) (node (lf 90673421184014633310388236) (lf 123155772162144) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8043744303020015894674) (lf 105560230395968) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17248952497) (lf 1130534360165761072) (lf 17248952497) (lf 17248952497))) (node (node (lf 1695883) (lf 1008900883859898412) (lf 1695883) (lf 1695883)) (node (lf 3691405331) (lf 1008926169741606952) (lf 3691405331) (lf 3691405331)) (node (lf 136904298930389) (lf 126450951569480) (lf 136904298930389) (lf 136904298930389)) (node (lf 2056413) (lf 972878683709308936) (lf 2056413) (lf 2056413))) (node (node (lf 7896026205551422750854) (lf 136348502523976) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 175926223011872) (lf 8265123224305089069100) (lf 175926223011872) (lf 175926223011872)) (node (lf 15101321433) (lf 9150612004428334268512) (lf 15101321433) (lf 15101321433)) (node (lf 3293473) (lf 828753600833699860) (lf 3293473) (lf 3293473))) (node (node (lf 15235063971) (lf 1080958479038808108) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964745) (lf 9150593966940080570422) (lf 48933166964745) (lf 48933166964745)) (node (lf 131957033582820) (lf 1130493676758532122) (lf 131957033582820) (lf 131957033582820)) (node (lf 3490133) (lf 828759099465662500) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1237127) (lf 116558702215175) (lf 972886383511928902) (lf 1237127)) (node (lf 1062946280693907596) (lf 1035922479140667432) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 972894631594852500) (lf 8855401031261475225664) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2023603) (lf 138004682752110) (lf 2023603) (lf 2023603))) (node (node (lf 11879456909) (lf 100064887128118) (lf 11879456909) (lf 11879456909)) (node (lf 30239992635415) (lf 819749694074175532) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245001371) (lf 8855419056655101018196) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162371) (lf 1044957168468213768) (lf 3162371) (lf 3162371))) (node (node (lf 118759605043336) (lf 1008926169741606923) (lf 118759605043336) (lf 118759605043336)) (node (lf 13356277955) (lf 100060390441014) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 1130485978969063432) (lf 15504007331) (lf 15504007331)) (node (lf 3309867) (lf 7969885233938512265236) (lf 3309867) (lf 3309867))) (node (node (lf 1026915284114751620) (lf 119857237147706) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6241738765) (lf 1116998268757737530) (lf 6241738765) (lf 6241738765)) (node (lf 7584194661) (lf 16845832224) (lf 7584194661) (lf 7584194661)) (node (lf 3440993) (lf 882806693175001126) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 548899) (lf 3375473) (lf 7969786166841337839658) (lf 548899)) (node (lf 26940786647049) (lf 123155772080200) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893198023) (lf 117654858416186) (lf 13893198023) (lf 13893198023)) (node (lf 61030076833871) (lf 138001461329958) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 9887652990688889487364) (lf 3892641803) (lf 972888582937837642) (lf 9887652990688889487364)) (node (lf 1450033) (lf 963875879145439272) (lf 1450033) (lf 1450033)) (node (lf 122609976533143) (lf 963886874261880904) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986798647) (lf 5534689829625983565832) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 131948912001035) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515703) (lf 7896071249239915102252) (lf 1515703) (lf 1515703)) (node (lf 1008927827197329564) (lf 1008923971389489238) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3178765) (lf 7969732107153134878732) (lf 3178765) (lf 3178765))) (node (node (lf 1302559) (lf 1080990363735162982) (lf 1302559) (lf 1302559)) (node (lf 6778691653) (lf 1026920777310076982) (lf 6778691653) (lf 6778691653)) (node (lf 13208400242012121219142) (lf 1130494775330652172) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3350935) (lf 104465953931290) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3539321) (lf 999900284157935664) (lf 7158066364012550996100)) (node (lf 95668988559498) (lf 1026938373254447190) (lf 95668988559498) (lf 95668988559498)) (node (lf 6107603027) (lf 1117018059967332410) (lf 6107603027) (lf 6107603027)) (node (lf 1657386792662171696) (lf 1130534359763107882) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 385031) (lf 94561892663307) (lf 8191264204709729747014) (lf 385031)) (node (lf 106114751766673) (lf 981901273039798312) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287332425) (lf 1035947767908483144) (lf 53332287332425) (lf 53332287332425)) (node (lf 1153058410315186392) (lf 828753600028393480) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14295408773) (lf 105560230330379) (lf 14295408773) (lf 14295408773)) (node (lf 4094124077) (lf 7896161321232462676012) (lf 4094124077) (lf 4094124077)) (node (lf 1008928926708973726) (lf 9150593986731289870426) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3227927) (lf 127555697999884) (lf 3227927) (lf 3227927))) (node (node (lf 1297089471455674384) (lf 131951865233448) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 98531217821732469624815622) (lf 8486466144289054965814) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266394310) (lf 1130494776001740822) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195211) (lf 15570812960) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074117765) (lf 3539327) (lf 108864403341382) (lf 11074117765)) (node (lf 97318390292645) (lf 125354795417700) (lf 97318390292645) (lf 97318390292645)) (node (lf 51133264076821) (lf 8043735284817523802176) (lf 51133264076821) (lf 51133264076821)) (node (lf 958547) (lf 138003608961118) (lf 958547) (lf 958547))) (node (node (lf 1433759) (lf 1116987273641295883) (lf 1433759) (lf 1433759)) (node (lf 1466515) (lf 1080983764853276712) (lf 1466515) (lf 1466515)) (node (lf 1117015867454570708) (lf 136347495776328) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 140754267504860) (lf 127556100620296) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 12416376969) (lf 981901276059746388) (lf 12416376969) (lf 12416376969)) (node (lf 106115624272048) (lf 9150566939844758159404) (lf 106115624272048) (lf 106115624272048)) (node (lf 17248821465) (lf 9150666047623862812768) (lf 17248821465) (lf 17248821465)) (node (lf 3211559) (lf 855777397621211156) (lf 3211559) (lf 3211559))) (node (node (lf 12013887651) (lf 100066027700278) (lf 12013887651) (lf 12013887651)) (node (lf 1477229061188665352) (lf 9150620988537844842550) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 61030211084331) (lf 138001058578458) (lf 61030211084331) (lf 61030211084331)) (node (lf 3227993) (lf 104465954013220) (lf 3227993) (lf 3227993)))) (node (node (node (lf 40134926016521) (lf 117658214260822) (lf 999910180299456586) (lf 40134926016521)) (node (lf 3288719403) (lf 100060390408232) (lf 3288719403) (lf 3288719403)) (node (lf 52232775721031) (lf 8486484164185122619456) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859795) (lf 1130525565549002822) (lf 1859795) (lf 1859795))) (node (node (lf 1450129) (lf 9060286522) (lf 1450129) (lf 1450129)) (node (lf 101717107957927) (lf 8412535047308448284716) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029609626) (lf 1008922871877861460) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227907) (lf 6051198665889813790732) (lf 3227907) (lf 3227907))) (node (node (lf 10404224882845061103626) (lf 1035947770391609434) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 13624729795) (lf 1008906378532044854) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076771388835266596) (lf 1130494775062216712) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457325) (lf 1044953870738587668) (lf 3457325) (lf 3457325))) (node (node (lf 56628540153895) (lf 10469851194) (lf 56628540153895) (lf 56628540153895)) (node (lf 1495254456089526340) (lf 123151745351738) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 7315693613) (lf 138003608223776) (lf 7315693613) (lf 7315693613)) (node (lf 3391845) (lf 999900283486847014) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 127555698245674) (lf 1204357)) (node (lf 1400875) (lf 131951865233480) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 1026940568519524410) (lf 16040714439) (lf 16040714439)) (node (lf 110620845065368920025317422) (lf 1130525563401519142) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 6346382602072256233604) (lf 117656804573224) (lf 127558248546398) (lf 6346382602072256233604)) (node (lf 62125695672361) (lf 1080969471201902632) (lf 62125695672361) (lf 62125695672361)) (node (lf 8191327264458147414166) (lf 1035944469373550664) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130743) (lf 828743704423596040) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220755) (lf 105557948628999) (lf 1220755) (lf 1220755)) (node (lf 16711622839) (lf 8486367059599694495788) (lf 16711622839) (lf 16711622839)) (node (lf 53332690001999) (lf 1026938369899003990) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293453) (lf 828755799320117260) (lf 3293453) (lf 3293453))) (node (node (lf 2080595991) (lf 136347495776263) (lf 2080595991) (lf 2080595991)) (node (lf 125358554259650) (lf 1116992771199664182) (lf 125358554259650) (lf 125358554259650)) (node (lf 128108608643271) (lf 138001461116940) (lf 128108608643271) (lf 128108608643271)) (node (lf 3473729) (lf 7453376403172240179226) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483101701) (lf 3391869) (lf 127556100948016) (lf 2483101701)) (node (lf 59926672416811) (lf 1008926173768187994) (lf 59926672416811) (lf 59926672416811)) (node (lf 14698586323) (lf 136347495776314) (lf 14698586323) (lf 14698586323)) (node (lf 17248952559) (lf 138001461411888) (lf 17248952559) (lf 17248952559))) (node (node (lf 81605370723245044590002182) (lf 94567060275244) (lf 1044953874094030918) (lf 81605370723245044590002182)) (node (lf 864788446912544912) (lf 116555346772008) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12691792317210438565960) (lf 1035951066443415624) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1153058409375531192) (lf 1044926382142177288) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10256777044238822162438) (lf 116553870278667) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105565935550638) (lf 8855392013067104190508) (lf 105565935550638) (lf 105565935550638)) (node (lf 1843297) (lf 9150612001129799385178) (lf 1843297) (lf 1843297)) (node (lf 3162395) (lf 1071961174314958860) (lf 3162395) (lf 3162395))) (node (node (lf 2617548835) (lf 864785696924631084) (lf 2617548835) (lf 2617548835)) (node (lf 127008023109831) (lf 8412697182392592056374) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870068535266164902) (lf 138001461198870) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440973) (lf 999907975236206624) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13221798021) (lf 100066027552779) (lf 15570813112) (lf 13221798021)) (node (lf 130303739125925) (lf 1117019161895043174) (lf 130303739125925) (lf 130303739125925)) (node (lf 102762974726246480931749908) (lf 954868681233039424) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974899) (lf 138001864179780) (lf 974899) (lf 974899))) (node (node (lf 1187857) (lf 100060390408199) (lf 1187857) (lf 1187857)) (node (lf 12013838485) (lf 1117015860944044072) (lf 12013838485) (lf 12013838485)) (node (lf 52232909840411) (lf 8412679184486756958292) (lf 52232909840411) (lf 52232909840411)) (node (lf 25636487262) (lf 1044942874816839688) (lf 25636487262) (lf 25636487262))) (node (node (lf 14563844233) (lf 1117009264881107028) (lf 14563844233) (lf 14563844233)) (node (lf 140750441873584) (lf 9150593961442522431532) (lf 140750441873584) (lf 140750441873584)) (node (lf 7181475939) (lf 9150666049822886068324) (lf 7181475939) (lf 7181475939)) (node (lf 3326247) (lf 972878684514615316) (lf 3326247) (lf 3326247))) (node (node (lf 55528088969221) (lf 1008906382558887990) (lf 55528088969221) (lf 55528088969221)) (node (lf 7181393995) (lf 105557948629050) (lf 7181393995) (lf 7181393995)) (node (lf 13355938164705535279146) (lf 1130514567479771162) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3440987) (lf 8191246171619522560036) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9740205152083120300038) (lf 125354795368459) (lf 1071975470918910040) (lf 9740205152083120300038)) (node (lf 7449468971) (lf 1080963973643681832) (lf 7449468971) (lf 7449468971)) (node (lf 65427317907479) (lf 8412724209487914467392) (lf 65427317907479) (lf 65427317907479)) (node (lf 991349) (lf 1130525565817438282) (lf 991349) (lf 991349))) (node (node (lf 1812127763) (lf 117653516009483) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841255) (lf 94562832302124) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510321755) (lf 9150611997831264501844) (lf 6510321755) (lf 6510321755)) (node (lf 3318163) (lf 828743704692031500) (lf 3318163) (lf 3318163))) (node (node (lf 8043492070650799079562) (lf 1117012562409111563) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235375299) (lf 864791188845625398) (lf 15235375299) (lf 15235375299)) (node (lf 125909316706469) (lf 138001461084168) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260721) (lf 828753600967917590) (lf 3260721) (lf 3260721))) (node (node (lf 88859811120685952419553286) (lf 954868684588482624) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1495254456089477132) (lf 131948912115770) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 15906676909) (lf 1130496975964553252) (lf 15906676909) (lf 15906676909)) (node (lf 3539301) (lf 127556100866086) (lf 3539301) (lf 3539301)))))) (node (node (node (node (node (lf 286725) (lf 3359083) (lf 1044943976341749798) (lf 286725)) (node (lf 1035923583015338118) (lf 1035933477881299008) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989319) (lf 1026937269984591930) (lf 6375989319) (lf 6375989319)) (node (lf 62129856929839) (lf 1130525563267301412) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 352267) (lf 131951865454704) (lf 999906882167226436) (lf 352267)) (node (lf 16040468655) (lf 123151745237032) (lf 16040468655) (lf 16040468655)) (node (lf 122610110881943) (lf 1026926275271098432) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147495) (lf 138004683096174) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013707411) (lf 123154631229498) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 1026915279751823404) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761941) (lf 9150666041026793046100) (lf 761941) (lf 761941)) (node (lf 3547567) (lf 7969660049559096819724) (lf 3547567) (lf 3547567))) (node (node (lf 121506572230797) (lf 1117015860944044043) (lf 121506572230797) (lf 121506572230797)) (node (lf 5704818755) (lf 8412580088802280210486) (lf 5704818755) (lf 5704818755)) (node (lf 1062977070778040516) (lf 138004279656456) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3522871) (lf 127556100734998) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597575) (lf 3252619) (lf 1044942877098541098) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 1026937273742819412) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15034073232) (lf 1026943867054456890) (lf 15034073232) (lf 15034073232)) (node (lf 131957436039342) (lf 138001461362730) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 139275) (lf 7113867275) (lf 1044943978355015748) (lf 139275)) (node (lf 91880723694654925561987088) (lf 123151745351720) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1777753) (lf 1008923970718318664) (lf 1777753) (lf 1777753)) (node (lf 1693419988264583256) (lf 8781316786604770230280) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1286293) (lf 954868679756480523) (lf 1286293) (lf 1286293)) (node (lf 32439015923739) (lf 963864884029227052) (lf 32439015923739) (lf 32439015923739)) (node (lf 6376087631) (lf 1080981565830152278) (lf 6376087631) (lf 6376087631)) (node (lf 3293455) (lf 828759097855049740) (lf 3293455) (lf 3293455))) (node (node (lf 14966579355) (lf 10469457960) (lf 14966579355) (lf 14966579355)) (node (lf 125358554259588) (lf 8486457137089800208438) (lf 125358554259588) (lf 125358554259588)) (node (lf 135805324288167) (lf 1130488178797658132) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227975) (lf 891803990382395424) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630683653) (lf 3539325) (lf 7969885249331675054128) (lf 4630683653)) (node (lf 59926672416781) (lf 1117012564825276506) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430134419) (lf 1008911876090298432) (lf 14430134419) (lf 14430134419)) (node (lf 17248952553) (lf 1130525564072607792) (lf 17248952553) (lf 17248952553))) (node (node (lf 1695889) (lf 981879282806915083) (lf 1071984269159415896) (lf 1695889)) (node (lf 1080969475564863632) (lf 1035945568885194792) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 136904298930391) (lf 125351439925320) (lf 136904298930391) (lf 136904298930391)) (node (lf 1711431637323710524) (lf 104465953783816) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 14429708439) (lf 9060565064) (lf 14429708439) (lf 14429708439)) (node (lf 1581121) (lf 963864885371519020) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348696) (lf 1117012562409242714) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3211553) (lf 1071984264059142156) (lf 3211553) (lf 3211553))) (node (node (lf 11208532131) (lf 1026915283510263852) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489704943750) (lf 8486511180285328752694) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803301) (lf 138004279771158) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391829) (lf 7305658340891777351716) (lf 3391829) (lf 3391829)))) (node (node (node (lf 319495) (lf 105563586388032) (lf 127556503666756) (lf 319495)) (node (lf 130303739076749) (lf 94562832187432) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510330671253) (lf 8412679173491640680512) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056439) (lf 138003609010270) (lf 2056439) (lf 2056439))) (node (node (lf 3288473609) (lf 981884780365135883) (lf 3288473609) (lf 3288473609)) (node (lf 11946721428) (lf 131948912394280) (lf 11946721428) (lf 11946721428)) (node (lf 12765570287405265141786) (lf 8412697198885266473044) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 17248952513) (lf 7969903241739952013320) (lf 17248952513) (lf 17248952513))) (node (node (lf 118759605059732) (lf 1117010364392734806) (lf 118759605059732) (lf 118759605059732)) (node (lf 5033746499) (lf 1116987273641803820) (lf 5033746499) (lf 5033746499)) (node (lf 15369789635) (lf 137998776573974) (lf 15369789635) (lf 15369789635)) (node (lf 3195179) (lf 7969876226739257507860) (lf 3195179) (lf 3195179))) (node (node (lf 11611185285) (lf 10469572666) (lf 11611185285) (lf 11611185285)) (node (lf 119860392116362) (lf 1026926274868150330) (lf 119860392116362) (lf 119860392116362)) (node (lf 7315742821) (lf 137999849668640) (lf 7315742821) (lf 7315742821)) (node (lf 3277151) (lf 855780697364103206) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548875) (lf 3539307) (lf 828759099868315690) (lf 548875)) (node (lf 26940786663461) (lf 116558702215240) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695943) (lf 1008923970718318650) (lf 1695943) (lf 1695943)) (node (lf 7584211023) (lf 1130500274633703462) (lf 7584211023) (lf 7584211023))) (node (node (lf 1400971) (lf 136349911965816) (lf 999907981678854214) (lf 1400971)) (node (lf 12819226791) (lf 136347495383080) (lf 12819226791) (lf 12819226791)) (node (lf 122609976631447) (lf 1080969471202246720) (lf 122609976631447) (lf 122609976631447)) (node (lf 974935) (lf 7305541231908302716936) (lf 974935) (lf 974935))) (node (node (lf 14161207443) (lf 126453166161978) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 1116987273641410604) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305045) (lf 9150566962934502342742) (lf 15101305045) (lf 15101305045)) (node (lf 3227913) (lf 6272586616372495335436) (lf 3227913) (lf 3227913))) (node (node (lf 120956816408716) (lf 126450951569419) (lf 120956816408716) (lf 120956816408716)) (node (lf 6778593349) (lf 963870381587365942) (lf 6778593349) (lf 6778593349)) (node (lf 1062977070777794724) (lf 1130488178260787212) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3473723) (lf 891797393312579610) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335443) (lf 3449251) (lf 882806693846089776) (lf 1335443)) (node (lf 783720904639398026) (lf 1117009266290393172) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16107962512) (lf 1117015860944044090) (lf 16107962512) (lf 16107962512)) (node (lf 62129856946225) (lf 1130522265135022122) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 90119) (lf 136347495235595) (lf 1044953873959813188) (lf 90119)) (node (lf 106114751783085) (lf 131948912115752) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287348809) (lf 1080981565829988424) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303956185305) (lf 127552475889672) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1745045) (lf 1026926274868150283) (lf 1745045) (lf 1745045)) (node (lf 11584825526706189451290) (lf 94565114118188) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123710025162959) (lf 8486511200076538052698) (lf 123710025162959) (lf 123710025162959)) (node (lf 3227925) (lf 891813890684928012) (lf 3227925) (lf 3227925))) (node (node (lf 999903581552459926) (lf 119857237147688) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 56630687899719) (lf 8043744286519220420662) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726941383) (lf 1130488178931875862) (lf 135805726941383) (lf 135805726941383)) (node (lf 3375433) (lf 15570763808) (lf 3375433) (lf 3375433)))) (node (node (node (lf 11074084997) (lf 3441023) (lf 7969903263730184568880) (lf 11074084997)) (node (lf 90673421238059478307651596) (lf 1080987066341130336) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1744981) (lf 1080969471201968192) (lf 1744981) (lf 1744981)) (node (lf 9445818464107210014896) (lf 16845881528) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1302663) (lf 1035922479140667403) (lf 1302663) (lf 1302663)) (node (lf 3959840787) (lf 1026940568519524392) (lf 3959840787) (lf 3959840787)) (node (lf 15101272277) (lf 1080990361923141704) (lf 15101272277) (lf 15101272277)) (node (lf 2105581) (lf 999900281473581064) (lf 2105581) (lf 2105581))) (node (node (lf 10134659209) (lf 136347495497739) (lf 10134659209) (lf 10134659209)) (node (lf 175926222913568) (lf 8486484153190006341676) (lf 175926222913568) (lf 175926222913568)) (node (lf 141302345490649) (lf 9150621011627589025888) (lf 141302345490649) (lf 141302345490649)) (node (lf 3178789) (lf 7231871355800711905300) (lf 3178789) (lf 3178789))) (node (node (lf 11476983971) (lf 1116987276057837612) (lf 11476983971) (lf 11476983971)) (node (lf 48933166948361) (lf 1026920777712959542) (lf 48933166948361) (lf 48933166948361)) (node (lf 136355080093924) (lf 1130494776270176282) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359063) (lf 7305703376888051138596) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1368199) (lf 116558702633044) (lf 999907981276201030) (lf 1368199)) (node (lf 1062944631225090188) (lf 94565113888808) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 990909030104334484) (lf 9150548936441364922432) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056419) (lf 1130522266879852612) (lf 2056419) (lf 2056419))) (node (node (lf 1187981) (lf 1080963975456096310) (lf 1187981) (lf 1187981)) (node (lf 1396180759362289702) (lf 7084369473998944649260) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 120410684874907) (lf 9150566961834990714964) (lf 120410684874907) (lf 120410684874907)) (node (lf 3187075) (lf 5534689831825006821388) (lf 3187075) (lf 3187075))) (node (node (lf 1269787) (lf 1008926172627337306) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 954863182198292534) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 1130488177992351752) (lf 1876069) (lf 1876069)) (node (lf 3326251) (lf 8191246162823429537812) (lf 3326251) (lf 3326251))) (node (node (lf 1368103) (lf 123155772080186) (lf 1368103) (lf 1368103)) (node (lf 7315480589) (lf 116553870278714) (lf 7315480589) (lf 7315480589)) (node (lf 925805) (lf 16845881376) (lf 925805) (lf 925805)) (node (lf 3490145) (lf 891813892429758502) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408241) (lf 1044931881982099498) (lf 77978150488493595035746308)) (node (lf 1333091880732508196) (lf 125354795368520) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14966972619) (lf 1080981565829988410) (lf 14966972619) (lf 14966972619)) (node (lf 7449960527) (lf 1130512369261789222) (lf 7449960527) (lf 7449960527))) (node (node (lf 86321394720901) (lf 9328607272) (lf 999910180702109770) (lf 86321394720901)) (node (lf 35737416622125) (lf 981890277923356712) (lf 35737416622125) (lf 35737416622125)) (node (lf 135804653068439) (lf 981901273039798344) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986667575) (lf 666607513789169672) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 131950724382778) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 8043645201829859950636) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 8855446079352376918102) (lf 1826911) (lf 1826911)) (node (lf 3195149) (lf 1044925282898968588) (lf 3195149) (lf 3195149))) (node (node (lf 2214846491) (lf 1117019159478976523) (lf 2214846491) (lf 2214846491)) (node (lf 55531042021381) (lf 1035927976699035702) (lf 55531042021381) (lf 55531042021381)) (node (lf 13208400242012121219110) (lf 1130496974353940492) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3375425) (lf 909828290133966874) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1089541) (lf 3187075) (lf 127555698294832) (lf 1089541)) (node (lf 1417261) (lf 1035945572509204566) (lf 1417261) (lf 1417261)) (node (lf 6107619411) (lf 126450951569466) (lf 6107619411) (lf 6107619411)) (node (lf 202317723697200) (lf 101166881873968) (lf 202317723697200) (lf 202317723697200))) (node (node (lf 385055) (lf 94567328596012) (lf 1044946177512521798) (lf 385055)) (node (lf 132504104607917) (lf 1008922871206674472) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526963769429) (lf 119853881704520) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153058410315186360) (lf 855775197792616456) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1237015) (lf 1080969471201902603) (lf 1237015) (lf 1237015)) (node (lf 4362575917) (lf 8265096202707324796972) (lf 4362575917) (lf 4362575917)) (node (lf 1008928926708908190) (lf 8486529214475047567450) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277079) (lf 1071957875780075532) (lf 3277079) (lf 3277079))) (node (node (lf 10625756967207516225552) (lf 136349911810088) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 98531217821735768226848774) (lf 963870382929657910) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870068535266394278) (lf 1130496975025029142) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293515) (lf 891820483057057824) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13221601413) (lf 10469310475) (lf 111063426596938) (lf 13221601413)) (node (lf 97318390292621) (lf 1080989265364385892) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972254741) (lf 8265096213702441074752) (lf 48933972254741) (lf 48933972254741)) (node (lf 958515) (lf 16846225592) (lf 958515) (lf 958515))) (node (node (lf 1695903) (lf 1116987274916986924) (lf 1695903) (lf 1695903)) (node (lf 12282388643) (lf 1117012562409111592) (lf 12282388643) (lf 12282388643)) (node (lf 1794139) (lf 1117024657037197384) (lf 1794139) (lf 1794139)) (node (lf 210014640652382) (lf 7305793433487435923464) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14563860617) (lf 981901273039798283) (lf 14563860617) (lf 14563860617)) (node (lf 1153027620231119024) (lf 8412724198492798189612) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1153045214564942040) (lf 9150621013826612281444) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3227943) (lf 7231916391796985692180) (lf 3227943) (lf 3227943))) (node (node (lf 15235113123) (lf 954863187030343734) (lf 15235113123) (lf 15235113123)) (node (lf 1477229061188648968) (lf 1080963973644107830) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 61030076604459) (lf 138001461231642) (lf 61030076604459) (lf 61030076604459)) (node (lf 3277145) (lf 127555698196516) (lf 3277145) (lf 3277145)))) (node (node (node (lf 9740061023700435124228) (lf 119857237549146) (lf 127556906319946) (lf 9740061023700435124228)) (node (lf 3288719399) (lf 981884780365135912) (lf 3288719399) (lf 3288719399)) (node (lf 52232775720983) (lf 981890278997311552) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859763) (lf 138004280164422) (lf 1859763) (lf 1859763))) (node (node (lf 1204243) (lf 4832313355) (lf 1204243) (lf 1204243)) (node (lf 105015777091751) (lf 819749697295401004) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224362949183415074970) (lf 8855446078252865290324) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3252619) (lf 6124985642184786214924) (lf 3252619) (lf 3252619))) (node (node (lf 10404368998033136959498) (lf 119853881704459) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14161600707) (lf 1026920777309962294) (lf 14161600707) (lf 14161600707)) (node (lf 13134604257418382180388) (lf 1130496974085505032) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3522861) (lf 1071984264596013076) (lf 3522861) (lf 3522861))) (node (node (lf 88858040197222780681601030) (lf 131951865233466) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1495245658788495372) (lf 125351037042746) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 892973) (lf 16846225440) (lf 892973) (lf 892973)) (node (lf 3424613) (lf 127555698212902) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1335429) (lf 3539313) (lf 1071957877793341482) (lf 1335429)) (node (lf 32438747504683) (lf 136349911810120) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040845519) (lf 1035947767908483130) (lf 16040845519) (lf 16040845519)) (node (lf 132507192058063) (lf 138004279902246) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 702640716170477700) (lf 123154362794024) (lf 1071978769856446558) (lf 702640716170477700)) (node (lf 62126769446957) (lf 1116998268757737512) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798002144061571222) (lf 116555346772040) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781975) (lf 7305577260705321746440) (lf 16577781975) (lf 16577781975))) (node (node (lf 14295408787) (lf 105562176553024) (lf 14295408787) (lf 14295408787)) (node (lf 1581241) (lf 864785693569187884) (lf 1581241) (lf 1581241)) (node (lf 6510338135) (lf 9150611998930776129622) (lf 6510338135) (lf 6510338135)) (node (lf 3162383) (lf 855777397084340236) (lf 3162383) (lf 3162383))) (node (node (lf 6375596059) (lf 136348770959466) (lf 6375596059) (lf 6375596059)) (node (lf 116561454579844) (lf 7896161326730020814902) (lf 116561454579844) (lf 116561454579844)) (node (lf 128108608643239) (lf 1130514566540247052) (lf 128108608643239) (lf 128108608643239)) (node (lf 3522881) (lf 1071984264998666266) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630585349) (lf 3416479) (lf 7305793455477668479024) (lf 4630585349)) (node (lf 24741897609229) (lf 1026940572277702746) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916739) (lf 1117024657037197370) (lf 14295916739) (lf 14295916739)) (node (lf 16175194289) (lf 882802291840155696) (lf 16175194289) (lf 16175194289))) (node (node (lf 1187979) (lf 94562832187403) (lf 1044957172628963398) (lf 1187979)) (node (lf 1080969475564880044) (lf 1080980466318344232) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12691900407449987498056) (lf 123152416637000) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2056411) (lf 7305676339897124077576) (lf 2056411) (lf 2056411))) (node (node (lf 10256777044239291965446) (lf 117657073008712) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105565935550622) (lf 9150539918246993887276) (lf 105565935550622) (lf 105565935550622)) (node (lf 53332690051161) (lf 1035947768177016922) (lf 53332690051161) (lf 53332690051161)) (node (lf 3195163) (lf 7969876222341210996748) (lf 3195163) (lf 3195163))) (node (node (lf 2885984291) (lf 94568469561388) (lf 2885984291) (lf 2885984291)) (node (lf 963883583311200390) (lf 981884781439172662) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9076870067985174806694) (lf 1130511268676403222) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457357) (lf 127557845057568) (lf 3457357) (lf 3457357)))) (node (node (node (lf 7231862348606289805445) (lf 100066028249142) (lf 130854635896942) (lf 7231862348606289805445)) (node (lf 130303739125901) (lf 136349911810154) (lf 130303739125901) (lf 130303739125901)) (node (lf 102762974726248130400518164) (lf 8855392024062220468288) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 811091) (lf 138001998397510) (lf 811091) (lf 811091))) (node (node (lf 1140957193) (lf 100064618414134) (lf 1140957193) (lf 1140957193)) (node (lf 12416491669) (lf 1117018059967332392) (lf 12416491669) (lf 12416491669)) (node (lf 12765570287955625001034) (lf 963886875604074580) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 17249018097) (lf 7453376393276635529224) (lf 17249018097) (lf 17249018097))) (node (node (lf 14564139157) (lf 1117009263874179083) (lf 14564139157) (lf 14564139157)) (node (lf 1597507) (lf 1026915280154820652) (lf 1597507) (lf 1597507)) (node (lf 6778806339) (lf 1117019159479009382) (lf 6778806339) (lf 6778806339)) (node (lf 3424553) (lf 127555698065428) (lf 3424553) (lf 3424553))) (node (node (lf 10773096719422698307588) (lf 1026920781068402742) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 99740291233317385788735498) (lf 954868679756480570) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13355929156955920744490) (lf 1130525562596212762) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3473755) (lf 8781541981979301953572) (lf 3473755) (lf 3473755)))) (node (node (node (lf 79174032212100) (lf 126454307012619) (lf 127558248497246) (lf 79174032212100)) (node (lf 7449468967) (lf 1116992771199516712) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151174) (lf 8486511185782886891584) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958565) (lf 138004280197194) (lf 958565) (lf 958565))) (node (node (lf 5570224147) (lf 119852807700491) (lf 5570224147) (lf 5570224147)) (node (lf 105015642841239) (lf 954857684640153644) (lf 105015642841239) (lf 105015642841239)) (node (lf 6241869909) (lf 1035944469642133588) (lf 6241869909) (lf 6241869909)) (node (lf 3326211) (lf 855765302456254476) (lf 3326211) (lf 3326211))) (node (node (lf 981871590655615114) (lf 1035951066443415563) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 8338874188302428700867) (lf 7822284278442500816950) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307766132933) (lf 1130512367248523272) (lf 130307766132933) (lf 130307766132933)) (node (lf 3309873) (lf 828759098526138390) (lf 3309873) (lf 3309873))) (node (node (lf 88859811120685952352403462) (lf 963875883843240000) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695823) (lf 136347495497786) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 1130500274499485732) (lf 1957999) (lf 1957999)) (node (lf 3359079) (lf 7969876236634862157862) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 548869) (lf 3391851) (lf 8781541983078813581350) (lf 548869)) (node (lf 1035927981061849222) (lf 105563586117696) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449731143) (lf 116555346772026) (lf 7449731143) (lf 7449731143)) (node (lf 7584211047) (lf 138004279885860) (lf 7584211047) (lf 7584211047))) (node (node (lf 614411) (lf 136349911810055) (lf 127556503715908) (lf 614411)) (node (lf 11745452199) (lf 126450682773544) (lf 11745452199) (lf 11745452199)) (node (lf 135804250415303) (lf 8855464081656258527296) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147479) (lf 5460866824533992112136) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161191059) (lf 125351036928011) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 1035922479140782124) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305051) (lf 8412697199984778100822) (lf 15101305051) (lf 15101305051)) (node (lf 3383707) (lf 8191020978444014092300) (lf 3383707) (lf 3383707))) (node (node (lf 121506572181645) (lf 1035953265466703883) (lf 121506572181645) (lf 121506572181645)) (node (lf 6778560579) (lf 864791191127326774) (lf 6778560579) (lf 6778560579)) (node (lf 1062977070778040484) (lf 1130534357481406472) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3359035) (lf 1044942875756363798) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204363) (lf 3375481) (lf 7453376411968333201450) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 1035944472997576788) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16107815056) (lf 1035951066443415610) (lf 16107815056) (lf 16107815056)) (node (lf 1080995317645164718) (lf 1130511270018580522) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 253969) (lf 9329000488) (lf 8781541999571487998020) (lf 253969)) (node (lf 91882494582086001678942224) (lf 125351037042728) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53332287348821) (lf 1026938369496236104) (lf 53332287348821) (lf 53332287348821)) (node (lf 206716307161204) (lf 828744803935240200) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14295474325) (lf 963875879145439243) (lf 14295474325) (lf 14295474325)) (node (lf 1414163272303001642) (lf 1008900880974020652) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 6376087583) (lf 1117010363385987158) (lf 6376087583) (lf 6376087583)) (node (lf 3326223) (lf 7969786150348663422988) (lf 3326223) (lf 3326223))) (node (node (lf 12819095703) (lf 105563585773608) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 954863183674900534) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 137998641659924) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260743) (lf 882802288551657504) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630814725) (lf 3359103) (lf 8191246178216592326704) (lf 4630814725)) (node (lf 90671650296583557193433100) (lf 1026943870812586080) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14698569923) (lf 1026926274868215872) (lf 14698569923) (lf 14698569923)) (node (lf 141303419314353) (lf 127555160940592) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1302667) (lf 981879286095626284) (lf 1302667) (lf 1302667)) (node (lf 1466419) (lf 1080981565829988392) (lf 1466419) (lf 1466419)) (node (lf 15101272279) (lf 1080989262411497544) (lf 15101272279) (lf 15101272279)) (node (lf 2105595) (lf 882806691161735176) (lf 2105595) (lf 2105595))) (node (node (lf 14429905047) (lf 9329000520) (lf 14429905047) (lf 14429905047)) (node (lf 35738221944865) (lf 8855401020266358947884) (lf 35738221944865) (lf 35738221944865)) (node (lf 1585320401323098144) (lf 9150666044325327929434) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3244321) (lf 7231799298206673846292) (lf 3244321) (lf 3244321))) (node (node (lf 11476967587) (lf 1035922482765021228) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964805) (lf 1008906379203444790) (lf 48933166964805) (lf 48933166964805)) (node (lf 1117024664621465828) (lf 1130534358420930582) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3424597) (lf 7969759141945038684196) (lf 3424597) (lf 3424597)))) (node (node (node (lf 581639) (lf 10470088776) (lf 1071964475802632260) (lf 581639)) (node (lf 792728653582860428) (lf 963864884028997672) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990910679573217476) (lf 8486466149786613104704) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2023651) (lf 16846225598) (lf 2023651) (lf 2023651))) (node (node (lf 3288604689) (lf 1008906378532012043) (lf 3288604689) (lf 3288604689)) (node (lf 12349374612) (lf 136347495776296) (lf 12349374612) (lf 12349374612)) (node (lf 121510733373595) (lf 8486484175180238897236) (lf 121510733373595) (lf 121510733373595)) (node (lf 17248821441) (lf 8191327221019652587528) (lf 17248821441) (lf 17248821441))) (node (node (lf 972878684649324680) (lf 1117010363385823243) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 5570650179) (lf 9150666019036560490540) (lf 5570650179) (lf 5570650179)) (node (lf 15369789603) (lf 16845881461) (lf 15369789603) (lf 15369789603)) (node (lf 3244331) (lf 8191237155624174780436) (lf 3244331) (lf 3244331))) (node (node (lf 15369347237) (lf 116558702215226) (lf 15369347237) (lf 15369347237)) (node (lf 981897982089117834) (lf 105560230330426) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 893035) (lf 138000118136864) (lf 893035) (lf 893035)) (node (lf 3318163) (lf 7305703377987562766374) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286739) (lf 3285391) (lf 855780697632538666) (lf 286739)) (node (lf 22542605918217) (lf 117658213859400) (lf 22542605918217) (lf 22542605918217)) (node (lf 1827023) (lf 1026938369496236090) (lf 1827023) (lf 1827023)) (node (lf 7584210991) (lf 101166210785318) (lf 7584210991) (lf 7584210991))) (node (node (lf 1663115) (lf 94560953106439) (lf 127556637933638) (lf 1663115)) (node (lf 16040452263) (lf 105557948629032) (lf 16040452263) (lf 16040452263)) (node (lf 118211661586583) (lf 1116998268758081600) (lf 118211661586583) (lf 118211661586583)) (node (lf 974903) (lf 7453115184498247565320) (lf 974903) (lf 974903))) (node (node (lf 12013756563) (lf 7114014731) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 864785691287486508) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101304989) (lf 8412724221582542372950) (lf 15101304989) (lf 15101304989)) (node (lf 3260681) (lf 855768600991186956) (lf 3260681) (lf 3260681))) (node (node (lf 990878240020267148) (lf 126453166194790) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042054213) (lf 981884780365283382) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 137998104789004) (lf 1892455) (lf 1892455)) (node (lf 3506491) (lf 828753601236353050) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597587) (lf 3473785) (lf 891813893100847152) (lf 1597587)) (node (lf 95669055742090) (lf 981902376980660310) (lf 95669055742090) (lf 95669055742090)) (node (lf 1728595) (lf 125351439925306) (lf 1728595) (lf 1728595)) (node (lf 202317723713644) (lf 1130525563669954602) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 253963) (lf 136348770959400) (lf 1044957172494745668) (lf 253963)) (node (lf 132503030849709) (lf 136347495497768) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769431) (lf 1117010363385823304) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956185273) (lf 828752500516749320) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537312389) (lf 1035933474257109003) (lf 10537312389) (lf 10537312389)) (node (lf 1414162721943142426) (lf 1080958476085690412) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025162911) (lf 1008926170412744794) (lf 123710025162911) (lf 123710025162911)) (node (lf 3162391) (lf 909828289194442764) (lf 3162391) (lf 3162391))) (node (node (lf 53330676293649) (lf 125354795368488) (lf 53330676293649) (lf 53330676293649)) (node (lf 98530627489893313900199942) (lf 8265105215404137693238) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 137998775877654) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424585) (lf 108864402407456) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13221568645) (lf 3473791) (lf 1071984266475061296) (lf 13221568645)) (node (lf 90673421238057828838834188) (lf 1117015863360159840) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 51132995625029) (lf 1116998268757803072) (lf 51132995625029) (lf 51132995625029)) (node (lf 974965) (lf 138001998348358) (lf 974965) (lf 974965))) (node (node (lf 1433735) (lf 1035922481624170540) (lf 1433735) (lf 1433735)) (node (lf 1499315) (lf 1035947767908483112) (lf 1499315) (lf 1499315)) (node (lf 16711885013) (lf 1117019159478976584) (lf 16711885013) (lf 16711885013)) (node (lf 2105565) (lf 127555697967112) (lf 2105565) (lf 2105565))) (node (node (lf 12416376981) (lf 136348770959432) (lf 12416376981) (lf 12416376981)) (node (lf 106115691389105) (lf 981879283881033772) (lf 106115691389105) (lf 106115691389105)) (node (lf 17248821471) (lf 1080987063388291168) (lf 17248821471) (lf 17248821471)) (node (lf 3195173) (lf 7305658332095684329492) (lf 3195173) (lf 3195173))) (node (node (lf 12013854883) (lf 100066027585590) (lf 12013854883) (lf 12013854883)) (node (lf 1477229061188665412) (lf 8855464076158700388406) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 136355549880550) (lf 1130496975293464602) (lf 136355549880550) (lf 136355549880550)) (node (lf 3490135) (lf 7969786163542802956324) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1630343) (lf 116558702215179) (lf 127556637884486) (lf 1630343)) (node (lf 1062946280693858444) (lf 1080958476085461032) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 990910679573102740) (lf 8265123235300205346880) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2056403) (lf 1130534361507938372) (lf 2056403) (lf 2056403))) (node (node (lf 11879456905) (lf 1116992771199516683) (lf 11879456905) (lf 11879456905)) (node (lf 1396180759362289686) (lf 819749695013699628) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 9224371956933029675210) (lf 8412724220483030745172) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195139) (lf 5682263784414951669772) (lf 3195139) (lf 3195139))) (node (node (lf 50031738740763) (lf 1035947770123173978) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161584323) (lf 963870381587251254) (lf 14161584323) (lf 14161584323)) (node (lf 13134604257418382426180) (lf 137997836353544) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3375405) (lf 1044943975133790228) (lf 3375405) (lf 3375405))) (node (node (lf 30239321546787) (lf 125354795368506) (lf 30239321546787) (lf 30239321546787)) (node (lf 6241689613) (lf 117653516124218) (lf 6241689613) (lf 6241689613)) (node (lf 7584194605) (lf 138001997414432) (lf 7584194605) (lf 7584194605)) (node (lf 3514795) (lf 909828290939273254) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1106053) (lf 3441009) (lf 104465954062378) (lf 1106053)) (node (lf 1333088032240467976) (lf 126454307012680) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 16040714443) (lf 1117010363385823290) (lf 16040714443) (lf 16040714443)) (node (lf 7449960495) (lf 1130514568285077542) (lf 7449960495) (lf 7449960495))) (node (node (lf 95118293082253) (lf 9060286504) (lf 127556906369098) (lf 95118293082253)) (node (lf 35737416622121) (lf 1008911876090232872) (lf 35737416622121) (lf 35737416622121)) (node (lf 135804116066455) (lf 1008922871206674504) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130791) (lf 6124985639985762959368) (lf 16712130791) (lf 16712130791))) (node (node (lf 151734014066692) (lf 136347495383051) (lf 151734014066692) (lf 151734014066692)) (node (lf 12953526455) (lf 8265006130714777223212) (lf 12953526455) (lf 12953526455)) (node (lf 53332690034775) (lf 9150593984532266614870) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244301) (lf 828753600296828940) (lf 3244301) (lf 3244301))) (node (node (lf 2214846487) (lf 1117019160754192486) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182403) (lf 100062672257078) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400238163494748198) (lf 792710508083281932) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3408193) (lf 909831588668850202) (lf 3408193) (lf 3408193)))) (node (node (node (lf 872488965) (lf 3219847) (lf 1071957878195994672) (lf 872488965)) (node (lf 26941055131685) (lf 1080981568782991446) (lf 26941055131685) (lf 26941055131685)) (node (lf 102157552558725185994768402) (lf 1117019159478976570) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194345) (lf 138001058758704) (lf 16175194345) (lf 16175194345))) (node (node (lf 647199) (lf 864785690750451719) (lf 8781560015069509140550) (lf 647199)) (node (lf 132503030833297) (lf 1026937269984591912) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426865737) (lf 1117012562409111624) (lf 66526426865737) (lf 66526426865737)) (node (lf 1153058410315055288) (lf 7231871349203642138632) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10256632915856606773254) (lf 1116998268757737483) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691372703) (lf 8412670155297269645356) (lf 106115691372703) (lf 106115691372703)) (node (lf 1008928926440472734) (lf 1026940568922259546) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3293463) (lf 891817189219811340) (lf 3293463) (lf 3293463))) (node (node (lf 10625756967207516225552) (lf 819749700650844204) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 98531217821735768159698950) (lf 9150548930943806783542) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8781695141208057757862) (lf 1130500273559961622) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375437) (lf 127556502716448) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11074183301) (lf 94568469331979) (lf 118760007991384) (lf 11074183301)) (node (lf 130304007577771) (lf 1117018062383415396) (lf 130304007577771) (lf 130304007577771)) (node (lf 102762974726248130400632900) (lf 8412670166292385923136) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974947) (lf 130854232694894) (lf 974947) (lf 974947))) (node (node (lf 1695919) (lf 100064886734902) (lf 1695919) (lf 1695919)) (node (lf 12282388627) (lf 1035951066443415592) (lf 12282388627) (lf 12282388627)) (node (lf 51133398278171) (lf 8043744303011894837332) (lf 51133398278171) (lf 51133398278171)) (node (lf 25636552814) (lf 7969876220142187741192) (lf 25636552814) (lf 25636552814))) (node (node (lf 14564139159) (lf 1026937272333533268) (lf 14564139159) (lf 14564139159)) (node (lf 140750441922744) (lf 1008900881645305900) (lf 140750441922744) (lf 140750441922744)) (node (lf 1859683) (lf 1080989262411546724) (lf 1859683) (lf 1859683)) (node (lf 3260711) (lf 7305703368091958116372) (lf 3260711) (lf 3260711))) (node (node (lf 1351717) (lf 963870386285101110) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 1116992771199942710) (lf 1663051) (lf 1663051)) (node (lf 13355938164705535475786) (lf 1130511268944838682) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3359067) (lf 7969876235535350530084) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9740205138888510980100) (lf 123155772399712) (lf 999917876880851032) (lf 9740205138888510980100)) (node (lf 7449485359) (lf 1026920777309929512) (lf 7449485359) (lf 7449485359)) (node (lf 48934106488855) (lf 8855419045659984740416) (lf 48934106488855) (lf 48934106488855)) (node (lf 1728691) (lf 1130534361642156102) (lf 1728691) (lf 1728691))) (node (node (lf 1543675923) (lf 116553870163979) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091735) (lf 8855256905078282829868) (lf 105015777091735) (lf 105015777091735)) (node (lf 9224371956382669815962) (lf 9150593983432754987092) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260675) (lf 6272559594774731063308) (lf 3260675) (lf 3260675))) (node (node (lf 120407060603027) (lf 119856096428122) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235342531) (lf 100062672142390) (lf 15235342531) (lf 15235342531)) (node (lf 128108474425541) (lf 1130500272620437512) (lf 128108474425541) (lf 128108474425541)) (node (lf 3178801) (lf 891795194289324054) (lf 3178801) (lf 3178801))) (node (node (lf 88859811084653856798556166) (lf 136349911810106) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1495254456089526284) (lf 126450682888250) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 16175177957) (lf 138004682096672) (lf 16175177957) (lf 16175177957)) (node (lf 3457381) (lf 1071957877524906022) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 909831589742592042) (lf 1597573)) (node (lf 58827026571307) (lf 963886878959517780) (lf 58827026571307) (lf 58827026571307)) (node (lf 16175079631) (lf 119853881704506) (lf 16175079631) (lf 16175079631)) (node (lf 131957436235982) (lf 1130534359494672422) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 774698310208405636) (lf 126450682626059) (lf 130857454518382) (lf 774698310208405636)) (node (lf 35737416572945) (lf 116553870278696) (lf 35737416572945) (lf 35737416572945)) (node (lf 9076770979996205891734) (lf 1080980466318344264) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781943) (lf 7969660047360073564168) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312403) (lf 105557948629003) (lf 10537312403) (lf 10537312403)) (node (lf 16711688377) (lf 8855301941074556616748) (lf 16711688377) (lf 16711688377)) (node (lf 53332690001951) (lf 1035945569153761366) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211535) (lf 7453250294686092181516) (lf 3211535) (lf 3211535))) (node (node (lf 6375596055) (lf 1117024657037197323) (lf 6375596055) (lf 6375596055)) (node (lf 125357547602052) (lf 8043735279319965663286) (lf 125357547602052) (lf 125357547602052)) (node (lf 131407277777095) (lf 1130522263121756172) (lf 131407277777095) (lf 131407277777095)) (node (lf 3547567) (lf 891802890870751264) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3441021) (lf 7969876242132420296752) (lf 1409392645)) (node (lf 33538124898317) (lf 1035947771532460122) (lf 33538124898317) (lf 33538124898317)) (node (lf 14295916691) (lf 954868679756546112) (lf 14295916691) (lf 14295916691)) (node (lf 16175177961) (lf 1130512369932877872) (lf 16175177961) (lf 16175177961))) (node (node (lf 1187975) (lf 94567328710700) (lf 8781650087062056714310) (lf 1187975)) (node (lf 1080961229026328720) (lf 1117009263874179112) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 123709622509781) (lf 1080987063388209224) (lf 123709622509781) (lf 123709622509781)) (node (lf 893021) (lf 828759097586614280) (lf 893021) (lf 893021))) (node (node (lf 84023517546408279781031942) (lf 123154362794056) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105565935485086) (lf 8043744281021662281772) (lf 105565935485086) (lf 105565935485086)) (node (lf 53332690051105) (lf 8855473103149164445786) (lf 53332690051105) (lf 53332690051105)) (node (lf 3244315) (lf 1044942875085275148) (lf 3244315) (lf 3244315))) (node (node (lf 6644080675) (lf 954857689472204844) (lf 6644080675) (lf 6644080675)) (node (lf 1035941177349128326) (lf 8855419040162426601526) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132506789404901) (lf 1130512368188047382) (lf 132506789404901) (lf 132506789404901)) (node (lf 3490125) (lf 130857453862944) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1105927) (lf 10469457931) (lf 891820490707484740) (lf 1105927)) (node (lf 97318390243469) (lf 1117024659453182064) (lf 97318390243469) (lf 97318390243469)) (node (lf 117112149942421) (lf 9150539929242110165056) (lf 117112149942421) (lf 117112149942421)) (node (lf 811059) (lf 111063426048074) (lf 811059) (lf 811059))) (node (node (lf 2214731789) (lf 100060390408203) (lf 2214731789) (lf 2214731789)) (node (lf 12349489316) (lf 126450951569448) (lf 12349489316) (lf 12349489316)) (node (lf 12765570287955625000986) (lf 8855401042256591503444) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 17249018081) (lf 8191246156226359771144) (lf 17249018081) (lf 17249018081))) (node (node (lf 14564139145) (lf 981902375571374166) (lf 14564139145) (lf 14564139145)) (node (lf 4765294659) (lf 9150611975841031946284) (lf 4765294659) (lf 4765294659)) (node (lf 7181492323) (lf 9150666050922397696102) (lf 7181492323) (lf 7181492323)) (node (lf 3457321) (lf 882809990501924884) (lf 3457321) (lf 3457321))) (node (node (lf 11611185315) (lf 100066027978806) (lf 11611185315) (lf 11611185315)) (node (lf 981897982089117834) (lf 963875879145439290) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13355938164155175485482) (lf 138004279803930) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3490139) (lf 7969903257133114802212) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1138699) (lf 10469851147) (lf 1071978769453793374) (lf 1138699)) (node (lf 11879702699) (lf 105557411708968) (lf 11879702699) (lf 11879702699)) (node (lf 103367511405016791359471638) (lf 1008911876761583680) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 958549) (lf 1130534361910591562) (lf 958549) (lf 958549))) (node (node (lf 5570256915) (lf 119856096297018) (lf 5570256915) (lf 5570256915)) (node (lf 105015642742935) (lf 963864884029112364) (lf 105015642742935) (lf 105015642742935)) (node (lf 761947) (lf 9150621005030519259220) (lf 761947) (lf 761947)) (node (lf 3449251) (lf 7231790286609372577804) (lf 3449251) (lf 3449251))) (node (node (lf 981870491076804746) (lf 123152416636939) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1613893) (lf 7896071254737473241142) (lf 1613893) (lf 1613893)) (node (lf 130307766132901) (lf 1130514566271811592) (lf 130307766132901) (lf 130307766132901)) (node (lf 3359031) (lf 7305703369191469744150) (lf 3359031) (lf 3359031))) (node (node (lf 127005875298467) (lf 981890282352754752) (lf 127005875298467) (lf 127005875298467)) (node (lf 5302214727) (lf 963886874261880890) (lf 5302214727) (lf 5302214727)) (node (lf 62129856929895) (lf 138001058660388) (lf 62129856929895) (lf 62129856929895)) (node (lf 3408231) (lf 8191237165519779430438) (lf 3408231) (lf 3408231)))))))
set_option maxRecDepth 524288 in
private def p38510 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x486e72c91fd240a38da904c08f240f102c06c5205a3ca46cc146806d0d961af417a83430406031c06a81930356068c01881b9038a06341f39205240e37446cc8dfd1c42391472184db047a270a903c063242a482490d9207046e08e46c8521b84ee37c46ed8e7b01ce10248e652098d96063435e8d951bf6373c7158e2f0482136c4e15205834e031c8d992051b6947f6146806d23fa0714904828d1cb21b1c90d81930356069c0d1835b06760ba49115227a43e02ea37cc6f9017548964128732a44702248fd9215241a38da910ca990c022a6a906c2771b7237ac6e9806301f6039c09b920d243f1ccc90ec8250e411be637c8722a4370a34363918a8efb1bec3be5219800e0ec290bc5d51b81485604180851b9d484e6e7819b1b69480e41a872ea3fb47f4146806d0ce2480c10151cd80c64732908c075234302ec8d08708a41f11e409f520d9b72394c03184090175482e146806d24130bd41014741901e1d02903c27b010a1af420185d5169e089c3b286f10e3e02ec0738dc909b637ca902c02d1cde00c435e80d50356069c1f38db71b6236b46e08dc3046e175426d8b4ea3fb19c48fe920385ea0b7a900c2210c222a1a8ffca6d0c2229aa8fec01d0d920a3404491fb04d2466404f51fb839a08ca8fcc345036147de1a791f585ea0cea8f9c2e9068a47aa37cc6f90e6a04da8f8c27500ca02ec8d38721068a1bd419d875505d207d28f7c34505d20cea8f6c19b026d47ae152913503e947a641a8750a3cf20dc39e51e58d9209ac137808d0512478e0e382328f4320d43d051e1906e1c7a8efc6ed23bb1d0c0d951af81f6018c8d751db81ce475a8c6c6c72319476619f80d9068a0ff48ebc1b1017646843a151d58d7a022c0be51d38ce21994035806d061646728e8c0c10575473e376870900e9473607d80bb235f1c7438f87210dda1bc437a87430e7a1ccc0d981750a2e04e2737c1a3230d0eae10880e7235e01940d887430e8e1bb437a871d0ea21c3405d81f700f601d42c783ab007a39dc2998e6ea3971cd44078756a39304dc03a91c78e5e20d438451c5863a0cea8e1c1b1022e47063a291bf906e1caa72cd1bf063a39628dfc33b062639628d9c08d236546f637d8758a3770cc436251b9909646de41e8806a36b1d6405d86fb0e4946a635e91a8a3670a2411751b18dea1cb408b51af83261af40ca81971bc2371c8d6c08b235146ae0e081f4a35304240c051a7854a469605d91a38eee468641a871ca33f1af420284011cee44f473f519d819a033c1a1519b898e12728ccc0c101860d0a8cbc06d051a46560e28202a3270c5435a519180da0a340e28204a31f213c40cc6310e031c0440c518d818603bc8c5c35b067d438e34186d721c61a9219ec06f06d60cf28c4c04f2205461e35e918581160602872c68321c90cf63378665077e0f0420c849c86770cf4069833aa3070a44314918181aa0cfa3c2c4b90fd51c163828784a2ff130435b41d1839e074433c47038e0620c28bec795069545ee0a3830aa2f31a0c36c5151a2a21e1a37fc82b0dfe1e641a446918d220eb423e5177859e0b828bac69b062a1ada8b9c69b0dc20c6435b514f8dba453a8b8c1c900651c1e3838794a2df10e4260915ca2db1a3c36c516b86960bbc8b4c7950eff21243bf516786420b828b2c5450f8a20f43f45163824e062a8b0c4390986457e288915d824e11a28adc31d025a0b828acc69909921b848abc31f0d6d208e41186628f8f20b43e3515585c2015c0f551538fbe1fbc3c747d790921f5a8a8c849104d453e2e186b2a29b1bfc3c182ee8f9b21243e6514b85720ac406c51498daa18bc423884910251fae3528545085b20ac41687ea8847108c062842ca28f1a3c17651458cfe12a42188456a287006c017839ca28302340e3913f851208b289ec08f08260dcc1f3513b8dbe1aea89cc6df0dc6174289bc2a7226b1d4441a8776a26703040628534a26301bc1df869d077944be3d3912d901e1cd2895c3bf0b37166c2d18678a253032c0688032a24f19f42ba91258d8a1fd4416883e839307240e5867889371a7424d806f08260efa891c06f08260ef2890c41d01b1447e083844aa23b199c339849ca2371b8435d51198d2e1ae288bc36f06e20b6c33c5115881e10aa889c069222303bc03e510f80d201f2886c2850c4d442e332849d1825128625086690935153e2a785490da544266bf84db1b05441e24e849b0d3a14ca882c08f06da0f7a299c40d00de0dac1df45318a660354298510380d203c403e510180d210341df43df88160f7a87fc40d077943f63628349107620f43cb50fb83d2078c01950f989fe0f6c2f384dd0d8a1f5c87bc849107143d6145822e8457073411550f38cf61a9c2b890f190521fce41e87f2a1df0924362877310362102876c6770cd206840d18308a1d713fc1ed84e2a1d313ec26f50e78cf61a0c2de85fd21cb1a9c36b90e3904e43864248846a1bf1b7c18d90dd89a21ada68ad0dd19ea12ac68a50dd895e12d466f50db8cf61a243544a0994120cc44fa50d9887a10fc01950d785920cc419350d5839a0a1c10550d389f6145c21a84dca1a317b428183f2a19f433c25784b11889433e62084b918c543368668b8d09722eba866c4af09622e42865cc6d190612b462750c9853a17bc12450c783e60852352c67b0d49) (ReplayFast.packedGroup 6 0x31fa952c671254923a603f8e0c8fb30c7416f478790961aa641e87d88c5b0c7423dc6710c5a3932166c34506620cec54c8d67026a393416682c906521e1c3c888490f3e209c429847b06421aa2415c2a106911aa68b686bd1a8a199433785150a461464693919b1aa111ee34486a6859b1af45de88e908f60d1419d8a99026a359c19886650cde4ad45eb868325720ca419581c3059a4af43cc879d105a1e7c41588530d5245e425285150a4612745da52bd80c60d241a58299052e065c1138137257748943b352b98d060d1419d8d670f0e4ade42488270d4d4ad61a292b386760c84726517da3161e1c424917ca3f720b441551bb8e4a02ea54ccdd5114b46a46dd47c5a352374a36dc83d0f8911ee23d91c50db5228e09282e08db719c4316c2e1251e374a23dc6c708f60a4c3168a99063a0d5a316cdd523522a243388665066218b48c58a790db60c22316ca8906621c1a23dcded1baa359c54486bd15a21b1c1ac8e3b15320d1c726847b046a4a7c712823b0db61e1c4248839237511ee71d8e4d068e039c6ea91a91b76065c35e8ad1114a1b2453688a31c4a09ac13991ff1b5603dc36d87910c5a1e7c429847a8db72a248c5831314f111ee36b86db0d1e11ec2929276914737548d48a89114e19c4332821b06561e443cf88530c5a39ac36b828b0d1e47ec1878a788c5b1e443cf88530fc21e1c42488390d7a2b44316840908061b6432c84e48c5b09dc6b38a890d7a2b4445288a3234a18b48ddc4ff23754ac61f38e60a55f08cc71252ad869e374a383c3490e0e1e1a955c68d0a3a1b62954d26f1cc14a9e73084031cd54a7e045929ea547068c1a1529f846208bc01680d3230d46a60d091a8a3ff022c35e91fea53b022c35e80370072366c6d591ff8206060c0bf518b85920ca2530c291082218dc31248919092211c8bc472b8e5620dc385488fa3660a4c35e86710cda19948e2918b1cb247f413b929d14c229a45368891111e47fc30086150b7a44f494f92a325424a9694782e0a54705bc93591a4a543373c2ea8ddaa53f19c48c6922305bd4a76149918b23fa47148e98e11041a08446ff8d79252e4636060918ca52f013403e518ba38a0a4c3638291252e462a94dd1091ad94a660b785271bb94a5e14891c523660a4c35e86650d8e19bc06a81930346069c0d58629242a0d6c91d85af0676128c17492971c9e394c94c8a690a46299a94cc405052e0a7c6dc8dd308f203ec93b52978d7a2c5458985231ca54a5620880d8a43709cc13a8e0aa41f018c7178e292436067c9075279880a100493c5293834e0bdc1a1529181d24942947c1031cdd4a36191831b06754a2e6f881971b814a1e9438342a4d349a46d681951b5d4a260c98de7032a065c6e791a91b69369609b80fb01ee369230cc0650e461d5c05d861903f94a0611380bb23c21d923b1c8350ec5471618991c49b234a046c88d94a50f0c4419f46f58d7a38ac89e8e288ddb019413b80bb0e421bd43aa871d0dda1ddc92091ab05d20cec1a28607055547c60468289045e08cc11a81b923e14a160e0859103f94a0e4128754a503090411c8dfaa4cf069c17b833b06860d14144926702a649aa933d1a9242a499c6f38153029e35d46d481b1246a49fe3a3927d904a1c32933c153029e499c37687090e8606c46b792351b4d499e03282770e3a1d4405d8403080e499c10886192481499e35e8d7f227a35f291ac0650422499a03fce5904ee47f493d927f00fe48d40d391a905ee373419d8de5068a06540a98d7300c2475a91ad1fd00fe49fc6d9927d032e379203fc07f010602146e68e0b034648d293fc0e71bc949f68fe8db300c6396493d827701761c7439086ed0dea1d0c3998de524e6018c35e813702720ba4238833b068a06dc29d85310a3a386a93dc6bd0806101c93cce17227a385293bc0630176487c09f527381ea03ec939527590921e1a939ce6f1b9949c606a8342a4df1af4936c08f07c549ae07380e51add49a60cb819b1b91364611b8d90a4cf00e403a52659c2e16447385263906e1c528d2d1a5054d498617491aaa4bf1af46e68ddb0b2244f46ec50f78cc61b1487b881ea4bb496436c525b8cf645e492cc6c521ee211a92bd0e10fe14956029809aa49f021c92a8065034e48bc717819d249e02ec8d38721068a1bd419d875505d207ea92ac0e71bcd493e0d3922f1c5e136c0ce808700ca46a411a86f10176036c07280e11aea365492792508de3021c032871f0e421bc437a873d0eaa07dc0078174a43b48743aa525380ca4902917c419245d44de70b8d7f2482039489b52518112012404d524f8d9605340c5524d8d960124025818ea47f102c91f52198806101c73846fb8ea21d6437686fb0e121ea490c524b8e4202ea90cd21900f1492605d83b10e42491e41287a4a48b1d643f387a8a48706e41195241838207da91fc089247b1af41f1523b8d8e19c4332830b06b60cea91cc365246f11e41db522f8d7a48ba91ad187051248ce0168232a4630a24119522f892614e2906c6bd0806101c721913d1c7d48162ea836509b60f728d4c08b235147f68fe91e523663964902920d1c45486e07a80fb1cde373a906ce5923fa481414686c7010a486c1ad833b067e0ba417f81930356068c906522d81f61be2915cae504422a2a914c075000604da911c04d221d)) (q (ReplayFast.packedGroup 6 0x4a7472281ab1c754a7606992c51c0a06ac700522981c6064c06a80d300c2472403a827504f209f4002803b1bfa07e4978858f0c5238ca8ffc0e302fa064c06991ff239209d413c8dd125e2373a8ffc17d01a60844107929c9bbb038c0be819300c21af48ff880f0e6a1d24970813d0366376c238853b227a14c46ec84791bb947fe071870f245247fa94ed2c71ba148a63ab86cb02fa063406a80c70d7a0f8c01d800501a6380c94e821124514a76071819301aa034c03091c903f209f42c78e610c5239628ffc6cb02fa0634069806100ea084410791ff1c0648a69628e42a3ff0354063923c9d0b05f40c980d5018e018435e8dcd010603ec9708733104a1cfc0ba8e8507c6385a742c4db1b4f386c0d58e1282fb068c9148e1301aa034c06386bd25d64c744528e7102f922960428081010e1c566ca821fa47e38aa0bed2eb034638940d1929d043e4c7474288a50346064c06a80d3019a031c03086bd02fa05fc016802f01ea0f9c09b8735101e1c8c3d380bb04f608147308e6b0b1e16bc91c8e5c843f01c4071926b01ba087c6f4417d80e205f497e81a302fa4c6498e8e85114a064c03080bb0e3a1c846d38835104a1c543a18733047204f48ff8de8a63309cc71d417da63a068c0c980d501a601840be821f1b4e02ec13d88471cd5369e74288a50326018438e8721106a20943a18733026e04f407b8da723ff14740d951f986260c226d3cd8f23fe369a10fc16d25a2035406980e31b1e48fc98c8df082fb4bac0b692d10346064c03086cb0d8e024406e81910e2a08d410f823d01761c7441a874302fa47e498fc2dd06ad1c5606e931d1d0a22940d1819301aa033403080930e2e1c5441288370e661c7c09e80bb08e211e413d8e5d1cd616bc1e1531d834a068c73252fb81aa034c1ff84031ce63a0c93cc5af0c513a1674281a505d248a470d92eb1c5e05b496880d501a6033406386bd04063a04018930f07ce3a0c2ea8e7a9d0b48a40d18e851c25467e35e92789d0b035406980c70d7a3a14738c401081210148cf86290b5e0f8c7384e85a5d622940d18e850f4a1e9c412880f0e421cd471292fb04f639ac98dd30f1ccd4c662ea92b1908e37da742ce8505d2068c06a80d3019a031c35e820300624ac2742d2eb05d222940b692d101a603340308e850baa0824718858f0b4e48e4714519581a603348ca4e8585d2229406980cd00c208242c79239263239dc2d38e84a63316bc9878e74a62f084c703531587920ec2989c58f04094c466e2930f81aa034c2d08628a453068c8d492291b754bf6071926b1bd148a691481a325fa084471d524381a6031c8d581f5246f490c6f351c980c21c443f3875903ea003c00291c8a45348dc97e471180c21c4439b9228a61b10248cf521da43a07ea91bc16d25a2068c10792371c024c147334df59bea18e46fb530b9be244f46f75237841e0d1491b4de39bce4ba46f153098182034c07180dd1bc637d46c7825f260f192415f5237a46e05b496881a50346064c06a80d300c237b470080e325d2389497b880f0e9206c291bc16d25a206940d1819301aa034c06380610d7a229497e8ded1cca084410781f103e6038c71d8e011cce4ba471280850c92189473584090baa02ec7308721227a0f9c4128e5d06ba1e9491b5305a5d2389406a80c101a6031c35e82c30c7239ac2ea930387c63982452c1a311494c069788d8aa5ff1af420084051b8244f46df52fd8346034c030929d1bda038c03a87090e1620d441b871d0e5e1c5497d80b104ea09e471d8e25253e4bc411a80931b354bee0d18ded01c60694732819300c21af497d8dab01ee04e423c8e5d227a3984043840101754bee0d18ded01c60694732819301aa031c03091ff1b36020405d840125f348f473051f98326030406986c904da378c8fc82baa5ef09e40e080850e461d5c05d81fd0b1e184c314919f1d054a8e14192a2a3c7489439f51e1802a02ec8f086ee9bfb37f4710808d23c54bd617b862ca5d3071c97452f387ce390a3d5c7930f55387e13880eb25e2382c13d8e131c3e0d3c31c82c2a5e3022412a822ea5df18e431252ed8e3e02ea6d2c6bd1b4a04dc04580f502fd4bae04692b8a5d302341298230a5cf49fc0d852e5838a482a971d27d0e2d4b8607d8136a5bf01b423d52dd83460a0c19f4225810a089296dd2b5042a1d7c41752b58cf64ad296cc61d0cda199496c417d81161b2c35e828105760304075817d230e040c0c852d9881a16ca96bc33106914b56364826f04da4b4e13f8232a5a30b34961807106264b3e8d486710cca05849478308a59b212c3c4c83d0f114b2e03080e3032e06c409b92250e8d4b26146833e8e371dac3f3871aa58f372c962c0eb04be0aea961c2cd0626374a92ac08924a94b06365818b14b94956075825f24a94afe8fd8798a57b075c17252b9839a0a1c11952b78502080a8cdc6a722171b14414883d10751d7e40d875e9acf006c024819102fd211e31e86248e071c0c3e5447b85024652166c2cd08f518b61a7833a859b1af41668c1f0cde471454c8d67026a0c8461d92b5104e212442391790a2a148c28c8c132216131c61442cd859a466c3168b86a56b1a0c353519b859a18b419d8e4d153204d46b3868f0642323c8cd851522f24adc423519b8d7a31d4332866f1cca148c28c8c692336) (q (ReplayFast.packedGroup 6 0x18942c792291c3a09d48ff4e1da36a07da6e2c07f1c12370c97f8db31b2605f46d6808303260354069806104f238746e386290c4a163c6e281f70eb21f9c39280bb245303948ffc63d1b6d37161088db71bc6371270ec07f1b6609e47048dc325fe05f46d680830326018470e8dc109b617546d780e301761c7c41b873d0f6646be1ee801102e938760be8dad0106064c06a80c700c21af489e83e71b7e0d741b685911b7a0f241d887a5104a1c8405d80e31b5d382603f81ab1beb06a46dd4de381aa034c9774d9381a6031c0dc81c1046636d20f7c6bd0806101c985407f80fe07bc6f646098baa38920f7c0d300fe37fc6f98d9303de05f406a8dc91bc618246fa827504f209f46f48de71bee46cc15a86249beb05f46e480830326035406980c700c237ac1a78de901ca37d46fb86290c4a163c31582ab0ef220943aa81f7248248da6facde9081247c43768de69bc705f46e480830326030406980610422083c6f58de91bc618b41a78df49b2701fc0be8dff1b2637226ffc1ab1bd9364e041834503de01fc0c980c101a601846f98d930422083c6ff833b1bd2378c6fac2e905864c2413c8df5081248b26ffc1930182034c0308e851c76380473382bb05864ba49628639260a08d47128d9b1cd609e406e84092501364e03f83450c1237b23bdc13108d9184e41e88210cc518260f7807f01aa034c19d82e90c1209d413e92b11bd11826030819324861d643f3873725c10eae32482c283f31ccc97041ef9bca01fe3098d9303de01fc0fc82e90c5a38420fcc6131b2607bc93992ca80ff364c30981ef026a383491d807f03e3298470e41ef8356038c0be819301aa031c03086bd03f237fc70491af0e8e1d24412880f0de61c3439987550e461dec1d58075042207c40f78dd11c8a020c07d80bb002a10041ae92f28757038c0c980d500c200040018139075608440f88e45017610049378e42875711c406a80d3019a01841d58dfd1c8a09e492084790b1e0f0c71f43ab800a0004071819301aa034c0308275055602ec0fb862b0c1218941d551af81c6064c0d84e0981c6064c97391c89bff07e417481ab01c605f40c980d5019a01843168dd31ca6020c07d8e091bfe00ec0dd91c90e1220d4375872f002a04e41ae847108f20ef47274e0982fa374c04180e303260354063806125d2388c8d782790176100491e8e5083f305f40c986191c1237446e9834f03f14726030820f007601d26c9c61302fa364c6ea8e0981f64b2a6c9c6131b26384a6eed27d0ef1369e07d80831b4e05ca6c9c17d01c6064c06a80d3019a018436586c71baa3a1404180fb1c12062c0c68ddd036201441ac87470e924bc4412880f1c4a1bcc38687330e4609e409c80bb08e2364c03b801507520d741de8e5c9b270304063803b1c02097c04f4613868a184c174833b1b263774704ce0902fa375407d8135035a038c0c980610d7a47fc03b8709106a1cbc09c84710a6214ec8e451ff8182031c01a8037013a366a8e4c0e30326467e03080770e1a20943a381b29d0b034c06381b903824aba704c13502fa06b435e8e091cb60f241e68e5d1cc6120c2a585309c1305f46ea80fb026a06b4071819301aa03040308e0902721cbc41a87431c3f387c0d94e0981aa033435e84710a62152c73184771d0a39726eec17d05d20cec6ea80fb026a06b4071819301aa033403086bd1c1206cc3a388250e1a1ccc6ee813908e214c42a58e6308ee0f3472e8e5b1d0b0dac1de4e1f8a761092704c53b1bf7035406084249bbb1b2c0be818d05d20cec09a81ad0a2a038c030807700f600ec108929d1c75369e35e873f0e7a209441b87330e8a04e46ccc1b308e214ec2984d93868a184c174833b1c25184e1a280e302fa064c06080d300c237740fc8dcd01064b843978735106a203c38987090e46184c05d8d991bf200ec03a82131c3a383470882bb1c3e08d40498d929b33038c06080c700c2366403a8035006e364c92a809b1c1a096490d4d9982fa3734041834501c6030406982971c1a495415d8d93046a1c4601b80928c27467c6d341f982fa064c06a80c101a6031c35e86190c26374496881f91b964ba41618ddf0c7237841f192a083f3038c0be819301aa034c030820f03764724388827d0fce37843ac81f88c27064c30c8dfb01c6018404192e10e5e1cd441a880f0e121c8c3ab86131b323a1401b820f00e91866071821104ea4722309c06103264b8439a880f0eae1cbc41a87090e2637ec07180d501a6184c30c91c900ea09f4002803b1c1207e60fc8e078b1e18a230cc0e30182034c030820f05760b0c11a91ff0c3209f470486391c624ba470351ff8106034c06381b9000a08cc0498d948c33020c0c9875701aa034c0fe858f0c521864704ce3325d23822309c06103264b8439a880f0ed21d5c391808301c6035406080d3038209e405d81fd0b1e0aec3148235044e4bdc30981ab1cd537ee07181930182034c03091ff01064b843978735106a203c38487230eae1da49148211041e3a1497882bb05864b1411a8dfb1c0e070413c8639044e02ec0fe86131c113a160c980d501a637f40e08279017607f4906858f0c52392a6eec34502fa1b2c0c68e8523fe020c365817d031a01840c991ff25c21cbc41a87090e6a203c3ab9229041e084439988250e7e03ec6ee817509b6) (ReplayFast.packedGroup 6 0x18491b8da30175369e6fa9205032601846de81ab1bfe369c6dd4dbda40a4554724817d00fe4bac90a819300c206b472c8dbd017609ec71380fb1b6937d690291551c9205f403f92eb242a064c0308df51b4602ec9219237874e1af4332866f094606b491b8e589b4748140fc817d00fe4bac90a81930e3e20dc39e817501f6368c6dd4df5a40a4554724817d00fe4bac90a819300c205c46fa80bb1c4e490e0d591ef9c4a09ec7354e2780fe4bac0be819301aa031c03086bd035a396413d8db51c5e11e426d922b1c561cd41f3880f06ba0db43d383af0792389a6fac1930d7a1c743908835104a1d0c3998dbd0a2a06ac6cccdff1bea36649154dbd8e422094399871d106a1d0c90281f900fe05f40c98061035a47dc6f58dbd239f06c48f792e09b7b48148aa807f01aa034c06680c70d7a370c26d8dc107ce473c1b68dbca40b4554724817d00fe4bac90a819300c204d40d38df51c4a39ac13d80bb0e3e20dc3d9923d240a398291ec17d00fe4bac90a9155032601847248e6b1c4a09ec05d80d501a6033406386bd07ce473c1b68e5aa46f09ec6da8e2f08f2185c685522da2aa392403f817d01aa034c06680c70d7a48841f391cf06da375a915c061027148a606a80c1018e1af41f1809d1b3a136c6d0522180fe4bac0be9219a5a24a846f051ff8baa0f728e7c721104a1e941ae803100c20f2498983b0a32b0ba410151559c92101c742ce591cd539260fc80d501a6211a6e5d1f71ca5368e8fb8db883f301fc0fc8e3b23fa4c3c724470da27a39ea0fcc07f25d6035406980c70d7a1b1c36481f90c4a47f41ac91f51b46372c38682a11cd638947268e671d0a00c40e283e704d239842ea8a6c9d0b01fc0be8dd525d648540c980d3019a018410282030b4e0ba417c8e5d1b76101c916470d83f201fc06a80d30c4a47f436383591b46372c97591f502fa01fc9759215032601846ea8e6b0c1a02ec38691a69b9703540698625053a0a6c9108e6a9b471b1c03f80d501a607e431291fd06b24bac6d18dcb17d232341108e249b974bac14c922b1c49368e03f92eb01aa034c0fc862523fa47d406a8e6b1b46100c9544da382fa375403f92eb242a064c03091a501761c3610987211c0247fc41291951b761ccc17492e083f305f403f92eb242a064c06980cd00c21b1c3648dcb1b4647f432691f50e1a09a413581c5247e081410185a705d239c405d8721104a37540fc8df49ce3486473b83ff1cfd37d66fa8e648e1b18ac03f92eb0e1a39c273ac07f0ef34bac712470d80c200ec10980750e1a20943bc82a7046e3892738c07f02fa39c40d48e0100fe034c06686710cca07148fc82029ce3034c06681ad22aa38126d8c71d0175368e03f930f1b464c5c72a83132329368e6d88e71047201fc98780d501a618a42d7862b02fa4bac90a819300c239d47428da307fe48fc73e4e7180fe4c3c8e74db180fe4c3c9758e310d9201fc975922904d648fc6e5862b04e636c40d58e709b6301fc06a80d30c5216bc987817d25d648540c980611b6239cc73d83ff234948a64478e71a63601fa6e5c07f01aa034c06386bd1ce21454315817d00fe4bac90a819301a603340308dcb23fa06b48fa9229042647fa8aac671038a081410185bf05f245528ffd1ff1c0148a697591a3038a080c17c8e4c9b9714540be807f25d648540c98061261e36c46e581ad23ea468c8ffce4d05f246528fad3191c49468e8d28e25046e38026e5c51500fe4c3c6d8817d25d648540c98061234647d41a291ff04e6372c05d51ff80fe473e9758e30a34701fc0d392eb0d8e0d6c19d82e9234609cc71151a382fa01fc97592150326018405d8721104a1ccc98892e11ba53a169758e3104e602ec38e88350eee0aac733834523ea39526d8c07f02fa4c5c72a919505f20bd40d6407f9b62069c03f8e129c1348546e781c11c39378e8e7871c9b97468c15547119c92167c71f407f9b96035406987110c52163c6d881a71c1201fc0c98061153237b47428e650106038c8da8e1d0422378a8dac6bd080210147308dfda27a39726e5c7111b62069c6e582751bc738ec6f18e669b9736c40d38e128e2336c40d387111b1b39ac13e8e128e2336c40d38e6b1b62069c7048e65236a36c40d387111b1a372c70980d3245247fc108820f1bf948a60d38e84a3ff10240c98061010602ec38e88350eee069c70e80d3018e389471d822f046a181c1534dcb9b62069c0be8dd49b1b36c40d3817d23fe3752388c409236a05f40c980d5018e018435e871125a237346c692151b9e4a8405d85d5227a0f9c390925f1bb20d741b688251bae1e9498a4d8d82fa064c06a80d3019a031c030823325e24ba401881b91b1a372c040820f1c3a163c2c883bf1bb11c4620491b50326018404180bb23fe1c7441a87131b62069c04180d3018e389411792f1046a1c446cd51ff881246d40c98061010602ec38f88370f661cf46d881a701aa031c35e83e3010610240c98e6109b646be2ea91aea36b36c40d38dc581c637b26d8ce0900fe05f40c980d3018e01846d68db31b86020c6c992ff1b8a36d41198031038e36c410791b51b8e09f48ff8e1d01ca03749808db6a3ff0354066858f0b220efc6df51b580fe05f46d68e091b86031c06a80d31b8a36d41198db3038e36c410792ff1b26020c0c980610c52)))) (q (q (ReplayFast.packedGroup 6 0x37b26f8c66d0cca087a61ac3a70d7a05c403f8ae50a6a14e404180610cca19bc61a926f050237c47428e711cea09ec90380bb226a38cc730520782da06549348ded240b0bfc1a1513586ca0a04036847100fe018439088250f4a0edc2c78205005203cc6fb4e75a5d61af429a85390cca19bc7128e338a960d0c17f849e9be30a044234c35874e2b940b8808300fe01847028e85080e39d46fc87a5104a1c8405d8195186a37c46f68e078506389a61ac3a715ca38147428407010601fc73a806102e237e43d288250e4202ec0b7819502da1b2c1eb8c351c6602441ed818d13e537e620383a70d7a01fc29c84710a6a01846fc835d06ca3a0c9328e0707693a0e35e8e81811e0f9a73ac27104f609f46c6833f1c160d3c04680f31ce7474c06c4df9880e1af403f853908e214d403083af076e0f2c2c88df895cb103c0b84ae195c218445724e4584ee09f47064df780da0a0406c4c35874e19b43328e050b7a37c46fb8de50baa30d2719cde71c36363a702c66d0cca381270cc28f24f11c46030858f1c3a08443884e078796152c73c4807900e20f442586d49c0b0a1431286290c7216e21f1c08f082a0f8a6fcc54b1c311d36046871d106a1d341178233046a06e40e38df90076084c0ee4dcb881e14e26cec28b1c0d05f61458da282e31af47198d9d1c0a44f4739817102fa399489a87259d06372c13d8407010601840e087250b2239d470e417d81ba05f20b8ce331b3a3a0c35e8e05227a39cc2038e2f02e207d473241719b3a38bc70280e502e209fc7224e7584223912702cd9d1c0a038c6f94c358b2230d270dc27f25e138167198d9d1d0639ec2018e6503ea38bc2ea8e051b97386c6e591fc9c0b38cc6ce8e8303ea38bc041816d0e4a391410886ed25322a22392c07f050639d419f41f5810601fc030808d25720a2470d8233068609f40dc81c705d2381410781f50eb21f9c3929135017536767408d9ca2ab23a47084e81811e1af473fc40b07c5389e04786bd081603cc71383e69cd71ccc03f834305d2483c6da92931c45378e2b681ea82e3023c03f80db01ba05c41198023240d367626d8e33261a06740418e7f1b3a378c7158e61051a0a0c70192049bc7367426d91549b3b38cc26d8e7f1b3a38ac13d930d033a020c0308de30176380e0718df09bc738cc26d8e7f1b3a38ac13d819d00fe018439088250e661d547308343067e0ba47408e6b1c2d367671984db1cfe4c340ce80831b3a378c7014d9d81ca037472192f11b39481670b8e43239f0844376515585123982701c061011a4ae41198e17004600c40dc81c704fa380c1078e1d0b1e0efc9324e8180c246ac1088e51069e390a6f1c0cb1c66136c73f930d033a020c03092b90466385c0e3827d1c0602ec107803b1bc5392620b926e9c67392471984111c92189431b8e80a26b06546f94e7d84220aac89a91aa9ceb0d3c7294e6b85fe4b846d34e499c920a4406b80c909b64be2724c4db0822189431b926f1cf9368e046823300461b24046822f046603640e38da29c670a447324e27804a03626ffc237111d37169368e609b7310443368665052229841a1862905fe16e26d1c0ed04dd3686046828b046600c435e841707cd3666208866d0cca023495c828b043f189431486370b7107e631292790c7a38fa0bed23f1b4105c67178d9509b6087a03fc17101ca038c03f8de902fa47dc6f5417d9b8a05c603f817d01aa034c35e8da302e2376489e9279244105c60b88da302fa01fc97592150326035406980610d7a07e40d581a9045239246cc913d1b721cf441b871f254e02ea6dcc17501f636ea386d13d254d07e603f92eb0e1a392406980d51b4608a472c827b03f247dc711470d9c9201fc0fc8da30e1a05c40be92eb242a064c03080bb1bfe47dc0d38e5902fa01fc97592150326018405d871f106e1ecc0b886bd1c4e38cc89e8db9002203ec8ff8dc09b7338cc71386bd227a05f403f92eb242a064c03080bb0e422094399871f106e1ecc0b88db9245611c473591ff1ca139ae06a80cd06ba0ef2719cda31c9d389e03f92eb1c4537fe38f88370f661cf490a81930d7a05d40088e251cba39ac89e91ff1cc11c9e39380ba9b4f370c26d8dc082e3368c03f80d501a61af46d381ab045205c46cc913d24f24a9a6facdc7080637026ccc1ab1b463972114c77904f6397493c8e6a82e3369c0d481ab1b4605f403f92eb242a064c06a80d300c21af405d871f106e1cf43b28e5d227a49e46fa817102e6003c07d8229242e371a0b8cda70e422094399871d106a1d0c0d5851503261af40b88d989beb06ac73a4dbd8dea100c7194da79b4607e40be807f25d648540c980611b4e1c346de81ad1bea396413d80bb0e3a1c8441a88250e861ccc6ff8dc3239e37ca6ffc07f25d6368c6d3817d1b7a06b46fa8e5904f607e4386921503261af426d8dff227a37c48e68dc09bff368c0be807f25d648540c98def239a36fa6fac1f900fe05f40d691f71b46035406992791c9d36f66d181a71b791c3606a80d30d7a211c9868e7325f61c326dec6bd1cba399489e84db1cc1369e37a84db1c5d368e0be807f25d648540c980611c9245546d18de11b9e48b413d80ba9b47392403f92eb0d7a37d46d38c1f1b4606ac7128e6b247a17547304da39b4e48148aa8e4902fa01fc97592150326) (q (ReplayFast.packedGroup 6 0x1ecc3aa8d3d0fca39747098e85227a0844730924123fe163c1b08d0b8a66396a3f2cd3d1c0a020c03087111b1a02ec391880f0fca1c7441a87091b8207e4003807f1cba342c7098e2500de368c10880c31bfa14cc72d803d00f20f341e18e63084a11c4241853b0a5239926fec08d0b1e38740dc8231046a46946ccc62b084d34f6702808300c21c446c680bb0e4220943aa8dc11a7a384c74282110b22490269ec6650e2219b41d385bd1b1a38146e080070106018435e8e131c4a3a14108808d0b2234f470e81b90c0208c411a91a48e9b035c3a647119c0a07e40418d99082205f498c8e1303821c446fe417d882207e403f817d1c4938160ca8dec9b3336640fc93191b82020c03080bb1c261c8441287550822018410892410b1e37f630f8df98c6e399a6ccc3a71b3238926e0c1f9108e471471b4dbf8512368a6dbd13d1cc125de108915491d308bc712484783f238ea392cd8d1c8a396230bc0d7019608cc11781b9046a47aa304d21b04f238320fcc00700fe1af414988e900da0a0430483fd0c2e07e474280f301b218544bb461787fa0a041d38e27045239c2304c8e9050201fc90388e905024bac036800702da01fc36586bd0c2e18241a182e905fe1c9407980d90112063443a472581060184392884704f602ec39088250e6610346db46098c2e23a4140806d0526001c03f8d0b03f23a140798e270c120362685c40d1cb9211e208840d1ced1c962068e288c2f23a414092eb000e020c03f86bd074e211c1a182e905fe36fc1148e591a1603ec30b87250a7239d4238827b24ed36fe42388e900fe0a041a182ff05d24bac00384111cb2342c30b840f0e49185e1d386650cde145425186169a17211c474807f05020d0c17f92eb000e020c0308db51c4e09ec6e080bb12e61c3438f461781061af407d84791a16185c93b484791d20a049758007010601fc0308df9108e36fa6fcc8e905024bac003808300fe01842088dbfa3de02ec38f88370f6638947428e2712e63982304c6091cc136de9708dbe92e70d948ff47258e4a38ba4b7c2b5013d23a603f86710cca25bc141833f06860d3c185897311d20a0c72c930d0806389c738922f1cf525ce4b7828300fe0cfc1a791d3000e1af46db897301e6389c11480d91c2e396404689770baa382a4b9c96f000e36dc1148e59050601fc19f834f23a61af44b98e4f227a03cc72880d9011a25dc6fac5d51c4525ce6db896f050601fc19f834f23a6001c35e866d0cca0e9c7028e590b7a16444b98df181e603626f7c67b21c907d60fa8e2e9bd701fc141833f069e37aa6dbc96f00fe0a0c19f834f1b6e06546f54db7882225bc72c828300fe0cfc1a78e1100fe25bc141833f069e0d14041806104fa02ec38e88351bd61d0c0d84d8fa43a02ea4b7c00700fe1af40798d8f07fa08a4953896f1bf9363e0798007010601fc03086bd1b1e39946f6840f032a08a429c8d8d12de11c405d8e5d0e4248bc4128dbb0e6638526c7c0f3000e020c03f80610d7a06746c782291b1a3a1405d871f106e1cf43d9896f1cba01bc89e8e610c12036413f91af1c49182635e808d0c1225da4b7ce851c261af43368665074e16442de896f12e634f460e80d90c0209fc69f8e25055e08845a64d8f9c26001c35e866d0cca10342088e5d0b7a3a142c88d3d0c0234fc61ac6491ccd2b9635e83fd24da39c2474c3fd04511e963d1870d906e1eca376c08d04fe036210fc2b701b107be2c0805b073d05c66cd8e1b1c49001e03f8171000e036c07180e501ba37b46f48d8f05060cfc044834f081e39ca003c07f0d8e07bc0038c35051a0cfc1a182f506b5001e0f786bd02e201fc572853500e20a0400391f706860bfc2a58168800f0a4c572800703de0a040fc926f254e087a0f7c0070d7a05c403f8ae50a6a14ec29c847102da37c42fe870d0f4a39142a58def227a48bc934923b11d21bb40f7920d1bea03ec30c922b05d21cbc19d8835068a1d0c0db46ed8106018405d871d0e4220d441287090e6637e41448db704221bb403a8db5000604e26dbcdb71c2b03ec9154df980fe4a1a6f7c6650cde38546f78e3f093e06549338e4e8f4b1c3435e817100fe2b9429c86710cca0a0c19f8343069e45ea386cdf10bfa001c35e8e5d0e1a1e926f8cae51d0a08a461a8de59d0a36e6148807f067e1b1c943835a986b05c457286bd00fe14e429a80070a7611c472e8ded245e06546dd80fb24562a1e8ef872e84530a14423421f8452087a3d2cd8d043f001c0b886bd00fe2b9429c84710106018472e922f1b7603ec0cd816f8176487c09c400782e21af403f8ae50a7211c429a808300c230d40b7821f1d0a47f42038e3b226a37b413b83cb032a02ec38e8721106a209438487a500ee001c1d7421f874e1af40b8807f0a6a14e4332866f051e18a42d0854b093e36e4733416f986a0e9c5728171010601843368665043e3a142de84071bf239143d288250e4202ec0ca816f1bd237942c88211150d087e57283a7043e38cc1ff86bd1be2032414893029be30e9c6f8421f8cda1994138821e9c670e9c0b886bd00fe2b9429a866d0cca38cc1e591350522087a89ac54b1cc538ce61a83a702e21af403f8ae50a7211c404180611c6602ec38e8721106a209438487a5075e0d7400383651d0601e472182111c2d38ce0ca8df10522) (ReplayFast.packedGroup 6 0xf7c0f880a7016a02e4003807f0d7a37346e882291b9e0a2419f834304660d1417480310c2e0f9a114c3df000e37446e682110d7a06e489e83d701724b443368665045239642de925f240229ac91f91e4845307c405380b5017201fc1488417067e0d0c312834505d218ac38841b9817201fc35e81b9011606040169231037246a405c82291cb207c400392d125121754945422981720f7c6dc41f98d7a022c03f818101ea46a40f881f92596067c6f941f99b5e06646e141b987be07c405380b50172001c03f80611b9a374410881f9011a46cc1448233046a0cfc1a181b923e507e600381f1014e02d405c807f04521ecc6e741f18172182439a861503e239248fe41f18172182439a861500fe0a341a182ff05d20cfc1a292eb011e1af4397818112e607c407a841703f209ec72c472f80fe182405c87350e5e185239ac0b900fe381c39a46158c12023c03f86bd07be18540c0802f07ce035c1fe84170e4a1f1230ac60907be1af489e80b9000e018433686651b9a37646e8821104ea211c72c85bd080e1644704889f23e1182605c800725a201fc35e860925d60a3419f8343068a0ba417f874d1c06185404581810e6a03d40b881f90baa39623a6c0b90c1201fc146834305ea4bac3a6897700fe02e41a18071259d25de00382291b9e09cc0b88dd08e9b02e4304807f051a0d0c17a833f0d8e1d341ad89738d7a022c03f818101ea00b405c828d06860bfc174833f068a4bac036806103e207e406283fd010a476405d89771b5d1d3605c86090e7b01fc397c28d06860bd40038dd28c1302e433886650c1218548d487350deb4b74951834f0615185607180071b91182605c807f0d7a19c4332861504e20cfc1a1834505d21bd404591a903020c2c01680f5069e08cc30481f88deb02e403f8271067e001c6e68275255a374230ac6f50172001c968872f0c2a3962397c6f507fa1af4397808b00fe060401091d501724a3c148873d01b11bd639780b90f8a0a2437a8085010e38aa37ac00725a20f7c05c872f0f8a0a24148874d1cb2018405d871d106a1c2437a85d5239e385a3e2c6bd011601fc0c080f5005a46a405c8061067e0d0c119834505d207e404280bb0e3a1c8441a88250e861ccc0d881371b5d1cbe1ef80b9000e37446ed8dcd0e5e100c6f2472f8422001c6ed8087017201fc03080bb23e21c841148dcf104a0a443aa926106850f7e05c800700fe19c43328283067e0d0c1a787c5061502e6003807f0d7a37540458181005e0f7c0038a991baa1af4045807f030203d4010802d01721cd496880870e5e384c9758e2523ea1754742828f14c225cc0308977017529861fe83ff1c3239724bbc0610e4220943999195026d1cbe0038a990e5e25ce0cb8dec8e5f02e471d80071532375435e808b00fe06040818dab0e6a48d438488350e5e1c7413a808701ea018405d813907fa100423885391cc9211e35e913d000e01fc03084171b423a0c017836d230e375c6e88dd91b9a373c01e83c901ca084403c8709106a1d44920858f0c3e18dc6ef41f583ea371a3a6ce431c421754725473d8d9603b40c8473581c603946f446f58d7a022c03f8181020638846d492351c151bc61ed8aa28173001c968807f0d7a05c46ea8e850116060401780b90baa0f7e1ef8e60817302e413f8e2483e31b2c35e81f08453001c90c41f99b6a4b2c6f341f58baa36d20f8c08b23aa0604010810301b203ac0c8417d8f421c220b8c411045102e6003807f0d7a3754712808b24660602003c0b901c603946f480070172038c6f5400782e2001c05c80dd02fa1af46cd8e85247e39842ea8ad102e205f47428007017203746cd923f1cc2175435e8073196905c605c80e51c7602e406e817082fb02e40728411045238ea05cc00700fe07e40f883fd017205f437a8e5923fa07d4203927b1b7e36f410886f08e23018473e46f583f236e40bec1f102fa1af437a417d83e20ff40be8e191c9239741ff8e6082fb211c0be81f1016e02e41fe807f00c21af438891b51c26399472e82110a72124c2388dbb01f648ac3978735106a203c384875700ea490401e858f1a151c460f883fd0d7a0ffc6e2417d83e21af40be86f59d0a100c6db8ae483eb483472541f183f2001c6e0871103e239648fe872503ea25dc378c06100e21af4336866515062b4430882210baa18045679137227a16f20fac1f90e2207c48fe87251cb23704003808302da01fc03086bd0cda19940fa8dbf1c1608445688611159e16f41d386f5249e484c37880ba83eb1c440fc81f123fa1c9472c808300c2103c39e80bb033a07d239ec07f0e22035c1a182e9067e0d146e0840d081e07e40f891fd0e4a1c844128e6b0e9a185e03082110c2d07c6388807f05220d0c53081f105ea39520f8c71103e2370439e827300fe1c443d9c29106860ba419f834500c208448d58751106a1ddc155862b0ef31044312473d80fe1c440fc841114c236fc718471183f2001c04180610d7a381438892eb23ea02ec38f88370e7a1ecc69e877912e63a1472e913d235e39824b9c7791a7a3814041806103f21c4497591f501761c7c41b87b3000e1af474289731cc237f60478e7e8ef31de43884d8d80da169c1e14d3d8e221f9614784110c52168473347119c0a3704003808300c21af43888d8d01761c7c3908837104a))) (q (ReplayFast.packedGroup 6 0xf021e1c06f07850ef603783bc80fb0f5c03e4765811a4b4a3acc697229d1d561b991228ea30134889474d81e2488a39ec06d21a91cee0038d868e6f001c6c14735800e3602399c0071afd1cbe0038d7c8e47001c6bb4721800e35d238fc0071ae51c760038d708e27001c6b74711800e35aa37ac0071ad118b60038d6c8c2f001c6b1461585224a5226cd2e700e911ee04180f902e50fb637486d287d7206c3b943e781ca48d21e2c6990d650da602480e9221d0d9e0618626864b08dc0ee42a780de0f120b8c24103b902ee29a8537088213d203fc6cf06a901f605c86710cca01f48d486f480fb02e405d9199233a0a0c1a1807f2366031c969801d010e064c0d381ab25d2386c11a807d000e0c946b5407f817601fc05c862d059a01248ce919900f901fe0b892c301720a0c05d862d0d961af40c68a4101720d0c0d5807e82e302e405d862d059a05c4153804901720a0c1a180d5018e0cec8cc896f0c490a9e6fa8e5882e302e405d862d1ba602ec36580b9031a05c431682830686035419d86bd1c46175472c8625056a27ac11089c282e302e41418343035618b403f40bb82e2199433880bb061619c40fac14d05c105c616680bb85d202e414186cb0d7a0d3c19f80c7035602ec96181711c364b4c0c6801d251a281c4f98a4114ba0cc426d84d924520fb492d417185d202ec05c8283069e0cfc06080c70d9605c40fa804902b20a9a0fac0b905060d3c19f80c105764b0c0d582930d961af4364866f031a09b4026928d02be056496084690cf628a450389f3148213f4198922907da43f20b8c0b905060d3c19f80c1000e0b0c3248d84817707d405c8283069e0cfc0d580c725ea49a405d80870d9605c49748e1b23664b4c0c68235003a0c940ac8da50e66209439f83e7010e03ec1ed8174864b001c6b68d6f253635c46b480fb0082037c04981750e260c3e41a873a82e302e4141834f067e0c3c0d583250baa05c472c43258d961af43638dcf1bce38bc26d815f02b21554716818b0a8228ea187c0071aea17540b88d8683eb02e4141834f067e06ac06092f501760a4c04386bd1b6636b46b28d931b86369c20082bb046a0c3c6da81f504f231d41138c1f06621d9c3b58325069220943f387970eaa1ed441e81fd07ba2084345836706d2198a187c0b925ea0a0c1a7833f035636b46d38d6505261b2c35e8e1b031a362c4ff89eb06620fb41f590fc83eb05c40fa40b9817239320bfc08101c209040208092817305fc05c816d000e185497591f5153235ec7308ded1c76018c0cb8159010e039c6d580f702be398c18781a51cca1c4430b430f8172001c6bd847b00da1b2c18791d48e23100497d461582fe02e48d4816d000e02ec54c8d7b1cc2384c6f68e3b032e11ec0ac808701ce09d46d580f702be398c30a91d5034a39948da861788ea05ba30ac6cb000e35ec034830f832203a403e417f82fe02e40038d7b08f601b488842cd800e35e20bfc0b91cc2001c6bd808b0d961af41668e1b04fe08cc016817f0322056472642cd82da46a43388665061e0b3471285d502e23a1223dc04b01161b2c35e8d668177018c0328db2817302ec975806d000e1b2405c8d7b1cc238ec71287e51d0a1754078807d009a012492682691b2227220d6c1c503d502e605d80071af630d4077828125d601b436386c905860afc1ab81ad017209b21efc0071b090a9e0c5809c835b01b418b847a817702ec6ea4181811a43d205dc1811cc2020c6f68195035a4a9c7268e3b1bda039c709806504ea02ec38f88370eca3a140038d7b00d203c41ef807d1c4a006415343df84ea001c6bd86cb0382175411382350472366c1ef9250854f03c403486c9244601f400e804904de08c20d6ce4d1c7637b40738e1304ea01940038d7b035a10740788617244638040dd861507fe3974388862b0e3a031c06986290b1e07dc3a888350eee0a9c11a823711d118560038d7b01e2488c70081bb0c2e1074073819504ea01940418e1d1b3a185238ec0e7032a1af429a8539245e14ec2388dbb01f62a1c09c4711883a065403286bd0c4a187c069858f0a7248bc0fb84711b761d6407d87e70e6e04e230ace25000e35ec07880e7032a09d4032808301761854073827500ca001c6bd80690c2e4a5c8d14617800e35ec034820d00fa013470046158e4220943aa871d106a1d0c20e80e7032a1af431587230c4a034c30a41ad9bda06543638359000e35ec0418e650802136c20886170516368c0a981ac8c2f104471d80e700ca09d405d8721104a1d5471287110e4637e471280071af603c435e86c91842350c110861716a11c8e13a80650c560a8430f858f24811c4671280071af603c435e86c917c231d41108b150c2f488c13446158a6a14ec0db46098e4602ea1f3c007220635b21efc159031506060c0808d04fe08cc0038d7b01de08a6011801d00f907e6079840d01b107c607981b9881e03620c0c0070d9205c4712818100de35ec7308e8501de175403e804d009249341368e011b3608f44e441819c4a05c433280070cda16f46bd8e611c263974742806901de16442ea8a59249a01f205cc04900f9029e0038d7a80ff136c72940078172001c03f828d06860bd495280b90e7a001e05c807f0d7a06e40478007030200bc1f380d7082a0cfc1a1834505d207e2003c1b9011e) (q (ReplayFast.packedGroup 6 0x453e04180870cde1af423689711c2e256273ed2b510521aa43dc90ff1cfa25648a7838b1285455618e82e6a29f43fc95a88290f721aa473e89590a02021c04083f49cfb020c04380810a0639f427089710a1211b41bf83f48bb717a440f87fd0bb544fe0a386a1094544de3508308a26b021c04285e10bee26444c68e29207e4352897c43908d544ae2f3898ca2471f0440285dca24319cc2c3858500b60dbc1ce5113887211a2888c50512b144263508147061143fe092887ca193432448550f5a3f61a9a872c98d21ab18042ed50cb8dc61b4a864c083010a0caa822c6e706ad40fe3fe87b69cff1b6c28e87e98fd21512270c51909c139f60418087085e10ec27189709cf71f2c73bc8310d4939d63e384589ce71a0c3528e71904e438436c4e6b85120cfa732c8290d4939862f683f69cbb159c2b280329cb710ec277421f855e087a70bc4fd1c2d394e95f834a9c9f0ccc4854e4b83ae392609882e49c8b1b4c711c5e11c45390e14e824c9c77020c04384f90a0e143471d4e3f8106021c288850b1c7725c470b89589c671f7c2714e3182ba062a717d10b0d4938b63de87dc9c57071c1164e29810e02041fb4e27810e02147104e25881e108406c4e23810e02142fb8987131a38862ad85dc9c3b1b9c3694e1985920cba70bc43309c5385603287a9248e46f4709d24b001607da706c08708061e7a705c36b077936160d88d850125382602a809c9c0f0ec40be8078827f018c23c8835225e04fa702c50f0321380e01e83c9076205f403b4e019c0241141e6903c9c030f241e5903e9bf30a0c1a783aa9beb0a146f9c63d1bdb10443114deb834204240bc4de9812636140d94de7821e05e26f2c0ef1bbf013c8874dd78882141c29584ee9bab07ac16882e09ba70dac6bec4931af937462a986d29b9306ac29b45a98b5216b433c4dc78112063a6e2c5110da5370e1bb83750cf137061b8839c9b7f035c2144dbd881a0efa131c263013d0d461a886d29b7710cc26e4db981820ce26dbc5170365363e0758d8e9b6b0b3c16f4db3857e1b941ab43ab81e60eaa6d8c06b034e03626d7d169069136b6028809e9b570d3c19c4da9850a0aea6d3c049013936961b5859f077d192e32586430da5368e15d8d9d81ae10926c7c0531b1d366e028809c82e705cc8d8873e9b270aec16185f904d9364614181ab03e1363e12f809e9b1b06ac6bf4d8b86be0eba6c3c101029518560d3806b0c29361693187449b070dc41d044d9806e13626c0c5050d8935fe14891209afb10641de4d0b9a16045a38dc0e7007e08e438d4d7b806e01d26bcc2d90cf135de09c91cb03f935d609c912d0ded35ce20684249ae3191431f86d29adf030c060833e9adb09943694d6b81da061c04e4d69a4ea207a6b3c311068535961b5839c9ac700c41cf4d3d839207aa685d2030e5130d63cf91dc95cb115408c4aa38272478c0ba4a9985d249da535c48f107529862f587ee94b30a4419f49c3a24a15ca4bbc345067125ce93e807a92df0dac1cf48e981da027a38dc0930e36089a424c6c50f3a0d2a1b8c37106de19e23f3c075238e1f9a423c2910681211636e86ba861b20e43f68544860b0c14335830c908749141d84841833a473241fc0651c3920f60328d8e907701bc89546fb80ce1bea24dc49b093920de0339284906b100491c482da19e432a0fcc06f03f120960cb922a8c33065c30c4823800e4a6a410d2a12585206e003910880f3018403c407580c201d203bc06100ed01ee030807a8ae719f42b94173810605ca113c085044d05d604181748767019c1d943b180ce0ec2049c08101250ebe03383ae876f019c1db43b580ce0ed20fec06503f907de03281f683f701940fd413f80c604fa09cc063027104ee031813a827b018c09e413780c604da22ec67f08b9116e33f845a88b319fc22c43dd810e0f72353c67b0d4d1aae33d86aa88af19fc22b4811866a43222bac67d0ae915be33e856e8ae319f42b84809905a208a400c82d10011ebe41687ae8f0720b43c1475d905a1d723fac82d0fe91fbe41e88208f7320f43dc4771907a1dc2379c8250de51f4e41287d28e5b2094396479f906a36c2375c8350dd51e763cf879c8f231e7c3c847758f3e1dd23b0c79f0ec11fb63f787ec8fbf1fbc3ef47cf8fde1f3a3e5c7ef0f951efe3f787be900b206c40448039036200a3dec81b0f791ec640d87b08fef206c3fb46639092198a3fec84910091e4e42487fc886f1e4c21b480f8f2620423eac80f0fa91d2640787488ddf20dc377474f906e1d3a362c8450d8920e642186c4904320ec362481f90721b123e0c8410d891bf641f86c48cc7207c33144378f8210da00ac6fd00291bde37b80148de71bcc00a46ef8dde0052375c6eb00291366071806109b11f9e07d806323d91f96288916288f7065423d47c5881a36323dac06d256d1ece288916e8eef1a648bf4773811a44fa3b5c06f21fd028e04480a2813f022404f420380da080a1f0c08f07c10f9604783e4841701b4105420780da081a102c06d04090826036820884670234119422d811a08b2117c08d045d08ae046822a8463023411844f18d7a13c2279c6bd09e513d635e84f489df1af427743bf80de0efa0a5c06b02950276044809c8137022404d40a1811202820bdc08b02f505e6045817889ef1af427b43c180de) (ReplayFast.packedGroup 6 0x49361ed84dca47710cc22c509d811e022c284843b09e921e643c9251249a009c063814b213a48ec446509d8646223243cd24d24a2009c063814b01920ce443c8321111922162e286b290f3223406580c9018e132492186cf0dbe1b7493085350c4a21d443c888511021464300909ca51717e4135432d8bd2088419685d9100a1e3240cc8190f814a263e087f70add4a1613580c9017a0b0a93dc1e704d94936928924d026a217434482c905de49a43535259a4b21b5a918c333246149e633a82e4a4df1a24937514da29a2132939c791231549be17786a524d31c1441952678ea20d6a932c51909bd4986047808b24bf110427a525b8da20632849c3db21254956044808b0a1e0632928c0890116493e0928188a49b2184092924590c202240458188a4871a6435b48099012213273ace750df949064b08456a47b19ec717523b8d32132437086b6a4730a1c0e68204a46f0a04917523580aa027a55bcab7071a2a7a919c5e90c221fbc425921ca46317a4110881f24ea0c9a0e9c1d303aa19e2917c1c504091e961ff8365076e1e941ee522d81e610a2915c40306ca16441db522981f605ba913c08708021e7a910c20f0376077290fc0eb04aa027a0bcc1a302f1487634586d6a437106c1e152198c92485e2068426a42717ac7a148919122209a907c55b21e548362ba9207a1e21a9a900c335069547ae03591eaa2bb143c25f843922b947fe2ad8572a3ef016c6c151f587260e2c4a051f38cf6436c19a910aa3e30cd414e90fca3df18c48f6c701105d47ae03784a09ea309d413b8f508edb203c3b651e385060aea8efc28306814776971809295cb011457251d9811a0a2406c472b879a11543958076a3ab03dc07d8eee8e571cac08c51d3821e46120b7c06302dd473e02d8032a39b15a48e5c69f0cf146d606b80c5045208128d8c1a10212052a8d7c4190785227e209889ea357065c913813ca353068c1448338858b03ac04f42bd858a030c15e4e719ce2436a8d2c283068544d66c8835aa223438436a50ff86461b8434d835706b60a0c15982b50686439606a8426a047134489d47bb8a1a1eea7efd18f0dad3d0e2ac85709e7b10c425384589cf343849554e6d8f261fc271fc4311c7d393e3f688509c7f129c95584591c771f1c4264e2389a2367e2878554932b0c841ab49918642228a4c3c50d0da525f6286846692e31a6c2e289598dba1ad2497c44109e1040e0818178919b180436b487d8cd6459a125c87d049623344b88e3b132a24bc268897c925f1294041808709f6146427086a90fd1233609288cc921710ec23348cd9c762654466890b12fa14044ac84cf2339242e4668e3b132a389c88848cd8a161af471d89951216264436e86d30bc217e42fb8e23119a261c4028e4f0cfa1f02485c50b0d7a24bc48586d2925f24bc6cf4e27899646726cfc5e11c5124be04380850f6e1ff48d2490b9c76265404180850dc224bc2f68e290f6e49d4485898d86620caa4a1c40b01da10a244fc373077d092e87f824a8f7715541ad8d9106ad0fd633f85050f810e9636e86d2849743944ac87bb12fa140412583f5226a0e6e1cd801f07490fd6125894321ca25643dd897d096638fc71d89950102227c3ed8d9f07e9227e4a190e512b21eec4be84b31c7e38ec4ca80871cf20fd2125c94321ca25641c5894321ca25643dd897d049612cc71f8e3b132a02040428e6d1e7a408c12e83f58da61b74211424b928643944ac87bb12fa1404466824b130e0e3c2f983f490231f042edc7010c690fd60438081131a0fd481f8e268497250c87289590f7625f446684b30a0238fc33f91350bb620441258fdf1e861612125ce3b132a020404285c51322227c2f7829b0c6a092c3b88814902338ec4ca8087010a155c33686d3131a1b8436e85e90bba24bc4c8880d0eea20427a1c05b128643944ac87bb12fa12cc0438081073a0db44748f429fbf021c0408f131fbe16343edc0550d5f0db41ce45db9c762654043808503ae1abc3ed86e1131a24bc19a85db0dba18044c846af83ae38ec4ca82e705ca1abc33886d28fb71acc33385868f77250c87289591c7e38ec4ca8083010e1b7c3ed8e1712e21af43dd86d2a25719d42c549618f9620e23ddc94321ca256471f808701061f6c70b89710a0a38ec4ca86df010217841c583f90f761f1c8a289611cfb14ac2aa4e458dbe1b4a3edce3b132a1b7c87289591c7e1f6c4b886bd0fba201472291a91321391671d89950dbe39123edc7dd100a38ec4ca87db06fe0e3c4c38e7d225646a63ee8805010e02148d2d0d513191f6e27e87db0f8e38ec4ca914512c21a648d1c3210d6d38fe27c91a31c7e21f28d1c4f9010e02043ee87bd07160fd2895c9910b8a161433386b2a1cb020c0438081233a25c487284f90a1a25f427087dd0f7a44ac1fb50e5a33a25c4234843921ca25843ef868d0a46214436c519d8a1210ec2344e3b9c76465641492b49c7738ec4c391b7131a45fe2f28e26a2df1b6c3f9856f0cba115a8a7c50507260fe2872c083010e10bc21d843912e22584272c52309c943562f190d4a19310ec2364e3ba56a20a48db8e7d0f1238ec36190c89cfb021c04285e10bee43944c84e3ba56a20a43548e7d12fa38ec3dc91fb21fe19ec043808122561bf41fc837f229e1b4c373892f0662242a8b4c1e705c9))))) (q (q (q (ReplayFast.packedGroup 6 0xf3485190bd20823a92981c6e3210b034405f84269123224495a4ee790ee22747668ee7260602fc0688427264a421405f80d1084e4c442a75325a64a01bc03493299dc20f1c76d53258a9242146b85303817e034421390850a9201a46b88ee8a477005c47491f58bf21b4a888c20d25c1421606880cd00de01ac33786650d7a127c29c4eeb80d23dc43914ee780de01a47738edf078e3b647759041804a005c232839c9dd701a477587371e9f034405f8ea49d9b21dc44e80691e9e152c0ae8ecc9bff37fc3904f7181a201b403480251d0601f603e873292af47d41c689569ecf13f491d4f4f90ee22747b38f4e9edb034405f863f8c7e109a7b3c3c900de152c7b34f4f90ee152c7a74f6782ba41b27a7c551099a3d3a7a8d0851bf241027a7c00701a202fc98790af1d4b35c42134877913a4c9409288769d4316f42fe90e29d331a948888826913b01a40378e991eda01ac75093251d323a94034806f1d3a01b47a780d1017e10ac324889d1ead3a960378f6e9d333a6497d489d8422227274cce9907920f2c7528f711ece009400b84cd07393a96034806b1d43152c0b14e9980d23a8c74c8ea100d601a426381629d4311c40348e971d293a660348ea100d6058c2a5806926063a8274bc06b00d23a4c0cb80d1017e10ac0368e9700de3a7402f864923363a647528f5101ce101c2c89327076e0034008816ea64f1e9c923912d2496002409c53258a764bea991c55b0bca15c2990c5630b0d4c763398667093d4c6e2e885cf0ac6162a320c0cf017e19042e885fb057d16ee2ac856e8b6f16ec33385b6a6333bc40cb8eeca62f41941e4906ea62b1a0c36a531389d614d2988c025002e17dc1cf477b8a221dea914c19b24514c3e012801707394c3628486d2a61709f413a8ed10c723afa703c013000a381a953c5f3254d1a462188690a6130ad41ad530580d201ac0b0530381a2033429b530189f649721cac3950ddd0c6634d831910b94bfe2fd86d2a5fb10c422b4e0386be380a7e2cfc504263f9a97dc0d1017e109297cd16d25ef0d2497ac79d10a54bce28586d2a5e308441078fcaa5df17ec0f3912b05bd4b9e2b185b88fd324243f4519b81a202fc8cd52e381a200942738e80a5c309d441f46fb8df607da8b5c19b22d54b4e2858190a5a30d7c1e383aea59f28cc2578a46a59706ec963c27d03ed4b1689483bea587106c1df52c18b4e48ba902c28d24094afe06280c30c514ae61b68e80a56f09dc070924aa55b13a48c2529783a2080a922c37b0cf143fe05f80bd06da0164019507189d644f2551c19b01f62a8a833c7c1100a175a3eec8050fb941860b683289e4b01ac03481629cb301b4102802901b138fe3508678922317c44884dad887a0e7a4c9c38f131f156c2b74915862645da488c38d0add201e40385d6921b39641488620921317ac28084b3071e45ba47fc5011c7d23e6368818d1b5a062a357c5870b0a016c35748ed8f821ef41fd48eb85a6048417248d78be60cd40ec829904a122d6266919c9143419c76883c920e117260c7927b0b92063c945831d21fe2282454ceb31fd60f247f648a18b962172311c6110b2917260c7928b0c4649ec2e44623819200a4101818f25160c7431188ed115221844c94623831e4a2c18e88b51142032c06488a70c4617fc84048b5831e4a2c18e80cb0192023c04688b5203641d4311898f0baa420245ac0c9031e4a2c18e80cb0c460324014820310c222d484048cf8fea205a45ac5ff11d521860f98ff490bb1b8435a43a3831e4a2c48a88d7063a4914096885d24f6242447c808f011200ac00c808d011621840eb826d05be1b4433b84f50746244447f839307b6418244ac6e1099e1ada42ec85d123121862f586890726483211fc37f08d5063e0c7885d1232233c18e88d70d121a9c430867b116a4a5c41487ef122a22d406480bd0112023444a82bf05363c9411f900c90c324344308904919f0c740c7885d123219ec46b88b5252e233c95689052532243441487ef0112023480d823f1e654ab60c78861a4aa2182486c50109f623e484e88fe919f0c740c788b511ae032400c80290406225446781f3121a16fc48481eb03b2032406383431fa5233e45a8089011a3f8478b82390c923f8a0c7c31d255a1b9c0c792b709a21adc46880cb0192031c34b88cf0c520d0c308905ca56f0c7492a80c9018e023444082210686405a0c7d2ad24aa063c44648c18a0219fc46052b18fea1e2a957c5870cea0b7a956c0cb017a1092953c1d90ae913660ca84d8a4a31a5c35a519b8c6e10aa463c67705c121d6262924290bb1b84953418fa4a2063c42e48718d0e12ac717418f831e4944438909d10ea231c34483330cf613fc8cd52a990521a9a438c18f24a221c2953c31d0192031c1a183569197438436b487190e20b2433d850511954a9632e82e7022a116a951c7cb08ad4a862fb86d2919748c444048c78bd22202460c2c9246122c63f7885990521aaa0c7c8b1031e230442c868924aa232c25a85010d4a20a436d88c6831f0224045818f0a2221620c7c18f10b149ce93986c4918f0224045818d0312142c08a923b118d4a762f388d0a4f7022404685fb24f54a2e044808d056a4a2a94dc089011614440c7c131031d4a6634486a6a52f17a448852938a1a12fc889528d8cf6466a930c55b0ae1) (ReplayFast.packedGroup 6 0x340223fc4ab086211fa75dc50d08d13ade350869f07813ab6303860119953aa634f85630b652a1e01b8a869d4f233c3184ea382224ab26bfc06901d235fa6d3c0e91b4d3a664e28393137d3a4e21d84f09d2319e41b88e8f8ad600ca744c6831d31384e1b5876a9ba3167c9614d858b02016c0f5825b1cee108a543c0dd23ba01d2436cfc5042221b24abc415262522ae36e887386421ad231fc50f0c431b8c8fa461f8c3e035c31045538c0e1b5c426878310020bb432f8594879f17c42b740bf8b224b1a003ce9325f6001c1e78873079215442a9806b00d21c4406880bf0da64c4431f8f8690e7001c75443e789fa10cc22b43a983764442070c6ff0d55001e7498ecd000d005e275817a800f001c74980e1079e034405f801707ce10941d48873004a034474180f70a96133445589571ced22ae0cb806d00d23adc7608ed904ea039c23c840502dd21ce0348ead1eda00940688e83017e39dc21247278a9614da320c19701ce05ba1f3c8731d26001c06880bf084a0f9c2a88553099a1b4c06880bf00d2109c4ab8d711db50f9e06780cd250e02e21d4c0d100d2009404383a91d061cca1d4c3a901a202fc39343a98106021c04080d1017e01a437a8e891d1e4b8c7488d711eda37442154017802e3a4a1a8c03f00bf037c6c2401781a202fc02f90851ee2192a003c017079e0f24749806d000e3b347d14007802e0f3c1e480071d2621cc06880cf017e0ea47668fb70d6219241d58641085615441a843a99d263b3400b83cf07920384749887301ee3edc7d386b107ce084438492031d4622aa02fc5510849005e1e783c901c23a4c439805f1c260ea497d80e3004a005c29d854b099a0e740cb80f7150e35ac7a890ae9c27038c1e783c91d264bec2668e930a9614ec0cb80e101ee0f3c036930f1ffe2a1c6b543a9832e038c07b83e7042209d4384927d240647a441283ad0752384a751cd6b11213a7628a88909d370d2c74bc7991d2b47ec95a4e9381c204547924e8ba0fe41cc2ea90189cef154c2a886d29ad7067c23c813892cb4414450d19d073922261208092826f067c09b47278e4e109243bc0bf002e027a3e7c50b230911f623e87cf1ced21ce070811526090f3e06880bf079e1092436c20f1f990f3e07083cf00de01a4397811500d6058c393c5511d450f3e070811500d601a47028163094a133426384d110da21cc44486870d4a20bc3d8838b079d1c0e0cb81b28c8b1cb439f40e180de01a443b87030c8a1c9c07088a102ba3a72450c8a100d23d52450c06b00d205747498e9508f23a5a070c0d10e4e02fc21586451dae21dc037806d00d601a402f8017059a3a6c7648eb31d4e3b1c2028ecf033e11e41af919b0c92228475f8591076e1eac0708e8b1ad635c2393c6450e0621dc037806912ca3aac0348ead0aa6257c2a88f4681c3020413a80e10e4d259675d86451dae1c0c43b806f00d206644b282cd1d923b1c2028ecf06be15447688f4d1d463a2a7a6c0d1017e01a402f808101be1c9c98584269da301a40378ec900d63a9c23c840501a2033c3d583b70b1e16447a68ed092cb1914381806f00d215444b28ee100de01a43978f4e9d47154c06880bf2476109a4b2c7030c8a15447ad806912ca3db47514f6580de01b434e85b892af034405f84270bee255a7adc70310ee37444afc51501a20334037806b00d20094010866f0cca1af43888e83230e128c23c882312bd3d560ae8ea29e9b18dc3134ea980d601a43888ea90aa2154c7a34ebb8c8a1c0c03680691d7615442a9806900da1c7c7a3cf6d0da51916381864525f6154c2a890bc8c8b19147a3896500de3db47b74f479dae034405f806f0c7e4c5a44dc5630b09191643b87031dae0f247ad864502ba226a322c06b1e8e11e4322489b9e9a3d6c1e48ed710ee034405f806d00d63e047f58427113619248164f4d8e06034405f84c708491916202800701a202fc036806b00be3d1c7a692fb084e19140cf85510c9248ec7aa8eff01023b9a7adc3c91dae1c0c037931702ba3da276bc7031d9b009400b839d01a202fc26684249d3f1c043ce86310d820d224b2c15d0e05256e11090d68b27181c2c949518c0e4872381c0d1017e009400b8ecd0e0625444ad839d0a1a10924adc06f00d2254e4a98ec9079a417a4a9c3cb078e3b1a4a8c7031d9a01bc0348f5b1d9641ac82083c920c51c0e76684f910ee14548f592fb0a0e14344ad832106261c0c4a8852312a5254643b851523d63b3427c92fb0a0e14340128017073a256c74f832106261c0c16e806d00d210c422c87cb10622384455838b1dae3ff41078fd691c31a1c352470392a2257c4b288e10866436c1c5870308ad256e190895b12a212dc4b24e9f80de01a474f8f6b07923d92773c0e5042209d43cf816f0e12000c03a489b88f2084444d4ecda5f621dc28a90850dc61552752d0a5079a42ea44ec3c9079642b243bc89d10ee3b3477390b907920f2c75290410a9242aa752cee7217221dc7668ea4a607070441f4ea5a6060f2c1e4800701a202fc36993111d4a42b285ccecd00de42e499290baa4a709e492950b99dce0f3443b889d1d9a42e42a49303000e01bc99290a50da64c4606880bf2622109a992cee710ee227476690b90a9242140038d7092b712c4254895aa17b001c36950b9800e034405f806f2172)) (q (ReplayFast.packedGroup 6 0xa8453453d58c024ab29e9c31b0d714f4614e8630a79f1e4c40953cd85324be29e5c6cd06b54f2620a83e0a78f0e2c8a246f382da062a112c1bd0de61d9c11245898ac61622671c5f7265d1f262828ce28f7b10cc1ed84b30716115c1f987bd0f914f161c5935ea7870e2c1f353c18bea179c59c53bf886643aa9dec6010c5d4ee600e80310739338e28184ff19c5472e2b191ca992f140c64b53a38bce4e8a932c43324c92d5e2f385f516ad3b0676085e30bd22cea2a9c68f0aa52f2e5e584b31735461e28084fd1a6533866708c549f9b0a641a44ce1897230fa66ccba1096e2e42649ccd91f9a324c6704d178a02461a66cccd92772345a9ddc4fb19d9336666c8cf70962325a9dcc4ab096e32929dbc3bd0b6d345e66084a91a2d338667084ad19414ed62af85ff0bb14ece13f80eb057d371e0458dc6a76306440748162a75f1a243438b7ea75b035c06282bea38304648e081b2a757207c3eb90eaa7530db41f053918a224e425b1c5e716c5350e6a185e916a14e5e9cb85e90bc62d9a9d3c5e70bea2d929d2c5c10d712bde2f485e315ed4e8e2fa8b4ea7431474630539f8bee0e9297bd2f70dad47be8f792b4a73b10e42608466883716e42da841b07793a2628e84af1d114e6e27f8bb8a723133c9c853998c02175c32b86d686f70dec2c253979ac217bc5b24593875a164a5b1c5ed0bea2d8a9cac05101354e4e27d8a40a723049c237538f8bfa19329c6ca530be627229c5c29925b54e26140864ca70f13fc2818d32a70b1a7c2b58678a707148c28c8d16a6f719cc334937aa703140c27f8c6ea6ff4584653537d93fe13ec500537b83fe16f29bcc37f240d4dde87886a4a6eb17dc2b185bf0b094dce34e8678a6e317942f489c4a6b317949ac49af8a06293a29ec9af0a8614f49b7c34b25ea45b24d7d0db2156209c29f89aea6db140c523536b8a0628029b4c5090876016c02b846ca6cf0a6487e51b98c224d048dc921c8dff1bfc35352078bca481c4c753658ff2263a951c38f13261fe695187f8a6c7080c2de53618fea1e629afc43324814d761c9916ea6b7076487953598bd22c629abc01d0f694d562ac868521e54d4e97b92aca6a31fb49a6534f896a284a9a6c51d0a894d2e34f830a878b13241e248858d321b7444252418cfe49029a4c5c30d694d1e25b90daa68b1a14353524586f249129a1c4ab096a343a9a0c55f0c22175a99fc0f305754cf63fa8ddaa67717c42fa8b5ca6730e742c553378a0a140c511533580a60272999c29304d14cc6106834890b345bc42c532f8ac616fc2c3532d88160f82995c69d0b654c961b9841307c128c62558a30927f001c49f5317a24a15c2833c55b0bca419a989c6970b794c46346852324b90d0606a8340a61f12e42588d12923b001c48e4e2f8d0e38ba985c02d005e08cc06b8e80a477034c06a923aa60f0a2497dc1a3067d4b8e2f588b0a58f4b3436c52c382da063295bc443006538862f28e208ffb1ff440952ad8d1e1b5a94ec69d09314a1e2af86850c264aa27c3d1531c2d17763e587f889c73e1c32886530bba1f742714f87903e448c3eb8f8683ab07540e38586a47708cc0188e809d2b3a544265221896a12dc65f52198ce6199c24c52158c0e438a8f5c5c10ac647aa44dc5c1113525864b0845a8dab1a2c30386d4a40b484c318820d0b2947fe07982c2a3d71a5c2d951dd8c0218446664c93895e12e464951c7888a19e2528c5231a2126be870916c90c326bc528886113b946ae2f28c7aa33739ec22e5187896a1172067cd8702d1008e01180cf046510b62a3842d0d55177e2af86110bbd44461c791449d5b3ab466850bd819e00ca85cc60121c542be25984a7195542ae72990daa14b016c13750858fde465283fc063235541ce25984b51439410625984b519914066341928c9fff0a844084ffd8d0643ca433c00710cd3f5e2568cdc9f9b12cc25a84a7195d3dbe3088c269e7b18046f74eeba59a1b5a763cd610bd63562717c4af1c5d39c63478e709bd3037c6f44ea5882e0f82444c0e71111164e34585929c53020495b432d86660cb26f0c0e3036504fe0cf813e8e3709cc38d4ddb8bca3b1a23fc68708fd35fe0448d7e913b227475249938bca264a6ecc03b2441373e07992189b9b03cc9834da1807e024a272c43509c9138627d84e0953317b4714483784f620da41ac0671069255e0d28956802f069400b495f8dca4c2244ac5e523fd0c8e1918894908f069c90247378356211a38fc5011e79098e0768262819b020c35e80871bb644f46ec80851b9e4bac6e68da11bc219b43328f6e80d7008c0678233004203348c3921500d601a4388862d01f601bc39780250d7a0344740873307fe3bac036871f04ea257c39b853908e2066c05c926b15320d0a751c1a51d4521d636f88749f8b17d494e4fa7824a2452115c28704553e8e2c886fa9f0f19742714f81818603141168f7180620f827b7c5910b7a092a705c4190906382a7b6c1c504053dae3b8824c9ed307642f98f429eb70a041044f55838a081a7a8c5eb0add3d3e31a91ed0d553d3607286fa9e8f19dc1854ed981ee00e441291c700ed361e6c3816a9c0f03b405046fb9c0e1bea76bc41d035614d2768c9e7066227ea766c33113f93b2683a90810baa406a763c39323fd355e2f685e70be2355a760cb390bde) (q (ReplayFast.packedGroup 6 0x1b4c3728dfe9cdf071c1184dff831a0644947931e9b3b0ccc8424d67844243ba411c50b0dca01ac411487781863672411d3e9024a0c74169818906ae1f6e0d191848efb34341ed8d268e974024772821120991c961b680328e3b0c74a3647138e262fcc25b8c028e2712d4a514711803a00c499c462d956a07cc67840d181ee04e2035c0d10dca01ac2fb851102621b4c33893dd05ca079c474406b81a201ac0f380530dca022443b809f0186030406280eb284a359c1ac406b81a201ac0c39154867b0a2411942a996a62cf4a3d94c0836b2afca578ae680d717dc99786e5068a0da4044862b0da619b403582cd0e3a162c3ed80b9069e1c8c389926b1cde062c316814f032a1c4407d833d0a7606d43a2874b23ce1df40ba88231bfe08d404b82690552363491c87249bff46cc6ff433d8cca19bc0ae873519260cf424f4e6f8fb602e48a18e6ea98f175411354c5806200b435e91851cde0354a61ce83017152b62f391b8a78b2d6c19a93c499b3336425c94aca7db4fb471f53c58f92330467b8d330bea4f12458c67b066a17d44584247866a091a9f6d4a127d953069ec8b30a97f0cd47e654bd87160fea818cecb206208447f854bb8352058aa18c0c12861112e225810705c152e60a3917b226e0a3410254b7830605aa98ac419077d480623c922881a30344029931511d1034606885f70b1619d49f84b07a96a480458354b586620d2aa59c331231538fe1678e3ea7930ccc8c54af58cf62c1c198918b065622c42e98af4a62b4c5433a81e727e113d628584f4a62b17dc068931489eb11240bb94b3279213d2a59c50b28be13c41f08177225152c62858dfca95f2b543de8aaea95b2e2c5c884b517355236a46864ca95719ac1679499252e0dac2dc54a7a1f65264a5354a98d3e522c33c54a7823e0b828a6c68f229a45b2a52c0f725e3065c0b74ebf86d65262757cebf1d5e4bc47e042478532091aa51c4b917d9528635091c6a93f161c33a85650ace0b94a4ec11f0065526e59384b5164503460689494a9330b441698032a92f19ec458548b85aa522aa4ac05511d1524e5988b5b09662cf2a48c1a902d12c1e583861116112c6e58d8b1ca50f19ec943548f8882517aa3dcb5b0a322d4a75fd47b1d7d52362088424a9170b5c0195489881e1092068c1e701a152060038896a8fb0a3c1024ee780ca3b9a068c055011251f43ed836d27520344a4054878a06151aa42c51d1a1951f62fb947d04d2521428881270c9602e496e818aa90b17dca3e826900aa0e742b286490b0d31f663f861118f951f602a8089004651f406b8233006252041ce52cd86621b64966832aa8fb008c02a808928fa520e1cb9481824e51fe47582e505a200caa3ec055012e17dc1ce803104660a2405c90cb08493dbe7b78c288f7b179c3de547b84260834759547982620b9aa3bc51d112151d6767903528e708447fa50cb8a1e432aa2cc7c928b2320aa38c5151d2951be0f3826ea2f71a848bd546d824a0b9a89fd13f09a52f2e5e58baaa8d333846278c5f0966320a670cce1096e12d46225459a8d25162a35c32105cd3afe7f192f11d7d51a663c851919051f3e0c887cf0311519e3c1884c9c8b143c7225465820a041c33c54338d0650caa31c51103215186367818aa8bf142c277545d8592451e0f991469ff707cc7fd545b85424be2a2ccc7918be4f646275457889213c2a2ac5ed1021514e2f6850521f94c560f3858a9d2b3a5498a5379a6f211baa28d44f096e12ac655544f993a12c466e544d987e12c46284cd799ae12dc2558ca299af335c2588c94a8971a742da5449a362058aa23c4ff196951162ad8910a88746c40c548bb800e22ea6dcc0c31b7151061b583c08baf156c2eb543f8d3e16d2a1ec4ff19d550ee219843118c150e608a9428a86f038c1ff8e02a86b04940c554338d1a1a3c5db5431818a14e2a17c4ff0a0a33b2a16c51108d14d9e19a9366a85712bc66d4e2f8cf638baa14c0910321509e28c868f22da212c92e86a90ca643a2a12c6e522960d6a9d5c4ff2755508e34e86791d1f15a47475421a70a00caa0fc68926b5507601881ea9d231a74748535b8ab617949ad4b33895e12d4599541b86fe11ba9e6c335279943c62f290f0a8331dc43cb5413888615a49b9533d8be617945b252658a021464932878722d9498633e933ca1e31a948789260a18f1fcc36d9261282611623fdc5dd1bb51d863fd8761218d38b671683f29197232c4095415862a50529a9c60126a53a9e2f282a11d4e4982a0bc29915691fa625987e8a6931b7434d83152691505609882e0a827045495e541180ae06b29cec5112739503e15086308ae70dfc2b9540d824e133c23453a18a324e8258dc6111635502e2ad85d8a24b44944c753efa7de18d2a04d3ef0691501e2af86930bfe16560f985948fbb1f742eb54058062112aa01c45b0bba263aa00c3db07e54ffe2608758a67b4cf437e53fd871a2c8a9fdc371073d4cee2f3933aa7f30e4c9b253f7822a129422c53f5851e4a5a9f9c0c50a6d4fc609282e4a7df1c043cd53ed888643ea7a7c2a11e9d10a606a8428a7d70a845874a95853a0a6c54a53e9863a228a9f3c29b0c614f962218678a7c718048f753e1a37e1e8a9efc31522ed4f7609793db83d20b9273fc4b31cfe45129ecc38b096645968b283e6a7af) (ReplayFast.packedGroup 6 0x4ddaa98d2930a1a12fca97c05908cd54b61648326aa5710d492641dd8ea61d3c0ee55298a2211b27d1c4071f45430e1458232a16b10341e147078e0e435a805d00b216a164486155278ed6007c8874843880e0d7c1e38842a983530431a552585ba0d6aa89c03b2a25548e01d8076aa430a44312551f8422515aa8ec0370125546e07d8138aa3307342d08204854b377415255178d461742a8ac59d0cf1544e1098074aa2311dc25d550f86ca0ffc1d8550d806e01daa85c0c121c95426086814aaa0f102c9d455038036540aa82c2ff05f20d4a786c08501063c32a81c02f073d54065098519142153fe2b185c10b0d0a1e0e68287040553f60778281058553ee2098373054d3a7e0068013107d254630389510542213c74f8852a9f310242a242f180c6019417854f78bf209a2a7ac28f041153ce0a38168898b1b7c26254f1a93200cc08d82e092b30c544ac4fc786260b3c7e394b89013202436c54ef8d7a142c1d254ed8cee19ac24e47e382624672294c52902ea479c3f154eb871a233e31788cf079d50561679414a9d3200c427521392a2495c9094311862245daa73c3111b69502e2ad87f7100a502c2b854e5856a1b941ac54e380b61c92a5cc3132971529e25594a70d55538626d8f8e9e9b09d47a646f78be235621b0c361008e1bda35dd13b0d761b7421554df807203e40718175111e01da968c40525a153760788069035606e2a6dc08d050e0362a6cc3ff06ca0ebaa6bc0f9032a05d2a6ac54103323782a69c109002d1cae01c872aa9a303c4a67c54b29113a4e2848e928b3307cc2cc407981ca01e2a66d1bd03f941861649060a99741742c89052a993140c2a240fd81fa03dc22c54c1a3da1a9aa58c2c70cc552be16482eca817502c0eb821b04d152ae2fc86e5056a1932a53c8290db64bf2a51c60712a248162ac85eb1096213442787f310021c0490254a1853617bc8f75485a1c22542a41c2a125ad51ee0e98232932b1b844ca4889807e2222262c6990989175e2f285d6a81b1444a06540b8bca502a4c7c5e5131d35fe0d58d7e9c471b7c7114da181be368254cc50315313c4e2838f12865b142c19651d18bf64742485c5091215437e34d90de8df3018c37c516b832a45aa3ddc6e70f7521060418840a64f018c99348438b22210c05f5459832e0342a2bc7570e1e01d400281f6a453020c9144e4f8a8a393c36c544d8cfa1fba8b1c16d22c5512e27f86fc898b13143594a799e9e29e29e3c505278d509e09693b6a7cb01641ce53c583ae15d29dbc4cd1d75394e72986a6a747179c2f68d60a70709bc13682ad04654d7e28c916ca673034c06a8624a65f2274774532b82920c2a73fc5011cfd4c7ea4594a0a5ab0eec30e932a81d303a404f528f8aca0e5c2c24c5389fe141462950bd8b1a161c2b2839c99b313f49af4c97989218446254bcb819242f2447d1e70e150abe28a855483ab06ac19f41238a0a325a035c40b0849009666c8bca804701ac2fb802503ce09b493d82af0246075401185778732520a091c5110bee00940f3806b111e0abc2bb81231ff149ae2f38e2f8a0638ba92fc43b087e4612927c3e5017147462b381e10b0d471e16b9184a10b4e0ca428d32a0373fa41078ec48c8f49b405c41d58bee09b4157864703aa3fe2323c5f704da023413785770c8e048c96a86d2a027159c09142af8bee09b4137858b055e159c11950098d424f927fcc26d04de0abc119430d8a3a0c327e7c1e9294d3f1e0e2917a9edf0e2c6204f65859e4732793c22104913c86a2684ab096e3102789c52b125d3a467ea8f33047a406a390d10f02c51bd639187210de9391e09388b48657086c0b6832a9c8308dc1a44e3d872e10f42364da38a0613fc60c4d9d8cb61b626cbc69d238d223e44785650b0d1c46282850319ed048e2fb871080bb048c02e4725811e1c92012c02500d631f6092819097c32f848098f27047a3f3a5f0cbe1046e09047904be19e2608e47e344f3a4be13cc58dc40f0a6d2c1e280854695eb145449748b1817a032415d488f8b0e163433a93dd0739208e1f085650d5d0cb60bb94568553512c9db41b581ae223a012cf6f03d2368c411850f0a22142c27c86cb0d9e01ac2fb8025192651a40da91d1160e1604a4993a7024a3e9c19a818906763d545e5816d1ff2509c6168d4d1aa20b242af8611065906d62fb93750b7e158c34e8f65073a4484a4686790056030ca5540259b4652c47b788230a1e144428584f900d600949d39459278a06d4154829915ea391c2c088b095eb1444287850b09f24d9ca2c48b19b2e39041f48e3c804b3dbc0f48da30a1e144428586cb0d9e01ac2fb88b126ea16fc2b19143073a4484a46802b004a030c06094ab230a3a440c484d305ba41e2458c82300d6438c287850b09f22c6c7d384f9116205b492748b18d5620a43c488b115e92c6e35588310fda19ec58d8c7d0a8a14649d18d9d17c13dbe0359008960f4ad4419879d0cf637bc4488b070a822d5c7b78331210940262878dfb20114746a4692bf0c9946ce95f948c9e5740ac79582411fa543be02d85849ff332dc6a08ad519da2f041c581f31ff1368e411850f1b45413606991d0a0130494285818923a60b92772cd6f23c5368e0798da29bff0cd497b488f818a0aea390d1b3111e08e439048238dca01ac2fb871d1046)))) (q (q (ReplayFast.packedGroup 6 0x3c420791d51e0201a40e78eff06be0f1cac18f03011e036477d95191de2039c1498ef302a63bb40cb84772bc6101c785828f05163bd477b8267041a565aaf1d327075d560e8ea8f011dfe0f1ca8c8ef101ce021c1ff8efb02a63bb40cb84772b05565e11b8a64a3ab565c98a91d52b5b575c77a51d588320ef424983251e16374478443259de23bb40cb95c70649073e7848ef1039e3bd4ad68ef904ea039c8ea55ad8c92542a8ead5e51e0e4804ad691d4a4031014af78f00a3ab480474381cf1dea01940c98609225a565477695e72bda578c8ea55eda4023a1c0c9813908ea568a900c1cf1dea01940c98f091dfa069c0d181ab1de23bb477791d51e0e038c04192011e0257bcaf6912d104a3bec2388df91c263be477f8275042257c601e9210abdb3c2477e81ab1e0e068c77880e324023c04af78eef0106073c77a806503261c3c8e48ef32bda1822af7c40908023c2caf88f02abdb073c77a80d304f209d4af752019dfa068c77780831de2038c0d58f07034e3bb48ea8f09039e3bd40c980d3080a11e46b58ee7240244b477c82790e1e3bdc8e495ed1de557c61b98dd0abdf3bdc77c95ed84a63732af0c63d0855577e13c8ef925d23bda383c3310e0d56b604195ec9b27039c778422981ca544a0e7c2292b5a073a114cd931dda08a47784d93ab42364a114ce87045200ecaef8ef2845308a407195e10fce57b677795e383463bf26c9c1652bc6073a114d5ed04511ce639c87ab076908a60698203018208a46c955ed86263beaaf5c4071e15364e0698d93041257a677d95e385ea3bf26c9cd931dda069c77e4d939e12168478585a71e02101c7438d932bc6579e78395e583563bf26c9ce870182034c1018287038a3bcc1098ef91b263a1c77d82131df20d3c77e55e39e0211e4785858f03260ba409e87390f56578c1db8073001a004437c827b1aef35dc77e55e388f20ed2af0c2e9039f034c0e78202a0ff4c9c83f8085001a3bdc1db858f2471577e06989151ed95776a898ef2abb70ba410155d9907e553e3cf80052a9d575e2d38f08abab568474355d384e657460798ef8ab53069c0a54d77ab523bda005c2871ded0026004800b1aed573e04281c107524b84779821124463a1a4bbcf0b080e100c78093251e0520ee41d8f08854b09cc11b8977054956ce23884792b65572e0cc8ef0a5971684784475785d21d4e6d58efa864b11c407895cb1e02103419292cb0b1e565c880432580d21d4c3ab874f225a04e400191d51dfa022c91181a323b23bcc06c8ef705060c9477c52cba59657369118ef2ab9711c4078827d0b22101cae5922b2b260edc7818eff06ba102c027839d25261092ae5c7a70f5244b48de81392b93003c0fb55c781e2488c779820d2b8b3bec77c8f091bf23bf2ae1c5a7236a0efaae0c019017a443aadfc6391e1156de03895b6ab7b0f2c2a58f04ab7356e4adb95bb82ae3bea393c4110e4d56e60a38d891dfa0bf418195b91e02101ca6e82911e1556e66e1876aab6f05ac17b8efca39f0dc48e755b59df60be4776551984e209cc13a82771dee3bd4a8c8f0aab67052c77641cf838a073c17255b1818a443aa6ec40529ba3c1a20bc28b082e18a2ad7c28d1df956b617c8efaa6af4d5c88755ab9eda3bca3b6c27b044e1db430d55a9850e569e17a8efaa60702149814537832606640cb8f071dda103c2a584850a6d20f60fd883d23d20004aa755a5841a0844779874d1d0d568e78295a182be3beaa6ec3ff1e06023ca6e559f9dde0654778559d84263bcaacdcefb2b33054c0ab8e8707963c12acbc01f220556560a98efaab2716441af8407076d0c960de8324ab23097ca4a558f812e0642ac6c487090219e2ac5c0e30361562624b8678ab0f007c1df558581ee1be26dbc19b225a1d043a481391b6e05d2ac1c16f264e560600883aeaaff3f547fa820f1d9d093e2fa824eaafb0cc44f2557ba5ae2a028c9c69b232555e619a89bc9c7738ec1f353ab8bce4eaa126c3eb049955de21884ab08b1454686d915121ad261e371898692db13fc281896c92c317c44b047dd87b6179c3ee84dc9e9308f411c8f48aaeb1af428386d2a0cf19f483355738cd619d42d951f18bde47c2ab8c221123155be06480c7067d256634d8958aadb49ec45843398192031c0c78338aad700ac00c839eaad3110427b55678c025282ab2c66b05bd15ce217865d0ae654a2ab1c5f9074955869bb898e9a5f140c27f8d2eaabf09b4aaec0eb01394e4e9c98a4aaab7178c91e55598726263aaabc0f7033e04e2906c5eb241955563d087d082fb05f4a6c555381da10de2058426802b10dc00a555184ea07daaa7c70900e955362ac9288a24b17948924e538d12394aaa5c5f111d955261b48162a61f32f49878d50aa8f233492b93228b2b1a4c2ca54f5a9ea3d6c3264971862a25c2999c33121ae0d2410d9332aa8b0cc487e540b8526502aaa1c4830ea93c9e1998f269ccb45bc73242fb8cf216f40e882fa9ac700746b142fb851a0bec101554180a2028aa9fc2d105bd54f62fd81e7264154ee2fd8586a63f4c7c01952698d1254ec93492b490b30e2c28285f110b154ee0f994aeaa73018407282730c110a96a89821305494c3635e930caa6f1a1c28b87eaa38303dc0cb91c081d30124074553580a623a2a61d4c306da02e2a99c993096e) (q (ReplayFast.packedGroup 6 0x1d2405b920123d206c478381fb068a0ba439b8efc854f06e478484110c6e0d9a0f8c0c30b42189a0dcc4111e12073c0f8810f1df209d478481b91df63bc46c9863708220a9c78286b10856173c2a5858f0b3e3c1c780920103321d4c23c82f982ae3bb2153cf091df6043c77c81b905f23a1c208813f0822073c44c9481054e036217cd10302be377c00f8f0502a63bfc6e88eed2b063c0425083c708ee2a820dcc411039e06e4ad28ef483e33bd40dcc28f0b42396209fc3cd07963bfc6d28f0082770dac6e840bf8332489a010cef11d0e02fc01095c4821f37e477e40bf821a073c05f828503e104360048029003200ac0478f031e120ffc780859f2589008615381cf00da008477a40bf9df23bf47788e87017e3bd40e782a72b4e0d0a05fc2a7039e008630c82e906863bf2004c02f021e3c0405f8eef00120ff420283ff00423c1a004c0091de100860dc8f02801304ec6d580091e0e04fc010810d1dda4dec07a92f08277008420c8ef5021e3c0409d82a71e16164477e828305123be477b95a524a61d6c3d5922b2b263c0c8828efe82770be405f8eef00123c1c2758f0309aa008420c8ef5021e3c042c887a51dfa17541448ef68043002478380211b26169477c4021821a3bb40108111832e3bc2010c4191dea043c7808efd00420a0c14482911df23bdc785808503821644ad292e0804311c4010810d1dda106477a81111df60ba477e810f1e0211dc782806326f6073c925927d082a20fc09d8211107520fe20c8ef5017e3bbc0868eed00c64dec0169303107e3bdc0dd877323523bcc9748235068a469c77c441583e60eb403d95d4822311c4088810d1dda4dec07a86f90043002478380bf1dde008401381cf010e3c0c20a84eb28620362088c0091e0e02fc77781cf01ae04440438f0309d614e2088c10d02223bb23abc415037313ac740413f8042009c0e780db0371002601680091dea3bf414695db00123bd477e828d021a3bb40cf810f1e0211e49bd80f5027e49dc0428d76827f00b409f858f0409002600487571df900264218ef9021e3c046f88f0b0b2253f40868eed033e11e49bd80f5027e002493b475790863be4a7e81cf0ead37c64218ef9021a3bb40cf810f1e0211e49bd80f5050a4a540b78dab805a02141198ef690870434776819f021e3c0423c937b01ea364c6d58f0b02de00b44214dab9b260434776819f021e3c0423c937b1afb1644ad28752908702148618ef68ea7385474f83b6817f02fc3a9483b82be3a1a05fc0bf1e16008401381cf050a37c405f84111e151d4e41d8efd05d21d4cacb483b9df21d4c20c8ef5021e3c040868eed1dfa20eca6e8e870c323bc241dcef91b2602fc785810d1dda066c041810f1e024dec07a81cf24ee11c423c84771e0e1c9c782475385f202fe20c8ef5021a3bb40cd8083021e3c049bd8591080e02fc3a98ef92bc63a1ca8a8efc8ea753f405fc1cf107602fc6c98ef90ea63bf205fc10f1e02101c20c8ef5021a3bb40cd808300c64dec8dd91bd10863be4ad295e3017e553c74348439df63bf4421883b821e3c0420384191dea16440868eed0336020c9bd80f505d21be409fc10f1e02043477680f50042009c0e780db01b2103c2058f07027e3c0a20cc02d1dfa0a34ad38202822303d49bd86f8821f0434776802f1b1204440cf819b1e0e3bbc20c810e822347540888ef4827736ac77c4111a6f620ec09d858f1afa3a1c77e951502220ba4acbc1cf0685545614182891df23bdc6c9821126054756aeb813a9afb0434017801b23aa443c06283bd22621114ad0849c90773bf441d8e8707fa008401381cf01e203641488976907720ec09d8f090b4e3bd410895c4907702ac05b83fd0276163c0868eed26f603d401783bd08e204e489694572b59169601080272b2d04ee0178dbc8223103400d811122063a1a088c1111df2364c01783bf0b1e0ef49bd813b225a547cad641118042009c0e7811101e657944bb413b821a3bb407a847102750446a7e810d1dda4dec07a802f0042009c0e78d8901b2036c77881970df2020c777810f821e044441d43a985d2081a086d5c7021a0be678582a785223bf2086d5c7021a53f477c410d854e3bd4016810b021a36247848efb05f2081c2d29514854f56946c9959f2b8e035c0848eef010600bc1538f07081235f474395e31e020ea42c783be8753364c06183a92b99578e6c985910752578a6bed59f00ca0424777808326f646ec8de8d7d1e02553c05f4d7dab8e035c017814307790a9e01782a7080e35f478042a780ca364cacf95c702123bbc041810d02164dec01791bb237a3bf406b82891dee070405f82a71e01567e084959e854f36242498f090b360a9aae3cefd039e0d0c17b8efa9bf33bec6fc8f08a52b008401381cf01b64a529c2c5ab0b6219e29bdd37b04e200b410195e926f73bd413c8ef704e200b411942d585aa4dec9c255c1880e100c7808f03011e07e21d8c4070b220ec203cc21100f1210e0e78daa862f03cc0e780692b8257947858de51dfe1d3477983171dea06ec4218f0103f253f61418efc9087560c78395c7108602fc782875b02aa1eac77684792b250c5e079864929fa4d5c18b8efaabcb0a1494a55e38e9a3bcaad1c0e300ed531e13d94c6ab07568c78480692b063be4ae095979b223bf2ac1d1890e9a) (ReplayFast.packedGroup 6 0x3bd400180792ba6002a002c003000a3be413b83a8800b000c03c80052ba63bda002cefd00423bd4002800d1dda06e4743807901b600240e781cd00f63bbc3f3803b1de6094c3b9407b82f21dcc8c2850b2b1d008677d807b03723a1c03c80db00423bcc8e4870b0e9e000c77e82751df20d3c15e82351bb101ee001827d1e1609d4adf8ef88043000c13a95de800b000c0dc8e87000a3bd413a827d04f2083c77c8f0b1dfa3bdc7848ef31df60d3c31c8253057900160878efc8007000c0fb8ef903723a1c108807b1de9000e00281b900423c0c77881111e0200347768e8703e23bd40018709240647a43aa889f08e2163cae488248043003477681b90806100401040039de207c477a800d1dda06e474381f700f23be400281111e02036c03a810d00063bfc2998e130b1e11c4a8f912d104907c60f88079018656ac0dc8e8703ee3be40f8807901b6030c0e781fb1dee0a9477e41fb83e200140888f012bae1cf203dc1f71df200140dc8e8700f656720fbc00502223c0403c80c50186073cae08f0b1e12167c31c910c83e3001417481f11dea0034776807903723a1c0798ef10c323be20f8c2e902223c0405b800d1dda01e406d81b91d0e01ec77980f31df2544c3849203027a11c43e28f088223003477681b9080e1014010cf0b00423c1a03dc1c500f2030c1028f0925821684af58f00800b3bf40028ef500f6043ead3807903723a1c8cb8ef30426574203dc00d1dda044477e80051dea01ec0068eed00f2036c0dc8e8700c24844001803b0df23bcc17481f080f701e400481cf010a021c0418ef71e063bbc0e681790ee64614273958e800b003477681b91d0e043c1a280050e1e1d2477881972b1500160fd807901b606e4743807500f60004002410f9dfa01e406181cf067d01ee0069318800b043c77c81fb001a3bb403c80db018a06e474380610f3e492c9088ee70e124a0c002847100f607dc1d6858f07863c020fdc07903723a1c10895d083e3071403c80c3040504360dc8e87007a01e406d81b900ea3a1a009c1c5239d003603c80f3021a003478084891e0a3be41538ef504ea06e4743821100f2036c0fd801303e21d242c7945683f706e47438ef9054e3bd40fd8747002704340068f0109263c1c2448f0500f2036c77881990a8206dc77d83451dfa0bdc6dc400d9df20a9c77a827503723a1c108810d08e20c5c38487a123d2003420c81f700260eca006c3170e123be41538ef504ea043423881b91d0e0f2c7828419090a0034783431783723a1c77c82a71dea084403c80db2b3601ea153c10d00f2030c6c48147054e3c042478497252d0a9e08681471df201e406d80c303723a1c15387092a2656aa153c10d1df211c403c81b91d0e1e8477d9599054e163c1da840725963c2a006c4050f4201e406d81b91d0e01841db800d2b961e7a086d5bb021904fe25784b518a104360dc8e870012073cadb814a80f304fc1b38f0100f2163c85a84150b4a124c98c407980f23c0c78583671e0210340e7806f1dfa476477b85d5062e3bd408695c504ea06e4743821124a61d6c4078d990c35105603c8f03010e1054ae283171dea09d46c980791e06021c0dc8e8700c204341b38f010422163c29995f11dfd105608695c5062e3bd413a81b91d0e08446c980612bb101e677e83671e020dcc206810d00de06e474395c5062e3bd41088d93039e476477b876b113e163ca8392532b9e3bfc8f4803d0e1201e41e68f050912550c776819f1e0d04364bb84151e0e3bf41b38f0100de04346c644159dfa0d9c780806f039e10242008f0b1e060a4490443678012073c29b80b706ce105423895b902951696ae58f068a6f0c5c77a841903723a1cae2821104ea16946c986fb07963c1429b8ef08b4b0c5c77a84192b8a09d40dc8e870422364c00481cf06ce1054238814b05d220f220cc5910751105620c8405082a3c1a20cd5c5062e3bd413a8d931afa0ea220ac40f03723a1c20a95bd08491056ae283171dea09d40dc8e870422364c7d183a886cf0d9c1d4c13f1e150d9e0dc8e872b8a0c5c77a8eed04ea08446c981cf1f46101c6be83cb08e211e47828f070a962c6a18bd5af062d0b6616c91ce862f01b4ae281b91d0e073c9048f0306ce3c041d4831686cf01b40e7840d01b200ac78485a71b790c5e03681cf062e3c1c20794db01b23bdc09f8366862f571409f8f0b2b9609dc1b283ff010e364c0dc8e8700c200240e7924b248e105441a8317076d105613b8d9303723a1c0308e0d0e12163c91795dc8753084c7798efb25ca3bf21b3cf0b0baa229a192c1d104090c5eada95b2837306e478442f9a21e46d4ac342f584ee492a0dcc1b9062e3be20dcc2f5027e3c2caca80f1221e007c3b595c303710bd6a8c8d93027e3c2caca8eed1de2560c7838409032e3c048818479003a013c9938eff2b260d7c77a83b70b1e0ea483f42a79dfa030c9178ef301b6073c17a873d054a3bda0fdc2111b2625ca0f8c3cb079a3c042998efe83730c9477a413f837203c4743810f1df23c2420886371df607c477a821104ea364c153858f0b3e3c0409f8f050d6217440fd86fb07923bfc2c08ef3037607dc8f487092a2507ee9008f0700420be209fcf090b3e3c042c781b901e23a1c0878ef9082218dc0f88ef5042209d47788d93027e01eca2b8f4d0e12))) (q (ReplayFast.packedGroup 6 0x4ac23551f9859e47e29a6c14d12293d9604783791ddd112635e867908923d9299ec50f03153d96223803286f30de47b25327a5d609aa561c4ab096a2b0a39cc31d06a504f6203873902794c765748a71053a2a728e1c0f901be00fc8e15319a3fe035c916508b875a12a4845511f88be447a962c5ed071a0fca858c1c104f2089a447d4d7111e4c0a17cd5c30b4e00c417c80c3040942a60d18de6885303042145025a16240942ea90a8a23b4b1488e4b27896e12d45934f798332067c7bc52d38a0a28327a4c505145901360268dd480073d240014db381a603040d38db3209906269698188a61b06240c8850b0fb54c268bb833aa60700e40718074a5a74b4c8d652f1810a09cc92552e9a67a2d7c2f48d58a5c317b440f49118ab22442968c9730b7944d628c91349b5f36bca2e50e98cfa4492194c7890d520ca433090e8a2a7454c2705295a52a20a2965c5e71a0136763f087df0f2221446ce52c5a62a4c72960c3a9051a3d1a6bdc0dd1af525f621c897ca56f10e4883897ca52b1b6c7b3465b903e497493a865b225536766ce912a949b140c5265281a1c2487224dc441093549fe4fd8501140149de62c861118b549863c49060a35746ac63f449b89de11044978deb0935495e33586710cee51ea915c10b2b51489e281934c8a2f0e34ab0447d8d0e10d428b847c80db145c036520589861daa900c82f0e024ef2095c11d025600ca884c195221147a62f793d09dfb142477e4f018be23c02311c68b0c453c8e2548f22a3cb0654a6f4843807a210a393c1ab0e4d3c9e2f48f26a3ab0214a9c44f5805a13d20eec0f303b93be63708ef89b3f1b9c6cf480f8dca203a30dc1330c35095612a93b2a39303bc9ab4da981e636a237ad1e50de946f606e950ca37711cc9684e5b8a12396a786c0811e1946d621c9530a35b06848d64d8581da38220e3c1c71b0921c633f88709ff317e47fc51a78bca4fe28cbc5e52805461e2f89260a2f7178c9cc51718bca4d923ddc4cd0f7513d600d84f4a2af049ca3151358a024f62895c331065139862818e608f7b13f43de4cb186d60dd42364ca399461474658510d80ae45c2884c0df0365066e0cd951aa1eb08e4a8e507f80aa0db41cf501d83464762145c28b1c553d1e3348f468783199c33a866d07810c7e370831e9ccb4af42ba47778a060e4c25a8e64898304b4153442d8a0617c43f74347868e10b224fc4c1093e1dda727c51d1c9d405634c84c10d653f462fc8dc49f931a541d685591f4707cc2cb4f4d8a3a497279ac69723d64b9c990828f1ed93ca634384b50a021faa791c50126a13c5636e83c49e1717b431747e98a021fa22ccc695075a16622edd16d0542176c42746d58d16181c90286d49ceb19fc73a4f098d1a4b5c97a86d89e0f1b9c89a90449e0b049c0b54f03899a457a780c50526b93bfe2f790189dfb242ca838e5a9df712dc9e14ef98d2e455a2cac5590b293bde0f9900490b312dc42c4d3d8d7a10ec9b48d3c86cf1b941b34ef5a03a3cd411c90369de73bcc6af86111ac13bce30086071ab9077620895e0808308340dd824100820772778c5e50be62c72777c31329e204a48bb46238abe188a776c67d0cfe3262465c8cb0c5d0c5e30383169dcf02149404ed7aa0e375a75fc56326e53a7e2e28e86864b0c24185828d06493a1e2fb85869cb31b7455b4e2d85060afc06091a49c2b0c546da4e0d864251b44de431f863e37e616f866b0d6d37c60b687e49bb339e43e14dab81d2058224fc4392226119c02c839f06d6053c24f4da5859e4fb26ccc33b2055364e092816a9b130b243094d7d83ae36d26bbd4111b6934b6a4b86ab1ce620cc29f879d29692ade2649242807700ec2da410d894e04324f1c393071a327a4dccc7d0a16143c76b497792ee26ec19889b892ef0cd419989e280df01bc75f49739b860ef2467cab7119e0e2c55348f980b2360a467c393156d1f4e92b898e815712ec3e887d30f421d1c1d780b7015606ca453c4050a8211cc1d795550975210e1e694d524fe568a395c0f90e5520fe0c68051031509d6030821104ea4842083c107256d20f6296840d094120ee371831d261120d61678f652841209636e8776901f17e498647e79cba079c11e47c583ce51fa1e0cdc307811eae16392bc8f4b079c152c6d1054a1dce89582e48eb717d45a94753a6ee15d239ec4b524791cde2fc88f88df700b400d81ea8df32b442ad8acc8d635264172462787260f3a30dc67727b50b8e167831302520b8a30cc1e5025e0b922d2c2cf0626442229bc3131b69139e167831322f511d6167856327da338a20cc37f25dd1056a048630846f0cc44f5400d801a3ca478a82371e450ed6684851d1a590ea6334867706110d9e15a8354869f17e421343178bd61564467406d89fe179c1ed8e2d2a55004e036801285eb09e498142a78986444a152c39707321194a3f411f85a6047c8b442538bc64ed211ec5fb0b1507ee30085e30c5d07de2918e7283e343d43cc41cf85de11d48b641cd84420b241998326837319ac33481312a520b941bf93c4822312ac086410fa8c20d6a086c4310726141422b407b83ca04cc1724079a30e4eec67b403b8cea199c183402181ce0bd2006c00d202a08f47e8400d848208e47e4400b8d9e0642004c1a303110016474801f2659000e00282e90042) (q (ReplayFast.packedGroup 6 0xb062f685f1198d03ae07582c0968332841c98cc8966f130c8ce4b33853a29924f5c2a10829271e1c98c3e9297001c097949c83ff07fca1f49498d4a47b47854945886239d24a0c1e70bf64aba49fc31d20892476373835a864714546cf4007800e0c8a479ce79104d135e26b82e491bb04c472486772a5123460988e490cee11a2463c8c705c9001e18e8006918f19dc75d48bb8a12432244bc6e32541219e0b694b290c3135474047cf89aa05d226bc67708d9005626b80148f770cd472090d68eef04c417c46ff8bce4a32003c32306260c8c00386ff0642252a37fc00711ba1ddc0038897123a22ec14c83350d121bfa3bbc0070eee2374344891d0bf21a9c41488330fe61e243ce87bb266623ca3ddc00703ae079c4a0932312891dde0038949123a001c46e889725320a84419879d25ae23ca31cc689251917268af86771c9116be352847d9e0220a2230c5fb1c89117e2f8877686cf17c4aa643558262231ca944323a60a049443342ad8bca431a03fc12d116901b615685c922b60b4c33b845f025a455418e806d08da016c0198e3d1ba901b603f82ad0b5e130c252812d22b619dc9db806d0cd60c8c33a831d22ee117c8aa86d109f2144428484610b0a07ac00f92050b7214c499d943306aa48f4842907c86ab0ccc4db89cd134249a44e3407f855a456c33b812d063a45541aa807f08d90d5602d85811ba901fe18e812d22aa16bc03f917722b6130c91586250d9e0d6a03fc12d22b619dc169831d08be455403f94e306ce11b203fc45f025a0c748bb915522b619dc335832300fe1ed42e482d30cea11f41aa85d10b9a18e42de43558b020df487d407f80fe0d5423686e50b02174223ec5af025a0c749028cb106cf1b3c1ab42ad8b9216bc261915b0cd60c8c169845f025a455418e81e503ce00cc1568cb10f760d9c2e8847c8f771b3c18e917722aa48ac1ad86258ea2058223ec31d20b50ab6096915508fa097c8ab81e7063a456c33583230b5e17243dd82ad29560b4c22f81e51aae1d448bb85b91eaa130c25281d7068a0584ad4814b1bd60d5c0c986cf26ba0dfc3128ef31eea3d147ce91c31f7d189635588290fe615d4430447d825a0c742d784c322b645dc1ad87390d9a48ac0b0836908fa09aa156c31d0b920ab43e780c1018a509431247cf825a0c748bb915522b619ac19185af03ce1eec26192230f9e48ac0b047cf8b720d9c30f42ad863a0ab414883528b7319d433586710cee16e49fa95728f77257c2e845c98b5e456c33583230cea19c433b812d063a45dc01580c9031e481494b85c924f64a2c2e885b88b5f04b48aa915b0cee11a418e85ae8c07016c6ea45b1866626f22d7c6cf06b61d440b5447d8512495a1d1c0d7068501b6096831d22ee0e8c03687bb099a3c92036d15b0cee04b4301846d0a1211ac26184a52a5216bc18e9177074619ac19182d308be455403681e90f9e27dc4f589e90d0e1a9441486a90cea19dc23e90d3074e0f5c1be406da2b619dc096860308da142427c846b098612942d7866b064645540eb831d22ee16c46198bfd182e308c1c6806d187516c646885b1183654dc60745b1927e2dbc34485b0927f1a1c2d848d197de54dc5f84603863a180c3bac95f0845180e096915500b60c748bb83a322b60b4c22f87750c061f3e01980070f9d180e1cb860313dd1f3e47980328eeb04b48aa845f00b6378a301c12d063a45dc2889161031606448d88daa8b5f117c2d7837f025a45540eb831d22b60b4c49f91770746016c0198397184a17c43358323185a15d43fb882f256916c61c685f10ea516be096915b0cee54a44f6445f85a2456a1ddc6030c5d0be6288846e85e7427c84b85d520410b8ea32845f22190a9e5998b4109562cd2001c0f10006082e025910e8007000c3a682e683a30b8c887414789a60506649907880071d340ac80030cee0b9205dc1d90eea3c9a034cb272925003669d85191a95000e975815900d2057c2359103003a482c1b481530b6216bc3a682f9001a1b24368938503220bcc8e4820304ce034c06b83bd1bce127405d8f13227a000a05dc6d10d920f8405d400da64a003208ed46722d900361b4874d0b5e440c00e920b0036057c0ac806905f202e49c282f32392080c06987cf04da11ac001c58900062f8474c9082800716240068f5300063a647af400d8b12003408e845527fa2cda08ed0251391042e8fe80b880d30be43a6804f06d601a488780c502b2057c1df9399077901a61b5804f00d223440a3810b03fe443c05e81410065042e027836b11a2051c1ce811d077a05340aa80d50296042ca8484690d964e1208ed1c911a2051c02782f90e9a01a41dd811c828f0daca2083bf092e123c06b814d028e082c9dc81d10d960a9a468c36b22024dec8e4804f05f21d3403495b1023b0dac1ce85b10b5e0ef421c84c3273204749d981d100661c94046808904ce003476488d0a76747f4a615399873a444c3689321073d4dee027910f06d63adc0278069017a0314a4583bf077a0c240ff85ab231a4022814cf2118da12a462f5011a052412c13d9010a05309cc13b9028a6ef13ac8c24f118102021c788537385320a845b353698cfa19fc67d5365810a02040438f1ea6bb4364236531f8a0a0e4caa5524986be4922804d009263d4926033840724914d5e34f91f8a6a3) (ReplayFast.packedGroup 6 0x1294355845310522fc43f9843b037254a41bf85bb0ade2fdc2ab865f026210eca94837f0d56209c3bf88290f721a248718e7305da17f428a81ed1cb616f41eb875521a245745f9447d8262144446882f903ae4a5a229c6ab104e4384739935f0a462fcc8ae8bee864701b490441f780d22dac198806d16f501e66508b4119b101a6776807900d207dc6648cd517362ff450e8ca10bd636043c8918b02da142ca1a41f783ee283403c81f700d20c8c22984a51dda12ac50a847d093648842288cac893717ac24d87911b01126e25a918b02da1d847898a1288fb12940128b8d08a3141c2284453894a2fb438984ab0a0e2fbc228cf130a56375c24d8deb06e61282191ca1508fa283217ac2c90d06438c86d90ab1052209c4198e7103321e243bf879d081254b417692d701ce0bd20fbc0790a160c8c25281f7024a0c740c8836902d507de19181f700d201e426a8c950d0611445c58c9f187e0b242f58e530c7237bc95a88910a8606642048829104e1e24870877f2316073c9dd82ee88a30c8c03c84ab08a248844b08cac88a301e419184ab1ec601a464a833b0bd60e6c31c812508a611447af4f63804a25845c64c9599323dd42558961194d0c8e0fb807900d20c8c64a850b0d5620a4413878921c211f45c5918b22da05b428a84f10cee4fa2191c1f700d232541918b99189a39f635590e31ce60b2485588291066102493787890f3a462ca96834904f6039c42043238d0642e42d78c9c83ef07dc03c406980d2287403489d3204a01e45068a15021e12943b084b51426141c3738e7c80d301a41918bfc9e0f12947b143239992328419185d107360e4c8324e818c022334740884e86470cc418e8c4e80d301e428581f706620ccc78384a51f660c8c092831d22aa06440c594b71ffe01a45914fff824a563c9114fb39e422584a344f63863a367a783cc9508fa327c85c8c9c992b331c85c8cc483ef2fd45f681f709561c4c5f78961824a375caa98e0483ef2dac087c6890b5d01e60878a1d00f2043c7768a150d06286c0fb85eb103e43844668a1880f3043c03c896113ca16c4506907314261b9c18e893f06b6469415990e492c3043c4e987f98d1228342d78a14821f3bb43fc810f1942332466a8b9b196e1a3c2f5843309fa497428c89611981043e3fc8079192a0c740874c959e0e1a2464a86a49e0f3bb45cc8b9327664b8a087c4a5024a51b40b581650ea246b40874d9fa4aa3c1c6cf47f98d861b0403c87f91942332466a8b9b196e10cc7b1884b0fe61b6c1c9857508b6075c08a91549ec71a3c4668cd28ff34ad4413877f00f21fe476c86891e8a0b2417781351d3a12946cf8c9329da4fa27a2c4a506461c4a76cc4a5004a0c8e19188908ff34ad441390e11db21fe434492b5104e438423e8c9f119a327223ec47d25693b666638683119a331203cc079143a40947b141f79e8a283203cc33b03ee3b642528eed024a4d74a348f631992335455780791f0b17ac7ff4f63992a4ad276cc5d11ec507de19d85d103ee11c484c8ed920b53d8e904919f07360e4c8434ed982ae057c0ae8fb31f0a3b4c7b180e31db14eee07d8528a76b0a741a453b3971613f45c74c95a3f620a477682c10fde1414a258c94a33f2fb41988c3e8ff32e2c3fc8b9883ef17448cf87610ba207dc8cfc33b233e42646499399824a4d728cfc125233d4dee65b9311195d1d863b08a0c941f2e6c74d8b7a83ef287450881f7141d4d762878e0503160da48d68162a33f0cec269853b0a1e38140c58369235a3b4c7b18f851f66038c01c8197233d074e0e98230a51319f49445351aa06473a982c0c308494b462819230a55f016c841528b86264a2a94bc37f24194a2e0969176a417140c509446d88da135c21f843d03ca077c0195025aafa40945ed51e98a2211a4237843d073e01540c847fd8a2204c446882f91d76016c6d64253844217fc12987fd23d148265fa8331188d4816110870697c32f845ed833515f547f6339867725a147b60d1818aa3b314447818127099a1554751818a8ec328742558a0e85c707647b482990ec1001e00382e2a39f001c9ae4449800e1122804c00720113d960038f64a387001c9a8406d800e01b2886c007221904ae003812aa03b001c80e4eef800e3bba783c0071e0d1f1600387c48f4b001c3d24475800e11d2358c0070d611f9e00387e6820f001c0834e8f800e3a3a8b8c00728450a9600382a4906b001c41a515b800e48228a5c007239d0b6600382d8a24b001ca715101800e52a272ec0071cb943ee003949e8e4b001c3924fcf800e3f3a6d2c0071b49436600394988aef001c2bb50d3800e51fa864c00729151bb600386eca18f001c8ec421f800e087a712c0071c4936360038d8c9b23001c6c85097800e452a842c00721f5036600380d88067001c0195083800e43624b0ceed12c204547028091263d25867768b4112c11bc63788aaa99a317942f58cd0a08355e44fc5025866227e27a8c11118811fe636183930b5e195c32c87f91ea140867d38a149f7f0b3c4b943cf8a0a0e4c22f86570cb21fe41e74f9d8e262ff27bad04119713d4e2f985e516593d1627e8a109e4b45d49fb93de9d031c042f5940b0c6139061508aa69bc7075c70a4dd5886245c26d5c3930a0a0cc48924cb1805a50125f0c33306622c3a5b7c0ed084d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bbe27f8a3c96ab140c5aa4be98a063092585cbe906620cd45854be9963e0ccc5f44bc9a6720d0a5accd4f19022f245ac8eed1855268619989a099b712c425b8cda960b0cc419a8b049ddb08848a84ed982ba0d5a6dfd2391b7d3aa62f692ca9d3b158c973836b083538fe21c85631c7d3a6e84184669d27517c6f54e7d8a0a140c67a4e53a106394a738c5fb28dd36fe102828104d10afe07982be9587030c6df4a119586284272dc40d08223aa23e2c12b0f89394e09593b69c9716342c390bd0cea01648b44dab8842107c6d84d77840a51f49c44bff97fe12bc601413f827e318c2558c5499b32d5c25a93c0946328c45114a498a062922660d33504d5329603684d2994739fc5624ca183c63bba5f2c5652239059e1898166938b0cd44e24b1996320ccc5f24c998062007c0f5422d806208b264ac16502d2012c8814bf189fe28825c5c0c127e51bd603e86f495630dfc97e4a15a85633ba508cab1095e2ad2507c01d03ca0b940288ff892fb0cd458149619aee0b8246dcddf02c520fe65384ab193120eea258a20901f54bc23447f98da21b3c32647e3a36a12fc1cf897c8ae706ac06c45218a3a3ca2142c29925ad00ee34f8283050a00ea24dc5ef053a5512229c44322e10cbe27f8a1085eb140c65e40fda64601e61bf81d711b901a61c48a1d00d201e41c48cc917362ff407e8cc10dca0b2433e82f51942334c1978cb7101e4b44598432f85ea3284669855b0bca04c4164867d0d1e13ec9af85192462212c4048b310fe617e46e285730ce2392a17ac2c905ea32dc35e850b23ea334c4608b3085eb19f43478519086620242ad8cd281fb01e4034831d01f901e61c48a1d071201e46608c4f17fa332433e8b9b0a4232842f881310a22313c5fe833117360cbc17a84530a7e062c24d916c8a4319f428085f1065f0cc434781f71e9a207c92e8cb7195e49d428a832e80f30e2466480690be219f403c84a5143a1b8c5fe8c4f06622e6c347850f055e14148ec8ca0855f0abc92e40798712287403486e30712313c5fe8b9b19a6476466485e506620b2433e8ca100f232dc35e863f1662141491843898a4201b41c445b18a1a16c2312c4bf12f916c625f8554871301a4290804d0712283450a89e50c4a14142f89019107616c21c4c389009a1fe2290c04d00d2409429089d30fc620fc4fc8a131d361504448483fa04a1aac73989e5104e11f4a8047e38fc6143437184a51d3a15523f1ce730a2a1334371850d0aa9148602685208c4b4d3c5064521a04a28542f892d320310e569419252871301344e941b98be24062091d2bb033503f6287891d208a257c8d281a3031a20fc474404d81fa01b403480fd02461294092831d22aa257c026816a824701a407e812303720b249378135024a0c748aa895f009a05820dcc1b917ea2fb41e78bf2837303f403481b90dca47620dcc0fd024606e478382c924de04d4092831d22aa189448e41b997ea2fb47a2850f0d5620a43dc86db0be20e4c28283fb28721172091c0fd17261a0c5c58ed90b5d03f60dc80fd02460e241ca8521188a51dc8b08c408a431a2429088db0fc524be65185190a46329246dc4a5024e0be41bf916111223a6c9038541261d1f8e164851121b620a43c491632255148665c947726fd0e561c4812301fa0cc4622813128ee47a42618c40871301a42a180fc824701a407e854317e651dc8b08bee81fb06e43f188db12c203f4091432f8a16418449741238cf646542f881230fdd03f616486890d821b0c8cf8331123e246ca348c451ce21a9493794770a2a14642908829104e310462187890db61dfc285892f01fa0bb40b6832f038204e4398916f07120e524b0cc992412311c7ba8e7c91b71f8c034833b0372236c28786e317c247d435e88df9bfa02e246dc50f0dc604940c5816d23161e2c3c891fb10a61aac8bc84a5055d1f8e034833b03721a245fa8bed0fc63e742d747e38a1e1b8c3448bf90bca1f8c57d935b15011f8e5fc85f90da6199433686bd0172029c1eb913d23722fdc87392eb0e9a472413441b980d22e4c5b581b90fc62e44a3b916117191f8e5b581b90a871b8c8ec41b996f62e5c5c5867b1b5501a60dc80691439126e0b6884b0f12462a23ed0e124ea45b428a8323231507de28c930080d306e4034813117fa07dc2888cc919aa17ac33e8b9b0d1e0bd421d95290322062c83f816d1cb6462c28a92c688a74dbc8be8515064705b474942f5826232dc8b0937b09f63304151c4cd26b907de198806d189d06e6034806d06460a8c03481b9142a286c09684a5233a07dca80889083ef143475d846f0cee0dfc34492bd241906e61918689054607dc0dc86a510661e7450d921513f220ac17a432393a60a8e1518069037207dc09884530d12144419186a4854701a40dc81f708fa126c5cc85eb00da0a8a24dc1310a2212943f1911326ba4332151c6ab10661e74871860f0c1a39cc5bd88df11b6283c69692d703320a8c61a447d826214445c992b5064720a4930818a83ef27945fd806916d61a245fa847d094a42e45fc41b980d206e40369024837301a40fb813103720cc41918453894a47a2191c32300da3132191c1310a221aac73990b9104e14548708323196a10ec72d952920fe0642191d35f0a4632f48ae8caa837301a40fb832302621a243608bfb08fa) (ReplayFast.packedGroup 6 0x20a436d813f0a8e18147908023024a06440c591b106d2058c22b872118d62c4cab38a928e4320a436d871fa78e2f8222bc50f023e45a404c87e70cee19c4168837f0e4a4bfc22b854d28be50ea302c5470d463c8401190b918b9151e2878127099a062c17c91b107324ec4390413f8d121a9c41486a90fe603f409f851f9e421b6c4a48bde89eb03f434486a710521fcc354813f07771e1462b413f8a1e3c0c09384cd116a10bc0c582f902da0dfc4c790eb18e103f607e813f0776315463186890d4a20a436d93c718890eee07e84f50a8e1a2439e42f18d821a9441887ed105e1c0417883bb0c5e18d45318b070c0a039c14d88b711722d1a27ac68901fa04fc352882f0e0220c43f684f50a3e1b0c36088290db61ee438f8115124631043de838b18c20fec285942892471a9441887ed105e1c0441486db0d46008c9e3891a8e3f1c7c7b7919a8a3f1b0c36086a318a224944918c3f0046147c62e4c81a1ca2c5a39ec5e70e79151e9358c5089eb03f427a854697bf315c63293c7188d252636d87f30f0a4a8c7a84785a88a30fa2a3c689027e31542d78c7a8a432f7c1998b1289eb03f409f84f518ae148463244f58d121a9441488271cf23c0462840fda19e151c07e81270a2238f434485e7247a4e0484e84f5210a15da07ec6890d4a20a43f9878518f603f44c747858a8e475c9358c648a8f1a2435185470f0a008c640860112911e168eb8c7a8a8f151c34486a510621fb48eb922718c9151e34486a510521ee436186c124ad147e1dd87850c5e18d42a3851f23b1495e2888127032202441fd837f11a1246e48d891f189a521c78594c90c6a0664a7c91d98c0a476a8ebc68900f343c403c9206945f512c5175163858e458a310c6bd0a0e1882536ca6d0f762a228a8c5f119f1180e1aa8602968f140458387eb0332475a54bc299168d29fe14d8b1294c72a5c5488a6314fe0ccc39e42f198ba2c2c178435586aa4a6c1cb8fce9d3316bc963462383e6188a6c4c39721b130162f38c05066218e25acc2112055180ea3c81310c060d5257ecf9d03b23a621b1d25704d10056344956121b620a433d855b0c260d8c2d790db105246dc8bf86892ac243c4023855b0bca2f7431c80152412076457e4b1196b207642d78b1096b316bc5484b1f8a0633ca524cbe725190bc658f8b590bd21cf2111cb05251903fe8ec8a48802b436c413877f10521e24344867b059252cc8a882231b120bc407f8014a6d30f2476742eb88621a2417552b78bce18e287dd27b0bf6161c33a90fa95ff47cca4b833115fd4a1e2818638a4570cd44df42eb8abe4a1c1d6859705d611fa87dd3dd21f52f96a2589d8939f0cc44e749b7866a26da475c5f516111f1647587e7047a19d403d458da4f617ec94791d10b1a0e643e242818ac62f9201dc28100753c162668f04879f12d41e750f5897e4ada7afc0dd21e915de2bb88d1a5363d7a2b5d29b11a107fe2b581fea23f0dbc88f44f5805e13d2788c0831e211d9633d936885fb0bf4915426d84de1d9413653598d9601240258190839f1a340e746fd8cfa1bf2908c0612421127e34c849e868f1b0c1a3427581ca09d239ec5010e7936de07d8db68a5306742944f358b823cd23eec4ff0fb94d3e2f894ea86c3021c1b05343859e52e2593cb272925469e28291a6a30f14148c347a5a4f61e923f3d27b0fcd3f3e7e7812e975f140c5d7455d870615742b74b27a9362c9c25c8b34946328c425a84af143d0e26351856d25460e22987c9c9066627ca766cecd13d14a8e36195330cb24a8a5eed30516220ccc5ee5305866a0cc457e42ad8ab60ab22bbd29b0aed0ab621894b105592f9e9808b1d06662f9a980c33506622c226eacdd5275e16bc4fd4dd58ada1b0c19a89c11d3237544df52e7940e0cd44e452e387164f1c1f38d06a5a316bc76852cb980e0cc462d52c798120cc462e51fd8cd247f295ec33113e54aee34e8675257643623e4c7c9292d430e86185b6a49b01ec9fd517da49a45f25d4d23d0c724332227c67b0ab6481c2278662967731745d48d0116763bb460452bb877216f294bcf3d28a149860379170a44342e491052538a062f0a926cf3d233d48864e493b5140d485627f8a40934b19ec37e928d0fea195c34386890ade2ec24d0c9a11349466e361919aa41b519c46649ef93de0cc450152098a0a140c55a51e981220fea7afc13111ba54a40f48f5ea3b3184487142c584be0b128e4c16922de56a28dac505144d467e2828a2897e314145f8517d8a0a28aa8bccba309562ec28b7c16b020205a28b1c12d05c92c662828c04960b2c1458c511d98f6140462b4a518a0a289250ad34314290ed61da851914a12f16219924c974b2f1425a8ba4a1cf040c17050e586662f8a868c4f5210942ae2828b7c96d3140c2828ba0825f0b7c173812f21b1252e4a582e495db252c86c82e095d72bb419a833115d52bb65b4833315d941ce28289fa8a7b1b0c29e4ef19de24d646425061a6e24e32822c50313b53ffe2818a4a9f6714144ea4f9d8a0a26aa7bac14317c9330666082689ec714342604f5f83c6420a468c511026238f44688469087e42127a2c5f50bce2cb2794c6a307113c4e40f90e122da15044244b299ea62ca42f48cc49e0f13fc52142a981da4cd2101c56305524c14101461d81ae1874101840d0b6d)) (q (ReplayFast.packedGroup 6 0xbae07e82cb03ce0e2403c8ce30d121a9c41487890bf620cc3ce81e726660bac2af42cb84460ab4165838900f245f2165c4f90dc647d419d8e4d1cc6057c05342ad871201e415689fa844b0b2c112438981fa088c092850f031646c4702925500f21a8c1c4802306d2058c2a68b630c3a42e4432461d8d121a9c41486db15fe4a3438f8bdc8a9b008c0f3811f22d202642a690fb0d62397433582d10fce474c2e7836b01a64ce49b1438981fa1a2435388290f12088c092850f031605b4a5980790fd64cec79483890a2e2c621c4c6890c3a4a341c48b048fd703f434486a710521e2411181250a1e062c0b694b300f21a8c3f589bb16311fae07e86890d4e20a43c48223024a143c0c5816d2966179c03c861d251a1a9c41390e110521b6c3f588cd137f3a6461847eb8c423ca41c492e28c3b1a2435189bb1809175e0f385d685d71a2435388270f9a20bc40189e913ca0bac4f846139356507c4df451fa1e2075c99942ad8d121a9c41388290cf6179431c8ed1055a3b3227ac6c31055088e03c86890446147c99b84f5266e1a2435388290db61bfc0f38ed11d9a175e3f592fc8a3f088c03c868901fa1a9c419879d0a3e179c31c9209138a14f635180228a3f147c07e86c10d862bfc19a83310d121a9c41390e125562c0a28fc125044601e434480fd0d4e20cc3ce88290f121a8c0f385fb22d24ccc33a858b06fe008c28f92b70d7e48247a78e7c8a3f1a9c41486db0d821b0c28f834717f630548a292c68a3f300c97e8c0c844701e407e86890a7a4cec00a93370c3a37549464015a6761a2400a851f0445005609286890d4e20a433d855b21e2075c17282c7002a184c21893050c724824a0f8e2f166914f603c86890a7a4cdc2eb89fb93de4ada2ebc5e525a24a3229ec0790d1203f435388290f12049429e85d713f652cc0b6818b13fb13e495b49fb97d24ada2ebc1250d121a9c419879d10521e2441385e52ac243c494681d724120b94163844f0bae27164158e7c8baf17e4999838d17d908968bf85d71c4209ec112453d81fa0cc434486a7104e438429e86a31377145c034496d8b5e300a19cc6c1068d01e607e833900f11c86286812d28861c8219cc689025a1434266846f06fe481c9db843f087a1e943c2850d08de231c8428581067242623d2c12d276e19dc33786690a1a1334237807f07f23bbc926861da676271494643f9899a1ff207fc0e9289101e607e868900f20fe430286ff01fa1a24353807907f21814096878510661e7427c8e3d01fe488452644d79c7a135c1cc90d2840742744b640ff81fe338c2df90e303c617f430e82028c0b04b43d243f9825a1e1434486a710521ee43c486a325360d54468856b0aee1444718837f072e4214011816d02ee06445b194b30122368c1fc91f307b62c0229ec9bb181d01e603c812d0a7a1a24302936d0dfd181634485e52ac243c431c837f03ae13e426b453d8d121a9c41390e10c0a28cc9558a4680f31a2407e807913fa14f499d851f0c7114f64fe80fd0d1201e44fd8d0f0a7a179ca4b49fb8d121a9c414878913f637c4a5949fd8d1203f4288929b025a1a9c41487f30d460cc403489fd08da27ec1bf9207181d27f6a228b0493f7144494d812d0d121a9c41390e108da0dfc90389bba55630924d3c6a3143e12c43b04993a2fa18e24a4c6890d4e47ec33d85e7289618e42818a3a907f337c2588c9e8abf1a24353882f1006289c4d5883f0abd21962828b3a907f287c51383ad141909be1b48de504dd1eae66d883e868f0d1ca60461b8c36343c25c8ca68c3712c49558cb88a3f2fa47768b5481fb03f428f87ab0c362192491c1fb18b9219634486a710521b6c4fe89fb278e27e230dc4cd0a1a04b475d8e3d087e186c432908521a522de4178803116d1faeabb837f022a1fac11e48db825a3aec33789868abf157c7d148b7934e188c50247ab8f5603f450147ab8d12156c2f290f303ae1a9c41487ab01fa19ec45b82e5058e184c46d89fc916f03f44fe86890f56045407e86a710521b6c8399577116d236e21888b78bca41cc768928c8f57147c07e84cd025a143423786890f5522d60ef914a8f7b077c358451fa19e03f434486a51062147c3de927f116a27f445b928d0bd226ea45bc9fb14023c8c82048b581fa1a2486786a50a3e1ef493f882f100622d476688b72ab631aa45bc1e719c6319c3118a92916b147c07e86890f7a49fc37f81e724fe433c35288290db622d48b486751da22ac411e48b5a4fe433c35288290db60454abb8ed08fd719d48b447bd825a4dac2f38ba90f4b25dc3c2c7a524f6079c3e291691c7a0e6486c451f8d12433c3c286a510521fcc28f8c4118ca264c628451f81fa1e1493f8689219e147c5d491ab0a3a1faa28fc689219e1a9428f88288f0b1a2407e873d93fa04b43de90cf0e7a1e123ded37d11761eae1bf920714051e162f38ba88e7b1a9441887ed0c0a489c63d46058d4a20a43f99445204913d62f38977251908fe3d5813f8ab61fcc309898f085e08fa07ec68901fa13d409f86050bce1414946454d8d7a143c01185fb03ce45a436980990d6243ec98d86770a9a0db4a2f44f58d1213d42268f210d4a20a43f986db089a2f7c4c98f508e43143c26682f92762236a22bc50f0322026478184cd1b5a0be209fc0fd0a1e1a2435186c30d4e) (q (ReplayFast.packedGroup 6 0x17e27f89fe809b00547b18078802b01e400a813f009a25dc02f8cd9266e18e202fc05f09722d5c31c84f90981017e26084f91e8a18e2026c13f002a01e434491610486017c35388290f12013411f8b3512b6300a121cbdd096a076e640833112f904fe03c813f03b6090c99b92b6848727f426041db827e005403c868903b6090c51184b71425090e25a8ed083b71294096912f06fe0b2c90389ee827f01e400a868922c2017c353882910661e243ce813f03b617ec0f393330e25076e34486a710661e74413877f10521fcc02685e70c72482411f8cef18064c8c99894ae827f017c198807922c21c4c00a405f802a01e48b08ce0809b179c943401580f21a2402f804d002a25dc1219337047e0baa00ac05f009a01e48b08015027e179c11f86390a062cd47768c02827f1a243518331066a2c0c19c80231615013602f90db10661e7441487b90f121a24026813f0bf6079c1659333266e076c165933713da0ce450481e70596404c36083bb13cd04fe02680790d1204fc121933703b5090e0968b37129104fe09f804d80f2017c86d88330f3a20a436d87890d121a8c8b08125009a17ec0f382ad22d24ccc33a823d06fe008c12185e70f91090e360824307ce30841a38c1884871b0496383471805013603c916100be436c419879d009a090c6ab86391cfa13d49044243809a01e48b0805f0bf2436c419879d10521e2434485e7047e18e42818cef0a3e25b2026c07922c2017c344804d04860a9a178c1f31a690a9e19886c1137e0d1c612424386621b0c121916121b620a435486db02e60e6c60d86bd0a160cec5fa838b1ae2421a0b9c4331ece0f9c9df83db09ba011407c819d02e5090e3619161180908fe2f385050c71017e344805f0bce08fc9b58977247908fe2f380790d1245843528829047e48f4153850318a908fe344805f00f245842f3823f0d4a20a43dc86a30d862f740118b0b17c20bc41c58b1707f6090ca60405f80be4dac34481db00be08fc34486a5105220c43f6882f0e021b6c3dc823506a212c4360936b044a2802258c2cb12450d4616581e720261b049b5835107773fe4812809129790d461658ed080bf01e411f86890d4645840f3812505ca19d416886a5047a20a4417883106fe1ec438087ed055a1b6c2f393810f7219ec3f79381046a1b0402f83e718de08948f48ff8855b079c09282e50ce217ec28586d300461ba202fc6c30d82315461f94c9290e0f541fd8199006e017a153c67b0a0a1fba112c225123508fe03c8689047e3bc41538c7b0a062c1491e42a78d120a9c9b5897703b50a9e3449161162243c211fc689047e4dac0ed823f027f01e44f786890d4a20a487881d725a2130c09f423f80f21a248b0823f054e44740ed42a780f2458434486a510521fcc2d783ba847f01e48b082350d121b0436186a5105220c43dc86db0fda013411f8c56809b1a8c28b804c847f31ec6238225a90e53241c583fb03320d4468b41db8bce48f207ec1251c0a198c0c540798bce03f403c81db094a08fc07f8225054e0ab44c9861d0c710ab619a922b09562702153c4a5025a467415685e7054d0ab619a957909622702153c6890d4e47ec33d8639065e12c4517423f83b601e434480fd0d4e20a43c4823f054e336419a895b0c7214145ff423f844a01e4252812d233a15ac3028948844b076c03c84a50d1203f43538829047e0ab407f822505d6184c52842258fe6089207fc50f024a381407f818a855b04b43d2850d26f108fe99d823f142a0a9ca0f8a10847f129434486a7105219ec09682ad259e156c11f90f2855b129434482ad0abe17220edc0790fd612dc0ed84a50c4e1c7c16586a30ec11fae03c81db094a189c38f82cb134d1c7e092933d1c0a198e8d895488c4f0b2c1c4c6a319250b2e096878483b701e4252868901fa1a9c41487f303b6355c16583890c4e089434486a7104e43849ea8a2a8c4f04b446387a50abf075c90743898596076c03c868901fa1a9c41390e110521e2409283f9267a05b4a59838709564f5460a4387a7aa3022165c079094a1a2416584f9070e157c967438780f20b2c36181db094a1a2407e86a710661e7409282ad240e0dfc17c8a11105634520edc23500f2129407e85f90712188430d88db17e2076c19892b683b71a2435388290fe6076c112c4ab2ab228ca0edc6890d4e20a48db88270cf6179c4358a1f144a26ac510855b240e43cc0ed843507b60e1c11286628c3718849cc438980f2129434482cb09f20e249b6855fa66e481c096941a871301e416585050d7e129434480fd0d4e20cc3ce88290f120494156855b240e43cc1bf81d705f24ccc5ff42cb80f2129434486a710520b2c96785e50ab643cc0eb8a31027f19ec0969163027d0b2e03c84a50d1203f435388290fe6049415685e50ab6481c946837f06620be43138bfe855b1a24353882721c2186a03cc0fd07120b2c03c86890d4e20cc3ce82ad217252fc4d942ada172272a111d0b9167501e62af82ad0712088c03c861d8dc613e45f886bd2541157e165838900f203f434482eb0bce1a2435388290db64a348f99579278e2702175d3c124564a32156c38900f20ab4165868914a2558457e90f085970e2403c80fd05960bac8be86890d4e20a43c485fb10661e740f393330db6157c2eb89e88abf3aa45158f4f1355) (ReplayFast.packedGroup 6 0xd1c35388290f1200542878125031605b4a598c2f068e1a2435388290f1204941a8850f031605b4a598e0501221dc4087801508790d461a3810f002a0d4452992e70d121a9c419879d104e1dfc414878920c20e1c9c984d513e60b24a5990d7295e0bbc8b580fb139205d43dd94bf0e7e4d541ca4387a5ce1a241c343518d120d1c35388330f3a20a43c4810f002a04949808351185e2d74a5990d7069205b411d928d09f2062a1a8c10f002a0d441a3443d9612235c5444351a6021a2499d8351251a0eee2828b1e86a34cec98081250d121a9c419879d10521e243b886391a5e22ec8ce915706fe1f9425280910ea605b453694b311ae2c221a3c015190a043c7788015021e1a241a8834718b614142d784ab18d208fc97383878d4e47ec37e4347802a043c34484cd00fe3d8c07f805f068d0d463448c7f0a0629221a3d2e725190ce634480150d4e20cc3ce88270efe4384414878913e60b24a5990d7296a37bc8b692d705de09cc07384091081044604680892509043e00a810f0d120ce4353882902221e242fd88330f3a079c99989f282230ce400a810f0d121a9c8fd8111233e294c2f892bd0df90446165888114a604442f88fff257a18e219cc10f002a281a121c4ab1cf6175a091c7f30db615bc32e845a82231334286812d08da4edc463843d03ca0e7a087c10f0d121a9c414878902460054092933d02da52cc35181110bda0ce42f88c2e8223048c3518111023e04947029255267a1a8c2a6871e8223048c00a810f0d121a9c41481251c0a02443c4933d02da52cc3dc811104861414617839307f5090e8b08c068223043c34486a710521e240918015024a4cf40b694b30db60fe46038c13022230ba091c123002a043c34486a7105220cc3ce87890d46090c2f685fb03ce4ccc19cc0231871090e09185fb0d12043c35388330f3a20a43c480150486079c9998c288487048c2fd824322c2005408786890d4e20a4419879d0db61e24351850306a212d40f382ad266601e460f41238486458400a810f0d121a9c8fd81231a9233cc2f885050671048e121916108e21a2408786a7104e1dfc4148789046a00541a391510be212d461782c92966435ca57926f024642c21a3c5030486458400a8689068e12d41a843478a06090c00a810f0d120d1c22f9497066230ba1a3d1610d124b2c91e4243848614141a386890d4e20a436d8015070e344c25585d6870f14140878015096a17ec34486a710661e7441486db0f12079c2eb933318250d1e34486a710521b6c1218015068e344c0888d48868f1a24353882721c2117c9558d1a84871a24353882721c2005412182cb19e64aac66e4243802a090c6798cdd22a20d1a1a8d2cb25190d1e9658e2e8673352437e83311851090e94d8511024e1a2408786a7104e438400a824308da0d1c19c84a522be1724334866f0cee10fc45a43478d8634bc281847d18510ce6a4b833118521a24353882721c24aac60942438be2346c9558d48821f043c12186a3023e0054121916118b6321442c8c4a821f0054121916118b6043c646893312621a2463f84b50a021a9441788310e021fb42f68f0b290e532431a94f904ee06648ed4243802a31a41218c7f0672151c62d84ab0a0a1aac41486db0bad0ce600a8c69048631fc3448c8507f2316c175c4ab0b5d090e00a810f191a24cc4988689095e1a9441788310e021fb4a4394c90bda3c2c0cc86350a3609dc8ed410f802a1a24351810f22c2316c0118c85189612dc2d7410f802a1a8c63482430046150c6428c5b28a2043a121c01518fe1a2425788f30d4905ce1b48eb280f33d9c1f3811506fe1dca026cde721cd005603c801502e6013411f82eb16c61a249468079002a01344bb823f898e143c0928e05031603a40b191ad000a375a0b9c01500f23d8c02684c70d1219ec0b984510d4e47ec4bb823e82e71b8c263850f024a1554295935c809b01e400a86a3009a090c08f81730d121a9c41487890bf620cc3ce81e72666209c87093d513e905ce344804d0d4e20a43c48079048617ec419879d03ce4ccc00a84c70d46047c2288f6323f619ec6718173047f08fc15341738d121a9c41390e1105e200c41486a90db61b0c19c92ad0c22285c51f84b702e50ce6513862313550a9e2f3883a84871a24353882721c220a43f98079002a3d8c1218d57054e0bac31c8ed12ab24f5452a42eb9ec645f2153c243002a01e47b18689009a1a9c41390e110521e243f98125267a05b4a5983872ab22334618424380f20054263861b048608fc34486a710521fcc19c424380f20054263861b0c421b8c2fc8f630bce3b4431c84f90da607ee19d88de809b01e400a82430d46047c026907303f64ada08fc1e724f617ec263811f024a186c87d93f11c0a173c9ae86770ce2026498d92610a564a72121c1fb009a4adc839801500f201340fd85e70d12090c35385e7054d090e28784c70dc615542958c530c7107ee0268079002a131c34482eb068e11447689025096e1a94414882f0db61c040fd8242868f0d1c0f382eb0d121a9c67188b6868f0bac026868925521fcc7688339aab227ba175c079002a131c92a81251c0a026417581e7023e1ac43f3935d06da375a175c079002a131c30d86c1009a4a64153c8290fe6480462e9559190d090e62e8c4d1df631da09fc38d138d)))) (q (q (ReplayFast.packedGroup 6 0xa0c15f4613863a41e2130c45b2a2e0f7c18e861d02d205ac8b7811505b6015c313891d127e0f3c14182ff06061de46c182bf079e0c7448e951707be077c130854d1c3a16dc27c85070c261eac94b8cd7107e278c21991968c274cbc3094627863a187422d951702831a8c0a0461d88b60c7435184d3123a24fc14182bf063a1a8c269891d2a2e186e1ef82611ced184e8ee90e28c0b103491640ef9b6a0b9c025910f0186030407783430e71175e173812905be0b446da80cf0a8e030404e93828b47168c2afcdc3225225ca2a6c2cf1f7e370c894454782d236cc06745458ba2079c6e680d7050624fc91645018dc2499c280452b85222f2228fc2e10a370bf40b0451781c606da280c31f02b60b9a27ac89d265112d62078554896334742918d3a88fb1804465412b82560b8222fc3db15a90ab6156906288b7108c22f85e308b60c7448e8293147218043468fde88df088459e445f88b6297a159c31d25de17ec0f382b31c124ee49c1445b863a247437390df09a237e43a883ce85f716f417d92df0cee0b7a22bc0d724e10e8e0d583a31b910d2e16e834a88a333cc66e8abb19fa33e428e86d4889f1a547a643f9940e0d1e1a383f914b910f66698d611ab23b1c1c78123102a18d21fcc4a500da0c74370915922e60c7c93383cf072b0e546558c9d094e32f21e7c31d239224fa1cac395215e12a468943959fae33ca1a3c2eb14b90ce66558c9d11fe32f2175c31d05d60a9c88d42eba2b20c741538ef9063e187c83d85cb0b023ab4831874d216a0ab676583c920d50a9e26884228487353c69288ff1a0108fe8ac8d57047718d440a881321c24aac66e89091a35089e5258a410a321fa2112c67f0f821fdc1c7856f0cba4902111c35b1c5a0d5a101c505287906be80b905520b617542d0905c823f1b0c153410f9dae189207ec9ad09fa26aa03cc12708ad00968e68e8f2201005600a802513be01e4012801501fa13fc2828bbd1c8e2e9a07ec025002a01e435180fd021e047c5e6410f804a00545c385f10d064a341988b7681fb009400a8079176a03f40878ba709561aac41486db278e2e5a07ec025002a2ed403c8683179a0bac1fc8ba680f30054012807917aa2f1c5c385ed01fa2ed48b08ba7096a29e207ec5ed095e29e203cc015004a2f1c03c9161174e1a8c1e78023179901e60128015176a51dc5e340258406005401280fd035e01e4351811f1f65080e00a85e704061a0c1124203804a03f403c86a3023f047c11f40fd81fa06bc00a8fb3040503f61018505040613e403c802501fa1294092819103161a8c92a854d044e06bc1114227840606bc03c80150d46008c7d94203802a01e40d78203044e0d1c2f389d510e2275a113c9d513ae1a1c121422584764a32101c079004a0054351850f024a03f40c5819124aa1294011854d15ee2baca4b41af80f2009400a810f087a01fc2f3901909fe2762087d1610a8d01e600a802500f2043c7d98015004a01e408781af0a0a2e8a0d7c125004a005403c810f215613e40c5816d0ab61afc34186a721e620a441381d70f120b94163844f22562db2087c4f90d7e1b0c33d84cd00fe04b4237837f07f227744c787f517c901e60878025002a080c0d785e7098e01e45c2833513ba2bcc30d8bcf14ee180415091ee8407043c00a85e70406525c94689a522f21a1c1c98b9c840700541018b8506622dd2101c10f002a01e63419207072601e2087c025002a1334286812d08de0dfc7b185e7134a0fe411d407996fa0cc45b64025802a043c01284f916d2411419c8203024e089a012c1af072a005435180250d56005403c8b8306622dca03cc015047620a436d8395021e00543518aeb0bf6079c112833116da01e41568b70844b043c00a8aeb0d4608d441887ed105e1c0441486db0f721b041ca8b7d004608921cac1af021e00541ca843d85960d1a1cac015024e1e14575410f802a043c5b4904522c2049c5d786870672467445d84a506fe558492943398a064e6a11dc9cf13a1043e2f39019021e005411d8338868f26dc4e8433993b627741e789d48477043c00a812d0476130c89789cf06fe2e143419206847700544e793af0e79043e08781af8bce4062087c01515d600540878331035e2db45b983cf16e906be092929b0a2211b41bf9161002a1a0c3539207106243345d88bc30fda489a087cb8517060f3c5be916116fe4ebc2579561071a2dea00ac10f035e0ce400a8689068e1a9c41487890476467c03f9214847713e4092823b070f219c0c5423b84761414603434789fe141463a8a071c8e316a087c3950bea043c00a8347070d0e5600a810f13920d1e34483470d4e20a436d81af0672043c00a86a3024a08fc11d80ff094a008c5b191f316722d149e38b2c84774a4c2a341af802a06bc7ff823a86a328a42808a4a8697078c8e7423b821e00540d792e70d120d2c353882910661e243ce863911d6435c1a4823b13910d2e0d78015021e2c742fa8386835f005419c8125035e13e46e383bb1a5e089e2bb8e3d21a106be087801517ce04941a386890d4e20cc3ce88310fda209c3bf88290f1218e44758b57059252cc86b94af06960d24177816d04e607040d7823b044e062c3b485111b6e33642a24347821e00545f38689163a17d4946433986a20ce41a34387a5ce18e21a8c3510d12) (q (ReplayFast.packedGroup 6 0xe6c1629050887b064404f80c1230910be199833517d50d0606b834087f32c341988b20879f340c2378c0a874719ac45141ff8ad207fc2d943638d7a4bca1a1c5ed0be2356a175d55f04d10b161c6838b19f50ad6ab888d484cf133c23486cf0d6d063e19a8a0a828f19f498b4009863a0022037c5f70b150136a3d82668013051c0048fa700990026026831d00de00242638d9e80130c743ba8008801704bc0ef81e515d900260c7804d063a00247e7801f005e002c1a9835b0d9e049417591ed0569002e0c7804d063a00247e7801f024a51b40b082c503110026004804d063a01bc092946d02c20d4c1ad800b028a014c15ac3430186027a130c68f2a8d002602693e904c20d8c64c818f009a0c7437282db21b2014c004845706ad0026372909700120d5a158c3331ad24f22130c71d009b0984026831d00de131ca794261809a0c7448e8261056a063c158804d0dce0c740378357098e36ac0b44261809a0c7448e831d009a1b9c1308356809b0c74166804c87431af4323437d8b0217321b1d3ad24590d4616d8dc28487187c1214347868e128a026c04d08450d1e0a88498863f421494786d11c790ae634e8e8f0b7901361a382b9063a01bc6fd831f084a5224205806d0a260134ab443478dca0c741ad4339881e109a19bd16903ce19d4a9d431f8c96108a18cc45f15cd0c461b5913085f713d499742a59b2e114c0194141854a135a037c141063a140418e814100de0bec48e875128d90bee0378ca5024a0c740a0831105ce0b843a882d306a656a40b242eb80164c341ac414180de0bac370814085d70bac0378ca50dce0502175c2eb00dd0ab6156839b2ad6358c09885c9255e11a2175c31d1b250afe28e8aa485670e3c73f42ad8a220e6a0a0c125028101be036806e855717dc2b3858a8487420411fd1dd1d5904ae86c812a83ff19a41be407d8a6201f2077c953055901f6497907680df01bc18e807d01de0c74372926680fb08fc18e806f03fe01f409494e705be0b4433a8e870dca0d144af835b06ae0ae43da90a9013655fc1cd88cf1f6e3e6479f84d91db501f6037807d03ff1b940a0c31d0a3e0d5a03ec2db0236015c11f831d00de1b944af952506ae450415c82b100fa05a42a38db303fe41e46fa88450282456c76441ff86060bfc31e85b50cda16dc0ff855e80fb01bc3729525048608fc18e895f06ae0aac3218e770d7a37f403e42ab85720b6c02b92df246e06b4180833726ea37049f292d9005637da121c24309a50a9e56b8ca31571090e03786e52a4a0c7411f831905620d5c6fd8342847f0c7403786e506b61924037423b8b020baa113c3e91fdd01d607282110556377403a422384160b9a0a3c74d01dd01be18e806f01de1d340374141a8a2349c68184a919a501be0a3806f063a1872037c141044601bc1ca8612844701bc1118147063a17442e7854702820e5439a82cf239610bc9878311022a0d4412182271a063b04295422788b239d43e585ef272e20c44708b44844705041a286a307f1051e18e806f0446089ca7383cf047617440a3423b8fb20b443358671063a0d8c9774227844e0c7403782230282079c2e8816b022a08ec48e8293233e0e6c11f9451087a340a11fc61f218a116c756423b8c3e17441a88395218a3bcc34186a510521b6c756845b06fe11742288d00844f01bc11181e703ca077c11383cf0845089e2c7831d00de05042e8816b05b645bc1ef83450d3e3d942a688f9044e51441fc42279dd23ef485d90c1286e42b2111c31d063e446c77c81e70b9501be0a0831d054e539c3ec915505a204a41598223031e01bc11385b9040e08ea113c2a70fb2455409494e70446063c159806f0cd619c415f84d30b9e1b9c17d422385660a9c0a0823f14321f64168866b0ce24554a7382270afa088a159c31d054e0acca7382bf0cc6134a159c2a722aa04543ec867529ce050411e823f0ba2089c2688338847f0a9c3ec82d10cd60c74a73814110ba0acc3da823baafe26c2113c66b0ce219dc2e585d1132a42a418e86e106b60a4c4ca814109a204a408a824307460bec3aa84f7044e17ac11f8d48844f08ec67982271a910a9e18e82a7057e189a175d41d07410a9e15381e707350afe252814105d50a9e18e82a70d46134c48e893f05060afc18e82a70d46134c48e83470c350a9e0a082a714b90d1e18e84a502820d1ca8b92ef233e2d8c295d30f292d0bee18e811b1db20d6c14183430a560bec0638e8e868f05041a3445ba16a4cba1b1c5fb04474e0c02a8e092aba370406183628283050418e80ef0e9a0506111831d02820b7c1688db508b61a8c15987b52afe051c1e784a50b4625042a245a388b60504111831d05ce04a416f82d11b6a1a8c1a282b30f6a55fc0a3839b2aba233c49f8fb71e7e3b6c85484d91f310ace18e891d0e72134c8e442618506542c1a14223863a05046da845b2a2e098448e86e70566088a2a2cf9d0cba268a130c31d1b6a1a8c26991c906a60d5c36685d68283116c13086390a8a079c18e861d063a05022a2c63904c2079c18e845b0d46151c2d185451239151e8e4854706a5168e13081e308b61a8c2e7831d0c7245bc0f4816b05b6324c39a85a302d215e434f85452a0a3a82331c6e7044519763448b63134248f231cc26103ce0c7422d86a30c4f134c30ec91d127e) (ReplayFast.packedGroup 6 0x51dc4488cbd0a46188465a42f985f232a432886111955194655082f91952002462088df0676254465686511bde19cc65747bb8c2217943dd48df91be0be42b8865120b61734470c6730b95237e3288aa105f232a45c6865783e6081c7f445718ca2002455082f9195215c44228207171a07cc19d8fe88ae300246208aa105f232a45928335053215c45c68daf17dd15c60048c4115420be46548951297e32b43cc897123f615c2328c31305f22a846548b8d064232bc9348bee8ae34d1465742f991be0be42b88b8c85f32fbc198891d195a0be42fe92ad10a61e744158aa08ae32a844708651123a32b465385eb05f217f41508631102a204c3f990e10dae195c6f1857091c3194448e88e11959247617c85fd11d637bc65748eb8d2e170c455465185f217f449e86510d3e00245508c4111d62c9414c891d195e190c0eb94a125b632b40f685bf1d3a4dd248ec2cf0d3e158c9a485c1062a0af46da8e3710b2078c0f491cb0d9a11242c2911f27bd19463288cad11d62c94550829b171a0be42fe85ef0d1e3f7a475c1e72a7a17043218cae8ca316fca9e8b8d05f21a3c65585fd164a2fbc77581cc8b6b1a3c90682ec85f30be40048c41154232ac2da8651269217046568ca70c02378c7534651954232bc4758b250d06559c9ad8cad0b7e329a2daccab0ca232bc95a88290fe616d4653891ba64624260eb85368b6b1a7c0048c411542158ca9e86430b6a2c940eb81ed2715194618a9349195a180484042f980122e346558015195e1a5c48488ab001231045508cad0542180417c904f1b721942484ccab0012310455085c10b86329c6568cd1054223fe30088f3a31e4f52475c009002a4ad441487f30a6e075c0f38ca7264632aa470ccaf1542329c95a882f0e0223843008caa91c317ac31882a111bf002462048db8cee459a46acb5105322b4a463c5e7268104de07b8136916f147478448b5a0923b84108900486f74cb4a83837a914717dc3a691890b1510fe042827b24910fbe033808707fe492a020c1bb00820834aa842f98c02427a02ac511233a50b417c843f00a9094633e85f50fe61dc43f792a707de094244ec3310f81124619d80b8824f049c702448b8922122c0e44881aa6a09942a748718d321ae2435c59f2435219e90187a108f21014ac08d6a8587034c06082c290bb21745338a93053a2b1a42ec85d14fe31aa124c29904912196288846c847b45a40f38675047921761508a968c373fb42028ff2856b22c404688af1272235430d82b5133905268bb805703c605246d248598b821ad2422c1e71b6919ce8bb87f51b6909e60e082791dcd09b62fd826c829319cc33685650d4243240a4803283c317ec2b381e10b150ea696083a88fdb1a843f644678a1a13347299083072e119a0dad04d036a14e23fed2910ff9210602d803287830f04a208584907f181c8a4483b9e462142418d3cb04d51ff6aa0816a885b19f421647f58d361b749a486b702a21f7616787dd23f11fb616b932a8fd749141f247e98a0635321b3c67d0a0a0d9a3e9c7d311991f9e2f582248fcb140c2828b348ef30e4c3bc47dda3220c2a3ecc33d25d60c1a3e4c0d301aa18a21d4c33f07511f162828c548e43458439046e7839200ca169c6e705a5051e2f981468f7b15b432185f103ae4ad441487f30aea0e3479447bb9e864a043f847b5a3820bba0e7d0e10efe073a280c5e10d82209c41990e10f3a1b5c280834885d70bac13647ab8a4610d23d2d2950d551e1609685d88ef30e3464d45938ab2164a091c11502451dd600e87bc8ee7079c87d476983ce1f1232dc3310cb51d8633f931e8ea70cc4696473d8ac63dd239cc56b0ff91cd63468e4e886b10d43ee451f8a3e4a3237ec3930ae90c96078948c8547049c151414982920c9202ec09900b90bae02882ea8def17d42f38b1c8dab10e426191c28d63035c8c04695875a16ce43685b31d61128e2f193e287730a9401986770772128a334c50310210f9e60c83e71805198e7e98fe9041a40aa32ec31300290bae1758d9b018608ca328c2830585192e33a85650ace252a321c5370c4d18f637195748c730c4ca7946278012005230ed01b1fa5186e14c900e879f0f3c98e40e185320382309c30b02a224522ecc4c3225d16ce4368eb9041a3b0a1e7d37319224dcc2d9435b9a760f6c6ac4249866a0924a0c94be8253046c094803286af46dc3f7867f0ca2340c1e785d880a7027c91a805285a74fa4092831d22aa0b4c1ad83571b1e4c32029c05311b9175e26b81d7230d10f621e94968b6f179c37b443d887a4a322d9c29b164116360f385cf0b19168e10682ec8abf13fc522414783b2051a218c431094e469a103c2071eaa54fa1b3c39306cd04ae03d82df03be04aa2a6c5ed0bea29ba2a3c0f3084901560c88055031511a62348a0a858b0b145a045458cfa270a229c4531ab114ae027872488d30cc44fb411f823e1a148da411f8cf648f4352919f0a0a47ec08f4133824204cc019837108d1147e32b8146887b1a143448ba480ab015421e45138a0a300a280c293271d13de2f886c489eb334c3088cce831f063c4e644d999a60f6c65b44d786621fbc36287970f224cca237cc8f066230ea217d2eb21850fe621783f888d304cc74d40cfa922033a22dc3991b11116619d905088a730cc1108b5e88a3))) (q (ReplayFast.packedGroup 6 0x3acc03080ed1e2e02047d080db0e120ae43cf81951f1d072e0e58ff101ea07267f9854b09062e2a07ac0f31fc609dc0788eb300c203b478b803701023e8406d840903324bb43cf92630e86484407a8f4b1b420a640d840f59f4206640768f17010203c4759840901b603cc7f1827703963fc400380611c5249f47fa82fd1152250405e8e1100ae05447bd848b08e212042438641039203d41a88032891738443b590b506ea0b6c2cd42fda37a3aca0e5c0db01e603c40768f171f42001c7f58eb3006e0f34ad181cb0e16498c7f180c31ebe024c7f082351c550ae638480071fd603cc7f1827701e23acc03080ed1e2e02047d080db05721e7c0cb8f7b07d23fbc27591ac8573101c2018fed20e23fba0e5c70b24c605fc7f1400781e63f8c13b80f11d6601840768f17006e02047d080db1c22122c7f6840705723fc41e595a30e121c2c3d0879f24c63fa40cc8195032e3fcc7c78f7b000e05fe0bf8fc0800f03c40b58109017a001c2388495091a0ebc1ae910c800f042407880c1017a361c17e830322960dc40e581c9000e13a465842b989163fb420380f31fc609dc0788eb300c203b478b803701023e8406d82b910824bb493189412422252602d94730b020e7c64c82351b423d2c231867a9283020475980371d5e4842420cfa103323fcc2a58b8a85733e8415c8199032e3fcc2428f7a8573122c7f6840701e63f8c13b85fd01e23acc0768f17006e020406d921101e23acc0798fe3017a51cc757858100b60e7c01782b909921732245c0f31fc609dc0788eb301da3c5c01b80811f42036c06280bd1c220dac709913108e2122c705848909023fcc7bd8409033248443208eaf01ea0724420448b9c2611c41b580f31fc609dc0788eb301da3c5c01b80811f4238444a08dd31ef6122c2018fef220a1d5c26a8aa31f1d122e0cb847106d6036c05e92110c823abc07a848b108125060788eb31f423fc40798fe304ee01840768f170102036c7f985410812066461a464b8c963a7a3f2c67d0bd6207a3e2c2bd0e230c8481546c38dba4942289d3611ed10eee00487c524120eec38887e505324ad4419879d25ae144a1ddc7e500121f1490482990d860eec0eb8e1516d20d243cb878912810eee3f280090f8a482414c83bb0a263c9c1f5879b25ad250600487c50fca0eec4ad85128d271a4c30392f68fcb00244a087e5002a1c424a0cfa7266d1f963f284228f8b140c3e2493da7720782289c5030a25219634794a28fcb1f9499b84f92ac62086338899090373a5c14247e98d2e1aca348c4a90d2116360f3953a8a8b02e437a92e5059911b6288813108d910b661b800919162b8c21681d714b615145b081d91aaa15dc67f80230cfe357c28291f08a8b10b40eb8ae30012322c19885451aaa19f42f8858d0f2e212c96b882b0526357ca7b85f9103648e46a687e92556135c69184e717a516362a28d550be219f4571800919160cc43f787e91036357c150882b0f361c0477986308a8b296c3b980230b9d10b652d8ae30012322c1988821085a206c6af82a10a8a24f42c6945319fd15160048c8b06622b8c410842d1036357c41587970fe635549918d5c885b2084571800919160cc46a685451abe20ac3cb8865085a3552432c5cf0ee515160118d550be23554410800919160cc44cb8d5d0ab6250467f813110ca0dfc3f48544928335540048c8b0662461a410cae30012322c5b0828505321e5c3b88f271ab9206e37185f9103600248c1882114b524fe0f38e4a9043008c2e68e670c7d206e40d864d084217340118e711b36382411e481b883e188437185f914b6143c3238997043e06ac40d46478c8e1b4a40dc0090dc617e496e95751a82296c28790cb031a3a1470d923f06d2206c410493d8cfe163467f49318d1e07da491ce3b26bd10de88284370846358c1cd950321fe389a48ec0e3186919ee2c0839a8b4319ec95a8f4522150a3e2d0828f245d12f623983c723761e9c3ea84bc90c321840ba4573881e15ca294c4db0a51237e05c80d724d9236e00f83a1014e1b1e004833a8743443c062919907410f7e1ef802314390f7e33286c70b8a1acc1ef815f0d6921c60048b7a8cc713244384267825a236c13346578dbe4372291c5ef27cd073e33181cf19aa286c32b8335165e1eec2914657839e335495a865710661e7455681cf19aa1eec7e68b2e8caf073c66a8a1b0a473e9c79444598a460be20e7c91d197e073c663845905f24aac425842d11be2fea22cc65722b2286c8b081cf198e278c1cd832108b1247626886df039e0c8489d86b712131a5c2e548df8662198a448c4cb0e71198e0048c4c839f073c32bcfa71435073e1908b9917f60b24004833b0cae0be4331879521c2073c955905709a232fa331caad0012313419d8bfb06424b5c14282930cc5195e556800906762e64190869909924e9432b8ccc90b31a5c42c4663965e079c2fd94ff040e198a08ec68f023a0bb220dc5630b821a5c20d8f6d01ae0a3c1de91ea8f77079c32144f589ea17f43dd8def199d1eee27a85fd0f7637bc66447bb89ea187c2fe82f90d1a156448487bb1d2a3a2487985231ea6179465a862119791eee3dd8cd289eb173427a8313210113d617c868d09ea1a9c41487f31122330c48d8cca91230be434684f50d4e20a43f9823f0c222aac6628f69165a) (q (ReplayFast.packedGroup 6 0x462475983cb23123acc1b680431b0a3c5c0288fed237a1c3c3a487d5002e11349f24017808e3fc402180f50a76544425d8f7b08e604047f98017052a3e3a05fd1bd04810146206805901ea001c708896f112e109a023c047017e014478b822701ea011c2638754817f07247f54051800e010c6cd40479fda03d4021854b1fe6011c7f5846302a2131c2688f7b08f23fd433d86431471011e07a8fa10a963fcc0ad8eb301c63fb41e4803d00ee072c384404381da3fac0218f171f42060c7c7819501ea143c29d80071c22011c759803d01c606cc3a3927d00ee3fd44548d71242d011e0218f1700a203d40038e11008e103404f863f084d011e7f680ed1fd60d7c0ad8ff100ce010c78b8fa103063e3c0ca808300a203d40038e11013e18fc0e3826304be487c2a78fc11fc23fcc02381bd23761e8c05f86ee838f14ec0038fe301ce06cc3a3924723760ce47f940ed80863c5c7d081831f1e065402880f5000e071c07680fba3123aca076cfed0a76384407181b30e8e1d2493e80ed1f82548c11483cb1fc63fc41318e7681db5254708959104b222047f18fe10c364752021c0fb1f1e3e840768eb300863fac02c80f51c2208e47f884631cee0e6c2be8ff48473022c00381c71fda0f2c8de870b0e1e498c3a494d51fe63fa4207901d1b223f847af8fe2838f384c206887512de008c21340fb812203d428792c28023065c381847700221d0a076c043038e3faa05bcff704ee3f8a021c04301be3e82021c0f5016e3fc407d8f7b02b6010c1bf853b1d663e840cb87031bd21d1c93e91bd11523fd46e780ed1fc503ee14580b7816e3dec11c80fb1f1e03d429d83cd237a1c3c3a48295a2123e8211cc0b71ef604040d08fa107d23fbc0a68eb310864ddc7f940b7816e11c423b8fed07d21d547f740b781ea12946cf82390f4e02dc7f683e9264a3fba11cc0f50a761d243818fa0816f0d7c1e380430a760ecc1d794d90b1e02dc2038fef1fee3e846f482351b523f8c11c84171fc10a2e0a88ff0848b0fa478b413984e20362008c7a124060ebc008813884833c5c0038d9a841701c40b4417f9b1e55fa07ac17f01ea3fac0038d9b041505fe0bf80071c220904122818708461cdc1d2424581ea082c7f5424181ea3fac0c1820b9e2e001c1f48dfb10ee456c7f7417f82fe03d47f5812d09a6056c7d08eb3041605fc0ad80f5000e35cc454420b807a038c238800700ee1c243d08d7329123fb430d8d8a82ff3fc40bf80f51fd604ec75983cd041601a4096817f1fe2139c649420b841604b407a817f02763fac7f88eb3079a324c1dd80071c1e049400492ef09ce4e54a348b271e2e3fa48f891e3039e3f8c9ba8299048a10f4557420b81ea3fac7f8813b1d660f34092800925de41020bfc17f051605fc00392430dba44520bfcff30d463fc47d080f51fd6001c2a084bd1ae63fb207ac00700b205fc7f6820b04823fc414a8ff308e603d214ac24104160a2e58d81a919290906096820b09a60e6c21185c51fe9082e0bf812d000e4f941b79489068e19ac7fa867b05bd071e02c8007221d03d617c83cb01e905fe02c812d1ac904ee003820a81f7053475940f5a21e3aca079c3cb02fa46f2076c235047209047f08e6f1f81036e8f28f8e817f03ec0a68f7a806f05547bd400781b6384407980ed01e23f8c78b8fa11d66020401b8061000e3fdc05f822900ee35ec7e080f5020a51cc818863702763fb445489490b02071c93185d11fc210dc1398fef07fe4bb209dc0071fee03cc7f180f11d6603b478b80bf1af651cc09d859f052a3faa05fc0071fee03c47598fa101da3c5c0798fe30e16498c05f81051fe20a2c7a5817f03923fac7fa859f052b227c11341c988c6066e1b593e482ff22a42318ff50cf605fa0b8c86b1fe904161e683cb1fd63fd409d8fec81eb06640cb819b1fe63dec7f883cd079603d47f540bf800e3fdc0768fa1017e06640ca81971fe63fa47c78f7b137237aa07acdd31fd902fe07980f11d66001c7fb870f0e923e8407a9475017d03d631b8171084502fe0798fe301da3c5c0788eb30e16498c07a80bf020a031493695071f02242c7f588cf0bf6208a082cf5f1fc103d67f7810501ea3fb2082c7090f42001c7fb950f0b1e4afa07acfef017e1c3c3a480071fee03c47598fa101da3c5c0798fe3020a03d40b8c53b1bc10416a39813b07d23faa07acff1000e3fdc07880f51fe23e840b48aa5092615047f940f5a43621ac32885ad0d722a942578aae817f001c7fb80f11d663e840768f1701e63f8c1458f4b01ea04147f780bf039104160798fe301da3c5c7d080f11d66001c7fb819b05163d2c07a81511ef61c2c3a78709240600dc06280bd1c220dcc3aa889f1ba244c423884810b5251d409c8105001e44340b88fc0817f3e840038ff70336036c0788eb30e1e1d243848061017e0a540d8410382063e3a14ac0f31fc603c475980ed1e2e0a5c14a8a8685171c2c93188891b423d7c7e0823505163f820cdc199032e3fcc7f48f7b090a1c9a07acfed0e12480c0038ff701ea0ffc30d8fef0a960ae423884851ef6066c4ab8f8e85731c9c7f440f58e121e847f480f508e21c9c7f981cb90ce05447bd40f5875e53641ae8ea51fdd001e0788eb301da3c5c01b80db000e072c454807703963fb420380f51fe603cc7f1827701e2) (ReplayFast.packedGroup 6 0x5aa023c0671ef6024c7f1827100723fac0078515004200447a5804701f23e3c04581a103f246b46f58fed291e0be41e380b6808f019c7bd80931fc61d447e080b3015200e47f5800f033200847f780471fc209ec0de8ff706c207743a4853b0365011e0338f7b01263f8c13880391fd6003c0088f4b011a3fa40d381f91fda011c05bc1551fe1024e003827304ee3fa47f08ff7011a1852033c0111e9651640498eb3017e019a049d12d0e1e48943a380a904e200447a580391fd601140078199000e01c403b930311523fd42068051085614ec0db8345052e0eac7f140518c9218dc05b4039802200e48c481608073462475980391f1e022c0d080931fe2014426a91ac8127038c03080211fde003c2008199010e001c2a0813b02722472028d1891d663fd401c8f8f00c200847f7800f0802066404380511fda0344049851d123903468c48ff500723e3c04980211fde0d948c48eb31fea038c030800f08020664043891d07de4bb429d92470e1a0edc1ee861101ba108a049c1090342022c008800704e203642088ff704ee09ec7f18fe91fc219240bc8255031101462448e1280733acc07180111e9600e403080211fde003c2008199010e136c44794d70e820c3c38c86090e8609c40d88345052e3f8c1d5933f02fe08d40498f16801f3fcc02880211fde003c1ff8fed08063fdc055849302e102ae0088164801f003c7f4401780c20f3407191a1002d003e028801102d6003c7f58ff300423fbc0558ff71afe0912055c00f1fd63fcc0d58007081e431c0108fef015636440448244815700847f78fe10baa00447a580071c223f8c3a68fc1037a1c6c78b8425007e109a007c0fb1fe606ac003840f218e3f840288ff100423fbc04380111e96038c00783cb020a3fb47fb8e131ba609ec23894a51ef5003e07180111e9600e47f981ab000e103c8638fe12b461c2c931800f1e2e024c7af82351fc60a0c6e68ff4801f1c2c8df87090ec600447a580390356001c20790c71fc200847f78089292a363411a8ff7298e003c08b406786d23c5a028cff3000e533a027c0df01c605cc78b40498b861b0a01fcda70c7e03a2010cfa10042001c0288755098e35ca010c011007e3c5c03380490156008407a8fea804302ac1b98413009e3e3c0108ff3033a00447a580f91fe22b94394830f10c102ae0108ff31fe23fb40088f4b009e3e3c07c803f1e2e011c0768fea80cf00847f983d700cd00860558feb1f4200447a58ff1009e3e3c07c8ae50e5a00840d480d0815700fc0768f1680cf3acc0ba80e31f41013e0278ff308163fc47d083e10a8200447a5835d06da0dcc7f58fed08aa0f1c23980aa809f13ac0d28757005e461201fcff100223d2c048803f1f42037c0278ff300ce3e3c27591051fd611540be8f7b238214ec4ab417da9a638144ab40679f42013c7f980111e963fc407c819501a206a4010872d15ca019c7f58745220a479c3e740dd8c6e3fda027c3d701ba00447f880df033215040d9804f0e8e3fac92391bb264a3fb206eceb301ba05d60ba8fee81b700447a581a101b63e820bac007081610942058eb3275214ec7f880111e9600e47f583cd08aa01dc384870f0f421f548dd84bb1fda11c43aa413b80223d2c01c840b081a3fbc7f683cb08e6040e0be807681eb0db4450913c81e700447a584710912555c7bd40ed800e3824047836d001648d205fc0111e9603dc01f8d0b28b1027ea2c8f7a80a33fb420580071c2201440768eb329a2109c2128ff3017e3c5c024809f0c7e369a076c0e301da1c3c3a4840b000e109429d854b036606647f940ed81c600447a5803900e2102c003930300ee22a4213836d1fea07bc3248eae80a33fb40088f4b1f1e03e40ca80511d6600e407180f30e8e1d1493e91e700ee05d407688a881e73fb40288eb301c63e3c0ca840b000e387a028cf8f0816004400394d1084a3fcc2a880511e2e01240c5809c80cf00447a580f91fe203cc5728eb3009e3faa010c00722b600847f182831fd100860088f4b01f2065439f817509aa001c8ad80f51fee008489e8fec804306540418067080e008207ac2911fd1013e1b6804f12c903ce0088f4b01a2038ca6a872b1fe63fac6e991051fda13541e591e481db135488240d1802212940b240bf8a763e84040840500ce00447a580070332037c61a81b304e21d1c8ad922503423dec23c80d080a300447a5803f01021014033853b01f206747d080df221237a461a8745046a09c48f3817508f6135410e83e5045a3f82023d1bb27c22b92021c0f71ad500de2398479006e3fc2008c043017e3dec0088feb008e3fc40a68eb3079a0142021c007008603d46cd8f170e1e1d2405f8f7b0a763e848848deb1f1d02fe09a80bf02763aca05fc0470415014602180be802f00f4ad1401181ea005c28380511fda03b400891051fdd03b60768051802e11940cd40118086001c7048f1701ea011c7f8853b07fe01440088eb280a3010c00380171c123c5c0238ff101ea03cc23985491fe5005e0238ff1008603d429d80511fda361478b80171fde071c0e48eb3237a03cc387847308ee1d247f98f7b03523e8488481028393071c0288fed002e3fbc1ff80431b0a3c5c0238ff101ea14ec008c14d1ef63e8406f8010838f0144076cfed008e3fc41e580fa802f01447f680471fe2))))) (q (q (q (ReplayFast.packedGroup 6 0x171406385810c8602a42164139864241ba06eca5d07b62912051c0dd0146199408540a38146471406e84cd0bee05cc2c29143014604e41ce802b0b0e4ee435780b905b1028e2fb817301ba133435780a30172042a051c5f702e6161406e84cd02720e7435785872242131c26880c7127e008c05185450cf2445c28d417381ba19b4085c5f71ced03762fb810b01b904e687785868217007c00c801d03d204a493c858681bb17dc37180b30aaa143489086cb018e037409c81730012042c00a41738dc602cc2aa850f143a17dc37180b30aaa1434063850f01ba1614004839d06d60dec0b9833b01f105ce2fb86e30166155428680dd018e1b2c890810b859e0c4c33c81690606416a07cc0f314ba424c52240dd818e1b8c05985550a1e14342fb90bd0cce15942b386b30ac636f42bd82fb01ba48642b8855706f635dc07c842d155e32dc66983db201617f46fa84350e9611cc45a40f98012197206ed16f10d200ca063c0c70842488a063d1031146012c93c40b38166031c1f181ab017216fc3e485f70dc605fc32480b2818f031c6e540b3818e372c06e83e3035602e405994e502f1037605985f70dc61934a9e87c8816702cc06e854b0eb1037605985c50012031c2fb86e3036a372c3e4864c816703749d38009018e05d437180230abe063c05985bf085a1a2c6e581ab0f92152c2a48e69055d02ce0639431001206d405985f70dc6193420e8d8d0a92191a06ec17528e1031e1f1852d0bee1b8c2108549018e18dc324810b0a9d031e2fb80c70cda153a063c4210166031c06e802301420f8c2fb8587244615142a740c788420374296852f043e008c2fb86e30a9205ca059d27b07c6031c06e80090046006405e910f02ea17dc37188b1016603e439d817f8c9a15246b840b3811200ac00c9375016622341ce8e3f0029031e06580c70a7105f60648029040a00ac06583bd017a00648878643132e25a44578695129d05d60ba80cb017a17f41f185f70dc605f43268549021635c20bec0092ad905e62a486e325fe4132085c5f70c9a1714336810b0172008c45181ab0dea05cc703417580121b8c2fb8549083e05d40d5864682eb1b8c2fb8e25083e15240ba828d0c8d05d62a4841f0a72139c2fb86e3083e0cec32341738c8e431c6604171844209220a3c6f7203104ee0118a1d25a6168209cc3212275045e3338872820736f42998102820b415c82983cb1d89040e1bb858a81f715942c540f98192032c31440f58c862872079ced30796423a076cb591d8903762e284c481b71b8c1a28683002a1a9c41485010f76190c36d85bf1f8a3d140f181e90bce17d42338fc716724f1c5a240d9854e2aa2068c61115cd02fe33e912710724a240eb87cb254902de41d92aa81674dd467191890a8902aeab782b4815317dc44b863d220a0f7c3978733075a1df204fc2cd130d022e34d93d2808f0ec42c894cd0f5100fe36e9242802f005c5704039807e00e418a800918aa19cc67a8047166a00e401f8315108a33bc55a83bb0115024e2f5944d0f2e20aa028c207000d00e60048038809f226ca7f8f3500b6359201cc05119ea00fc4758cf1012633bc0238b35009e00e2049c047166a079c0288cf5007e3a7c33385c5115501465d0803f008e2cd40498cef0bf6079ca7f805081270eec62a8ab501170a842f5867d2a8a300a033c5e310310146678862d0aa5013e01f8ba11eaa18b41908006807f33dc0048c55008e2cd4027803f077606e2027c7bb19dd011e023800918a9011ea0b80471742300c383822119e5011e60183350776011c67a85ef009e406467b404f808e33d414e8345046a0eec18a82bd1c6a126a023c047156a0cd41dd8971269233bc6788559028d011e67b881b15690116300868d25ed00e662a83bb18060cc401c8cf5290a1f9201ccab5007233dc29b8ba124d2300a01fc331180500e670a8c55174217e433e83bb0be2135c6014037866a0a6497b402183ce0af200bc6070c022b7a008c12905c1003e07c8528800f3e8401c8feb00423fbc1228017008e00e4007819900423fbc0088f4b000e3fb402783ef008a489401b4007802e011c0108fef001e10040cc8087000e3844028848901e63dec8968063007e1822022c04700223d2c01c8feb008a003c0cc80211fde013c1f7924724fa01dca6c80671d6501463b5801f081a01446b9842721960272028c34f11d100de4548155006e027a01fc0e302e5005e7f8808b0fa200447a580211fde003c01c8feb00a23e3c04384010332011c00b8eb308aa15040038e110156024c25d83c7007d024e0d0851500423844238847323623fb4206876b07860dd48e68e93238d022e0108fef010e00e47f5800f0802066402380171d66001c70887a1237600fe7f683e9081a35cc213803f1e2d014607c84db15ca1914a6b4047800e011c23880511d66019ca938fec80cf00dc007405180e200e4003806711523fd42068051084d019e01c8071008e11c413880111fd6003c003808b1fda10343b5802b01b2019c0b0408b80223d2c02280a900ee1c2413880211fde100470188670b1e3dec0498fe31be63fdc3058ff500a2073a033c0211fde0684a7080da808f02a40088f4b00723fac02280211fde019c7bd80471d66022c0598fed1152040a059c271000e1034244876b005636c47f4408b8022) (q (ReplayFast.packedGroup 6 0x1052051c3310d8a1e4432d912b131a149433081c327563b9a039d4bf066a3dac3cb4071839e2ccc547406780ce30b40388c2b02420eec05180090c86079c58181db1dfd01c65428067185a04843898bf301ba309c34286a5104e1f3441788030f621d7c41486db028e0eec01c89011206034460684d32aee0eb4348914508fe0e041c880f7033e01cc1e98b73026a0454038816680e70eb40f98599042e08542cb8277081201cc2b091e081a3019c06e80d100ce30b406e8fc70c8503760908067185a1c4c1dd8039014624149ba837f0d56529c4148c0d0db60f9c00486bd08ea047a033c0a300ce17140818c2712e20372081c58f0146019c2e28bf31e2a303485a83ad0271019e0818c27026e05cc0048be303b6019c614417380122a146158b0305360af41909034820730ac542813716060a6c05185c10012040c15e831b206905762e0953c826f04dc6158a8505420d140a3832102ba4c647e5415d83ce028a0a3c9ed03ae190c616813b864251b2033c121007219fc1dd80a30b8a2a1461582a10bfe019a090c1210276002408f413b8846028c36e85c50bee4054947897101ca04ea09bc00917c50426150863481c304b422d846a81470484004811f150a00246128bf30242051c084803901c223ac60680a3184d042609b8108828f2a14004814711d604da090cfa713d90386542800901c230940908c2d09920c84331803f026e172a090cb7300721a2438985ae81c300245f18a85024230b43dd87131606076c070412197c62a1409084c9184e22144a88c2a82af1dfc3f8414782760424542413b827630946138b73150a2fcc48887f106421e4c4128fc9181904ee36e8c2716e617142fb901517e60f0460683ad150a53d477b4137985230ac3008121184a30ac5f182a11852156c2f28ea70c62075c40a87f30ade0dfc4f688dd2ab200e2090c5c101ba54f458182bd17c60a6419d903a823f0054616410b8642099a084cc2b16e6219461340dd8dba17dc9ba8f3506d6039480a80dc82071a5c0048103115630aa081cb730676040c267803917e60424612838f0736421a084c103099e00e42648c0d17e60eec19088590d9a226c1bf91450f8643849ea8c2882070c8488c40e588364c8206ec5f7009d036e34c86dd0992468a068cc2d256a20bc4018c2716e6188c61440c7807a109a05ac5eb0c0e164c9e7862e81670a84aa240a38a0a44442ee8910813f17043f440778b2a39b42dd403d8bee18f404f80770c8602d401e9215016600240f380a328a2051c06d94968147028c2df80770c8600240f19343002902ce00481e725cd00f601e80b5014601dc321809f0b7e00240f3897701661afc08f40b380ee002432181e7016a25dc34180d0807b00f437180b3094a155427c86cb00ee190c05a80a30af2027c2e2800903ce55bc00a89771b4a04ec81480db203100f637180b3094a155427c80a30c9202d403b86430b0200f41d380c706b200540f389770b420c4c07740d18dfe01da05ac0a3015317140114077813e028c2df85c5085a50bc0118a5d143a28b452280dd0716231c40587bf00ed0276308862329d24ab203bc5e7280101d666984d9295900f601e80a30b7e227c2e280c70bee108485a81031b7a15e400f8443004602742a28e7700ea0b740b184971af101d60b5816905b6562201ec0a3016600f41fe926d0c6e01da01ec0a30c6e028c2e285bf007a10b406380b30a7637f432480a9016a018403a9043208e3ea4825808709b20c6408480d124723f9c43681f304fa1604817924b1c02055c912815d1efe04dc7ab40d1810e0184808891c80eb02d40518dfd007a16fc2e280751f720c6410982111f3e3e948c88fae80eb02d46fe803d014616fc2e280b301a242cc18c8213042201d47ed40d1816a031c0518649015237f42e2803d0b7e10b408480e5216e042c800821101a1042e0309239204e4bc493e82291fb2464484440e580c214ec0438319042608440b98fdd200e464484840b5818e028c32480a91bfa00f439785bf0b8a02cc2fb853b1d563b7c7718edd1d86042413b80b508be175475e92390b6639dc09040b5810e266c61a40a981523aac0738ec2807b028c059810b1bfa18dc3248077007a02a607280e31f5101de03b8401081242da03bd0b3080642fa01ec643014616fc059803d015201d68019191211900f637180c70e5e190c6fe8175021614ec05980a30b0218dc3248179007a18ac03b80b502123eec823819700ea41b48468f89068a0bdc00a41758102021c0418f411f360aa4a9a81851ad901de13a807704fa412a084c199033a067c7c68faf1eee04243ed407780c21e7c13a87090e863ea403b8517205e38041a2815d02ae00547ab8f7f05d25612054c53b0c86028c2c0810b1bfa18dc32485bf0b8a05d47aa802305520c4c054417580c240047d28fe7200e021c0ba417980c24284851903d1f6a429c043840102eb06640b9c2771239042e6fe8643018e3b74090872f0215048606380b30146160476a86e30aaa1084287933507d23a32054cf2d20d20fa482f409f815217dc04f858b0cda261a04fc1e91bfa031c2fb8121013e02242a28986813f048406385f7013e02a4286834a824302a437180b30a1a028c32485b10b7e17142fb817d0556162c72e8121239d02a637180b30a1a028c2df85b1216a) (ReplayFast.packedGroup 6 0x21c04286df0a1e03a40a68e45009a35b412e81531f22060ca354153829a143cab19552809b0134786936502a637f49b2404d89a21b7c28785550102021c0b58f11029a391412d82571e723a8c14491a90d3601320b5c50f02d606320bdc3e31c4505ae0a7815389d6388a0a7d23b261646120a6c0cd298a1af4452833d11be08ca074c0870102021407480cd253e1c52074c00901d10416737823105a20b92074c4d11c8a178439c8105029a054c074850f029e1d640e388e9003e36f20a9c1251c09053e28786df096a2dba0a6c39b0dbe15f42c18321021f559435a41058102021448f88bd00e224ec19a8299049a0fd207cc03d131103ce0438081010a398481f90d481c31f7406ac15122ed0316198806680eb140c033406b81aa4a2c25f800f0c4a043c8828491002a00f4949843921ea01ac0a780e1253a0314216810500e903862fd84390a663afc08880e081ab003c9458625021e441424885fb0a9d03161a08db9084d003e096800e80d70534078883d084d003e2618439225e0874883912f2a0645848ce843925164a4c10e80d51ac603cc206929d00d6003c295816a80d701a41a080c502a601ac00a85cd01f103ce89784392516085c949821d01aa358cab5817b02a603cc1b5839f0422087c30240f3a53a0cec03485cd01e642620bdd12f233a4ae421c821d01aa003e897950322c246740bd928b08e2081c7c990571f56416482a8f590a82100400740d581aa05142508311093908768ce92932266522210bc12d22c236142ec4211898610e400f880f0daa1b44852420b97a2352c4988d3a840f466422b833b234a3824863883083f30b348c6910e83df171c12141dd8c76108a0edc44505ae1fb4166938483970a1c7ad8268839316048fb41c79ae20bea0e1d359074106f631b8dec836f06f4091c1230956070c25281b7063a367c4d341b7824612ac0dc80151f4e289400a83130392048c25580151f4e28a2091c009002a0b3c0e381b719ba4ad40918828836f071c00481b7002907262ad85e51afa3ff20e3c009002a3e9c51981b9838e06e425b82f88373071c0dc8a1e838f071c79e84ab289d071e0e1803d0372071c2558a2a838f00f451b41b98372070e1c481bd825a01b448a8014837312940c441b7a56a20a43f9891a836b116465b41b380e2073c14d93ea808f09f402341ab866221220d4cf8b20f2053c7b941a5895a0c320d1d29b08d9068681189090cad067e33e8a60833b1414a2a41238be21fcc2828393024639920cdc2a10271065e28994be82e317a40b840cf8542128a054c0a90ee502de4d9819715d202dc098832105c219dca0640b78012066c0cb8ae90642073c0678ad9157a12cc19d80b720ae132456341498292158c6d2419b9f4e26ca0cbc19700122a6a0cbc0cf15b2065c25c8070832f1a8c06783450dd22b64739851915a626cc1b185e10ea62a2a0c4cfa70e3d028627f8bc4806f1a3c01b405380a6028209bc335026d05fe7d3872082fb13f46dd417980521dd20bac1a323a5059e34e83b881ff3e9c07f414b8cde47f209cc5ed0c6904de2f78e42824f178c23e411f80b608ea067c9b30a1e033c00d8ae9024e047c56384c71b25047e28780cf00362ba4038811f157a3e9c53d934710521b6c9e3401b8dbe21d400d412786d201c47d38a7b023e2af49a388290db612dc28785050716117408a8190823f033c7828369024d033e7d3850f00120c845749195024a062c0b68a7b15361e24a598a8a8037134486f8555019e440c64a801b0352052a038c11f0642047c03881d7009e04dc0e780d100122a3c09c921315521a5c53985eb02ce26a4092810b0cae4c245408aa507760cc42278f1305f205ce264905682733e9c4d44137801226a408f8a81026e5054097833b024104de0048a8f0662013c068807103ae2a7c8c38aaa825f1b747e883210c05048635e88db249d01c609781cf1352047c0048a8f02ce01c4555813729de17e453283352466048209bc04f01a217c4555811f025e073c37891b9024104be08f8e1500e2013c06885eb14e61a3c0048a8f02ce2aac300925906622a02038c9a9023e14142818a9f154a132c2e4404f823e0c844d4811f00e2385453988990c96073c0a38009151e059c09788db1502013c53284610bf60eec2f684d6809f01c408f89a91502385444c864b009e2aa40e78009151e094c5554071823e26a40048a8f02ce079c5328335026e05cc09c857f0b8a073c03882bd1c6e39143348aa482e726a409b8009151e079c5328335023e051c54f81670a0a17d4362879d02e601c4abd41738dba0e8c35a41679352047c33e867f01a22a7c0a3c32106a904e608f81e70b8a29942f781ce826f0c8408f412191d62aa208fc9a91556179c5578009023e075c95a88290fe64c8c06887bb004601c49f181ce823f190c557404f8b821a5c02794ff0d9a21ca027c11f024217dc9ff804e824329cc34781cf024200240f38a8f00e237fc53241218c022aaa072c5c10bee4dd40728397009d047e2b88a730d2e170400481e711560c84547807114ca216419a92f90dbe0afa068cbf501a2408403440d181a223ac08f8b93154e330ca2e870510a648743088cc4823f0344081c3150ce503460818bf505820342022c2a10089040e0048c4681bb0cec38840d1839e0cc466286011c82))) (q (ReplayFast.packedGroup 6 0x7cc01ac32100a1000e0788002803b123c9c2400380020da4799910f2446377c0258fd520ca3d7400e907d000641bc20280430e2e1d1c01a907902aa3e0c7bc8fad01ee11e406f88891b4206c40b79035046a0d1413882ba806b0d7c22a83c7114e3eb2001c001003a41f4887804b1eba377c83292231faa00d400f8369010a0efc1de800308e2001c03281bb008241e40aa8f831ef23eb407b94591aea1cc48df8385023101067ea8f330b1e001c020903520fa12947d68165033215040a28de90dda3a4200ed22328da0004887804b1eba377c83292231faa00d400f8019003a103c043906f077a124c24193150daa3e0c83c85890006018c07b845515ca28940038a0d0e5206ec1c186ea810f377c832840f2446021ca689078810f12941e386bb01e902166ef906506d23ccc20583e920e9010e9239225237641e40aa80431f05020e2db803d2745020633f8d8080c30024007404da4460742002c06500c20862000c001105202c2000c005000202043dd804d015e04b40eb8789010a1aa43f980a3068a00043518083010e003c2f888fb0aea13941bf88bb11f902be3218000810b028c041808501d102063b880a300020204042864303ae01344598247112501363c4804d0145001600080af01e6190c041877103ae03ac3c480a3010a0012079c0830f12028c00080850f7603a2075c0a30102021419a824e815f1ee405787890146020c042898d11ed03a64c68906819b178c3f740b1a56a0002057c087010217c48a740a38012028a052c69f28ca0de401940a3814624d40008087010a4ad441491b721aa24ca051c001014624b43de8fa710c5028e431853d000100164c688b2800300240008863014a215c040808510aa0a6400286bf00e50016000800910c6029442b800510de19fc42a8299066a43f42f4887e800b028c26780048147001400080a311061b74004886310aa029442b8299066a1d648ba824b10b636bc42f40ad8cfa13da052c0a3000a0004043808510fe220c052878d100a45fc2ef887b04961714a9e40a3810e021405190d5101a1e44052c0010012020c042885f131a218a051c00110fd00164458001800a1dbc93a8009000224dc0418085131a245a002c0010146234c0028009126e02040428137133e00f44c488d71159028e00089170012000449b8005014649d419880a512ce01ac4ae867f0a0a207c97085f101f2267a052c00101461e2c3e380a512ba4f1c4a640a580020014051878f0fbe0294723897a814b001400080090106021c70b895d00d613944b340a3801224dc026c083010a2632002c001000a3e9c47740058012000449b8985010a22b400288d305321c1c48b40058002002449b800512f6142c34788ad01060204042891706621c1c96682a10a3a267c4b380a9098226243b0895c800300240268000800b020c04384e10f0e4d7a000c001062a00040028083010e020479780ad1f29000600280a30106021c040808509220cec057800100ce22cc19a8f97203e3ce472f8185014a244c14e903904fe03aa052c087010a1b7495089072676243c2ad8503224500060518005015e0cec2488083010e0204042898d0f223e5c80f8f391cbe214c0c281831ec23ec400090950db23a8c34081d28003020c042898d0f22214c3c787df010e145400088e709c24aac472948f11c5000628a8083010a26343c888530f1e1f7c3c683eb0f161e0c043868f0002232427092ab118a523c461400185920cc405280010102021409b80b1077614fc22687b481631b1491885e1074a2662057c083010e22e4478892b11b20ccc8c5878f0f221f7c42984e122da4aac4948515291e249a056c18327bd001600280af030602b49ef83210676021480b40af815a02040428f1d01620cea056c0050146020494f822b03024c1c0a784ed03a61a6434b94fb049602b479d8f190b223cda056c0a303060412002c0a3000a08bc11880d71ee1001605180051e19028e05780a3015a3c440408087010a3c7c79c8d6f203902be05180ad0102021c06b8f1125f63ce2056c0cd01463c3404080851b2a02b4057833b02ea1a6c3f540af814602ba066c0ad019a39ac0a780a30106020478740cd815a48ea058c081010a0c6c78d40af8102021478e40ad8d7a142cab180ad015e02c41dd8083010a019c01c89810bda0cc44c6867f1ad102c635e850b2ac603ca057c93502d624aa056c43b2819028e05185f929de03a406686dd1fa20eec056814d0f8602bc49488fd12aa0cc433f881f0bce25d2057c6dd0106021c27085190fbe2144057892522da10cc79288d8815f020c04384e10fc21e44042898d11ee44d447a40ad8106021c042892b12d6019c01c8f871319028e11a80a5015a02bc0588083010e02140e38153040e24ac4b580670bda13fc4c680a30f1e194c7194207810e02040a687b71cc1054e0a98980838f03a42858943085213ca0b5c083010a23c454c87b724ea3e9c70c88d882a7020c0438085126a244c4bc915313190536041808524ea0534494898d11f905363eb8083010e1382074c0e90dba03cc0418087010a24ac4bf898121aa20343c8898d00cd03ce2818083010e020404280f3126a266448985e7131a0fdc3df878e81e7020c0438081010a39843db927501e6243c4c6893281d3060c0c2814d1ada51aa026c0090106) (q (ReplayFast.packedGroup 6 0x654071843e803300240468019004e00ac047956f00b206bc4a3401b8026004400182cf0012006c4228db50b9a077c0f2874d0b3a0b34804956f0b49006e8bb8013003a0b3c00d85a51b6a015c0e2919103f2041200dc071001255bc49088bf11620a64815401389ce3e9c1678003002200a4063934b0d3e0c1c0d3801b003a01c40048ee50d6235bc19f804d05220b34757814b2396004a014d177003a00447d380f5003a002400d9041022a0be40088003025a134c08f8c930776418c34687fd1e620fc491e89451459006e0088003059e002417088451b6a015c2e685d103be1a7c9a58307020255bc0fc80331d1e370c31b85bc80230b3c34d80291b6a0b8402b801b060e07e4004956f03be0c2c08080331b86069c42280030fea172c0088a592625006e0148db50e9a0b34001828f03be0b3c1708057108a1a6c00e800900361b3436791390dba1ab408881330b9616748048449014a1f6403e8531125e3a2c1ca401b805236d43a682cd003a211406882cf0d36000c0388009005e034c91780490b3a073c33c90ed00761b44132925b204a27e4049801b241500ee00e80291b6a1d34166802f059e0b84069922f0012012416181cf108a034403893270da613e40c3902501c100be34d82cf001200bc9648308805f1a6c06a86b6805300a400180090c920af2014c01d0012022400e802f01a201c404581d9001200ec34d8003059e0ba47e5802906163df48c8828d051e163c2d3833f03aa40dc8178193206611e409e4029805e00740688071011607647e58c990df6002401d8d6f009a0b3435880290d36000c16782ff034e36c40038e6b052240340e080b9008e29ac4b94047a06e0ba481782d5008e452c1af902c81732384001408b801200ec6b786b1003a00bc01480d10d3601c416782e9161e2bec05c81d71932022c96b87970f321fcc3ae9323042a07b418581a71b6239ac1388291201a40dc85881c10ece4a0c0fe88370b1e0efc81740b9803a3832045c01d0012022633981b2807700bc34d82cf12c20c1a014c00900520064044956f117e22c40f58f2a805f00740048971057a06cc017956f205500be00e800912e206cc15e8e3701ee00244b882bd003a06cc16782df00061a6c00e82cf03d2078c2bc844921be14c44979032802700740688b29001241040eb80130a3e2872009cc99003a482c969832f1a7a1f8c34f84f480070b3c18982df06260b3c170811b00ae4a2c05c801d0006073c009808b00e2002472a9079005e077c01d9035054224846278e8f20123c8201dc03b23fd02e6001801301160c4c00e80091f8e00bc0f384f4805f0af40d99034800700740018fc70026022c189928b20f202f46494003a5160c4c16782e10d3e004c0458e55000641e401781e711f2419431c81b7058900be009831320f2000c72a82cf05c2046c02b928b01161a7c0eb801d00e20b3c004802f035a016c2fb856303721614a0980b880b7313c6698b3102e22ff2009c0ef12b20c4c004805b01f21d3416681c501920b3c170928b00ae046c0a883092ade0044009900926ea134c0d685f91ced03be02d80ef01f30c4c167861281df0c4c3a682cd0192071402d82cf00120b847b2805702360544184956f025220d4009837503fe0024358952081c3024c4fc40c980b60c4c070405b80b60c4c16782e10d3e1a6c3508313003a01c4004815b025a51d426980c9057a079c0f740c98d3e1a6c350801d017b00f427a405b86260c0482d402fa8ea3b9418340258c22286200fc01d00e200245fb8c49050a2caa00ec313005e007c00e80f901de0b346da891500b6054408d812d00ae0b3c06480c301ae4b0421580250fea3f1c269405b82a204b402b800900b655bc6b78573067e10a43fa913f09a63d1c0e2810680b70c149ab922e805f245400f801d01f203bc2a882cd005e35c402d402fa1be36d402b811b003e007407c80ef02a202f41668e770216043c2bf8e5b005d043e2e8805a817b03e41668009017a0304210810b075220d2085c0f9003e00742e7805a818f173401e85ce80b741949b4906e803f14dc0638313003e04d400e82cf00b64d341668915022a04b40a88d830d361a7c2e6810e818f007c18982cf03ea007c1898135003a0b3c00482cd0216031c1b8869b05c214dc08a815106fa043e8378ecf079606a2063c009018d042e167869f06e2031a05cc58101724212063c3130a6e32842c080b9aade416a02ccbcb0409007e004801f1ade1ac4945839b005f031c212401f8626007c34f869b059e0b7c1be831320b5007e8fc8313059e00246b7804d02c20b3409680591b81007600e8377003e0b3c015803106e6042c05c9009005e0dd401290b4821700741bb8375003e00bc0158031059e002418981f92012009435883c2803b0c4c00e4105854a158c0f5401d820a3adc6de876b01f20b3400e82cf0b56211cac68c94820b3adc6de876b01f20b3400e80092ade076c167934b091e041488682de820b002498440f981e2013200ec2cf226e007418340f782923852079cf550395004633a8569002103ae15e80e903ce17eca3682e7127a0baa03bc5e50c2201da074c10b025a21f2058c6dd0b8a043a057d47b196208ca051c8d518ed021e3fd810c810b0e4c5594065952a4f5c58a406380f6420a025c3210cad010e19081a08083) (ReplayFast.packedGroup 6 0x1f40ae80d118960114026855b00d2310ca778e81039d01a633f851900d101f65ed8b0f1182312a038c49111b64b64741406f80e2013c02683210092073c15083451b32013c026832100920d1498c404f81120eec01b8b950012312402780d10cfa32ec34780710be201bc1988bf680df00dc022804d21fa07dc1508cb3142e53bc0e7405b8cfa015e2f99366809f002401b8cbb00ae0be428e804d172a3124955884b142e1b6c027814706424f341dd8c9b1656129c20c92fc80af013402b80e9006e01343708c49005e073c1dd8c9b0cfe013c15085ed2a8a2fda02bc059009900de004805b000600dc3ff807100ae188c4e9405780e2000c2c7807d009900de01b806f039e02340cf80d100ae03346258951009d015e037858f047e187c02b8e56811b016c812406f80b64094026802f01a219f400180370b1e1fbc2f2808c80b7000c2c7805b047e0114026806f1c8a108a037c90d0241016e022804d29de01bc5c7805b0a2a14647118b9080b7013402294ef00de2e3c0478611005e03442ac805b0d821a2c1ed8806811f01342c7808d80e201f60208b9680b70024038806f16f6016c5cb8611006e0114026802f29de03445c783db20cd01be2c7804d008201c2034c4331011016e4a881ce806f13e4026803700b601c4004800316f62bbc19d8951039e1b748fa8671014e283c1d0405b80e20ba42c78041009901661908ab6806f01640e780370012000c038895116f5016601b8071009a00bc0688197000621c201bc071009a016c068802f039e181c2918037102e2004a03805880b73da417187f10efe51740048bda80b30024625405786420132022c07100ae17ec068804d0d921b44ab181cf0012000c02280590542312c1308b7a80b3015c02686c90da2558c0e7800900060114150820d17b6312c5bd82c90b6901160018057009a1b243689563039e17ec06880590cfa178402d860117f22e5c19880b328b6141417a94470a2a011464e405ba81e1054409833121c24ab45b54059809a1b243689563039e00242f08c4b11fe2dea02bc05b00e2015c03480d100122f84026806f161e312c5ed810303b201641108b7b112a4ac4a96406f80d203440048be10bc201bc596807d1646022e1fa83930fee263a03ec04d0d9204bc4de406f8d920134038829900fa01bc50c8505025e327203ec07100d203440ec86c9009a00245f0807d230e27940978bec80fb07640b8405780b61b2403880690012034433e8be10bc201f43e0806f0fee022402b808b05325564596408b961e312c0ec8dda811303a4026407d809a482c09783ba80df01a4068867d00122f842f090fd0d8a2c3c62580bb17b5016e004805a80d3002436886c9009a4e7c02dc2bd0366000c00480dd009901660048c4b0ab615b436886cd009a0dfc09f849f09960be43ac890b192e1eac621405796460a64015404d8006189c0048c4f009a0cc45fe404d809a073c0048c4f00062e6c03882a126a6334a026c04d166200240018071189e2e6ca5f87970f122ff40e68cd2809b013450e40478032011a026c003015201a2023d1d103ce0cdc2c38565025100be0048103008e00bc2e2904d23be0c8482d40478b8a1b742fb864d23260f14072803d236500be36e8019022e163400cc1e70006171401182cb202600bc00c82b71c1209b200cc5fb005e00242e2826f0b7e190c011803d008e39c47048db9136a01347e180191fc9013621681f313c1011e43b8208805f01bc2b281e124f604a411e4025805e00cc68c85fb12c6079c3dd842d008e1da4012845b064204aa023c0331a3200bc3dd842d158a079c2fd8009127a36fc19092ef016203ac1378eae808b132c77e40338be2000c01780331a4217e433e800918ce2ecc3478015085a01146888a3529de34240fb83311821011600492b3005e18fc51a4033958a002463382a100664b5c608403b909e1c04a074033958a002463385eb0f361c04a0786011a3d00be5a1800918ce2b14a5f8797168600246338299005e34640ec833504a100be017803d1a4200cc2688189146900ce019842c805f2d0c017842d0d0607c4562800918ce0a146084033958a002463380cf1a3d00be5a18a350012319c19a8ac505323e9c5d9802f0bee4be4a7783b4805f2d0c0048ac51a420af4190800918ce0a6471a85ef1a220cd4334402b8006009e0138c5d16fa1a3c0938c5a804f009c93b802b1bde317a015c02718b22a44081804116f900a60018626804f23ac001801518bd00961cb80fa803f17dc2c3803d0ea20c9200dcce90c0233aa00cc2131d6900060008c3480270004976401186620112001c313059e0b7c001805722ed000e00981c500060a3c00e80110032173c2e69237040a48e401181e70186287404d92b510661e744de801f004a3bd200cc01d0006004c0e280190e9a0b3400d82cf0d3e167433c84492106112c0048027002608040ea869f059e1d341669245003a000c14781c50032167433c90830892075c00d8011067a00a41708845022a034401581b51d16334a015c2f90d0e048c8788c9d0f4a32d2014c1d703da01c40d6805b0b7e06cc96d40278d3e0b3c009874d059a007400181c50032167433c908308921a7c16783090006004c3a682cd039208042d3858f051e006c00e82cd235a02bc7628fab202e3e4c82e905320a2)))) (q (q (ReplayFast.packedGroup 6 0xcc2fc86dd004e1b041b1800507b60cec03891b918c614c401293a10b86426a01ac03518ca31ac634855b0c024d3c01b4035804e3b34019801b03ce04ea019c521004f006c0138c6b0066009c635801b006a23ac0124035952607cc2c782e9006a006a019c10316fd009e3158027003600cc0218c628067140c0138c650bd619f43e08701277a31a2013c01b01d2006c0178c6b18d218042f1802b0cfe14141fa8701004e00940ae885d0c65009e066884b0c02487200dc02918d900560a184970dcd004e33b8062800b00240028015002600bc63b80331702009c00d8c6f0dbe1344711809f0a2a1a3c6398065107e17bc58a401b802a004c017853b0845004e004800518e2006c63b80050012005436e801300560164004800518c200540198037004e0acc63788eb09a2388c639833b235e422a00dc009000a31c401d801b002a03a41cd401b801200146308015003631cc34b8037004e4e4401582b3009631ba01dc051001200146388015006e00ec015838f09920c840048037000a005443a9063096631ba028c39b007700543d98026803700540048037000a009c05a801b062e31841bf939d0055006e01b838f062d0016002801b0076005402888eb1a710146002803300362eec34781271a6d00ee0198005002a0c84028803b00360bc45dd401b802a0c84013834500660cec00d813a80770d140198015004e0cec190813b000a2b3400dc02f01d6079c02f902a800b009c7d3800516e2009c7d38005003629d457881d902e22ef200ec18d065609aa00dc0370662001400a801d00362ee40748b9f077612cc03e401b800a007453a8331002a0d1401380710be22ef45df860113d500161a282e9002a0cec02b800500be1f12009c0e90029001602b8015004e17c400285030a0a00ec02d8ab30036004a02dc56d03460ab42658422807700540138203112234c2002c01501d2016c2f8867d00de02cc00283931801001602d8005006d004e01d92ac800b0a842f8868f0fa618d446585db102a205c40e860f0c1a1fcc3dc875d0f3a157496283fb000a0d341ee819901be1c34009406f80b6015c3478ceb072601041988c2080b7016c013837f0346021202dc5f10ada2a0c19886f92511015e037801515060cc401380570dba016c2f8956309f219f42fc8dc51566175c568405b868a0054174849107ae1b2c037805715a2016c2f291b9159d01c631f817b092101be174806f0b1e07cc01a801480df009c00a834505d2015c03884f900dd01c60388057002a1a3c1748345004e01bc288877900820cc460e407191d6005202dc5c300e2558a02bc01500ae29a45a7809d11d62d3202bc057002a016c044809b01d214ec1dd405b802a009c9e682e30a2a022471188eb0769015e0448015004e015c04d805b01262d2a04dc015004e2b2c049c4d101fd022606d801480af14ec33e853101122cfc02b8ac08113005417483450a3a0c8419d905880df558c19d81c3014d01960fd8460802b01940048033002901a61c6803680cb009c0378065270e50bc02ac131099a0152032c06f16a62b54032829900d101960378b5318460ccc0328d3b15aa07642f8867d1ace3512037c02700660224676916100de3432044cc2301122b540328d3b0be219f401385050126351c059871d18f1024e0198bc10112308c01380651a7617c433e85f90e3a135c63c408980ca34ec0448ced072650bc0eb8c230be219f404987f7113a01a2049c0651a7617c42ba408d9bb20432044c02722c23434001806f80122f04611802718f20cc415180651a7617c433e8d33270e113a032c02700ca079c56a80a90aee351c676942f0bda19fc61180b300d101965a98c231a8a01946a3860106661d6c56a829b00de50bc1ab88150c6501be56a8b5318463514110875b004e15dc00481d7049231e2034c00918f10196011802680673e9c013c037005200cc0138d3b001231e40018bc100d2157c3478ad5071a010633e85f1015a43f494491270e0a197c2d14033806e009c03480e9064201942528041095212cc03780331a0e21d4695406f958221d456540338642000c0378049007e00cc01a81f3175901be01b838f064206841dd8d310bd602fa020c32101d20024001802700d22acc672802b0cfa010434b80490cae33ac1dd8f8480cb03a40328a2080832acc5cf804119cd019619080e9006e01a4032806f01fa1f9c05b804906ce2b3a037c06506420024001806913fe2764044882b14860124037805081133c043cb407d8be20892032c0271479017e03280a2804f017c165805f24f617ec014802700fa011c6a3407d8006009c02f802f02ba02dc69f8041177d009e02f802900d201f401b8003001217b40448ab319da2e7c013815d05421a4c673408980d2017c33f838b033a23b414980911ce101f62828a2080bf01f4004808d1e0e022402f408d8012000c03e808d057a2d4405b8c7711aa350c9b3808f867638e2046c00913fe0226004806500fa000c034808910561e6c38081388113153453a868f1fbe1804568407d805200bc522406f83e628fa034c237001227fa027c6210bf2432c6fe8732809b30f43008c3a808b114401bc037009a013c36f832109a21adc34b8a17009e011402688211c89013e001800900de27e40378089005601bc5bd868f188a013c0268bdb0592) (q (ReplayFast.packedGroup 6 0xe433f80a10d8a1e7405e9367105602d405280a90206002a050c5f10bea17b400580b501520292006c50f000a031428c850f018a1444002800d012e3e9c04d935f10961aa4050800e801b143c0628511000a13e4198802b28d20032062c0c501ed040e00284330be2143c33e84f9015a1e7409480018a32149c292810301ee06ac96b8297053e0002094d0f9001d02dea5f80b681133e9c044400d8a3200348b2411f81ba00ca01bc3d1006d04561ea8036821f0f2401b410b879600da084c3cd006d041e1d6803681cf12cc01b40e189aa14d206fc4d523090016285800481bb142400240db8a0e001206ac4410009034635e800480a315ac02840cf805e008a055d27b015503267478166815f367426f40a38a0602f203fc129022a01fc0834091801201f2041c05f089e01aa021c1a5006d00760bb8004801f007400782cb0105003e004801d0106003c064804301b6038400e80cf0a0600dc25687348087010c004801d0106003c06480df0542038403c80d1116e028a041c0af0012037c04180db053a043419a83490f361c04084804281070384057801d0046002c088867d01060014051809109f6033e2a180d08107008c08880af01460074011800b0cfa02442818e4701a1007600e810b003a17840678083008e04aa041c10f003b038400e80af01ba19fc04180a30123002406f83350fde1e5c14280428107141406e401d81ba141406e80430012037c051811f01060014285867f103e43f405992750526036c01185f90016007404887608107037404180e701aa3e9c07040d581a219fc00480d50d1e047c0fb40e78256043c08585e1019e011a041c08301ce044401e810c81cf002406f8083015e0cd406e84fd0cfe1fbc3cb8043050a028a041c0830145033642586d88107037427e867f0106000c06a4083846a002406f80cd010600a6164868f06621fbc40f925d2a8a06ac3c092750a4e149407382ed04f2435a005c029001501160148044809b00a402640838052020a055c029015504be014842c825700a42db41298052157a093c02908d1048e014818e823f00a4237411b80520d0a08cc02907f1045e01483ce822b00a47a4411180524ba2087c029274504360149396821700a49d34107805226ba082c029110d040e0148982820300a449c40ff805234a207ec029176d03ee0148c1681f300a45f540f78052320a07ac029192103be01489b481d700a452740e58052297a071c029139903860148a5c81bf00a464740dd8052340a06dc0291ac103560148bd681a300a46a840cf80522672066c029133503260148d26818f00a45c440bf80522eaa05ec02915b502ee0148b3c817300a45b340b580522d6a058c029164102be0148b64814b00a46a940a3805230ea04fc0291879026e0148b78812f00a4605409380522462044c02915f102160148bd880fb00a45054073805227da038c029151901be0148b4880d700a45644065805229c2031c0291539017e0148a7c80b700a451c40598052278202bc029157d013e0148a2c809700a4682404380522b9a01dc32d000900d621d8004806713bc00240118be21bf2006c38b006d002e00580091911002e0088a5715ba002c002834518660cc40068d5b10561e74019915d00ae33ec27e83430d8900ce56e8c33068a004452b800d1ab60a840058d1d09623c22008ca57068a352c0088d1d1f4e1a349558bd110961e246198331006654b2018c03102f1002e52b800b1912142c619803b002200d201dc00b18663224006804b009d00d668e80431a95002e169800b1a9600ec619400b8016142c63e400b863a002c12f871c80170b4c01a898b00160d4c2238943012e262ca2f8ac30ae500d63728034805b00b49a8403b96be00ec2818b5f25d23e9c02c806d0ec901665e8868f0a760ccc158820b089e49740b6850b15ea3472008cfa717a230cc02c91610eca0eec02d80050a161104008851509e205b48c587910b6e1b12008c01122d9016e6a5916119f62b74164805908e214649af926525f245344258297053e1aa491483d902f901661988c3280af45743b24051855a1dda027d2d715ba0a841428d5b0c422d7a025cd5b1ab21e548708797236e23348bd868d07ae375c68e400d99122b7419886e31ab20034002803516be4ba414c94bf02e248143ce81d717a202041678e4919f500362878c8909aa00340b6804b0c7e0d6c6fe804f03160564728404b95ba2d7c22992e9053201cc048818c801b13546ac8c890662012c006808306b613fc271404b8d1e000c5e84033991200340028d4b14ae0cc428585b7008634748b08cfb01021e440194043a556004642587890065003627f804b09aa322419880111a9600340fb86d90ca6212c354835b09b90046644801100961354229821b19120cc42fc80431a3a12c452b93111e1218fc149826b06d2185a025c5e71ab1010e37184530bf255d4002806b19f613f43b2821b1ab2322419880030676010c149826b06d2029c31f8a5680874bdc2e990fc80232b746ac83311ab6004430082a11056347497b87970c9e033427e8a5722ba33ea01dcc8915ba52fc3ca90e10f2e1e243ce8c89066a14ec2fa850301021fbc67d864f0caa1b6489585150646003201ac5f906c500ce7d38125070e2f42013c2a127de20aa012c0271d9a00d400d810318d2) (ReplayFast.packedGroup 6 0x13fc009800b0036068c015800f06fe0cc4874400d801a00460138022801b0014006801080370014008c12700fe006a006c001006a0064009800d001600543bd837f00060144a1984a50056007435f80a3003e1b6428a801120fe455a00fc84b109a214c3f987af0f3a15d401b821325ad0076009833100c1006e0058069003d006600c86e3000214340028003067604848fa802700fe046408880152866002c33e84cd055d006600d800100f2006200dc11b000a004c005867d004e046408b807f21f9004e0488001002601e40028001002a009407b8503105a1cd2009c00b000a17c40008015004a19f408c801301ee140c021401381220154000400d801a009c0068001034600a400d800500060cec0099503084600b400e85111ae100b6000801d1fa2068c098803100060e9c2dc93f1001e10bc89281dd05e5004e0068001253604c401880131e0500ae0008131253600c4009942d094a005407d806700ea1cd200dc12f020e04bc0008005002a0094037806b12a203fc2fc812f0002005403580050006173400d4029801a08d4013c0010c06005402a8131253614440288e310322014c0608b8b012a497c016877b01be358c3928010801b01cc0118019000a002c33e807f024e003440f90e10f821fdc05687910c5608d4000801500d2000ca1985bb24ba1b5c94490e90aea101432f81bf0eda0c9a00cc091000a049c08d807f0032002c33e8001002a4c4407f80fb016601aa00cc00b0cfa01fc002812702361f04380801900e2066c04f4019800200d400281270236002c33e807f2516509c00c80b301c9008e071800500fa044403f800b0cfa4d9c077401d800619c4053807b0741006e079833b1ff603f200cc001002a020c05e4011806a047a002c06d00030024000800501ca0044002807f001a19fc03e80ef016601ca008c04f000b3e9c0068001000a004404d809f00e20a84007804d11e5004607c80058002003400280f5018e0044300800e80231a3c4654005800200340028085017e017c33f85050165001600283bb0002049499e816d29661e243cb85050096520c02b4005800202840928331001a001433f804b004e015a002c3310de649ca000c00100e6008c00080710126025c00d800b0032019c0148fa70136023407d80d5024a00140158143003a044a002c00d0046006c000809700320eec0148067000a002c1c98fa7011a03ec06a809b00e20b1c01c87f10f5a1edc008811d0a2a00cc1eb83f280230e4c0738115041e004201cc00d0046006c005800100e2025c00c802907263e9c04d82c7007204bc3358067011a03ec06a868f0676024c870877f0dae1b6417682ef0bfa14540f68135257612741cd804503ca057c02e40398b76055c8a3402b81aa034430c9171025e027400740298032019c00d800b0726000c057809a80333e9c01d40018006008c00d80190002049c3b2800d001608d4027843300b201fc164868f00fa041487b855b00510006011801900361d94005803b000200ac07b80c708661464164868f1012156c00740018776003400283310fde1e5c02080bd000200e2020c125031605b4052403b8676048431f40198046006c3b2800d00820eec00c802b0662013c40f800524ea3e9c0928387017d006e2fc80468033003c011804101a20064005839300ca040403180f70036075c0ef81e51bb6461c04387f1024e43843bf8fa7018e1a3c164807722da0bbc0978515026a00ec064401b8046010403280f7001a0064005855b07261414aac928908621fc4093801b21c21dfc29b80630202031c9f8868f059201dc17686d705a204bc0f685fd1ff2026495d406580460064005800d0662022a00cc5f90031010606886e301b647d2011c023009e008c032800d008201fc091867f0d8a1e440448003018d0106091867f01c601fc3f78797050a01ca011c02300ca002c054876500160034040868f0232019428286c50f2202241c98040811303e405881cd001d020604080230ec9020608c80650112002c0548505010102a605d8097005607640b8800e8113046401e83bb010302047d3809a810300343f7879701120194142810280cb0034031805700ca0cd4040879101de01c40548fa700bd02a64ad800e803300648e881e701520bac19b40478156011a057c0e71245021e01580870049018600f800a802b1e14074916100fe0054005837f00c20024091801fa1d2003a00ac12d2526108c09680e9002a1e142c080090156050200ac12d0bb2130c1cc85f7251e04b494991130d9e0374057857b003e02d434e92d5002a52ec0704015825a4a4c2fb928f2226037405786cb08724a2c24e849910f2005205ac12d22261b3c94985f7251e0e6406e80af0af6007c0b1812d252617dc9478399222603740578143016a21dc2a386290ff102d6065831e815f338c7438dbd0ace1cf414092192252051407040a589f6146419880af0652196406640a1800a00362f3800e800b00142878511001a02840628129016a029433f864f00ae02ec36c92f5050904a601580f70cfe24c4081cfa7018d0316050800d000a144404b867f014902d6050800d000a144405a80a50cfe193c02580570db24bd441540b5801a001428880a90eca0284052c4f924ba19640944039807219fc21981288143003428780050a2213e428c80f700ce))) (q (ReplayFast.packedGroup 3 0x14762802f11d60f0c829810f07364142006c001000a034c252800d02d200fc6c3400d81ae030c215800b80020024005887509a2195c34b800506763b1482b810b0212414ca2090508017437c0004005800a03c49118222800b0c84000c00100160b2c0058005007a00340758001002a003c006851d00b5003e007800d0002005400194330db2214c3ce8091297e03ba007c00d01c50016008810d000a045c006812300fe1fbc007879701ea02dc05c4011800a0af408b8003011d003e006807f000a048c408400d8002002c0028511019e15ac301857711a2045c15e817f02be160c39183ec801700440008019001a) (q (ReplayFast.packedGroup 2 0x82400386c7000a3b14004800f0016042c087905720b60eac07684c9000203a406c400f801a163c10480070d8e004485a800f299500463638005001200342c78209000e003c82e905b0022172c00b861d004203b2008ce590001003e2c781bd20b50036363800101d2035c061800b001a415c264842b0002) (ReplayFast.packedGroup 1 0x4190800300020014024800b0845001600086c7000a3b140039053216a0024828810902e5002636380070a66414a003c001001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38510 : (runProg 6 (evenMask 217) (s38510,get4 s38510 0) p38510).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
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
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [23, 33] [57] 0 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h31 h38 h52 h63 h64 h76 h80 h84 h90 h93 h94 h100 h102 h104 h117 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38510 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3787,Z7612,(R u1 Z4 1)⟩,⟨Z961,(R Z4984 u14 14),Z961,Z961⟩,⟨(R u7 Z1992 7),(R Z5543 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 Z2827 63),(R Z6368 u31 31),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4108 u14 14) u117 117),(R (R Z7768 u28 28) u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5103 u84 84) u93 93) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2217,Z5635,Z2217,Z2217⟩,⟨Z3018,(R Z6704 u52 52),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z415 65),(R Z4393 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1385,(R Z5227 u93 93),Z1385,Z1385⟩,⟨(R u62 Z2360 62),(R Z5783 u117 117),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3335,Z6894,Z3335,Z3335⟩⟩,⟨⟨(R Z651 u93 93),Z4663,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1714,Z5435,Z1714,Z1714⟩,⟨Z2602,Z6016,Z2602,Z2602⟩,⟨Z3574,(R Z7249 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3835,(R (R Z7658 u31 31) u52 52),(R u65 Z25 65)⟩,⟨Z1032,(R Z5013 u14 14),Z1032,Z1032⟩,⟨(R u104 Z2076 104),(R Z5563 u93 93),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6452,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4172 u84 84),Z7797,(R Z297 u102 102)⟩,⟨Z1200,(R (R Z5129 u84 84) u100 100),Z1200,Z1200⟩,⟨Z2240,(R Z5670 u100 100),Z2240,Z2240⟩,⟨(R u121 Z3060 121),Z6745,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4424 u100 100),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5245,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u63 Z2411 63),Z5808,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3385,Z6978,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4904 u14 14) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1762 u100 100),Z5466,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2646,Z6092,Z2646,Z2646⟩,⟨Z3642,(R (R Z7413 u28 28) u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3877,Z7709,(R u1 Z41 1)⟩,⟨Z1088,(R (R Z5032 u14 14) u117 117),Z1088,Z1088⟩,⟨(R u121 Z2121 121),(R Z5589 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2917,Z6509,Z2917,Z2917⟩⟩,⟨⟨(R u71 Z320 71),Z4216,(R Z7838 u52 52),(R u71 Z320 71)⟩,⟨Z1232,(R Z5157 u84 84),Z1232,Z1232⟩,⟨Z2271,(R Z5691 u100 100),Z2271,Z2271⟩,⟨(R u62 Z3192 62),Z6831,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4490 u100 100),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1604 u127 127),Z5278,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2461,Z5830,Z2461,Z2461⟩,⟨Z3446,Z7016,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z823 1),(R Z4928 u14 14),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1815 u100 100),Z5486,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2694,Z6212,Z2694,Z2694⟩,⟨Z3706,(R Z7491 u28 28),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4068 u14 14) u93 93),(R Z7742 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1115,(R (R Z5059 u84 84) u93 93),Z1115,Z1115⟩,⟨Z2173,Z5617,Z2173,Z2173⟩,⟨(R u57 Z2947 57),(R Z6580 u31 31),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4334,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5184 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2319 u61 61),Z5759,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u126 Z3303 126),(R Z6867 u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4603,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u1 Z1666 1),Z5305,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2522 57),(R Z5869 u117 117),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3515,(R Z7139 u31 31),Z3515,Z3515⟩⟩,⟨⟨Z897,(R Z4964 u14 14),Z897,Z897⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5513 u93 93),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨Z2772,Z6292,Z2772,Z2772⟩,⟨Z3741,(R Z7568 u28 28),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3806,Z7619,(R u1 Z12 1)⟩,⟨(R Z968 u84 84),(R Z4988 u14 14),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1997 7),(R Z5548 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2831,Z6400,Z2831,Z2831⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4114 u14 14),(R Z7776 u31 31),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2224,Z5641,Z2224,Z2224⟩,⟨(R u57 Z3022 57),Z6715,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4400 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1390,(R (R Z5231 u93 93) u117 117),Z1390,Z1390⟩,⟨(R u126 Z2380 126),Z5791,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3351,(R Z6899 u52 52),Z3351,Z3351⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4687,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1720,Z5441,Z1720,Z1720⟩,⟨(R Z2610 u122 122),Z6032,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3591,Z7275,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3859,Z7672,(R u65 Z29 65)⟩,⟨Z1049,(R (R Z5017 u14 14) u117 117),Z1049,Z1049⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z5568 u93 93) u117 117),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6468,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4180 u84 84),(R Z7806 u52 52),(R u7 Z305 7)⟩,⟨Z1206,(R (R Z5133 u84 84) u100 100),Z1206,Z1206⟩,⟨Z2244,(R Z5675 u100 100),Z2244,Z2244⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6762 u52 52),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4439,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5252 u100 100),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2423,Z5814,Z2423,Z2423⟩,⟨Z3412,(R Z6990 u52 52),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4909 u14 14) u84 84) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1770,Z5470,Z1770,Z1770⟩,⟨Z2651,Z6124,Z2651,Z2651⟩,⟨Z3649,(R Z7437 u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R Z7716 u52 52),(R u65 Z62 65)⟩,⟨Z1098,(R Z5037 u14 14),Z1098,Z1098⟩,⟨(R u121 Z2128 121),(R Z5593 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u104 Z2923 104),(R Z6528 u52 52),(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨(R u71 Z325 71),Z4227,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1248 57),(R Z5163 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u76 Z2278 76),(R Z5696 u100 100),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u126 Z3197 126),(R Z6841 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z535,(R Z4502 u100 100),Z535,Z535⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5283,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R u104 Z2482 104),(R Z5839 u117 117),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3472,Z7084,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4933 u14 14) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1822,Z5491,Z1822,Z1822⟩,⟨(R Z2714 u84 84),(R Z6236 u80 80),(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3712,(R Z7510 u52 52),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4076 u14 14) u100 100),(R Z7748 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1124 u94 94),(R Z5065 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2185 u122 122),(R Z5621 u117 117),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z2956 121),(R Z6597 u31 31),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4355 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1341,(R Z5190 u84 84),Z1341,Z1341⟩,⟨Z2334,(R Z5764 u117 117),Z2334,Z2334⟩,⟨(R Z3315 u127 127),(R Z6879 u52 52),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4616,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u1 Z1678 1),(R Z5418 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2547 121),Z5956,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3522,(R Z7150 u52 52),Z3522,Z3522⟩⟩,⟨⟨(R u90 Z910 90),(R (R Z4970 u14 14) u93 93),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u38 Z1931 38),(R Z5518 u93 93),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u62 Z2781 62),(R Z6308 u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3759,(R (R Z7588 u28 28) u31 31),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3825,Z7636,(R u1 Z16 1)⟩,⟨Z976,(R (R Z4994 u14 14) u100 100),Z976,Z976⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5554 u93 93),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u63 Z2836 63),(R Z6412 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z247,(R Z4123 u84 84),(R Z7781 u31 31),Z247⟩,⟨(R u71 Z1175 71),(R Z5117 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2232,Z5650,Z2232,Z2232⟩,⟨(R u57 Z3032 57),(R Z6729 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4408 u93 93) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 Z1421 90),Z5237,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u126 Z2393 126),Z5797,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3357,Z6926,Z3357,Z3357⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4699,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1727,(R Z5447 u100 100),Z1727,Z1727⟩,⟨Z2632,Z6048,Z2632,Z2632⟩,⟨Z3596,Z7337,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3863,(R Z7693 u28 28),(R u65 Z33 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5022 u14 14),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 Z2086 57),(R Z5574 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z6488 u52 52),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),Z4196,(R Z7817 u52 52),(R u7 Z309 7)⟩,⟨Z1217,(R Z5148 u84 84),Z1217,Z1217⟩,⟨Z2250,(R Z5680 u100 100),Z2250,Z2250⟩,⟨Z3117,Z6799,Z3117,Z3117⟩⟩,⟨⟨(R u90 Z485 90),(R Z4453 u117 117),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u62 Z1504 62),(R Z5256 u100 100),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2448 u127 127),Z5820,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3424,(R Z6997 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R (R (R Z4917 u14 14) u84 84) u117 117),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨Z1788,Z5475,Z1788,Z1788⟩,⟨Z2659,Z6180,Z2659,Z2659⟩,⟨Z3656,(R (R Z7455 u31 31) u80 80),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,(R (R Z7733 u28 28) u31 31),(R u65 Z66 65)⟩,⟨Z1102,(R Z5042 u14 14),Z1102,Z1102⟩,⟨Z2147,Z5608,Z2147,Z2147⟩,⟨(R u57 Z2935 57),(R Z6548 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4240 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5168 u84 84) u117 117),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u76 Z2287 76),(R (R Z5702 u100 100) u117 117),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3207 126),(R Z6847 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z576 76),Z4554,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1650,Z5289,Z1650,Z1650⟩,⟨(R u104 Z2491 104),(R Z5848 u117 117),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3498,Z7106,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z853 65),(R Z4953 u14 14),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1842 u52 52),Z5497,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R Z2718 u84 84) u100 100),Z6252,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,⟨Z3725,(R Z7520 u52 52),Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z141,(R Z4084 u14 14),(R Z7753 u28 28),Z141⟩,⟨Z1129,(R Z5071 u84 84),Z1129,Z1129⟩,⟨Z2189,Z5626,Z2189,Z2189⟩,⟨(R u121 Z2960 121),Z6632,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4371 u93 93),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1365 u28 28),Z5214,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2344,Z5769,Z2344,Z2344⟩,⟨Z3320,(R Z6886 u80 80),Z3320,Z3320⟩⟩,⟨⟨Z618,Z4631,Z618,Z618⟩,⟨(R u65 Z1695 65),(R Z5423 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2582 u52 52),Z5976,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3528,Z7167,Z3528,Z3528⟩⟩,⟨⟨Z922,(R (R Z4974 u14 14) u93 93),Z922,Z922⟩,⟨(R u38 Z1943 38),(R (R Z5524 u93 93) u100 100),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z6328 u80 80),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3775,(R Z7593 u28 28),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,(R Z7649 u28 28),(R u65 Z20 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R (R Z4998 u14 14) u100 100) u117 117),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u71 Z2021 71),(R Z5559 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u63 Z2842 63),Z6436,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z290,(R (R Z4144 u84 84) u100 100),(R (R Z7792 u31 31) u52 52),Z290⟩,⟨Z1193,(R (R Z5123 u84 84) u117 117),Z1193,Z1193⟩,⟨Z2236,(R Z5666 u100 100),Z2236,Z2236⟩,⟨(R u121 Z3047 121),Z6737,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R Z4416 u93 93),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨Z1427,Z5241,Z1427,Z1427⟩,⟨(R u63 Z2404 63),Z5802,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3376,(R Z6962 u31 31),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z714 7),(R Z4711 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1758,(R Z5451 u100 100),Z1758,Z1758⟩,⟨(R Z2638 u52 52),Z6060,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3616,(R Z7375 u52 52),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3873,(R Z7699 u31 31),(R u1 Z37 1)⟩,⟨Z1079,(R Z5027 u14 14),Z1079,Z1079⟩,⟨(R u121 Z2112 121),(R (R Z5581 u93 93) u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2911,(R Z6497 u31 31),Z2911,Z2911⟩⟩,⟨⟨(R u7 Z316 7),Z4203,Z7827,(R u7 Z316 7)⟩,⟨Z1228,(R Z5152 u84 84),Z1228,Z1228⟩,⟨Z2259,(R Z5687 u100 100),Z2259,Z2259⟩,⟨(R Z3121 u122 122),Z6811,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R Z515 u12 12),Z4464,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1600 u93 93),(R Z5273 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2453 u127 127),Z5825,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3430,(R Z7003 u31 31),Z3430,Z3430⟩⟩,⟨⟨Z811,(R (R Z4923 u14 14) u93 93),Z811,Z811⟩,⟨Z1805,Z5481,Z1805,Z1805⟩,⟨Z2663,(R Z6196 u28 28),Z2663,Z2663⟩,⟨Z3672,(R Z7468 u80 80),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4056 u14 14),(R (R Z7738 u28 28) u31 31),(R u65 Z70 65)⟩,⟨Z1108,(R (R Z5047 u14 14) u117 117),Z1108,Z1108⟩,⟨Z2159,Z5612,Z2159,Z2159⟩,⟨(R u57 Z2940 57),(R Z6568 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4319,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u90 Z1316 90),(R Z5175 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2304,Z5754,Z2304,Z2304⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z6860,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z586 76),Z4571,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5295,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u57 Z2509 57),(R Z5858 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3505,(R (R Z7128 u28 28) u31 31),Z3505,Z3505⟩⟩,⟨⟨Z877,(R Z4958 u14 14),Z877,Z877⟩,⟨(R u38 Z1873 38),Z5506,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2741 u61 61),Z6268,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3735,Z7546,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z164,(R Z4096 u14 14),(R (R Z7764 u28 28) u52 52),Z164⟩,⟨(R u7 Z1141 7),(R (R Z5098 u84 84) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2207,Z5630,Z2207,Z2207⟩,⟨(R (R u121 Z2964 121) u122 122),Z6660,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4384 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1375,Z5220,Z1375,Z1375⟩,⟨Z2348,(R Z5775 u117 117),Z2348,Z2348⟩,⟨Z3324,Z6890,Z3324,Z3324⟩⟩,⟨⟨(R Z646 u93 93),Z4639,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1703 65),(R Z5429 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2590,(R Z5992 u28 28),Z2590,Z2590⟩,⟨Z3547,(R (R Z7200 u52 52) u80 80),Z3547,Z3547⟩⟩,⟨⟨Z941,(R (R Z4979 u14 14) u100 100),Z941,Z941⟩,⟨(R u38 Z1949 38),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u126 Z2813 126),Z6352,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3782,(R Z7597 u31 31),Z3782,Z3782⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3789,Z7615,(R u1 Z5 1)⟩,⟨(R Z964 u84 84),(R Z4985 u14 14),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1993 7),(R Z5544 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2828,Z6380,Z2828,Z2828⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4111 u14 14),(R Z7772 u31 31),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5107 u84 84) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2220,Z5636,Z2220,Z2220⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6708,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4395 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1386,(R Z5228 u93 93),Z1386,Z1386⟩,⟨(R u62 (R u38 Z2362 38) 62),(R Z5784 u117 117),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3337,Z6895,Z3337,Z3337⟩⟩,⟨⟨Z683,Z4665,Z683,Z683⟩,⟨Z1715,Z5436,Z1715,Z1715⟩,⟨Z2605,Z6020,Z2605,Z2605⟩,⟨Z3575,(R (R Z7255 u28 28) u52 52),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3837,Z7663,(R u65 Z26 65)⟩,⟨Z1041,(R Z5014 u14 14),Z1041,Z1041⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R Z5564 u93 93),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R Z2874 u117 117),(R Z6456 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4173 u84 84) u117 117),Z7800,(R Z298 u102 102)⟩,⟨Z1202,(R (R Z5130 u84 84) u100 100),Z1202,Z1202⟩,⟨Z2241,(R Z5672 u100 100),Z2241,Z2241⟩,⟨Z3071,(R Z6746 u52 52),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z477 76),Z4429,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u76 Z1439 76),(R Z5248 u100 100),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u63 Z2413 63),Z5809,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3386,(R Z6980 u52 52),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4906 u14 14) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1763 u102 102),Z5467,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2647,(R Z6096 u52 52),Z2647,Z2647⟩,⟨Z3644,(R Z7415 u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3878,Z7712,(R u1 Z42 1)⟩,⟨Z1090,(R Z5033 u14 14),Z1090,Z1090⟩,⟨(R u121 Z2123 121),(R Z5590 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u104 Z2920 104),Z6512,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u71 Z321 71),Z4219,(R Z7842 u52 52),(R u71 Z321 71)⟩,⟨(R Z1233 u84 84),(R Z5158 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u76 Z2272 76),(R Z5693 u100 100),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u62 Z3193 62),Z6832,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4495 u100 100),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5280,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2467,(R Z5832 u117 117),Z2467,Z2467⟩,⟨Z3469,Z7023,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z828 1),(R Z4929 u14 14),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1816 u100 100),Z5488,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2697,Z6224,Z2697,Z2697⟩,⟨Z3707,(R Z7492 u31 31),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4071 u14 14),(R Z7744 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1118,(R Z5060 u84 84),Z1118,Z1118⟩,⟨Z2177,Z5618,Z2177,Z2177⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6588 u31 31),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),Z4335,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5185 u84 84),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2320 u61 61),Z5761,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u126 Z3304 126),Z6868,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4604,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u1 Z1668 1),(R Z5307 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2535 121),Z5874,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3517,(R (R Z7143 u31 31) u52 52),Z3517,Z3517⟩⟩,⟨⟨(R u90 Z899 90),(R (R Z4966 u14 14) u93 93),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z5514 u93 93),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u62 Z2774 62),(R Z6296 u80 80),(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3752,(R Z7578 u28 28),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3808,(R Z7621 u52 52),(R u1 Z13 1)⟩,⟨Z969,(R Z4989 u14 14),Z969,Z969⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5549 u93 93),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2832,Z6404,Z2832,Z2832⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4115 u14 14),(R Z7778 u31 31),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z5112 u84 84) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2226,Z5645,Z2226,Z2226⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6721 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4403 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1391,(R Z5232 u93 93),Z1391,Z1391⟩,⟨(R u126 Z2384 126),(R Z5792 u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3352,Z6900,Z3352,Z3352⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4688,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u38 Z1723 38),(R Z5444 u100 100),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2611 u122 122),Z6036,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3593,(R Z7288 u52 52),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3860,(R (R Z7688 u28 28) u31 31),(R u65 Z30 65)⟩,⟨(R Z1070 u93 93),(R Z5018 u14 14),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5569 u93 93),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z2878,Z6472,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z306 7),(R Z4182 u84 84),Z7812,(R u7 Z306 7)⟩,⟨Z1207,(R (R (R Z5134 u84 84) u100 100) u117 117),Z1207,Z1207⟩,⟨Z2245,(R (R Z5676 u100 100) u117 117),Z2245,Z2245⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6786 u80 80),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z481 76),Z4443,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5253 u100 100),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2428,Z5817,Z2428,Z2428⟩,⟨Z3413,(R (R Z6992 u28 28) u31 31),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4911 u14 14) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1771,Z5471,Z1771,Z1771⟩,⟨Z2655,(R Z6136 u31 31),Z2655,Z2655⟩,⟨Z3651,(R (R (R Z7444 u28 28) u31 31) u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,Z7717,(R u65 Z63 65)⟩,⟨Z1099,(R (R Z5038 u14 14) u117 117),Z1099,Z1099⟩,⟨Z2131,(R (R Z5594 u100 100) u117 117),Z2131,Z2131⟩,⟨(R u104 Z2924 104),Z6532,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u71 Z326 71),Z4228,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1251 57),(R Z5165 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2280,(R (R Z5698 u100 100) u117 117),Z2280,Z2280⟩,⟨(R u126 Z3198 126),(R Z6844 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z545,(R Z4506 u100 100),Z545,Z545⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5285,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R u104 Z2485 104),Z5841,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3473,(R Z7097 u28 28),Z3473,Z3473⟩⟩,⟨⟨(R u65 Z847 65),(R Z4934 u14 14),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1827,Z5492,Z1827,Z1827⟩,⟨(R (R Z2715 u84 84) u100 100),Z6240,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,⟨Z3713,(R Z7512 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4081 u14 14),(R Z7750 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1126 u94 94),(R Z5068 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2186 u122 122),Z5622,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z2957 121),(R Z6600 u31 31),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4356 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1355,(R Z5208 u93 93),Z1355,Z1355⟩,⟨Z2336,Z5765,Z2336,Z2336⟩,⟨Z3317,(R Z6881 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4623,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u65 Z1689 65),(R (R Z5419 u93 93) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),Z5964,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3524,Z7154,Z3524,Z3524⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4971 u14 14) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u38 Z1933 38),(R Z5519 u93 93),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u62 Z2783 62),(R (R Z6312 u28 28) u80 80),(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3760,(R Z7589 u28 28),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3826,Z7639,(R u1 Z17 1)⟩,⟨Z982,(R (R Z4995 u14 14) u100 100),Z982,Z982⟩,⟨(R u71 Z2016 71),(R (R Z5555 u93 93) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2837,(R Z6416 u31 31),Z2837,Z2837⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4135 u84 84) u93 93),(R Z7783 u31 31),(R Z268 u14 14)⟩,⟨Z1182,(R Z5118 u84 84),Z1182,Z1182⟩,⟨Z2233,(R Z5663 u100 100),Z2233,Z2233⟩,⟨(R u57 Z3033 57),Z6731,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z436,(R Z4411 u93 93),Z436,Z436⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5238,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R Z2396 u102 102),(R Z5798 u117 117),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3372,Z6955,Z3372,Z3372⟩⟩,⟨⟨Z705,Z4700,Z705,Z705⟩,⟨(R u38 Z1729 38),(R Z5448 u100 100),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R Z2634 u52 52),Z6052,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3613,(R (R Z7353 u28 28) u31 31),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3864,(R Z7694 u28 28),(R u65 Z34 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5023 u14 14),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u57 Z2089 57),(R Z5575 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2902 u40 40) u64 64),Z6492,(R (R Z2902 u40 40) u64 64),(R (R Z2902 u40 40) u64 64)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4199 u93 93),Z7820,(R u7 Z312 7)⟩,⟨Z1222,(R Z5149 u84 84),Z1222,Z1222⟩,⟨Z2253,(R Z5682 u100 100),Z2253,Z2253⟩,⟨(R Z3118 u122 122),(R Z6808 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4455 u117 117),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u62 Z1509 62),Z5268,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2450 u127 127),Z5821,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3425,(R (R Z6999 u28 28) u52 52),Z3425,Z3425⟩⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R (R Z4918 u14 14) u84 84),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨Z1789,Z5476,Z1789,Z1789⟩,⟨Z2660,Z6184,Z2660,Z2660⟩,⟨Z3663,(R (R (R Z7459 u31 31) u52 52) u80 80),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,(R (R Z7734 u28 28) u31 31),(R u65 Z67 65)⟩,⟨Z1103,(R (R Z5043 u14 14) u117 117),Z1103,Z1103⟩,⟨Z2149,Z5609,Z2149,Z2149⟩,⟨(R u57 Z2936 57),(R Z6560 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4247,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5169 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2289 u100 100),(R (R Z5703 u100 100) u117 117),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z6854 u31 31) u52 52),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u76 Z580 76),Z4558,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5290,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u104 Z2497 104),Z5850,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3500,(R Z7109 u31 31),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4954 u14 14) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1843 u40 40) u52 52),Z5501,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨Z2723,(R Z6256 u28 28),Z2723,Z2723⟩,⟨Z3727,(R (R Z7522 u28 28) u31 31),Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z160,(R Z4086 u14 14),(R Z7756 u28 28),Z160⟩,⟨(R u7 Z1132 7),(R (R Z5090 u84 84) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2194,Z5627,Z2194,Z2194⟩,⟨(R u121 Z2961 121),Z6644,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4374 u93 93) u100 100),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1369,Z5216,Z1369,Z1369⟩,⟨Z2345,(R Z5770 u117 117),Z2345,Z2345⟩,⟨Z3321,Z6887,Z3321,Z3321⟩⟩,⟨⟨(R Z620 u14 14),Z4632,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u65 Z1698 65),(R Z5424 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2585,Z5980,Z2585,Z2585⟩,⟨Z3531,(R Z7168 u52 52),Z3531,Z3531⟩⟩,⟨⟨Z926,(R (R (R Z4975 u14 14) u93 93) u117 117),Z926,Z926⟩,⟨(R (R u38 Z1945 38) u40 40),(R (R Z5525 u93 93) u100 100),(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u62 Z2790 62),(R Z6340 u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3776,(R Z7594 u28 28),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R (R Z7650 u28 28) u52 52),(R u65 Z21 65)⟩,⟨Z1023,(R (R Z4999 u14 14) u100 100),Z1023,Z1023⟩,⟨(R u71 Z2022 71),(R Z5560 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2848,Z6440,Z2848,Z2848⟩⟩,⟨⟨Z294,(R Z4154 u84 84),(R (R Z7794 u31 31) u52 52),Z294⟩,⟨Z1195,(R Z5124 u84 84),Z1195,Z1195⟩,⟨Z2237,(R Z5667 u100 100),Z2237,Z2237⟩,⟨(R u121 Z3048 121),(R Z6738 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z4421 u100 100),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u76 Z1430 76),Z5242,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2406,(R Z5803 u117 117),Z2406,Z2406⟩,⟨Z3378,(R Z6972 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z716 7),(R Z4713 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5452 u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2642,(R Z6068 u31 31),Z2642,Z2642⟩,⟨Z3617,Z7377,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,(R (R Z7703 u31 31) u52 52),(R u1 Z38 1)⟩,⟨Z1080,(R Z5029 u14 14),Z1080,Z1080⟩,⟨(R u121 Z2115 121),(R (R Z5582 u93 93) u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u104 Z2912 104),(R Z6500 u31 31),(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4206 u100 100),(R Z7828 u52 52),(R u7 Z317 7)⟩,⟨(R Z1229 u84 84),(R (R Z5153 u84 84) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2264 u12 12),(R Z5688 u100 100),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R Z3123 u122 122),(R Z6816 u52 52),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4475 u100 100),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5274,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2454,Z5826,Z2454,Z2454⟩,⟨Z3441,(R Z7008 u31 31),Z3441,Z3441⟩⟩,⟨⟨(R u1 Z814 1),(R Z4924 u14 14),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1808,Z5482,Z1808,Z1808⟩,⟨Z2664,(R Z6200 u31 31),Z2664,Z2664⟩,⟨Z3674,(R Z7471 u80 80),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4063 u14 14),(R (R (R Z7739 u28 28) u31 31) u52 52),(R u65 Z71 65)⟩,⟨Z1109,(R Z5049 u14 14),Z1109,Z1109⟩,⟨Z2161,(R Z5613 u117 117),Z2161,Z2161⟩,⟨(R u57 Z2941 57),(R Z6572 u31 31),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z334,(R Z4321 u100 100),Z334,Z334⟩,⟨(R u90 Z1322 90),(R Z5176 u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2310,Z5755,Z2310,Z2310⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z6861 u52 52),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z587 76),Z4582,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5296,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u57 Z2512 57),Z5860,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3506,(R Z7133 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z880,(R Z4959 u14 14),Z880,Z880⟩,⟨(R u38 Z1879 38),(R (R Z5509 u93 93) u100 100),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R Z2743 u61 61),Z6272,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3737,Z7549,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4099 u14 14),(R Z7765 u28 28),(R Z166 u12 12)⟩,⟨(R u7 Z1145 7),(R Z5099 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2208,Z5632,Z2208,Z2208⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6664,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4387 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1378,(R (R Z5223 u93 93) u100 100),Z1378,Z1378⟩,⟨(R u62 Z2351 62),Z5777,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3326,(R Z6891 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z647,Z4643,Z647,Z647⟩,⟨(R u65 Z1704 65),(R Z5431 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2596,(R Z5996 u31 31),Z2596,Z2596⟩,⟨Z3548,(R Z7217 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z942,(R Z4981 u14 14),Z942,Z942⟩,⟨(R (R u38 Z1950 38) u40 40),(R (R Z5529 u93 93) u100 100),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u126 Z2816 126),Z6356,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3783,(R (R Z7603 u31 31) u52 52),Z3783,Z3783⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3801,(R Z7616 u52 52),(R u1 Z6 1)⟩,⟨(R Z966 u84 84),(R Z4986 u14 14),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1995 7),(R Z5545 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2829,Z6392,Z2829,Z2829⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4112 u14 14),(R Z7773 u31 31),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5108 u84 84) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2222,(R Z5639 u117 117),Z2222,Z2222⟩,⟨(R u57 Z3020 57),(R Z6712 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4396 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1388,(R Z5229 u93 93),Z1388,Z1388⟩,⟨(R u62 (R u38 Z2365 38) 62),Z5786,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3339,Z6897,Z3339,Z3339⟩⟩,⟨⟨Z687,Z4667,Z687,Z687⟩,⟨(R u38 Z1717 38),Z5437,(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨(R Z2607 u122 122),(R Z6024 u52 52),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3579,(R (R Z7263 u31 31) u52 52),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3854,(R Z7665 u52 52),(R u65 Z27 65)⟩,⟨Z1044,(R Z5015 u14 14),Z1044,Z1044⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R Z5566 u93 93),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6460 u31 31),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4175 u84 84) u117 117),(R Z7801 u52 52),(R u7 Z302 7)⟩,⟨Z1203,(R (R Z5131 u84 84) u100 100),Z1203,Z1203⟩,⟨Z2242,(R Z5673 u100 100),Z2242,Z2242⟩,⟨(R (R Z3092 u52 52) u64 64),Z6747,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4431,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1464,(R Z5249 u100 100),Z1464,Z1464⟩,⟨(R u63 Z2415 63),(R Z5811 u117 117),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3388,(R Z6982 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4907 u14 14) u84 84) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1764 u100 100) u102 102),Z5468,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨Z2648,Z6108,Z2648,Z2648⟩,⟨Z3645,(R Z7416 u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,Z7714,(R u1 Z44 1)⟩,⟨Z1092,(R Z5034 u14 14),Z1092,Z1092⟩,⟨(R u121 Z2125 121),(R Z5591 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u104 Z2921 104),Z6524,(R u104 Z2921 104),(R u104 Z2921 104)⟩⟩,⟨⟨(R u71 Z322 71),Z4223,(R Z7851 u52 52),(R u71 Z322 71)⟩,⟨(R Z1234 u84 84),(R Z5160 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2274,(R (R Z5694 u100 100) u117 117),Z2274,Z2274⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z6839 u28 28) u31 31),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z4498 u100 100) u117 117),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1606,(R Z5281 u117 117),Z1606,Z1606⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z5833 u117 117),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3470,(R Z7036 u52 52),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z840 65),(R Z4931 u14 14),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1817,Z5489,Z1817,Z1817⟩,⟨Z2703,(R Z6228 u52 52),Z2703,Z2703⟩,⟨Z3708,Z7494,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4072 u14 14),(R (R Z7746 u28 28) u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1121,(R (R Z5061 u84 84) u100 100),Z1121,Z1121⟩,⟨Z2180,Z5619,Z2180,Z2180⟩,⟨(R u121 Z2954 121),(R Z6592 u31 31),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4339,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z5187 u84 84) u117 117),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R Z2321 u61 61),Z5762,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 Z3305 126),Z6870,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4614,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u1 Z1672 1),(R Z5308 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2541 121),Z5886,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3519,Z7148,Z3519,Z3519⟩⟩,⟨⟨(R u90 Z907 90),(R (R (R Z4967 u14 14) u93 93) u100 100),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5515 u93 93),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u62 Z2777 62),(R Z6300 u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3754,(R Z7579 u31 31),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3809,(R Z7633 u28 28),(R u1 Z14 1)⟩,⟨Z971,(R (R Z4992 u14 14) u100 100),Z971,Z971⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5552 u93 93),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u63 Z2833 63),Z6408,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4116 u14 14),(R Z7779 u31 31),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5113 u84 84) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2228,(R Z5647 u117 117),Z2228,Z2228⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6724,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4404 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1392,(R Z5233 u93 93),Z1392,Z1392⟩,⟨(R u126 Z2386 126),Z5794,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3353,Z6920,Z3353,Z3353⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4695 u117 117),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u38 Z1724 38),(R Z5445 u100 100),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R Z2612 u122 122),Z6040,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3594,(R Z7300 u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R Z7689 u28 28),(R u65 Z31 65)⟩,⟨(R Z1072 u117 117),(R Z5019 u14 14),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R Z5570 u93 93),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨Z2882,Z6480,Z2882,Z2882⟩⟩,⟨⟨(R u7 Z307 7),(R Z4183 u84 84),(R Z7813 u52 52),(R u7 Z307 7)⟩,⟨Z1210,(R (R Z5135 u84 84) u100 100),Z1210,Z1210⟩,⟨Z2247,(R Z5677 u100 100),Z2247,Z2247⟩,⟨Z3114,(R (R Z6791 u52 52) u80 80),Z3114,Z3114⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4447,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R Z1472 u61 61),(R (R Z5254 u100 100) u117 117),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2432,Z5818,Z2432,Z2432⟩,⟨Z3415,(R Z6994 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4913 u14 14) u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1773,Z5473,Z1773,Z1773⟩,⟨Z2656,Z6172,Z2656,Z2656⟩,⟨Z3652,(R (R (R Z7451 u28 28) u52 52) u80 80),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,Z7719,(R u65 Z64 65)⟩,⟨Z1100,(R Z5039 u14 14),Z1100,Z1100⟩,⟨Z2136,(R Z5595 u100 100),Z2136,Z2136⟩,⟨Z2926,(R (R Z6536 u28 28) u31 31),Z2926,Z2926⟩⟩,⟨⟨(R u71 Z327 71),Z4235,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1254 57),(R Z5166 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u76 Z2281 76),(R Z5699 u100 100),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3201 126),(R Z6845 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4507 u100 100),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z5287,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨Z2486,Z5845,Z2486,Z2486⟩,⟨Z3488,Z7099,Z3488,Z3488⟩⟩,⟨⟨(R u65 Z849 65),(R Z4935 u14 14),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1833,(R Z5495 u117 117),Z1833,Z1833⟩,⟨(R (R Z2716 u84 84) u100 100),Z6244,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3716,Z7515,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4082 u14 14),(R Z7751 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1127 u94 94),(R (R Z5069 u84 84) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2187 u122 122),Z5623,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z2958 121),Z6616,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4360,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5209,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2339,Z5766,Z2339,Z2339⟩,⟨Z3318,Z6884,Z3318,Z3318⟩⟩,⟨⟨Z599,Z4624,Z599,Z599⟩,⟨(R u65 Z1692 65),(R Z5421 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,Z5968,Z2560,Z2560⟩,⟨Z3525,Z7155,Z3525,Z3525⟩⟩,⟨⟨Z917,(R (R Z4972 u14 14) u93 93),Z917,Z917⟩,⟨(R u38 Z1934 38),(R (R Z5522 u93 93) u100 100),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u62 (R u38 Z2786 38) 62),(R (R Z6316 u31 31) u80 80),(R u62 (R u38 Z2786 38) 62),(R u62 (R u38 Z2786 38) 62)⟩,⟨Z3762,(R Z7590 u28 28),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3827,(R Z7641 u52 52),(R u1 Z18 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z4996 u14 14) u100 100),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2018 71),(R Z5556 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 Z2839 63),Z6424,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z284,(R (R Z4136 u84 84) u93 93),(R Z7784 u31 31),Z284⟩,⟨Z1184,(R Z5119 u84 84),Z1184,Z1184⟩,⟨Z2234,(R Z5664 u100 100),Z2234,Z2234⟩,⟨(R u57 Z3034 57),(R Z6733 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z440,(R Z4412 u93 93),Z440,Z440⟩,⟨(R u90 Z1424 90),Z5239,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2401,Z5799,Z2401,Z2401⟩,⟨Z3373,(R Z6957 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z707 7),Z4703,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1732,(R Z5449 u100 100),Z1732,Z1732⟩,⟨(R Z2635 u52 52),Z6056,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3614,(R Z7356 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z35,Z3866,(R (R Z7695 u28 28) u52 52),Z35⟩,⟨Z1076,(R Z5024 u14 14),Z1076,Z1076⟩,⟨(R u57 Z2095 57),(R (R Z5577 u93 93) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z2904 u40 40) u52 52) u64 64),(R Z6493 u28 28),(R (R (R Z2904 u40 40) u52 52) u64 64),(R (R (R Z2904 u40 40) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4200 u93 93),(R Z7821 u52 52),(R u7 Z314 7)⟩,⟨Z1223,(R Z5150 u84 84),Z1223,Z1223⟩,⟨Z2254,(R (R Z5683 u100 100) u117 117),Z2254,Z2254⟩,⟨(R Z3119 u122 122),(R Z6809 u31 31),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z493,Z4459,Z493,Z493⟩,⟨(R u62 Z1515 62),Z5270,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2451 u127 127),Z5823,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3427,(R Z7000 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z782 u14 14),(R (R Z4919 u14 14) u84 84),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1790,(R Z5477 u117 117),Z1790,Z1790⟩,⟨Z2661,Z6188,Z2661,Z2661⟩,⟨Z3668,(R Z7461 u80 80),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4051 u14 14) u84 84),(R (R Z7735 u28 28) u31 31),(R u65 Z68 65)⟩,⟨Z1105,(R Z5044 u14 14),Z1105,Z1105⟩,⟨Z2151,Z5610,Z2151,Z2151⟩,⟨(R u57 Z2937 57),(R (R Z6564 u28 28) u52 52),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4248,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),(R Z5170 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2295,(R Z5705 u100 100),Z2295,Z2295⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6856,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z581 76),Z4559,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1654 u94 94),Z5292,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2503 u80 80),Z5855,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3501,Z7120,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z856 65),(R Z4956 u14 14),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z5503 u117 117),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z2735,(R Z6260 u31 31),Z2735,Z2735⟩,⟨Z3729,(R (R Z7529 u28 28) u52 52),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4092 u14 14),(R (R Z7757 u28 28) u52 52),(R Z162 u12 12)⟩,⟨(R u7 Z1135 7),(R Z5094 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2196,(R Z5628 u117 117),Z2196,Z2196⟩,⟨(R u121 Z2962 121),(R Z6648 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z387,(R (R Z4375 u93 93) u100 100),Z387,Z387⟩,⟨Z1372,(R Z5218 u117 117),Z1372,Z1372⟩,⟨Z2346,Z5771,Z2346,Z2346⟩,⟨Z3322,Z6888,Z3322,Z3322⟩⟩,⟨⟨(R Z621 u14 14),(R Z4635 u117 117),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u65 Z1700 65),(R Z5425 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2586 u52 52),Z5984,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3534,(R Z7172 u52 52),Z3534,Z3534⟩⟩,⟨⟨Z938,(R (R Z4976 u14 14) u93 93),Z938,Z938⟩,⟨(R (R u38 Z1946 38) u40 40),(R (R Z5526 u93 93) u100 100),(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u62 (R u38 Z2792 38) 62),(R (R Z6344 u52 52) u80 80),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨Z3778,(R (R Z7595 u28 28) u52 52),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3832,(R Z7651 u28 28),(R u65 Z22 65)⟩,⟨Z1025,(R (R Z5000 u14 14) u100 100),Z1025,Z1025⟩,⟨(R u71 Z2023 71),(R Z5561 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2857,(R Z6444 u52 52),Z2857,Z2857⟩⟩,⟨⟨(R Z295 u102 102),(R Z4162 u84 84),(R Z7795 u31 31),(R Z295 u102 102)⟩,⟨Z1197,(R Z5125 u84 84),Z1197,Z1197⟩,⟨Z2238,(R (R Z5668 u100 100) u117 117),Z2238,Z2238⟩,⟨(R u121 Z3058 121),Z6741,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4422 u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5243 u117 117),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u63 Z2407 63),Z5805,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3382,(R Z6973 u31 31),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z720 7),(R Z4716 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5464,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2643,Z6080,Z2643,Z2643⟩,⟨Z3619,(R Z7397 u52 52),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,Z7705,(R u1 Z39 1)⟩,⟨Z1082,(R Z5030 u14 14),Z1082,Z1082⟩,⟨(R u121 Z2117 121),(R Z5584 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u104 Z2914 104),Z6501,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4207 u100 100),(R Z7830 u52 52),(R u71 Z318 71)⟩,⟨(R Z1230 u84 84),(R Z5154 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2267 u12 12),(R (R Z5689 u100 100) u117 117),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6822,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4480 u100 100),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5275,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2455,(R Z5828 u117 117),Z2455,Z2455⟩,⟨Z3443,Z7012,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4925 u14 14) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1813 u100 100),(R Z5484 u117 117),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2665,Z6204,Z2665,Z2665⟩,⟨Z3675,(R (R Z7484 u52 52) u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z87,(R Z4064 u14 14),(R (R Z7740 u28 28) u31 31),Z87⟩,⟨Z1112,(R (R Z5052 u14 14) u117 117),Z1112,Z1112⟩,⟨Z2162,Z5614,Z2162,Z2162⟩,⟨(R u57 Z2945 57),(R Z6576 u31 31),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4322 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u90 Z1328 90),(R Z5181 u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2316 u61 61),(R Z5757 u117 117),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u126 Z3301 126),Z6863,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u76 Z588 76),Z4583,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1659,(R Z5299 u117 117),Z1659,Z1659⟩,⟨(R u57 Z2515 57),(R Z5864 u117 117),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3510,(R (R Z7135 u28 28) u52 52),Z3510,Z3510⟩⟩,⟨⟨(R Z885 u26 26),(R Z4960 u14 14),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1897,(R Z5511 u93 93),Z1897,Z1897⟩,⟨(R Z2744 u61 61),Z6284,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3738,Z7551,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4103 u14 14),(R (R Z7766 u28 28) u52 52),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1148 7),(R Z5100 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2210,Z5633,Z2210,Z2210⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6668 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4391 u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1379,(R Z5225 u93 93),Z1379,Z1379⟩,⟨(R u62 Z2354 62),(R Z5779 u117 117),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3327,(R Z6892 u31 31),Z3327,Z3327⟩⟩,⟨⟨(R Z649 u93 93),Z4655,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1706,Z5433,Z1706,Z1706⟩,⟨Z2598,Z6004,Z2598,Z2598⟩,⟨Z3550,(R Z7238 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z943,(R Z4982 u14 14),Z943,Z943⟩,⟨Z1977,(R (R Z5530 u93 93) u100 100),Z1977,Z1977⟩,⟨Z2825,Z6360,Z2825,Z2825⟩,⟨Z3784,Z7608,Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3803,Z7617,(R u1 Z7 1)⟩,⟨(R Z967 u84 84),(R (R Z4987 u14 14) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1996 7),(R (R Z5547 u93 93) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 Z2830 63),(R Z6396 u52 52),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4113 u14 14),(R (R Z7774 u31 31) u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5110 u84 84) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2223,Z5640,Z2223,Z2223⟩,⟨(R u57 Z3021 57),Z6713,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4399 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1389,(R Z5230 u93 93),Z1389,Z1389⟩,⟨(R u126 Z2377 126),Z5790,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3341,Z6898,Z3341,Z3341⟩⟩,⟨⟨Z696,Z4675,Z696,Z696⟩,⟨(R u38 Z1718 38),(R Z5439 u117 117),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R Z2608 u122 122),Z6028,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3589,(R Z7270 u52 52),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3858,Z7667,(R u65 Z28 65)⟩,⟨Z1046,(R Z5016 u14 14),Z1046,Z1046⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R Z5567 u93 93),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R Z2876 u127 127),Z6464,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4176 u84 84) u117 117),Z7802,(R u7 Z304 7)⟩,⟨Z1205,(R (R Z5132 u84 84) u100 100),Z1205,Z1205⟩,⟨Z2243,(R Z5674 u100 100),Z2243,Z2243⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6754 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z479 76),Z4435,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5251 u100 100),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u63 Z2417 63),(R Z5812 u117 117),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3390,Z6988,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4908 u14 14) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,(R Z5469 u117 117),Z1765,Z1765⟩,⟨Z2649,(R Z6112 u80 80),Z2649,Z2649⟩,⟨Z3647,(R Z7436 u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,Z7715,(R u1 Z45 1)⟩,⟨Z1097,(R Z5036 u14 14),Z1097,Z1097⟩,⟨(R u121 Z2126 121),(R Z5592 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2922,(R Z6525 u52 52),Z2922,Z2922⟩⟩,⟨⟨(R u71 Z324 71),Z4224,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1235,(R Z5162 u84 84),Z1235,Z1235⟩,⟨(R u76 Z2275 76),(R Z5695 u100 100),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u126 Z3195 126),(R Z6840 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4500 u100 100) u117 117),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1620,Z5282,Z1620,Z1620⟩,⟨(R (R Z2480 u40 40) u64 64),Z5835,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3471,Z7045,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z843 65),(R Z4932 u14 14),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1820,(R Z5490 u117 117),Z1820,Z1820⟩,⟨(R Z2713 u100 100),Z6232,(R Z2713 u100 100),(R Z2713 u100 100)⟩,⟨Z3710,Z7508,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4074 u14 14) u100 100),(R Z7747 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1123 u94 94),(R Z5064 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2183 u122 122),Z5620,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z2955 121),(R (R Z6596 u31 31) u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4343,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5188 u84 84) u117 117),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2330,Z5763,Z2330,Z2330⟩,⟨(R u126 Z3306 126),Z6878,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z596 76),Z4615,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u1 Z1677 1),Z5310,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2542 121),(R Z5918 u31 31),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3521,Z7149,Z3521,Z3521⟩⟩,⟨⟨(R u90 Z908 90),(R (R Z4969 u14 14) u93 93),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1923 u117 117),(R (R Z5517 u93 93) u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z6304 u80 80),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3756,Z7581,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R Z7634 u31 31),(R u1 Z15 1)⟩,⟨Z973,(R (R Z4993 u14 14) u100 100),Z973,Z973⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5553 u93 93),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u63 Z2834 63),(R Z6409 u28 28),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4121 u84 84),(R (R Z7780 u31 31) u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5115 u84 84) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2230,(R Z5648 u117 117),Z2230,Z2230⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6725,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4407 u93 93) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1393,(R Z5235 u100 100),Z1393,Z1393⟩,⟨(R u126 Z2390 126),Z5796,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3355,(R Z6923 u31 31),Z3355,Z3355⟩⟩,⟨⟨(R Z703 u94 94),(R Z4696 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1726,(R Z5446 u100 100),Z1726,Z1726⟩,⟨Z2613,(R Z6044 u80 80),Z2613,Z2613⟩,⟨Z3595,(R Z7322 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3862,(R Z7690 u28 28),(R u65 Z32 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5021 u14 14),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2083,(R (R Z5573 u93 93) u117 117),Z2083,Z2083⟩,⟨(R (R (R Z2899 u40 40) u52 52) u64 64),Z6484,(R (R (R Z2899 u40 40) u52 52) u64 64),(R (R (R Z2899 u40 40) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4184 u84 84),(R Z7815 u52 52),(R u7 Z308 7)⟩,⟨Z1212,(R (R Z5136 u84 84) u100 100),Z1212,Z1212⟩,⟨Z2248,(R Z5678 u100 100),Z2248,Z2248⟩,⟨Z3115,(R Z6796 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u90 Z483 90),Z4451,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5255 u100 100),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2434,(R Z5819 u117 117),Z2434,Z2434⟩,⟨Z3422,(R Z6995 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z778,(R (R Z4915 u14 14) u84 84),Z778,Z778⟩,⟨Z1787,Z5474,Z1787,Z1787⟩,⟨Z2658,(R Z6176 u80 80),Z2658,Z2658⟩,⟨Z3654,(R (R Z7454 u31 31) u80 80),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,(R Z7732 u52 52),(R u65 Z65 65)⟩,⟨Z1101,(R Z5040 u14 14),Z1101,Z1101⟩,⟨Z2141,(R Z5596 u100 100),Z2141,Z2141⟩,⟨(R u57 Z2933 57),(R Z6544 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4236,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5167 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u76 Z2284 76),(R Z5700 u100 100),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3202 126),(R (R Z6846 u28 28) u52 52),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4508 u100 100),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1637,(R Z5288 u117 117),Z1637,Z1637⟩,⟨(R u104 Z2488 104),(R Z5847 u117 117),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3489,Z7100,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4952 u14 14) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1839 u40 40) u52 52),Z5496,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R (R Z2717 u84 84) u100 100),Z6248,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3722,Z7518,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4083 u14 14),(R (R Z7752 u28 28) u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1128 u94 94),(R Z5070 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2188 u122 122),Z5625,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 Z2959 121),Z6628,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4363,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5210 u100 100),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2342,Z5768,Z2342,Z2342⟩,⟨Z3319,Z6885,Z3319,Z3319⟩⟩,⟨⟨Z615,Z4630,Z615,Z615⟩,⟨(R u65 Z1694 65),(R Z5422 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2581 u52 52),(R Z5972 u80 80),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3527,(R Z7156 u52 52),Z3527,Z3527⟩⟩,⟨⟨Z919,(R (R Z4973 u14 14) u93 93),Z919,Z919⟩,⟨(R u38 Z1942 38),(R (R Z5523 u93 93) u100 100),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u62 Z2787 62),(R Z6324 u80 80),(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3763,(R Z7591 u28 28),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3828,(R (R Z7643 u28 28) u31 31),(R u65 Z19 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z4997 u14 14) u100 100),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u71 Z2019 71),(R Z5557 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u63 Z2840 63),Z6428,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z287,(R (R Z4142 u84 84) u100 100),(R (R Z7785 u31 31) u52 52),Z287⟩,⟨Z1187,(R Z5120 u84 84),Z1187,Z1187⟩,⟨Z2235,(R Z5665 u100 100),Z2235,Z2235⟩,⟨(R u121 Z3046 121),Z6735,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R (R Z461 u12 12) u14 14) u26 26),(R Z4415 u93 93),(R (R (R Z461 u12 12) u14 14) u26 26),(R (R (R Z461 u12 12) u14 14) u26 26)⟩,⟨(R u76 Z1426 76),Z5240,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2402,Z5800,Z2402,Z2402⟩,⟨Z3375,(R Z6961 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z710 7),Z4704,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1746,(R (R Z5450 u100 100) u117 117),Z1746,Z1746⟩,⟨(R Z2637 u52 52),Z6057,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3615,(R Z7364 u31 31),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R Z7696 u28 28),(R u1 Z36 1)⟩,⟨Z1077,(R Z5026 u14 14),Z1077,Z1077⟩,⟨Z2105,(R Z5579 u93 93),Z2105,Z2105⟩,⟨(R u104 Z2910 104),(R Z6496 u28 28),(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨(R u7 Z315 7),Z4201,Z7822,(R u7 Z315 7)⟩,⟨Z1224,(R Z5151 u84 84),Z1224,Z1224⟩,⟨Z2256,(R Z5685 u100 100),Z2256,Z2256⟩,⟨(R Z3120 u122 122),Z6810,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z514 u12 12),Z4463,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1585,Z5271,Z1585,Z1585⟩,⟨(R Z2452 u127 127),(R Z5824 u117 117),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3428,(R Z7002 u31 31),Z3428,Z3428⟩⟩,⟨⟨(R Z783 u12 12),(R Z4922 u14 14),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1791,Z5479,Z1791,Z1791⟩,⟨Z2662,Z6192,Z2662,Z2662⟩,⟨Z3671,(R (R Z7466 u52 52) u80 80),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4055 u14 14),(R (R Z7737 u28 28) u31 31),(R u65 Z69 65)⟩,⟨Z1106,(R Z5045 u14 14),Z1106,Z1106⟩,⟨Z2157,Z5611,Z2157,Z2157⟩,⟨(R u57 Z2939 57),(R Z6565 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4316 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),(R Z5173 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2302,Z5753,Z2302,Z2302⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z6859,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z582 76),Z4566,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5294 u117 117),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2507,(R Z5857 u117 117),Z2507,Z2507⟩,⟨Z3503,Z7121,Z3503,Z3503⟩⟩,⟨⟨Z864,(R Z4957 u14 14),Z864,Z864⟩,⟨Z1871,(R Z5504 u117 117),Z1871,Z1871⟩,⟨(R Z2740 u61 61),Z6264,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3733,Z7542,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4094 u14 14),(R Z7763 u28 28),(R Z163 u12 12)⟩,⟨(R u7 Z1139 7),(R Z5096 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2198,Z5629,Z2198,Z2198⟩,⟨(R u121 Z2963 121),Z6652,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4383 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1373,Z5219,Z1373,Z1373⟩,⟨Z2347,Z5772,Z2347,Z2347⟩,⟨Z3323,Z6889,Z3323,Z3323⟩⟩,⟨⟨Z632,(R Z4636 u117 117),Z632,Z632⟩,⟨(R u65 Z1701 65),(R (R Z5427 u93 93) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2589,Z5988,Z2589,Z2589⟩,⟨Z3545,(R Z7195 u80 80),Z3545,Z3545⟩⟩,⟨⟨Z940,(R (R Z4977 u14 14) u93 93),Z940,Z940⟩,⟨(R (R u38 Z1948 38) u40 40),(R (R Z5527 u93 93) u100 100),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u126 Z2809 126),(R Z6348 u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3780,(R Z7596 u28 28),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,(R Z7654 u31 31),(R u65 Z23 65)⟩,⟨Z1027,(R Z5012 u14 14),Z1027,Z1027⟩,⟨(R u104 Z2064 104),(R (R Z5562 u93 93) u117 117),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6448,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4171 u84 84),(R (R Z7796 u31 31) u52 52),(R Z296 u102 102)⟩,⟨Z1199,(R (R Z5128 u84 84) u100 100),Z1199,Z1199⟩,⟨Z2239,(R Z5669 u100 100),Z2239,Z2239⟩,⟨(R u121 Z3059 121),Z6744,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4423 u100 100),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u90 Z1433 90),Z5244,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2408,(R Z5807 u117 117),Z2408,Z2408⟩,⟨Z3384,Z6976,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z723 7),Z4723,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5465,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2645,Z6088,Z2645,Z2645⟩,⟨Z3620,(R Z7404 u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3876,Z7708,(R u1 Z40 1)⟩,⟨Z1084,(R Z5031 u14 14),Z1084,Z1084⟩,⟨(R u121 Z2119 121),(R Z5588 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u104 Z2916 104),Z6508,(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4208 u100 100),Z7831,(R u71 Z319 71)⟩,⟨(R Z1231 u84 84),(R Z5155 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2269,(R Z5690 u100 100),Z2269,Z2269⟩,⟨(R u62 Z3191 62),(R Z6829 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z519,(R Z4486 u100 100),Z519,Z519⟩,⟨(R (R Z1603 u93 93) u127 127),Z5277,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2458,Z5829,Z2458,Z2458⟩,⟨Z3445,(R Z7014 u52 52),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z821 1),(R Z4927 u14 14),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1814 u100 100),Z5485,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2693,Z6208,Z2693,Z2693⟩,⟨Z3677,(R (R Z7488 u52 52) u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4067 u14 14) u93 93),(R Z7741 u28 28),Z88⟩,⟨Z1114,(R Z5054 u14 14),Z1114,Z1114⟩,⟨Z2171,Z5615,Z2171,Z2171⟩,⟨(R u57 Z2946 57),(R Z6577 u31 31),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4323 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5183 u84 84) u117 117),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2318 u61 61),Z5758,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u126 Z3302 126),Z6866,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z592 76),Z4590,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u1 Z1663 1),Z5301,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2518 57),Z5866,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3512,(R Z7137 u31 31),Z3512,Z3512⟩⟩,⟨⟨(R u90 Z895 90),(R (R Z4962 u14 14) u117 117),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1919 u102 102),(R Z5512 u93 93),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2745 u61 61),(R Z6288 u52 52),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3739,Z7553,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4107 u14 14) u117 117),(R Z7767 u28 28),Z194⟩,⟨(R u71 Z1158 71),(R (R Z5102 u84 84) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2213,(R Z5634 u117 117),Z2213,Z2213⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6672,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4392 u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1384,(R Z5226 u93 93),Z1384,Z1384⟩,⟨(R u62 (R u38 Z2356 38) 62),Z5781,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3333,Z6893,Z3333,Z3333⟩⟩,⟨⟨(R Z650 u93 93),(R Z4659 u117 117),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1712,Z5434,Z1712,Z1712⟩,⟨Z2599,Z6008,Z2599,Z2599⟩,⟨Z3572,Z7241,Z3572,Z3572⟩⟩,⟨⟨Z958,(R Z4983 u14 14),Z958,Z958⟩,⟨(R u7 Z1990 7),(R Z5542 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2826,(R Z6364 u28 28),Z2826,Z2826⟩,⟨Z3786,Z7609,Z3786,Z3786⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38510 ok38510)
