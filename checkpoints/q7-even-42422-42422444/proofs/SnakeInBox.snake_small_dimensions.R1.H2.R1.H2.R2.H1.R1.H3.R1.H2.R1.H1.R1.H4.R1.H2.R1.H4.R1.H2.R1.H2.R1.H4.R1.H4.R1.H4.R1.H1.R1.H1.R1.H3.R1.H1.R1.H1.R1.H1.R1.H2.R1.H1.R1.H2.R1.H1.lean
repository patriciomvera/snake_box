import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s35152 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277083) (lf 57349) (lf 57349)) (node (lf 123705863954589) (lf 9150539918246993887276) (lf 123705863954589) (lf 123705863954589)) (node (lf 140200686117039) (lf 909828289194442764) (lf 140200686117039) (lf 140200686117039)) (lf 53332690001951)) (node (node (lf 9731907717) (lf 3342697) (lf 9731907717) (lf 9731907717)) (node (lf 12416508041) (lf 9150666030031676768320) (lf 12416508041) (lf 12416508041)) (node (lf 125908377247941) (lf 882790196339834906) (lf 125908377247941) (lf 125908377247941)) (lf 131407143526599)) (node (node (lf 2214731785) (lf 116559775957036) (lf 2214731785) (lf 2214731785)) (node (lf 16040468655) (lf 9150621005030519259220) (lf 16040468655) (lf 16040468655)) (node (lf 120410282221763) (lf 12348883024) (lf 120410282221763) (lf 120410282221763)) (lf 17114718439)) (node (node (lf 120407060603027) (lf 123159932829786) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819161239) (lf 7453151213295266594824) (lf 12819161239) (lf 12819161239)) (lf 1744981) (lf 136905708437688))) (node (node (node (lf 1204357) (lf 3162411) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 8265042163909842763828) (lf 11208532131) (lf 11208532131)) (node (lf 106115691421857) (lf 6493947549655459119124) (lf 106115691421857) (lf 106115691421857)) (lf 9371954918371161129118)) (node (node (lf 81000834017446539126980612) (lf 1138774) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102816082665643) (lf 9150539933640156676168) (lf 102816082665643) (lf 102816082665643)) (node (lf 113812943986883) (lf 972878685588357156) (lf 113812943986883) (lf 113812943986883)) (lf 66527500755017)) (node (node (lf 1812127763) (lf 131953475846196) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783085) (lf 1117019159478976598) (lf 106114751783085) (lf 106114751783085)) (node (lf 112713566560397) (lf 909834883848290372) (lf 112713566560397) (lf 112713566560397)) (lf 62129386946608)) (node (node (lf 17594132414484) (lf 136354877866086) (lf 17594132414484) (lf 17594132414484)) (node (lf 12953526453) (lf 855758702970912776) (lf 12953526453) (lf 12953526453)) (lf 52232775720983) (lf 140203773386943))) (node (node (node (lf 4630585349) (lf 3227973) (lf 4630585349) (lf 4630585349)) (node (lf 12148056227) (lf 9371981916323250487348) (lf 12148056227) (lf 12148056227)) (node (lf 13624713411) (lf 891813891221798932) (lf 13624713411) (lf 13624713411)) (lf 15101264032)) (node (node (lf 139271) (lf 900825483422728203) (lf 139271) (lf 139271)) (node (lf 24741830492172) (lf 8486511190180933402696) (lf 24741830492172) (lf 24741830492172)) (node (lf 44535120453641) (lf 792726999885283370) (lf 44535120453641) (lf 44535120453641)) (lf 15235375275)) (node (node (lf 10182981059645083369476) (lf 112163608428616) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3557187619) (lf 8855464099248444571744) (lf 3557187619) (lf 3557187619)) (node (lf 6375989319) (lf 999917870841004112) (lf 6375989319) (lf 6375989319)) (lf 2007251)) (node (node (lf 846763051944411276) (lf 7379562406379015110684) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 105015911211163) (lf 5534689831825006821388) (lf 105015911211163) (lf 105015911211163)) (lf 66526963769417) (lf 3211529))) (node (node (node (lf 13221798021) (lf 3260753) (lf 13221798021) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 9150611983537613340730) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926090784102505085681668) (lf 828755799991205910) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 57181383442468)) (node (node (lf 1695889) (lf 1117024658312331376) (lf 1695889) (lf 1695889)) (node (lf 8707709974640019669132) (lf 1144026463994560588) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119310502125705) (lf 999903583229689918) (lf 119310502125705) (lf 119310502125705)) (lf 1957999)) (node (node (lf 10256777031044682629126) (lf 139651667968076) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 103915996881045) (lf 9372063008604333998182) (lf 103915996881045) (lf 103915996881045)) (lf 101553901350691461298487312) (lf 8121147479)) (node (node (lf 14966595743) (lf 9371972895929856196636) (lf 14966595743) (lf 14966595743)) (node (lf 12684992669) (lf 8781316788803793485836) (lf 12684992669) (lf 12684992669)) (lf 51683154083866) (lf 3326223)))) (node (node (node (node (lf 548869) (lf 3211553) (lf 548869) (lf 548869)) (node (lf 123708011454621) (lf 1116987273641639980) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114325179) (lf 101164465848332) (lf 17114325179) (lf 17114325179)) (lf 105785658228184424664121374)) (node (node (lf 106507) (lf 3309935) (lf 106507) (lf 106507)) (node (lf 12416589961) (lf 8265060189303468556360) (lf 12416589961) (lf 12416589961)) (node (lf 8412670172896167502018) (lf 999883786651680794) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 135805189808295)) (node (node (lf 5436088337) (lf 126455380754476) (lf 5436088337) (lf 5436088337)) (node (lf 12819226791) (lf 1035947767908483158) (lf 12819226791) (lf 12819226791)) (node (lf 14698537163) (lf 1071975470918910040) (lf 14698537163) (lf 14698537163)) (lf 17114718383)) (node (node (lf 120409073901723) (lf 136354072559706) (lf 120409073901723) (lf 120409073901723)) (node (lf 855785096216887446) (lf 7453160220494521352200) (lf 855785096216887446) (lf 855785096216887446)) (lf 48384216547348) (lf 2007277))) (node (node (node (lf 1597575) (lf 3178801) (lf 1597575) (lf 1597575)) (node (lf 11476983971) (lf 9150485879449511854132) (lf 11476983971) (lf 11476983971)) (node (lf 106115557171377) (lf 693635711844433940) (lf 106115557171377) (lf 106115557171377)) (lf 53332690018385)) (node (node (lf 112710479126669) (lf 15301959780) (lf 112710479126669) (lf 112710479126669)) (node (lf 12550774955) (lf 1026930672914841672) (lf 12550774955) (lf 12550774955)) (node (lf 927851487757353094) (lf 828759099599880230) (lf 927851487757353094) (lf 927851487757353094)) (lf 66528037642313)) (node (node (lf 14161191059) (lf 116560715481146) (lf 14161191059) (lf 14161191059)) (node (lf 12953460909) (lf 1144050653250650198) (lf 12953460909) (lf 12953460909)) (node (lf 112713499443340) (lf 972885278631592004) (lf 112713499443340) (lf 112713499443340)) (lf 132507124990128)) (node (node (lf 88521223397525) (lf 139654620758136) (lf 88521223397525) (lf 88521223397525)) (node (lf 1531963) (lf 882780300735184904) (lf 1531963) (lf 1531963)) (lf 4353854988144777773078) (lf 140203706269886))) (node (node (node (lf 2483200005) (lf 3211591) (lf 2483200005) (lf 2483200005)) (node (lf 125906229436579) (lf 7822320309438543102010) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161600707) (lf 999900282278887444) (lf 14161600707) (lf 14161600707)) (lf 15504023779)) (node (node (lf 253963) (lf 1035937874786959432) (lf 253963) (lf 253963)) (node (lf 97318390292621) (lf 8486529204579442917448) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933703852101) (lf 999900283755282474) (lf 48933703852101) (lf 48933703852101)) (lf 129757540335786)) (node (node (lf 99516339626117) (lf 123158724870216) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170899) (lf 9371981940512506298464) (lf 12148170899) (lf 12148170899)) (node (lf 14966972619) (lf 999917871512141912) (lf 14966972619) (lf 14966972619)) (lf 2023603)) (node (node (lf 2214846487) (lf 8043681221830785957916) (lf 2214846487) (lf 2214846487)) (node (lf 855787295844155546) (lf 6124985642184786214924) (lf 855787295844155546) (lf 855787295844155546)) (lf 123709622493385) (lf 3326217))) (node (node (node (lf 319495) (lf 3211609) (lf 319495) (lf 319495)) (node (lf 1368227) (lf 8043681241621995257920) (lf 1368227) (lf 1368227)) (node (lf 112713432342723) (lf 972878684648833046) (lf 112713432342723) (lf 112713432342723)) (lf 130307497435301)) (node (node (lf 1302663) (lf 109961632350236) (lf 1302663) (lf 1302663)) (node (lf 3288719399) (lf 9371981929517390020684) (lf 3288719399) (lf 3288719399)) (node (lf 110514207752328) (lf 972885284000301124) (lf 110514207752328) (lf 110514207752328)) (lf 13503521126143398363182)) (node (node (lf 10671546515) (lf 125358553464916) (lf 10671546515) (lf 10671546515)) (node (lf 9002857884217955877012) (lf 134700510019610) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 5839167571) (lf 17114800375)) (node (node (lf 12819095703) (lf 9372062967922403770396) (lf 12819095703) (lf 12819095703)) (node (lf 69823350956091) (lf 7010456379322219577356) (lf 69823350956091) (lf 69823350956091)) (lf 122610245066907) (lf 3277077)))) (node (node (node (node (lf 286731) (lf 3178789) (lf 286731) (lf 286731)) (node (lf 1008911880453079196) (lf 9150593961442522431532) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9371810785588751483038) (lf 999876090070286348) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 123710025195679)) (node (node (lf 1155211) (lf 3219847) (lf 1155211) (lf 1155211)) (node (lf 101166211170440) (lf 9150503904843137646664) (lf 101166211170440) (lf 101166211170440)) (node (lf 8412670172895966150788) (lf 999900283084193824) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1108012517094375590)) (node (node (lf 11879456909) (lf 102266661453876) (lf 11879456909) (lf 11879456909)) (node (lf 35737416622125) (lf 1035951066443415638) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535388921925) (lf 882809987549134910) (lf 44535388921925) (lf 44535388921925)) (lf 1974385)) (node (node (lf 8043618172539944263818) (lf 131956428636256) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1107989974287171734) (lf 882806691161735176) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 119311307530389) (lf 2089087))) (node (node (node (lf 1335443) (lf 3326257) (lf 1335443) (lf 1335443)) (node (lf 15235113123) (lf 8265096207105371308084) (lf 15235113123) (lf 15235113123)) (node (lf 869299194305052832) (lf 7969714097152671875092) (lf 869299194305052832) (lf 869299194305052832)) (lf 53332622901328)) (node (node (lf 112711552835717) (lf 16107233392) (lf 112711552835717) (lf 112711552835717)) (node (lf 6862972516324592599178) (lf 1144024264971305032) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1035941177349128326) (lf 909828290939273254) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16040960227)) (node (node (lf 12013756563) (lf 136351925076026) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607917) (lf 9150593986731289870426) (lf 132504104607917) (lf 132504104607917)) (node (lf 1695823) (lf 999907975236288582) (lf 1695823) (lf 1695823)) (lf 974931)) (node (node (lf 103914386186381) (lf 8043555121041219354652) (lf 103914386186381) (lf 103914386186381)) (node (lf 34088820293658) (lf 891787499989942280) (lf 34088820293658) (lf 34088820293658)) (lf 48934106603593) (lf 3195139))) (node (node (node (lf 10000343173) (lf 3342663) (lf 10000343173) (lf 10000343173)) (node (lf 12148056197) (lf 8486403096093294919738) (lf 12148056197) (lf 12148056197)) (node (lf 8338874188302428700867) (lf 909808493958610964) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1892579)) (node (node (lf 385055) (lf 1144024265575612488) (lf 385055) (lf 385055)) (node (lf 97318390243469) (lf 8855473093253559795784) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933166948361) (lf 891813893100847152) (lf 48933166948361) (lf 48933166948361)) (lf 1941709)) (node (node (lf 810733704834072708) (lf 136352864600136) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12550824099) (lf 8855473108646722584676) (lf 12550824099) (lf 12550824099)) (lf 16040845519) (lf 1108019663920054450)) (node (node (lf 4228112411) (lf 8855337961075482624028) (lf 4228112411) (lf 4228112411)) (node (lf 12685107381) (lf 7010429357724455305228) (lf 12685107381) (lf 12685107381)) (lf 123159866671304) (lf 3260685))) (node (node (node (lf 1368199) (lf 3162463) (lf 1368199) (lf 1368199)) (node (lf 1892519) (lf 9150485886046581620800) (lf 1892519) (lf 1892519)) (node (lf 125907840311491) (lf 8191327228716233981974) (lf 125907840311491) (lf 125907840311491)) (lf 9003074083391570215076)) (node (node (lf 1695903) (lf 125354795368476) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 1026937269984608340) (lf 4228243499) (lf 4228243499)) (node (lf 1663051) (lf 972886383511928902) (lf 1663051) (lf 1663051)) (lf 16175194343)) (node (node (lf 85231410240267290920763402) (lf 139652204838996) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819308711) (lf 134703328591940) (lf 12819308711) (lf 12819308711)) (lf 6107586627) (lf 2089207)) (node (node (lf 53330676293663) (lf 7822320301741961707564) (lf 53330676293663) (lf 53330676293663)) (node (lf 11732696719070832476190) (lf 738667311682322444) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 122060489244826) (lf 3211543)))) (node (node (node (node (lf 548899) (lf 3227943) (lf 548899) (lf 548899)) (node (lf 1335331) (lf 7527172400960118521908) (lf 1335331) (lf 1335331)) (node (lf 4362584096) (lf 7305586274501646270484) (lf 4362584096) (lf 4362584096)) (lf 140202699612319)) (node (node (lf 1155085) (lf 13422911560) (lf 1155085) (lf 1155085)) (node (lf 90067113590792198824411146) (lf 8265096218100487585864) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 98530627489893313900199942) (lf 828753601907441700) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 66527500755045)) (node (node (lf 792721505079361672) (lf 12080300084) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 11216124826914795126800) (lf 1080989262411497558) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 43985633099844) (lf 8191327250706466537534) (lf 43985633099844) (lf 43985633099844)) (lf 62129454063665)) (node (node (lf 18143888236565) (lf 131956697071716) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622837) (lf 999900281473581064) (lf 16711622837) (lf 16711622837)) (lf 9002984002601856041108) (lf 69826907979838))) (node (node (node (lf 1089541) (lf 3309887) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 1035926877187522612) (lf 55528894341157) (lf 55528894341157)) (node (lf 4765294659) (lf 828755799856988180) (lf 4765294659) (lf 4765294659)) (lf 15101313240)) (node (node (lf 7527046280383705464964) (lf 17046757502) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 8855419050058031251528) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259987013) (lf 101166210678822) (lf 57729259987013) (lf 57729259987013)) (lf 15906463915)) (node (node (lf 29139004465171) (lf 123158187999296) (lf 29139004465171) (lf 29139004465171)) (node (lf 16174686353) (lf 9371981937213971415130) (lf 16174686353) (lf 16174686353)) (node (lf 7449747535) (lf 972886378143219782) (lf 7449747535) (lf 7449747535)) (lf 679987)) (node (node (lf 103914386137229) (lf 7379508363183486566428) (lf 103914386137229) (lf 103914386137229)) (node (lf 105016045559963) (lf 8191327221019652587528) (lf 105016045559963) (lf 105016045559963)) (lf 66526426882121) (lf 3318163))) (node (node (node (lf 11074117765) (lf 3342667) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565637) (lf 9150539925943575281722) (lf 125905692565637) (lf 125905692565637)) (node (lf 55530505183301) (lf 6493947550754970746902) (lf 55530505183301) (lf 55530505183301)) (lf 1859747)) (node (node (lf 1187979) (lf 139647037456470) (lf 1187979) (lf 1187979)) (node (lf 6936768500368374268044) (lf 9372062992111659581512) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874249) (lf 1071957878195994672) (lf 57729796874249) (lf 57729796874249)) (lf 16175177901)) (node (node (lf 7822230220957683957892) (lf 125358016593996) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557179412) (lf 9372026978707803340900) (lf 3557179412) (lf 3557179412)) (lf 62128917192781) (lf 2007221)) (node (node (lf 6375858207) (lf 8486457122796149047324) (lf 6375858207) (lf 6375858207)) (node (lf 12953559213) (lf 666609716033650700) (lf 12953559213) (lf 12953559213)) (lf 1117015867454554312) (lf 3211535))) (node (node (node (lf 9740205138888510980100) (lf 3318163) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416508069) (lf 981890277923536960) (lf 12416508069) (lf 12416508069)) (node (lf 112713432342661) (lf 828753601236353050) (lf 112713432342661) (lf 112713432342661)) (lf 61029942616103)) (node (node (lf 1140957193) (lf 139648446742556) (lf 1140957193) (lf 1140957193)) (node (lf 7449600047) (lf 9150566961834990714964) (lf 7449600047) (lf 7449600047)) (node (lf 12175202411205714526218) (lf 111063023091786) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 140203907735783)) (node (node (lf 87421711769747) (lf 15435874390) (lf 87421711769747) (lf 87421711769747)) (node (lf 16577405095) (lf 5460866824533992112136) (lf 16577405095) (lf 16577405095)) (lf 14295916691) (lf 8121139304)) (node (node (lf 87046201075363972919820304) (lf 8486403088396713525292) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 140200686117051) (lf 828759097855049740) (lf 140200686117051) (lf 140200686117051)) (lf 1826911) (lf 3326231))))) (node (node (node (node (node (lf 90117) (lf 3293467) (lf 90117) (lf 90117)) (node (lf 123708011454623) (lf 9371900847131911159852) (lf 123708011454623) (lf 123708011454623)) (node (lf 140200686117023) (lf 101164465651724) (lf 140200686117023) (lf 140200686117023)) (lf 69825498701855)) (node (node (lf 13490004101) (lf 3162479) (lf 13490004101) (lf 13490004101)) (node (lf 12416589989) (lf 7822338331533634011208) (lf 12416589989) (lf 12416589989)) (node (lf 117111747289221) (lf 909811794104107034) (lf 117111747289221) (lf 117111747289221)) (lf 127008828350631)) (node (node (lf 3288473609) (lf 11543429164) (lf 3288473609) (lf 3288473609)) (node (lf 11745452199) (lf 9150666041026793046100) (lf 11745452199) (lf 11745452199)) (node (lf 13758980291) (lf 130854232637520) (lf 13758980291) (lf 13758980291)) (lf 16040911055)) (node (node (lf 120409073885339) (lf 125358956118106) (lf 120409073885339) (lf 120409073885339)) (node (lf 16577454247) (lf 666607517010395144) (lf 16577454247) (lf 16577454247)) (lf 46734814781461) (lf 1121531563521802424))) (node (node (node (lf 1335429) (lf 3195179) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 8412616116499787612212) (lf 11476967587) (lf 11476967587)) (node (lf 106115691389105) (lf 828747003763834900) (lf 106115691389105) (lf 106115691389105)) (lf 1144037465621381278)) (node (node (lf 81000834017453136398098442) (lf 15033491552) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11745468587) (lf 9371900862525073948744) (lf 11745468587) (lf 11745468587)) (node (lf 127007083520195) (lf 999900283352629284) (lf 127007083520195) (lf 127007083520195)) (lf 66528037642341)) (node (node (lf 10134659219) (lf 136351522422836) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849709) (lf 1144040757645852758) (lf 132503030849709) (lf 132503030849709)) (node (lf 130305886871693) (lf 972885277557784644) (lf 130305886871693) (lf 130305886871693)) (lf 132507192107185)) (node (node (lf 17594132414476) (lf 139653412798566) (lf 17594132414476) (lf 17594132414476)) (node (lf 136902151184565) (lf 7305793433487435923464) (lf 136902151184565) (lf 136902151184565)) (lf 48934106488855) (lf 140204243271902))) (node (node (node (lf 1409392645) (lf 3260741) (lf 1409392645) (lf 1409392645)) (node (lf 15369281699) (lf 9150666023434607001652) (lf 15369281699) (lf 15369281699)) (node (lf 14161584323) (lf 909828289731313684) (lf 14161584323) (lf 14161584323)) (lf 1859683)) (node (node (lf 253969) (lf 918839882200645639) (lf 253969) (lf 253969)) (node (lf 26391299260428) (lf 8855446071655795523656) (lf 26391299260428) (lf 26391299260428)) (node (lf 57730333745223) (lf 891813892698193962) (lf 57730333745223) (lf 57730333745223)) (lf 130857723248842)) (node (node (lf 99516339626131) (lf 116561655005256) (lf 99516339626131) (lf 99516339626131)) (node (lf 1482931) (lf 9150612004428334268512) (lf 1482931) (lf 1482931)) (node (lf 7449731143) (lf 118754235842640) (lf 7449731143) (lf 7449731143)) (lf 2007219)) (node (node (lf 846764701413179532) (lf 7527172387765978988572) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 102816351084699) (lf 5682263784414951669772) (lf 102816351084699) (lf 102816351084699)) (lf 12691792317210438565960) (lf 3227913))) (node (node (node (lf 7231862348606289805445) (lf 3293521) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1324114368157466630) (lf 9372062984415078187066) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 97926681079912863791333380) (lf 828759098526138390) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 55531914428452)) (node (node (lf 1302667) (lf 1144050654123114616) (lf 1302667) (lf 1302667)) (node (lf 8707709976289488437388) (lf 9150593979034708475980) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119310502109321) (lf 104465953521726) (lf 119310502109321) (lf 119310502109321)) (lf 69826572574823)) (node (node (lf 1252047976952643590) (lf 14227783764) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 9002857885867424759972) (lf 9372063014101892137072) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 101553901350691461298454544) (lf 8523800679)) (node (node (lf 10671579287) (lf 9150620974244193681436) (lf 10671579287) (lf 10671579287)) (node (lf 7084401006900703232156) (lf 828744804203675660) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 50033282596890) (lf 3178773)))) (node (node (node (node (lf 155655) (lf 3244321) (lf 155655) (lf 155655)) (node (lf 123708011454609) (lf 1144008871808516140) (lf 123708011454609) (lf 123708011454609)) (node (lf 140200551866543) (lf 1071957875780075532) (lf 140200551866543) (lf 140200551866543)) (lf 105785658228184424395685918)) (node (node (lf 221195) (lf 3342703) (lf 221195) (lf 221195)) (node (lf 828759099600830600) (lf 8412634141893413404744) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7822338331541218279556) (lf 828753601639006240) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1108016365720846534)) (node (node (lf 5436219409) (lf 131952938975276) (lf 5436219409) (lf 5436219409)) (node (lf 16040452263) (lf 1080983764853276758) (lf 16040452263) (lf 16040452263)) (node (lf 14698504387) (lf 122058139566174) (lf 14698504387) (lf 14698504387)) (lf 140203773452495)) (node (node (lf 120409073868947) (lf 139652607492186) (lf 120409073868947) (lf 120409073868947)) (node (lf 1107989974287270054) (lf 675614716265152520) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 46734747664404) (lf 2007229))) (node (node (node (lf 1204363) (lf 3211569) (lf 1204363) (lf 1204363)) (node (lf 12013854883) (lf 7822338320538517733428) (lf 12013854883) (lf 12013854883)) (node (lf 106115557105825) (lf 8781343814799604269076) (lf 106115557105825) (lf 106115557105825)) (lf 53332690018337)) (node (node (lf 112711552868493) (lf 15436144742) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745452195) (lf 1035937872303800392) (lf 11745452195) (lf 11745452195)) (node (lf 8486430125394151096454) (lf 855785095410728998) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13282160193960349040712)) (node (node (lf 10403111059) (lf 12482953274) (lf 10403111059) (lf 10403111059)) (node (lf 11879686289) (lf 8412724223781565628506) (lf 11879686289) (lf 11879686289)) (node (lf 129756131049612) (lf 999906876395864132) (lf 129756131049612) (lf 129756131049612)) (lf 16175186096)) (node (node (lf 88521223397517) (lf 7527046286976412385308) (lf 88521223397517) (lf 88521223397517)) (node (lf 34638576115739) (lf 891787498379329544) (lf 34638576115739) (lf 34638576115739)) (lf 4353854987594686316566) (lf 1148553160883421374))) (node (node (node (lf 4630683653) (lf 3227975) (lf 4630683653) (lf 4630683653)) (node (lf 12148121765) (lf 900822185827434554) (lf 12148121765) (lf 12148121765)) (node (lf 15235342531) (lf 101165002719252) (lf 15235342531) (lf 15235342531)) (lf 1876195)) (node (node (lf 385035) (lf 1080973871060746312) (lf 385035) (lf 385035)) (node (lf 103915460059301) (lf 8855464086054305038408) (lf 103915460059301) (lf 103915460059301)) (node (lf 57729796874309) (lf 101166479114282) (lf 57729796874309) (lf 57729796874309)) (lf 130857051963562)) (node (node (lf 117108525670533) (lf 125357748158536) (lf 117108525670533) (lf 117108525670533)) (node (lf 1532083) (lf 9150666047623862812768) (lf 1532083) (lf 1532083)) (node (lf 16040714443) (lf 8781650096957661364312) (lf 16040714443) (lf 16040714443)) (lf 1859795)) (node (node (lf 4228128799) (lf 8265042150715703230492) (lf 4228128799) (lf 4228128799)) (node (lf 846779546229620890) (lf 6272559594774731063308) (lf 846779546229620890) (lf 846779546229620890)) (lf 136904298930389) (lf 3178765))) (node (node (node (lf 581639) (lf 3227993) (lf 581639) (lf 581639)) (node (lf 15503515811) (lf 8265042170506912530496) (lf 15503515811) (lf 15503515811)) (node (lf 117111478853827) (lf 999900282413105174) (lf 117111478853827) (lf 117111478853827)) (lf 1099008066820260036)) (node (node (lf 1433735) (lf 116558702215196) (lf 1433735) (lf 1433735)) (node (lf 4228259887) (lf 9150666036628746534988) (lf 4228259887) (lf 4228259887)) (node (lf 972888033719779464) (lf 999906881764573252) (lf 972888033719779464) (lf 972888033719779464)) (lf 13503584177088541343790)) (node (node (lf 86871553228934) (lf 126458065109076) (lf 86871553228934) (lf 86871553228934)) (node (lf 9002857885867424645268) (lf 134702523793446) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 6107603027) (lf 16712130791)) (node (node (lf 14966579351) (lf 9150422824656682041388) (lf 14966579351) (lf 14966579351)) (node (lf 69823350956063) (lf 7453178237092054122508) (lf 69823350956063) (lf 69823350956063)) (lf 122610245001371) (lf 3293461)))) (node (node (node (node (lf 548875) (lf 3195173) (lf 548875) (lf 548875)) (node (lf 8265006124671624773776) (lf 9150620983040286703660) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1581121) (lf 5682272796012252938260) (lf 1581121) (lf 1581121)) (lf 140202833862863)) (node (node (lf 1269899) (lf 12483387450) (lf 1269899) (lf 1269899)) (node (lf 101166882275464) (lf 9371864833728054919240) (lf 101166882275464) (lf 101166882275464)) (node (lf 8412670172896167501956) (lf 101165808025632) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1108016365720617126)) (node (node (lf 10805715081) (lf 109963242962996) (lf 10805715081) (lf 10805715081)) (node (lf 62126769446959) (lf 1080987063388209238) (lf 62126769446959) (lf 62126769446959)) (node (lf 44535388921869) (lf 891817185193279550) (lf 44535388921869) (lf 44535388921869)) (lf 62129856913489)) (node (node (lf 8043618171440365453450) (lf 136354475212896) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1107989973884518550) (lf 891813890416492552) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 119311307415701) (lf 69826438225983))) (node (node (node (lf 1597587) (lf 3162431) (lf 1597587) (lf 1597587)) (node (lf 8338730055520019054755) (lf 9150539922645040398388) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 869299194036617376) (lf 828752501322055700) (lf 869299194036617376) (lf 869299194036617376)) (lf 53332622901280)) (node (node (lf 112711552966797) (lf 16107266160) (lf 112711552966797) (lf 112711552966797)) (node (lf 1417261) (lf 8265123239698251857992) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 101166210482214) (lf 1646665) (lf 1646665)) (lf 16040960203)) (node (node (lf 14161240211) (lf 109964048269376) (lf 14161240211) (lf 14161240211)) (node (lf 132503030833297) (lf 9150612001129799385178) (lf 132503030833297) (lf 132503030833297)) (node (lf 5436465227) (lf 108858631127110) (lf 5436465227) (lf 5436465227)) (lf 974899)) (node (node (lf 88521223348365) (lf 8412490002516081475612) (lf 88521223348365) (lf 88521223348365)) (node (lf 34088820228122) (lf 972852292208951304) (lf 34088820228122) (lf 34088820228122)) (lf 66526426882133) (lf 3227907))) (node (node (node (lf 11074084997) (lf 3162443) (lf 11074084997) (lf 11074084997)) (node (lf 15369412773) (lf 8855337977568157040698) (lf 15369412773) (lf 15369412773)) (node (lf 1613893) (lf 8191327227616722354196) (lf 1613893) (lf 1613893)) (lf 15504007363)) (node (node (lf 647199) (lf 125353386082390) (lf 647199) (lf 647199)) (node (lf 103915728511117) (lf 9150620998433449492552) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729259970569) (lf 101166881570864) (lf 57729259970569) (lf 57729259970569)) (lf 1941677)) (node (node (lf 954848892909928580) (lf 139651399532616) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550824083) (lf 9150621013826612281444) (lf 12550824083) (lf 12550824083)) (lf 62128917192783) (lf 2040053)) (node (node (lf 6375596059) (lf 9150485866255372320796) (lf 6375596059) (lf 6375596059)) (node (lf 12685107373) (lf 7231790286609372577804) (lf 12685107373) (lf 12685107373)) (lf 136354476007636) (lf 3293453))) (node (node (node (lf 1630343) (lf 3211615) (lf 1630343) (lf 1630343)) (node (lf 15503515811) (lf 9371846814931498893376) (lf 15503515811) (lf 15503515811)) (node (lf 125908377182403) (lf 6125039693076896153626) (lf 125908377182403) (lf 125908377182403)) (lf 1099008066820014244)) (node (node (lf 1695919) (lf 126454307012636) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 1080980466318360660) (lf 7449468971) (lf 7449468971)) (node (lf 50033081294923) (lf 999907981276201030) (lf 50033081294923) (lf 50033081294923)) (lf 17114734831)) (node (node (lf 85232590831888008332066826) (lf 14630469718) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819308695) (lf 134703731245130) (lf 12819308695) (lf 12819308695)) (lf 6107586579) (lf 2023655)) (node (node (lf 53330676293661) (lf 900814489246040108) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575611) (lf 828753600296828940) (lf 12953575611) (lf 12953575611)) (lf 122060489179290) (lf 3227927)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260711) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 7822320306140008218676) (lf 2617548835) (lf 2617548835)) (node (lf 4362469408) (lf 675621313334919188) (lf 4362469408) (lf 4362469408)) (lf 1144037465621479630)) (node (node (lf 42334217805837) (lf 14228185172) (lf 42334217805837) (lf 42334217805837)) (node (lf 10994466657705893576714) (lf 8412670170690432434248) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 98531217785703672605851654) (lf 828755800930730020) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 57731273498697)) (node (node (lf 1204243) (lf 123157382692916) (lf 1204243) (lf 1204243)) (node (lf 91882494649641645491191824) (lf 1117018059967332438) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 43985633099788) (lf 891820483728162884) (lf 43985633099788) (lf 43985633099788)) (lf 62129789796432)) (node (node (lf 18143888236557) (lf 136354743648356) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581241) (lf 101164197412872) (lf 1581241) (lf 1581241)) (lf 1098995421161226388) (lf 140204310388959))) (node (node (node (lf 872488965) (lf 3350935) (lf 872488965) (lf 872488965)) (node (lf 55528894275589) (lf 1144013269855027252) (lf 55528894275589) (lf 55528894275589)) (node (lf 5033730115) (lf 828759098391920660) (lf 5033730115) (lf 5033730115)) (lf 123709958062240)) (node (node (lf 7527046286980976582794) (lf 900818890580885556) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055082509) (lf 9150566955237920948296) (lf 26941055082509) (lf 26941055082509)) (node (lf 40136939708425) (lf 1071957877524906022) (lf 40136939708425) (lf 40136939708425)) (lf 16040878283)) (node (node (lf 46732801187861) (lf 125357211287616) (lf 46732801187861) (lf 46732801187861)) (node (lf 8855301943827497320592) (lf 9372026973210245202010) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5302214727) (lf 999907975907491910) (lf 5302214727) (lf 5302214727)) (lf 64877763379250)) (node (node (lf 720662262378037388) (lf 7527082315773431414812) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 103916399583387) (lf 972852293282758664) (lf 103916399583387) (lf 103916399583387)) (lf 53332287332425) (lf 3326211))) (node (node (node (lf 13221601413) (lf 3178833) (lf 13221601413) (lf 13221601413)) (node (lf 125906229436549) (lf 1080966172667199546) (lf 125906229436549) (lf 125906229436549)) (node (lf 55531042054213) (lf 828747003898052630) (lf 55531042054213) (lf 55531042054213)) (lf 1876069)) (node (node (lf 1187975) (lf 139646433148939) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488486564) (lf 954875276960628812) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57730333745161) (lf 8781541988576371720240) (lf 57730333745161) (lf 57730333745161)) (lf 15906676941)) (node (node (lf 954862087519248516) (lf 126457528238156) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 29140413874196) (lf 9372063007504822370404) (lf 29140413874196) (lf 29140413874196)) (lf 62128917192777) (lf 2023543)) (node (node (lf 10805829787) (lf 8855392004271011168284) (lf 10805829787) (lf 10805829787)) (node (lf 12953559197) (lf 7969660049559096819724) (lf 12953559197) (lf 12953559197)) (lf 1794139) (lf 3244303))) (node (node (node (lf 9740205138888510980100) (lf 3342687) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11208532105) (lf 9150611986836148224064) (lf 11208532105) (lf 11208532105)) (node (lf 125908377215173) (lf 972878684917268506) (lf 125908377215173) (lf 125908377215173)) (lf 57731273252903)) (node (node (lf 2214731789) (lf 98967589650476) (lf 2214731789) (lf 2214731789)) (node (lf 11879702699) (lf 8855446078252865290324) (lf 11879702699) (lf 11879702699)) (node (lf 12175256455500754599946) (lf 972888582535184458) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 132507192058031)) (node (node (lf 102815008792731) (lf 16107044950) (lf 102815008792731) (lf 102815008792731)) (node (lf 16577405079) (lf 5682263782215928414216) (lf 16577405079) (lf 16577405079)) (lf 14698569923) (lf 8121139288)) (node (node (lf 10625756967207516225552) (lf 9150485875051465343020) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12953575599) (lf 792710507210866700) (lf 12953575599) (lf 12953575599)) (lf 53332690034775) (lf 3162395))))) (node (node (node (node (node (lf 155653) (lf 3326235) (lf 155653) (lf 155653)) (node (lf 106113677893777) (lf 1008900880974135340) (lf 106113677893777) (lf 106113677893777)) (node (lf 12819325103) (lf 972878683977744396) (lf 12819325103) (lf 12819325103)) (lf 69825364451415)) (node (node (lf 13490069641) (lf 3244399) (lf 13490069641) (lf 13490069641)) (node (lf 11879620745) (lf 918844280918343752) (lf 11879620745) (lf 11879620745)) (node (lf 125907840311429) (lf 84669375315994) (lf 125907840311429) (lf 125907840311429)) (lf 135805726941383)) (node (node (lf 5435957257) (lf 123156845821996) (lf 5435957257) (lf 5435957257)) (node (lf 12819226795) (lf 9372062998708729348180) (lf 12819226795) (lf 12819226795)) (node (lf 14698520779) (lf 999917876880851032) (lf 14698520779) (lf 14698520779)) (lf 16040911023)) (node (node (lf 102815008776339) (lf 126458467762266) (lf 102815008776339) (lf 102815008776339)) (node (lf 16577454231) (lf 666607518621007880) (lf 16577454231) (lf 16577454231)) (lf 48933972254741) (lf 1121531563521802424))) (node (node (node (lf 1597573) (lf 3244331) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 8486403092794760036404) (lf 12013838499) (lf 12013838499)) (node (lf 106115691389089) (lf 7010456383720266088468) (lf 106115691389089) (lf 106115691389089)) (lf 1144036915530023070)) (node (node (lf 112709673787525) (lf 15033524320) (lf 112709673787525) (lf 112709673787525)) (node (lf 102815948431523) (lf 981894675970048072) (lf 102815948431523) (lf 102815948431523)) (node (lf 127007486189767) (lf 101166076461092) (lf 127007486189767) (lf 127007486189767)) (lf 62129454227529)) (node (node (lf 10403094675) (lf 139650057355316) (lf 10403094675) (lf 10403094675)) (node (lf 12953460911) (lf 1117024657037197398) (lf 12953460911) (lf 12953460911)) (node (lf 130305886822541) (lf 107759119499332) (lf 130305886822541) (lf 130305886822541)) (lf 16175186156)) (node (node (lf 15944663597068) (lf 136355548954736) (lf 15944663597068) (lf 15944663597068)) (node (lf 16711622837) (lf 882780299124572168) (lf 16711622837) (lf 16711622837)) (lf 47834326425623) (lf 140204243271870))) (node (node (node (lf 2483134469) (lf 3342661) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499043) (lf 9372062981116543303732) (lf 99517413499043) (lf 99517413499043)) (node (lf 15235326147) (lf 101165002522644) (lf 15235326147) (lf 15235326147)) (lf 6913040483)) (node (node (lf 385041) (lf 954873081494143048) (lf 385041) (lf 385041)) (node (lf 97318390292645) (lf 9150593976835685220424) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933166964745) (lf 101166478917674) (lf 48933166964745) (lf 48933166964745)) (lf 130857723248810)) (node (node (lf 117108525670547) (lf 13422477384) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550840499) (lf 9371972933313251541088) (lf 12550840499) (lf 12550840499)) (node (lf 7449862223) (lf 122052770775120) (lf 7449862223) (lf 7449862223)) (lf 2023651)) (node (node (lf 1302559) (lf 7822320292945868685340) (lf 1302559) (lf 1302559)) (node (lf 855787295844221098) (lf 5903624713299868942348) (lf 855787295844221098) (lf 855787295844221098)) (lf 12691900407449987498056) (lf 3260681))) (node (node (node (lf 73735) (lf 3342673) (lf 73735) (lf 73735)) (node (lf 1324114368627269638) (lf 7527172407557188288576) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 97926681115941660810297348) (lf 891813891356016662) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 57181383196708)) (node (node (lf 1433739) (lf 94568469331996) (lf 1433739) (lf 1433739)) (node (lf 1433647) (lf 9150611993433217990732) (lf 1433647) (lf 1433647)) (node (lf 118760746303684) (lf 909834889216999492) (lf 118760746303684) (lf 118760746303684)) (lf 62129856897071)) (node (node (lf 1252047977422446598) (lf 119860995244116) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 9002857885867424759956) (lf 1103463281961631756) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 101553901350691461164236816) (lf 8523800663)) (node (node (lf 12819095707) (lf 9371981903129110954012) (lf 12819095707) (lf 12819095707)) (node (lf 1564735) (lf 6051225687487578062860) (lf 1564735) (lf 1564735)) (lf 423388398255423514) (lf 3195157)))) (node (node (node (node (lf 548871) (lf 3277089) (lf 548871) (lf 548871)) (node (lf 864779649745649808) (lf 9150566939844758159404) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 17114325167) (lf 8191327223218675843084) (lf 17114325167) (lf 17114325167)) (lf 123710025195727)) (node (node (lf 352267) (lf 3252619) (lf 352267) (lf 352267)) (node (lf 101166882275492) (lf 8486421118188385828936) (lf 101166882275492) (lf 101166882275492)) (node (lf 8412634141899923931268) (lf 747685504442744864) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1108016365720846502)) (node (node (lf 9731940489) (lf 136350985551916) (lf 9731940489) (lf 9731940489)) (node (lf 16040583343) (lf 1117012562409111638) (lf 16040583343) (lf 16040583343)) (node (lf 8043708269824413548682) (lf 1071978769453793374) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 140203773452463)) (node (node (lf 6862900449933387776138) (lf 125359358771296) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1107989974287270038) (lf 7231862342004387381256) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 48384216432660) (lf 1941693))) (node (node (node (lf 1335435) (lf 3244337) (lf 1335435) (lf 1335435)) (node (lf 15235080355) (lf 918833285802065972) (lf 15235080355) (lf 15235080355)) (node (lf 869299194305118384) (lf 828750302298767380) (lf 869299194305118384) (lf 869299194305118384)) (lf 53332689952801)) (node (node (lf 95118293049477) (lf 15435874315) (lf 95118293049477) (lf 95118293049477)) (node (lf 12550791339) (lf 1080973869248593992) (lf 12550791339) (lf 12550791339)) (node (lf 1035937878814244998) (lf 882806693175001126) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 13282196226605860044872)) (node (node (lf 12013723795) (lf 125356808634426) (lf 12013723795) (lf 12013723795)) (node (lf 16174686381) (lf 8486511200076538052698) (lf 16174686381) (lf 16174686381)) (node (lf 1062962225558880396) (lf 1071964470836527172) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16175169712)) (node (node (lf 86322065875085) (lf 7822194192156302082076) (lf 86322065875085) (lf 86322065875085)) (node (lf 34638576050203) (lf 7969885227341442498568) (lf 34638576050203) (lf 34638576050203)) (lf 1777753) (lf 3162371))) (node (node (node (lf 4630814725) (lf 3260743) (lf 4630814725) (lf 4630814725)) (node (lf 11611185285) (lf 8043681238323460374586) (lf 11611185285) (lf 11611185285)) (node (lf 14161633475) (lf 1071957876316946452) (lf 14161633475) (lf 14161633475)) (lf 15369789635)) (node (node (lf 647179) (lf 1117002667811340360) (lf 647179) (lf 647179)) (node (lf 95119232770189) (lf 9150611991234194735176) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535120437257) (lf 1071957877793341482) (lf 44535120437257) (lf 44535120437257)) (lf 1974509)) (node (node (lf 117110136348821) (lf 126457259802696) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466531) (lf 9372026976508780085344) (lf 1466531) (lf 1466531)) (node (lf 14966972615) (lf 1071975465952804952) (lf 14966972615) (lf 14966972615)) (lf 1859763)) (node (node (lf 6375612447) (lf 8412616103305648078876) (lf 6375612447) (lf 6375612447)) (node (lf 855786745484361882) (lf 6493920523659648335884) (lf 855786745484361882) (lf 855786745484361882)) (lf 136903762026697) (lf 3195149))) (node (node (node (lf 1122439) (lf 3277145) (lf 1122439) (lf 1122439)) (node (lf 1433767) (lf 8412616123096857378880) (lf 1433767) (lf 1433767)) (node (lf 125907571876035) (lf 101165136936982) (lf 125907571876035) (lf 125907571876035)) (lf 1099008066820260004)) (node (node (lf 1695879) (lf 10469687324) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 981901273039814740) (lf 7449485359) (lf 7449485359)) (node (lf 118760746303624) (lf 107764488405060) (lf 118760746303624) (lf 118760746303624)) (lf 110621361578709332299202606)) (node (node (lf 1269787) (lf 131955623329876) (lf 1269787) (lf 1269787)) (node (lf 12819308723) (lf 134704671424600) (lf 12819308723) (lf 12819308723)) (lf 6107619411) (lf 2040055)) (node (node (lf 14966841503) (lf 9150449846254446313516) (lf 14966841503) (lf 14966841503)) (node (lf 11732417495893935505438) (lf 828750301761896460) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 120410684874907) (lf 3326229)))) (node (node (node (node (lf 286739) (lf 3162407) (lf 286739) (lf 286739)) (node (lf 1008911880453079184) (lf 9150666019036560490540) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 35738356162593) (lf 6124994653782087483412) (lf 35738356162593) (lf 35738356162593)) (lf 140202833862815)) (node (node (lf 1400971) (lf 13422878792) (lf 1400971) (lf 1400971)) (node (lf 101166882259080) (lf 954873077937373256) (lf 101166882259080) (lf 101166882259080)) (node (lf 1630279) (lf 8191327234213792120864) (lf 1630279) (lf 1630279)) (lf 9076870067985174806694)) (node (node (lf 11879456905) (lf 112162266251316) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446957) (lf 1117015860944044118) (lf 62126769446957) (lf 62126769446957)) (node (lf 42336231399437) (lf 891817186803892286) (lf 42336231399437) (lf 42336231399437)) (lf 62129856913457)) (node (node (lf 8043618172539877081226) (lf 139653010145376) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953526453) (lf 101164197216264) (lf 12953526453) (lf 12953526453)) (lf 1098997070630109380) (lf 69826908110942))) (node (node (node (lf 1597603) (lf 3244351) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 9371900851529957670964) (lf 1351717) (lf 1351717)) (node (lf 869298094524989600) (lf 828753600833699860) (lf 869298094524989600) (lf 869298094524989600)) (lf 53332220182560)) (node (node (lf 6346382602072256233604) (lf 16644104312) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055131685) (lf 8412697192288196706376) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120453701) (lf 972878685722574886) (lf 44535120453701) (lf 44535120453701)) (lf 16040960171)) (node (node (lf 7748434236364146507923) (lf 116561118134336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460881) (lf 9371972930014716657754) (lf 12953460881) (lf 12953460881)) (node (lf 5436465223) (lf 1071965570347958342) (lf 5436465223) (lf 5436465223)) (lf 811091)) (node (node (lf 103914654638229) (lf 9150359765465805717532) (lf 103914654638229) (lf 103914654638229)) (node (lf 32438948806682) (lf 999873890375827464) (lf 32438948806682) (lf 32438948806682)) (lf 53332287348809) (lf 3252619))) (node (node (node (lf 13221568645) (lf 3195211) (lf 13221568645) (lf 13221568645)) (node (lf 15369281669) (lf 9150485882748046737466) (lf 15369281669) (lf 15369281669)) (node (lf 55530505150531) (lf 6125012669280108625942) (lf 55530505150531) (lf 55530505150531)) (lf 15504007331)) (node (node (lf 647215) (lf 126452897726550) (lf 647215) (lf 647215)) (node (lf 103915460010125) (lf 9150666034429723279432) (lf 103915460010125) (lf 103915460010125)) (node (lf 57730333810761) (lf 972878686393663536) (lf 57730333810761) (lf 57730333810761)) (lf 16175177957)) (node (node (lf 954862087519248530) (lf 13690912844) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1482805) (lf 9371981942711529554020) (lf 1482805) (lf 1482805)) (lf 53331750395977) (lf 2007269)) (node (node (lf 4228112407) (lf 7822338307344378200092) (lf 4228112407) (lf 4228112407)) (node (lf 12685107357) (lf 7305577262904345001996) (lf 12685107357) (lf 12685107357)) (lf 136354006204616) (lf 3326221))) (node (node (node (lf 1122313) (lf 3244383) (lf 1122313) (lf 1122313)) (node (lf 15503581351) (lf 9150503900445091135552) (lf 15503581351) (lf 15503581351)) (node (lf 117111747322053) (lf 828750302701420570) (lf 117111747322053) (lf 117111747322053)) (lf 1892455)) (node (node (lf 7600842271574581133446) (lf 131951865233436) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243495) (lf 1117009263874195540) (lf 4228243495) (lf 4228243495)) (node (lf 50032947060803) (lf 108864000032838) (lf 50032947060803) (lf 50032947060803)) (lf 16175194319)) (node (node (lf 85232590957989897477251082) (lf 15033172054) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16577454265) (lf 16442523728) (lf 16577454265) (lf 16577454265)) (lf 14698586323) (lf 2039929)) (node (node (lf 10625612834976808796176) (lf 8043681230626878980140) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691405487) (lf 828755799320117260) (lf 106115691405487) (lf 106115691405487)) (lf 120410617757850) (lf 3277079)))) (node (node (node (node (lf 1106053) (lf 3309863) (lf 1106053) (lf 1106053)) (node (lf 2885984291) (lf 900818887292551220) (lf 2885984291) (lf 2885984291)) (node (lf 106115691421881) (lf 8781325800401094754324) (lf 106115691421881) (lf 106115691421881)) (lf 1008928926708908190)) (node (node (lf 80999653353768227677749252) (lf 14228217940) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10994520702001000833034) (lf 8486457146985404858440) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 98531217821735768226848774) (lf 765702103586127908) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 66528037642343)) (node (node (lf 1543675923) (lf 125356405981236) (lf 1543675923) (lf 1543675923)) (node (lf 11216124835161333678096) (lf 1144039658134208598) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 42336164282380) (lf 7969885260326791331908) (lf 42336164282380) (lf 42336164282380)) (lf 62129789796400)) (node (node (lf 15944730714125) (lf 139653278580836) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711688377) (lf 7305766411889671651336) (lf 16711688377) (lf 16711688377)) (lf 1098997070629994644) (lf 140204310388927))) (node (node (node (lf 1409359877) (lf 3178821) (lf 1409359877) (lf 1409359877)) (node (lf 10773348923200854310916) (lf 9150593965840568942644) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5033746499) (lf 855785094202769428) (lf 5033746499) (lf 5033746499)) (lf 15101313184)) (node (node (lf 7527046286980775231620) (lf 900822189115768890) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26391299309604) (lf 9371927884122838220872) (lf 26391299309604) (lf 26391299309604)) (node (lf 48933703852103) (lf 882796793409601574) (lf 48933703852103) (lf 48933703852103)) (lf 16040878251)) (node (node (lf 10182836931262867980292) (lf 136352327729216) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1466419) (lf 9372063002007264231514) (lf 1466419) (lf 1466419)) (node (lf 6375989323) (lf 1071965570348154950) (lf 6375989323) (lf 6375989323)) (lf 2023669)) (node (node (lf 846764701413228692) (lf 7379535384781250838556) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 105015911276715) (lf 999873891047030792) (lf 105015911276715) (lf 105015911276715)) (lf 66526963769429) (lf 3350935))) (node (node (node (lf 11074183301) (lf 3211601) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 1116994970223034426) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042086981) (lf 6125039690877872898070) (lf 55531042086981) (lf 55531042086981)) (lf 57731139018789)) (node (node (lf 1302673) (lf 139647305891926) (lf 1302673) (lf 1302673)) (node (lf 8707655931444491223180) (lf 8855392030659290234956) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119310502125765) (lf 972874283515314224) (lf 119310502125765) (lf 119310502125765)) (lf 15906676909)) (node (node (lf 1237015) (lf 131955086458956) (lf 1237015) (lf 1237015)) (node (lf 3557064724) (lf 9150666050922397696102) (lf 3557064724) (lf 3557064724)) (lf 101553310987325458780586000) (lf 8523817079)) (node (node (lf 10805829783) (lf 9150539909450900865052) (lf 10805829783) (lf 10805829783)) (node (lf 12685058221) (lf 8191020978444014092300) (lf 12685058221) (lf 12685058221)) (lf 52232909840411) (lf 3260687))) (node (node (node (lf 1188989884648439812) (lf 3228009) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12416589991) (lf 9150620994035402981440) (lf 12416589991) (lf 12416589991)) (node (lf 117111478853765) (lf 999900282681540634) (lf 117111478853765) (lf 117111478853765)) (lf 65428391780423)) (node (node (lf 3288473613) (lf 109962706092076) (lf 3288473613) (lf 3288473613)) (node (lf 11879702695) (lf 9150593983432754987092) (lf 11879702695) (lf 11879702695)) (node (lf 120410416455883) (lf 111063023288394) (lf 120410416455883) (lf 120410416455883)) (lf 140203907735759)) (node (node (lf 120407194837147) (lf 16643981398) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819259559) (lf 828743704423596040) (lf 12819259559) (lf 12819259559)) (lf 14698569875) (lf 8121024600)) (node (node (lf 10625756967207516209168) (lf 9371846803936382615596) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 12953575583) (lf 882806691430170636) (lf 12953575583) (lf 12953575583)) (lf 69825498701915) (lf 3195163))))) (node (node (node (node (node (lf 286725) (lf 3178785) (lf 286725) (lf 286725)) (node (lf 123705863938193) (lf 1035922479141011500) (lf 123705863938193) (lf 123705863938193)) (node (lf 12819325087) (lf 999900281742016524) (lf 12819325087) (lf 12819325087)) (lf 105784551419033653416149022)) (node (node (lf 900799099506311300) (lf 3285391) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12416491657) (lf 8043699260418551283784) (lf 12416491657) (lf 12416491657)) (node (lf 125908377182341) (lf 8191327230915257237530) (lf 125908377182341) (lf 125908377182341)) (lf 131407143297191)) (node (node (lf 3288604689) (lf 125355869110316) (lf 3288604689) (lf 3288604689)) (node (lf 16040452267) (lf 1026940568519524438) (lf 16040452267) (lf 16040452267)) (node (lf 13893198019) (lf 118759604682840) (lf 13893198019) (lf 13893198019)) (lf 17114718415)) (node (node (lf 120407194820755) (lf 131956025983066) (lf 120407194820755) (lf 120407194820755)) (node (lf 16577257623) (lf 5682272789415183171592) (lf 16577257623) (lf 16577257623)) (lf 48384216547396) (lf 136905573990584))) (node (node (node (lf 1204359) (lf 3309867) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 8855337974269622157364) (lf 15235063971) (lf 15235063971)) (node (lf 106115691323553) (lf 7305604288900155785236) (lf 106115691323553) (lf 106115691323553)) (lf 1843297)) (node (node (lf 95118293082253) (lf 15301927012) (lf 95118293082253) (lf 95118293082253)) (node (lf 11611234467) (lf 1008916274136924232) (lf 11611234467) (lf 11611234467)) (node (lf 127007486173379) (lf 828755801064947750) (lf 127007486173379) (lf 127007486173379)) (lf 66527500738633)) (node (node (lf 12013707411) (lf 109963645616186) (lf 12013707411) (lf 12013707411)) (node (lf 16174686383) (lf 1144046255204073558) (lf 16174686383) (lf 16174686383)) (node (lf 129756131049668) (lf 8191327254005001420868) (lf 129756131049668) (lf 129756131049668)) (lf 132507124990128)) (node (node (lf 17594132365324) (lf 139654083887216) (lf 17594132365324) (lf 17594132365324)) (node (lf 16711688377) (lf 7969876220142187741192) (lf 16711688377) (lf 16711688377)) (lf 52232641372183) (lf 140204243140798))) (node (node (node (lf 4630618117) (lf 3162439) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565667) (lf 7527172404258653405242) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624729795) (lf 972878684514615316) (lf 13624729795) (lf 13624729795)) (lf 6778806307)) (node (node (lf 647185) (lf 1026930675532202056) (lf 647185) (lf 647185)) (node (lf 103915728511147) (lf 9371954905720602493000) (lf 103915728511147) (lf 103915728511147)) (node (lf 57729259986953) (lf 972878685991010346) (lf 57729259986953) (lf 57729259986953)) (lf 130857723052202)) (node (node (lf 117110136283283) (lf 119860189937736) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170915) (lf 9150621011627589025888) (lf 12148170915) (lf 12148170915)) (node (lf 13893198023) (lf 130849266532432) (lf 13893198023) (lf 13893198023)) (lf 2023635)) (node (node (lf 2214846491) (lf 900805693153017884) (lf 2214846491) (lf 2214846491)) (node (lf 855787295844221082) (lf 6051198665889813790732) (lf 855787295844221082) (lf 855787295844221082)) (lf 12691900407449987481672) (lf 3293449))) (node (node (node (lf 188423) (lf 3178841) (lf 188423) (lf 188423)) (node (lf 11745419427) (lf 7822320312737077985344) (lf 11745419427) (lf 11745419427)) (node (lf 97926681115943860034904068) (lf 101165136740374) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 125909316706469)) (node (node (lf 1695883) (lf 102265050841116) (lf 1695883) (lf 1695883)) (node (lf 3288719403) (lf 9150621000632472748108) (lf 3288719403) (lf 3288719403)) (node (lf 972888033719779464) (lf 107764488208452) (lf 972888033719779464) (lf 972888033719779464)) (lf 69826572574767)) (node (node (lf 10256777031044682629126) (lf 123159530176596) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9002839869819446395028) (lf 134702523645972) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1728595) (lf 7986798679)) (node (node (lf 14966579355) (lf 9150666010240467468316) (lf 14966579355) (lf 14966579355)) (node (lf 35738356244527) (lf 828747003226963980) (lf 35738356244527) (lf 35738356244527)) (lf 122610245066955) (lf 3227925)))) (node (node (node (node (lf 155659) (lf 3326241) (lf 155659) (lf 155659)) (node (lf 1008894837821505680) (lf 8486511174787770613804) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 17114325151) (lf 972854492306014220) (lf 17114325151) (lf 17114325151)) (lf 140202833862875)) (node (node (lf 614411) (lf 3187075) (lf 614411) (lf 614411)) (node (lf 96768164659336) (lf 8855355999663247949896) (lf 96768164659336) (lf 96768164659336)) (node (lf 8412670170696942895236) (lf 972878685319921696) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1071983720075411622)) (node (node (lf 10805715085) (lf 139649520484396) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 1026943867054456918) (lf 1450033) (lf 1450033)) (node (lf 1679437) (lf 130854232637544) (lf 1679437) (lf 1679437)) (lf 9372026984762097385646)) (node (node (lf 8043492070650799079562) (lf 126458870415456) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1107986675349635222) (lf 828753600028393480) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 119311307530437) (lf 16376496316))) (node (node (node (lf 1597579) (lf 3309873) (lf 1597579) (lf 1597579)) (node (lf 12013887651) (lf 954862082821095476) (lf 12013887651) (lf 12013887651)) (node (lf 869299194305118368) (lf 7010483405318030360596) (lf 869299194305118368) (lf 869299194305118368)) (lf 53332287299617)) (node (node (lf 112710479093893) (lf 15436177510) (lf 112710479093893) (lf 112710479093893)) (node (lf 12550758563) (lf 1117002666804428872) (lf 12550758563) (lf 12550758563)) (node (lf 1035941177416278150) (lf 891813892429758502) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 13282196226605860028488)) (node (node (lf 14161207443) (lf 131953878499386) (lf 14161207443) (lf 14161207443)) (node (lf 106114751766673) (lf 8855446081551400173658) (lf 106114751766673) (lf 106114751766673)) (node (lf 129756131000460) (lf 972886377069412422) (lf 129756131000460) (lf 129756131000460)) (lf 974947)) (node (node (lf 103914386186389) (lf 774704903586414620) (lf 103914386186389) (lf 103914386186389)) (node (lf 34088820293674) (lf 8191246156226359771144) (lf 34088820293674) (lf 34088820293674)) (lf 53332287348821) (lf 3187075))) (node (node (node (lf 9463472261) (lf 3293511) (lf 9463472261) (lf 9463472261)) (node (lf 15369347237) (lf 8412616119798322495546) (lf 15369347237) (lf 15369347237)) (node (lf 15235375299) (lf 7453376399873705295892) (lf 15235375299) (lf 15235375299)) (lf 15369789603)) (node (node (lf 385031) (lf 1117002668079775816) (lf 385031) (lf 385031)) (node (lf 103915460059277) (lf 9371972920119112007752) (lf 103915460059277) (lf 103915460059277)) (node (lf 57730333745221) (lf 882798992432857130) (lf 57730333745221) (lf 57730333745221)) (lf 1941733)) (node (node (lf 117110136283269) (lf 131954818023496) (lf 117110136283269) (lf 117110136283269)) (node (lf 1466515) (lf 9372063005305799114848) (lf 1466515) (lf 1466515)) (lf 16040714439) (lf 1728691)) (node (node (lf 2080595991) (lf 8486403079600620503068) (lf 2080595991) (lf 2080595991)) (node (lf 12953559227) (lf 828743704692031500) (lf 12953559227) (lf 12953559227)) (lf 136904298930377) (lf 3244301))) (node (node (node (lf 1237127) (lf 3342681) (lf 1237127) (lf 1237127)) (node (lf 15503581351) (lf 8486403099391829803072) (lf 15503581351) (lf 15503581351)) (node (lf 117111747289283) (lf 1071957876451164182) (lf 117111747289283) (lf 117111747289283)) (lf 1099004218327990436)) (node (node (lf 1433759) (lf 123155772080156) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 1008922871206690900) (lf 3154468903) (lf 3154468903)) (node (lf 118760746287240) (lf 108863999836230) (lf 118760746287240) (lf 118760746287240)) (lf 13503584176538181550126)) (node (node (lf 50031738724379) (lf 136353669906516) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416606375) (lf 134702925938750) (lf 12416606375) (lf 12416606375)) (lf 5839151123) (lf 17114783975)) (node (node (lf 1318945) (lf 7527172396562072010796) (lf 1318945) (lf 1318945)) (node (lf 11732696719620923834398) (lf 7010483400919983849484) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 122060489244874) (lf 3162391)))) (node (node (node (node (lf 548883) (lf 3211559) (lf 548883) (lf 548883)) (node (lf 1008911880453062800) (lf 9372062976718496792620) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 4362584112) (lf 6493929535256949604372) (lf 4362584112) (lf 4362584112)) (lf 140202699612367)) (node (node (lf 1663115) (lf 13422362635) (lf 1663115) (lf 1663115)) (node (lf 1400875) (lf 8043735289215570313288) (lf 1400875) (lf 1400875)) (node (lf 56630687899719) (lf 999887085186564128) (lf 56630687899719) (lf 56630687899719)) (lf 62129454243941)) (node (node (lf 11879587985) (lf 116560312827956) (lf 11879587985) (lf 11879587985)) (node (lf 11215908654132681342992) (lf 1035953265466703958) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 44535388872717) (lf 104460584615998) (lf 44535388872717) (lf 44535388872717)) (lf 62129856716849)) (node (node (lf 1286173) (lf 126459138850916) (lf 1286173) (lf 1286173)) (node (lf 1515701) (lf 972878683709308936) (lf 1515701) (lf 1515701)) (lf 1098997070630109332) (lf 69826908110910))) (node (node (node (lf 7158066364012550996100) (lf 3277119) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528894275619) (lf 1026919677798563892) (lf 55528894275619) (lf 55528894275619)) (node (lf 1597507) (lf 8781397857995132813332) (lf 1597507) (lf 1597507)) (lf 123710025179297)) (node (node (lf 7526974222789667537028) (lf 16644137080) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055131661) (lf 8486484168583169130568) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933166964805) (lf 999900283486847014) (lf 48933166964805) (lf 48933166964805)) (lf 15906660555)) (node (node (lf 1220629) (lf 12885606464) (lf 1220629) (lf 1220629)) (node (lf 16174817457) (lf 9150621008329054142554) (lf 16174817457) (lf 16174817457)) (node (lf 6376005711) (lf 8191327255104513048646) (lf 6376005711) (lf 6376005711)) (lf 811059)) (node (node (lf 103914654638221) (lf 9371720694350722990108) (lf 103914654638221) (lf 103914654638221)) (node (lf 105016045559979) (lf 74773770665992) (lf 105016045559979) (lf 105016045559979)) (lf 66526963769431) (lf 3260675))) (node (node (node (lf 10000375941) (lf 3244363) (lf 10000375941) (lf 10000375941)) (node (lf 99517413499013) (lf 8412670162993851039802) (lf 99517413499013) (lf 99517413499013)) (node (lf 46734412161093) (lf 6272586621870053474326) (lf 46734412161093) (lf 46734412161093)) (lf 1859779)) (node (node (lf 81605370723245044590002182) (lf 131950455947350) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130303739076749) (lf 9372026963314640552008) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933703852041) (lf 101166881767472) (lf 48933703852041) (lf 48933703852041)) (lf 16175177933)) (node (node (lf 954862087049461892) (lf 123158993305676) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3557179428) (lf 9150666049822886068324) (lf 3557179428) (lf 3557179428)) (lf 62127843418185) (lf 2007253)) (node (node (lf 6375596055) (lf 9150503880653881835548) (lf 6375596055) (lf 6375596055)) (node (lf 12953559221) (lf 7453151215494289850380) (lf 12953559221) (lf 12953559221)) (lf 136354476007624) (lf 3162383))) (node (node (node (lf 1188959098322862084) (lf 3277151) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11879637157) (lf 9150539929242110165056) (lf 11879637157) (lf 11879637157)) (node (lf 125907840344261) (lf 7010483408616565243930) (lf 125907840344261) (lf 125907840344261)) (lf 61029942616135)) (node (node (lf 1187857) (lf 136349911810076) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 1144030862041071700) (lf 7449468967) (lf 7449468967)) (node (lf 99739700883462732043010058) (lf 1071965575314260038) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16175194287)) (node (node (lf 85232590957989897410068490) (lf 15301640278) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416508055) (lf 134705073422430) (lf 12416508055) (lf 12416508055)) (lf 14295916739) (lf 66528373178456)) (node (node (lf 10625756950164884652048) (lf 8265042159511796252716) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691405471) (lf 765688909446594572) (lf 106115691405471) (lf 106115691405471)) (lf 999919527894007962) (lf 3293463)))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 1138821) (lf 1138821)) (node (lf 2886000675) (lf 8043681235024925491252) (lf 2886000675) (lf 2886000675)) (node (lf 106115691421873) (lf 6051225691885624573972) (lf 106115691421873) (lf 106115691421873)) (lf 1144037465621479582)) (node (node (lf 81000833945388945089052676) (lf 1106006) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10994520702000933650442) (lf 8855392028460266979400) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 98531217821735768159698950) (lf 792723701350400036) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 62129454243913)) (node (node (lf 1812111379) (lf 126455917625396) (lf 1812111379) (lf 1812111379)) (node (lf 11216124835161333661712) (lf 1080990361923141718) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 130305886871749) (lf 891820485338775620) (lf 130305886871749) (lf 130305886871749)) (lf 62129789599792)) (node (node (lf 18143888187405) (lf 131956831289446) (lf 18143888187405) (lf 18143888187405)) (node (lf 2039993) (lf 855758701360300040) (lf 2039993) (lf 2039993)) (lf 52232775721031) (lf 140204310257855))) (node (node (node (lf 2483101701) (lf 3195205) (lf 2483101701) (lf 2483101701)) (node (lf 11611185315) (lf 9150620987438333214772) (lf 11611185315) (lf 11611185315)) (node (lf 13356277955) (lf 882806691967041556) (lf 13356277955) (lf 13356277955)) (lf 123709958062240)) (node (node (lf 139275) (lf 900825487650652224) (lf 139275) (lf 139275)) (node (lf 26391299309580) (lf 8412724213885960978504) (lf 26391299309580) (lf 26391299309580)) (node (lf 57729796874311) (lf 828759099868315690) (lf 57729796874311) (lf 57729796874311)) (lf 16040681643)) (node (node (lf 10182981046450943836164) (lf 139650862661696) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3959857203) (lf 8486529217773582450784) (lf 3959857203) (lf 3959857203)) (node (lf 7449731147) (lf 999910174930747466) (lf 7449731147) (lf 7449731147)) (lf 2007267)) (node (node (lf 846764701413228684) (lf 7822257242551085383708) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 105015911276699) (lf 1071931485487693832) (lf 105015911276699) (lf 105015911276699)) (lf 66526426865737) (lf 3178761))) (node (node (node (lf 13221666949) (lf 3244369) (lf 13221666949) (lf 13221666949)) (node (lf 1324083581831888902) (lf 9150593969139103825978) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 46734412128261) (lf 828753600967917590) (lf 46734412128261) (lf 46734412128261)) (lf 57181383442500)) (node (node (lf 1433745) (lf 1117019160754192486) (lf 1433745) (lf 1433745)) (node (lf 8707709976289488486540) (lf 9150539935839179931724) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 110514274869385) (lf 972881985465417790) (lf 110514274869385) (lf 110514274869385)) (lf 15906480301)) (node (node (lf 1252017190627065862) (lf 136353133035596) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 99517816152213) (lf 9372026979807314968678) (lf 99517816152213) (lf 99517816152213)) (lf 101553901283135817486237712) (lf 8121147495)) (node (node (lf 12819112095) (lf 8412697168098940895260) (lf 12819112095) (lf 12819112095)) (node (lf 12685058205) (lf 666609717644263436) (lf 12685058205) (lf 12685058205)) (lf 51683154083914) (lf 3293455))) (node (node (node (lf 1188989885118226438) (lf 3309929) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 11879637129) (lf 9371981922920320254016) (lf 11879637129) (lf 11879637129)) (node (lf 125907571875973) (lf 101165405372442) (lf 125907571875973) (lf 125907571875973)) (lf 61029808136231)) (node (node (lf 5435957261) (lf 112161729380396) (lf 5435957261) (lf 5435957261)) (node (lf 12819243183) (lf 9150611997831264501844) (lf 12819243183) (lf 12819243183)) (node (lf 13893214411) (lf 118759604551760) (lf 13893214411) (lf 13893214411)) (lf 140203907735727)) (node (node (lf 102814874558611) (lf 17046683734) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819259543) (lf 7305577260705321746440) (lf 12819259543) (lf 12819259543)) (lf 981901281160872082) (lf 136905708437720)) (node (node (lf 106113677910173) (lf 954857684774584364) (lf 106113677910173) (lf 106113677910173)) (node (lf 17114341567) (lf 891813890684928012) (lf 17114341567) (lf 17114341567)) (lf 69825498701911) (lf 3244315))))))
set_option maxRecDepth 524288 in
private def p35152 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e3a75dc2eb020e105418b4eb98dbe149a75bc1e10c6e083a258c07309613ad60f086249d6718dc758c1e10c4539f66c986229be31bcc3d448399c3e20d643c883890330bd403481d11cfa37c440c888d1069216641d88588ff7223c3fd481d85d203f46f882b710393abe08e815e9d5b00cc2484eab83ba03d2754c0350921208e411829e9bf337e43034ea78a9a1a523eec2bb01fa37ba130c06904c1035e3ee80d68f6b01a43da4e139c260282752c32501e93a8e19380f48fd3221c3f44ea18e2e157a74fc41503e93a7642387be88d311a42744e9b9ca607ea74cc43d09f53a5e1778df090ab224442a47d7812a0bec07a407b80ca035c3eb888f0f7e01ec0038df286670ccc07a484b822e083a3edc0d70fae1f6c447888d0f7e212c03c800909313a5603882fd01e93a4e266855c9d230744045812102cd3a3e01d80a09d1b14cc032843d0982126a745c85b0abd3a26088872c8fc31f8406b4e8781ae1f5c44787bf00f53a16032816087570eac39d4e838c5a35a2740c7c310bd39363eb80d687e30eb41f84df39be6098240ec09d1c9a207273cc0651cf139fe17a8e029cfb0eb41f64e7b820201fe032807e9cf300fc03b4e7780ca010426980789ceb105418e4e738c5a158a701c0651c3e21e440e825f002a001c7014e1f80ca1f1c3fb8e1e9ce31e4c1f74837910e20da704c01b01ae38243d8482790f2209a737c1e9071539b60918e6b80de07ac0b54e6983a2022c7344841911a2102428c83b10a139a61f68171100720e443c88029c27384c06b47d98fb2035a705c3ad01ae382c0b84d6981ae158c6b487d69ccf0c043924e659c2e07d2731c06501f2027403c8e618f861f3a14cc3ad0531397e2b685fb0bc139762fd8b449cb7079472cc2ff0821395e04682989cab019408081c903ea057c729c7f310153946432883b0fa9393e4138e4d90f21f4a71ac09102220b4471a47b98f7221923efc7df01ad366e19f8358904320846cd8316876b0cfc1da4e4b84ee0e2a724c27d0725391e3b285ff0f31391613c83929c871a643bc4e41886a37a60878de88fcb1f9444887c0902b043440a4e3f884a044c106482381ae38244114e3d911e208271dc88d1031385e40587c3911a1f0a0b3c06701ae385c0b34e39867e0d5a70cc8231c320c6271bc0511b1d1f3644887cc9bdb37b418c4e3580b202d23dac0d70fb61ed440c82649c4b0234034821f1c4a0a6c40b8e339122208a718c209086938be0348e249c5b071c0cd80d7013e384e3eb888f0f952056048804f01691ef6027805103811ee606b87bd0fc11ebe40a881d0f5e1ee43df884f1c2538ae3ed80d69c27384c03d4e29911a212a713c81d10f2213a712c21f04c1388e07a802b02d538860908e149c3f01dc002815e9c3b027418b8e1b8f9a3866448882a9c2b385406b47f3911a1fca70bc7f3111a1f6a70ac7dd1b12057a417c7b9105d384e004849a9bd302440d98de88fdf223c3f74e1180ee37ae06b8deb0f7d200644388009bef01a46fb80d69bff37fc40a4e0f839e057a706c88f10291ff644887fc908f223c4234e0b8ffa382644887d89c0f109c2084e05900e07da6fbcdf70fbd064604981908feb1fd4443881a9c07057c03b8e018fde37fe44787be9bfb20246fdc8910fc937e63b287969bef097c6fac7b9103937ce40e80d70f721f7a0cac093032937c610f825e832b04ac0ca4def862e37b606b88291bd7223c3eb4de980ae02d26f3c7630f2d379604981949bc71d743bc4de18eba1e5a6efc3370e59377637c87a4845b1d5c23a8594845708ac11687509b730f6c6dc477f8ea617343bf4ddb815214ba6ecc75f0d421dda6ebc16f034137563ae87989b9f1d646e74dd3861e105a6e8c5690b111e063b6839d8ea60e743c04dcf86860d926e6c1ed082203cc3114dc18eda37026e5c7630f3137263a987809b8f360c01b4dc58ada17826e1c1f3083134d637184971a6937063a983a70f0536fe3b487a49b7b1d4c3bf4dbb841219026dcc205015206fa6dbc73f1ac136d618282b09b671b6c24085268ae715ac2b98461003620f444787ac9b631b446d7c5050a4d36b63aa85949b5715a42c34da9804200cc2454da784460b2c1584da58a9a35e26b2c4471ac9368e3ac83a107ae0d8a6d0c12302a1367e6cf8bb3097e2eb26cfcd91176e130c5d54d9d902a366e44788289b330f4c1e54d9781ba038430e4833911e20ca6cac3d90f1d364e07080f1041d364626a84bd176112a603984a89b1f01b408980869b1b002400280010a6a12f42d1849902c2362e4268d89910e1fd26c3c3d1068a0d8a6c2c0e701da00da6c1c225044e1d426c0c0730a8e12a26bfc7250e5a0c046bec55101e935ee094857e9af3078430e47858ed61e126bbc5330ac135d608981dd041d35ce089806d09c6021a438c88f10e1085e09181528423085c06e82108f0f173c3c34d718ea61e1a6b7c7530ed21e0a6b6c117067535ae2ae88471ad3223c42d4d6786021c3a6b2c0970a8e143230fc75904a619ca30dc61f01e2186a124c25b049200da6b1c3e10f1d35861ed878e9abf08a41584d5d8e9e1d1c0f181e507192bee099818e95e72bcc57d85b316252bce2db85bd15e5356e2bb8579006d35663bd8d578e660d5a6aac3150e41354e2fd8d518ada177a6a7c31505792b8e2ab855b15c5) (ReplayFast.packedGroup 6 0x1b0a7e7c2a90d893f36325866c9f970aa41e24fc98eb61dea7e3c32908593f162ac851a834707cc0d14fc38ad6178a7e0c069109e38a46fa8e2b002209827dfc08f0a7e220a7dec091021e03d27ddcdb907b603d404881be9f731e342934fb7887e13742544fb580b602da7d9c7cd10913ec621e84c71f453ebe2a681db1f3a17a4103861c9f5b010c03380fb1f5a223c3f787ca9f5b067c04e43ed85d610541f64fab8082040c26980789f5319443614fa781fa145402380a09f4b010425d8fa389363a7674e80789f43013c05b4f9f83c604ac0c64f9d8bd22bea7cdc7130cee1ba2798c09d1e6207da7ccc131068a06327cbc1d502bd3e5609281db035206327c9c0ff008e145c0504f258d9e3c927c8c18d032204cc2f74f8f856a087470c4f8d8eae1e3a7c5c73d0f1d3e262d081609f0f07a40b54f219e421c3a75ec6591d793e160198127025212c4340c6810d0a1d427c1c4b109d13dde71783ad1eee205a7c0c2ff06753dfe3b887a29efb1bcc3924f7b889611243a84e0b811a0bc47054f7987be0d8a411c08d05e20eb44114f779c660a7a7bacdff04c13dce215878e9ee306dc3c74ec185a606e440a4837906e3b027b7c6fd0f45389e71382629edb0d0c1b14f6b89c2021a7b4c53711053d9e03781e901e93d9601d84cd0a2e01e47b1ce61013d3d8636886c89ebf1c1c3d14f5d8fe6383a7adc64b0cd53d663668f578de61b1a7a2c41107aa3d126fbc2ef043e02346fb4f5586522052755c06f1d553d4e077820c9ea319143314f4f85e638aa7a6c53911053d2e1d682f10ff638f47a38015053d3d2636b878e9e8f0eb40e881709e8b0d2c1e54f4387ee03d27a0c1ed1af93cfe38786510d913cf6317855c9e7710e424c4f398dea03d279bc67509553cd60b5803309513cce0fb809f1e631f344044f2f8076066c7324f158aa23c52796c38506fe1d42795c54d09613ca617486790e2a1ba26bec30d1af93c9e2a684ae9e4b192c3644e279c4e1272791c7e70f9d3c8632886909e3f1b343644f1d80fe3a042ae4f1b89ae18bc03f8e1703ed3c6621f8f178a9a12a278ac7a11e013c4e3fd81729d970ae47654f11867e0eba787c517013d3c3636d852a9e1718bc0fb47b782c236243db4f09887e12a2783c43f09153c163a9878e9ca718ac2d081f71ca60582781c5a702c138164418e049d17220c7454f01861a1c3a77fc03104b93bf60a18241006d3bee2c2813e9ceb0acc73a4ef983da187277bc6c90c96196412e4ef58c5e2642779c43f09613bc633a84b085af0ea40b842d585ae0b526c1cd8304b93bbe3e180789d27040c26b8e929ddb1efc706825e9dd719ec7168e2e9dd319ec773c43909353b96368872c85bb153c07a42d985ba1e3416c4ee388ea149a70cc2e71c320a6a770c85b0ab93b7e368878e9dbb00c40b54edb806204b41b2825c9db311dc36d8db70cd53b5e3f9815e9dab3a143e74ed38f8601fa768c1c7033200f47324ecf887e123a766c6d305bd3b2e022821d013a393c14d4ec9811a0ad410e88209d8f00ec7574ec5888a110c3a84ec383a6220a757c0771d3338047074e938e2e14e42af4e9185d2387607e804505763872747c12302d53a163e180769ceb065c05a439185e20eb410f829f104a38ec12f438987121d241c84e2d9c4e126a410c2e7104138760448e1c903b022440e47dd81121f72709c0891c2537ce0348df28ae703ec71645718ae215ca3d7c06b0f5d0a6604682989ce704147494e638a6e39ca726c2eb1ce938960478e989b230bd474848918112398a447c1c91d5d22360e48e8491170224747488985de3892443c4d71b211e1e3a9878680ef019403b407d80ca01f203cc06500f105c6045817084bf01a412f40a18112028214dc08d053505ce045817282ef022c0bb449b80d6126a04ec089013913e604784f8893301ac24c449f80d6127a24ec06b093905d6045817484c701a4131426580d209920b0c06702c1058e033816282cb019c0b2415f80ce057a27bc08f09ed027e044809e8147022405145198ab2146214fc08d053d13ee04784fa853b023414e47b3911a1eca43ec88d10f921ae446886a8fcf22343f34883911e39323d6c88f0f592206447888290a7223c429483b9076222a43fc83b110121ee41d887a90df20ec437486590762192422c83b108921e643c888890ef21e443f486d910e21da41fc88710d92036443880c8f6322443d84813912220fa3ddc8911025006e3dd801a8f6f1edc00d47b38f66006a3d8c7b100351eb63d6801a9ccb04040328e649d830eb40e882f107d93a5e0348e969c1f04840338e0e9c7f077c71f477f8ed61dfa6dac0951b691e163a987849b4f02546d3450d812e143205ec091017902e604880b88cdb1d5433643678eb20d9a1b4c75906d10ac604a82b09abf02546af45978eae165a255c0730955021e0368086816f024405b40b5812202d205dc091017505ae037816a8cd71d5433546738eaa19ca337c7550cdd19c63aa86708b3b1d5c2ce45998eae16622cac7570b29166e3ab859a86cb1d641b2436b8eb20daa1b1c75906c51e0e3a9878295f7024c57d418f8126063a0c6c0930319064e0498192895b01cc25644af80e612ba6c3c7591b0d36062238d809ae701546b9482190420a6a75fc6db0f1d399673280769d7b195c01b42d585aa)) (q (ReplayFast.packedGroup 6 0x86c12f460b8ff221ec305516b82060ba444181670f7e001403b5159a2b2347426d8d1ea2b313448ac51678976131c2628d28a2b701cc036915b110e45ac8b38baaa2d7130c2628bb6a2b7456c8b59166a2b701cc036915aa2db087c6f9516b898e13046a14e2f85de38ba8b4c1011d8d459e0399154a2cb1eec4155163976212dc5d45161804e00743ac875702ad457e0c1834b078d457626c8d1ea29b1304263914ca2b7367c5dd4bad975a34748acc4d31a71455e3998358a2ab455426b84d91a71455669784db1a65454e4268e291b1238ac0078160a24b12e45d24dd9916a1dec6ec877d0eb622ac3539124a2a31924336514f8eb2448a2b9c08b0ae545362628d42a29712ec69246938392380a347c6930e8a1a3a639c1c918e53c8e0cf8f22a2931d743ca51478a0a1b0a8a2c6df016614ba893c76f224d450e1ea8410a28310f427b513f84721992791c09f1e4604fa7d1c019000e3e8a894c3d5225144f636a866aa277010403c84632273204c3e051378c8a197a89acfb3013d44ce26084bf17793e9621c8fa4a263204c230512f8ec61b8c3ca47f584c21fd40b0512d842a0f6c107512b873e4082817c3e1205d44a60c181bca24f01cc03886f90d25449689088a6a2470f7c3c7512180e601c488fc6490d2144763b39028a23701c403783ff071144663e2884d09821264004807887db072c1f6511785d237ca3d7c7af04c144563a5874f0465444e1e983c6a223078c0b5510f887212dc24c510d8436442e17b8260a21316540ab51078aba3bbe777885ea20b013c0868086a20714cc28884f708c244064208856a1ff153c25550fd81e2038410a50fb8a4243e6220850ca1ef047c0ce8172a1eb1dc43d245e98bd23792879c3d50f1d05de2ee8176a1e3073c0908160a1df019c0eb87dea1db043c0d580b4a1d7113c3a850e98bd63592873c05f091a12442c984eca1cb06b40ad50e390761ba2870c48700ba19c286fc1af02b5296e3af87610eb62c7c52d8b0b0c1e438252dc75f0ec22c7c399873121be0f942048a5b21c617e43d08651075e177c14b84f10d95438e3ad90e18e021e8a86fc7610eb61d7c58f90dd8e021e92818c3cf2061436e48e88f1027625a2711c06f1c45436604d81a6a1af1da46de50d5879e1e3a869c6f921a31dbc3d150cf8ebe1dda866c6a31bc5432e3b883ff0f4d4326330872f8e5e1de2863c1df209943163ae87768b071cd42c18662a1871e340df81bd00ae02e280cc64b1e4a406436150c18a0a14b285fc6490cd5403e336866b00c2403a85ec5fd0bbd42ee1f086df01660b7a85cc46d08fe00da756c0211d5942de02d80bc9eeb3dd403c50b59996302415b8cd69bbb1dbc6ee50b387ae0d8a5fac2bb17e942c62ab871aa15f025c04985f2a15b1da46e44f2f838e3cba855c76b1b9142a62ac863097df1b345f750a788ba197a852c6d50f1d428e11c8e38a1431b2436586cd0e1d30b66168c2303362f3a84fc5bd0ef5427636b9098a13717242ca509587b60244049909497cb08e45f25099812e02442955097812e024c30785f2a12b08240df508f812e024c7ab4fb18122024c0df4f578aea17d263bc03b185f14ec7d84bef812e02547ab4be997d2423c617819d17dd2fa65f48c76a0031d648005093867e0ec2730c03b00f23984445502587b24092848c56b0b113096379872897d330940cf8be8a11f06640cd8bd0a11b311c63d819d180939de73b908b9c02057a844c05b0171421e11782310ea1421604682e70fbd420e33f849ca103023c29e8882a0ff0bd40ec8e2aa0fb18a4305507b82220b2405c507983ca0f040c65077822e41d60ef80f4a0e7045c838c1e101e941be2a784aea0db0bec162906b84460ac2834c053010d419e35386a315a1419634e86a10d322b2a831c56b0bc141863518664a0bf144c2888bd2a0bb0c5420b4e9d9d3a126282dc6cb0da2143282cc10f17b1415e29a84c11d3a127261bc2e905da30da82ac03b0a26027a829c5dd09ed414602e8156a09f3a042af4efb80963bea826c095060a03d2825c6d10d89412608180768fcb13442c287e500f1411e08e812117851f963f2813ea08b04c46f2504380c200da820c653207f1dcc3a8503d85ce087415a829aa077150c33b849a9c37386c18c50398e2e0c72809c547202540de1a183df06c940d61e08db4a067044405c503187e60d2c1e2502f8166070a816c5511acd40ae2b485af0b1140a6322873aa04f19143305025865210d2811c24b06c540863b68dc882b704940c6415582b600840aa501f8e9619aa80ec5750459406e2ba8594a0330c1c6d350178b96402a80ac6cd0f1d404e22384aa89271b54396448989120094249501180b61484807c441091540362fe8632a01715d42cb5009868a0f2a803c5750b3540160c181c08e4f0cdc3935003848600da800c3d70f1d3ffe1a183669ffb12043384ffb855236627fcc6a30ef13fde2d985889feb192c3614ff38e861e3a7f8c209085d3fbe3c687249fdb1d743bd4feb866e10d27f4c30508213f9e2c487310ef53f860a5859a8dff193c3268036866715d42f7432386460cca37ec6ff0dfa3f827f2c7710f4d3f8e3b0877a9fc318f47efc207040203d27eec11704193f6e2d6877a9fb305341b445e58ada17927ebc13b03493f562d9877a9fa714142f74fd18e7e) (ReplayFast.packedGroup 6 0x19b2973c64f048e19b2972cd810d1d4b8e04d81a2a5c3166c02b852ea5bf00a40129260a5bb16b42ca51ab8ee646aa96dc57500c24b6602e859aa5af1b5491e52d58daa1c92969c34b07994b4636b8724a59f15ac2b48b0ca59b21e4427528da51a1e52587c605161d472e13891caa59716f4964c2391ab14b1e2fd8b1ca58b11742c552c3821e02d293fc34b079649fc0c752c190ee213a95fc13b08ba47b295ec3370e554aee2ff8794a5731d1c3d352b78b5a435a95ac3390e594ace20d92b30585374e1f28dd2a567067c1ae52b1866e10b2733ce670e594abe1a592ad8ee60e3a955c5b30b7e2a9a801c25520054aa61f28798a54f0cdc77252a5867203d2951c3390e554a8611c920aa53f07bc20d4ea386723a8a94ec7690f454a6e2d684e4a533016405e50eb889a43aa94bc3cf06960fcc1e351cb8ee6472a160c09b0581147604d851ca52b016405b528fa51e0d6a949c699219d4a461388690a51f1ce42c5528d8dc21c92945c29513660b8a944c57d031617c2943c4091fc947b68f6858aa50b15a422e8586a50707cc2ff8632a503139402a84eca4131104904527f8696101c1e2527d9b320f140f2818ea4f70c3439452798132068a93bc3310e5949d60a88596a43f0f6490f52738eca18143cc5261812e498401b4b078bfe2c1a938c5d70b2d49862209260a4df120c7f0526d87360e22935c3d91e0949a60928150a4cf083431e52659f2a18ea466cdd9119922fe6ec88bea4c711d4930c1510b35497e241852ea4bb0794208525b867e447292cc1371b35495e09b8358a4ab07bc20c52538ec22c72928c32d05c5493e138868ea49b05bc1da524b8276366a34ac76f0d2948f6227923ca43708c490d52498d3a433a923c5bd0b7e2b0a922c477217d490e3718de0a4830e3491fc1e30256063a91ec4410cd548ee351877ca2af455c3bc523988ee481291bc1f3034d48d632286970cbd47fe19491fea4670f4c3c7523185260b1414850bd827623e26cfc56b2179221e6cf888696231814588522f83e618ca916c10b1d153fde2b48ff6a457152c394522987d21e5a913c32f05c548962db8fe2a4471d9c39d522187d2298290fc32905c53fde09d8ff6a43b11dc338521b844619b290cc5b31fc511e623c852ea42f09643385215987a31343c98c48a427175431c4de78dc6379a908c1db01e9483e242852ea41b04ec1ac520b82760d72904c24f0ce122ee6ec88baa40f1d7c3bd5205849e19ca901c5bb0b7a2b32900c24f0cd947fe12782e2a3fb07cc2ad8634986304ec0f98c30a3f71da43d351f9824a05628fbc5bb0b7a16bc55751f58b7616bc4a251f38b6e258a109c1db042547c6196872ca3df0cac17151ed8e720d628f5c5bb0b7a28a2883c105220d3cc607d8f309dfb094477e4e53839a394a705c1d11c153c6e0828f1a904707444114edb82463b6a40ec0691039208604688208283012c0a051e98d32464a799c0fb1e6544660829118a20710ec8815039821640e283fc06920fd467e08081f6a0fb14dc83e5057820a415a1f8c2f107e13e6e2a18f9a9f0b153c7c24d7d812235f28bec6d3233d45d608f917ca2cf01148ba5125898e44928acd16722b140663c6901882ef074c0bb4f8983ae3e22841c5432105419e34c90669e1f03fc787507785fe41da7b2c0ff1ec90a6617882989cc704247314e4d820e3932448c03b1121469e29991a68c43079c31051e783ce46328ccc111233145fe021917ea3cb07740b55111825644428f1c697204d3f3636a8fcc911f019c447488b81f2222a7fac6cf1fe917a60f385e8a3170c148c54f9d83ce3e726afc3031abd478602c825ca3bf19fc3d751dd830617ca8edc5f10e9e0f2a8ecc08b011a0ed28ebc551060e03d28eac54d1f6d474e09b835ca3a3172431c51cf841218f28e6c183235d36f66e48dbd0d1a1a2c2a68fb704f219ba8e5c34b071547263b28794a38f1dac1ce51c587fe43d20a0c58502811f6e3ed800300263a727d1cfa304c5470e3a68690a383192c367866ca0b7416c36251bf82061eba8dec74f071d46ee700807891430d141e883c68f5f3e8c3d7489d916e22742d988a0a3731d9c3b0876516c146de352869f0d522d4a8dac11105a20cea8aac4c122b945363b986490d15367e8a68d9e910f45345db8887177545368a6915495cf2c0422e8ae6a3671a5c35286a315a546c65669065159117a609985e89afb01b40868d7c9f43086c17a825e936704347d049ad80a2085a4d5c9ab136611744d651af8aea17c28d6c1e702b546ae3a88ec52353195401b51a78876144427b51a5809a132c32e8462a3473dfc20846218a9217ac31051a18da2195c28186c2a09300f4824519f85520b6a8cecc3b16fa0a14619519b85d6042c6b4c7191ad14666164919780b602d28cacd950419464e3af8778a21719fc8855191835602da8adc56b0b0d3766895915b0b5a3762799c0431e65463e367848ca31b17ac0c7518b876e369a8c4ce57104e4212781c1d71e05461e805848aa30b075c0af515da2ba13342698d32a3070a0c336518183923992742ce85101545fe0cf80fb013d45f6021819d027d3cce0cf8f32a2f71d2c2cd51798902407c2cd517789962eaa892c4bf224945d615d80a0a2bb457468d51738daa42fa8b8c60710f61fe25c2c4bf17091ee63dc8560a2df))) (q (q (ReplayFast.packedGroup 6 0x92612d8248a0830d0c820541d86f61d42a0dcca518120ae466554199bfa04faa02c4730aee166aa00c6f10d894b5e9fe940125ae088ca024cbf8c961b548a886f127fa1b146af92e499371b543364bf5997e2fd464d5417998e335415b8c04a80f025ca03541583da0f1a9e9c18127a5504e31185f2a01f0bec18086c49f9b1b543aa878f07aa403c7e6541185f60ac2a07cca1180a0aec66a540d80c219aa787c0471e1d502e1a28364a01f1b54325900f27f950260f28de4a80f110401b540581e60ac2a01c11d02c1500632586d50d8a1b2437a92d7a5ae14329d9c33105c51136226850ca5f7166c3a3874f0af2356c1108f87871e3e1c1c54b0da5f62c342ff8b309cd303749d94763a3721d8a401c2f1100509261ef824890070eb473443f1823e3d1c40183f0a7ff0fa420c53fd8c961b547fa86c904464fc29bdc17d0be14cc60a2817f26610926124934726f54fee3b98a790ea14fe62c68b04a6f7050c1b25339807a01e2535ca6b07d24dea99bd339266d4fde1c793f5825e1d429f9c0df01ba104269dcd3b226635125c9c4bf09b22e4a9f8c6c90dee0ac29eac143006d4d1e1a38349006d29e61a68a78940301c407593d48b7727ec50885bb140127ce4f9934694f30d3c01b4a6b94f229aa8b5c06922d54fbe39885868c6b155431a4935926a24f29f6cd5b006e05142cb53eb8e9e0e2a9bdca4d0c0a292a9adccdf19aa10546474981a6f626043028974a3eb47d49ad498b931617ec4bf47db80d61f6a9f4c05f0916055c1a18ec4a7cf07ac1c453e58eda4f829f1c12702521d429f0c34f07154f7e0ef8410a7bb08540dd53db8c96480636992009047087c41153d987d2379a9ebc5570e414f5603780e908220e229e9c57d0be1476e3af8b229e870f8432586d305521b149048f430306476c1e4830d0f4207b47a24f439e861b4c15483e10166093c17053d19c7a201a904c755126d3d0e154864b0da61b24362854b241214321fac3f51e8524de3698d94926b24d42d98936a79f153427645b18b6225ba9e6c5bf12c527fe48085b3120527ce4ff85bf0b6627ca4ffc9ff0b7227c2576caed0b7e16cc5524aed95da16e454b45b192a216c44be53cb83de19029e4c1830be92c8638b87b88ec71d8c59053c7942608e451f53c58c7219043098fdea78710fc25653c1852641a41464b5d8d362d72952d0d30df23774309872b08164a929dfc7730d194ef69cf8362a7771dec9dcc75d0ec22c9a9d8c45d27614ede50a823914854ed62fc8638a767038431253b188b62a429d7c45d08b62a1a37ec6fd0f454eb62db89769cd3047c73451a98e9615dc98e46538ca646a2771c6d71dc54aa63b292a8a7574c0401b53a988de166a9d3c5b712054e96432880ea7474e0c72f53a184724dfe1ae8357026e1cdc9bf859aa73f0904128803689471dcc138865309461a429cec183252d4e6e36b8526a7331b5c29753979ca215729cac5bd1ab2456c32e877ca727214c3e5518985ce46229c8c10b0e2e0bb46f6538f881237729c6c6f90e494e2e2d98974a7131b5c879538788ba116c5474a8988ba116c544538587ca49ca057c0af03854e0e0b681bc9b9316bc94243998eda0e646e453818ab218d29bfc4530cc54df62788528961717f42ff8b0aa6f717f42ff897294f317f453c5379894211429bbc5490c390b7603982dc8aff00d42bf4f5783063d5a9bac18326614dce1d290aca6e31cb414284e8a6df3dec258535ba6b6250a9aed35d12914d0e9a185f4a6db060c1ea93149b7b19246de536b8dc217e494e53698aa218729b2c31526c94d9e3b787a4a6cb4d7c20b86e107ca36fa9b1c4f10a4d4d866fd8848a6bf0c5438f535d8b6225d29adc5b512c54a363b285ff25194d66907805b03814d5e85c866aa6ab3dec3485353862a1c729a8c23505854d3e0708622a69b1b548a8534b8daa19ca9a4c5f921a5483e0de81c1021e02e28f5c023006a122a81fc7550c9240fa518c2550ce5288636d80af241d17062e08a29147a16ec51945c1944247ac2e08a1a944328842df8a30a68f264c4a885bb12dd4aae33f9116912b376444a51f7a66a0f12577caef23ee4ce44b74aef95de4aac9a34aef95de2bf42dc8a98a68f2b142d88b14a68b05ac1c453438a92188a48dc91b0b6e2462998c3d526620f1c9a0c1df03794cfe05c81c2a67b0f1c1e4809526694cee049809507914ce62db85c112893ec606c80e3042a3ec299bc9490b7225d299ac35106a600da999c09301220702998c1bd0382043c10a532f84aa19ba996c6bd0ea14cae09f8dfd03ed4ca61fc87a69c43019c71051c98bfe4722993c3d5214b1d5485253258b5a167253cc5ff14f14c8e0b683c6a64318148e4531f8c0a452298ec6910d1a4c6e2a784a8a48b1b6c92253198c0a1e5269ac5571a694c5e36d8481217d4ace18a92b2a62b0d2c20483c68a37156404d851aa6270f9420b53118c9219ba95dc7630dc64aea987c59d0b5a1df2986c7610ef14c2e02b80b4a6131204983c6db0cd54c1636c9232a6071b5c240866a960f17f458353018ee64bfe32a8750a5fb015c08880b4a5f718142fe8b14a5f31a643bb52f78c9e19aa97ac34b24ff49fc09283caa5e7205429752f189aa133c2618d1aa5df1d341e252ed8a5e205427452eb8aea1654805844100be1232974c64f0486) (ReplayFast.packedGroup 6 0x3c8a115c00b0236022402a811501b201b43ab8035182e1e7c928822b103a30760e4811d024230846148c2b183e14e415d9390982f39a4a5f85f4903b005400280891826067c08f8c5718b2207462a4c15822a036402a806d0f4239a42fa8441280e29e49808c1491f30154a5c810d022a07bc31e86410b92163c2c98d35086a1e3421980d900da1d5ca5e844111f229e409a91ab182b1cb478a48f9a972043408a81ef0c82163c2c9858100aa18f48ea85c91a6a52f40448435079e0f641eb878d0866509c03687570e5252fc6da8d5f045e0864843879f260223e46318c5b18ca31bc6338c5f038e14d49554c139836306460b8c13183a305429a8c37038e530247cc089039223e461d8c451882313461a8c370a6a530633f8df2a97f1b143a68659026a4982a5ec1ef086618f4791c5f507fe39a269ac1ef086a0f3c1ec878d284e037406f8191031a17ac01880330a560ac4792848c91f33c8c0cf88e911ea23b447c8d3511e53a6e0e48e9b02bd52e60f794b8a9770b9c18e54b980aa021c2718640a96f21143ea54b58226077410a4f0b82123c2a6d0c0511b4152ce0288156a963044c10a54af8a8e111c258510d8cf2443440f887f0d5552b67e0849b2957004c00c8df29e7b12f479e54598d9e51622a2c5450ddd52a6882828aa94f1e3439654a58c1e17c2754c0611d520972a51c5330abd5286030825ca93f053481b549d8a921432a4dc9ff121941063ac904090e7181c0b987fd10e5526634e8de2a92f044c10754958b5a48eaa49c2710ee65246328868ca91f356c2ca548d852e3c42a45c6f50d8952261fe8432a9030f5ca40548787ae094ca4054858a1617baa41c3951b9d52061ca8f6ca8ff042c29b8deea8fb0184a03547b8b663fb2a3cc67f0cf233d28dfc2e9237d51de36890f29e8f076c0c64e759e8e39d414c4ea182163a82703c1df1c0d3a1e0328e86a8eb042c18c855f10ca20c2a39c03d023e0664080942b82e650ac03c54718a224692a37c1d70b42500a887c541221d51b629a85a3221d51ae04a830301e951a629d843d0931519e08f81c702e508c615882310d85519631581cd233d518e09591e68fcb00f43f25461839e0582a2fc4210f1d517621c84b728b7161423053f98e024fe2a2cc64b0d89515e6e98728a8ab1bcc3624ec79d8e227aa29c4752111514608180789d8f44ac451922511690f9e1f384168b5303e4763456f823a15bc2d4544f830651361ea83c69c5b150c10d8e2ca89708e48f1544988ea166aa23c10103ea385c03c544180e201bca1dc74d28171d141c754018b5a3f8a9fec5a711193f2e1e98fcaa7f301cc038868e9f9f1b4c7e753dd8daa11ec85f51ff87b247fa88cc535223140e61769038a7131b34a0052058dba48127fec6db1ff935f60f68d7ca2fb0f4c8be516781fa459a860c6d121814b9e36e92e6a65f0f44a0551538246479270ac0671c29442e03391529e47010c7914dbd8ed636f2716c67f1c5a442a74ec4cd008201e2446d119098236244468017000a3a72928c0531b8d0c86197832101e93f6e7ed8640a453017c6d48152a44f093c8a8512380a2021a811c3dd20451c363b7870d0f49404636a938c9d2319ac97490b89bb30f743c74a6b80be122a468c30120e5100e201840101e922fe307863c917b0d3c1a687732242192425190b9265e29e245dc0a7244d05e666a8ca1180a3a4465a40e98eaa1b5489186d5117603a41f080b3049e4942074c8bb0daa1d5487994370e4a1b845358179090203a20bcc8bf119a376446888bd0eba48a2074c6d5117603a484e872d0672175431c8641040235fa074c8bb287a1b549749389286e05e4240942f0ce619ac3a5874d0e8a166c0a28e45006e01bc07480eb08220fc2722c091012e14b20bcc89502f132fe04980970be905e60bc8a6b8daa3d6a0d8c1b10f1d05e6325817911761b54974943d286e11c49ee857d0302176628285f487e339141c6417982f21b5433692e911764e2465f93fd09fe50ec1588aef202622ec36a92e9287a50dc23893dd0bb2065c3aa861b202204bc091812d0ea20dec1c28c7b1a0e331c66f8d0519fe33c462381d107e212fc53550118daa4ba445d943708e250f49ee9013202219b40158a7927f235ec0dd872d050641dc99353f989e200ac22985d9026a04dca2080dd20d2221ca2393f91fce2a8aa23cfed15762a846cf8ac4a88b0dd43a8544385064c9a0bcc6d525d222eca1e9389286e11c49ee81790cda00ac9fe84ff2876510695a80f4a7bb00dca0f80930122036407193dca87f09ec1c746fb864e1bec395543d8daa1214518543b864e50e637b872aa86f1b546ef538991761d549c448bb8daa1d546b188baa86b1924a19c77304e24c72a18c10d017150be32684730cd531de07c8c7691771b5445d872ca85b08d471c5327871209dc33692d78e9a1d141c64fcd84d208ca45dc32706723f3499386d50c9619ac3368473090e422411a824325ae4ff4284942d1176376471c88bca85b423c9f6940701ea164c9e9818103c206eaa15c7fd0f8150a6312863a8ec71d743b1542787b608240e14f078daa454432482710d220954783542583da1042348c7730d214cc699a9330a84715d42bc8de4a6634cc401b542183b63792828c1c3037e0494828541f80be055a8edc03702fe4cf212dd1b923b5)) (q (ReplayFast.packedGroup 6 0x4a42a74c19b03ed3f1e1ec8fc6a9cf025404983d30791402604a809307a24022345c76f0ca21a2aa72c32d29c71b6439654e18db23c128bdc48122f63ff297fc76f25fd307e2fa8c1f0bdd537e1e994dd054a47daa6ec03703164cf2a6dc64b00660aa41a98fcf1e4a36642a5818b0a19536604a80971e49485e36e8487242d535e15483d322fa0b8408880b6a9ab0b2440a54d389fe149aa68c30d0d89533e4c9855912bd53360899068a99708d414a54c98ea61d5c2ea54c78bd635e20b1c11d02c5531610d82628e6f1cdc1ab472f8e5e197aa61c32d1dc95306423883ca26b03fca348513226952fe0ea9402a97b041474e54b98a26441aa56c13b13a5517634e8998a863248c11c899a864f0c9c1368292a8332344392498b809651724c0c98113162652a0ac77307254e460ed884a9147194438086c48e3f1c7c4c688a3132244ac4c986a327221de29f5d11107254e463b08974a6bf1d5c6b15351881e05aa995c27120071c043289002a5471d5c808c38b071e07a49fb816aa0071dbc3464dbd87b20ffc7e34d558bea46b42f749398472432245ec6e10e351a2e380868a914b015c05e48a39bba434c0f686f9114a228c138840d0d1e153495180f48e3f1c7c32486db0cd611c492294328eff1c048e2471f8c92228c452871f132624e445e84a3207e25d43b08fd512ce11ec2bc90030cdd1c7e49c9391202226444ab864921ae36f43bf85ad12ea1b844b385690e3e31bc482858708a6145c9a8866e927340444c889570c9225242ab9201120a355435489931b7a471c370935f127135563249201120a255c80889911292155c9958993238e355449c532b92ae40444c889490aae1dd42eb89492656350a9c8d391114a40444c8864927d624e43b7839d13261aa4a0a53918c922294808899127d624e49c8941592921dbc1cd83ff04e222f41c553eb862a48044825391a022255c4c885570e361b849c88dbd9b7a4a729c8c4b313264cac2eb8d42a71312042ca48d18aa22342995c4b3266d4aae380929ca3bb14148ee526183ce5052913c7551ee2149436e9088a3bf12442e4848ca35700ec7434cdb8a6a14e466d518f8c5a07e28bac78d037d440608e81c926553f6e21d84f92202118a7b6c04f28613c8e02f859498df1b749134be78ca24e225c5cc6f17162f9a742c6db0ce5371609281290be134d61cb8f6c98eb1bc47d44c6f833e2f9a633c7590ea131966f389a898af0bd41324c4f8e8e4faa61bc67b295930ae2a191de985303e403c4c27839604243f04c218736306e138828c982b100c3d34bed88b2197a5f4c27f18292f9e5f6819917cd2e2e0ce8c74805307bc01485930c812e260188150970f00bc2464b8580760272570c12102e525861ed81be8f3f421c158422b8a9217ac87c41fd83ca0f047c8402981f608ac0148099284e258402185810c4e104c3cf8ae103de07f440588090fce1f3409f9175013e046c31e8e6b17162e1c28991e717112b86313841301f6258402180291d0a07f24b0c1ef01f608ac01486410b92172c5c28ae103de18f432091d517d2071c0e48c372222258460d4be980762fa260cc5db17052fa62098e6495c303ec115802903de19042e485cb170a18f48ea8ae0970b07bc32085ad0132509c4e38fe313a52e0e2a490f897030adc173831696ff11142464b7ba10e36d2549ce8503f510a6246803302a10e8e1d18d70864300ec03c402981f608ac0f787570c8217242e58593064210a401486d313f6026c3688a9080531d5c07d822b03de19042e485cb0b260c84214878d0c7a47540cf819b032e026461b81e715261b7436f8028952703ec11581ef0c82164c3ab85c90b960c8421486d115252b865bf8b85170510a60cf81ef0c8218f48ea819b032e026486a8d95200210a461b81e7032217ac2958a9392be27f604d890c92c3130460c4429833e10765148d9b14a90c8607d822b03de19042c9858f0b9218f48ea84130eae0c8462b90d50f1e365420e819f032e02640f7862703ce44440c8818d117e17ac0108033023604c4295848d085225845bf8b831702144c81f8ae1092e2ba24b0c19f01f630ac2608c4f0a262582214c9fd01362a4a20ec19f033603ec04c808903de309c6148b7b184630dc29a803b085210746108be905d6072c7434c57864207bc32085930b9216b431e91d501f608ac62b4029805231660c6881d8042207262bcc571fc625fa62bc5f9033e066c0cb81ef117e315c61b89451b8a251a62bc615117e063c01980210da2463a61bcc27185213045bd43218eba07bc7ed402983ce024c36e86df186e12340148033064130de0f38093003a0084190c18f0c1a0c8408c83f5086130ae74d8c1a983f079c0c64c1d905e393260bc061006e11cca504c1587020ddc219422b83de1d5ca5c80dd022a08ac0b5839b069e00c421a843307ae0f641c2838127ee0a34609c667294108ae1cd822a91f32f345e38ec917951e7e08e879e903b00cc246439197a22f0c5e48391179508ae0f794b90c8201542e4810d0b2618f408a86271a6a08ac2098be3208e3a6a3cfc1c9033e010ca0c81fa8457022402a94b9021a04540f7863d0c8247542e4858f0b2634d421a83cf07b20f5c3c68433284e01b43ab88f90236005460a879f0456357c111881d1826047c62d481d8016022460e479fa4c2) (q (ReplayFast.packedGroup 6 0x3edc5e94f2980e622bc07a904d06120bfc5e58bc91e522f32301c2f70a6215342a386ed17ba2f645eb84d9020a3e6c3018562a583041474351658d0e44362a784b09f47131c33d8fa29f13045c7554eeb8a6610ec27c4d8f84fe55345e646ab84fe10ca1c8c26305130a045e7426397be044c5e486ab07222f6c6b9826317aa13847c48d8f20d22f2c0128039178e53b410f828884c70e445ed8eeb17ba35cc5e986ab17922f7c45781130cf612e421c85410936213c7148df510be38bc5e5830704c62f04755854b17b22f5caa98bcd02161eee38c94a284c72f245ef867b07222f6c6b98bd3097210e47758bdd0a82126c4278df5109a362413180151e050e465ec910d0d562f245ef88af022601b4aa78bd50a9e3e245e587bb01ea077c0ed83908f771aac5e48bdf06022f3408587192a72087c1778bd3178e53b402682b52a92459411e4289a1fe19d471788170f762f3c11e828929dd1aae355910d9ae62f6c02a8bdf0226021c26f8bd92a9e2f52355cbdf17922f845e992c10d562f6c267953922191aae5f092c117a62f7c5e486ab221a132c5ec55698eea175a355cbdf022641a42708bd90d562f52960cbdf0e2a5552886cbc729da4432356d2c10d5945be25984d3095610fc5e94f898a9e044c0368095218e0c1c5e880f51d560bd40f081db17822f748238f890fee37d48b795689f133e245ed84e11b1e009498d47f583aa019c3fa8e2b02ce38ec00a82608feb003c00887f4a45b1c5c916556faade2f029fac12d27e955be1c08bd09bff37fc03c556d97ae52bc5ea4e838a6e3a0aab5c1ed0f421afc2fa8624aad354e45e3556780da045407a556583960bac4415563811a0bc471550439d8a410a8e3cbcf06ee2f02775c06d022635cc0f0863717a652c48e38bd517b210e429a84b517be22bc355855101ea0b94183830b17963bac5e451c789c23c9c8e385d6aac304ac0b5555f897e2f7aaaec49b2ab719ec5ef55598a722f82aabc10500f11aaeaa78bdb1ae62f4c21c8be103e21c4c5e682850d55553e45781132a9601b429a806b2aae004c00c843d17ae5564aa7854b2ab619ec5e4830b01ea07140f081df17ba2f44314919b2aa9556e089954b00da14d424e85a30b3e2f045ee81dd2222388c4688f4117860c2c5e68bd103a22f240859116aaaf555caaccbe103e25552aabc1132a9614d4aa7849b093219ec2d1859f17922f045ee830b03ba1544711554f915e044caa5806d0a6a213c7148df510be555caa98bcd2a9e5542aabce2910be552c29a855117ba18a4aa89555979a554e1448bceaaa3042c38c8562aa9f18a45ee81e101ea0b94183830b17962f2410f867b04c155360f88bdeaa97130425e84b516f22f6c6b98bd2aa930ad418c554786ee2f3a355c67717a653b425c903b25821aaaaa2d36f17a9550e0ed8bc4aa830dc45e74df380d21f846f98859003213ea8b6c08d22d936766ce8264aa7f042c17b84c1185554f64578bde9e5319e4717881f10763ca4a9dc53917b1438e38a867905d254ec008826121c6207aa9dc2e900d21f7c43c86e8aa730a1c5e7553786e62f3a7bac00300223dd27cdc08f0a6601ea6eac533110b36045eb48779c062f02300c7910c4507c6a9b90390cee12fc176853503e2126c42788791f3507c638b82ed021619dc25f853500d6004c0f8849d109e38a443b887910be38ac35686ed0ac60fac3018dd483e3004c38b82ed021619dc25f853500d607c442f88851c56158c37686010eca0fac3cc41f180261c5c176810b0cee12fc29a806b10fa1ab47cd883b11021f8442d856303e218042db8632aa6f0bb441488811f35415e5e682ed021613046158bc920ae09e613c8bcea0af2f345ef867709821c5c29a810b178e00fc03c90570f8e1f2443b88650d5a48942b155358a6a2f62a96c7172a590ede1db83e11b69029e1f080a7038554ce36b90c2aa631dc4204952f8de61e9225dc4bb174e130469144bb896a12ec5d94c2d86c6373c02e815297172e2c6165221a44229eaa96c10b1c31543e08081f4a17b0f4ca8748fba17a25c2472c90111ca04ec47d4c51aa5a314428a8bd8aa5b145c2888bd6aa57041477794a295cf2b9c5a955298a6a18bc25e8562aa4f06cca91552580c21242730c0f91cc1548e02b8158aa431444a51951f90ba547642a84f8aa37017c0ac54a38a22528a016c02d05c1546608284d71dde158aa8bce510abd545617986eaa9231bc4a48551382ce442ca88c0170931543e6cc81e5078942f685e8924aa1b15ac2ef550b82620632a84d00107b60552698c11500aa021a5d4c4c1096a2ea2697c4cb1a5d2ed65da84c71a6154160a69504aa0f09c4149550587be4ccaa81c097012a024c1e6874f0be939161298d3491671b6c72248af915e22caa79c5ad0c8122bea79809529b222ba5f3c5c90c8122be4548be70d3222ba722c4811c8947fe36e91fea9eb1d5c80a402d803e00b4a7a55018b92165aa7fc6cd1bbd22cea7994d911521a8c45954fd84ee4d12a7dc3d7290553e613890a0a9ef17e486554f5865a0972a09c0e701c6025c04994129ac71b7c6b154f3a25622da43fc03b0d5e30a443f87c89e7f3cfc363515d898e4572a78c6db2131470e3a491c2a9df0ad45e654ed978e19745e954eb812a024c20492d2a143039c0728097012a4282948c7730ca2) (ReplayFast.packedGroup 6 0x2f54aa38bc90cfe04ac5e1808b018a07443da46898a8614fcab646838ee604bc0968b650ca21d42211c6830d121d42062c0c510722f341759548865f00cc8b2417782c2362ca3440c597920bbc5e582f517a203141e0842305ee2f8403d817717ba1e84ab5857d0c4905de5e482ef17960bdc5f086bf17ae0bd45e880c507822f0c1d482e9179a01ec01582e50846559c5bc802720ee2f1406a811b006617740bb87ff100a1f0c42c84fb001210f45ea931b09661fd2062cbc905d22f3403d802b05ca108cab38b7905ea2f440139077178a03d45ec82ef17960bdc5f080d5018a00cc0188b651b6a0cbc7f4834f0f421e743808bdd025e44345e093fd17a9108e5e48bd905de2f2c1748bcd05ea2f4417b8be1018a0b9408d807b16ca15445ee932d28c2381c208834f178a104c21186bd0c5a4fdc1c28e9b1781518617b8be10a962f5c2a78bd5087a15445ee8bd905de2f2c17a8bd101aa046c1d483c1178605dc3ff8e292abe5572996c2f70e0e2f823cec79d265950760eb81d317822f0c095910b80f605aa83ec1cd1d05180e33c82f704c2207c432883b0c05411e33f849a9f4321445e987db00f62d946288bd52a5251b438b8bc117c21aec0b58bcf069e04bca0e4c51888e151c03984b30c5e16b403d8bdf09de554429c8be1221a1c1404280f4910b1f6c5eb8c510a661572436c54f00f60c04a9e9566902f0ba41c88bc5020e153c0e4806909c2205c33a84ab20263c9c21b843f17ae2f745e9908120be20f48d28bde902f0ba4083821b04c2205c6fa881310da2f7429b90ef011e2212436c54f1b0247542548bd717a610dca388bde8feb040403c43ef85e60a6a13cd10b0931032e5ef8f17088e10fc5e98bd90a523144265894080f7032c5bc807b096621b4a308bd4819701ec5ec886d17aa03c426b84cd29d901ee5ec87db00f614dc5ee80cb2a862de2065cbd900f614cc5eb886d17aa032c5ed826389c23602065cbd900f614dc5ee81ed17a207ac5e081e1178a079c82387db0c5e3e8474d407b97b21f6c13c8bc9038a0fbc1318bc500f62de406587f517a207a40f281ed1782411c5ee862d2a3e2f6c2d0816702c20bdc3fc886f10f617146f0907caa3f01ec5bc886d17aa1384a30c0f101ba51823facbd90fb60fbc03d87f516f153be2709461895246ee01280869f431054aaa47f584f22f245ec87db0196071417a87b481972f643ed886d17aa09e45e480f1011e022c0658bd71786111c0f181e503ce2f045e88bdd0fea168425484e117b501ee5ec87db00f6022c001800f1786078c0f28bc117a246ec7cb407b84c62f145ec87db07de09e45e481c52a8601ec5ee82f505d218b403f87c5101a105c0fd4d9190ca1572131cbd90fb60fbc13c8bc9038a098c0ed81df16f22f0c5e8808b05ea01ea3edc10502121f6a1f7c67510da2f545ec83ef16f20e445e28d9109be13845e98bdb0c5e21b45ea94af17b22f5c628843b1dd3547c2ae4d9190da2f5407884ae87df19d44368bd5038a03c41f78ee90956404c21f8bd717a6023c6c843ef84f22f2417a8bd12ae20fba774c6751dd22f6c5ef94610006553a774c86d17aa071426e8bd300823a1c04794ee9b230104743486d84f22f246c88bc103d22f4417a8bd903ba2f140848ee916f2130429a87af0cfe2f845ec8d91178207745e281090a6a078c5e1808b038a09e45e4806903d22f4417a888310b607ac5ee862d1dd22de4260855d0a1e3a0c38880d710da03c407786750e1e1e4430485db0bba2f5c74390f900822f4a774c279179201a45ec8d91178207745e281090a6a078c5e1808b038a07a45e882f51c5638ec7748fa0a10712d479d4ee997b214d46c88bc103c62f0c04581c504f22f2403481dd178a04240f48bd105ea035c4368e2b1c5207ac5ee80f101de12cc74187111dd22f6c2cf907d093a420c3c886750e1e2f826c8cbd90a6a09e45e481c51b222f1408495530b4e2f740f681e717a22f0c82382f501163852774c4b309c62f7c7748bd29f4309e45e480dd20d23e82aa9cbd91b222f14084853504f22f2403481c52aea2f440f28bc3011655dcaa98e2b1c52557c24e555384f22f241748bcd17b236445e2853502122234aa9557784f2556c5e4557597b236445e28535021209e45e482f52ab61fd26c8cbd90a6a09e45e4826303b607840ef8b7917862f745e881050b4e3642aa9d55316f155ce2578bd49f433e845e355719c0201faa30c2791792550c5ee84db00fe1efc3e187ef20fe2f440f481e517822f0c2d0904728c1553e13c8bc900d20714708808b1786078c43b554384f22f240e281eb03da2f0473f8bd0a9df52bc5eb4e1f89b2387a757c10702061f6e5e2839116f10fb617694ee84f309e45e387db05122de401f810300ee1efc3f783ef179e0ddc5ef8bc11d5e0fb4aa18bc287df07a40f283ef17815526aa08bd09c3f14dc74348f98ff2214424e483585122de23edc83917990fb641c83ec87df383c5e143edaa922f845bc810117a2071407880ef179a0bac20a83ef1c3e1e4441a882f07da3aec18e83a905661c446af870f17961a1c1d68bd511f22f0c3ed81e717b955265bc810117a220e45e687151c9a20b413c87c31cf22f1a41cc27d179d0fbe080841510720fba3edc101038a131c2d385410fb60bac13b8bcca9df1c5418e54ed97b6))))) (q (q (q (ReplayFast.packedGroup 6 0xba45ef808f019a00445eb84470a8e208c5ed84d52aa2217c71d8ef104c1208e047826317ad18061c88bc500f6189c3168bdd0c02023c0458bd7178615242f5861c8c030e445e281c92a720e445e2862f17b618b45ee86271d5e2f7c5e3821b0c022f548ea854d09c212a42e887158892166a300c5350cf6445a2a2c535096a3b9a27dcbcd0e323abc27d822104522f1c7c78bca89f7151c5eb854d17ba153c5f08eaf004e14fc41a84d909f514fe0eb81d92add13ee032808f05da14c49168e8720be00e421f8d8487d720e42a68bcd096210fc5e98041088e2f5c1f58bdb09ae54ac1f6c71917bd0fae8ea8f2917a652bc0208bd717be20e45e687192a5509f617487c31c76180212fcbc103aa21da109c16b178104ce013910a818b01ec038946b17961f1c41787bf1102019445780f51d2a0c2c1848bcd17c22f4475787150a7e3efc1f683eb2a29009e12f8bd52a6a2f64341821304fa2f2412f8bd509f62f040628027178a07246c5402784be2f5413e8bc92a9600ac013854517c204cc5ee88d1179a0e445bc955b237d15165ec825f17aa09f45e4867f0d06084c27d8bc1018a30ac0e48bc50722208a109c68304be2f5427d8bc10b462f6c13e8bc902662f744368bc3004e00ac2a281c903aa2f145e883910c6e236c5bc8be104262f64a9f8bcd20e6109c87e42138c6e037c0798eb31af210040c082128a8b097c5ea827d179215145f08f972ab6031413e87b5179115162a2827d1792097c5ea80c50cfe1ed412f8bd504fa2f2433f86e102662f744368bc3004e00ac03d808d011e22b45e58bd70a9217ac07a8e690d821a522a2c27d179204cc5ee886d1786097c5ea807b01e61514046808f17962f5c18385eb17c21894360867f0d2a22b22a2c27d179213ec5e08067018a38ac71d8d8f17c20c1c2a24d8f84be2f54062867f04c909f65ec868309f62f04062811b04fa2de41c88bc50392363c5f08f971c29363e12f8d8f17a909f627d8bc117b21a0c062811b04fa38540ea954891b715443d08eb285031524a63427d84be2f54260813317ba21b45e1803300f6023c0018bd700f215242f5850d0f92187428788650c4e1572099cdf3179209f427d8bc103ae097c5ea85a710da2f0c0998131018a046c5b2868302ce02340478bcb17ae1b041c1875084fb1a0c5e8827d04be2f5408d84fb1782075c2d3886d178604c406281671f2e2f841c687710f26236a13ec25f17aa046c27d8bc11e061fe44288df31792075c2d380c504fa0a045e684991d5e004c0b3428185022f7c2638b789be71a0c6f94f97811a023c5e586bf17ad37ce27d8bc103ae097c5ea85a7018a362eaad8c2b9f8252ac24f48858d9a1cb2436c683011613ec5e081cf018a019c43680d71b123eba436c25f1b1520ee3d08e6885130a245e447f780821f6ca95855f17ae143c87444238f8a01fa197c3c11795097e27d8bc100ce031408d803304be14c42a685470a9e2f745eb8bd917c2075c04787db0fc2059c43285a117b60cbc25684b309ba2f4c5ef871329450cbe12f854d17ba13ec5e0853103ae2f643ed811b018a151c5eb808f02ce019c3f088650fbe21e42a78be101c2008433a84a5010e2de45ef84d90e26158c2ff86ec84bf00cc25484b3084636243e2883b16f2097c5e4832f179a3abc03f432f9be654ec197425f90762de42118d890f8a1fdc6fa84b3018a180412f8bcd018e37ca41dc4230ff22194259802b0722137c2708bc517b22f4c5ed862f110a3e845e68df310da556212fc4b3018a097c03c4601a8a2097e003825e884712cc27d8bc1006601ec5b28f9717a24cb406180d303ae07240e78bdd178a2f0c098813308462f2425886010d02416440fcc2b17c118066f98bcd018a00cc03d8b65096219d4340826517c2207c38b88651076158c37686270c01108e1848422a65b13ec5e08faf8236057a7cbc4fb1782046c7cb4f779eea1ed26f9c4fb1782019c06280331eee0bf417f82fb17922f445e581d5011a37cc3418e2a9eef13ec5e080c50236009c015807b01ea559c07b811717b22de45e281c902be38546c480030f8a01e4794c4d917bd108e015802700f603d427d8bc100662d940eb81c9039e2f745e28bc31f5e04c42114e2590722f22197c32f17c1108e21184b09be738ec7788e2e98573ca45ef485997ae19d4a574823aa9630ac5bc45459d2e2f2a27dc4fb2a6e2f4227dd547179201a40958bc3011603140e885450d0613ec298854f0aa2152c3f08bd517ba2f5c42c85dd1c4913ee2a2868302562f0c0e895471792022c097812d018a01ec5b284fb0cea1a045ea8f771796208c35f8bdd17ae15042ee8df29eef031410f8f7690471af435f87510bea53b227dc5450d0604ac5e19547179200cc99684fb28e22f5a27dc0330a8a51848868bd50d0604ac5e1808b018a0744aa38bc900d204b4097932d0fc2216421e806900f62d9427d85db29da1d4435e8822a9db1e6c31254618a8a1a0c0958bc3011603140e89547179201a4019932d0fc221645ee94ed17ae177427d843d28c153b65e1947180d21afc411c823179551868868bd4a65b44346c5d53517a91a2629b8bd88a8b1514341c7db17b115165f0868302562f0c04580c503a2551c5e480690d121f7c43c8d8b17ba1514703c67917bd15163c980c50a89362e34480331e56) (ReplayFast.packedGroup 6 0x1806212859709e20a54300838d0ee61dc4a5784ed110e254c4a389491b3e250a300c74306960d3c7b9819307b6070a29fc34b208913ee27d938b12cd13ee2de91f2884b1d1c3a7838c87db0f6c7f84331866210b21f5c6cd1fea2dfc361417780e205da18cc7cb0f7e20a44458c290aae0c621c8c2ef22d90dd63ac8dd886db11d42ce432f87be3f62185c7e7027d0c0e2d9928485ef07b4311427d8da60aa4364426f806e196415782618a0a3d8212bc257029e0da2110c3d51f19086e586879484271d343a2838a83e30c3483a41a580da138c9f640cb820e032a099c0511ed5036e06d8cc10572327a06dc2bb056e327206ac1091ed1033636f852e819346c483391b315a9031602d9406814f1c3c2a586c880f704049fe401180f600447124027a0f2029c81a4011979e009c5ef801116f2031407b80c9178e39e43df8e0d05ea2f4406a80e116ca0dd41b694c51f4619d4aa240c9804e0ba41418bcc80f72f3401382eb17a20ba4aa08bc8804f009c06981331782031407b801116f201ec7018bc880f72f64a9a8bd500222de429b853917ba2f8434383ea804f009c5e495410199009e0138bc704363bb40644027819a04cc5e080c501ee00445bc8065004e104c06487bf0f8a01ec4068bc50392543c441808b0349032606280f700222de403b826f0006084a03dc425179d009e0f88bcd019a04cc5e080c501be00445bc807b0192084c0e781d703922f0c5ee8bc520b209bc3df87c91c1a21940138bd52a7e2f843d084111d2e0cba013c0c502662f040e48bc520b2075c5ee81cf1786038406d80d900222de4013822104c22f4c1f687f684c3018421f80370432098433a8ef2844303140998bc103922f1482c81d717ba00445bc84cd09ae08845e9426f818a04cc5e081c9178a41640eb8bdd01ee00445bc8e9d00fe2f4caa584d717aa08868ea8bda842707c45e681331782031407b80e100222de403288831c5638448b587bf1c76001c03f82610966125c33a9572819304cc5e080c501ee00445bc80c91c0507c60998bc1018a03dc0088b79022e1a4c5e240cd82662f045e881d5018a03dc06d801116f2009c0668bc903e20234047800f17962f5c114821317a651f41108bc684bf18dc140422182be380473c421383e2003c00181331782075406280f700222de45ec84cd211601e20f8c1331782075406280f700222de403288830f7e2f640f894bd17a507c60998bc103aa00445bc80c501ee036c06c802716ca2f3c1b7837902ee2f1c01f8f291d0d05de1109042819b04cc5e08bd103aa031407b80111cfe2de2062c0cd17aa03140bb854d283a2f720bbc0cd17aa03140998bc103aa2f4403d81cf1786024c03981d717ba3d0440f40c597b205dc0668bd5042603145e482e900222de475781f117a601042668e871eea023c42c41f184de2f2c04a8177019a2f540398213018a2f24174801116f23abc032807b087e07c4715808f17ae151c07a830717c2097c33a8f7504eb12cc6c0425f818a2f2470388ac83e303345ea825f0952097c0668bd50a8e2f5c04784ad0cea07c2137c177042603145e48eaf1bed097e0088b79042603145e484b304f907c60bb8213018a2f241748eaf0f6905de5ec868917ba084c0628bc905d23abc0088b790266097c5e880cd17aa01cc29c853317c22f5c04b8f40819b2f6410980c517920ba40088b791d5e130429a955b0f5d0316109830f00222de40bb830b17c22f64062905717a90316066817704262f641818bcb1d5e00445bc8bdf09b207c41378bc720260312066c17706162f841098bd90e2e14e41818bcb011a0c245e882e501ca01c4757801116f212cc0f88bc7044255345ea8bdf019a2f7413a83ea819b00445bc8065004e076470f88830072216c06641f1807e01e43df8e3d20790316110821300222de40bb830306160b9407980e500e2009c5eb80c51f562f4c0308037088a1b2a0bbcbd900e2084c187801116f201ec5ef88af09b203d427d8bd503e22f842a8854b17ba2f5c29f91c70b4e05dca34800510a21f2414442dd80821334a95421384262f32144c4c12aad084e5ef8e25042622bc03d86790cf62f845ea821f86020b72109c21300222de40398bd5098e01c45e48683043e2f1c1418bce843f531401f8dfe8427084c5f088af00222de403d828907222f2434782f7043e1f5c07a8bcb0d060bfc0468e2f17a238ec300813317820754a9d8f768c0300445bc84d309b62f4c5ed91d52a7641fc5ee439184e20a26712821317c200445bc807b05ee087c3eb8bcb0d0638bc70687bf07222f542a18288872300445bc916f002201fc5bc421f85ee00445bc85310d060a245ea854d0a8e2f645ee8bd70e2613647cd860303a6076410f8bc317a22f2c1e0906d04362f1a144c4c70f5d084e457801116f201ec1808bd901ea1f6c298854f0a962f545eb8e8d109e37d4617803f178e09dc5e480111f462de2066c037087e111c5e98bd70996528a065c2ed1c550046aaa8bd90512009c03d821305d23abc5ef8391178a07240088bd50a6a12fc61b40118c020e445e281c917be3abc0088bdb09c237545e790e3050e2f8440b8bc6802300441c88bc503920ba40348bdf0e323abc457806d09aa3a0c5ee80cb010a137c06685390a662f845eb8f4118a22f4460e8862819b0ba40348d688023)) (q (ReplayFast.packedGroup 6 0x1045e3505f821254a25d4c4bf17512e0607e8b80a0b30724a875057820601fa750c5391d4122ee1ed88baa0a714ec8a04eeb8a223baa72dc41f1cb5410636f923881a701b40694ff18a6a420a6dec6df06e9095e1ee825698270e6c6de4227844e304a614c03b18513f662cf910e9f830664a334faf8d9a51523b1c7910ec5096e3ba825a9beb1b646fa4b2d83662cb2597c1a9165d3d6e3678f5a98eb1b3463a419583c606527d5cda927d13e8e03692509f430f548ed4f9b869e4fda76dc6cd27e11dae3b5868c8ebb008476d425b8eba096a6fac3d9276516c66fa85b09f2f0d349804479814a11e238ac43f0e292af65528abd0bfe2aca7c7d17128053e2e6c0852a9eef043c7da4f75821e4642300c5eb0c01371e02e8dc69ed703eca744e7182a2055402f901a970b0adc5c24e1b80b61104290848c9a370be47384bad883e1e3a5d5c0fd1c3602725d2c747237912ee5d584bb098a12f425b8ba497572eb468d84d109922eaa68dcd1b09ae2e8a7b4c14b028a194a7a9c6db08ee149a79cc5b31b55396e1dc8e5a9e531ce41d84f21a6c6177a78fc6d926bd3c1e1cd8d689de30f6c19a820508693bb637c91c49dcf13bc77984ec9cfb078473e4eaf87c2538274ec771262a0d2c20492409d2b05bc2f04e91826e4e0a746cd811d713a0e138926c9cff0fa49394e798dbe48ca725c1e503212fb634d864517d93896783917286630f641984e1f8276068270ac489091e016c2954e118472409a60ace1101ea186460a4e118c2e3d7a703c09b0585380e3808fa90d961b4c6af4e018ee20e2c9a8838e9bff192c0748477227937f62828d550afa054c02f8057218137de36486c3060e1c3a6facdf50b724f326fac9430b6625126f9d4190e59259e8fa935d12cd375608b821486b70cfc1ad4d9f86c61d243c14d8f8c8a429a6c5c3ff0d2535a65ee87a69a970fe45ee93289a331b3c3394cc18a6a157a64fc04708c252dc04f47378e6e198264ec2610e961762617c2130d192fde75e8f1e803b00745fb8c2f07b60e6c62846a58d4a1a8c56c4adda70e2a7c22c8adc98a30cd421a4bfb80ba0a4200ec30d03da1e845fd8c2f07b6070c3d081ed0aa2188c039807107b61e84186855122c230ac00e84350e4630de3b98f20803b00740928895072a2f9c0ab4c2f861a07b43d08bfb0aa210440c186249857405478a488d8a6a223260ec1c903ed2fee0df896122852fde3d081ed061a15447a0904d012625847a247238e461e3a5fac74d069e0d3485c913c97e3008c0a84be18aea14146aa859a8e171dbc309870b0f452f7e23b8e8497bb10bc21688d10f492f6e04c82b717e92e3601d8045008e2e325eccf7b09512f5e011803102a52f5606f8f5297a7288c50c845d14352f46479896b0276247a5e7c10f01752f369f7877a97971bcc8e240d38226431a063c5c310ce21ac423880b0932034c06381f69793197403e913908c92f1e26894651c2e1fd25e2cf0b1bfa3bea3f2c11f0fc92f0e29e9052978306fc02b81bc96ff017402c81c096f30f4c15494db1e8649f25b2c6d324d52d761a1904127552d4636c8f8c967704940c74b2f824a076c0c74b2d821e2c9e02b80b696133dec2564a318d920b842a590fa91b72c345a740c9819246dc46d86a70d422d4246dd1b711b62d5a4c2c61126f525ce368914691b7196c8db8b5c915b00d415883072341225e2828f5890ef1b64a99486d8c3607b46ee48598dfe19ba427c6d305520f4c17048398ab21c6a41ac5772865208e74892e90dfe42e4518481f8db249da37bc6f71e710da61ee934706d1205e241859a8fef0f5ca40805d29051f6e08882928f6b1d844b947af87c206f23cacce319960eb463f46b987ba092c69a46ab8dbe0b6435f852a8d270f5c1a19481072a392c216440f8c2a103c3d34689806600940a842b5812e152483840db81b62fec5f882b517ed1a0e3c6842c8c7717ec5934603961217fc596451f965e2c2c59d42298452049428f818f0326076c2f2c3cf085d147e11483db035210ba114c6030452147c1c486ab0a7f076ca4b451f84520e241ed827f085908a63c084250a3e180c341853f071a1dc4114863b0a96260495e84f10f02147c2d686030d0614fc1c68773084a174c2cd85d708ea05b434485e5130e1e044c4851f0b5a49244c2468992ea25ec85489548453180c3c0838900e210946f290310452175c2e9859b08fa501a341c6030f02109407881db085e0f6c1e781930c7700cc28685d72892174a301c60303ce076c31e460387da063c0c8834f079e40c41c6842f085a1cf435c8f728a3f13c4212851f0b32180c1f6863b031e0d3c1c687730ee252bc277888712a6251c4a289430c0a543231dc1e703b618ea301c4250a3e16643c08601219626043418603038a076c34484fb89f6264c4b785af12f91a265dc8c711a4e314c6a48c95023a040473b46838a62152c2a384e5110e2bbc44b8bb918e234646a58c531a8204740ea82f9020a3852301c38900e2180c1e7903128d60cd421646039bca0644019834f07b614341c686d11f1518060f393768a3f147c1c4807107da18e432081e70a92082c0c8946b2061147e278851f1aca13b444389471292354c4a2451f888205b404b84f1071201c4212851f0a42165c300806114f20e343b994af09da221c4a38fc31285) (q (ReplayFast.packedGroup 6 0xd140a84ebd80da3af2920c60f0c714846a568aa0a3af183c3d1517980da4ef28afc06d04824e7c32b8ccca2ab1804361514b8cae5272893c6cd184944863c69508a237292c2d98a48a2331b4c3c74ec7a842070a727c06d0122548c01b8d5b181711bc2ca48b5965a06cc0a88155025208b2455c3c103210a6602282b9043a0274727829881d71dcc25840738b4e302a038c06d02924f52037d3f502d501b689588b501d6446ca2080eb00e201bc93683e500da0cdc0398691115538c621c8460986f10e4716406d80e201b445a829291b31b4480048b987360a4a45ac39b01d522c61ed8e30915722d445888b9248622aa46bcd892231233611a91c091370f548af40ed824203b244ac535093103b62ed817281d703b444d80eb112a16b446640ed912a03b444dc89b1169234e2d68588913f1d3c2cd40ed8b5a481a075c0eb113e3b1c07588950b9e22d2075c0ed112a16b407591271fda2362075c0eb0ede448446985ad2476235a076d401112903ae03880730d1e03b40758c3691ab094c8e048cd9fc6235244dc39f1135227e89588cc912b227c44a5109829a1672500c3e105b5229e1f080b30dbe0b8a44fc07300da13b244dc89500e601b444f889b1d8e17242759021116a225444f889b08f6229c8f488ab27f201c403792af1401227e810889e9fe707340fb489f916a486444f4fb38e9e0d927a2c3e507113bf623d8f5a9d87194438086949ca30f447a44e3f8da63fcc7fd4e278aea2bea6a5c75107861e7a1fcc3cf07f24cec6a54bb79ace1b12201c4031ad12ea65d48bb7229634ca711c0c90cc92ec636186c9060e1e7a5d4d15517522ec2710c6db22f1222e289888a80f7342c67a854119ea324c6808c6d00f62e6a669c9b31d7220525fcc093242116f62de8c0302162fe22dec0fd01fe334a2ddc5bd0b7534e621f84df01c212a2697c4b91a5d09e66948d39096a350a009d513002609e25f5c089011e2faa70cc08b1c41368e2f38549089923e647c81609a9b038c80484109a07150c24e46ed8a720bb438b86ec99bb0f4c1e24cdb8a66144c2ae8e51014133662e4859c99a3356c2cd4ccd8ea233162be857b006d330e684871719a932fe29c87170ac5327632081e10c7131ce2d9924898c709f42a58fce98bb03c42864b2596962c942d78b0298ab31540e381cf18b931566398c5498c31b4c32c82a70d8930562d9896c981f15f409a47bb8216132c3dd4c0b9fe23ecc7c94be3812a475a5d5c08b1d852d162d090f0877f07941df950a961f2c3c5a248218bfa17ec55845bd8b7e16f44fb47bd80aa124235bca15142e379c50943098cae142c3654039807238fc08981df00da05b4107820d061210041fd8e2301ea32fc3a594f917491006284924086131004a5290970e8e30520dac2b71041036e47a813b124100e608981df00da05b46d18c9d21fa3d1404b850b01ea07c41848039235e17c49e9874b0e9e1b143c686d30f7a483c01b94b31dfa08ca01cc16d1b4601b408990fd1e8a025c0f894590a1632742f38be30e9a1cfc3a286b70cb21944a2f81df0072183ca584039a8be077c036811301ea0b940f89077032e05b46058287296218dc3c78f710e5206d42cb8373026a00dc01c839f010603242d880db181e350c66e8d4d0e2e2eaa605c1df00da044c07a830920ee302c31b936f00da4f0494084e527da1242605c1df0c452f8e0b6806d0226368c7a290fd012e077c07a8be3296210043114bff96c22d8c34b8b5a97c705b46d1806d022643f47a2809703e21b14369878d0f7a32749078e370f12179c0ef80f5061241dc285863722a62f8c1468a7928892f8e2598c9d1eda1ef4907945900da0a1c77e825d0062086488484df198a31846318d0317fe30146058bf3181238645f14c6399aa33646688c6319ae32a466d85a30cf2389a630ccc71986329c6668ccb18c238662d185430cf6389a681c0ff056e3864a9687191a1d33166818c03198a32cc6698d010cf20adc4444f45a1fa077c2f985f50e961b2c18681f10f42504c1048f44a1fb039c28485f30bea3d043a586ca9b47044c036809501a6142492085f30bea3d043a5874f0aea15f42bd89730d861e3436987bd241e00dca5982231b4643f2920c60d0be548e63d288d10f4d48ce01e810100ed48b604682e71c5547d699b895097bb432c1ff839517b9443e396852b0222465a85cc6dd221e4b9c85c51f3872e40da197c74f0aee15e49cf832ea3b717a48d68596a38f1d243a6868ca32f14ac8cb8526a37f0384078820ca37b152c87c4fcd854e19647e651b78ee2183c3d351b3881a1c328d8c65127c546462bc8150816315e40585171a7121d2c7fe516f84d20a42868c70121a145b61f088f6a2d7375c4c4516183ce06427d4c56b02de418c2c4862b1bad2e1e3808fa89023007c5c3423d8f5a204411e51478a9614328a1c32d0925450604882d8a273104417f927aa21f443c3354159806600940ac511787c21e2c3c681132329387e0b78e1ea21f1bfc12c8672a2174b9c9ab50e38192341a6d4c23f049a00da488cda92a35239e4738910a14f25bc47b813b124524a63a6834f26ad239e473813b125102c60588150a10720742cd507f85ea0bc4653507983324ffa83ac3e9212541c65868b3c9ed7071c7b54e038ca2380a68dc1d91a35419e0e39472978f) (ReplayFast.packedGroup 6 0x5b42b489f10dde4d4c39c86e1076e43d227ac09b05860e9c4a5845d1446252c22e879f05850ede1f283b08757026c16183a70e7a291a1d3c7690ea64aac32885e903ce41143a842c381360b0c38086510ede1e8c3d281ed0bd2502482280330ea252743c486c285eb17e486842c381920b0c5488a83151a1d7c1d542c3819222f406483b7058611744fc42c388ba48d455b8ad30ad61cec2c3409b85ea1d2c27a88d301361c04701876a81370bd427a88d30e96159c04d8a87151a2a3c5418a47058629945b290d7074e27ba161ca8b151e2a3434b83a50f1a1b0c36486e1052e4d4c4f7837507c219fa04dc4f50e7a0bd446987410ace0b0c4dc8a97153e2a6c54e86450ad227c43778a670afe27c438486b520d60ac43c7900100460f6c50d80bd01362712377c697246a4d9428886ee937313d44a589b9129613d44e18ab8937311744e189d08aff36fc6da80310afd1cf652789b9149113d627a868b8d16400c6b28e0289eb032427a80c90e7a22f2469c747089a368c7af473d85ea03242b3873d08ba27e491a858715a61cee2d98aaa874b2a2c5468645151e478c11a83a514320cfc39d876715090e961d2836b1b3e04dc46949b988ba26e45294a239572274691a8ab685eb44ac17a479da002286411c86608ddf4d4c9b585de8137026c0b78be48ad31d4c36983750f1e0f842b442f585ea35943778a91151e2a0c54586a307561d7c3458a8c87570eac3bb46ef85ea359434586ee8e7f2bbc3bb46ef85ea274406488bd01921bbc5688acb15ba44da377c56b09e21cf422e8519246a2b048ad85df0b5a4ed217ac2f50e7e1bbc3ce82c3150e2a3c54189ef151a15ac5118a6521ae0e9e2d68a8b1506162409b91e3046a08e41d38a1907ae0daa511ca8b0d2e4d4c8f186e1046a08e436586c714462862161c73f0f3a274439f894b13862a7c4f882c314ce01b454e88c50ed2478c11c8a1b07ae2f72161c73f153a1a5c18a9365246a145c1619353046a08e43708a1b0d961b1c511c3a50e9a1e341b149c388ba1e7e95b915a8f3b1d4c36983750d921e3c32183e10ad22a1c5238a8315162a3450c8a850ad6496a2b4c79d156a2a5c55c8aa5275e15a44e1479d8f3e1e745248a9d14362a5419f89c78ada488a3cec56b08ba270c5298ad1144e1e7455649c3a46a28944e7813b0b1526e691a8a508f3f293c54d8ac914462aa42b5879d867e488a377c2f50e7e032427a873f09121bbc4e8473f8ca21c0436546ef81921cf445e845d199e2f4c64086ef075a34443d086cb0c86197a377c45d14aa3ce452544f59522464c54643b781922b348c98ac885eb0a5c1db84f305ea1d4c3b48dbf23f6421c38486b50d7a17e4158878f0ea20dd41f0833d09ea2a1c523867f943249344e144f593a213d433f8b770ad611743778e9514a51bbe91a8e9514a119fe4e389c5139e15a488e44f58f3a273217ac3b709e60bd45488a8315162a343af92f9075716cc54242f5876e0eac27989d109e6032424482f50e7a13d4524816f1902320c2888c8489eb1174640816f0f3d13ce3b790dc85eb1224064873d117a357c3c8845d1a2234845e98cbd09e613d417a89f913721cfc35a8d2d1e4e347c33f9047259a1bba4fcd13715a126e691a866513f2273c11c83df14491e7e89b8a508e7b34ac54d43ab852e1b4c5c380c907561cf45438a4702de0ed45b48dd914311cf61d586d3170e27443698b8701920a5c244873d0f3e0f744dc473d8192293c0b783b516d2376451143ab8da62e1c064873d150e2a445238a831516270c546856b07c21d7c322878f16d20eac5b749d1956a2a5c55c8ab7275e48d239ec6d3170e274406484890f3e1cf24e8d16d07c2271c4e289d118e6273a3cfc6d3170e1e7c45ecaa123262a723cfc6d308ba1cfe5b8878e8e7b032456589cd07c21e3c39e8b7316e21e9428888bc876f0a5c1f283b70e7e1d4c3b48b7b0da60dd45c3879f150e291c9268a188f3f2dd455a8a97157211743cf4b758f3a2dd45bbca49249a286a5bac45d0f3e294c9268a268f3f48d45288f1114491e76527924d14451cfe1db830507ca0a5c5ba873f056208bc3cf879d255d1e7e97f8789170d1e7618282b10cb208bc064879d0d861e243cf479d8f421e745b48b730bba2dda39fc3e516ea1b4c39f83dd170e26e4957cab5152e2ae455b8e3f88ba48d24dcc9b91c7e49345244e3f8ad604ec9628d2b81922b3456489bd8ebe26f25baca87148e05bc1d9473f8da6122488c873f0d861c040648b7316e214445ba43b7860a0edc3c486d30f3f1dc43cf4bd39a5634842ee8c80937b2aa456685b30eed26e65148a1b17a63ce450e43b7860a12241db82b1046208bc3d087010f3a1d4c95743b787ca0a5c1538e3f0ea61e3c1ba83b7137a3c444dc4e3f891238fc39f86c30f421c04957c0c916e62da45bb8b710bba2ad49d78a969c7f0a9c3c783b722da271490c89c697ef0f4c71f40a580da17640c58fd30a0a1b341e08bf70d8e3d04052852aa5030aa4977827ca1c3121c870859aa4fb49ec1e085d8a4f71b4428282610d8e194478a51dd9fa647743a581fd8a0a09840fe85f2a4ef2a849d88acca4db01b46629485006d49ae307874b0e8a17bc35d91d6a00b0f548025251922608e44a5426f80da12342ec818b04dd27de96489f6a4933af43a8524386a6)))) (q (q (ReplayFast.packedGroup 6 0x1bbe19a89f6874f082c320409b813616b486b86ef15360e9c55091e9153a270e366938c8c2b434c30a89c2813744ac04d83a70dde2a6c5509293271e2a72036c06d19a12a260368be2950f01b45fc440380da100a542c06d19992a0e0368cc487f301b41fc4a7980da371a197c06d065d29c6036923894d301b46d44a6780da42e2529c06d21f92946036910a925301b44944a4f80da3da2526c06d1ad129260368df2948f01b4751485980da2162513c06d17e90ad603682b48ca701b43294a2580da2d7237bc06d0ded031603680c4944701b48214a1f80da51f20f8c06d03e1286603694de93f701b49fd49f980da537237fc06d0dfd27de0368ea493eb01b460b49f180da523a4f7c06d23ed234603688d0904701b441149d180da3e824e7c06d2661272e0369406939301b497d424980da09221fac06d07e9271603693ec938701b495249c180da4d1a4dec06d14f126e6036939e919f01b499a48c580da4cf245ec06d218d1f5e03687d6912f01b483947ab80da41323cfc06d20ed0c8e03683228f3b01b47de478980da3f7a3b5c06d1f751da60368f408e7701b46bf40f580da03d201bc06d006d1cc60368d5a8ddf44ac37746fd8eb2394237cc3d520291bbe4a8921912890e9e4a1912b074d1aae09d89128cff183c94345c1a2220e3227ac1f32701068e56a8a9124ee068c56243a792960e9c55784f515590e9e90c89508607183c7e942c380da4f1204dd12b01360b0c18186ab0dae1bcc282889712e608c43a283052a5d0b0e181809b05862a6c1d385c1075f183c86543a79542299c1d389c50cfe2a640f98aef075d19fe30790d3153a19fc94943a7874e170654c8aa1244a2a521d3c8c50c1e1be2161c2c3074e2bbc37785870e621dec2e043a7959a1dac1d342c38586026a2b5c56b157d1be603687710df91bbe93b845d1512489454245e98eb20f7c80a45bb8ee2475a181d12b060515fe7c885f28607026c181857f154216ec865860f0bd116ee55085bb0bd32bbc5578dab08a636c22ddc60f14e21dc43d383e524aa22fa2bfc57f0b761d8455645bb8afe2a7c2dd909f158516ee2f48a5b0ef50bd63b882f48aff16ec577857e8b77026c2dd894a8cff16b4920457fa476252a181c94b01360c0c54f8aa10d4615fc577877c8aff2a7c2dd8aa08607252c181857f15aa2b749238bcc8aff15fc2e0ca91158a37245574303929617045478ad506062ab22e0c09b129616ec04d8a91248216b49428aae8b775254920456ba44a2aa2161c60f2425068e2ac8d22813744ac04d82c3034616ec2b58a49153627c436b90012146286a2b5c5b103460b0c2b58ab515764a4c7768ab68ad7026c16181a30ad61b5c8ad845329ee3c822ddcc130347026c16186d703462a5c5248a9b15421bbc4f890a31436453c4e2856923d22a722b4c16f21a637742fc83e51e5217821d7c6330bf24a4c8698a9c83470b0c04d85690e7616ec57781a3156a2aec5348ab3075e27220d1c56b0b82068c53889c10ed23a520d1c67f158a274c7d49211034628a233fc56b252619fc3798f7f0bf248bc2ef89cf09e231d233fc9cb15824d2474a45c18cfe2afa2ddc6ef0e76026c16186d7229e16ec55a8abb143e27d49658ab28b77026c16186d7229e15a4377873b0df217042dd90a30ed7480c55f46f98df21b5c8a7876b1452428c4fd476b8ad6456c22992930ed64e544fb476b8dae453c51293491e411be636b8acd240e4e3456443af83e618cc2fc929321a62ada0d1c56b0dae453c37c8a7113a62b140b7915b08a6178c1d781a28df31b5c8a786f9138205bc83187698bf2434c9498a6e8df315ac8ad845325261b5c8a786f902de3a542f185f909e2434c294927915811be64e786f928ae377239ec16d052e0ed233fc9cd02de19fc831473b8586026c036909d0dae1bcc39487390c2a184c75147398de63dfa38ec5f90bbd1bbe04d82c30d571b5c1968c248ad329342b58a4d0586026c37985688cff17ec55442c3a2560b0a17ac06d07fe3c1a161c2f5129619fc56a82c31452304c4fd91c50472478c3808ad28587233c161467f929613d44a745e98b662ab227ac5b124750ede3b88d8a85eb0bd454f8a9b15421a8c3bc876115290ebe04c937c85c31b7c05982e0874f3f8c55442f581360bd41d38ab915761a8c3da8aed0eed0e9e1d383aba65603221d3c56b01360bd41d386d10ee20eac27a8ad30ca22e1c38086c509e20a5c2ef85f90f560f941db83ae89eb15ac27a85688aff2bbc91d4569a3421dc436887a30bf2177c2788e150a4d13d6380921915550eae36883a70ad6409c11a91e915aa29c41d583b720521d9c55743b78ee215ac19f8a290f46453c2fc8e9513a50eae37093530e3a27ec18788a70d56274c04c86b902de3f5c51443a794a6295488d923a85eb2ad41d38ac90da22e1c278856b05ea177a1d3cacd20ca26f21d2c3050462234c5bd439d9eb2452c7d742c387ae0b0a04dc09b06d31b347be42c380da1dc45ee409b81360b0c1d383ab073a2a3c5418a8b151a1a5c322836914ca0e943ce8b6513dd0e963c683a7150e15ac1d2436980da1a5c543816d0126418c2fc91e3253a47ec11a86e107ca50249a99093004200cc09289ef06d228621cec2c30ed213d41db839d14cd0ede27a8a9b01360b0c1d38a9d0c8a2a7c34b8a970756) (ReplayFast.packedGroup 6 0x103a353cbf91346057435391d1115e2fea353c93b0d4e2b3c56486a112952b265648b170b723fb2353c9a317f2057449d88af0d4e47445fdcbe70d9a2922353c6990d4e25325fcc93b17f2096c3bd8907920e25da5facbf512d52fe634c893b12d6096c34c877b17eb16cc4bc49a382ba0da44d14be58dae3b8c23a94c317bb52bc97649a3934626344d1899d13464eb47f649a392761a645ee89a297c7096c3bd4bdd8d3224ec4c7869912763fb45e9c5b712f12f3623589c497970cdca534b2b804202e2567cacf0d422d52587cb0f16552dde8d7854916b92dd68a9838882fb07fc1ed817d16e72f0405c896096e307fc217423184621b1a5b4d00718b246ba5aec5751aa92c66527838e95e30ff42174aed81ba4d3a565c7570aea1d42553c7570e6227ea203c40d01e91016202840701e9295e1c5838f080a3d9a527c34306e605ac091836493c31b5c88745ff829e17fa4efc43f2635269e7918596923329e42cd4917922e16cc48c499592fe16cc4b8498783da18f249dc15d125f1dcc1389490923b25fc2db899491eb020c23e84ee8ca715d458c439f88d600da0aec39f0d321a8c0ae899e874f0e9c07a415d82ba09c43b9839f0d4624843ac8343072e16ae1c5838f03d219440374495824a064a0aec39f0d4625ec1cf86a30d4e253c1cf86a3123a23d41aa81970ee624ec4ef85ad182a194c4c389e1125e057499589a682bb0d2c302856d04e24c7c3cc86e107ca493ca0a849502ba16aa4f0c56d11ea2b2c48e49df873e1a8c4ef891c91eb0e7c35188f512f5277e3bd893b94b64ee247ac39f0d4623d448e839f0d461a9c4a786a3115e128c7f185ad182a2d7449d89870dc24c7c4d391b30585266686585512389265e2a8830101e9260e3a789bd12d311f47f0493b84e21dcc457924f0d1a1d2c527859709ba166a48ec39f0d462474496c9910b6e25ea48ec39f0d4624747f18b12923b0e7c351922512f50e7e1cf899891e33dec27545ff828e00da1cfc39f132d1796105841b87360cd4219439fa6560e7c4bb441187e617921cfc4110d520e7c2ff894b073609c4478841b133a2b744c185e11259106e3b989e113be181420d91490dc2471a478c8af07361dcc13884a3154e194c86d891d11e2241e2d9896891e32b747f38d9b14ad17862b686051d2910464bb84110d52252a20dc60525520e2a208c93b073e1044138877311e226744c1856d0c0a39fc496938506960e4c8889113079a241c14b8315083617840cd82be8d4b1dcc35244118ee60e7c2ff8411243225a4329c7570b92402c8d88e70882309c43b98343072e194c1c78aed27e607a41068e590822541c186924f09c21902352c2ff060230ba1cfc39f132e26621cfc9990d5217fc45786a523660e7c5b482c30b5a17247f18af096d348644bb46a58d5217fc3ba88af16d236ec2d68b711fda1a925b8c3db04120e6c21783fd07f62dc421a4b698bfe2da413886a90ee622bc4b4899d129625dc49d85c909462d744c18e7f125a4e145b94b5d8eae15d45ae8f97029627125b8c33516e203d25b9c34b27d651325b8c4a5239e1da49274b6f8c1a473a5b4c99d28f625da5b2c181181d2d763ab85750b3611f42358b418ca227ea4cbc69d132d2cfe271859a96331d5c96d8d8295db09c41c4877307164f8445784a3137a05ac04180ef01ba541c1488a6906752b761f9839b23952b4e5fd8150959b1dc48af8e9c8ca7361c12886b907a21d641a588af0ee609c41c7875d22f2194c9aa4aa7868653ec56b8123071d17fe553898d159a2b4c3b9865104e21a343708add12ee17fc8a44adda44a2c72566cacd13192b5e4dc948095a71a745694aa7954e266434e932b15a7489458b4acda44a2c62553cb410d3a4cac59f4a9584163142537c12502a529b66618cfe87eb0fd44f74a558a161b0a4e1cabd0bfa1814553432f865e165a493c3292952487a352c56b159e1a9456b47058e061c1407a456ba25615aa47ed23f072522660f990d8873b1bcc366839d2a5d1be637986cd2a5e37c43a4874522aa0f1a30acafb031e2cec841456b873e2f2c04d45698eae35821d2ce3914a9026e4a88933074a15a42b5839f0136252430a8acd11d115ae2b4856a8c2b1d5c37c456992960e7c1d289450ec2226430a8e4312990e961cf83a514da47a44e18a6e874b0e941cf809b1296249c54a88fd1e3e23a45698f1f0ad223a254ac91324a238e21d2c3a5152a0e7c499894b15a72524566cdc323d20f946ee894c952b0e9404d894b073e15a64a28761124e1dec3bc85ad0d322a544a68569128d0e9604d89f711d10e761d2839c9587114c09b9324873f0e7c86b894f12962b0c4a84acba76a3a52561c6a3152f1de43b08944952b15d480594a50c1e49921d5cdc51ce10e7e1cf90ad0b5a0eac54a439f873e16b454a8a9712952b0609a8817006d2afe3d481df234501ce67a8c091a163404636807319d92ae680585970af22a9255bc43d1c592ad62138a7095672acc55a85130a222ff255acce50a2e3002559cc0319f214546734aad85ce329a552cec703810bd61ed82f4953f37944b04a9da5d63d5a54dc5d70b392a660a6932e952f2544351894e952b1df44a842e187c20b82546c291151a0a32547c2911a620a32546c115010d20d63a58834951707949a049f7829a47ca355c6ab11d1)) (q (ReplayFast.packedGroup 6 0x2f543ce48b38ad62a8a352c109220119367fe88b30c9a45ea1a3c74f068d0616015818485fb0bf43524cbf821632fa5c2c0f9170933e60848cf897f304245fc488d82022232574c74915d122ae0f288aa9ab30f4c9404beb81162faa6a6c577275128c651886c4863303fc18c4d318a6654825e4c03f179128963ac8a24985b0d0c61641a580aa0692696c5512ad521ce0e9887297b70c3c5ed4d2b820e559206ac1cd01a927e6a8189f89a431b4ca6b4bf597ea2682688c10f244d33e629a8f3c97f307348c74a19a9ce28624f7d33b13dd09261248bf899df33b467a84b51a013396312863899a31b7c05591ee999f13ec6834ae98e9e2ba4a524ccd9d8a331602f8490998716c42ea8d06997b1d3c2bc857713720d9a64acc252135321e23a85d6990b03946a64a4f86861dcc1cb827107160e3c0f483d7149d320e2cb85b09903094402f836a865f54141974347868e17fc40b89c098e716b432084fa98e313ec2e98d0698b316b460b4c2f87420f5c3a785790aee45e2612c47d08d617fc3989500982f05743be4c1582ba1de25afc24f06520a52539c209284e04944b0426b84d629ca0bec0dd02f92d665ac869916bd303e168903294e70a94119498d982a25ea232c6db14e5006e00d884508c916de4bb85b713192c4623a852e918b01742ce45f382a200dc235806c85432c1c587418983120a842f9874f24c10a860c485f4830b0f4c019802113de2314150818501e9180e34c89768bfb180c2fe8b1098031b5c23a8bdd1dc52ff61df81e502b60d92197c14d065d2ae62ce908915712fee3088a4697472fe4128824117452fe61ef8f7906d605244e04ba387be01c44e08364946b080c51a43f5879e0fd248cc4811231286e50d85b314392e4e5ae900a963f1b7c7c64ae98c1e2ba257bce690c792ba61df87a695a3457489291771745289e5c98b95098e33ba4b5d2c71669121e3aa8ebe84e74f4c4f2415d915e05743aa82730ee225ac32586cf1eb650bc24389bd0ea24ba439849458eaa199c4a2496b84e61dc40ae8755115e192c367932b23823d6c90092e904aa289c019834f0ea22a1409783f1081236d4a2c8f250e0e143423b896b123d289e367864b0eaa289a48fc775123d261e3b0875f147125c6109806e92d71d843af8978929b443479587a2927f0c0414946a9a7c6054a350c05900ba070a1c9c649223e10fc98e4371852a0dc4147428788e60a1a139c39302ba3bf413986a90d3a0e4c0ae86a108e650d44a646a184e61aa434e894d02ba0e4c13986a9106a36b42d68fed12a509ce139815d1eb60e4c23d86a104e605744578f5b07261b3ca1792e9050e11ec49f49198db6388474281451231193e2e4909b0c9e15dc4b2c57913c924fe58f8ad10b723fb45af46a18d42253a1c9c39315d21a740ae896b2382095436792e90c963d6c3aa88af0ee609c488f843f130e26f44fd8a85025e258c4b88965270a50521c9cae915ee05748e08255046a1b3c974864b24023d6c3aa88af0ee609c488f843f130e26f4a1989fb1f362a14922812f073635941c98f2507ca0a5c5fc8fed121e417449f4bf98eea27fc6a7893495ef096c7ea869d12f12ba6139896d04e62ba42d9897a95d309cc9dd4a51950617ba520c3291161289e4f28a1f1446110c1a58bb093cb09541218036930f22bc8a892e904aa00da337c3fb0711193e337874b0b291936326864f0bfd244e36e8a508ef70e249a2911122a6037486146358c6a13a22b3c77b1fda2902143c649090e2a9a139c15d0daa09cc143872d06721c94457882323821bd437b828304ee05a41c481f1130d0a1e0ae86d523e20a1c3ba815d01d209cc36a872d0e4a50dc19c8567144e27944894a2781e2154493349138daa244ca1788af25d200dc3968339286e399c3aa80f5238205a480a8a27288528d6308863c9227008424389191225289e20283e2923350bc3aa88af0cd61d2c3a28918850f05743ba82871347096c48fc5b10ef5159e36a92e90eaa22bc9688ee5221e50f419b83390a96268c8e090150dee094c14183e302d2101499342878ee645cc32482711c4a11c498e427382ba1b54457827325d2208c010856708f61cc414381450b350a1e2b3827302ba1b54457882300424ba4398847b050e187c48f85990b5a4f745f142878ace09cc0ae88af144e4f7423d8a35050d159e2b3877509f62f8a2d4c9810b510a1e9a584ef050e1b54335934b09de1d14a1f45a9981a2ee463885a9190d28d62d68be28acf09cc0ae86d5115e1dd451390bf269a114c11a8253207e159c27d858714692b3e6068c8703363252520c7330ebe0d5c5204ac98dea43e253fd10d0e4928d67f68d59146923ce3b08af68d4f137c13d911e8c6b52bc294427382ba1dd4074827311e650dc99b8fed0d4e18d44a949e5a5d222bc1cb834304a6187c33683670c9a17fc53546358d4227945a48ae903e618d24a2c58f0ea1247e091815100ba244e45786730cda121c37f48f382ba1b543ba80e904e655a45398a7f04a6244c35088f312d6247c7fb8978922723a448989451fee250a4d1c8af134529fe8e0815c94e7120480f9388934700dc37f847122791a9e53f86a114e509ce0ae86d5115e1dcc8b9934d0c920184353942f263a09cc55346a782ba38940ae91730c9211c4a19415d8d4e0da40ae493b8ee2) (q (ReplayFast.packedGroup 6 0x4d12221c2b1088523c605e83a10f020534638430986123c54936477b96ea10ca221c4430e8a3774512877b04ee1a0a2ccc6571a8e361438740bda90202f41eb83a106be339c2cc83e50f0213ec2e9869304a6289c5dc459987421a4c3fb948104964b5c5a440bd817a0fcc80481472902094412083a10ab609dc54840bd832602f40a383a10d26520412882410b321d1c3a2859508d6428401b459987421a4ca40835f0326110c1fe816b071e09ec2cc80e71dcd166612081930eb22b5c51188f0817b051c1d086932902092c12083d7032616b42c985cd0b2202f42cc8745166d2d364568b3d8a063d8259bcb4d07f636d4512459987421a4ca40835f04960f5c0c9844307fa2ff40b58ac7071e09ec59b88af15ae16642238468966f186c1d08b0d11b6342a586c25b0eed02f60c985cd0b22164c2d6814707421a4ca40825104a6092c12083d7017a2cdc3a2875b172a0f941fe8db517fa2b1c586815d17fe236c3cc4b0d87ca2c3421a8d931e021b2c278877711b61e6459e8b291aa62d3a586c413050a109c5864b958e8a2d3659c8b49871209dc6af826d0d06377259cd153085d2cdea40824b04a202f41d0869306be094c1eb819308261d6422183e507fa2ff40b58ac7071e09ec59b8a2716192cde6c9936f09d12c3630d898118222ef464b8f2f1911110e22191530719289e0ae89a5144e2ffa583d1e313352bc62718292958f4d0c2f845998b3214a255ec8db1a092a4621986871cfa49b2343c6870865289e6f389a092d7117458143f782f60fda450cb3721222c021fbc3f7114117f651385fd0d2e2c1c4b545fd8bfa2ce42fd8b22944f289c34b8b0e944f17f45a448db961a236c83885fb165128963688ddc902334f45ca8bbe88870e2c13b84328533066c14c43a389562b42197c7690e51068e87c8df68327064c1d081a307ae2af41b541938742068c0c983d7029238dc628808683471e040d181930742527c2ea41a38746064c0d1832f0742110c23894f10491110e1eb819303460cbc1d08a271b7616d4a4080611022123c0178033088628948714a27aa0a05346b4432f8346064ca43832f0911068e1eb8e450346064c4c8c6d1229d068e0c98dbb032644242d88811132230340d14991974e264426584cd177526465d984d31a85231e56a8a910ab22b12408c3d70eb240520c9c3a103251a1e59788a0872b253c4a085591291064e1ca83d70326289c19a81130869064e1ca83d729ea52040c982530d0e2364408468787ae0e540c9824113221a1c1498c8112ba00cc1eb87590686231c51149919902025c220895c8d0f0c9413b824104a60f5c0c98c810f020e54a7d83b7158e156c0a38593278603248368b5d1b8e1b444088ebd0d9640b431c88871699064ea40839507ae1d6411a82510482064c149899129f60d0c3438147012e3af46178751118f0e0c216468785263d6c343802f095a2b444634687a9f6051c1a183d70eb230bc4ae8ebd08a21d4434383830d061b0a4c8d507032726441eb83950482094404b895d0a0e0cd43c08277064a03d4349850b006638d4a7d855b07fa41b41c4819322a639ac31e499184ee0904128839507ae53ec1db8ac7028e156c836899122a62bc40b5499186860e3c5d2874521423764228895c8ab74a5c1f991110711155e2ad89910aae255a6f9c51309f137666c08e1499ef522c28648cb8b6a341a464cdf3171d231e46388cb23c62322567c97d131218144d445999c6a39020c9c39507ae175c2cc81470b6a0edc97a861b032633dc2578d9313022b3a67bc61b097637622dac5b523e92d362b591f51386186c6a4495d93822d322adc5550ab625722dad3370b6916667d98598872b0f5c3ac83a1072a33dc859836b0e921d3402886a899ef0e541d083d7157b0a14a668434872b0f5c3ac901519ee0e8414a8781072a094c1d08abd1c413896369921e872b19441ca4cf79c4a5202601d2c11d0e03e460146799c5a19e433d8cf69c5b32bc33b8cba9c4b09dc129833707421e0456385d51c4316c48714c07980e328c15c8cc89c2b41bc3654df3995e37c62608cb29bbb029c3624dd993863412183c3070561371e6a38d67014e195c6c24d478d8a1b1c04b8ebc974f34a469184d9174d349e02f848e8d0f1a1c8374abd8f0217521cac395157930360ae8bb98742341a3fbd4fb0fee29bc94b4b19806600940a94b1381be03bc1074acf977235046068d27159e3d92563c3d706861dcc1c583fd06861dcc58c4abd87ae1d6458949c393862af44108ac6975300f401d801095a32b445d44ceda2b2458a5cac4c11a8d2e465ca8ced09b2132c5c84ced973613346764a27a0d2021c0a7836a8c77289c31d4d6988de35a22dac9930b6a25f26e1c6db1f1918ee5cd8d01098233d228fc63b0a3d2d362ff8364962753ec616877327c51a4e1eb83430ee61a4c1fe827116312c2e2aa8aea8a3f2c4c5a686050a3d18ee585863b0a3d339e1b1836500ba085a5cacd01172a134c6734dbf8c8232747ee464f88f6193a6d6c5b912ed321e8058c87200d36ae83a90791b3536a60ae8de2805b1b6404a8091005a0b7a6cfc6411bd24e6250dc9450b2d16fe50d85bf0b7228ba6c5ca470e5135fe0708ee69ad30d1c1b24d5b8ec23052476c8eb0b6623b24b6c47522891bfe0a581450dfd036e06d896c9547) (ReplayFast.packedGroup 6 0x57458c8cc50e7e014452a829095c71d2c3ca92d71f3e39ac2f84a5584b61dd47f7910d131a247e2d887768e7f0e5c7ff8d8706863de469a8369014e01c43ac8153123e048c58c8bd70d9a057439f838f07121d1489c8c5d0bf91cfe58c8cc504b61dd47f786f51f0a26342ea873f15c618e248fc3971ffe0d0c7bc81531b8a048c6c38369014e1b34038891f071207b489c491f872e3ffc1a18f7902a6371458c8f2b198a0da412d80a7123e2636274827f110924b604b80d9232d22a675e8b4d006d1cfe3ba873e9127357c6da941118a20e223cad25d284a17c2349cd47012a3af452a803686d30da405346178d9a1bcc18187290e8a50447d7435f97de185a053c3970686263461788a902ba0e5c03880a7012602548048893190a1e52053c0a704a2090411a8c17131a16b40ae87310b2e4b742298bb30cca36b44a540e381c63214850816b25ad029e69a878d131a0e5c7ff8147029e361c4548c170b5a0d0c03880e521422af4053835f04d24a8c11987470b2a068c0788fe926890d7e0a7814701ca428457c8bb30d61029e1cb898d1b0e3ffc0a78147115234d43c680e521422af460b8071293e16b41a185752036307c1af8c9d0d26114c05382691a8e0aac612892d0b6e48d44c7cbd3131d22a660b8397131a1dc42d6815d06861d6464b823504820944673802b1f0e2a4464084530cca22a2673c3430eb22ffc39881470b2d3276847900b06be17fa64bcc17072e26343b885ad02ba0d0c3ac8fff1a6a053c0a3878d17fe025404b80e30d8e1b24747874b0c860e342ca8f1508a618e432f85b6931b0d0c1cb8759131a1dcc13885aa98cb0d0c1c580711ffe361c72c8c64992b40245308ba2991305744dcc25b0ef10ede1208a83076e26e2182c30d060a1b124c6cc170eea241c4c68bf50ebe3fe2640c5ad04f633b4275856a98cb0e3c628c9ad051530be3b982710ca24a8a616ce6916692af669a878d1ffe053ca4f8b4d0bfe09a45468475157a0a32612c5752136477c59b86411ada0a2a606cfff028e34d43b883430eb230342ff82691c01303623790eb1f712c5e3b0875f162d2ffe3b88ebd0ea24a8c134873097c30d0c3ac8dfd0a0a0d9c12083070e961d142ec8fd31f3e2f8496b4bfd8aa237da566cd8707a240241a1875915992f865bd927a8e73183c84b93d3174600d4012926c8c2f1ce430c861717f90e765f08505190e164c5c943038de60e743d141fd8c1e49ac18181fd25712ff65239126977f0f445d74bbda5d62e4a5ddc5510c712ee62e48b348b07160c8ad8b32930b261407a4bb5862a26925d9c46b0bfd2ebe3688f8c974f1c143614ba1934a417449e41f383e623da5cac5970e8e46a2225c44b09d12dd637b8d8a8957404c255803512112d760c3813496b31e347f78b55a6e2112ea57910d006a112c2fe4b498e5a17246df4b37810a138c59acc9d041a190244fc89f0b360904128869c81cb19640724af9829e27c2133cb191a4d029e35f80a704ce08ca572caf7010d227e44f836695c73ad43204adf8d3a166a358c48d103a272c32b86b095af4bf41454abda5fa14ba072cebd01ca02546a34a919ef636149b74349a15e2a0c2f8424b86922a94125920f017203746f24a61830615ec28585f48b0f094c68c45838b1a160c2c34a4f8cae2d32358cdf701e602f22ccc0df01c21c3a072cebd0d7a1ac4072859893bb199422d49098cae17f2478c3010675238e5da84d922662eba13cc27925e2238c69284bd1a3d09e613c8d2f1a4612fc68e48e3899212dc69948e18a16114246fcba11a2e130468a445791be115c57f445b94c22d5c53d8b5b27b22d4a183c6d11ec20c1c361445788ae116c57248df88b2116c56f48c795c6231a46cc9a518ca2682456c9091216379c487419383262ffa450c6d10a5d1fde34b89a48d471cc464a469d8e96428439841f3932607cc49e4693a5d62d72125c345138222b412544ab895643fc80980f3046117f63668edb0d850fae4e58edb07d5162601983b78a16307a038c3b700e111a6967858887af1a5c50943a192fa264c4b7899b1b92257a1afc50b16b9092e3a68b3d1381064e5ac869d0d462d520a6ce5d1669039e2fe851e817b0ac46ee4071a9fe53ec1eb83a1017a2a540c987592902090412580e702860fb44588209212a01c41f983fd07f60a1407a84a10c7a13a4234860d1ac24224a04917481cf520412080bd029a039a184c45306110536804814d0fed039e05e88d929020d7c12983d707422a540c9869301ce30b4673802b1d5a1a1c1fe83fb01ea13942a6863881cf1a4c05e83d729020e843c08241028e0534073842d07ca293c45088e111c6379c46f48a184b622bc3bc40e7a11e039c0718277268a109ca144693a902094c12580bd11b2064c3c0835f048204dc1eb83a1152a16b42e48c2d19ce1a4c01581251d5a1a1c1fe83fb1b6a03d420088a1086a07bc5f188f722d624c2450c277050a0e3c27487450a9e151c3654687885a09dc1c4444397ea22821fbc1d718f90c262c68af5160a277457c85e114b105360c98c25185e426a05ed4fb29fe52041d080bd028605341f9889b07ee53f4343414d817a05340a1878129020944125824107421a4c47888af02ba2b5c2218db50612289e27d85d31447186c55e444387421a4c0a1835f0496090422180ef04da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x904017845706be09ec1c7874b21422a0a1c7c38f1f3e0d0c63385f10cae3cac274435f872e0c0c1938457071e3e7c7ff80a704a20904038834306be0e2c2f883e50bf212ae4d484978ec61e621c7cfff04a209041a18071071e0e3413684ba88af0e5c1818fff064e029c35c82510482373c03887470e8a1d6c22b84971f3e17c449e89a90bf21e641f48930892f1e341c484eb1039115e3c684bb231653421f5c0a700e215d48478adf2a0216b44d4893d11ee25f4941899284f344ac13c43b7852226b41c4435f950632146274279814e0edc2d885d506be122422b8279026e2c642568d1d0b1a2bd45808497154109e603883b7072e0c0c35c80a706be12246e78fff0f1a08d41f589510baa12ac13c435f876e0e5c1a182531c8a0d9c3c6922906bd0ede19383970606160c119c147029e423c1db82328b070c0c358435f8ce21d141af445788ae49da193d12b0c2e01c405383030d7223541938583026e199411a845b04a209042ff8ad688b7116c2c58ae723c61912332c665072e0c0c69a878d064e1ae446a86170b062f5c58c8893198a187c3a282ab1fde1cfc4c64665860601c405386b911aa0c9c2c1813708b629d44d489a508864f64371869726a627aa30bd12b0c2d187e67b85fc8c2f0c0c2c186b9026e0c9c05380710baa099c44c4583864e0e5c35c88d51b9e3ffc12082510c2e17fc5ac80a7072e3ffc895832711aa08d42d889511336115c332858312d5185e1cb88d51ffe44ac11a80a7160d0fae06489dd15ce409c22d4327872e0c0c35c80710686029c3ac83eb064e04dc0a3814f01c63af4572876d0c3e2262193c3eb072e0c0c35c8343014e01c46e78fff04820944895889f166e11ac30b83271fde221437a8277067214342fe874504260e3c6428f668c2f08d430b4933817a03cc0d143eb872e0c0c03883430eb21ac40a3814f01c63af457586cd15ca24cc1f54ae5a5461d44134869c87d70e5c18180a70d722bac89586cd09561ac40a78071028e038c75e87470eb616a41f585950bae2b946af8d470dc22ee4442827f15a12ee656c8aaf26322aea5d9d22116b52b961488e3715c92bae18186b1029e01c41cb814701c63af446a83430eb22bac120869d0ea21db406486b9014e29ee0388a7a95d71ae469a878d151a2076134826d01791ac61cb86b911aa373c7ff878d0482094444f881d0d6125ae34d8b008e6b2c6c57f902b168519164b58aea8b17198c39a86450b162c02540c771071a39ac3d3461f950202145dc435f9c8a1e343ac8fab0c3d0c0e1a18397215a2f4c18188d506be2eca017c2511d5a124401783b697a70c0c1cb8759211e2f4c0a3814f17fd2f4e1cb83650f1a3df41cb8367215a029c03882352046185e4d2890d127a257c47b83151c0d0c0e1cb90230eb20c0c5e98bd70c2e23548568bb3814e2eca5e9c303072e029c3ac8147029e2ffc85688b686070e5c81180a70eb20d9c11a82530ee20c0c8568b07934a2c1c4d04bb3934a257c4d0896f1c7e266a5aac5d5019215ac24485b108ae34a244cc89912792a065dc85c91afd29d653a8a80913324344af88f71132264a53ecb2d0c8129ee4d2890d127a257c4a8831527ad29de82e890c84974ccc12547a9a81237940f387a894eb29ec53e8a751c7e29da5a6c47d200d2d260c881e503ce1e9a053c6b9014d155e6908057109d0e562ab839484cf30b431c40a791aa029c497826695f3291c7724adf997a165a275c277294d12ee6428a830f29112e27584bb0ad5099e053844b0dfa099a4c7c15d18e10da607188a884cf0da42258267072e263c05349a3974a04d47258388931f1d6449683611e9124b612882410d9a0d0c81b8dcf294e3fbc496833904ee22a437b8169174a0e2472d81348897029c36689a3131e099c120836904a2268c05386cd0896207456f893386c23e32225c397134601c4133824106d2094434e893302ba112c1498b37028e038c5d98af8966f1a7456f8a5589c6165a225c0a713460e5c1b4826704a209043668071050a41b452a814701c6351c5d9844a94ab1a740ae8a550b2d268e59b83690eea268a59bc39704ce2cdc99780a70d9a1d645a48cc521e62c625a4c6cd229e1c949b88b1922192cde0538267048209442ff815d072e1dd46618ad78d9a2d54392498f87a23e32499c26704ee2214053481d891a20744e5890891c32a0c470473fa21a52bc48445ff9d5a124450f890884cf1cfc1a183971ef2361c7ff8369014e01c4133814f028e2f9407188a90b5309a454643078c3616a2133c73f1a6a0d0c1cb8f791b0e3ffc1b480a70d9a05743ba80710eb20c1c2ff826725e62b5c9cc45ff9dca0a4497e939909c62cdc6674307860e3fbc35d86cd0a564bf47724307963237f46bd8bd702ba0c1c3a894af09fe0e0c52a85ff04ce3b9413f8ee68bff367c9cc898d0422259c40a92fd26b612ec49942ab86863de41c78e6f18c908ce7ff8147029e3af41a18f791b0e01c42ba85890bfe09a411982ab17a51cfe1cb8fff0e7e051c0a7807106d2038c75e83431ef2029c366815d169a00d413492a30e8e29542ca848d16922c348c9898e97a71e549a2838903d63e7c8d74b4d872e3ffc39f8147029e01c41b480e31d7a029c6c3815d0d3a00dc2fe844115f3165452ac5ad16191cfe69a8343072e3de47ff8369014e) (ReplayFast.packedGroup 6 0x5748e0801f07be0ffc3b890cb0dfe2c5c3bc44858e2e51d21efc01f02ba47046f1899c803f53fc1cd815d29021a8c1ef83ff0ee2432c49d91c513321b8437f84850b921c241d3801f00560544540874f2a011c2638491c48e0724e48f487790ec2281a242d1c109091bfe1cd82711d064f8473544858ad63c9c67a877d097a12121efc15d0dfe0ca41ef46ff82ba520435c86fd9bc624e448746b982ba1ac222bc15d1bc6115c3be46a382ba52048e086a318261ade33b877c8d470574a4086a3065230846f1825b132a1dda351c6a30d63378c49246a9866a0c9451a80f48d4724e46f19157140604ec4db4695a1b648ec06d467793fe241c49c89168ce300cc96f44298b2e269c21485948a03196c28046558aea1622135c65504d5199632b8b3c8cbf15dc605464d9a9a2b02322c02f1b05185e02b8e4e863300ec18c460d821241f21a8c43b1a6109ae1a8826a8bff015c45a45fda15e49b2052c0a524fa47722f4c1cf1c3116e60cb88e68b570d3449444d389a62f220d2c46b03490eae1d5900a8b53076c8d7458da35e437c5b44557a12a2dbc4c2425185523484182855700420094803858b0e9a09447fd458b84fa318c28645878eae24da2c1d0b7179e229405d900715ed15ee37190b08a03117422c88b286130bb459042878eaa192490b84730a020c241434501a11e15d44fd44eb9396294225dc77509f6305a242c7790e36296a234c0ff19b5116e30685090665115e4bf85b912a5110e32586cf0d922b24a2c443191a61b0a1f5c74b0dfe166a1ccc0f5072e473c306839887bf0e6c60d89b887bb0f3c1f992970862080c71383d18b2e269c93443b78042052c5524399a8120dae595836a872f08241ed8b72871f4f84735838886d708245398a9e86d3186c6828cf119fe2e5c26089c286cf07ac8d74365879e0fcc81882af13f10d8e0ff948886c30ffc3b88a4c86bf0abc4e74343a10e2deca088432864f0f4c1548a3086130a9c6308f250e061432182cd2100b6213a181c8fd222509e60eb8f8e81e751647fa82b101e643e2053c0a71219095e3809458849752bc1254251a17a063a125d10d0d8d0916384870701e9090602c8c0e829f1dbc38090d10f4a3be43808651094a15247018694828f08cc8e840e384ae0f741b1824512b9029e9d3890480e3048c7c3402f805e1dcc1a1839704e21d642d5402f873201c401786fd01c501c6071802f0eb251dc0718147014e0f4472286b91a6a094411a83971b9e0d140178071177e04dc0a98a6f02520f2c1e385d9052e0f9435b8279057a2ed449a414787a234d41288397068a1dc42049315159a04ac1c64143950614042fa81ad0a55038e0178991028e038c0a1814f00e21ae41cb802f014e37f451381370dae3b9497e8dbf0a5e16b4184414f805e038c0a183970d7224b47ff414782861ae4071802f18020e5c038824b028e053c1b482410b51092e01780e302860d0c1cb86b91ffe0904128869d060614142ec85fd04963e7ca05430382860e5c7ff824104a200bc35c80e30dae01c41a1836900561c9437a824b134605a457c424b84ee3b92071c02f0286029c12580e3026e37f44d289a908862b3c89740e3805e1b441cb86b900e2051c0a780e301ca0da41208abc8497029c1cb824b1ffd050e0a1802f04a71b5c7be41438d72029c0a1824b846a094c5834143872e0d0c01780a70eb23ffc69a878d02860c0c5f08b190ee235ec3a88643134a266c09b824b0cbe114c2978de918e611a44b74303814e0e5c01788b71819050e1cb8771028600ba155c5d71195092e4cd86971341050e129864d0eb2161c32594d908e2121435483670db61d344e084850ce100be8958397049600bc0a18a991b0e094c053834520464cbc09b823507be01c464a85e914ea09e4a4d89a517ea0c5415e8297078a478c1f28b5b166649cc58d427988d22c0457f91e3160508ce9e78ee682930c343ca4143805e0f7c1cb80a700e208cc0a4824b0d7239148f98d35026e050c11a824101c62e8c13c912b121213ec2e994af0a16186c46d84691a6e2c0457f8afd15ea2c148138677239109e611a81372256116a125c02f07be1d6480a88d5005e0f7c0538d35046a4dcc5834149846600bc1ef8397014e01c43ac9015029239148f98d35026e08d4810845a829300bc1ef8759202a08cc1cb80a70e721e3c36986cf049605240a183430ee2380469a8ccd04d209ec54890ad09d22d52125c3df06ca0dac128824a846727dc017d12b0eb200bc1cb8d87068a408c99783d1202a08cc1288253014e01c45378a75078e26941f28a76846708cc0538397005e0d148118d8700e24cbc120813704a24024351889884670e5c3ac802f1b0e0f4412990150192029c1a2902314f500be895802f026e0c0c053832700e20e5c3ac88d504660d843ac802f072e0c0c1a186b911aa0c9c1198305199a09e40388d3505561e341368d5f071e0e341db874b0d9252bc1af43b782460d0c3ac8ae30ea10e3e35c8d5f04da09a403893f30f2a497425d857b14a601447c14305872e0c0c46a8327005e08cc053813700e21d641828361846a0d8480a845a860b00bc1cb8303064e08cc35c88d50e8e35542858cc5295e1d1413c80711a6a1e3418283b706bf263440e43058e8a1d1c1828794805f0e5c181832704f20fac7ff825104a6)) (q (ReplayFast.packedGroup 6 0x86e371821a8763141c235937882fb06540b58e8f0af205f21a1c389189e0654747817da6b2166a0a1c3db0ee609c456e8e8327c206540b580dd03fe0d8c4b08bc1065202e2072c75707b6405417a857502fa1b4493780e516823e5c0a18d4c82fb05f432d83b107fa0fec9ce875707b6405417a81fd11fa227c47f816d03023af41a183b30da6377415385fd1e2a1a4a1d9c8ff05ea0ff444f81811d7a0fec1d985091de203d21d9c2f507fa227c0c0875707b6405401783331e2a1b2c21a868b035220e21a1c3fd07ca15d43ab8329084e1bbc28483330bf23c54365834307661d6c3cc8a6287630ff41f2939d05ea1dcc138865125460cf4017889f122a05b437088990762298c8e48a5c82fb15d43ab83db202a0bd40be926f121203920bec62306c60ca40be46238eae0f6c80a82f50cb624240fe88fd113e0e2496b88ff0302188a48dc25d0519245613893bf121f1d2ca1d890ba2222b1a484c2710ee63a0c37f8c4f222217c2483c20b15ed13fe07084ff232d1a8e36888b111ce36dc37784ff0d46473a482c8b111ce2dbc37740e58da2039445149038b0e08241ed8411175e0e5a473c3db07fa2dc2470c0c90bae16d4473876d0cb21d1c451861b11b63522311c269006e17f423588e10a9a188a47fc14b169923f606485d70b6a22cc6a1439791620fb4778832507fa0e5c1b540e58bb2060407243678e961d3c80841fda2220d9c44f40a98da207f405485050a5523ce5f38a4923a1239e32f89c50906052c2ce48cb906a1dcc3b68271172a232c2ca884f1f0e00dc21f91c291ab264c723897c91a709c43b98021010611f47c382910e9e4b62427c34f0246213a465c021134e1d3c7c348c794861a5c51f48bb86963f2a346c6510d1922d688a85949167231c5a58b0b15a9229611f8fcc91473f4c4b982610bb22bb40f38a889127224c89b8a12913f15d4563489994be424c51e467f8da23f4c282867e912744fc89b8a3e90d327b45068a111412285c93983e507d227ac72f834b07aa4c8a384c3ff133224ec2f2870901e9213e13892ac87670a5c6af8f45076520e680590070bae11f43dac46b09c645bc01b477f80ba0972346c77304e21c14346468ba5b61a2a038c07125590696382904a815b1dfc1ec82e3015a44143988759034a166c270814508a200da3d8ca8f05222a34028859a8f4702b41db47958406522236fc2710ee610cc74193e123c9199636f8271124e175c84c865f0ee61db4138824d14d21cc44de93e10b2e4ab41fe8e8e8a5b1cc421445039b3a0c5a237c66508de140c166852c88a30ca41f086d31d7a389445d82db08a206cc28394890f5610ca3bfc0952281018e056824d010611f40a580628edb00c41a682691f0d1d665e689f0819b08b48c8836c816317240178475045a0db405880cc8e5f045c54346fd8402081c37e47039d0201fa37ec6d1036e14ac04b84ff16e91ae612e82231ded1ac683682908d471b4429586c31ec202a4544468b8446097233fcbfd0d8517f69e985fc815f052c05741bf8da20f6c6f281bf1b72386c5d346778da23794a69876a8c2706f45458613284611d49384613837a508c2cd43f78c260fdc62d4613839e074c63545b98cee341a2abcd9b1d22424a157c2af13a10e5e2ba855686d70e5c1b58de48a0314145c944e78eae0f3c76f44bb852e228a22cc33d046a033a157c2af13dd115693185d724e910c64298ee0814b141413e8d590e960292204c05d1dfe0542203c7c100f9026e8e0809b02ba4c344bb43038e9610c20a7c4f1052e1b2209cc93b0ee209143d190f50c26101a04dc02f013604e40ae814f04771df43978ac322ad053e0ae930d145904e6017809b02ba1cbc09c814f22ae04ec3bc876115b5053e5159219145904e64dd89d522ae16143be40cf9f96374c8be409b805e053c0ae872f08a6007c09c91c10eea116404d823b22ae04dc66c8939019e0944181922512050c0e9868a048477007c09c91c10eea057439784590136114c0a780cf0476246c3be423b8eae53ac2048771069624ec3d385c90c2613cc87a864126de091408984e6829f053c0ae8939019e04e43c8872f08a6140411d84bb069610248898771127619fc0c790f5182e0c0c0199165253508ee0ae876c829f05743514139819e057435c86b102ba094437e40cf8e061a2c0a7815d0e5e455c229845d08b2115409b930f02ba455c864823704760acc2dc87790efa47a48ec8759027212ec2d687610c4e49042e187b510d205bc71987b1076a033c14d4759a65627622dcc15d22ae16e44df47038d160574397915708a604dc98786b982ba1cbc22e8de311e61de2345c6b902ba1a8c39787790efa114c2d6901b0d16261a0a7c01f02ba470439c87590efe1dd4397915708a6116409b809b200e33640a787028eff057449c876d91ca455a3acc15d0df91ce635c815d0ef24cac4c346a38e5e1de422e8761145d007e00f91c10d4616dc60b46a38e721dfc39c8c1302ba1cfc39c802f238a1b843ac876d0d46256c70888fe8d4720e4351476d924220e448a4759803e1d6449c91e9141d1cfe19b8739003e1cfa3accc17003e00bc48d473f87360ffc86586830866078495a820e8e7305746f18c17003e247238dc3d906521b4c94546a3933e384448543df8eae0cdc39591d10e5a529c6158682803f) (q (ReplayFast.packedGroup 6 0x175c8828c050dbe438c388833719aa10cc07e8d751036019c63443078f0216d42eb839b08262e5c032830721c61c4419b8cd50206206c1f283fb07fa0da4414c46f1bbd0da62eb85b5172e364c73e84af0f3a33c46028cff06d200ec1d5828902aa1f1c623882f214e23ec81c8de0903733542098cdf08660bac6c98e7d063a12bc6828829105e33c40ec88332102150468d8cfb210a342435f8cc6860f0e6c3b9827115ba1db436f8307198e48c46da43078dbe0ff41cd8271196a2b745cb84131d2e38ec706882d0f7e206c6479233188e213c747815b02a239c402b83069037212c107810f19aa2e0460246df873609c465a87730eda2b7433a841319be3a0c36f8c5722220ca4a08881b18f620dc6634933826a492238acb9919d61c54648492d8c3626045cc8c9118fa3b4462449298b5a36ec27d492796862d4c5ad8b1b25762d5a47ec5b711f92496a6789a4924339540029180922b076c6ea490b94d20b62484c3d923fe2a547da920491fb431492987768d5310441b5445b8c9e1d8c121864b0d9e116c40e80bd0d52037c9e0473b8ed24f9c39d48e3865e18f2470d1e5084a166a46ac9b1135e18144db48a9a95e0cca452c9d313c6279c4f4857b13ad11de922847686b7193c1ad88b107da3bc476c88e70d3e0c941cc435b8f023d6c8e08453046a0d6c343d29707e60f3c888868686b7429c1ad928f124511de7a986db08ee2f7234fc7550d9e4352337c4530cdd15ee34f857a91331d8c36d848125ee139c384864b1a3202f4236825501de3a3c4e4466f846a3462255cf5b08f60d92236c81d0cde02f21b2c7551eb6470432586cf08fe11b423b824310460d9444c877304e23e6a1b2c5d309f64a5c1b2817f0c3612aa44cc81d126602f454180ef07f6242c1c448938c9637723dac059258512ae853815509551e664718d3a8ed7192c98445c187b60d82235c3610f1a11ac3b883f905ea1702235c99921960ffc2358d7903d64c9ca4447638ee609c41c98f5a8e2b010473246558cbe45c44b293888b8315d4367864b1596195487089bc878f0d2c2e083c68d730974a5092d8876f09748f083b68d3b549427440718ee601c2349cb3907111a2e0b683d3262919de36686f70e4919c627886c88ccb3574a11466388ea3ae2253c8e707b610d4216820507f6129a30cce8f0385185634487148c271d5c5e590148bc3178450643d787ae28522f0c9b5142e27ac2f08a088837116c30a435b94660d6c52c41bfa38a0ffc0df841b048912ae86588db18a511e634484ac873b1a246a6434d967e165a10dd2a704360ff41ce86d108aa304c3b890cb149e07ac212838d069a26f222ac45507fa03c4077865b0e1e236c30d91a1096211e42558475065252240f781dd084a16542d4c5ad0a5f18cc5a78b4b225e2d1a255c45507fa1b4401785a90956207496b81dd17d213a2255c0ef0426313c1c480bd0b3605a45f844798192175c2da8d4888ab0ff4368802f0ee609c462793e108aa0d3624192e084371b446ef839d04360f941ff834d08a3236c255434d8eae1b445d6877304e219447cd92a30e9e0d3422886510ee609c4951874f0eae3e6c368802f0cca115423c868c88a322a440b805100ba0a5210dc39d08d6086c368865b08a20f6419484331626364c107879d19a214bc11a845308ea388a228c21b073a1b4401785a911b611422d4c65b08a611d40648892873b139c1ce41a387fa03c4077802f0e1e16a436983292912077421292d70d86068c2fec50d0d12166a2d4c0f101de1c3c1fe802f0b521e3421781dd084a0e2496b82691abe416c33886ca8b531c3c118850d006a195c05e44a78d9a03d437b922b046111be3c6843488d7266430e90ca88a300bc228881d189e0e24747859a88a3196c3a5864325ae3a3c2cd84531126198c0c993b7225e4f1a1a1ce7d0b5106fe30c90ca82fb114c1f2802f0cb6224c46a8192815f0fcc1fd83fd0eae1b44a2f80af07b6405417a88e10c2611d40a28676815f0f6c05786d10eae1dcc13886511f364a8c6f2874f069a11ac4de876b037a22a40df846f094e11420a1c3db05ea1d5c80a80e502860fcc1fe834307f60f9432d88fd11b608a40be826907060df42fe896924921d443ac81450c86166c22984e32996198a2fec8db28461cc40a5847d178216740f785ad0c662d3c58a9273166105f60be80630c461a742fe4623869a22922fec75915e2166c0a282931d7a00dc04283b101e905f6017865b02fa2e94283875b0f32285c5228b6328962d82283c9690eae1914146422987b61d5c1948335084e08a4a119409024a25a499f43438ee609c432892a308d6186c46d834288d7128c4c14343916616d42eb8d4084530ca419a842721862eb20a1c14307b62eba10dc7570ee619440378e828287239c07281430eae0f6c80a82f50cb623f446d846b0d0610cc0f7822900c60d0c1c482690eb216b43198b4f16962d1c3b1821a868705ac74785790b36165c27185ad052a18cc11a8b4b23c62d1a114c1430eae0f6c80a82f5005e196c1a1929702fe44440d484250452166c2cb89690d721ed21a1c34302fa4b5c40e446b87b61bbc23592972222109496b896907620aba235c6ef06520bd446d81430eae0f6c80a834304d205f421292d7085e07bc1d88983071a25a44e2875b0b5a18cc5a78b4b168e) (ReplayFast.packedGroup 6 0x1d5c03d8073029605143ac8a9102ed082e4c0871480e70e6c039807b007e008c2378ddf07e609a41fe83e50f02104c344815b052a1dfc10582cd11b205746498b9b18fe3cbc604420b849613b40bbc59309d101ee01f8023073601cc2378ddf0eae0fcc1c0838306fa0ff41f2878104160f6c0de86650b36165c14a84dd02ee2d9446c861b02ba01ea105c39b0826080c5658643052a08d446c815d0cc223f2101c191125901ce01f842107060df413483f300460e6c03985690da609a41cd82950ca60eda039c4210eae364c9b79119052a5284274403f87360a4c1cd843300461e04259826d007e01cc27d85d319be33545cb8c6902060bac0ea817902aa08140d48c7b06c603d42ff808b0a6246ac602417998d22e5c6239049023a422a040c39b08aa266a039c02300e60f641cd86831f1901ce1cd803f084a09a435c8294807f0e6c2198781222207740b5812f158e186c01f84fb0ba601a64c08d04807f0e6c888843303ba05ac0978ac70c3600cc010915304da09a43c084130b2e166c2d68475052a097415983d9066200fc0cb81c1059a01a40738cc919c231f44018c4880d3338c6658c4b100631fa01fc61b03de364c7bb850d0e1e2fac01f815d01ce14ba01fcce319ae2e6c6808c7f1a16343c176806503a251fa011c39b00461dc41ff90cb133215ac1c786ff095e00fc13f863a807f0e6c011877107fe432c37f8999095e15ac2e0870908660784a4b863a80470e6c10183fd004609c4034803f066a021c010802502d650eca19403f80d2080c1cd802307e605e401f827107fa01cc9568ba5073622c49e08081120e16244de4073873640943b9876d02d6008412e8c2080d3080c1cd80230ee605e401f827107fa01a43778073287618f42a88ea680e70e6c011803f204a09c410183fd00d2107c0b580210eba2a32034c39b2a0d00fe0118271040605e41cd820b084e4f02011c20307e60ff40bc8781073601cc8128069220a00fc19b8335050a03240438c931812008c01080511b6a05ac625941b1f5a31b201fc069007e0e6c21a94a7220a03249e08cb9051a03842cc918b095e343c66590b528f22222034c03f07e60ff41cd8293066e1bbc064853119720a445cd8c9300d241b40808ccb011a3a5c1778e3b1c5607240e38c6d222231fa01fc39b204a0fcc1fd84130702357c01f910504fe09ec2378265256a238a132c0c91812324c665836919ae31b465282e700ce07243ee403f87360e04313803f04ca190201fc413066e09dc0648c93173631b46528101007e072454942658baa0fcc1cd90251abe09a41f2861301920a548f090b5115901ce10181790736082c21393c10406109c0bc820b04120fcc3c0839b04ca4414a668e37010e015401080251e8e12b4039859d0b62438ca078ce9211a4e646fa89aa80e70e04213839b0c6e01cc44280c880e7335c6528c09057601ca132c17904060ff41fd820b01ea0e6c3c08209084e1084134826505122eec3954289a1c616c414a8307049a2c7c296426584060e041c1837d0842109c0bc8781073618dca648b09202a032414a8d0b0c7631b467a82350b4e2aa48648aae840705e4132864102f20e6c10182890ee609c474193e102d50a260bc820304ca17943c0839b051238dc043802102d60e24212826d04fe165c07a86830b622eec39390e2851305e4101826507363f1c1f6878108360cdc21590e3019216c467182b905124a5c2738e2708510a2637785310c720a248ed81d118fd106e1cd8fc70bca1a0c20d838905170a2c0b580310042097220dc39b04d209b407a8bbb0e4a0c1e87185b1052a0974a5088c484cb05e43c08265060e1dcc37f863c872332bc2a08cb6860f0e6c2198325066e10bc20885d51f8e17940648c9306d20c1c834827f189e1ec2183c39b19c60c94209830707120a4465c91111b4e31fc40c8cca86d314c4257870f19ea150c687430783960a22132c7810baa1d5c0bc85e50736080c31b830704ca1dcc13889711d050c1e71b80871ae60084470426582f2080c1cd8fc707da1e0413283370dde10ac064853119c6342c0ec82b905124a5c273841a85730e24148875d02d50a265cd80651a0204146af82771996329404682f12ac600fc3e18289258233d49e18b9084cb05e41cd8fc707da17943c08413085a0f3ca5380c919c6335c9e082951a1634045cd82eb0206357c3da81d90a6e019466590b5011a37ba0bcc7810736175c2da82b9032e0f6c18383fd07e60da487186750ee609c43b6817904ca441430c92ad069e070c46594b284cb0e6c64784a7196a2e5c1328101065250443778cc70a620e42253c1c9038e31a48888c7a84cb0f6c21a4179873632d41f983fb0826109c66a82e904ca38ec41684a7220a53340bc44a7996a33541748b970516040c18b82b320d64784a0b436987fa0fec1ed839b066e3fac77880f5094e2e5c88294cd1bea0da2253ccd50e222db4209810306d20acc78f86d91ac60c7c2448f71245620ac6748c0519f61f347d3436987e6129a183c39b0dbe4ac487142b98f0216d42eb839b08260c1c8828c0506d20fec1fe83f3292e323c07d881b0cea1dcc138876d196a0ae4159832919aa0ba428142b98736104c1588cc71c5e38ec4168b8119aa0a146508d0705720574486481b8bae16d4a4b90e3066e20a21b4c39b0b6a)))) (q (q (ReplayFast.packedGroup 6 0x3284683815d00f6249a038c39b0f0213ec2e9806916da1dcc25182710dbe1db44de83fd121e2a12024c39b00461e0401f85d309f62db400f8085009201cc03883fb07fa03d403f92a7103e1cac1468ea90a9e139203fc78109f60e6c2e983fd00d2243c03f808182ba341a03fc39b09f6174c034867f074101a630d806880e32db403984330712084c88881dd158e01bc7e48a2280930e6c0118781007e174c27d8c4716da007c041826904f6341c0ae90a700920df41c1838114462d945428a91006e1114272404987b6065c27d839b0ba6328466a841319be10cc95882eb03de387460281ab0a5e17e41a488da807f008c00f8083073601243b883ff0b821db42f9803f069e048c1c640498046007c041839b0092128c13889bd00e200fa024c7570046007c041878109660e6c01f804906520cdc13f82850ab601cc03f838907fa1bbc04080ad0a120ccc2a8854d01ca057465c8ca519fa343c55b8cf4815b107c5d782288103109c1fe83e5050a05440ad8f550062227c6da861b08a205746858c7f1812324ca0d819b11a901fe14284b32222454c7478da103fa048c735896101e23db46b38475045a16b4270807f11b6039c586407f996e328c6868cf3186e33aa024c75700fe0f6c80a839b0046007c042803f00fe0514024875700e60a343bd83fd1d1e50ec1fd80f501020ec4534408180fe01241cd8023003e1e043ab8073007e1dec283875b076630541cd80af0286249a03fc0490736008c00f87810eae00fc3bd83fd1d1e50ec1f2855b010605440ad93e3113e1d6c60a845080930e6c011801f007e1d5c041826904da09ec398804906fa0e0c3a8807f028a492203fc08507fa03d41f987810eae0e6c6c9815b08de227c03f83d905b64a2c360866280ff20545bd84ff013605f2024c27b04d20e6c341843322a64b5c02483db015a06a4958929708d901261cd843322a61a0c04182690e6209b43c086891cfa364ca4b853f0be24a5c02483310e1e02040ae8d0b1a1e335c68087170a3d012694b839b25ae09a46af8049254e187a024d29707364b5c236403f8eae020c01f826900e60d3201fc73114aa01b200fc0230f020e6c00f877106c20ffc86585c10dfe00fc27d85d32242311c5e89207214d00fe1cd877107fe432c1b0878b0f1a1db42e083f91332304c3c0803f066a2ad437781bf03ce07ac21292d7071a2ec41a785f3004a11f4a4e859b261601240ae8c6d19262e6c63f9169181101261cd85c10ee20fe410d899a807f0e6c3b883ff2196304c4cc84331af2194c14a401f80461e04259839b003e1dcc13895070eda0ca419b82910efe0974469807e803f008c3c084b30736104c01f8329066e007c02484fb0ba62e5c03f8155032e052c1fe84271d1e323c4908c6882974484349407f89f6174c5cb855b0826311c01e807f084e323c2539447032e1a54853407f996a0e2466f911118f620647688cc7191e50440ee8edc80930e6c00f855b007e0ca4011875700e6012403f83fd0dde3a3ca1d814b028a05dc836817b0a1217bc2a886ca82f7065c21383fd0736104c30d8de504520fdc23a820a82ef007c1cd829081cb0e6c072892682971024148407f87360e24747812311ce0e6c5694049866a0ca41cd804907b6060421381ff05710126194839b082601241fe84270522080c44f818d00621ae2024c33706521e041cd838903fa05dc0b5859b00625284148401f807e0cdc1948781073609dc0248137003e13ec2e98d071942057439a807b87ae08e4463401f809200fc1348023003e4a5c03f817b00f501fe1cd807e803f012401f827704d20ca40118d5f003e0e6c473807b82961d642c98145006e1bbc25084e8803f0cd4194878107364c2c03d83fd003d01ee19a832926161e0419b807b02fe068c6448575073606f44cd83d72742231a0ded41b1219068e1cd8081092a05746718c931736332c6528c0918fe040414c417f866a0ca498587810736007e377815b16ee05f400f84750c6905f630d88db180e178203dc3370736212c6c9915300f5012601f827706521e041cd804909f6174c6838ca102ba05e6a18890c809300fc13480230736012494b83f3079e0f1c3a3807f02fe166c4b4839e80ff4a5c9c88410809300fc13b8335066e0ca401187810736104c02483fd083e109c0c08203200e321c04d817d1335012601f83291abe09dc19a833700461e04259839b00fe0f6c0c081ff0dde05e42988048830306f40e1866528a6166a024c3db0eae0c3c0f780491ee505e644f81811071012630d817902ba338c5cd8d0b1996329462581d90a3e0234178804925821c820bcc8db0da216a455c407f807e09dc19b8781073601fc0bb81fd107215d41a78b5c82ef0e6c30d808102ba26046854081873602040d1407f807e09dc1948d5f00fe1e040bb8c870aea026c486899b2742248a0bbc39b0826080a03fc325066e0e6c4258d931f1201ee1a18d6725ae0e6c82581a2807f0e6c01f829280e71d1c1b3403f807e0fcc1fe83fb00461e04259839b08260e0403984fb0ba633545cb8c6900f605540cb807f1242323a03fc10316da12cc7ca85ff040a31ec60280f528be022c0e7803b0a623a1c17682e71a121ad4663407b972e33540818c6902f203440eb807f1a0a1f1c17b8551105e29b418e4073807e0e0c1be82690046) (ReplayFast.packedGroup 6 0x1240ae807b23820a144588155015901ee1cd8cb90eaa0a4c1488b9b20da332c74b8e0d0f7e30a46048e3504820f6c75f406987362904820890880930e6c1ad403f873601b477e943707361e04638815d27b60d92014c39b004601b400f8781007e0574a1b87630052096c48f40298736007c904802300da156c3b191c1005241a406f859920d65162014c39b004600fc0ae801f0ab601b402492090ec6470465c825505262e6c8368ccb1d2e38343df8069072e160c6048c290052272423c8cee80531d5433480291ee6324a034c7550db64c245d68212809300fc0ae839b0f020aaa01fc01f286e0e6c00f8755004601cc03680490f0201a4904803f0ab61ec483494cd08b62bda034c5d50b6236ec0aa90a7188d01263c085d70b6a50dc3c0839b00d20122036c77107fe0e3c86540699446192c451403f8736007c3aa802300e6156c3c080690e1248241498291066e0cd419282550ec6240c05a8899114a01b401f40718cf631da01fc75500e6166c334803e80db192c36780bd21c22e2201fcbad1ee60e248888b8a8047007c011827b2381008e00f87810eaa0e6c011803f16be3bf40aa912100da05746388209120a2a5475f88e70d5101b61cd835b0f0224a417a85d3286e01b201fc023003e1e041cd803f0baa16c40aa82f51b7603a49ed898f00db0e6c6dd82710f02288c9ce864b0d9e207201fc01f0f021d541cd803f02ba0aac904869f00da0f6c75f839680db0e6c00f878104e200fc0ae82ab24121a7c6af8709004609b48e0827700da01c41b4406d9736332c3ca8cd71d1e056c08182e718da17a463f403f803e00fc00f806d00e31b54a538f8c80db01a4904869f1abe1c24138826d0d9e224a034c7810736175c2da8655286e01264598cfe804709b400f87810736008c5af804900d205746258c7100da08241f68ed911ce3bc4208839880db0e6c0ae826d11ca11dc8e082770d0e41ac94c90b480d30e6c1ad8781073613ec2e98c47214e0bd4a1b84aa8093007c77e8023803e1e041cd80230baa16c4623804907360202024c7810b621754138826d04d20e6c85382f51b7603a4034939d0c961b3c9ed80bc80470e6c00f8269007e008c1be8383052a09543988a1b00d900fe13b91c080470e6c00f802324121a7c13894050e1209a4341829504aa1cc403689bd0b2e25141138387092611b2011c7810736175c2da900b00fe0e6c235401f8736007c01f80490ab6008c0aa8a41120a239c77880cc80470e6c024855b007e007c384802300e2021403d83fb07fa03d40418329015e2414066c6a306d502be03d8023003e0e6c384803f009201c41fd83fd010a03d40418427066e1e04057830f010a03d403a90a7233a312c3468c35019a311c31f8bf50ed2153433c40cd89c6138461f8c410cba19ec5a940838a620e6c2ad86270f0212cc458808302ba02b66258de311f5020e1cd8413214e30d461d8c4505d2042c04182b3062e20c443295511895020e1cd8c3b188a042c1fd8413102a004414680cd20d608640da8c3880f701c41cd80490ab600fc00f870900461e0420983ed1f8e01ec19b80e5071244446278b671896036ca0880311f2e05ac735819301e2359c90a407b81060e6c7e383890f2a05ac018891a80e3012401f801f0e121e0403d83e507fa02b419b86ef00e224a48e785510a9a493c5f188d880e3007c01f8049015a0cdc1cd855b0e121e0403880af82ba02ba056c049117101ee1cd87090f02104c1f68389222201ec05680db01cb429c6d488fa81b730d461e8c23103230e2056c39b0ab61ac203dc39b1f8e0e243ca828a809300fc00f8023073609b40248155148208241f688e71de210443518398809309b4134839b0e12189c3c084b308260124042827f04f61e5445880f50a6201ec1f980cd214e1cfc05640cd98763114625810b0e325544431882f063e52ec1598db5187101ee1cd804904fe22c413d87811f8e1a0c216807b102a1cb41e790a70022357c61d8c4518962f6c38c8a1480e3429c4988d9b12450126024839b0e120e0413886270f02104c038815d019a109c6258b9b18da3404649811d020a3a6a066c8b129fe02be62580ada1b623ec86680da80e353fc1f288d880930e6c7e3804900e205742dc407b82ba0e6c7e386b680e30e6c7e383ed04da1e04853807107361e043ca868318760e9c3968c451776269438b8c4c809316b460b839b1f8e0fb43c090a716fa0124038c27702f230ca024c065073630f45b38fc70bca09b431384b30f2a1a0c2198c3b01ea435431b8c450a62357c6248c3903b202348cd8c4a807f0e6c00f80230eae17246dd803f009201cc4d381510062048c1c48be7084e0a342c3877e80930e6c011801f0b9236ec01f87090f02104c136827107be0124041827f04f603343ca83dd14fa1c6c1d38d5f23a216f45dd85f90a9208c434183e500e2125c0c9407199ae32947648cca8093007c01182710b92051a01fd50119b21d1c2bc847d0eda17ca00fc7810736007c01f84fb0ba60124a5981550252048c09282f500f60e241fe807080ff0204511407b873609fc1b180719a0e05745638a228093008c3c0803f0ba613ec00f80830736311c0248c130ee20ffc86585c10eda0e3c40a88e504fe0974a0740498736008c3c0803f0ba613ec00f808300e201241948337050a)) (q (ReplayFast.packedGroup 6 0x32eca5785e70d0103367938bd9129e1a143954085855632cc07b8cb918521c648274003800632cc65b862d1916044c08b8292800732dc0018caf01a22fcc1398c8b022603340428cb0819b044c5c7803b01b632cc29b82ab220e045c6548113171e02240358cb30a6e0aac07b80dd0a2e1afc6568ca705ce033471988270fb243bc0e98c5f2ac231e2066c2b705ce01ac14d903d0432326450f8325019a074c0eb8c790256317a139c08900d632cc29b82ab01ee0734139860d1c560cc45c7811504f632a2139c0db196614dc1558273171e045465482eb05ce32ac653830710be217471488550d7e32c421e851328d22f0c27b85a718f2176c62f83c1032909ce0e680db0dc232cc29b82ab01ee0384198885f10ea157428785130a2e32c465690f90d7e176c83f8df90c11036e6598537055603dc06d8cb1087a144c77440db99760c846548115171e045c645806b055632cc13980db0652398a06dc3211952045c64581cd022a2e3c6598537055603dc07086e50dce036c656833110be21d42ae86090a1e176c87c433185560c92139cc8b011232cc15580d50f7e09ca190c08900d632cc29b82ab01ee0bb465f885b11062eac0eb829884f71c6465c40d1822204341494003996e000c1908cb101a22fcc088827a81a332dc0018321196203445c7811504f732a417682e704f632ea068ccb30a6e0cc4654811701a10cc615583070653217c192c7c3185103461908cb101a232cc29b82ab01ee03845b58c8b064a1efc3e287c910e22034432855d0ac6143c28b8d65195a176c30486e7295e3edc65d8681196a17b4a328327833631e2192c2ab18510c86659853705560c7c42f885d0f8621543e683211952044408a827317e50c861558cb305d60b9c6558ca706422fcc1928cad185234e45c74325a34e3c3c2ed85dd032e22ac63c43218556043482b8b8e863f0aac65980f70aba144c5f9811105ea32a2001ccb3196e14dc155800d17e60434088810f19520bd45c78c8b19660aac07b8002862f444463c400380ca217c42d87c301aa000c03c430785560bd4659400d996632dc29b82ab01ee0384044800d18be019c0eb88830fc2216c43d855d0a1e145c2898cad196235942ed86070b420c167db8cb4801b32cc65b8537055603dc07080df01b2003464581131f122e3c654803b00f21f2443282f5aaa232e2042cb8f007632cc29b82ab297100360448cb3196e14dc17a885301aa00340428df3196102160328b8f010a360217ac2ab196603dc3df885b0aba145c2898cad1962360426f8321171d0aae65980e109660aac65a84c9097a32b47848cae85df019c62f42e9986a0ae61418cb0855732cc07082ab1972132c7db8cac855732cc65784bf19710a863ec81c703920a6663c828ba222317a144c4db19710a0e0cb819b18f204948c6427f9cc20adc13dc6bf194d09ce6148b8e83831cf40e0426d83062fda134d1bf17aa2a1c755813484cb47b4337920a84c30f944f7424b87c2092c20c42099c7208d420b8f11061e0a5c104425ba4b249548174255919a38e2125c1ef0aad090e2fd863303de4e8a118c1011c0908a63558942844f17aca4e421b833a010c08f808b00d6150c17680d70fb220043e68173013e176c287850c842710ec28a8bc32726027a105c593283d082636c8a00811b02347a742079afa0072102c7130abd080e40487fd024205cc2ed861a840300bc00f41ff80a6326a0fecd570ef1070e3028180837b1b743258f43055234641938261060906060de818115561d7c60a41bf87ca22ea0c0c1810ad62ac46d481bda2562aba0c0c02f143a1dcc324875504e250cc34883931ef64c441a582351c72292a0bec4c1034505de1d28a28829b025c36a923d029a143407080f10ced0536249818102ee056c0a686210daa48f404b827302f9064e12c8247006d05f60c0817703263e7c0be4193830205dc0ad814d0c421b5491e8097032506d608e918483472ea403c4193a51227920c0c6d519361aec392417f8e8a1d3472492d682ef1b54325866d0daa48f404b81770be215f44f24177a38205dc0f5817d8daa510a0bdc8cf079905de2a48097148d056e04b86d509261c94733854b0d7644f433690f900c2056c2f5872f0c79056e5fd85f104862a0a0a6c6d51ef9052e035808f0a7638aa0a3c69708c5050e35390be80ff01fc1508b1c80a7050c081805300c200940a3892f0d9a29fc27441438eaa1b548798142828f052c0a183d5214a040c3508207040202543669015028e1bdc7e8414b82860f548528223005e47843bf90050206014c012912b29420f5411a86a116fe07bc81a86f902961bc487f8ad115362bbc2b38abb15b24034562414b844640d4017877f29421b348958235052e1cac393830f04ee0a0c10986c325ca052c627859a82970af443489f30acd051e36686bf0e49050e11182b120da50e2081c223005e097207ec47b1a3103a636d921c81cf08e47a840e587d64c1a06dc5171ad61512066c0fd245902f629985111ce502be25a8cc0815b042c6f68e8b0566143c7b640838fde211c2d385412a223c0a040c04100f252f40808c8c80ff0a840a6407b9ef62532034c6371e8e17c2024c4d9097e2e7201fc1c3122a0702014d0eb0a19008e25784ad01c246ea00fc39b003e008c2ad806d005212cc01f864f00d2) (q (ReplayFast.packedGroup 6 0x260ac8c8b1966037403a821b18be07240048cb50c5e02143e287c9101a21948cf80c5196203343ed8bf2819b067c06640c5996614cc18f4027a0ce31e2004c1591916086c62f81c900ea01940018cb301ee475465785350232044465480090f8648b4653822f004e023c0458cb118f204c40624027800601d40ac8c8b23aa32bc08c81111952019410d8c5f039232cc29a80f700121f0c9168ca7045e1d3c06e82831956032c65d83bd1a5a04c48728026850701d40ac8c8b23aa32bc08c8111195232cc29a80651a561efc042421b800604b47354159843632b406c80e101be225c65480dd0f3a2fcc0898b8f00061d243a782ab19662dac61487bf1c7a05642878513196211041138c7904f622440ce8c35024e017c01b8a79045e326481e8ca684f7000c06f80d905660aec15b8c99194e089403088cf056105661558c290f821f3401d80030e921d3c07b80df01b22dac7309167013e0acc15b80d71932065c6538c79044a018432282b1033a233c239834502b230d210dc0d901c2037c44b8ca901ba1e745f98113171e000c3a4874f055632cc07b8b6b0a2e086c63c8f651cc2067415982bb186a3264093805d14f2191421b865b2275086e06e80df01c21e745f98cb30a2e036444b8ca902262e3c15580d71cc105262ed814881af000c3a687490e9e037c5b582b3056e035a0a4d1a71961035e6a58ca6810b2e3c004c2ab1cf5001601781270415000e068814901b2038400180df01ae322c44b8ca900122e3c0028cb5055632cc6148e610f920adc4328ca71d2632ec35f808503eb14cc658414981b2038400180df01ae322c44b8ca900122e3c04480650bf20aac65980f70a1e144c28b8cb1195a11041138c79029232ec29c82ed0e2e30a43df888111061bac37481d11b95052628780031966144c6588517195a11041138c791706368c06c80e101be035c6458897195200245c78b6b0d7e1aec3598ca70ea20b9c15b879b02920a7471e831882932dac1d483ad1956517c0a440d780122e3c01d8005196a000c1558cb30c5e1fd43e087c50f921f3440688651ed631e406b8cad0436143c28981f484370aac65980f701ba45fc04f855d186a14cc15c40d780122e3c0028cb500760aac3fa87c910ca1f043e68cb30c5e000c06e85171e1e02f48bf82e8819b0a0c61a4009800a32d400182ab196603dc06e810d02262fcc645862f001232b428b80cd032e067c0cd8c3518f20a0c59d8cb10bb614cc21891a6819b04345f98cb3001232b428b8005196a044c645862f022a32a415580f71e1e1f54432827b0ac900260048d39195d00260868bf30112044c64581151952001465a8003196603dc0668cad0012143c2898cb108822e0c11385db18f2066c0e380d702e6046c0908e6b18bd035e29a806b0c5e201440087fb10ca035c403905f062607e2004ccb30a6a044c645810d17e6001465a80030556037467c885f10ba38a442a87cd22fe30d410d80090932168c7478c5e843704345f98113191645fc61a80f701ba027c18381970336176c0bacb3b18f103360898c8b021a2fcc1558cb301ee145c0238cf910be217471488410f9a51b4718898b013e317c2c08c35032e26b2002c003196603dc0668caf00d614d416e8bf302ea04540898ca9191600146568517008e086c6558cb90e3202bc42f885d1c5221543e68545060e19e42ed883a8437044c6458115195202241558cb301ee0bac0e5827b1d1500160ba81131916045465482dd17e6022465980cd195e14d4035800301ee038402a84e3000a143c2898cb108822e0c113848b0bb631e42c981c7186a3f0410d88011976035c35f8aac800b05d408a8ca905ba2fcc65980cd195e14d415580f7000a32648b387d510ca09ec2af400582ea138c08a8ca905ba2fcc0668caf00060aac65980050ad619a465c87190e5a253a002c113191632cc29a82ab01ee03745768e690c4e176c2ae885d0ffa21543e6830720a645fc0028cb1186a17ac1418e6d18f231540b9417585ba2fcc65980cd195e14d400180e101be03645c781191916225c654808505ba2e3c5f982ab064a000c16e8bf31966145c65680d901c2037c0668caf0232322c44b8ca90556217c0ba85591d66449c578894e82eb32cc0668caf0a6a0aac17a411997e62e3c01d8cb30a6a16b415580f703de0cc408c87cf0ffe202c42b885f061e30a43df82f7195a05d42ae8f6b0a1e144c115cc7903eb08ac6584175811232cc29a806b01ee189c6cb85db060e144c65885eb18f2066c0e381f502ea0f9c441430781ee03748bf809f20a60ba217bcc290f82204c3df88470076145c7f8917f1ba238c216ec2ab021a043c5c78c8b1cf632cc00180cd195e043c6458111195214d415580f701c21efc3e387c9110220bc43282dd0ac6189c65c8e4d19560bdc3c887a1197619e437642dd822232a4139c27b1965036e1f284151a5610cc46040cd819a03460688bf2819b2dac07080031972475465682ab196603dc28b80cd195204545c78273040a32ec06d94af26de32c43cd94a30e22359a102c5390409036e6568cb30a2e026400182ab01ee2dac340868501b632c4299855d0c4e2bb43d0838a84e70cc442f40db9142368a066c00323aa32b4659851701322dac0708cb905560c3c38c80cd09c22e3c08c80850c6e35e416e85391962) (ReplayFast.packedGroup 6 0x6c64c8ca708ba117c10e823c809b32e4654828d0e3202b41668aac80370a1483d8c99194e013432e821d003502160458cb919520a3438c80ad0abe0bac173885d1956329c3fe8223059a0b5c6da40818a2e327a03fccaf00d614d400081eb02ba01bc3b48a891956382c653406f995e32ec33c903b0e261ab2022c001008a008404384e1195e01ac6598535021232e401784b3025e00cc0158031003a32b463c8c35023e06640e3808b03de2dac65b862d001a2fcc0378cab03d20e14796801f00fe32a438c80ad05ce0bb465386bd197501fe65b80010042021c65c802f005600746568c35050a0bfcab38c990cba01fc4d9859b17be436a03fc021010e4f4c3d782851eda3e045ef863d1ede2c3a037c08b07ca466c7058ca9194e0bec16494d513a20ac2022c001003a32b463c8c35023e06640e3808b03de2dac7358cb7008a12cc2708cb3197232bc1c881090c5a22bc035800d17e6013c0b581e900e632ac8cd8e0b1952329c14294d5193221649bd865d1fca18f403f40459cd632dc61a8001003a32b40258c79033207bc834910517e606ec07d8213196232e464c8cad0cba360465784b91a32273200ec4e300aa2a3414293c0801301cc2ca40078a2e32ca002c02f02a9000e0178156800303440028cb70006322c659862d0a6e0aac07b80890012157442e885b10c21f34406800717f2027c00080450076035464c8b8f050a32a418880a2800f007461a80031916001c06e8197033605d2004ccb30a2e0024656401d9966001465b8003191618b429b82ab01ee010c0cf800d195a00249cb809e8013001c65980e10a1e144c87c8cb08007001465b800301c2037406f879d022e2fcc6548009186a00743ff806f05660adc06b8ca718f2074c11782b1033a047c16b406f803a1f3c06e80df01c21e745f98113171e00ec0038cb301ee3e4c44580a1195a32c428790f8803b037406f80e10f3a2fcc0898331171d00260038005196e2cbc63c81d30006002411280dd01be03843ce8bf30112044c5c7803b022e32a46598005196e14dc1558c2918061f0417582ed05ce1f346558cbb194e0ef415886bf0566222c658400981ba037c070879d17e602240898b8f0076045c6548cb3000a32dc29b82ab193230a460182bb0f820bb417387cd1976329c44586bf1961001e00280030e9e176c2f88007032e000c06e813106960632003c0030556001c5f980091916044c5c7801d00de317c0428ae1010231e2042c3250ffd020608b8ca902262e3c15580d7112101be09691e4803b001465b800303ae076408c4009800e2fcc6598005196e14dc00182ab01ee18b40e6800919560dfc62f800d195a0074303887b101e07da00ec005196e03842d385a1060a32ba006c517272e3c3a004c005196e0734659862d000e2fcc07b81f7000a32dc0e68cb30c5a022429b82ab01ee201c407887110ca18242ae87930a2632ec65886bf20fe0034441806b195d001e6598005196e14dc00180f7021a04440878b8f1952322c032800706fe32ac20a82eb17f2201c5d58316800f32cc0028cb7021e322c316810d01ee317c60e880b0f860212002c003055632cc07b81591916086c0028cad00122e3c04080410f7e1f043e287fb0f9a20340038c79003a3c3ca2381f717e6189c0888d971952176c20a81731956048406c401d803a0342003c005195a0aac0ac8009171e02043df8853000e000c65980dd0262063c8f38148803b001465682ab02b200245c780810f7e214c0038c8b000632cc06e819b019a31e46588131031e176c8d34009800e0564645800301ba04345f980090336067c63c8c352a1601449214009800a32b4659810d17e6145c08a8ca9000e000c0ac8c8b04360aac78787cb0faa1fec4328ea1197600241bf83bf1076317c0768c788013000c3a4838e800f0014656800302b2322c10d82ab196603dc0cb800718f2002408a810d19522fcc8ba80470a2e3c3c6ed87d10faa20344328ea11976081c6558433082a0bac46181f914ca15cc3178535196a13846574009800e31e40cb8005195a000c0ac8c8b04360aac65980f7171e02040208f650f7e1f14a238bf30ff6203408881f71952189c20a8d971956176c1bf81730242317a003c197000a32b46598007171e3d940684007832e0014656800302b2322c10d874d0e920aac65980f701ba2dac08a810d19522fcc02385171e1e035c3e887d30faa203441788651d4232ec1038cab082a0bac0fc831b0aa601bc1778e12800b000c0ac8c8b04360aac65980f700122e3c08a810d00aa32a45f98089000e32d48ea84e3195e01ac29a80c504f6001461a81bb0086035c04e87cb01b6220c65582ed003a32ea13dc159191600245c78055021a2fcc0038cb5018a138c15588e8818b000c06e81970336067c63c8c351f32164c8fc400780122e3c0868bf3022a32a400181591916086c1558cb301ee037431780c5032e066c0668c791962035ca85853308d20ea41e18001000e462465340c580122e3c0868bf300060564645821b19663c2c407886504f6031421f8441195e32c42898cf884f732cc0ac8c8b0006086c78588090f9a18bc0048b8f021a2fcc08a8ca901ee3cc404f827b0a261104658421b8396072408cccab01b30dfc62f40c5821a2fcc00187490e9e03645b580450086326461a81271f45))))) (q (q (q (ReplayFast.packedGroup 6 0x12cc5c78217045e08145f9422f82120004593822b8a1e148465885331e39085e5c78cb31916081c65b80f7195a029c2598197044a085c5f94225821200ec61487c10f8a1f34406809f20aa3dac287822a842f065c5c7806f196a32cc0d68c79038e3c6a103c06f196a32cc0268217032e081c62f8003171e08bc1128c8a845f081c116d15318bd08960e68f1a840f01bc65a85a1040e32ca10bccb300de32d431480f7195a017c026821718be16844ba4205809a29bc19388ee82cb042438140f780de32d465980a70966013407b8cb70c5214dc1028c8b02ca317c0018b8f297a2f1c3e4819710ca06e47394165839a042429b86290b42059463c8121168a394c3fc819710ca06e42ae4165844a06e42ae885f0fe60592112c197035a00345f9420581ee32dc0378cb51966081462f85a1040f18a44ba4205809a00040ee8003040903de0378cb5009a000407b8c8b03c2081c109d497042a37044944207800203dc64581e1196608165c78207041d03de229806f014e013407b8c5f09de000e0918051000503de07b8b8f040707240378cb51966013401781552966065c0928f0b18f2080c0a3cd6f09f503de659806f196a18bc084804d297a1f144068c1d032e0012065c00101960bac65d8769195503367698b8e80df32cc05384b3009a00040a38c8b019a32b407b8b8f026632bc65c802f087222bc0aa94b3032e048c62f8205196e174c3ba806f0ed24f92105c109183a00344078bf310ca006c2ae4205821218b40418807183903de07b820a837300042878517164e2fca07bc0cd195a52f43e488650f8a20343df87fb0fde01d46458109014e12cc0268001032e3d945f981b9035a31e404581c703ee18b465b8e6d0ba6317c07b90f115c20814a518d52819b322c105821318be00bc0664213814e137465784e3171e0424259804d111a169c2e98cb7215a108c30d85db0392065c400880d15c2416463c8413024a079c0c18dcd2689082e0268004828f32cc05384b3009a00040a38cad00be138c26e8b8f195e082c75b8153042e32dc08d8c5f0b4e235c781420b997222bc6598b8f020a32bc0cb81b303522fcc63c803b18521efc3e087fb0f9a027c82a850f1962110487382490416033408d8c5f039e020c0b98c19196d051e05384b3009a00041098b8f026632bc65c802f087214d40aa819703662fcc02385171e1e02b40dd87cf0a8a21040a34213800252f43df87ef040e083c0ee81db18be383c63c4207832e06cc7b28bf2840b04245c78065008252f4a2387bf0f8a104c40681f70aa6220c1728313195246d414840f790ee3c12053c0a7009a259c65a40a78ba20136659804d196a029c08c80f7129107a62d0820481ef03dc65781e9087e32cc0268cb5014e18a4102cf17196d07a60f48b8f1966013465a80a701ee32bc656901b01c207e6a5e87c910ca02f40ab41e9814e0004891411989aa32e207bc04d196a32cc25e80a703b20602053ccb9115e013465a8cb30002029c08c847b03d2137c0fc80f7094a08143178629191632dc0f08215225a3ac43b78402840b05744c940f7997232d4773823301ee03c465b8e8f0b42317a0fccd6f0f0a045411988a883d332e40268cb5195e07646b8815d12f907662cf85a3196e06367368c5e82b325644af869912b5046665a8cb3195a406c2728d65196214444ab80e18c5e18a46458da5196d029e65c88af009a32d46598b6b045a11d423288f50e8e1cc465684ef0f0600bc0709145014e046464c8285044632a46538719056e2fcc2ff81b919163d2477a41198cba16dc0bc404d996616040008b6b0b26164465681190b9a01342878159171e04cc6578cb9031a06ec2a28679036e4e640ec828d1d821c8a0ecc0010b0232cc2c88593195a0464026850f02b22e3c0998cb9195e06ec2a285cd031a06dc36b9370837710e44248e291026217c8d28c99050a32a40858719015d06de0ba945d1335063636d8919240a4bca0bac6990fed05660a48b6b020a0104a5e87c10f92204c4328e3108c2119c6578437087632c465c8097295e081432e8cbb19323e143428a7882330564287811882b332cc2c98cad029216040009123171e0104a5e87c1102638c42308caf0876055e6c08cb08293000425a84cd195e04cc5c7404d809a164c6568cb3000225544ba85170ab22fcc4bd8057164e3c7c05c404d9966046402685cd12be05160ae8cb8809b164c6568149195e14d403585cd0966000428b851117e602445968057164e02e46458197035a051463c808b038e055c5c7804d1972299c1428c990cba05744cd4157838e0424a5e87bf0f8a1fec40681f70c5a32dc7368c5f0b4a177c57041498b9a164c656859116d632e445781490a2e14445f98cb100ae111c5a094ae829305744af41198b2632b465985810002046465781331b022e3c65884cd008252f4288843b029104662c98cad196612d408c4149a2621f0208cc0011282175c1ca851717e6015c5938eaf0171045630d8981196d04362618cb881ef25e4076c60312f903860aa81510252165206fc2410521036e2a58cb081b306dc3c78d110a4a1ef206bc79f05250346180854b1d550336091820a818b2bcc6b88b24815b03fca8b809e8147132c65c40a1a3ca317a04ec5390a6e32ec4688cb6803732e4000850f01720acc026828520f6) (ReplayFast.packedGroup 6 0x32b40268023038a036c5c794bd020a1f1440680df0a6e32dc31b81e7191631e40cc81f681bf32e46598b8f297a1f244328627099a39ccaa8850f0a2e32a406f8bf281b703c400094ee8047013465686271966036c31b8cb70a6e01745c784e10baa42ac011405d80021334a5e8105017a1f246588865012e52bc2b1805d1971036e0268cad0c4e32cc0008c8b01b62e3c05e8cb1012e151ca5780f501db0bf414940db800613846c080ed18be036c888854d008903b66568cb3196214440848627000630d40e48f3317e6334c0cb8c1d1012215477540e3a20a2fca06dc4e11e6902f6a5e8e81017901d62a694af0bd6400c312405d8e261c1465d404d800e32b201dc4ef03f1001e65a8003186a16146b8814512dd000e02680070006317c8a986408007000c003803b025216540904051800a32d2001c03b195a001c65a8003000b133c65c40038006017463c800500ea01445c74075991600ec656800700060134313800100821f144068f6b17e6024402b930b164e054c0a8865f068e038a002c03b195a001c001800116d6001465b81e1196606e40288b8f029203dc5f9853926162c9c65d8dbd05aa2a24a9388b50c2d0146028802f02a1001602e8c79000e32d4001804d0c4e16845a287f910de170c2c0800480bb00ec003800300ea2cbc7ca901b00b901d603a80070c7e013203ac03b000e000c7ce91ad0b2a01760aa815300ba361a020c0410fe900ee659803b024216046578007196a12f429a804d0c4e07640c085c30f0e11ec4338cb9108e03b424e405f8a92527487d850f17e603fc2ae403b80be00040fa8cb302462fcc01d807501b610fc0038cb5009a189c26b8c290f9221940a4850f0a2632c404b85471aca055ca8c871102c232ec3898cb882c310fc313800119725544654830101ea28d44788a690521055e00085370a7232dc65d86110e0a12c20a4c007196a135c61487c910ca1f1440680f900060134313855d0a6e14e42998cb7197632c48f3809704fe31e46548f6b013a322a091c007196a32cc0918b8f020a135c38181488247017c000800c81b710fc02f8007196a000c02686270002046c091812518be31e40e780db17e62c9c659813303d205843fc88650292021c5c74149800632cc0008b27000e32d40268627020a135c0a341338966137c5c781050455036e0918c5f024a31e40e7808b00ce00ac21f8007196a0134313800116d604cc25984df171e32e465980f91852036c3df819b0fde322c5a28cb703c215347c280f519760b947a641338246317c0928c79039e046c0038cb5009a189c0f481610fe6362440587c51ed6322c71b8b8f051230a2003c149031a04cc0038cad00be164c21f8ecf14d61b6c7c54007996604cc0a48001009a000c0038b8f01ee14cc0ab418d809a00040018b27261605240c685c90b263a320c6c00100062c9c9858dbd02a90526000804d0006001c5c78627195e04cc65988c90a6a041407b8cad0b260524287855d019a217a0a4c0f7195a0414001804d0c4e00047da8a6b17e611046148cb10f92144c6c84133809a1724090c003000903de001804d0c4e06e4a5e8e811ce5001e89185c90009000e02686270002065c0038bf300ae06cc0d68c8b18f2022c0e380f7195a32cc08481f710161f0ca5e8b8f031a32d40998149000632bc62f806b087214d4090820a831b01340038bf3036653ca07bc00717e606cc64581ad18f2071c0cb804d0c4e32cc08481f710161f0c07b818d171e232473d418d996603dc6578535000e2fcc0d98c8b009a189c0cb81090002007465a863f097a011c0c640f7800e2fcc02b800101ee07d60068b8e81ef001c5f981b3191606b463c81c7009a189c0cb8cb3021207dc40587c301ee39ea0a3c50f0a4207d42ae40f79966002626c8cb8800f01340cb8627000e32b40048b8f01ee322c6598147040703e461482250f8a32dc4068ff28353329c5c28ca8828f190431e91d5119103de0048007195a065c02681a918f208b45c78627196632e406dc1cf007603e426c80a71852143c28987bf0f9232c43fd886515c2176c87c91bd0a6232ec38985628013001c6568197009a000400e8cb5001232cc07b8c8b035238dc63c84b309be32e465788af0a6a454c62f85a3039e04840098d8d11f20b9489a867901b61e2207bc04d000e32b4000801d2795011e0e48c1d0b46085c403400d89be021a003c007001303fc6594007832e01343138001000e32d40048133224632cc65784b30a6a0032004c197171e3d946594003a2461724001400788a62dac2d6800718be011c07b8b8f0012000a07bcc79009a189c2688c290f8a20347b591531915011e1458007808e065c026862701ee168c2d08caf196e001c0d48c8b183a20243e6809f0a1e14548748cb0800f31e40238197000e027c7ae87ce81ef065c07b87d11e1e32ca07bc197009a189c6c4880d21e2307463c81a91915029e61480f91ec501f617280f480df01f45c7404d80de32d40a380a7196603dc3178c8b040e32dc0f0804d0002084c2764147996603dc0378cb50c5e322c1038cb7009a15340a38eb081ef080c8a98c5f040e32dc10180f7195a01bc65a89750b4632bc21f854d1e561c7c7584203840e32dc0268c8b040a000c1018c5e842f211c3f78499002e0582102ccb3191603dc656805f014e)) (q (ReplayFast.packedGroup 6 0x1afc2ae8539197500ee32880f50c4a06943d5870c802f32d46588003186a2e3c01e8cb309ae18a429b80792a321efc3e28847107e009c00b8cad1fb200ec6574027908e18a465885470a9632bc65d859f0e26340c33e87790b89005e65a8cb30c522e3c26b8537000630d401e80790f9221942ae850f0f7e1fbca378c5f012e019400090f90bb6402c00b80f505ca2eac63c812b004e12248f58a1f2381009e5c78cb51966135c0018c35007a01e43df87ef28de317c00b87c910ca18a429b84ed01be32e200bc003186a07740f18027191500260018c350102005c6598003186a010c02f8cb500aa11040798009171e029c614850f0f8237ec09f8581013e0a4403084ed0915027e0018c35008632cc00b805f196a01540798009171e30a43e08dfb027a0d5409f85810f7e1fec44882b3014e143c22080970a8e35941488ea90cce0a4c36785db000630d4000900f01ea07144f290f7030e31e2004c01700aa06cc00440398882461c6b240099966005c02f8cb500aa03cc0018c35008632bc04f850f001204fc3f187ed0ff621bc01c8cb70b3e18a42e140398882000c61a8227170631e42ed8fc121ee322c0e880391955002604f850f196632bc29a801700be32d402a80f30882025c00480010b021ef432d8cb9015a03142cf85a30b6632dc62f854903d61b3c32580f5201e32a4aa8871910be21f435740c59966002402f8055002e110404f850f0b0202b465c87bd018a1c646548285238103166598caf0a6a017c65a805501e603fc2b1885f10d605742e240ad8b0232d431385590189027e6598caf0a6a017c65a805501e603fc0018c350086000404f80ad0f9e1f5471487e710ca04fc2ae8cf90c5216bc6458cb7093a0ad465c87190cf20c0465440f3897a09d4657405580be32d465980ff000630d40218cb10a26027c3e787e7027e046400b8003186a010c6598cb51962144c0798b8f00aa160407f809f0faa219429980990aba16bc89a8caf087e137c2478f0d091503ce26b80a680bf32cc07f8003186a010c0948b8f00be32c476a905480bf04a45c785ad002e32cc07f8003186a010c04c8161195e23240be80a711221efc3e087c90a1e0acc3f787fb1bf6219409f858102ae322c0a2805f196e3c0c62f91e5222200c4756812f18f2074c0b885f1075203ca02fc00301fe02640b08caf02fa1f2443285350882025c31b805f0c0205220a2c161195e16b42ac81450c65055e6598003186a005c2298157040632dc313860122b63f0463c412982ce005e6598cad014632cc6568f0f0f9e1f9c7b28b8f000630d40218129196a005c2c081a9027a063465784e1004617420c6cf0f0f9e210471487cb0a2e0224035818d0872151423187ad037308dc8f141a9800630d4040c11d023e0a6200bcf0f0f9e1f9c07f80430102005c09f41299e1e1f3c3f380ff0b0a3bec00b8080801332cc07f8003186a010c0048cb5025232b426485851e1e02043e78017061504a60048cb50e2232cc0018c35008604a465885130a6604640564129825210fc0048cb50e2232cc0018c35008609d40d48cb70c5214dc05695190a1e2e3c6b2805509be461a0d4c12904ea002465a8cb30352322c3178203171e06ce26f8d80835304a413a843f00020ad40cd8b8f09be1bec809419b812e000c61a80431852029c2878d65044e05262ed814918f104a60048cb50e2232cc07f8003186a010c04c8caf097a14d4056850f0a2632c404b84410336322c09482271b462e0c63c85970bb606a45c7814902f906a62208039029a1ef2094ccb3195e14d465a84bd0e2232dc31495190ac62e3c42d808318be18e4094419b8a6a000c61a8043097a02b42898cb10a1e03fc317905f10c220340fb8f6b039a31e41138cb6831b14d40cd400980121c4465980ff000630d40218099031a32bc2708d811962144c299809f0f961f5442988650ac206a46b991d5191618b465b41a98c4e13846c08cb1196632b429491a70bb606a465b85fb12a906a6793854d10da18720c6c7111966000c61a80430a6a0634656819b8a2e12d4056418d8012059e000801c80131c4465980ff000630d40218b8f1eca32b40048c29014e1efc3e4850f0a261fec4328cb1012e058465785350ac6189c0a28cb70c022e0c63c85db1f820524645414581fe14d42b18e630106322c62f91e5025605120b0c4dd1b0100266598009171d03ce8de80f282af000c61a819f0c5a080a0a9c089000630d4000811d03ae059ca0182e50fe22a1c3e6917f191505260018c35033a047c3df87c10ff61f340b98003186a067400081d303a232dc6558549117a1e7c0d441458a2632c404b850f000630d463c819d0c4e15540948b8f11220acc0ee8003000205ac896820f0042483a094c2012969048e180830d195232ac083c1071d3d048608e85a70c163c0a07bcfd926c23bea06dc5a70515008e000802301b6003602a800c81b7008c21f86271966000c61a8b8f007a041406d84a901e214c465c84d91dde037a06dccb3171e04140018c35007a189c00084b309ba01e465c87bf0f8a1f2445787ef101a219406d80df0a6214e407a893f1975037e45780010ac655443898ca9043e32ea06dccb50c4e000c61a804d196e18fca3781dd18bd01360018c3503d607840f38c5f191631e40cc8c1c8047189c6598003186a) (q (ReplayFast.packedGroup 6 0x1bc0e981d1196e32ac2a482b5081a3aca037c535001e32b404b80011c560b9407a854b1976023437282ed194e02bc65480598a1e41ea021c535000e00e40078cad00362e3ca5e87bf0fde1f0c082806500023c0c65b86370c020ad463c82e50116073c7154039800630d408d811d0141006e00b8bf3001e32b400380970002013c04384b309c232bc65c806b087214d400d81bb0352126c33c854b03e200e465587ef008632a4085871905d651d415990ed102a31e40cb81d10109010e04b800101a2234462f8f03196d00e621c8003186a012c41e885b234a118c64c8697050a02bc0858ca88037001c000801717e6013c04384e1195e14d40078cad087201ac65c84b3012e000c61a850f016e3dd40cb8c790116047c00d80c303a6073c65b807f18bd005e0018c35002e010a00cc4b91971005e003801318be097c65b81d7000630d408e80670112003c656804b000232cc07f80170a6e32bc2a38d81150e12cc27082e51bd601ba00bc4b50a6a3c0c2d387f910a23cea007c007000630d40078bf302c232bc659800901fe067c0ce8c8b18f235cc5c788c903461efc0098c5f0106097c65b401382564792007c0010a4201f2003c00300262fcc00b804f001e001c656852109be00e2003c00308a61674003400f80262fcc00b804f003232dc65a8003186a0004657859f001e02dc2878521196632b47f894c11315003e00c8cb7196a32bc2cf8391000630d40078c79023e004c5f9819701ee32b42908cb30c5221cc2ed8cb9237a19e43478978802f006465b84f1002e32ca00cc08100262fcc29085230032000c61a8c99196a32b42c2859d197219cc6b8865d02ba2bfa00cc08100262fcc00c80b3000630d4291800f18f200045b58e3500b2066464581e123290166654801317e602046598cb90e3200640598003186a32d42908cad0b0a1674a7189da8033000c61a8cb500262fcc0408521195a16140258cb309921674287800f18f2047c0008059016a065c77d809f0fc61fac3f687e9191638f43fd882f108a1f1415a846708c252f4172865b00322e3c04c8285020632a46538cb9021639d438c841906390266001801317e60204290859d195a000461a800f18f2047c2878cb300b202d40cb8cb51df6012c26485850fda21142338c990cba32e202cc003186a32d42c2804b0992013c02c8b8f193252f43e088131bf6119c0a08239120102062a48003186a003c63c811f00262fcc65a8001010232b404c80bb01723db40cb8025171e3bec3f2850d0fc6030c2ed8f128133000c61a8081195a15240078c7900262fcc65a800105660264012804f00b214345c78c990bb613448338c8b056a0b941518ca7043a0a6c41287c3297a32ca04cc01317e6000404c80b6813f000c61a8cb5001e31e408f81c7178a32ca04cc3e116d64462040c01317e6000403ecb6b21123ed4013c3e12231003e0098bf3196a025c0008cb3001e32dc2a485eb03ce03d487d82e5195a1324013819723ce06440108131016e02d47e5850f05661da417f8cbb195214e42424027996632d40098bf3001e32dc2a485eb21f632b42648003186a161402581e70002025c07a802718be047477d87e30fda38f4423884528da32bc6b2850f08c2006403e91610356322c31786a480fb0b941d482ad053e329a013c00f196e079c2f58549012e00040958195080a4d12007ccb300262fcc65a84f1000630d431480170102029c0d58c8b039a026408481f71016201c40787f310d62194a378c5f03c604ac0078cad0a4203cc7318027012e000404f80f4801f042431481cd03ee203c432880b10d61f9c403809709e2000c61a800109923bec731800b001e009c03e80d4814f02040098bf309e232cc00b8cb5000630d44d98521195a16742c288ea8103004c5f984f11966005c0278cb50c5214dc04b8003186a00040cb89b30a1e1484656804b0b0a1324040855d10be38a43f988411fb251bc2308caf18be10dc2a38f9f01d626f452b4081996632d40098bf3032e13c400b89b30a4232b42648003186a012c28788150c5214dc0b680c1017e04240858c8b195202041648e3518be329c64c85a1043a09e42b885e2802f2e3c0828016813f0b940278f6d006e0acc151821918c2329c14d93d1024502663158003186a10dc2208447195a32bc2c284b70b3e031a009c003186a004c02a8c8a8027000c61a8013008731e40ce8008802713c404c8043196e17ac5c78cb5013e32bc262854901f232cc004819728c635e40098c5e813f13c404c8043196e078400082b50a922e3c04b8003088e027c63c85eb0012065c57d818f0322008409882ad07ea09a204fc447000630d40ce82750335026604f81b3195a151c04c8cb5000630d465980090a2e065c0ce8c790102317c0538cb7114243a2053c0ff0a6e16840a9409f996a32bc65984bd195e32d40018c351966002407f8197033a31e40408c5f00260a0465b8629013d004e2d18535000630d40008b6b0c4e027c65b85eb056a479c8b082e50066004ca4e81d51dbe0ee4655409f8b46047429a81d7010623e4090885b10ce158ca4c85c48103518c31c8d7480bf000c61a8055833e0022021cb8f01f2005a01dc54d088e35942878097000630d40008d811e5612cc01d804d03ce07840f68807101e31e46458cab10ca06647a58cb3194e) (ReplayFast.packedGroup 6 0x9c01d8511196500ee0038cb10876000c61a804b08c220f442188530fd213dc09f85db032e066491f8c78804f003c0284015801e32d4002800f196a00646558015004b04246594015800e32c404781cb05f200945c7843b000630d42c2804b1c561f647df87e7108238cc40384610a1e14545f9804f13663db40cb82b3020e3bec654801520f60fbc653402580ca13440808deb0081007608f8c788033003c65a8cb7000e32c40018c35000232cc02f81090c5e2fcc0488769197600645c7803d017a135c3fa9519195a1efc3e4871700b638f44328ca9028e02e483d82410566329c64c821d07dd00660078cb51966000465b805f17e602443b48cbb002e04243178019195e001c658843d19721c4c81d8e2910be417a00cc00101221da465d81ed000e32c42a680f505ca0bfc6548cbf0e2e218c1a88879195a1ba421f84df1e6d005e65a84b3099212f46568f19195d003e00b8cb7001e32bc00e80191959007665b8001002e003c657801d1be22e3a00bc003186a32dc0138b8f007a040403c87bf0fde005c4478c5e802f32dc012805f17e6016c0488cb3002e06040078caf000e32c429d843d000630d40138b8f007a040403c87bf108e126c3b387c910ca1f0c03585ad011e2dac0f5803b038e086c0e58c79195604ac1c28ec5006e08642b787ac807702440038cb10a7610f4423849b00d6023c000888305ca032c07a8ca90aa232ec04686e5194e01642af402780020074012c0071962003c657853b087a005c656803b004a2174013849b00d6023c65981090a22528c15087110cea000c61a804b000e32c417286e519761544387856b0cb63f6a01dccad002e001c658800f195e14ec0018c350c4e32cc0848511017a15745c7885d0f9a45fc0714027802e001c658800f195e10f429d88491c52217c012862719660424288855c804b000c61a804b000e32c465980239026215428891a708c6176c32d856b0c35005e0118017000630d40118cad009612cc0038cb1001e32bc21e853b0c4e173c65981090a22157442f8e29108232e42a284630cea196c0ba939b02b1008e25980071962003c657843d0a7601ac0018c350002138c6598b8f1972042401e8079115e03343df88470fde126c33c87691956072cab18ca71512079c0f58c7918be047c0af4017801e32b40038cb11966144408484b3195e32e4274801718f2079c00d80af10be217471488550a8a469c33c85db26d1006e45780010e321c4c65489971975005e0038cb1196614440018c35009614ec00d8017193219747ed401b8332071c08f8511009610f4035808f10be217471487e710821ecc3fe94690a8a04f423183410c8e271c0b94017800e32c43dd82851951003e0038cb123aa32b421d8cb30a66144400784e1171e52f43df885309f1003e00191d50a9a12a4224800f0b36008a007cf272156175a003c003186a005c645800700aa2fca003c0251966005c6458027196e18b429b800f195e04242878007003636042ae84e102ca2e3a013c00f195e005c6458cb30212001c0018c351b02009c25984e1295e31e45c790670bb600ec31390030c35009e0f38074801f000c61a80171916017463c8199038e047c0458045004e0094659850f001e32b404b800100de0b9407a81ed19560be483f86bf197501be25a8535087201ac084804b110638ac7458e090fc620f4714813d08c606e42a2405d804a148c5b581b1004e000404b804503ce03d42f591e722c2008405a818508161892022c0251966003c65684b50a6a005c64581090a1e000c61a8cb7008a073431681f70aba066442f8c791c52036c7f84027804a32cc0078cad096a14d400b8c8b0212143c0018c350a9213f465b8045039a18b40fb855d032e066442d8c79010648fc62f4025802e322c0078cad000630d40008cb30212009407885310a8e15242a58caf196e011465d84b5039a18b40fb8197033226cc05b8c79171e0084a5e8fa502ca063c3df8e630bb621c43718608804b017465980171916001c0018c35003600946578d651b0243a42ed84e118f2419c5c7402596d600945c789b3004e3db2012ccb3001e32b402e85f9002e322c0018c3509e252f43df88470ff63fc401286270c0231e408f81c7033235440b940259966003c65694bd0f8a203429a806b00ba005c6458109012e000c61a8001009a03d4172806f18f217ac11386250066009422782450f523f3c05c406f8116071c0cc823080bb005c6458cb30212003c6568003186a000465b8537039a18b402281f7032e06644d980b7017631e45c78025099a52f40b2850d1cc61efc2ed884710e2182402e8caf0106151462f8de7037e3e7a02eccb3001e32b402e81e503c60e22022c00f195a001c40587c3297a2e3c0228263195d0116403801b001e32b440587c3297a2e3c7148cb7002e322c00380031fe2036c0418043808a317a00dc00f195a12cc25a8d81195d005e0078cad012e0004659801b171e041401c8017195e151ca578cb90086317c03780f5038a39da037c001012e32cc00d8017195e151ca57804318be003c6568b8f297a1f0c0778cb3171e0414032800101ae32ac0ea8293013a1f5cab18ca6808703b47554017801e32b400d8b8f297a1f2443287bf108e1f0c0828065002e2fcc00380010a8a010c62f91e5002607740108c790116)))) (q (q (ReplayFast.packedGroup 6 0x32c426e8cb3195a52f43df88531dd50036659800719620034656843b000630d40058b8f007a041426694bd017a144489d87bf0f82189c32d8853004615ac8d38821196d0036004843f0952153465b8cb300162e3c0038cb116d60034888807318f217dc2ee8cb909b2251a006ccb30012153465b8c5f000630d400687bf0fde06d2006c00b171e04140018c35007a01da005c009000200340058cb5196600240038cb1000630d4656804b08761324288858508c2440c42185db107e32e40ae85c70c4e0382005ccb300120014645800709c235cc8828cad156614a40518940801300240028c8b0016000c00091e5005604bc096820104d100260028c8b001607740038cb1000630d40cb8009171e00f400791e50072004c0978c79002a18dc65b8cb31192074c2ee8105285500560028c8b0002005410a400f996a000c5b5800f00e635c4641401580da2b1c08a400f89da00260cb80051916002c0ee8007000600045b5911102d601cc81b8c79005600840198087003e52d43c395010bea003c272800901b22fca007c0051916001c6588637196e32e42ee815d1311002e65780051916000462f800b0b4e168c65b8cb503c218dc75b8215032e003c0488200801f00245f9400b8016001c6588caf087a14ec007951d0fe1003e0038cb1195e317c00a843d0a76127c0018c35023a000478190f1297e32dc63c8cab01261da40074015800630d44268d8902c5002e62f8cb30a1e000c61a811d000e32c4657843d00d60014645808f0002144c2888bf3195a016c7bb90891eea065c63c81cf001604140858b8f195235cc16482d1196a329c64c85a31b1a08743db400b839e000c61a811d195e001464580071962002c3f887f30ffa052c0b982e50bba32dc0f0879d0aa232ec17682f319520b24653400b839e000c61a8caf000a322ca0185a3196a35cc5c788c9007a3a6403c4005800200140e68cb300be04243168bf3003232b400b850f1f6a065c0fb880b002a017c5f98019195a000400b850f00b602e4005843f091a31bc9e1401780be2fcc005802500ca005a012c005196618b40848007196214f40e6808f000630d401380d51c561f6470287b9100e1fcc7198197033207ec63c801500be2fcc00c8cad0002016c05a8cb3000e00142fc8003186a10fc01d8c5f28de009465a8cbb1f6e1c5c0788ca9082e3e448cc82d304c100ee000805f17e60064656805b016a0acc048812b247e3e7c01b8a1907520f0410c8e57194d009e02f8bf3003232b40058005196618b40848007196214f40e6802718be00ec00a89df19760bb41798ca9194e01048cc8711032e15849d281f6802b002c02f8bf3195e005488288c8802b001c658843d0f8638a46598109000630d444a801526722e3a01dc05f17e60064656805b01220014659862d021207342fc80071962000c61a80011016217c0fb81fb1aee065c0cc8313016a31e465482c905a204ac91f84eb222a17ba013c05f17e600646568005196618b408481cd004e32a401d8711008232ec01287f3101607dc0fd8197233241fc20b4025800630d408e8019195a002c012800480830b9402f8bf3003232b402d800116d60be41798cab194e41ec1648525175a0cea01dc003186a04740028cb30c5a04240038cb10a7a07342b08ed710bd009e0018c35023a0064656800b000a32cc3168109000e32c429e81cd011e0c2465d82730ac2217c3f980259e06277c657401980be2fcc0028cb30c5a001c658853d039a144405e8b8f0146114c084855d10c220340fb819719a5002e0028cb30c5a04240038cb10a7a000c61a84b3004a32bc0058cad009610ec28880bd0aba2e3c42f84e11082516c65a400b804a32bc259805f17e60014659862d039a000c61a800109be2e3c005813300310096259805f17e60014659862d021207340038cb1000210f40138cad004a32d42cf8895109a38a4406885f00823c2a013c007196210f40028cb30c5a042429e8511017a15745c7885f002a38a444a40258966017c5f98005196618b408481cd0002138c066880b10be01040fb4019832e3ed200bd105171d005600285f90006167c06d85a7008632d2007c6791971002e01e87f51c2e467a002c007196200142998cb2800b003c65a800b096632dc0028cad1e32005a002c00f196a0014005c0151976006465581cb001e32d465b80071962023c0018c350002002c5c7803d02021fd402287c520fe2034544804d0c5e32ca005c003186a32dc00a8cbb0002006465580250016013c83f8a8903ce31e40cc811f03d6317c0e5800f196a32cc3178bc5008e32b40138cae8017003c65a8cb7000e32c40018c3500ce002c0358c5f195e32cc0138cad0b0a144401d404f996e005465d8551003232ac0e5800f196a001c658808f000630d400087df105e017c5f98091009e01440cb8199016a31e415981e701ea0c0475d8ca880a3072c0038cb1011e220c4038f0b1965005600a805f17e501160328044802f04346574015801e32dc00a80171965005600c8cab05f2072c0038cb1011e000c61a8015171e019401e8101008b37ac3fa4015802a32b400c8cab05f2003c65a8cb7004e32bc0358cb30396001c658808f000204243178c271c0a2194020c197028e3ed2013c4df1e3100560078cb5000e32c40018c350b0a0054033800b18be) (ReplayFast.packedGroup 6 0x253c8308176802b03244088799002a1e4c03791b90eee2b3a037cb23219e2ca2036c78d26be0f645ea91bf0e8a019c3118ee500de0b2c51240698f1a4d7c1ec91bf04220f4c1ba842900da18dc03491af030e1632037c74900e20de41bd806f051d01c63a4828d052a0e1c037ce3702262a1c326402180d64a441ec878d26be08448df8375000615ac03687710f1a4d7c1ec8bd5237e08441e980210d7e2afc3d2863701a6221a036d0f90bf900863c6935f06ea0e741ec82110006025c5ea91bf07a61d5c5a4807100de008403681df222e00cc443863b069e164c1b9893280db1d5c3d287a70d7618dc9f1859680d74a4404b878d26be0f645ea91bf04220f4c3a385750aee15e4226806b00da01bc038c79f14e101be04b890b081e1e72036c575089a1d1c04b82a70d7e1cc455f87a5090618dc069844a80d71d2c1ec878d26be2f548df80671dca289415382cf24be1cc2033c78d058e0cb45db405b842235cc02d40658af215dc0c991c080c301840ae823a80c305743ba889d09f616b46f18779132a1ccc3b0875f005e258c5fa8917241a46cc16188ec80bf010c4d0869b133501765d9801480b7044c59a4027804e06ac8df401d8b961d4c76f90170aea00742804059a256015e4988d5b1255015600585d680a308d40ae81fc809f105c71c830f046a523416d4043a256010c4a8400da9b20032013c1db004d01360a1915080970f843d14049847e09aa023c09506bd011624082868087057454b404187aa0f1201ec13b241647b411a84531d0900ee160814f0a3900e611c92b2801b00340de4033a37e0e8a015c96f22b62622001c60f21a222fc2dd8771212e00ac3838002806305740db89a0805b34fc60884691a8900ae895802f248246dc2dd860f250e24ec1d7820d0afe045c089810f00561afc3598ecd0f1e1d043aa80690062008412e83708057183c943893b0afe2ba401785bb0ee249041d790970f160f8c03d90eb0d7e0b6493580a915961d442ea857d12261a72013c1ab1545002e0058c590b9a17244be89930d9a4a347be89a8801731642e6800b12be17244c989a50b5a009c854400b801631642e688b708ea00ac072899a805717342e4800b08ea00bc003802718b2264c4be85ad0cb600244c4856d12da05e42ef84f11f720d7409b8242804f31642e689a50b5a17244c9800b032e17e44be85fb131200bc00391cd12620ccc27891af02da15d47e9895f270214641da84530b36424c7e2813705e203ec765835c801731642e689a50b92264c2d6875711ee002c0138575005617e4017802d0da63f4c6ca895f09ea24f2016c00702f200b48e98c86805b243447b833309e226944c9851b12bd00ae0138c590b9a002c2e485ad0056264c3188925190e04dc017800702f20d72015c02718b217342e489930b5a1b4c318892508ea36ba013cc590b9a2624012cc590b9a17244c9897d0ada17ec2d685df0c6213c449284750da2149a005cc590b9a17244c989a512fa16b401289890ada17ec854895f0016177a012c47b18b217342e48993134a16b407e802f004a17e48548db112bd00962ba85f1200e4b6c93440238c964c0a003c739000d00268608575200e00242ec401d835e176200dcabb03862b6200cd40d0cd90006249832d0036045c00086d50eaa3dcc3258edf29b200bc89e943d25aa1bf4238867713c20f8c0ef81db0031006e32580010eaa3b7ca6c86d50c7a124c017832d227a50f496a8337067211c47be912b0cee1da46ff81e713c20f8c00cc6bf02f5000600084928023257c4fe88f68003056ca6c8ff50dea291c63a8ff50dea1b54325866b1de6470436482c500a65364142824104ee41b411a86f3061e00bc8c180190f0e23cc77385ad02aa000400890a71fda23ea008c0111896467462180711881006637a86d50c9619ac779863b01ba1b54a6c80190e7618e200cd1c100a608d436a864b0cd6196c38880190eea172c48882290022312c43f919c8033470436a864b0cd6018490d94d90baa50bc7c6858f0b2627d446783bb02d204d200bc5050dae14ac00b86d7003243cc8cb86d700321e3c08894a680331b5c29587412792005c36b8e89232d005e36b83d30032005c0c4832d00360b8c16d80ab15121ca200dc0170dae0f4c3c790a51b7a006400d82cd0a55006e196874307a600b436b82df19ba02ac197401780320f4c36b85eb09fa006c3c783d30e860cb4930911307961eac05580168037006427e809707a60d4c93083231dc9006685780a4802f0f4c36b82df05c64e641528a1e802b237c0248d13098e2e7a009c5ed15f5003e12781bc801b192c13e824704b2536c2858036801713c46d9400980ae04940d68150800f44ac491400587c202cc0e082e080071e2430791d7061a1e9a000c0051916003c2878001195a00240068cb3000e32c42898bf31eee10fc02d800b171e12cc0018c35007a041403c87c11bf6065c7ba8c79023e04fc2c08d110921003e0058b8f001a12cc0018c35007a32cc08280790f9221940038cb10a6632e40078cb5000a322c2ae855f0c5232dc0f0801a800300342598003186a002c5c7803d080e000c61a800f196a16140058b8f000e32c421d800d007a12cc65c84d3193200146458001102637ec230850f0a2a2fcc94a81970356007477d400f801a002c5c78009000e)) (q (ReplayFast.packedGroup 6 0xbc003800d0002001471c81790da6003c8b6804f07d209c44d48ec31aca2e1a007c02f001a00040038e3902f21b4c4c4816f1b560ed425d89a880131c440178007000200144af800d1336366c09b8989134200c491a8bed1b1e114c4a8896f004a1672002c02f000e001402c8e39002223dc00489a5000a01640008989005e001c209800f132607cc70f8dd712de04dc02d85b523fa010a007c00500b2004447b802f000e104c007924b07c605e46e1896e801f001402c800f135200044c4801111ee1b440178007116e04e492580ab0a5625bc58884f1175e25f400a856d0e3a18f2008c00500b2003c4d4802f000e104c45b8197002202cc8b68013046a366c4538137065604e401f4013800a016401780268023001402c802f000e01bc0028059000200bc003864b002238e411a8d1901d2114c2d8802a8023192c0178007285a3ff2007c02f000e0fa4033825b00d90026004825313510026002806b00b100160008989000a2694a9889a925a21b84990897c800b00141ea86d100022624017800912de003c008890d016642ec170830f253e4142008d05d07ca0f241e2816d0e9a19c47e1400f800a0f5401788b7052e0aa44868315057a417411a817907ca34645108471055d002600286d1044100160178007116e23dc002896f0012269400789a10022266c01c91e3121a08d401b80ce802300143b5896e801f00144b7800f262e266a007c65100122694017800512de0e7400088f7000e22dc01c890d07a60aa413e80370092366485e927f0026205c5534009800a25bc3ab802f000e4c144868023133605e49d0873706ba04dc02d883500bd001647b802f000e00144cd92a1121a483422c920a800b00bc003813b04c90006002896f000226a40018993082600bc00384fb0ba6002400089a9001e4db402b4005801e015c002899b0d9e192c01788b70aea438400b88cf00222b2a00bd40514c21a22008c0010ee226a2007c005133600360178255000d001600089a90006264c002895f0096001400089a90006104c01780070cb615d400680550b2e04dc6cd8057008e2a72006c0011352000c02a88f7000a00044d48003132600bc003900b0756008409b8e71246e049c0088ffb0035001600089a9000600bc0038005001a016419f9257190d003600180550aea196c45b901d2036197c4d3826e801323dc10881551861001632d802f000e002400680590066007411a8179026e0012006c00126da26a2004c02f000e00044d4800312de104c47b81f3214e4a840d0801d0d162432000c02f000e00244cd8001134a003447b8039121a01ac02b88b7014a257c95f896f0aea4dfc11a8250801b000403580570f2225f43b2889b07ca1e5c46c86e1292500260358057000226940048315001e2432004c00900d6015c989889a80131d540358057001239e40358057001a002647b806b00ae00044d288b7121a0c5420b83e5069600244af80111c0e0afc11a8297078a4b4c3c6818b22a2208c4d0857b00850026017800711ee002401e896e801300bc2408008800301ac02b802f082622dc00b895f00e200044c98073121a006447b801103e6017497181a707ca05b48538575029a17d200cc6d507aa060c530864b003207fc01a4073a28601c60358057002e257c0178007133601c448683d304da23dc95f8b5112dd01c64cd806b00ae00bc0038413116e08e41ab835d067a04dc03881832252513c9ba9005021e10042024071805e001c11c90a70aea4dfa035c06b00d901be0bc8e3880db00bc0038e39046a47040bc4067805e019c003406b805e001c03383e9005e092c003406987d200bc003820900cf36ac47b405d927a07cc20c405b80160db2025c96f1b9225f201bc74f067a0d6409b8d4d102e233a016c74b0af215d42bb802d0b16012c01b404787aa3ec447f8a610306011c01ac8cf079500ce71c8930805b00d43698659054e1b148a386c8804f38e400340219f3a0f4200ec0070037366c02c401587b21e349af821106ea46fc00d80150b960f4c3c6935f07b2435c133801d27b62ef200dc61509510056a7280210f1a005400d83d926be08445ea91bf0a5624ec3ce40218f1a005400d83d926be08441e980210596533480c86c90ad6195c4438ad1049a477a010c01500360084370878d26be2e1c04d895f238226942b580c9216100861ec878d26be08440018bd507a60dd47fa8abf060618dc214401b8f1a4d7c1ec91bf17aa005479f801b05960b3c295809b2522268200dc0150f1a4d7c1ec8bd5237e19d438786c7059e0b2c00d916d0a56026a00dc0150f1a4d7c1ec8bd5237e19d438786c7059e14ac00a878d26be0f645ea91bf0cea1c3c36382cf059637dc32580c906ea195c3a582110c4e0f4c15981ef0852026c31b83330042166c09b8e37034e00cc5c6801b005900865ea93df08a6016c89b805d129500569ed806b00d201b428280212522025c3c6935f07b22f548df80671dca0054013406787b20f4c9ef8f8902fe019a036ce370226205c043402787b21e349af80691dca188c04b806d06ea0e741e98757052a0a3c1b783770ea21b0416c80271c3619342ca8033026e16b44a5894f2476107200ac78d26be0f645ea91bf0e1e01b475a8375073a0f4c9ef8211046a533412689bd07e207748a98ce50b3616b422980151296) (q (ReplayFast.packedGroup 4 0x1df400287010ca230543ad87750d9e095c0068aef229a4704922804d04460022006c15d0efa3bf499b400b801630543b08005005e1d7c9958a3880170574030877c800b05743be8de3132a00bc0ae8de3000a24743be400588ae05746f18c150ec228ec0058a0b001a2c743af8b230ca2237486482350946188c0028063154d003660a875f02ba378c3b08b2311ba1df42d6804500ca1652005c15d1bc630543b08939000e2c72004c7550b5a13bc36794d91fea11fc2d58a851ac9001e02891c0800b02c404d4001800224f401788b7003d00060008989005e001c209800512be002402b800b134a003400791c1046a0d5c19e8b79121a0c545d08d4f1c0e0f9414b804111ed003e4d0895f005e269445b899b00622fb48f192351b1e254411a817908a625bc0128251005a1652006c001000a002402b800b134a00344cd92910ca235948e08f2504fa08d414b8d4f12190036328802f000e0004002800b134a002402b84130cb64a446b2827d121a05e45d08d4f00720d5c1f2829711ee0cf4020400b925e2684a728001000a0034486802f000e257c4cd817917da039c1ae895108a6117409b896f00161672006c90d0d9a257c32591c1227a08d422984430076014c47b4009805e001c0068e3902f2003c00489a500d20cb489389a8801f) (ReplayFast.packedGroup 2 0x644ac000400382ba30543be875b0ec21d7c002802f0016001c51c8a370e020024007936700061c2c2df92450019001e002932b000d003e279870b0ca2000c12b800d090e462c7fe400d8e021d547fa900306fa00a2003c00b182a001c58b400982ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35152 : (runProg 6 (evenMask 217) (s35152,get4 s35152 0) p35152).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h58 h61 h64 h76 h84 h91 h104 h107 h110 h116 h117 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s35152 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3446,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z788,Z5275,Z788,Z788⟩,⟨Z1588,(R Z6995 u28 28),Z1588,Z1588⟩,Z2408⟩,⟨⟨(R u84 Z179 84),Z3800,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1004 84),Z5650,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1755,(R Z7375 u116 116),Z1755,Z1755⟩,Z2651⟩,⟨⟨(R u7 Z339 7),(R (R Z4774 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),Z5781,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1902,(R (R (R Z7761 u28 28) u104 104) u116 116),Z1902,Z1902⟩,(R u117 Z2862 117)⟩,⟨⟨Z632,(R (R Z4876 u12 12) u76 76),Z632,Z632⟩,⟨(R u91 Z1384 91),Z6742,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2136,(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3517,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),Z5356,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1635,Z7057,Z1635,Z1635⟩,Z2451⟩,⟨⟨Z270,(R (R (R Z4016 u12 12) u76 76) u107 107),Z270,Z270⟩,⟨Z1051,Z5670,Z1051,Z1051⟩,⟨Z1792,(R Z7527 u28 28),Z1792,Z1792⟩,Z2674⟩,⟨⟨(R u1 Z398 1),(R (R Z4796 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1210,(R Z5809 u107 107),Z1210,Z1210⟩,⟨Z1957,(R Z7806 u116 116),Z1957,Z1957⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z4896 u12 12) u76 76),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1431 84),(R Z6854 u116 116),(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2196,Z3257⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z892 84),Z5411,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1692 65),(R Z7130 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨⟨(R u7 Z303 7),Z4423,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5688,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1825,(R Z7641 u116 116),Z1825,Z1825⟩,(R u117 Z2764 117)⟩,⟨⟨(R Z464 u12 12),(R (R Z4838 u12 12) u76 76),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u57 Z1244 57),Z5840,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u7 Z1995 7),(R Z7843 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2952 121)⟩,⟨⟨(R Z703 u110 110),Z4979,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1487,Z6884,Z1487,Z1487⟩,Z2259,Z3352⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3692,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z940 u20 20),Z5575,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1734,(R Z7228 u28 28),Z1734,Z1734⟩,(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨⟨(R u71 Z322 71),Z4724,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1127,(R Z5724 u107 107),Z1127,Z1127⟩,⟨Z1853,(R Z7738 u28 28),Z1853,Z1853⟩,Z2825⟩,⟨⟨(R Z515 u12 12),(R (R Z4858 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1331,Z5868,Z1331,Z1331⟩,Z2054,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z740 71),Z5046,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 Z1546 126),Z6900,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3470,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z800,(R Z5283 u107 107),Z800,Z800⟩,⟨(R u91 Z1592 91),(R (R Z6999 u28 28) u116 116),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2425⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3824,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1013 84),Z5656,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1759,(R Z7395 u116 116),Z1759,Z1759⟩,Z2659⟩,⟨⟨(R u7 Z343 7),(R (R Z4779 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),(R Z5791 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u117 Z1911 117),(R Z7765 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2866 117)⟩,⟨⟨Z641,(R (R Z4881 u12 12) u76 76),Z641,Z641⟩,⟨(R u91 Z1388 91),Z6758,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),(R u126 Z3204 126)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3545,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),Z5361,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1643,(R Z7063 u104 104),Z1643,Z1643⟩,Z2459⟩,⟨⟨Z288,(R (R Z4028 u12 12) u76 76),Z288,Z288⟩,⟨(R u117 Z1058 117),(R Z5674 u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1813 u107 107),(R Z7578 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z2683⟩,⟨⟨(R u65 Z422 65),(R (R Z4816 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1219 84),(R Z5816 u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z7813 u116 116),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,(R (R Z2928 u104 104) u128 128)⟩,⟨⟨Z679,(R (R Z4903 u12 12) u76 76),Z679,Z679⟩,⟨Z1447,(R Z6861 u116 116),Z1447,Z1447⟩,(R Z2212 u171 171),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z899,Z5522,Z899,Z899⟩,⟨(R u65 Z1700 65),(R Z7134 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2535 121)⟩,⟨⟨(R u7 Z308 7),Z4496,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1105,Z5693,Z1105,Z1105⟩,⟨Z1829,(R Z7649 u28 28),Z1829,Z1829⟩,(R (R u117 Z2770 117) u125 125)⟩,⟨⟨Z483,(R (R Z4842 u12 12) u76 76),Z483,Z483⟩,⟨(R u121 Z1271 121),Z5846,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2018 71),(R Z7849 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z710 7),Z4994,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1497 u125 125),Z6888,(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2279,Z3359⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3726,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 (R u84 Z945 84) 91),Z5590,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1739,(R Z7253 u28 28),Z1739,Z1739⟩,Z2605⟩,⟨⟨(R u71 Z327 71),(R (R Z4739 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1135 7),Z5746,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z7744 u28 28),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R Z2848 u53 53)⟩,⟨⟨(R u91 Z531 91),(R (R Z4862 u12 12) u76 76),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1339,(R Z6286 u116 116),Z1339,Z1339⟩,(R u57 Z2086 57),(R u121 Z3045 121)⟩,⟨⟨(R u71 Z748 71),Z5056,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1557,Z6923,Z1557,Z1557⟩,Z2334,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3488,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z807 u76 76),Z5296,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1603,(R Z7034 u116 116),Z1603,Z1603⟩,Z2431⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3868,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5661,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1763,(R Z7450 u28 28),Z1763,Z1763⟩,(R Z2663 u116 116)⟩,⟨⟨(R u71 Z363 71),(R (R Z4785 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1184,(R Z5797 u107 107),Z1184,Z1184⟩,⟨Z1925,(R Z7774 u116 116),Z1925,Z1925⟩,Z2878⟩,⟨⟨Z649,(R (R Z4886 u12 12) u76 76),Z649,Z649⟩,⟨(R u91 Z1392 91),(R Z6840 u28 28),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2166,Z3211⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3551,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),Z5375,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1656 u128 128),Z7078,(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨⟨Z292,(R (R Z4038 u12 12) u76 76),Z292,Z292⟩,⟨Z1070,(R Z5679 u107 107),Z1070,Z1070⟩,⟨(R Z1817 u107 107),(R Z7591 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u117 Z2746 117)⟩,⟨⟨(R u65 Z430 65),(R (R Z4824 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1223,Z5821,Z1223,Z1223⟩,⟨Z1977,(R Z7824 u104 104),Z1977,Z1977⟩,(R u57 Z2940 57)⟩,⟨⟨Z686,Z4929,Z686,Z686⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6867 u116 116),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,Z2244,Z3319⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3651,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z904 84),Z5527,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1706,(R Z7158 u104 104),Z1706,Z1706⟩,(R u121 (R u117 Z2544 117) 121)⟩,⟨⟨(R u7 Z314 7),Z4510,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1114,Z5699,Z1114,Z1114⟩,⟨Z1833,(R Z7690 u28 28),Z1833,Z1833⟩,(R u126 (R u117 Z2806 117) 126)⟩,⟨⟨(R Z487 u76 76),(R (R Z4847 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u121 Z1279 121),Z5854,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u71 Z2023 71),(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u7 Z719 7),Z4999,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1533 126),Z6892,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R (R Z2290 u76 76) u107 107),Z3376⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3750,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 (R u84 Z952 84) 91),Z5596,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1744,Z7287,Z1744,Z1744⟩,Z2611⟩,⟨⟨(R u71 Z331 71),(R (R Z4745 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),(R Z5755 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1871,(R Z7750 u28 28),Z1871,Z1871⟩,(R u117 Z2852 117)⟩,⟨⟨Z620,(R (R Z4867 u12 12) u76 76),Z620,Z620⟩,⟨(R u91 Z1372 91),(R Z6622 u116 116),(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R u57 Z2100 57),(R u121 (R u91 Z3057 91) 121)⟩,⟨⟨Z768,Z5248,Z768,Z768⟩,⟨(R Z1579 u27 27),(R Z6957 u116 116),(R Z1579 u27 27),(R Z1579 u27 27)⟩,(R (R Z2344 u110 110) u125 125),Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3501,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z811,Z5352,Z811,Z811⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z7046,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,Z2443⟩,⟨⟨Z247,(R (R Z4004 u12 12) u76 76),Z247,Z247⟩,⟨Z1044,Z5665,Z1044,Z1044⟩,⟨Z1787,(R Z7491 u28 28),Z1787,Z1787⟩,Z2668⟩,⟨⟨(R Z386 u104 104),(R (R (R Z4790 u12 12) u76 76) u107 107),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1205 u20 20),(R Z5804 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7791,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,Z2897⟩,⟨⟨Z653,(R (R Z4891 u12 12) u76 76),Z653,Z653⟩,⟨(R u91 Z1424 91),(R Z6845 u28 28),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2186,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨Z35,Z3611,Z35,Z35⟩,⟨Z882,(R Z5385 u107 107),Z882,Z882⟩,⟨(R u1 Z1663 1),(R Z7108 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨⟨Z296,(R (R Z4046 u12 12) u76 76),Z296,Z296⟩,⟨Z1082,Z5684,Z1082,Z1082⟩,⟨Z1821,(R (R Z7595 u28 28) u116 116),Z1821,Z1821⟩,(R u117 Z2755 117)⟩,⟨⟨Z446,(R (R Z4831 u12 12) u76 76),Z446,Z446⟩,⟨(R u84 Z1227 84),Z5831,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u7 Z1987 7),(R Z7828 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2947 57)⟩,⟨⟨Z695,Z4940,Z695,Z695⟩,⟨Z1476,Z6878,Z1476,Z1476⟩,Z2250,Z3326⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3670,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z909,Z5549,Z909,Z909⟩,⟨Z1724,Z7177,Z1724,Z1724⟩,(R u121 (R u117 Z2551 117) 121)⟩,⟨⟨(R u71 Z318 71),(R Z4618 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1123,Z5707,Z1123,Z1123⟩,⟨Z1837,(R Z7696 u28 28),Z1837,Z1837⟩,(R u126 Z2813 126)⟩,⟨⟨Z491,(R (R Z4853 u12 12) u76 76),Z491,Z491⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5861,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,Z2044,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u7 Z725 7),Z5016,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1541 126),(R Z6896 u104 104),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2294 u76 76),Z3384⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3756,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u84 Z998 84),(R Z5617 u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1751,(R Z7322 u28 28),Z1751,Z1751⟩,Z2620⟩,⟨⟨(R u7 Z335 7),(R (R Z4750 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),Z5766,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1894 u53 53),(R (R Z7754 u28 28) u104 104),(R Z1894 u53 53),(R Z1894 u53 53)⟩,Z2856⟩,⟨⟨Z626,(R (R (R Z4871 u12 12) u76 76) u107 107),Z626,Z626⟩,⟨(R u91 Z1376 91),Z6713,(R u91 Z1376 91),(R u91 Z1376 91)⟩,(R u121 Z2119 121),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z782,Z5253,Z782,Z782⟩,⟨Z1583,(R Z6982 u28 28),Z1583,Z1583⟩,Z2401,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3447,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z794,Z5276,Z794,Z794⟩,⟨Z1589,(R (R Z6996 u28 28) u104 104),Z1589,Z1589⟩,Z2411⟩,⟨⟨(R u84 Z183 84),Z3818,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1007 84),Z5653,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1756,(R Z7386 u116 116),Z1756,Z1756⟩,Z2655⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4775 u12 12) u76 76) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),Z5786,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u117 Z1903 117),(R (R Z7762 u28 28) u104 104),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2863 117)⟩,⟨⟨Z635,(R (R Z4877 u12 12) u76 76),Z635,Z635⟩,⟨(R u91 Z1385 91),(R Z6743 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2145,(R Z3120 u128 128)⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3519,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),Z5357,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1637,(R Z7058 u28 28),Z1637,Z1637⟩,(R Z2452 u107 107)⟩,⟨⟨Z271,(R (R Z4022 u12 12) u76 76),Z271,Z271⟩,⟨(R u117 Z1053 117),Z5671,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1794,(R Z7528 u28 28),Z1794,Z1794⟩,Z2677⟩,⟨⟨(R u65 Z415 65),(R (R Z4797 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1212,(R Z5810 u107 107),Z1212,Z1212⟩,⟨Z1960,(R Z7808 u104 104),Z1960,Z1960⟩,Z2908⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z4897 u12 12) u76 76),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1433,Z6856,Z1433,Z1433⟩,Z2198,(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3637,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z894 84),Z5415,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1694 65),(R Z7131 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2507⟩,⟨⟨(R u7 Z304 7),Z4425,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5690,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1826,(R Z7645 u28 28),Z1826,Z1826⟩,(R (R u117 Z2766 117) u125 125)⟩,⟨⟨Z472,(R (R Z4839 u12 12) u76 76),Z472,Z472⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5841,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u7 Z1996 7),(R (R Z7844 u104 104) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2953 121)⟩,⟨⟨(R Z704 u110 110),Z4991,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1490,Z6885,Z1490,Z1490⟩,(R Z2264 u12 12),Z3353⟩⟩,⟨⟨⟨Z87,Z3694,Z87,Z87⟩,⟨(R (R Z941 u20 20) u27 27),Z5586,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1735,(R Z7238 u28 28),Z1735,Z1735⟩,(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨⟨(R u71 Z324 71),Z4732,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1128,Z5736,Z1128,Z1128⟩,⟨Z1859,(R (R Z7739 u28 28) u116 116),Z1859,Z1859⟩,Z2830⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R (R (R Z4859 u12 12) u76 76) u107 107),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨Z1336,Z5872,Z1336,Z1336⟩,Z2055,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z742 71),Z5049,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1547,(R Z6907 u28 28),Z1547,Z1547⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3471,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z804,(R Z5284 u107 107),Z804,Z804⟩,⟨Z1594,(R Z7000 u28 28),Z1594,Z1594⟩,Z2426⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3825,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1017 84),Z5657,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1760,(R Z7413 u28 28),Z1760,Z1760⟩,(R Z2660 u116 116)⟩,⟨⟨(R u7 Z344 7),(R (R Z4781 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),(R Z5793 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u117 Z1914 117),(R (R Z7766 u28 28) u116 116),(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2868⟩,⟨⟨Z644,(R (R Z4882 u12 12) u76 76),Z644,Z644⟩,⟨(R u91 Z1389 91),(R Z6759 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),(R u126 Z3206 126)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3546,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z851 65),Z5363,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1646,Z7067,Z1646,Z1646⟩,Z2461⟩,⟨⟨Z289,(R (R Z4030 u12 12) u76 76),Z289,Z289⟩,⟨(R u117 Z1062 117),(R Z5675 u107 107),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1814,(R Z7588 u28 28),Z1814,Z1814⟩,(R Z2689 u20 20)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4817 u12 12) u76 76) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1220 84),Z5817,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z7815 u116 116),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,⟨⟨Z680,Z4926,Z680,Z680⟩,⟨Z1459,(R Z6864 u104 104),Z1459,Z1459⟩,(R Z2215 u171 171),(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z901 84),(R Z5523 u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1701 65),(R (R Z7135 u28 28) u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 (R u117 Z2538 117) 121)⟩,⟨⟨(R u7 Z309 7),Z4504,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1107,Z5695,Z1107,Z1107⟩,⟨Z1830,(R (R Z7650 u28 28) u116 116),Z1830,Z1830⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨Z484,(R (R Z4843 u12 12) u76 76),Z484,Z484⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5850,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u71 Z2019 71),Z7850,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z713 7),Z4995,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1498 u125 125),Z6889,(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2280,Z3372⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3727,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z947 84),Z5591,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1740,(R Z7254 u28 28),Z1740,Z1740⟩,(R Z2607 u116 116)⟩,⟨⟨(R u71 Z328 71),(R (R Z4741 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),Z5750,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1868 u116 116),(R Z7745 u28 28),(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R Z2849 u53 53)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4863 u12 12) u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1340,(R Z6410 u28 28),Z1340,Z1340⟩,(R u57 Z2089 57),(R u121 Z3046 121)⟩,⟨⟨(R u71 Z749 71),Z5233,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1563,Z6926,Z1563,Z1563⟩,Z2336,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3489,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z808,Z5305,Z808,Z808⟩,⟨Z1606,Z7037,Z1606,Z1606⟩,Z2435⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z3996 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5662,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1764,(R (R Z7451 u28 28) u116 116),Z1764,Z1764⟩,(R Z2664 u116 116)⟩,⟨⟨(R u71 Z365 71),(R (R Z4787 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1191,(R Z5799 u107 107),Z1191,Z1191⟩,⟨Z1928,(R Z7777 u104 104),Z1928,Z1928⟩,Z2884⟩,⟨⟨Z650,(R (R Z4887 u12 12) u76 76),Z650,Z650⟩,⟨(R u91 Z1393 91),(R Z6841 u28 28),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2177,Z3231⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3606,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z859,Z5380,Z859,Z859⟩,⟨(R Z1657 u128 128),(R Z7085 u28 28),(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨⟨Z293,(R (R Z4040 u12 12) u76 76),Z293,Z293⟩,⟨Z1076,Z5680,Z1076,Z1076⟩,⟨Z1818,(R (R Z7592 u28 28) u104 104),Z1818,Z1818⟩,(R u117 Z2748 117)⟩,⟨⟨(R u65 Z431 65),(R (R Z4826 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1224,Z5826,Z1224,Z1224⟩,⟨(R u7 Z1981 7),(R (R Z7825 u104 104) u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2941 57)⟩,⟨⟨Z689,Z4931,Z689,Z689⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z6874 u104 104),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,Z2245,Z3321⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3661,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z905 84),Z5529,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1712,Z7167,Z1712,Z1712⟩,(R u121 Z2547 121)⟩,⟨⟨(R u7 Z315 7),(R Z4598 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1116,Z5700,Z1116,Z1116⟩,⟨Z1834,(R (R Z7692 u28 28) u104 104),Z1834,Z1834⟩,(R u126 (R u117 Z2807 117) 126)⟩,⟨⟨(R Z488 u76 76),(R (R Z4848 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u121 Z1280 121),Z5855,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2038,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z720 7),Z5000,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1535 126),Z6893,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R (R Z2291 u76 76) u107 107),Z3378⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3752,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z958 91),Z5597,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1746,Z7294,Z1746,Z1746⟩,(R Z2612 u116 116)⟩,⟨⟨(R u71 Z332 71),(R (R Z4746 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),(R Z5758 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1873,(R Z7751 u28 28),Z1873,Z1873⟩,(R u117 Z2853 117)⟩,⟨⟨Z621,(R (R (R Z4868 u12 12) u76 76) u107 107),Z621,Z621⟩,⟨(R u91 Z1373 91),(R Z6666 u116 116),(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R u57 Z2102 57),(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨Z774,(R Z5249 u107 107),Z774,Z774⟩,⟨(R u91 Z1580 91),(R Z6961 u28 28),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R (R Z2345 u110 110) u125 125),Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3503,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),Z5353,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z7048 u104 104),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R Z2448 u107 107)⟩,⟨⟨Z267,(R (R Z4010 u12 12) u76 76),Z267,Z267⟩,⟨(R Z1046 u53 53),Z5666,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1788,(R Z7502 u28 28),Z1788,Z1788⟩,Z2669⟩,⟨⟨Z387,(R (R Z4792 u12 12) u76 76),Z387,Z387⟩,⟨Z1206,(R Z5805 u107 107),Z1206,Z1206⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z7798 u104 104),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨Z654,(R (R Z4892 u12 12) u76 76),Z654,Z654⟩,⟨(R u91 (R u84 Z1425 84) 91),(R (R Z6846 u28 28) u116 116),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,(R Z2187 u110 110),Z3254⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z884,(R Z5389 u107 107),Z884,Z884⟩,⟨(R u1 Z1666 1),(R Z7118 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2503 u110 110) u128 128)⟩,⟨⟨Z297,Z4266,Z297,Z297⟩,⟨Z1088,Z5685,Z1088,Z1088⟩,⟨Z1822,(R Z7596 u28 28),Z1822,Z1822⟩,(R u117 Z2757 117)⟩,⟨⟨Z459,(R (R Z4832 u12 12) u76 76),Z459,Z459⟩,⟨Z1232,Z5836,Z1232,Z1232⟩,⟨(R u7 Z1990 7),(R Z7830 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R Z700 u110 110),Z4941,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1481,(R Z6879 u116 116),Z1481,Z1481⟩,Z2253,Z3327⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3689,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z910,(R Z5556 u107 107),Z910,Z910⟩,⟨Z1726,(R Z7178 u28 28),Z1726,Z1726⟩,Z2560⟩,⟨⟨(R u71 Z319 71),(R Z4619 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1124,(R Z5708 u107 107),Z1124,Z1124⟩,⟨Z1838,Z7717,Z1838,Z1838⟩,(R u126 Z2815 126)⟩,⟨⟨(R Z492 u76 76),(R (R Z4854 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5862,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,Z2047,Z3018⟩,⟨⟨(R u71 Z733 71),Z5018,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1542 126),Z6897,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2295,Z3385⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3757,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z999 84),Z5641,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1752,(R Z7358 u28 28),Z1752,Z1752⟩,Z2623⟩,⟨⟨(R u7 Z336 7),(R (R Z4768 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),Z5771,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1897 u53 53),(R Z7755 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z2858⟩,⟨⟨Z628,(R (R (R Z4873 u12 12) u76 76) u107 107),Z628,Z628⟩,⟨(R u91 Z1377 91),Z6732,(R u91 Z1377 91),(R u91 Z1377 91)⟩,(R u121 Z2126 121),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R Z783 u12 12),Z5256,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u91 Z1584 91),(R Z6990 u116 116),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2402,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3449,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z798,(R Z5278 u107 107),Z798,Z798⟩,⟨(R u91 Z1590 91),(R Z6997 u28 28),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2413⟩,⟨⟨(R u84 Z186 84),Z3821,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1008 84),(R Z5654 u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1757,(R (R Z7390 u104 104) u116 116),Z1757,Z1757⟩,Z2656⟩,⟨⟨(R u7 Z341 7),(R (R Z4777 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1169 71),Z5788,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u117 Z1905 117),(R Z7763 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2864 117)⟩,⟨⟨Z637,(R (R Z4878 u12 12) u76 76),Z637,Z637⟩,⟨(R u91 Z1386 91),(R Z6746 u116 116),(R u91 Z1386 91),(R u91 Z1386 91)⟩,Z2151,(R Z3121 u116 116)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3521,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),Z5358,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1638,Z7059,Z1638,Z1638⟩,(R Z2453 u107 107)⟩,⟨⟨Z286,(R (R Z4024 u12 12) u76 76),Z286,Z286⟩,⟨Z1054,(R Z5672 u107 107),Z1054,Z1054⟩,⟨Z1797,(R (R Z7529 u28 28) u116 116),Z1797,Z1797⟩,Z2678⟩,⟨⟨(R u65 Z418 65),(R (R Z4798 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1213 84),(R Z5814 u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1969,(R (R Z7810 u104 104) u116 116),Z1969,Z1969⟩,(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z4901 u12 12) u76 76),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1435 84),(R Z6858 u104 104),(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2204,(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z895,Z5417,Z895,Z895⟩,⟨(R u65 Z1695 65),(R (R Z7132 u28 28) u104 104),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z2509 57)⟩,⟨⟨(R u7 Z305 7),Z4476,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1103,Z5691,Z1103,Z1103⟩,⟨Z1827,(R (R Z7647 u28 28) u104 104),Z1827,Z1827⟩,(R (R u117 Z2767 117) u125 125)⟩,⟨⟨Z473,(R (R (R Z4840 u12 12) u76 76) u107 107),Z473,Z473⟩,⟨(R u121 Z1268 121),Z5842,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1997 7),(R (R Z7846 u104 104) u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2955 121)⟩,⟨⟨Z705,Z4992,Z705,Z705⟩,⟨(R Z1495 u125 125),Z6886,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R Z2267 u12 12),Z3355⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3696,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z942 u20 20) u27 27),Z5587,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1736,(R Z7250 u28 28),Z1736,Z1736⟩,(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨⟨(R u71 Z325 71),(R (R Z4734 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1129,Z5741,Z1129,Z1129⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z7742 u28 28),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,Z2832⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R (R Z4860 u12 12) u76 76),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨Z1337,Z6030,Z1337,Z1337⟩,Z2056,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z745 71),Z5050,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1553,Z6918,Z1553,Z1553⟩,(R (R Z2321 u61 61) u173 173),Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3472,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z805 u76 76),Z5290,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u91 Z1597 91),Z7031,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2429⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3854,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5658,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1761,(R Z7418 u104 104),Z1761,Z1761⟩,(R Z2661 u116 116)⟩,⟨⟨(R u71 Z361 71),(R (R Z4782 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),(R Z5794 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1919,(R Z7767 u28 28),Z1919,Z1919⟩,Z2869⟩,⟨⟨Z646,(R (R Z4883 u12 12) u76 76),Z646,Z646⟩,⟨(R u91 Z1390 91),Z6798,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),(R u126 Z3208 126)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3547,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z853 65),(R Z5364 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1654 u128 128),(R Z7072 u28 28),(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2463⟩,⟨⟨Z290,(R (R Z4031 u12 12) u76 76),Z290,Z290⟩,⟨(R u117 Z1064 117),(R Z5677 u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1815 u107 107),(R Z7589 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R Z2691 u20 20)⟩,⟨⟨(R u65 Z427 65),(R (R Z4820 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1221 84),Z5818,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z1975 u110 110),(R Z7817 u116 116),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,⟨⟨Z683,Z4927,Z683,Z683⟩,⟨Z1461,Z6865,Z1461,Z1461⟩,Z2242,Z3317⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3647,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z902 84),Z5524,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1703 65),(R Z7136 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2541 121)⟩,⟨⟨(R u7 Z310 7),Z4506,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1108,Z5696,Z1108,Z1108⟩,⟨Z1831,(R Z7651 u28 28),Z1831,Z1831⟩,(R u126 (R u117 Z2800 117) 126)⟩,⟨⟨Z485,(R (R Z4844 u12 12) u76 76),Z485,Z485⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5851,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u71 Z2021 71),(R Z7851 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z714 7),Z4996,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1499 u125 125),Z6890,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2282,Z3373⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3729,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 (R u84 Z948 84) 91),Z5592,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1741,(R (R Z7255 u28 28) u116 116),Z1741,Z1741⟩,(R Z2608 u116 116)⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4742 u12 12) u76 76) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),(R Z5753 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z7746 u28 28) u116 116),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,Z2850⟩,⟨⟨Z599,(R (R Z4865 u12 12) u76 76),Z599,Z599⟩,⟨(R u91 Z1368 91),(R Z6554 u28 28),(R u91 Z1368 91),(R u91 Z1368 91)⟩,(R u57 Z2095 57),(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨(R u71 Z751 71),Z5245,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1574 u27 27),(R Z6936 u28 28),(R Z1574 u27 27),(R Z1574 u27 27)⟩,Z2339,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3498,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z809 u76 76),Z5310,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1614,Z7040,Z1614,Z1614⟩,Z2437⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4002 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5663 u107 107),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1765,Z7483,Z1765,Z1765⟩,Z2665⟩,⟨⟨(R u71 Z366 71),(R (R Z4788 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1197,(R Z5800 u107 107),Z1197,Z1197⟩,⟨Z1931,(R Z7780 u116 116),Z1931,Z1931⟩,Z2885⟩,⟨⟨Z651,(R (R Z4888 u12 12) u76 76),Z651,Z651⟩,⟨(R u91 Z1421 91),(R (R Z6843 u28 28) u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R Z2183 u110 110),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3609,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z864,Z5381,Z864,Z864⟩,⟨(R Z1658 u128 128),(R Z7097 u28 28),(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨⟨Z294,(R (R Z4042 u12 12) u76 76),Z294,Z294⟩,⟨Z1077,Z5681,Z1077,Z1077⟩,⟨Z1819,(R Z7593 u28 28),Z1819,Z1819⟩,(R u117 Z2749 117)⟩,⟨⟨Z436,(R (R Z4828 u12 12) u76 76),Z436,Z436⟩,⟨(R u84 Z1225 84),Z5827,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1984 7),(R Z7826 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2945 57)⟩,⟨⟨Z690,Z4935,Z690,Z690⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6875 u104 104),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2247,Z3322⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3663,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z906 84),Z5530,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1718,Z7175,Z1718,Z1718⟩,(R u121 Z2548 121)⟩,⟨⟨(R u7 Z316 7),(R Z4602 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1119,Z5705,Z1119,Z1119⟩,⟨Z1835,(R Z7693 u28 28),Z1835,Z1835⟩,(R u126 Z2809 126)⟩,⟨⟨(R Z489 u76 76),(R (R (R Z4850 u12 12) u76 76) u107 107),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1288,Z5856,Z1288,Z1288⟩,Z2041,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 Z722 7),Z5002,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1536 126),Z6894,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R (R Z2292 u76 76) u107 107),Z3380⟩⟩,⟨⟨⟨Z141,Z3753,Z141,Z141⟩,⟨(R u91 Z961 91),Z5606,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1749,(R Z7297 u28 28),Z1749,Z1749⟩,Z2613⟩,⟨⟨(R u71 Z333 71),(R (R Z4748 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1146 7),(R Z5759 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1876,(R (R Z7752 u28 28) u116 116),Z1876,Z1876⟩,(R u117 Z2854 117)⟩,⟨⟨Z623,(R (R (R Z4869 u12 12) u76 76) u107 107),Z623,Z623⟩,⟨(R u91 Z1374 91),(R (R Z6682 u104 104) u116 116),(R u91 Z1374 91),(R u91 Z1374 91)⟩,(R u121 Z2115 121),Z3071⟩,⟨⟨(R Z779 u12 12),Z5250,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1581,(R Z6972 u28 28),Z1581,Z1581⟩,(R (R Z2346 u110 110) u125 125),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3505,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),(R Z5354 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1633,Z7052,Z1633,Z1633⟩,(R Z2449 u107 107)⟩,⟨⟨Z268,(R (R Z4012 u12 12) u76 76),Z268,Z268⟩,⟨(R Z1047 u53 53),Z5667,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1790,(R Z7510 u116 116),Z1790,Z1790⟩,Z2671⟩,⟨⟨(R u1 Z389 1),(R (R Z4793 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1207 u20 20),(R Z5806 u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z7799,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨Z657,(R (R Z4893 u12 12) u76 76),Z657,Z657⟩,⟨(R u91 Z1427 91),Z6849,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R Z2188 u110 110),Z3255⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z887 u20 20),Z5401,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u1 Z1672 1),(R Z7128 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨⟨Z298,Z4374,Z298,Z298⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5686,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1823,(R Z7610 u116 116),Z1823,Z1823⟩,(R u117 Z2758 117)⟩,⟨⟨(R Z461 u12 12),(R (R Z4836 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1235,Z5837,Z1235,Z1235⟩,⟨(R u7 Z1992 7),(R Z7832 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2949 121)⟩,⟨⟨(R Z701 u110 110),Z4967,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1484,(R Z6881 u116 116),Z1484,Z1484⟩,Z2254,Z3328⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3690,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z915,(R Z5557 u107 107),Z915,Z915⟩,⟨Z1729,Z7189,Z1729,Z1729⟩,Z2576⟩,⟨⟨(R u71 Z320 71),(R Z4620 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1125,Z5714,Z1125,Z1125⟩,⟨Z1846,(R Z7728 u116 116),Z1846,Z1846⟩,(R u126 Z2816 126)⟩,⟨⟨Z493,(R (R Z4856 u12 12) u76 76),Z493,Z493⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5866,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,Z2052,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z736 71),Z5019,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1544 126),Z6898,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2310,Z3386⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3795,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z1001 84),Z5645,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1753,(R Z7359 u28 28),Z1753,Z1753⟩,Z2630⟩,⟨⟨(R u7 Z337 7),(R (R Z4772 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),Z5772,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1899,(R (R Z7757 u28 28) u116 116),Z1899,Z1899⟩,Z2859⟩,⟨⟨Z629,(R (R (R Z4874 u12 12) u76 76) u107 107),Z629,Z629⟩,⟨(R u91 Z1378 91),(R Z6738 u28 28),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u121 Z2128 121),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R Z784 u12 12),Z5257,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u91 Z1585 91),(R Z6993 u28 28),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2404,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3469,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z799,(R Z5280 u107 107),Z799,Z799⟩,⟨(R u91 Z1591 91),(R Z6998 u28 28),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2423⟩,⟨⟨(R Z189 u76 76),Z3823,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u84 Z1010 84),Z5655,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1758,Z7392,Z1758,Z1758⟩,Z2658⟩,⟨⟨(R u7 Z342 7),(R (R Z4778 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),(R Z5790 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u117 Z1909 117),(R (R Z7764 u28 28) u116 116),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2865 117)⟩,⟨⟨Z638,(R (R Z4880 u12 12) u76 76),Z638,Z638⟩,⟨(R u91 Z1387 91),Z6748,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3524,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),Z5360,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1640,Z7061,Z1640,Z1640⟩,Z2454⟩,⟨⟨Z287,(R (R Z4026 u12 12) u76 76),Z287,Z287⟩,⟨(R u117 Z1056 117),(R Z5673 u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1803,(R Z7568 u28 28),Z1803,Z1803⟩,Z2680⟩,⟨⟨(R u65 Z421 65),(R (R Z4814 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1215 84),(R Z5815 u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z1971 u104 104) u110 110),Z7812,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,(R (R Z2926 u116 116) u128 128)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z4902 u12 12) u76 76),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1438 84),Z6859,(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2207,(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z897,Z5521,Z897,Z897⟩,⟨(R u65 Z1698 65),(R Z7133 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2516 57)⟩,⟨⟨(R u7 Z306 7),Z4492,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1104,Z5692,Z1104,Z1104⟩,⟨Z1828,(R Z7648 u28 28),Z1828,Z1828⟩,(R (R u117 Z2769 117) u125 125)⟩,⟨⟨Z476,(R (R Z4841 u12 12) u76 76),Z476,Z476⟩,⟨(R u121 Z1270 121),Z5845,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2016 71),(R (R Z7848 u104 104) u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z707 7),(R Z4993 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1496 u125 125),Z6887,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R Z2268 u12 12),Z3357⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3725,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z944 84),Z5588,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1738,(R (R Z7252 u28 28) u104 104),Z1738,Z1738⟩,Z2596⟩,⟨⟨(R u71 Z326 71),(R (R Z4737 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1132 7),Z5745,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1866 u104 104),(R (R Z7743 u28 28) u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2834⟩,⟨⟨(R Z519 u27 27),(R (R Z4861 u12 12) u76 76),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1338,(R Z6130 u28 28),Z1338,Z1338⟩,Z2083,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z746 71),Z5054,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1555,(R Z6922 u28 28),Z1555,Z1555⟩,Z2332,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3475,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z806 u76 76),Z5293,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u91 Z1598 91),(R Z7032 u116 116),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2430⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3866,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5660,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1762,(R Z7449 u28 28),Z1762,Z1762⟩,(R Z2662 u116 116)⟩,⟨⟨(R u71 Z362 71),(R (R Z4783 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,(R Z5796 u107 107),Z1182,Z1182⟩,⟨Z1924,(R (R Z7768 u28 28) u116 116),Z1924,Z1924⟩,Z2876⟩,⟨⟨Z647,(R (R Z4884 u12 12) u76 76),Z647,Z647⟩,⟨(R u91 Z1391 91),(R Z6808 u28 28),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2164,(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3550,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z854 65),(R Z5373 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1655 u128 128),Z7073,(R Z1655 u128 128),(R Z1655 u128 128)⟩,Z2472⟩,⟨⟨Z291,(R (R Z4032 u12 12) u76 76),Z291,Z291⟩,⟨(R u117 Z1067 117),(R Z5678 u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1816 u107 107),(R Z7590 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R Z2692 u20 20)⟩,⟨⟨(R u65 Z428 65),(R (R Z4823 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1222,Z5820,Z1222,Z1222⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z7823 u104 104),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,(R u57 Z2939 57)⟩,⟨⟨Z684,(R Z4928 u107 107),Z684,Z684⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6866,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,Z2243,Z3318⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3649,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z903 84),Z5526,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1704 65),Z7152,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2542 121)⟩,⟨⟨(R u7 Z312 7),Z4508,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1110,Z5697,Z1110,Z1110⟩,⟨Z1832,(R Z7665 u116 116),Z1832,Z1832⟩,(R u126 (R u117 Z2803 117) 126)⟩,⟨⟨Z486,(R (R Z4846 u12 12) u76 76),Z486,Z486⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5852,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R u71 Z2022 71),(R u121 Z2963 121)⟩,⟨⟨(R u7 Z716 7),Z4997,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1530 126),(R Z6891 u28 28),(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2285,Z3375⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3732,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z950 84),Z5593,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1743,(R Z7256 u28 28),Z1743,Z1743⟩,(R Z2610 u116 116)⟩,⟨⟨(R u71 Z330 71),(R (R Z4744 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),(R Z5754 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z7749 u28 28) u104 104),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,(R Z2851 u53 53)⟩,⟨⟨Z609,(R (R Z4866 u12 12) u76 76),Z609,Z609⟩,⟨(R u91 Z1369 91),(R Z6594 u116 116),(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R u57 Z2099 57),(R u121 Z3055 121)⟩,⟨⟨Z758,Z5247,Z758,Z758⟩,⟨(R Z1578 u27 27),Z6937,(R Z1578 u27 27),(R Z1578 u27 27)⟩,(R (R Z2342 u110 110) u125 125),Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3500,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z810 u76 76),Z5312,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z7042,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,Z2441⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4003 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1023,Z5664,Z1023,Z1023⟩,⟨Z1773,(R Z7486 u116 116),Z1773,Z1773⟩,Z2667⟩,⟨⟨(R u71 Z368 71),(R (R Z4789 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1203 u20 20),(R Z5802 u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1937,(R (R Z7789 u104 104) u116 116),Z1937,Z1937⟩,Z2888⟩,⟨⟨Z652,(R (R Z4889 u12 12) u76 76),Z652,Z652⟩,⟨(R u91 (R u84 Z1422 84) 91),(R Z6844 u28 28),(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,(R Z2185 u110 110),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3610,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z873,(R Z5384 u107 107),Z873,Z873⟩,⟨Z1659,Z7106,Z1659,Z1659⟩,Z2487⟩,⟨⟨Z295,(R (R Z4044 u12 12) u76 76),Z295,Z295⟩,⟨Z1079,Z5682,Z1079,Z1079⟩,⟨Z1820,(R Z7594 u28 28),Z1820,Z1820⟩,(R u117 Z2751 117)⟩,⟨⟨Z440,(R (R (R Z4829 u12 12) u76 76) u107 107),Z440,Z440⟩,⟨(R u84 Z1226 84),Z5830,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u7 Z1986 7),Z7827,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2946 57)⟩,⟨⟨Z692,Z4936,Z692,Z692⟩,⟨Z1475,(R (R Z6876 u104 104) u116 116),Z1475,Z1475⟩,Z2248,Z3323⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3665,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z907,Z5545,Z907,Z907⟩,⟨Z1723,Z7176,Z1723,Z1723⟩,(R u121 (R u117 Z2550 117) 121)⟩,⟨⟨(R u7 Z317 7),(R Z4610 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1121,Z5706,Z1121,Z1121⟩,⟨Z1836,(R (R Z7695 u28 28) u116 116),Z1836,Z1836⟩,(R u126 Z2812 126)⟩,⟨⟨(R Z490 u76 76),(R (R Z4852 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5860,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,Z2042,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z723 7),Z5010,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1539 126),Z6895,(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R (R Z2293 u76 76) u107 107),Z3382⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3754,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z997 84),Z5615,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1750,Z7298,Z1750,Z1750⟩,Z2619⟩,⟨⟨Z334,(R (R Z4749 u12 12) u76 76),Z334,Z334⟩,⟨(R u7 Z1148 7),(R Z5760 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1893,(R Z7753 u28 28),Z1893,Z1893⟩,(R u117 Z2855 117)⟩,⟨⟨Z625,(R (R (R Z4870 u12 12) u76 76) u107 107),Z625,Z625⟩,⟨(R u91 Z1375 91),(R Z6702 u116 116),(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R u121 Z2117 121),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R Z780 u12 12),Z5251,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1582,(R Z6980 u116 116),Z1582,Z1582⟩,(R Z2347 u125 125),Z3428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z823 1),Z5355,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1634,Z7054,Z1634,Z1634⟩,(R Z2450 u107 107)⟩,⟨⟨Z269,(R (R (R Z4014 u12 12) u76 76) u107 107),Z269,Z269⟩,⟨(R Z1049 u53 53),Z5669,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1791,(R Z7520 u116 116),Z1791,Z1791⟩,Z2672⟩,⟨⟨(R u1 Z392 1),(R (R Z4794 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1208 u20 20),(R Z5808 u107 107),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z1956,(R Z7801 u116 116),Z1956,Z1956⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨Z663,(R (R Z4895 u12 12) u76 76),Z663,Z663⟩,⟨(R u91 (R u84 Z1429 84) 91),(R Z6851 u104 104),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,Z2194,Z3256⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z891 84),Z5410,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1689 65),(R Z7129 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2505 u104 104) u128 128)⟩,⟨⟨(R u7 Z302 7),Z4422,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5687,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1824,(R Z7633 u28 28),Z1824,Z1824⟩,(R u117 Z2761 117)⟩,⟨⟨(R Z462 u12 12),(R (R Z4837 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1242 57),Z5838,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1993 7),(R Z7840 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2951 121)⟩,⟨⟨(R Z702 u110 110),Z4969,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1485,(R Z6883 u116 116),Z1485,Z1485⟩,Z2256,Z3351⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3691,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z938 u20 20) u27 27),Z5570,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1730,(R Z7217 u28 28),Z1730,Z1730⟩,(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨⟨(R u71 Z321 71),Z4704,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1126,Z5715,Z1126,Z1126⟩,⟨Z1848,(R Z7737 u28 28),Z1848,Z1848⟩,(R u126 Z2818 126)⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R Z4857 u12 12) u76 76),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨Z1322,Z5867,Z1322,Z1322⟩,Z2053,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z739 71),Z5030,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 Z1545 126),(R Z6899 u116 116),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3388⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3799,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z1002 84),Z5646,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1754,(R (R Z7360 u28 28) u116 116),Z1754,Z1754⟩,Z2632⟩,⟨⟨(R u7 Z338 7),(R (R Z4773 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1163 71),Z5777,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u117 Z1900 117),(R (R Z7759 u28 28) u104 104),(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2860⟩,⟨⟨Z631,(R (R (R Z4875 u12 12) u76 76) u107 107),Z631,Z631⟩,⟨(R u91 Z1379 91),Z6741,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R Z2131 u107 107),(R (R Z3118 u116 116) u128 128)⟩,⟨⟨Z787,(R Z5268 u107 107),Z787,Z787⟩,⟨(R u91 Z1586 91),(R Z6994 u28 28),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2407,Z3445⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35152 ok35152)
