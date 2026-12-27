import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s25470 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 702645112806801432) (lf 57349) (lf 57349)) (node (lf 15100780689) (lf 1103500666968145956) (lf 15100780689) (lf 15100780689)) (lf 14161600707) (lf 2007251)) (node (node (lf 352267) (lf 1053928082765594652) (lf 352267) (lf 352267)) (node (lf 828759099600830600) (lf 7969849198544423469064) (lf 828759099600830600) (lf 828759099600830600)) (lf 44535388872717) (lf 3227925)) (node (node (lf 10134659219) (lf 864793389882146874) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446959) (lf 828755799856988180) (lf 62126769446959) (lf 62126769446959)) (lf 1098997070630109380) (lf 3187075)) (node (node (lf 48380189523976) (lf 8053899364) (lf 48380189523976) (lf 48380189523976)) (node (lf 12416639129) (lf 8781505954281794551846) (lf 12416639129) (lf 12416639129)) (lf 6778806339) (lf 98965375615028))) (node (node (node (lf 1138823) (lf 7822239225953552613400) (lf 1138823) (lf 1138823)) (node (lf 11476967587) (lf 1103512761998884906) (lf 11476967587) (lf 11476967587)) (lf 117111747289221) (lf 974951)) (node (node (lf 112711552835717) (lf 94566053969964) (lf 112711552835717) (lf 112711552835717)) (node (lf 8633859947400709554314) (lf 7453151215494289850380) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1695823) (lf 3309861)) (node (node (lf 46730922074117) (lf 1008911877701107776) (lf 46730922074117) (lf 46730922074117)) (node (lf 3959857203) (lf 6493992586751244533782) (lf 3959857203) (lf 3959857203)) (lf 66526963769431) (lf 1053925882802143243)) (node (node (lf 85231410240267290920763402) (lf 1103490769484300296) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 104466155454618) (lf 909834889216999492) (lf 104466155454618) (lf 104466155454618)) (lf 1925227) (lf 105562176946240))) (node (node (node (lf 4630618117) (lf 954846690597830680) (lf 4630618117) (lf 4630618117)) (node (lf 12148121765) (lf 134706147819630) (lf 12148121765) (lf 12148121765)) (lf 1777863) (lf 7919747166)) (node (node (lf 1302673) (lf 1053941275965440052) (lf 1302673) (lf 1302673)) (node (lf 130303739125901) (lf 828753600296828940) (lf 130303739125901) (lf 130303739125901)) (lf 14966972619) (lf 3350935)) (node (node (lf 117110136316053) (lf 112158240014412) (lf 117110136316053) (lf 117110136316053)) (node (lf 29140480991253) (lf 1071957876451164182) (lf 29140480991253) (lf 29140480991253)) (lf 14967005387) (lf 85769960259595)) (node (node (lf 10537361557) (lf 1103464382010146836) (lf 10537361557) (lf 10537361557)) (lf 106115691405471) (lf 1062978719843958954) (lf 123154362794070))) (node (node (node (lf 319495) (lf 810733701679185948) (lf 319495) (lf 319495)) (node (lf 12416508069) (lf 1103503968992739416) (lf 12416508069) (lf 12416508069)) (lf 99740291179273090748661770) (lf 3227913)) (node (node (lf 5435957261) (lf 918834387595395126) (lf 5435957261) (lf 5435957261)) (node (lf 7449468971) (lf 6051207677487115059220) (lf 7449468971) (lf 7449468971)) (lf 1728595) (lf 3211601)) (node (node (lf 84023517438318590189256710) (lf 1053958868554301524) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015777091751) (lf 855785095276511268) (lf 105015777091751) (lf 105015777091751)) (lf 1843297) (lf 94567329103916)) (node (node (lf 10671579287) (lf 1103503964563554326) (lf 10671579287) (lf 10671579287)) (lf 12953575609) (lf 131407344681134) (lf 8053882891)))) (node (node (node (node (lf 155659) (lf 8264916047727113371672) (lf 155659) (lf 155659)) (node (lf 15101075609) (lf 1103478676869480486) (lf 15101075609) (lf 15101075609)) (lf 8338874188302428700867) (lf 2023603)) (node (node (lf 1400971) (lf 819749698234925100) (lf 1400971) (lf 1400971)) (node (lf 90068884478223274941366282) (lf 8191327221019652587528) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 43985633050636) (lf 3211543)) (node (node (lf 10403111059) (lf 954865383637680186) (lf 10403111059) (lf 10403111059)) (node (lf 11216124826914795126800) (lf 855785094202769428) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1098997070629994644) (lf 702645114081869848)) (node (node (lf 10268893321) (lf 8053981286) (lf 10268893321) (lf 10268893321)) (node (lf 12953526425) (lf 972878685991010346) (lf 12953526425) (lf 12953526425)) (lf 128658095751330) (lf 100064618528822))) (node (node (node (lf 1335435) (lf 819738703118647320) (lf 1335435) (lf 1335435)) (node (lf 12013887651) (lf 1103490772168654896) (lf 12013887651) (lf 12013887651)) (lf 12027664488512300269574) (lf 7986798647)) (node (node (lf 7527046280383705464964) (lf 7822338320538517733428) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1417261) (lf 8781316788803793485836) (lf 1417261) (lf 1417261)) (lf 7449747535) (lf 3260711)) (node (node (lf 83418980732527781374738436) (lf 1053947873974894656) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3691405347) (lf 7305658333195195957270) (lf 3691405347) (lf 3691405347)) (lf 53332287332377) (lf 83572212826136)) (node (node (lf 102814874558611) (lf 1103503963624030216) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356244535) (lf 972886383511928902) (lf 35738356244535) (lf 35738356244535)) (lf 60480320782378) (lf 112159246712908))) (node (node (node (lf 10000343173) (lf 1008889885857857560) (lf 10000343173) (lf 10000343173)) (node (lf 810742502000967812) (lf 1103500668712976446) (lf 810742502000967812) (lf 810742502000967812)) (lf 1712325) (lf 17248821441)) (node (node (lf 1433739) (lf 98964100399156) (lf 1433739) (lf 1433739)) (node (lf 792728653582860428) (lf 828759097855049740) (lf 792728653582860428) (lf 792728653582860428)) (lf 16040845519) (lf 3342661)) (node (node (lf 117110136283269) (lf 1053958868151484500) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557064724) (lf 6493992588950267789338) (lf 3557064724) (lf 3557064724)) (lf 14899888282) (lf 819749699509993516)) (node (node (lf 86321998758028) (lf 1103478675661520916) (lf 86321998758028) (lf 86321998758028)) (lf 105015911309471) (lf 15906480301) (lf 9060679766))) (node (node (node (lf 1368199) (lf 837755300651417628) (lf 1368199) (lf 1368199)) (node (lf 12416508041) (lf 6051198663690790535176) (lf 12416508041) (lf 12416508041)) (lf 13758980291) (lf 3178765)) (node (node (lf 9731940489) (lf 954863184614424630) (lf 9731940489) (lf 9731940489)) (node (lf 11879702699) (lf 7010438369321756573716) (lf 11879702699) (lf 11879702699)) (lf 14295916691) (lf 3227993)) (node (node (lf 100615985504407) (lf 1053965465221333078) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015642742935) (lf 8781623046772594769956) (lf 105015642742935) (lf 105015642742935)) (lf 6510329936) (lf 918833289358835764)) (node (node (lf 14966579351) (lf 1103478676064174106) (lf 14966579351) (lf 14966579351)) (lf 17248559289) (lf 62129856716849) (lf 9329115238)))) (node (node (node (node (lf 548883) (lf 7822230218754297856024) (lf 548883) (lf 548883)) (node (lf 1008911880251736216) (lf 1103500667102363686) (lf 1008911880251736216) (lf 1008911880251736216)) (lf 11953868503918561476612) (lf 1108019663920054450)) (node (node (lf 80999653353768227677749252) (lf 954857684774584364) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129204361732267) (lf 6051198665889813790732) (lf 129204361732267) (lf 129204361732267)) (lf 114912724033677) (lf 3326231)) (node (node (lf 14161240211) (lf 102262635266106) (lf 14161240211) (lf 14161240211)) (node (lf 106114751783085) (lf 936849887495585812) (lf 106114751783085) (lf 106114751783085)) (lf 52232641470535) (lf 819738704393715736)) (node (node (lf 119307280507017) (lf 1103464381204840456) (lf 119307280507017) (lf 119307280507017)) (node (lf 32439015923739) (lf 936849889374634032) (lf 32439015923739) (lf 32439015923739)) (lf 55531914428452) (lf 1008908580441292858))) (node (node (node (lf 1597603) (lf 837753101628162072) (lf 1597603) (lf 1597603)) (node (lf 29140078338083) (lf 1103512762401538096) (lf 29140078338083) (lf 29140078338083)) (lf 13893165251) (lf 991350)) (node (node (lf 253963) (lf 954862082821095476) (lf 253963) (lf 253963)) (node (lf 26941055082509) (lf 828744804203675660) (lf 26941055082509) (lf 26941055082509)) (lf 6375989319) (lf 3195179)) (node (node (lf 99516339626131) (lf 954875279242330188) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170899) (lf 828755799991205910) (lf 12148170899) (lf 12148170899)) (lf 12691900403601495457816) (lf 837755301926486044)) (node (node (lf 12550627475) (lf 1103473177566429196) (lf 12550627475) (lf 12550627475)) (node (lf 4362592303) (lf 999913478834339920) (lf 4362592303) (lf 4362592303)) (lf 131407546245291) (lf 116557561380948))) (node (node (node (lf 13221601413) (lf 83570937479192) (lf 13221601413) (lf 13221601413)) (node (lf 10847144907794593103878) (lf 1103500669115629636) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1613961) (lf 3195139)) (node (node (lf 1695879) (lf 837769592960401462) (lf 1695879) (lf 1695879)) (node (lf 1062946280693858444) (lf 909828289194442764) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 12396716465226540220432) (lf 3260743)) (node (node (lf 7822230218758660702340) (lf 8634085149367948017748) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1098979476296319124) (lf 6494019610548032061466) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1826911) (lf 954857688331354156)) (node (node (lf 6375596059) (lf 1103500665894404116) (lf 6375596059) (lf 6375596059)) (lf 864796144299262110) (lf 7584211051) (lf 123153356161031))) (node (node (node (lf 1188959098322862084) (lf 954848889755303964) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1450149) (lf 828744803935240200) (lf 1450149) (lf 1450149)) (lf 129206509461699) (lf 3162383)) (node (node (lf 1187977) (lf 1008906380142968886) (lf 1187977) (lf 1187977)) (node (lf 11745452199) (lf 6272631656766815633428) (lf 11745452199) (lf 11745452199)) (lf 48933972369429) (lf 3211615)) (node (node (lf 819742003801809030) (lf 8053899350) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 9076653869361651925142) (lf 855785095410728998) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 17248821471) (lf 98965106901044)) (node (node (lf 15100797085) (lf 1103475378200330276) (lf 15100797085) (lf 15100797085)) (lf 5033730115) (lf 974931) (lf 128652189565034)))) (node (node (node (node (lf 1138821) (lf 810731503327019032) (lf 1138821) (lf 1138821)) (node (lf 1335331) (lf 134702523826218) (lf 1335331) (lf 1335331)) (lf 14295802051) (lf 991351)) (node (node (lf 95118293082253) (lf 1008900882584829996) (lf 95118293082253) (lf 95118293082253)) (node (lf 102816082649251) (lf 828743704692031500) (lf 102816082649251) (lf 102816082649251)) (lf 936861435992506508) (lf 3277083)) (node (node (lf 46730922074131) (lf 918839885153534016) (lf 46730922074131) (lf 46730922074131)) (node (lf 12953460881) (lf 7674755343157132083220) (lf 12953460881) (lf 12953460881)) (lf 1777753) (lf 954846693215076376)) (node (node (lf 14563877013) (lf 1103478674856214536) (lf 14563877013) (lf 14563877013)) (node (lf 105015911276699) (lf 8781623053369664536624) (lf 105015911276699) (lf 105015911276699)) (lf 61029808136231) (lf 102263910498362))) (node (node (node (lf 2483101701) (lf 864774699392434200) (lf 2483101701) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 134703731900490) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 13356277897) (lf 2105581)) (node (node (lf 647215) (lf 954862084565925940) (lf 647215) (lf 647215)) (node (lf 26391299260428) (lf 6493947545257412608012) (lf 26391299260428) (lf 26391299260428)) (lf 14027448519) (lf 3211569)) (node (node (lf 99516339658901) (lf 112158239916108) (lf 99516339658901) (lf 99516339658901)) (node (lf 12550824099) (lf 855785094336987158) (lf 12550824099) (lf 12550824099)) (lf 123709622493337) (lf 85771235803164)) (node (node (lf 1946370068) (lf 1103486371706159116) (lf 1946370068) (lf 1946370068)) (lf 4228309023) (lf 131407411765419) (lf 1053958868151468043))) (node (node (node (lf 7231862348606289805445) (lf 1053925883742339096) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12282290339) (lf 1103503967784779846) (lf 12282290339) (lf 12282290339)) (lf 1777801) (lf 3318163)) (node (node (lf 7600842271574581133446) (lf 864791190724673590) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228259887) (lf 1071957875780075532) (lf 4228259887) (lf 4228259887)) (lf 15101206733) (lf 3195211)) (node (node (lf 47830836387863) (lf 116556286427220) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638307581975) (lf 828753601907441700) (lf 34638307581975) (lf 34638307581975)) (lf 12913153249393488019486) (lf 1053936877918584843)) (node (node (lf 1302683) (lf 1103478675795738646) (lf 1302683) (lf 1302683)) (lf 4362584112) (lf 7449960551) (lf 128649974808587))) (node (node (node (lf 1187977) (lf 85769960734748) (lf 1187977) (lf 1187977)) (node (lf 12416589961) (lf 7969741112153366380552) (lf 12416589961) (lf 12416589961)) (lf 1679437) (lf 3293455)) (node (node (lf 1204243) (lf 1053942376416755766) (lf 1204243) (lf 1204243)) (node (lf 16040452263) (lf 7969732111551181389844) (lf 16040452263) (lf 16040452263)) (lf 46734747664404) (lf 3342687)) (node (node (lf 48929945346069) (lf 123153356210272) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416639157) (lf 936849888703545382) (lf 12416639157) (lf 12416639157)) (lf 1153045214564909264) (lf 98963563118603)) (node (node (lf 10537345169) (lf 1103489671851704356) (lf 10537345169) (lf 10537345169)) (lf 13624713411) (lf 679987) (lf 7822122132363240767512))))) (node (node (node (node (node (lf 155653) (lf 7527046284777389129752) (lf 155653) (lf 155653)) (node (lf 15101075613) (lf 1103503965503078436) (lf 15101075613) (lf 15101075613)) (lf 15235342531) (lf 2007219)) (node (node (lf 614411) (lf 85769960947740) (lf 614411) (lf 614411)) (node (lf 1400875) (lf 8781505937789120135176) (lf 1400875) (lf 1400875)) (lf 43985633099844) (lf 3277077)) (node (node (lf 10403094675) (lf 864793391090106426) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446957) (lf 7010528441314304147476) (lf 62126769446957) (lf 62126769446957)) (lf 1098997070630109332) (lf 3219847)) (node (node (lf 10268893333) (lf 128650914381924) (lf 10268893333) (lf 10268893333)) (node (lf 12953526453) (lf 8781623047872106397734) (lf 12953526453) (lf 12953526453)) (lf 7181492323) (lf 837769595577647158))) (node (node (node (lf 1204359) (lf 819738700836945944) (lf 1204359) (lf 1204359)) (node (lf 12013838499) (lf 134702523875376) (lf 12013838499) (lf 12013838499)) (lf 954875284410613892) (lf 974935)) (node (node (lf 112711552966797) (lf 819754096281436212) (lf 112711552966797) (lf 112711552966797)) (node (lf 8633913991695816810634) (lf 7674512144379207122956) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 5436465227) (lf 3162407)) (node (node (lf 46732801155093) (lf 105559962189888) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187619) (lf 828752501456273430) (lf 3557187619) (lf 3557187619)) (lf 53332287348761) (lf 83571944325144)) (node (node (lf 10404098780955983101962) (lf 1103492968507588616) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 104466155389082) (lf 936856486981271620) (lf 104466155389082) (lf 104466155389082)) (lf 61030076604459) (lf 105561169854475))) (node (node (node (lf 4630683653) (lf 954846690732048408) (lf 4630683653) (lf 4630683653)) (node (lf 11611185285) (lf 1103489673596534846) (lf 11611185285) (lf 11611185285)) (lf 14564253833) (lf 7919747134)) (node (node (lf 1433745) (lf 98964100268084) (lf 1433745) (lf 1433745)) (node (lf 97318390243469) (lf 6494019602851450667020) (lf 97318390243469) (lf 97318390243469)) (lf 16040714443) (lf 3178821)) (node (node (lf 99516339626117) (lf 1008922871206690900) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557179428) (lf 7305766419586253045782) (lf 3557179428) (lf 3557179428)) (lf 14967005339) (lf 85771236081692)) (node (node (lf 10537361549) (lf 1103472078591655956) (lf 10537361549) (lf 10537361549)) (lf 106115691372719) (lf 1071985919098699946) (lf 123154631229526))) (node (node (node (lf 581639) (lf 810733702350274588) (lf 581639) (lf 581639)) (node (lf 1368229) (lf 1103512765085892696) (lf 1368229) (lf 1368229)) (lf 12175328513094792527882) (lf 3260681)) (node (node (lf 3288473609) (lf 954863182332723254) (lf 3288473609) (lf 3288473609)) (node (lf 4228243495) (lf 6124994653782087483412) (lf 4228243495) (lf 4228243495)) (lf 5839167571) (lf 3244369)) (node (node (lf 84023517546404981246148614) (lf 1053958869091172436) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015777091735) (lf 972878685588357156) (lf 105015777091735) (lf 105015777091735)) (lf 53332690018385) (lf 819754097556504628)) (node (node (lf 12819095707) (lf 1103512760656707606) (lf 12819095707) (lf 12819095707)) (lf 12953575601) (lf 131407344681134) (lf 9329115236)))) (node (node (node (node (lf 286731) (lf 8633850929201975492632) (lf 286731) (lf 286731)) (node (lf 15101075601) (lf 134702523793446) (lf 15101075601) (lf 15101075601)) (lf 1613893) (lf 1859795)) (node (node (lf 1663115) (lf 837764096744439852) (lf 1663115) (lf 1663115)) (node (lf 90068884532267570048622602) (lf 8781623031379431981064) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 130306155323595) (lf 3227927)) (node (node (lf 12013723795) (lf 1008908577555529786) (lf 12013723795) (lf 12013723795)) (node (lf 11216124835161333678096) (lf 882806691967041556) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 52232775721031) (lf 774702708119928856)) (node (node (lf 12416393367) (lf 128650914431082) (lf 12416393367) (lf 12416393367)) (node (lf 864792845495992472) (lf 1071957877793341482) (lf 864792845495992472) (lf 864792845495992472)) (lf 55531981545509) (lf 100064886964278))) (node (node (node (lf 1597579) (lf 7084387477402337886232) (lf 1597579) (lf 1597579)) (node (lf 15235113123) (lf 1103496269726875696) (lf 15235113123) (lf 15235113123)) (lf 12027736546106338197510) (lf 7986667575)) (node (node (lf 7527046286980976582794) (lf 918833286741590068) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055131685) (lf 6051207673089068548108) (lf 26941055131685) (lf 26941055131685)) (lf 5302214727) (lf 3309863)) (node (node (lf 83418980840616371454885892) (lf 105561170247744) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12282405043) (lf 7674593214670058078230) (lf 12282405043) (lf 12282405043)) (lf 66526426865689) (lf 810733703893778460)) (node (node (lf 10537361555) (lf 1103512759717183496) (lf 10537361555) (lf 10537361555)) (node (lf 35738356244511) (lf 936859785516154954) (lf 35738356244511) (lf 35738356244511)) (lf 58830449360938) (lf 112158239719435))) (node (node (node (lf 13221568645) (lf 83569595301912) (lf 13221568645) (lf 13221568645)) (node (lf 56628540137507) (lf 1103503967247908926) (lf 56628540137507) (lf 56628540137507)) (lf 14027366537) (lf 17248813248)) (node (node (lf 1695883) (lf 1053941276905127988) (lf 1695883) (lf 1695883)) (node (lf 1062946280693907620) (lf 7010555458514021908492) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1712209) (lf 3162439)) (node (node (lf 6641530511650192507012) (lf 116555749441620) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 99517816152213) (lf 828752501724708890) (lf 99517816152213) (lf 99517816152213)) (lf 14899822746) (lf 864785690750451723)) (node (node (lf 1302559) (lf 134702523645972) (lf 1302559) (lf 1302559)) (lf 7084410014100092207262) (lf 130307833036972) (lf 9329115222))) (node (node (node (lf 1630343) (lf 864776898415689756) (lf 1630343) (lf 1630343)) (node (lf 1515687) (lf 6124985639985762959368) (lf 1515687) (lf 1515687)) (lf 129206375243971) (lf 3195149)) (node (node (lf 1187981) (lf 1008906378532274230) (lf 1187981) (lf 1187981)) (node (lf 11879702695) (lf 8781325800401094754324) (lf 11879702695) (lf 11879702695)) (lf 1728707) (lf 3277145)) (node (node (lf 6715326495144419672198) (lf 123152819290198) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802505322647) (lf 6494019617145101828134) (lf 135802505322647) (lf 135802505322647)) (lf 6510280784) (lf 954862086109429812)) (node (node (lf 14966841503) (lf 134702523695130) (lf 14966841503) (lf 14966841503)) (lf 17248559281) (lf 7584202832) (lf 128650377510923)))) (node (node (node (node (lf 548899) (lf 810731501582188568) (lf 548899) (lf 548899)) (node (lf 1008911880251736208) (lf 1103503965637296166) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 11953940561512599404548) (lf 2007253)) (node (node (lf 81000833945388945089052676) (lf 8265096202707324796972) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102815948431523) (lf 6124985642184786214924) (lf 102815948431523) (lf 102815948431523)) (lf 130306155323533) (lf 3162395)) (node (node (lf 7748434236364146507923) (lf 102262635282490) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460911) (lf 972878684514615316) (lf 12953460911) (lf 12953460911)) (lf 52232641372183) (lf 837753102903230488)) (node (node (lf 119309428007063) (lf 1103472077786349576) (lf 119309428007063) (lf 119309428007063)) (node (lf 34088820293674) (lf 972878686393663536) (lf 34088820293674) (lf 34088820293674)) (lf 6778552356) (lf 102262634921991))) (node (node (node (lf 7158066364012550996100) (lf 7527136356769936703512) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528894275619) (lf 134702926594110) (lf 55528894275619) (lf 55528894275619)) (lf 113263053914246) (lf 8121139288)) (node (node (lf 385035) (lf 8265096207105371308084) (lf 385035) (lf 385035)) (node (lf 26391299309604) (lf 8781325796003048243212) (lf 26391299309604) (lf 26391299309604)) (lf 7449731143) (lf 3244331)) (node (node (lf 117108525670547) (lf 1008918473160179788) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550856883) (lf 7969759134248457289750) (lf 12550856883) (lf 12550856883)) (lf 12691900407449987498008) (lf 954848891969896476)) (node (node (lf 6862900449933387776138) (lf 1103475376589717516) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362592287) (lf 999917876880851032) (lf 4362592287) (lf 4362592287)) (lf 130307900334283) (lf 1008922873824018516))) (node (node (node (lf 11074183301) (lf 1008889887468552216) (lf 11074183301) (lf 11074183301)) (node (lf 10847144912193109417990) (lf 1103512763743715396) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 1777873) (lf 3227907)) (node (node (lf 1433759) (lf 837769593094619190) (lf 1433759) (lf 1433759)) (node (lf 1433647) (lf 936849886958714892) (lf 1433647) (lf 1433647)) (lf 12396716473473078771728) (lf 3293511)) (node (node (lf 7822230220957683957892) (lf 1008922872280514644) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1098977826827436180) (lf 7010528444612839030810) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 6510338135) (lf 1008900880973791243)) (node (node (lf 4228112407) (lf 1103512760522489876) (lf 4228112407) (lf 4228112407)) (lf 864796144030826654) (lf 62129856929871) (lf 123154362990688))) (node (node (node (lf 1188963496369373188) (lf 954848890426392604) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12416491657) (lf 7305586267904576503816) (lf 12416491657) (lf 12416491657)) (lf 15772278987) (lf 3211535)) (node (node (lf 1450129) (lf 100062404050998) (lf 1450129) (lf 1450129)) (node (lf 12819226795) (lf 6493992585651732906004) (lf 12819226795) (lf 12819226795)) (lf 48933972254741) (lf 3244383)) (node (node (lf 819742003734659206) (lf 128650914381910) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076626847213796245654) (lf 882806693175001126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15101272273) (lf 1008905279020367883)) (node (node (lf 12953313433) (lf 1103478676735262756) (lf 12953313433) (lf 12953313433)) (lf 5033746499) (lf 974899) (lf 9060679792)))) (node (node (node (node (lf 1204357) (lf 810731503863889944) (lf 1204357) (lf 1204357)) (node (lf 2617548835) (lf 1103486373719425066) (lf 2617548835) (lf 2617548835)) (lf 117111747289283) (lf 8121147495)) (node (node (lf 112710479126669) (lf 94566053871660) (lf 112710479126669) (lf 112710479126669)) (node (lf 129205167055019) (lf 7010429357724455305228) (lf 129205167055019) (lf 129205167055019)) (lf 1062963875027697804) (lf 3326235)) (node (node (lf 29139004465171) (lf 954868679890862144) (lf 29139004465171) (lf 29139004465171)) (node (lf 864788446912544912) (lf 8781623037976501747732) (lf 864788446912544912) (lf 864788446912544912)) (lf 53332287348821) (lf 83571944112152)) (node (node (lf 14564139161) (lf 134702523547656) (lf 14564139161) (lf 14564139161)) (node (lf 105015911211163) (lf 891817192172601406) (lf 105015911211163) (lf 105015911211163)) (lf 65427854647335) (lf 105562176667712))) (node (node (node (lf 4630585349) (lf 918817894920978456) (lf 4630585349) (lf 4630585349)) (node (lf 11611185315) (lf 134704134553680) (lf 11611185315) (lf 11611185315)) (lf 14564335815) (lf 2007277)) (node (node (lf 81605370723245044590002182) (lf 954862085102796852) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292645) (lf 828747003226963980) (lf 97318390292645) (lf 97318390292645)) (lf 14966989007) (lf 3244337)) (node (node (lf 117108525703317) (lf 1053954470105104460) (lf 117108525703317) (lf 117108525703317)) (node (lf 12550824083) (lf 882806692101259286) (lf 12550824083) (lf 12550824083)) (lf 14564368537) (lf 85771235917852)) (node (node (lf 1946370060) (lf 1103496267310956556) (lf 1946370060) (lf 1946370060)) (lf 96111964126363120197550110) (lf 1071986469458690250) (lf 116557293224020))) (node (node (node (lf 1105927) (lf 83570937692184) (lf 1105927) (lf 1105927)) (node (lf 12282355879) (lf 1103512763877933126) (lf 12282355879) (lf 12282355879)) (lf 972891882010476680) (lf 3350935)) (node (node (lf 1187857) (lf 864791190858891318) (lf 1187857) (lf 1187857)) (node (lf 7449485359) (lf 7231979437793722482700) (lf 7449485359) (lf 7449485359)) (lf 14027432081) (lf 3244363)) (node (node (lf 47832447000599) (lf 1053958868151615572) (lf 47832447000599) (lf 47832447000599)) (node (lf 531458844581576726) (lf 828755800930730020) (lf 531458844581576726) (lf 531458844581576726)) (lf 15101321423) (lf 94565516541963)) (node (node (lf 1302679) (lf 134702523662358) (lf 1302679) (lf 1302679)) (lf 532542) (lf 110620845065368920025317422) (lf 7517011979))) (node (node (node (lf 1253513) (lf 1008892086491807772) (lf 1253513) (lf 1253513)) (node (lf 1515697) (lf 855785093397463048) (lf 1515697) (lf 1515697)) (lf 44535388921925) (lf 3326223)) (node (node (lf 1543675923) (lf 100063612108854) (lf 1543675923) (lf 1543675923)) (node (lf 16040583343) (lf 6272640663966070390804) (lf 16040583343) (lf 16040583343)) (lf 48384216432660) (lf 3162479)) (node (node (lf 48929945346057) (lf 1053965466160939104) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107974297) (lf 972878685722574886) (lf 101717107974297) (lf 101717107974297)) (lf 1859683) (lf 98964099989511)) (node (node (lf 12953297049) (lf 1103490771363348516) (lf 12953297049) (lf 12953297049)) (lf 14161584323) (lf 64877763379250) (lf 702645111464624152))))) (node (node (node (node (node (lf 286725) (lf 7822194189957278826520) (lf 286725) (lf 286725)) (node (lf 12953264273) (lf 1103512761596231716) (lf 12953264273) (lf 12953264273)) (lf 14161633475) (lf 2023651)) (node (node (lf 1155211) (lf 7527082324569524437036) (lf 1155211) (lf 1155211)) (node (lf 58827831877675) (lf 7969885227341442498568) (lf 58827831877675) (lf 58827831877675)) (lf 43985633099788) (lf 3326229)) (node (node (lf 12013707411) (lf 918836586618650682) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446929) (lf 828759098391920660) (lf 62126769446929) (lf 62126769446929)) (lf 9002984002601856041108) (lf 9060679691)) (node (node (lf 84122774184073) (lf 8053981284) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288703129) (lf 828759099868315690) (lf 106115288703129) (lf 106115288703129)) (lf 15772442819) (lf 954863185621057590))) (node (node (node (lf 1335431) (lf 819738701910687768) (lf 1335431) (lf 1335431)) (node (lf 15235063971) (lf 1103486374122078256) (lf 15235063971) (lf 15235063971)) (lf 1630279) (lf 974903)) (node (node (lf 6346382602072256233604) (lf 837768494790950964) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8633913990596238000266) (lf 7969660049559096819724) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 5436465223) (lf 3211559)) (node (node (lf 46732801187861) (lf 105561170149440) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187603) (lf 8781388851895389683734) (lf 3557187603) (lf 3557187603)) (lf 66526426882073) (lf 83570936971271)) (node (node (lf 10404224882845061103626) (lf 1103496267042521096) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 102816283967642) (lf 972885284000301124) (lf 102816283967642) (lf 102816283967642)) (lf 60480320979018) (lf 112156897542155))) (node (node (node (lf 4630814725) (lf 954846691403137048) (lf 4630814725) (lf 4630814725)) (node (lf 12148056197) (lf 1103490773108179006) (lf 12148056197) (lf 12148056197)) (lf 1630345) (lf 7919616062)) (node (node (lf 1695889) (lf 1008905280631341108) (lf 1695889) (lf 1695889)) (node (lf 130304007577741) (lf 828755799320117260) (lf 130304007577741) (lf 130304007577741)) (lf 14966972615) (lf 3195205)) (node (node (lf 117108525670533) (lf 116554944135252) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557179412) (lf 8781623039076013375510) (lf 3557179412) (lf 3557179412)) (lf 14966939803) (lf 810742494416699403)) (node (node (lf 86322065875085) (lf 1103473178103300116) (lf 86322065875085) (lf 86322065875085)) (lf 106115691372703) (lf 15906726093) (lf 9060532310))) (node (node (node (lf 1122439) (lf 810733702887145500) (lf 1122439) (lf 1122439)) (node (lf 12416589991) (lf 1103512765488545886) (lf 12416589991) (lf 12416589991)) (lf 13893214411) (lf 3293449)) (node (node (lf 5435957257) (lf 8265096208204882935862) (lf 5435957257) (lf 5435957257)) (node (lf 7449468967) (lf 6272568606372032331796) (lf 7449468967) (lf 7449468967)) (lf 1745107) (lf 3342673)) (node (node (lf 84023517546408279781031942) (lf 116556286525524) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107859607) (lf 1071957877390688292) (lf 101717107859607) (lf 101717107859607)) (lf 53332622901328) (lf 837768496066019380)) (node (node (lf 14966579355) (lf 1103472078994309146) (lf 14966579355) (lf 14966579355)) (lf 17248559295) (lf 16040706222) (lf 9060679782)))) (node (node (node (node (lf 548875) (lf 774702706307989528) (lf 548875) (lf 548875)) (node (lf 864778000343957648) (lf 1103490771497566246) (lf 864778000343957648) (lf 864778000343957648)) (lf 55530505150531) (lf 1859763)) (node (node (lf 1155085) (lf 864785694508711980) (lf 1155085) (lf 1155085)) (node (lf 90068884532267569981440010) (lf 5534689831825006821388) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 114912724082829) (lf 3277079)) (node (node (lf 14161207443) (lf 102262635151418) (lf 14161207443) (lf 14161207443)) (node (lf 11216124835161333661712) (lf 891813891221798932) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 52232775720983) (lf 810731504870522904)) (node (node (lf 14563877015) (lf 1103458883646619656) (lf 14563877015) (lf 14563877015)) (node (lf 1531963) (lf 8781505956480817807402) (lf 1531963) (lf 1531963)) (lf 6778798148) (lf 100064618807350))) (node (node (node (lf 1335443) (lf 7822257240352062128152) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 1103500667773452336) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12027736550504854511622) (lf 2023606)) (node (node (lf 7527046286980775231620) (lf 918833286875807796) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941055131661) (lf 6272568601973985820684) (lf 26941055131661) (lf 26941055131661)) (lf 6375989323) (lf 3326247)) (node (node (lf 99516071190675) (lf 954875276960628812) (lf 99516071190675) (lf 99516071190675)) (node (lf 12550840499) (lf 8781397859094644441110) (lf 12550840499) (lf 12550840499)) (lf 66526963769369) (lf 810733704162213916)) (node (node (lf 12550643867) (lf 1103464381473275916) (lf 12550643867) (lf 12550643867)) (node (lf 4362592315) (lf 999910180299456586) (lf 4362592315) (lf 4362592315)) (lf 131407546245347) (lf 112159515148364))) (node (node (node (lf 10000375941) (lf 83569729519640) (lf 10000375941) (lf 10000375941)) (node (lf 56628540203047) (lf 1103512763341062206) (lf 56628540203047) (lf 56628540203047)) (lf 1777861) (lf 3162371)) (node (node (lf 1302663) (lf 98964100481076) (lf 1302663) (lf 1302663)) (node (lf 1062946280693907596) (lf 855785093665898508) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 62128917192781) (lf 3211591)) (node (node (lf 7822122132367603810436) (lf 116556286312532) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101716973625493) (lf 6272640667264605274138) (lf 101716973625493) (lf 101716973625493)) (lf 14094516378) (lf 918828887084204043)) (node (node (lf 2080595991) (lf 1103486372243030036) (lf 2080595991) (lf 2080595991)) (lf 864796144299327662) (lf 1957999) (lf 123152013983755))) (node (node (node (lf 9739988966106397196292) (lf 918820093944234012) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1368201) (lf 828743704423596040) (lf 1368201) (lf 1368201)) (lf 15772262603) (lf 3244301)) (node (node (lf 11879456909) (lf 1053942375477067830) (lf 11879456909) (lf 11879456909)) (node (lf 12819243183) (lf 828747003763834900) (lf 12819243183) (lf 12819243183)) (lf 1728659) (lf 3342681)) (node (node (lf 711652314142883974) (lf 123153356161110) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 7010591510958326464662) (lf 828755801064947750) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15101321433) (lf 954862082686615563)) (node (node (lf 10671595673) (lf 1103503964831989786) (lf 10671595673) (lf 10671595673)) (lf 1153027620231119024) (lf 7584202800) (lf 128651921129578)))) (node (node (node (node (lf 77978150488493595035746308) (lf 810731502521712664) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1008911880251703440) (lf 1103512761730449446) (lf 1008911880251703440) (lf 1008911880251703440)) (lf 11953940565910645915652) (lf 2007221)) (node (node (lf 81000834017446539126980612) (lf 954857687056285740) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129204227498147) (lf 6272559594774731063308) (lf 129204227498147) (lf 129204227498147)) (lf 130305886822541) (lf 3195163)) (node (node (lf 1220629) (lf 1053944575440011322) (lf 1220629) (lf 1220629)) (node (lf 12953460909) (lf 999900282278887444) (lf 12953460909) (lf 12953460909)) (lf 4353854988144777773078) (lf 954846692946640920)) (node (node (lf 10268876937) (lf 1103473177297993736) (lf 10268876937) (lf 10268876937)) (node (lf 34088820293658) (lf 1071957878195994672) (lf 34088820293658) (lf 34088820293658)) (lf 56631493189671) (lf 102263642062906))) (node (node (node (lf 872488965) (lf 7822284261949826400280) (lf 872488965) (lf 872488965)) (node (lf 55528894341157) (lf 134703329247300) (lf 55528894341157) (lf 55528894341157)) (lf 14564253893) (lf 991320)) (node (node (lf 385031) (lf 954862083760619572) (lf 385031) (lf 385031)) (node (lf 26391299309580) (lf 6051225687487578062860) (lf 26391299309580) (lf 26391299309580)) (lf 7449862223) (lf 3309867)) (node (node (lf 117110136283283) (lf 112158239801420) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282388643) (lf 7674638250666331865110) (lf 12282388643) (lf 12282388643)) (lf 12691900407449987481624) (lf 954848888546885643)) (node (node (lf 1286173) (lf 1103478675124649996) (lf 1286173) (lf 1286173)) (node (lf 34638576148527) (lf 1071975470918910040) (lf 34638576148527) (lf 34638576148527)) (lf 130307900137643) (lf 1008922871206674443))) (node (node (node (lf 13221666949) (lf 83570937593880) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 1103492972668338246) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14564335753) (lf 3260675)) (node (node (lf 1695903) (lf 837769594302578742) (lf 1695903) (lf 1695903)) (node (lf 3288719403) (lf 972878683977744396) (lf 3288719403) (lf 3288719403)) (lf 14027448525) (lf 3342663)) (node (node (lf 7822230220957885309060) (lf 1008922872817385556) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1098979476296204436) (lf 972878684917268506) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 6510338079) (lf 94564711235595)) (node (node (lf 6375596055) (lf 1103473178237517846) (lf 6375596055) (lf 6375596055)) (lf 860289795624386718) (lf 7584211047) (lf 123153356161035))) (node (node (node (lf 1188963496839159814) (lf 954848890963263516) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1515685) (lf 8781325793804024987656) (lf 1515685) (lf 1515685)) (lf 15772246211) (lf 3244303)) (node (node (lf 1712273) (lf 100063612010550) (lf 1712273) (lf 1712273)) (node (lf 16040452267) (lf 828752501322055700) (lf 16040452267) (lf 16040452267)) (lf 48384216547396) (lf 3277151)) (node (node (lf 1253401) (lf 8053981270) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651826838) (lf 891813892429758502) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 17248821465) (lf 98962757812235)) (node (node (lf 15100797081) (lf 134702523777060) (lf 15100797081) (lf 15100797081)) (lf 6644359235) (lf 811091) (lf 8053981195)))) (node (node (node (node (lf 1335429) (lf 6863008534118911098904) (lf 1335429) (lf 1335429)) (node (lf 2885984291) (lf 1103490771766001706) (lf 2885984291) (lf 2885984291)) (lf 14295867589) (lf 8121147479)) (node (node (lf 112711552868493) (lf 94566053888044) (lf 112711552868493) (lf 112711552868493)) (node (lf 129205167022243) (lf 7231790286609372577804) (lf 129205167022243) (lf 129205167022243)) (lf 1062962225558880396) (lf 3195173)) (node (node (lf 29139004497941) (lf 954868682172563520) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466419) (lf 6272586621870053474326) (lf 1466419) (lf 1466419)) (lf 66526426882133) (lf 83571944226840)) (node (node (lf 7969822186296669536392) (lf 1103486371437723656) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 102816351084699) (lf 972881985465417790) (lf 102816351084699) (lf 102816351084699)) (lf 531485236082262086) (lf 105559827677195))) (node (node (node (lf 1409392645) (lf 954846689658306584) (lf 1409392645) (lf 1409392645)) (node (lf 12148056227) (lf 134704671424600) (lf 12148056227) (lf 12148056227)) (lf 1712327) (lf 17181868268)) (node (node (lf 1187979) (lf 1008905279020646452) (lf 1187979) (lf 1187979)) (node (lf 97318390292621) (lf 7010501415318493364236) (lf 97318390292621) (lf 97318390292621)) (lf 16040730831) (lf 3309873)) (node (node (lf 99516071190661) (lf 112158239932492) (lf 99516071190661) (lf 99516071190661)) (node (lf 6863008549520194945170) (lf 891813891356016662) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 15101272217) (lf 1053928081825431563)) (node (node (lf 15944663597068) (lf 1103503963892465676) (lf 15944663597068) (lf 15944663597068)) (lf 106115691405495) (lf 1071986469458690218) (lf 116556286296075))) (node (node (node (lf 73735) (lf 774704905868115996) (lf 73735) (lf 73735)) (node (lf 819750800901554310) (lf 1103503968053215306) (lf 819750800901554310) (lf 819750800901554310)) (lf 1663051) (lf 3178761)) (node (node (lf 1140957193) (lf 864791192066850870) (lf 1140957193) (lf 1140957193)) (node (lf 3154468903) (lf 8781623033578455236620) (lf 3154468903) (lf 3154468903)) (lf 15101206673) (lf 3342667)) (node (node (lf 47832447049751) (lf 116555749572692) (lf 47832447049751) (lf 47832447049751)) (node (lf 531454995955236886) (lf 7010528450110397169700) (lf 531454995955236886) (lf 531454995955236886)) (lf 15101321375) (lf 94567060668460)) (node (node (lf 1564831) (lf 1103496267982045206) (lf 1564831) (lf 1564831)) (lf 532528) (lf 16040935630) (lf 8053882887))) (node (node (node (lf 106507) (lf 85769960849436) (lf 106507) (lf 106507)) (node (lf 1450121) (lf 972878683709308936) (lf 1450121) (lf 1450121)) (lf 44535388921869) (lf 3178773)) (node (node (lf 1812111379) (lf 7822284280641524072506) (lf 1812111379) (lf 1812111379)) (node (lf 8781505959783715651750) (lf 828753600833699860) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119311307530389) (lf 3285391)) (node (node (lf 48929945329673) (lf 123153356292192) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953526455) (lf 999900283486847014) (lf 12953526455) (lf 12953526455)) (lf 6913040483) (lf 98965107179572)) (node (node (lf 15100780697) (lf 1103492970386636836) (lf 15100780697) (lf 15100780697)) (lf 15235326147) (lf 2023669) (lf 702645111598841880))))) (node (node (node (node (node (lf 548869) (lf 774702704563159064) (lf 548869) (lf 548869)) (node (lf 15100747921) (lf 1103475378334548006) (lf 15100747921) (lf 15100747921)) (lf 15235375299) (lf 2023635)) (node (node (lf 1269899) (lf 810742498980167724) (lf 1269899) (lf 1269899)) (node (lf 90067113590792198824411146) (lf 8781541966586139164680) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 42336164282380) (lf 3162391)) (node (node (lf 14161191059) (lf 954865381355978810) (lf 14161191059) (lf 14161191059)) (node (lf 11215908654132681342992) (lf 7010555462912068419604) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1098995421161226388) (lf 702645113813434392)) (node (node (lf 119307280507029) (lf 128650914381926) (lf 119307280507029) (lf 119307280507029)) (node (lf 12416622745) (lf 7010555475006696325162) (lf 12416622745) (lf 12416622745)) (lf 15772442787) (lf 954863185889493046))) (node (node (node (lf 1204363) (lf 819738702581776408) (lf 1204363) (lf 1204363)) (node (lf 11476983971) (lf 1103489672657010736) (lf 11476983971) (lf 11476983971)) (lf 56630687883331) (lf 7986798679)) (node (node (lf 7526974222789667537028) (lf 864790092555223092) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8633913991695749628042) (lf 8191020978444014092300) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 6376005711) (lf 3227943)) (node (node (lf 83417800140907063963435012) (lf 105561170165824) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959873587) (lf 828753600967917590) (lf 3959873587) (lf 3959873587)) (lf 66526963769429) (lf 83571944390680)) (node (node (lf 10671595675) (lf 1103500665089097736) (lf 10671595675) (lf 10671595675)) (node (lf 1564735) (lf 999906881764573252) (lf 1564735) (lf 1564735)) (lf 60480320978986) (lf 1053954470104891403))) (node (node (node (lf 9463472261) (lf 954846691940007960) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499013) (lf 1103496270666399806) (lf 99517413499013) (lf 99517413499013)) (lf 14564335813) (lf 7382745150)) (node (node (lf 1302667) (lf 98964100382772) (lf 1302667) (lf 1302667)) (node (lf 130303739076749) (lf 7010528436916257636364) (lf 130303739076749) (lf 130303739076749)) (lf 16040714439) (lf 3227973)) (node (node (lf 117110136348821) (lf 116555078352980) (lf 117110136348821) (lf 117110136348821)) (node (lf 29140413874196) (lf 6272631660065350516762) (lf 29140413874196) (lf 29140413874196)) (lf 14899888330) (lf 810742500255236140)) (node (node (lf 10537312397) (lf 1103475377126588436) (lf 10537312397) (lf 10537312397)) (lf 105015911309487) (lf 15906726061) (lf 128649974693899))) (node (node (node (lf 1237127) (lf 819740902141902876) (lf 1237127) (lf 1237127)) (node (lf 1450151) (lf 5460866824533992112136) (lf 1450151) (lf 1450151)) (lf 129206509478091) (lf 3326217)) (node (node (lf 5436219409) (lf 954863183406465078) (lf 5436219409) (lf 5436219409)) (node (lf 7449600047) (lf 828744804740546580) (lf 7449600047) (lf 7449600047)) (lf 14295916739) (lf 3178841)) (node (node (lf 100615582834835) (lf 123152013983830) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015642841239) (lf 8781505953182282924068) (lf 105015642841239) (lf 105015642841239)) (lf 6510329944) (lf 918833285130780683)) (node (node (lf 12819095703) (lf 1103473178505953306) (lf 12819095703) (lf 12819095703)) (lf 12953526449) (lf 131407344681134) (lf 8053899275)))) (node (node (node (node (lf 286739) (lf 774702706844860440) (lf 286739) (lf 286739)) (node (lf 1008893188419813520) (lf 1103496269055787046) (lf 1008893188419813520) (lf 1008893188419813520)) (lf 55531042086981) (lf 1728691)) (node (node (lf 42334217805837) (lf 918828890037256236) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816082665643) (lf 5682263784414951669772) (lf 102816082665643) (lf 102816082665643)) (lf 112713566560397) (lf 3293463)) (node (node (lf 12013756563) (lf 1008908579166224442) (lf 12013756563) (lf 12013756563)) (node (lf 11879702701) (lf 909828289731313684) (lf 11879702701) (lf 11879702701)) (lf 48934106488855) (lf 810731505138958360)) (node (node (lf 101715094462601) (lf 1103463281693196296) (lf 101715094462601) (lf 101715094462601)) (node (lf 34638576050203) (lf 855785096081817648) (lf 34638576050203) (lf 34638576050203)) (lf 6778798116) (lf 100064887242806))) (node (node (node (lf 1597587) (lf 837753099346460696) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 1103503966308384816) (lf 1351717) (lf 1351717)) (lf 98531217821735768159698950) (lf 8121139288)) (node (node (lf 253969) (lf 918833288083767348) (lf 253969) (lf 253969)) (node (lf 24741897609229) (lf 6493929530858903093260) (lf 24741897609229) (lf 24741897609229)) (lf 7449731147) (lf 3162411)) (node (node (lf 117108257235091) (lf 8265096220299510841420) (lf 117108257235091) (lf 117108257235091)) (node (lf 12148170915) (lf 6494019608349008805910) (lf 12148170915) (lf 12148170915)) (lf 12691792317210438565912) (lf 819740903416971292)) (node (node (lf 12550660251) (lf 1103472078054785036) (lf 12550660251) (lf 12550660251)) (node (lf 4362592311) (lf 972891881070067792) (lf 4362592311) (lf 4362592311)) (lf 131407546245323) (lf 116557292945492))) (node (node (node (lf 11074117765) (lf 83570400608280) (lf 11074117765) (lf 11074117765)) (node (lf 10846928735012479320070) (lf 1103490773510832196) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 14564237449) (lf 3187075)) (node (node (lf 1433735) (lf 7822257256844736544822) (lf 1433735) (lf 1433735)) (node (lf 1062944631225090188) (lf 882806691430170636) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 12396644407632502292496) (lf 3227975)) (node (node (lf 7822230220957885309074) (lf 1008922871475208276) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1098979476296319140) (lf 828753601236353050) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 122059885199514) (lf 954857684640038923)) (node (node (lf 4228112411) (lf 1103496267847827476) (lf 4228112411) (lf 4228112411)) (lf 864796144299327646) (lf 62129856929895) (lf 1053965465221333003))) (node (node (node (lf 9739988966106397196292) (lf 954848889621086236) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416589989) (lf 6124994647185017716744) (lf 12416589989) (lf 12416589989)) (lf 13893198019) (lf 3326221)) (node (node (lf 14026940557) (lf 100063611895862) (lf 14026940557) (lf 14026940557)) (node (lf 16040468655) (lf 6125057704176870785044) (lf 16040468655) (lf 16040468655)) (lf 1744981) (lf 3162463)) (node (node (lf 819738705199775878) (lf 8053882966) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9076653869361651925158) (lf 828759099599880230) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15101321425) (lf 954862086377865268)) (node (node (lf 12953313437) (lf 1103473179177041956) (lf 12953313437) (lf 12953313437)) (lf 4765294659) (lf 974947) (lf 128650914381835)))) (node (node (node (node (lf 1106053) (lf 810731502655930392) (lf 1106053) (lf 1106053)) (node (lf 1008911880117485712) (lf 1103478677137915946) (lf 1008911880117485712) (lf 1008911880117485712)) (lf 13758931139) (lf 2023543)) (node (node (lf 95117487743109) (lf 94566053756972) (lf 95117487743109) (lf 95117487743109)) (node (lf 129205167038635) (lf 6493920523659648335884) (lf 129205167038635) (lf 129205167038635)) (lf 1062963875027697860) (lf 3244315)) (node (node (lf 29138736029715) (lf 102262635364410) (lf 29138736029715) (lf 29138736029715)) (node (lf 106114751766673) (lf 1071957876316946452) (lf 106114751766673) (lf 106114751766673)) (lf 4353827965996922093590) (lf 954846689523597323)) (node (node (lf 12416393365) (lf 1103475376321282056) (lf 12416393365) (lf 12416393365)) (node (lf 32438948806682) (lf 8781505959779352690736) (lf 32438948806682) (lf 32438948806682)) (lf 65428391780423) (lf 102262634921995))) (node (node (node (lf 1409359877) (lf 864774697110732824) (lf 1409359877) (lf 1409359877)) (node (lf 10773132750418740527108) (lf 134703463465030) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1630405) (lf 2105589)) (node (node (lf 385055) (lf 954862083894837300) (lf 385055) (lf 385055)) (node (lf 24741830492172) (lf 6272586616372495335436) (lf 24741830492172) (lf 24741830492172)) (lf 14027448523) (lf 3178801)) (node (node (lf 86321931657349) (lf 1008918474770874444) (lf 86321931657349) (lf 86321931657349)) (node (lf 12282388627) (lf 8781442895090918227990) (lf 12282388627) (lf 12282388627)) (lf 15101272277) (lf 954848892238331932)) (node (node (lf 15944730714125) (lf 134702523580428) (lf 15944730714125) (lf 15944730714125)) (lf 4228341815) (lf 131407411962027) (lf 1008922874092453972))) (node (node (node (lf 13221798021) (lf 83570937610264) (lf 13221798021) (lf 13221798021)) (node (lf 11745419427) (lf 1103500669249847366) (lf 11745419427) (lf 11745419427)) (lf 1712265) (lf 3293443)) (node (node (lf 1695919) (lf 7822284278442500816950) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 999900281742016524) (lf 3288719399) (lf 3288719399)) (lf 15101206735) (lf 3162443)) (node (node (lf 30238650343447) (lf 116555749556308) (lf 30238650343447) (lf 30238650343447)) (node (lf 1499191) (lf 6272640672762163413028) (lf 1499191) (lf 1499191)) (lf 6376054815) (lf 94567328956460)) (node (node (lf 6375858207) (lf 1103475377260806166) (lf 6375858207) (lf 6375858207)) (lf 1581121) (lf 62129856897071) (lf 123154631426144))) (node (node (node (lf 1122437) (lf 85768752775196) (lf 1122437) (lf 1122437)) (node (lf 1351817) (lf 828753600028393480) (lf 1351817) (lf 1351817)) (lf 8634004080183119200394) (lf 3260687)) (node (node (lf 14027202705) (lf 100063612026934) (lf 14027202705) (lf 14027202705)) (node (lf 12819226791) (lf 7305649324896429572116) (lf 12819226791) (lf 12819226791)) (lf 48384216547348) (lf 3318163)) (node (node (lf 13745439023113) (lf 123153356193888) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719541) (lf 909828290939273254) (lf 106115288719541) (lf 106115288719541)) (lf 17248821457) (lf 1053941275965161483)) (node (node (lf 15101075615) (lf 1103486373316771876) (lf 15101075615) (lf 15101075615)) (lf 13356277955) (lf 811059) (lf 9329115248)))) (node (node (node (node (lf 1597573) (lf 7084369463003828371480) (lf 1597573) (lf 1597573)) (node (lf 2886000675) (lf 1103503965905731626) (lf 2886000675) (lf 2886000675)) (lf 14295801989) (lf 8121147447)) (node (node (lf 95118293049477) (lf 1053936878858616876) (lf 95118293049477) (lf 95118293049477)) (node (lf 6862972516324592599178) (lf 7305577262904345001996) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1062963875027648652) (lf 3227941)) (node (node (lf 46731190542357) (lf 105561170034752) (lf 46731190542357) (lf 46731190542357)) (node (lf 3691421747) (lf 6272631657866327261206) (lf 3691421747) (lf 3691421747)) (lf 48934106603545) (lf 1053925884748972056)) (node (node (lf 1269787) (lf 1103489669972656136) (lf 1269787) (lf 1269787)) (node (lf 104466155454634) (lf 1071961177267748926) (lf 104466155454634) (lf 104466155454634)) (lf 531485236082262054) (lf 1053947873035026443))) (node (node (node (lf 2483134469) (lf 8265096191712208519192) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499043) (lf 134705074077790) (lf 99517413499043) (lf 99517413499043)) (lf 14027382921) (lf 7449862207)) (node (node (lf 1187975) (lf 98962892308532) (lf 1187975) (lf 1187975)) (node (lf 95119232770189) (lf 6272640659568023879692) (lf 95119232770189) (lf 95119232770189)) (lf 13893198023) (lf 3244351)) (node (node (lf 117108257235077) (lf 1053954471044661324) (lf 117108257235077) (lf 117108257235077)) (node (lf 1482805) (lf 972878684648833046) (lf 1482805) (lf 1482805)) (lf 123159866671256) (lf 85770967646236)) (node (node (lf 1946320908) (lf 1103512759985618956) (lf 1946320908) (lf 1946320908)) (lf 106115691405487) (lf 1071986469458493610) (lf 116557561659476))) (node (node (node (lf 188423) (lf 810733701544968220) (lf 188423) (lf 188423)) (node (lf 11879637157) (lf 1103500669920936016) (lf 11879637157) (lf 11879637157)) (lf 12175202411205714526218) (lf 3211529)) (node (node (lf 3288473613) (lf 918834386387435574) (lf 3288473613) (lf 3288473613)) (node (lf 4228243499) (lf 5682272796012252938260) (lf 4228243499) (lf 4228243499)) (lf 1008921229322190992) (lf 3178833)) (node (node (lf 84022336846697872777953286) (lf 116556286443604) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015777091763) (lf 7010555471708161441828) (lf 105015777091763) (lf 105015777091763)) (lf 123160269275294) (lf 94566053412875)) (node (node (lf 1826975) (lf 1103500666028621846) (lf 1826975) (lf 1826975)) (lf 106115691389105) (lf 16040935598) (lf 9060679780))) (node (node (node (lf 221195) (lf 85769960865820) (lf 221195) (lf 221195)) (node (lf 1515657) (lf 1071957875511640072) (lf 1515657) (lf 1515657)) (lf 42336231399437) (lf 3195157)) (node (node (lf 1812127763) (lf 864793389747929146) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 6494019607249497178132) (lf 1450033) (lf 1450033)) (lf 119311307415701) (lf 3252619)) (node (node (lf 48380189523988) (lf 7517028452) (lf 48380189523988) (lf 48380189523988)) (node (lf 106115288719513) (lf 1071957877524906022) (lf 106115288719513) (lf 106115288719513)) (lf 7181475939) (lf 98964099989515)) (node (node (lf 12953297041) (lf 1103496268921569316) (lf 12953297041) (lf 12953297041)) (lf 13624729795) (lf 2007267) (lf 702645112269930520))))))
set_option maxRecDepth 524288 in
private def p25470 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x952129c06104a5059602f816482c3017c0b0416380be058a0afc05f02bd117e041845e812701f40494483899a120a146c0810519118e04184628517020414546538dfe194a374c6ff0dd11a7e37f869e8d031bfc34046f78e023232326c7010c991bd638086fa8daf1c0436b46c18d821be2376c6c10dd91b9636086e48d931b0436446a18dee1a82375c6fd0de91b1637e86ea8ca31c0c328469d8e061b1232bc7030d39005632b80148cab195400a46538ca60052328c651002919363268014994f01846534c3b81fe017c61d4bf781122fda5fcc08917f102b604280ac8153021405443538c2a0d4a23bc08b08ed0976034825c854f0224153429f81120a7a150c08905410a8e04482a2978b02245e242a581120a92281c6130a0505ae033816a82e7019c0b940a7810a029a052c085014902ae04280aa82db019c0b645098c261422282c6130a09140630985008a0f184c28343518c2a0d421aac61506a90d3e30a834e8367021c0d94be18c2a2f825dbc069176d1abe357828899b3019c0ed818b02d51aa60ed806703061aa266bc58500653356080816f80ce05ba669c493179933461c18248999f076c0b8c06702e1332e1078ccb0419333603381db031205aa626c5c905951ac662686b0999719245e04cc983be15b4107443380d610ca663c56d198b077c2af4c2197ce157a35fc0c50abd1a9e2e382cc87770b8c03081cf0776308435386ff0d7d1b7636086dc8d271c043494cc380fa037c158803f012133060178422997f0c842fd4cbd83b6036265dc031084519de0b3811284a3018412840bb8cee02ea65cc0f7196f12ec06c4cb586260362341c6fd0d0532ce2f484d0996303cc06c4caf8d961972656c6950d992fae02e8bea99570e041b745df81ae177a654c5830b4d32461f98c909883310405d4ca785ba3082652c6cd0db31c0c36c4c4781120ba406c4c3181e6083a367c0bb188e058233ac2fb0bc519c605d86710cea1c0437f865d0d9e30c42144ca386d20f52650c06905d6036264ec1cf00fe327264fc3590005327607f8c9b86b2319a64cc0350129325e33086b297d70c2c5f58c20992b1b7c2684c29985202ea649c0eb01b119ee33d80ba991702ec3388701191532462d18462991f19843714c8d8ce202ea645c65d00e1144628885fa9847308c1284c31800e01c2036c05d00d90eee1c783ba8d57198435d407580ba01d2036c03900d9000e02e80030dee1aac127800f000a30c2001c05d0cca1a3c0014c419882094a644c68b0d2d30d600a80bb186a194235ac6f70d69321e03381e902d91b1e37f86c6990b088416646d58d821b52339c673017530de1c780bb186e0682641c05d01ba02440378c818cc219b2143c081050d31fe37286c10cdd19e633c80ba97d30c841a246af8d5e2fa41834c7d86420e5a63dc37d07d931e631185530c8931de0f183d498eb07741e84c1b81d6306a33fc67f0e06197a639c321072931c625e80d88d4703a43514c6f86420d0a636c7010d5d31ae10f859904a931a637f86a68cc31bfc3304c6780be02ec623816498cb03d42b9821498c703541ea4c61977e24a2335c7030cd5317e3528c458e061ac2620cc450d4d1a8e04280470149196e02380490391196636a80bb0cb619ea327c6a30d56193c32c865d0da6310262ec67501753106620807098b71bfc3674c5983ce315e033836302e1315635586f70da5314e1f98513085d314606c802702d9000e036800302bd313e04883070cd6313638186b89897022c624c4b701b1310e62180ba8d171bfc3454c478d16311637f8674988719dc5f1815e8d7b196435e4c41800e10aa60dc085038e306a343c7010d0d30fe0368c1d8176307432e46998dfa1a6261ec1dd07a930b661686a2987707340af4c398e021a8a34ac7030d291b2e38086ca986f1a5461ac7030ce530ce1f183d0985330a433c46a9820205aa346c68d0dfa1aa2618c15f00da30be3438c2d8e021972615c7030cfd30a61278c278cb21aaa612c57f0b49308e35580bb0cb219e2610c21f049d307e18380bb0d6e30763808670983701340524c198a3218ba60bc6210c85305630d8630982713142bc43cf8c32190a1e6c3cf01a60f32608c613083a1402607c61b0c5d303630c86449813185460446338a4218ca605c4e309ed30261958350980f18843224c058c461912601c38717fd3006312864497ff184c196814106a10d6e0ad835a97fb0e841d1833905412fee016802f0b112fe6179829e97ef0bc41504bf58822005436187010c992fce236849697e3138c27a4223844608841d24bef87420e94044822105e60a825f6c61507060d3a5f5c6a317d31c0435b4be7818a03541074001800e000c00084a50a1e10a40b08be58da22f8e37e868c97c30cb41a74bdf819603440194225844608943084bdd81e2076c0c4820c97b7132406c4bd981e2076c0c4820e8ddf1c043774bd78306085e080814c8423085c060821097ab034c1094bd381e60c6a5e8c4cf0d961c0436f4bcf85de17925e6c5770c792f2e106820f1793192431e4bc78c3e14b43194bc5844e0a7a5e1c6011783172431e44d789ae137406c4bbf8c3218c24b5c61d0a4a18ca4a9cbbf12a614744b54bbf8a42149c4a54bbd89ce13a40194bbb8be60d0a5dcc32707520e4a5dbc22705e20972159c3030565) (q (ReplayFast.packedGroup 6 0x1ce41c78acb04922af21cbc38307120aa41c28c2f003200a41f383e1072e1c2439680270032052c042838f0e5e2a6c1568b068e130f841f380270032052c1548085011200a438487630e22047454a8aff056233445784709804e00640a580850112021c3848ac30e5e2a5415887188e5f1cdc38747198e322c0c578835904c22bea384cab7163a2d445a9835905622d341308b46872f1cbc1938709072e1ce6154801900521cb655c824915691c2638487390a4a056c39d838f0e591cee05e808b0112021c5998cc90a951cb639682a9010a0064044802904921cec11a8abd16b92b0e0428089158606dc57f4acb855e0aac5654ab9810a021c15782ab15712af655e82ad16bd2ba62938d8095cb2d7458f835916ad2b7e04280870edf04540e447378116021c708471995be0f84574470f8e6e1dbc38781250e311dbe08f811d0edd1cde384872d02461cda56fcae5071e2b7a1adc62b06b51456271851f09ed0e163cc8e150e861e3c193808b010e152c2a687cb0aa2138427287bf0a2a1ca41c287811c2f04941a245158c56056c28f85149c2b1e3c1938085010e0e0c3c081c9169304541a24ab5810a02240438ab5168e0ab45a44e13845e31ba708c4e50a99383e2bf858e9c1b185431e4e0b806a01bc64086f89c130ea41ed4c2f804e031c0b9415f985e057a703c051015138162ec8c169c070a141c94e01845208ac3084dff89560fcc2178ca508c537f6030821b0c9912b604184ad0ded37ee17181d718b937e610d82369bef091c6fac3851be704f41aa4df181da0af40544def81e637b60ee80d89bd703cc6f4c1df01b1379e110829e9bcb0c0c1ec4de3954a05ec5464de181ea03ac5514ddf806a11f40494ddd80a605420d0c1cd01fe06826edcc81012133ee0218cfa9bb3022417980d89baf038c0374dd589e614ba33fc4f300de19fc0944dd38ca2197a367c05f0d9d374610e82af050d1ac616a83070d620a1a6e7c2d5043a0aac1444dcd8bd20c2a6e5c1e1021205ca6e4c1e307360bcc1e54489811e12226e3c5a71b8b0e9c141839e9b870b1407680a8971b0a142e88b8c9b830ef4199839e9b7f138c28d84f69b7b15f42fd4dbb8afa163a6dcc13906a136de120834e9b6b05041c2835082ab040c0d9414f82aa006c0a74db38ba2190a6d8c41d0a111f9e5df87e69b5f13946084dad85e60f4a6d5c4e50a0136a607784de9b4f138c27c4da580fa02046d1c235056d368627285029b3f0cb41d24d9d89ca141a6cdc07d010235e26ccc32d06a5365e0d681c89b2b149c3174c198c3230626c9c6490af1364614b83a49b1f147427b4d8d8ba216a26c5c46d0a8d36260d685489b0f0c741a24d858c3218ba6c1c69d0dc1360627b85f10c5d35fe27285469afb08040f880d89af7051c1a94d7986060ad26bbc125037935d628e862e9ae70a5c2de4d718c3a18ba6b7c6130c7935b614b839e9ad708841504d69810601f46b04d67810602042d54d658c2e18ba6b1c31507d9358626684849abf01fc03e81ba8b5715fc2d54c7785e60e6c63b4d5d80c21b4c62d8c2718ba002c1284d5b810612bc37b4c93810a324a6acc051014d355e33586cc9aab10ac6a9ccaf00e132de0ef80f5196d2f9602f85130dfa2f940b24d51808e029a6a7c109199935360e9835902bd352e08181d9038206ca088c1b30222151a6a4c65d00e130a603f806105c6073c6144d479a462f726a2c1e702d9350e01c807099af161c66b4d418976157a69fc02f086534f61f38c1b038e013416282c31a2a184c69c4d3b85da0c6a61bc4030802184216fc08105be30da69cc3eb0c7934960e38d2489270b142494d3786560d3a69ac06703ce0362699c56f042934c601a84811a5f01bc696cc81012534ae0c5820c9a5317142e04d2787be0f2a692c1830419348e18a86a2997b019c65e4d2185c2317268fc38f039e068268ec3d107a60ccc1d24d1b8782036268cc2ed03d632e268bc1eb17b534560a68155020a0d3a689c3ef085134462648cf886cf0dac1b386109a1f13142194bdb85f62f6a686c6930345342e24080929a13062c0b84d0782c22f8c32a4d0586420e4a163c2c70c79340e19383949a03144c0b24c958dee325267fc02d049133f6098823d006533ee279812899f30bec2f24cf782c2322664481a299eb0fdc219428d843e30e4636824f051a0d5c679c38d07950896112824899e301c46168ca699df19840384c9181c63242676c615071533ae1eb821499d30fbc2154cd3814e334c1094493892602a2673c5c7059533962e2863c99c700b40b64ce1874e0f6a66fc38d07ae0f2a66ec66100e91abe04082ab043a1aba66dc0f5041d325e64b807087fb0ff41fd8610993b013c1638495015132660e886f6992317a425484d0991b0bec1e94c83863e0d0a635c2d7189f037c01f82b1189d0dd6080816c86db0db4304837498ab315421546af85aa1aba627c07d189d308e0308c22988301846204beb85ae2faa327c0630c9d314e07284ce8e07020c648470185c6327237fc06318d51bf62568c528df701f464146f980fa3262038c05d00e101ce02e807280df017403741a180fe0682127c061049d025603e80948513020414441a380fe068a0d2c07f034910ae031842a812301f4048446181061182214c063085110be031842e885b018c216425580c2) (ReplayFast.packedGroup 6 0xdea243c2f117891216390876d01510ad624384850fb60ad42e3875b046a1dd23bbc04f04911dd603e8081056e1d6a3b9c477006210146c482a48edb007400f87558542035c23b464f8b32193a3a9c1ad0a951d2e0d6873d8a92183c1d2473580fe020463e472181860314150803108ed121e24287eb090a121a38bc4c905ea0362243cd670fb5121615a84870b5201fc390848500fa35a43a9820303761cf2243c2b50e4216a42428d690ea6080c15a84850e4201f404184870b5235a43a9874b0412171c23c814f041602ac3b9870d081e1cd408e87168e9f08d4565474b810601f42428487081616a46b487e70ea51c862d48485010601f43a585c70eda35a424387530816103c3908dab0f711d2e3a585a9090a020c03e8d9b0eaa35a424387530816103c3f3874e8e9716a43cf85c700fa02043a58da30f391c862d485370e421ee23b9c08300fa020454a85b515411c8629e87210e8a1f1a3aac7550edb171c3ec475380fa02043e785c70ea6368c3e647678a6e15e23a6c1ad1c81121624287a50b8a1f6c3ec85a9810602046c644859b4a16a42e385c9090916a63a685c50b511d66199836e8e8b048c28a45a99ace1d62242cd670f4d0ad63ba82b50ece17143a242b5810601f424287750ef2020c03e82b50ece13343b984870816103c3f3876c856b0ad43bc85e9010602042e285a90eed2aee31186408fcf14dc6d547459ace1dda15ac7790fce0ad43bb808315750ad603e80810b8e0ad43a24e4b865a0e82724c0ef0155391e26182f50b721782327cb870c9d1dae10f876a927736ec2c7857f12750aee1d282bb17dd39164af840f12791bee01a86fa97b701940748bda9c87086c171824e9aa303a46a84e4189ca152271fc1e502a938f61f8847b08bd38ee1d283d497ef089c5fb4d2583b603ac6924dd78b8a161423585ba8bbf00dc6eb45dd8bbe177271cc297059538de02880a49b07120402080e1094a0fbc6c18d130d9a316c34e86e3082214a42674d8389020104070851f0a4610446c184ce9c6b147c291852512a9196603f80630a16074432c8d128f6738d43d985210f5d38d6293851d0f812bee2cc8afa9c67070c0534e318d4a093a717c3571b9138b61d78788989f075428981608d3f0ac410d82d7189e38b41eb866d0d3e31a46fc824f067e0d5c1c54e2d85620242715c27506a538a618183dc9c4f074c6aa4e258102087c328409585620252360c5590d821a42711c3571881388610d824e8b3b17542ce4e1f8baa38761d78c169c37087c6114e19846a0d2235cc6570d7138560d68b029c232efc3934d758be60d126abc6d90d4935561718c9e99df18d43934cd18c321902660c46d0b75328e2e480a3093d2c7610d8b1c98a30fcc22f4c2f8eba1df411a87de978f08d42c94b8d819a02fc0ba8214970f004c0028d5496d7166453a4b5f8cba1b2c2144b5d9aae024a5abc12309f50936036865d049a1bda542c06b00ca2a2c2cc8a8495c71aac1844a6b80d2019c0328a6b14de05f45714a6b80d201940bd817914d52d4e34e841096a318842ea86408e57095434681648e0f1cac3834b4d80d2019c19583729697189c6de4b47824636fa599c6630da210a4003806e963b0b5c611464f8c9e0942583c60b0c1e08b2581c333074106460f0819102d92bfe10d8afb85ca0942578c4cf116b33bc371486f85ee328a2f3c0c50186179a42fc05f03aa19e240ac4070c211fee0c1816c8ed70b7412a4733821a05ca386c70d0e661fec091886e8e67047409288408e1b205442f811f11691c1e3838715024a1c32395c76b0e56048c399476b823e04743b54ae580ce314256fc08f037d2b6e2bf858c86f70dec6044acb8b1e2b1e2f78630958b07746ec4ac388da127255fc57d0b19119e31c846709352af6198813506a52aee2e785830b492ae62e480a305992ade00d8cc0956b0ebc1ed45398a7236823c5c2ff0bd91e0e5b68b770b462dfa3b2c5e3010a022418a824105911cb612083548bc7178c39687988e8f0c9c1c94743823e14522f1c78b04061e0c3b280cb0192031c04487610e862ad43fb873b07aa178c3a387f0956b1eb404787e30f5a032406380850056006439b87bf08460f5420783b715b51e2e39b87650ec21e0c193878b156a2adc3c887f0956f022c04485c50b8215ec2fd86290fd12ad6045808709c215323c8c327076e380a3c5c0cb017a137c3c5478f85622b123c5c3850eca1f5c3fb87ad0f7e00ac00c84cd0fc6108c2078ba28f0f13342b247838f1e1d9638c87370f0e1e2c3a8c61d1ae91d2655d82af16951cee04580850b8a1cea3a3c3b717191cc6207858c8e5f022c043854a8e1717942e143978b9a190a1c2c385072e1cbc398874907061d1c1c4870b064e1cdc3a8876382460d1239dc4d909351cc618a808501121cc416447398a6e1402398c22f070618c430f8c6f0ec51cbe1c2872d8f061c6630f86308e230c7c3884713863e0d12384c085010e07221cbc385072e1e0c1c483830e261d9418f87090e621c4608e83448e131c4c1018bc70f210e5e6178383072e1c243b18adf17d11c261c183e707c21c2404280890e221c64135872d05622ab41ac8abe8e5b2cbc1ac8b6a8e3302140448b8705622b1a388c38307ce0f8438480890e2209ac57247118552006401482488e130aa404280190052))) (q (q (ReplayFast.packedGroup 6 0x2ef420c850697fb08f412280328b573d4c5f742b7845218640d68bef06a604e4768862e845308a415b860f130636242a88ebd13010ade1148977035a0e841d38e4c845308a444c8f2f118a08d4707897a845308a415b889f0afe06b4751888917fa225c27085531cbd0ade60282291e5e06b475183a1074e16ac46588f9046a0ada2d5c1ad074a0a0c1d083a71c723d1c2d585f308ba3d5271cc1ad07420e9c7544229845230163078bfc845306b41d083a71c7206b41d28ecf003a0e841d38f591e5e30141148f110aa2045463c8935081e19142f884f8980b3cbc7848ef9035a0e841d282831d9e00741158bf7074e2fbc7878e691e820f2478584650ea6154479c85d9180a25c2797cf2f12fa25ec44c8f618ba23d6a797cf2f065a3d82797c1ad1c960e9c1ed8f2e9eb322547ac8f6311761dcc474873d835a3a8a15bc1ad0c4a0c7c15b86450506154439e4f63865a3d647b0c1ad17de2fb27accf591176225440a89629eb306b472583a71eb13d7e63f84ce9dab3b544654f5d85063ce27adce0f0bda0aac79c4f5987b624727abc52b0a3a2122768c52d1a611bae05d86eb0ab11d661998ed10eb13be60168ef89cbf189460085fb074e397a7aac7530aa219127a9c1c106a133fe0298cfe9d23146c7484f5182da098c1b94f4f899a15aa5f5c52902462faa7a6c12306913d2e20585909e93174479c4f47846a0ada7a2cd750c893d0e74a854a845306b4114854a97fb06b46c4854d17fa3c0a7a0c1ad03da36b279fc2351e7b0d0c79dc5f70b1d3ce62bf85a69e1f3c3c7674e7789aa39da79bc5cb0c793cd661b84329e67035410a4f319e061532797cc79123d3cb671583509e5703d410a8f2981aa137a793c3871b713c9661586cc9e4701440e44f218ba239ba78fc3a103ba36b61d28dad07413c762e78ede9e1f00740168f0e9e370e9c6fc4f198baa17b278bc4cd0ad13c5626084769dd713347754f138a563ae2499c51d126524b6290892c9e23072407580a891cf187c30d88e69e1f05447804bfd818e2ff277fc4bb08ca125a010c08700423bfa786cef7073d3c2e012822d05320362784c08700523b3a783c16d06d93c162c185cf0b4d3c0e260855e9e0339ac77a4eff87420e8c0448ef69dfb021c04483a29df702f406382149df306a47674ef786720cec0194ef5839203ac10a4ef389ca1cdc3a681ad0a9a13045fe855e9b8f160c2ec8dc7182d3bc62a98aba9ddf13342f54eed827614ec2844ba7975a2e9c23f8ad6969313842fc8b489dd717442f54ee98baa17aa5fec0d303d62ff2773cbbf12a93b361418ecc96932d242834ee58ba216942f786428edf15ec2c742b7868e0adc046876e9dc7154c2b24ee1874e2c0a76fc3030bd93b7611a8dba9db70ac41a44eb18c4217547584ed98c3a18c276bc04d01493b563b988f89d8f08d47634ed3809a03b40524ed197ee0e7a767c3a507420bcc1504ecd874e0e8a765c60d073d3b1e1a38ec70b213b2608e81b89d8f102c08a85069d8b0ccc1e3839e9d87139402b8ec180a6141a4a4c52112913afe1e9839e9d7b176475dc6210c813ae60918d809d6f103c27c4eb581d60292759c40f17c93ac62a986409d5f1c4c47a4ead9cea253a755c0d304193aa663c88c29cd3026c73481c89d4f08d46e64ea59b4a3a8a45ec51d117902b602780ac902b08d47074773846a320a202c40510291d560cf8548890b160c2ec85a484531d543b6848517ee022c3b981ad01ae03542378bdf0a9207245fe82290c0e05443bc819703f60dcc1e94ea386660ef41d04ea1811e0ada3aac02d005e1d5274fc04f014d3a7617f82ca9d3712dc2bc4e99881e3a5e0928be49d2b11742d54be597ca13e2738ce7112ed3a4e28d85669d23138c27ac40f09e9159e2a985669d1f183c1d04e8d81420b32745c0c501aa084a744c0d507a53a1e0ec81b29d0b0df41b64e838206052a740c1e307a139fe0cf8c7c9cfb00bc00f815087270eb41c94e7b8a3a149c4b34e798a5618ba73bc4db01b139d629089449ce70a0c2d54e718a3625ba737c625075e190a736c1ed01b139ae0ee83a09cd307e40a84e67977e2202732cbbf1229398e0928be892d314744b443cf8baa0f3a6c3cd870741397e18e83a092c3397c4b04e6187920dc272fc5d512b525762e885d912b932560738c949b1f138c6c746338c3a18ca72ec3ad1221396e18a82d09cb32efc4b14e578ba20f3a72acd8d1309394e26c849e9ca32efc4b94e4f824a1c4a726cc7912dd38f609284f69c7331e44b948c198f22302712c5f7068937ee441812512c937e62ea8c169bdf08bc1a44dcd824a0d226d2c19f0371366e2938d849ad331bc48a4d67824a06e2113c22705e20a9a698c5211079342e0ec821298e70eb46394cfd83b203625f5c4f717cb17e41a24bdb8a4e146c4614af181ca2bc25e2c1e902e52cce1228cfc85bf073c16f4659896219622cec6210b3921be0728b328ff7039c6e647eb80c237ea3f3c1d517c91f6e2638d3e8fb3038c5f547cf810a2f6a3e6c5c71c71025601f80948f8f018471247b983a206923d3c0391bf11e960708d0a8f3f0bb46f7470381c234c237fc4ab0e050b8617086fe8dfb018c37e479d894638f23bcc1db0ff51dd60f3886e832304240c8475b83d63232249c0ef09251be606e86f88e430cb41cf437b8272) (ReplayFast.packedGroup 6 0xc1c35c823680db3fd403640e9808e03a23a3c0550a0116061db8746881b17442d342398562004c00386a50cd6195c04a82390b0210342c6500b8206041c2a44d3786f234da638c08905ea31c27b0c97110ae147c4af49018c0e3d8246dc901076e236a327c4b30c9d402606e8070a00f0bd41534c5589660fbc62a50058fc61d8411a8780a00700d4048500181fe05827ffc10502953ff607f81a29ff705d40b64ff99c020a7a7fbc1e3073604427fac6ab060d3fce287852e9fe30fcc255842a9fdf00d40374fed83ca06ca7f5c1e902e11ac610e82ab0d61307e04082d50556307a5cdcb7506b22e6a7f4c6c90cdd3f9e07881db04293bd60ed8ef496c304245b04fe5809205427f1c4bf07fe10ca006c00d0026308a7f0c3f91e293f7e31c82ca9fbb11b42a64e9b8ab63a6c2a34fdb9a361c8462383ec95c7038c57180709977015c65d82489fb3128c2684fd780ae09222f7cf69006604b41a8458f8c5e17bc2c748938c1615242a684071e2920260a38da0900b224c404852710093f5644a88990a52203a449c52d0a56224a7a0c8071e811bc62ac81a30d2a1bc27e9cbbd0a013f461418d049f9f0c543e64fcd88ea151a7e5cbbf10f50dde1bb8c089f930ddc69b4fc781ce129c60f4f9d8afe3e742c74fc580ae3dda6d4c48d1b513f0e14d828f045131260ec808701ea3122659c0e719653f061f880450ca930ce0ee8c32991701746454f8583463e140374fbf83aa14347ba4fbd8962344a7ddc4a50a1e344a7dcc08905e203627dbc4ab07e610a2697c47f1a5d08ae151829f045616ea33fc0370cfd3ed61f2863c9a0307546804fb387de13cc2084fb196f60d645ce4faf8b5e11da7d6c0e300e13eae3f28dbb0fbd1f4e3e98c190fa614647d547d3977e1f047d587c90aa615a428d87bb00d60194265845b083a1f4c3d44fab8f92159c3e04e2d835a3a3a3cdce2d0f353ea6259821b18a93e9e2dc84768fa713343f947c18fa61f027d2c22f1b753e8e306860506e51f4e3e9861d0c621f4a6a4c0391bfa35227d0c44d0a0d3e7e6e980709f3b3ce4117828305953e6e6b982971d9535ce2e38d728f671ecc3dd851b0fa521be252886e8ff70b6c3fd47cf83d61f3a04ac0df01292b0e2e28ac28ef304043bc469f81ba1a7a126c0610499334e0778cd29887017c621428d85ba0a3262ac59918aa2bea7ccc03b00dd3b6e76d83dc9f2f0c5c18880d89f2b0cc41a84c7181ea31c2476c8f91db223b27c9c28f07453e4608f84f69f1f0bbc6f54f8d962629f40bb8b3e98d72e4c5b18ad518d62dea7c5c0850116127268ec08701161532010c0870112031c0648d1d004103a607480a89f13183430283709f0f09641164f858d2a197a787c6191e1d20761d6881c9f0707ac1e84f019dee3c0209dc70902763bea780cbbd1e0200ca7c0c2ab07b12e1604380890749016609b80588f1f2e143c78b5a9eff2e245c982ad15a93dde0458f769efb07ac1d04f47835204c40e441ab83563d1a7bdc55f0a952e3e174829e96c307840b64acd971e2b341588b608f4b01043d24f79865a0d427bbc3f900653dd607d81609a8b0dcc6a2836e9eb319146008f589e1f188c7874f73875a0f6a7b3c4ed03563d9c7b8cf150a993d9e2a3854908ee06ac5ef4f019eca04cc0d48113031a3c027a9cf531ecd3dbe48e83ad12113db61b9810d0c213dae09880329ed30cbc19880329ecf240c1db88dc906f24542ec8912906b20d441b4f65977a00cc09985029ec704e41aa4f618c1e0dba7acc62111ed23f6316861091af23f41db88d69ea70ebc1d688d4820b041408386109c73186471c4f33818a3cca736c1f91cd93d2e1d68df89e8f13b42a44d1b877e346a76ac5c71791301604c8317059916ae2d5834e906f3b5448e4835906a147441a852b106d224672f88910666301248dc525108920d648d852510693bce4b2885b0a3e25d276ac91f0a3e20e2448cbbf1da9201e448851d0a56201a448c8910a4a201276acf471daa3bcc44688a11e422222779ced51de61dcc7b088fa8917122c31e4f47865a08a40f881ad1b593d0e6b587209e83225444b851f101d3cee0d6854c9e5f0ac437d4f2d83e207046d64f0f8c4225c2785c0c301820f4a784c2f705013be644e823511913bce4668f61110d3b5676a889e9da308d44574ecf85da0f4a75ecbfd069d39d645082351199397e1018228980b08a40d68ecf074a0a640f88c049c73188c31288ee8dc31b643704d9b875e3792602cf09045206b47678201004a0364232855b0ea5259e6dd8926929f3d741cf42b78b9e3d6a114cef312ce08a415b89771cf6253a4b3c229056e25dc6b88966856f3bcc6cd82291b0a39ec73a4229980a3bcc72f8e3904520adc0fd8ebc9cbf18d41144e399c720cfc0d68bef07420e947878e5f078e2fdc1c0807b17a60a0271ccef31c713aa60d683a09c730adc76888b31c7222f47544ed19e4e38e415b8ea91d7b3d5c4a18525107d3aa66c28e39856e231415b8229028e0d4c3e98ef91e1238e2460c52117b622c215bcef3056e366c0d683a5050623046c28e698a42149c44848c1846a06b479d8f46856f366c15b81ad074a0a0c1d083a7181a15447a188c09cbf06b478f4e4d86920d0c08a85f71e96141a6cdcef304510ade72682291b360ada726c1471e5938e6122823d17fa)) (q (ReplayFast.packedGroup 6 0xb9455484c31542131c54f83f309922a9c01182dd152a0b5c54b82e3153602e405a80b301f200bc00d8027071a3bdc1cd8a8f0f721a5c34d86dd08c6168415d8a910436194c01c827898af05d43478de318ae2a6285fc1d503a22a34547810921531a3c854816c8e0312a41738c5c8d1f1a3c5518701094e077c55347018d1e2a8c38090bb81ca42f2380c701153e42ec2228a66a17742fc72e8a9305c642ea85fc701153e035485f90c319ea2a72861c03b218542fe3808a9f039610d4814ca9d0076322c04190289aab01bc003842a8e0335543478aa3094a397454988ff03b2077c0ee8a67151e2a9c54d80e50a261c0213cc27914cd390e1ac8e428d1f42f434790bb83ba2a6a347c68f1aab076c546468f8d1e114c85d468f9cba2a4c1ac90bf0d1e309c72e8a9306b2072c6aa8e4301c62a441388a96a18742ec72e8a9300c2072c61f807f151e07840f18c9f1535430607190bca17f076c0ec8a8d18762a3a1b0c361153542f647f8a66a177076c6f150b98c7e2a6a85bc63f154d09a61348a6684cb099454c50b581ca322a0f3c1e702e542ce287819b15491cae25183f108c109a61348a9884ab2a5c007c27b153100260e9805f06b2002462e8c6718d2003c12a40098012002c3954c958bd23252858c16b1519337e16a82ab00da337c1434c298a2630a2857c5b90a99349e6938a9884c32a641308a90a15b1684153427384e62a42855c6d10da62f8c6138161001e0942853d0a7154942a60c58a98a14f064c54c4c2d985a094a852cde121471294850c4a3213f2a7c814cfe315413f661278c2d00e9353e0c68c86964304240b64ae584360b5c07384c909862a9c5508083094a018c57286d318b6309c62e824f03aa07441ab8a8d1a9e2a3a1b4c063152e039c01c80710cba30e41b48a9305ae086c847824f15520d5c26484c3154e2a8425681d503a22c845464369952e039c01c80710cba1b2c2509087155213242618aa71542020c7db85130a162a34552818d20522d841b48a8f1536073c7ec509d81e23784533909b80724262614c17315192b961f984ab1f6e10ac5728aa90b3209b45494ae5a13a30a454681db15c930a6287909a95cb03c40c48b6102e22b94547835705de0bec17a82f908ae2a5c54d8a9515262a8c073821f185142762648aa70a16426e22c8aa4a1330394038427984f22a6284bc2ab06110d961b28a9886c30d8454c4e1b8102386a84ad08f2115424e2cc84b318b631a4215909180262bea847c0e7211b0b94327508b94ce09ce1398a98993f2a346f18c9ea113342454c5087952e0b6c073864f210b2a4c72ec26b153134260e58d089643372c5474aaf95f62a7a47fc27f1531236e1a78c0900a6053246cce5d1249234646888d9076e23fa468c3af075a2342469c8db075e0eb44694aab95560abc1558aae95572aac1568b209fab24744358125114d20164028fd49633421458c847f15454216240847b15413f6616c8c8a916b039445a8fd8a10739144c05081838e41fa705c0dd1c1541fe0268152a08b014430983f920893f6623d8fd898ff03942698c8f00dd21c663f84d090c30044214481f874a078c1cf47fd8ffa21c40918860903b207440f507d9ef603620d9c10f03651f0e0a387088f6f04e438447b18f62147429387c28f631ec429087b6a0f714dc28143858192031c1ea8384a0f3021404486a69ef7032c063808b010e3dea83bc2851e7141d607f82de8ecb367c3b250738bca16fa838c69903490e161c290708e17032c064808b01121c2a838c08501123bf42f183151ac618e416643858112021c1be83a30709367e04480871b3d32b637e8cad0f7141be01784eb1fdb15347f68546a0db0af417683a503c60362835c4650ab6151a192c2970f9a0b3c07680a682370c9408d8344a0d30bec2de5067898633e2832c853099a20ea82dd05b117540863098615119a40844b250638c0618ec0448085170a0b342f150618986151a82dc40f115d40ee07280e31455058e07d8162958f130426485ba90ef17dc1a1484b8d961b9a2c6c877207613cc82d812310a2212c563858ca0bf01cc82eccaf1f6d416e30a88c30c2a41662958812a0af0a5c6e0505586260fb2829c21b20a30b5c128504f84ea266a826ccaf00e5412e2b084dea0931b2c3614bd1894a2f447db50479fc6125a822c48f0845410e2488d5896bb03847db847d16b9410630a88c7024a21f281fc25d050140f60e98f74a077184c81bc94d182a251a43bc61310ee251c309903690ef21dc81c84f30a4e25bc55f8970a0732efc4b6503181ca3e6243bc1fd10ee305430a9030a06f30544a6503588fa2bc2812c02b204940ce2fe860304b632aa818c8c30c2625340928878a05f21ec0928954a05b206c11a8854a05721d409188648e1f045430986150e121c3a814c16b204f00b412e50258c2618ec00c808b0936108a811c52b10954086091885a917f215c09188c890ef184c30a8877117e04944a34fb380863eca80fc50f0a1a296280ec625076e190a74ec3a917720f641418e9c9f3b0bfc7ce501b850a0aca80cc10500653db61b7837303ce3db40b650178a9a38fc2a3501585260e92809c0f1041d3e3e2648f8ea02311b43a94f7d83ca3df2807c0351915403602e900c86470c8c1a2500d80be018c53946b981c60b5410e80390556) (ReplayFast.packedGroup 6 0x7542198a9f0a26004c54780b3005a00342cc8aa9016a02040418a9515420bd4132c5b903620a9a05ac18f151a02cc0ea8a9908662a7c2898013151e043c07c86cf18ce05d41ab835915360f84715838a801b3574006842e802702d40098aa90046009c34782ef1aaa32c40098aa9031e2a340e6807f08662a7c02f80b30942130c264867b15422a9c36a8264816b004c554818f151a073403f8433153e017c0598a9721820b8433d86d5016a130c2648aa1154e09961f98513085102d60c78a8d0d1e067c0098aa904ca09cc1ab8e5d15260d6454d802700460364017801b0bce0f5477b80b507490b860c78a8d1cba2a4c139835915360d5c13280131552067c2198a9f005e006c01180270d1e128425580d91542179c2dc83d51dee38ea139c26508662a7c01180270d1e09cc54b90c100262aa40c78a8d039a01fc2198a9f016603e463385130a1e2a9c55282df8992331a139c4a1094a388a132c01315523974549818f151a073405980f905f60bd454d8a95071e09940d240139cba2a4c0c78a8d039a10cc54f80b30b3212cc0098273152e430434d8359095e2a6a139c01308662a7c72e8a93031e2a340e680f905d20bb454a8a9b071e0d6416f82e0802710cc54f8e5d152616640c78a8d01f2008c013868f0d2e004c06d90bb21821a3406c8aa3152e0d6425d84b715362a645538aa107be33cc656401388662a7c2598e5d152616640c78a8d039a01fc02f80b30cf219ec61386d50d361ac454b827315f6299c0098005085e056c61f46b1831e2a3472e8a93153210cc54f84b3039a02cc03f805f0cf2309c2cc826f15fe2a4234dc433153e12cc0c78a8d039a02cc03f8e5d15261664620469788662a7c2598e5d152616640c78a8d039a01fc059835718821a362198a9f031e2a3407c8023004e1a3c06d90bb01b22a8c25d84b7154e1f9c55044af85da0bcc54b8a952182386a07bc18f151a008c013868f01ed10ce01784af086503de68c80f7153632841ac8a92895f063c54680b301f2128426284bf09722a9c5508aa303aa020c85d868d095e1b3a346c4b9154642ec0c78a8d00be12842628aa703aa02cc25f8aa101061bdc32e868d02b61434552843508862a747cc8a668d1b063c54680b301f234fc25084c5097e12e45538aa11546075404190bb18ce14342208aa48b37430403a45118a2201c22cacfad0a23001412744af91fe299c2208de286cb1a343b542658d2e31a410f826186b2093a0c7ca990316063c1308aa905f22a4c13282f5152a329c1ab868f02e109960c782611552042454782fb15360bd454a838f04ca03e416fc3650d49098625786a5031e098454b82eb15260ba454a821f05be2aba257c109151e063c1308a9705da2a6c1748a95071e099407c83658d2a0692130c261153e0b7e0c780d71a7d09861b28a9311fe299c02e8109151e063c17b8a9b05e22a541c790c1018603e434784b305be06d413083d71a562a62130d0c10d620982139d0c10b322c741394365895e0d921c8c43d153d0d96860826500c20424547807f016631740c780d7005e10cc8498a9e84cb063c06b80c302122a3c059802f0046009c05781d1039e2a9c54d8d1711fe0bdc5548a67152610cc3278a9e831f00bc0c7826508662a7a132c2651552009c011868f031e03641b28a930166036c1b1c8ff0c9e299a132c5e5031f0d94549836304ca2a54250818f153601840848a8f00fe02cc1c88a9f098a12fc2638aa715422aa40e88d5b0b4619ec32e86dd0d350e461b28a9306c6099454a821f094201840848a8f00fe02cc07c8c57155213242618aa71542074405d8c5d18461a6462d85950b361ee47db83910a21315e10f84a102122a3c0598afb0b321ab470d86d503a2409c55383f309822a821b1c8ff14ce038c12a4265831e2a6c1328a9906c63422132c4a106ca2a4c0308109151e01fc05980bb0cf2317433d8699184e316c36e82651552315c25f8a9f0b324244813c4a10855315e0848a8f00fe02cc25083651526018405d86990cf61b741328aa918ba316c0c78a9b01f200b45509027054e0e343dc8c56a04f2a84250807f0166018433d86dd18ba19842d0869a98af2a9c2628a9f0b320fcc215469b8942118c1f983f1153e2a7421c843514ce315c03a4265894203e401684c70992130c54f8aa715421ee41f98264831f0d94549806102122a3c03f810b016603e401683a7039e063c6aa90270d32427c25084c70992130c33d8a9f154e2a8436e87b907e60e3c34d8462a13f17940c75027831e35540848a8f039e0d94549806100fe02cc05d90a3031e042454781cf00fe02cc1b28a9300c2355405d802700461a3c2508e239bc203626aac023004e1a3c06d90bb01b212f4551418f8046009c3478aa9031e036c85d80d9154612ec85b469b8b421a6c54a418f955242dc257802f1a1e2a7c54c8365152616640308109151e01fc05981cf18ba198462d8e231fd605d40c78d5514cd388e1b28a930b320424547807f0166073c71144af896612bc84f469b87420a9a1b2c365204d0d861368a670577099c843426588c60e3485640b385a600b4059826504b909e63478d0102ca2a9c287855f0ada2a92132c0b304ca2a5c16c8360816b13b485740b395260b8c54d82d7152e009c05980230f3d02ce54982d7152e0b8c54d82d31866)))) (q (q (ReplayFast.packedGroup 6 0x322c32e800b1872093a002c00d153e05ac00284c5217e2a9a002c16b04f22a8c0068a9f00d63974549825511fe299c3478005151a074c0e681d515362a3c5538dd9010e345c54a8aa90bd200240ba80b51bc61f642b68cea8013003454f82551cba2a4c0b58005151a074c54d868f039a2a3c043806b03aa2a9c68b8aa904f22a8c2f48dd9152a0b5c860828d0cca1af484b8a9904ea2a42002c2791546055c0068a9f00d6095472e8a9305ae23fc53380090d1e05cc0b6835702ea0a3432e8c39194e093c1298a95000a02247f18cf501b22a8454e82f504ca2aa2146c8ff14ce166c12a416b82ae003454f82551cba2a4c16b88ff14ce4304814815704aa397454982d711fe299c860805d02d631740068a9f01062a8425f8cf482d723fc53382551cba2a4c13c8aa30cc20a1c54e800d153e10d40b54287807642620abc157154609e6006839082af003485040f7801242a205ac35700121a3c0ba8157216102ce0c6816c801b02cc55180b5001a2aa205ac8ff14ce095472e8a9305ae430432740b3884a095472e8a9305ae23fc53390c10d1e423c05984a5155202d454a808905ea03640338a8d04f20a1c04180f6850f017437b8c5d191619c432e8c69000a01d40ad824e84f3074c1438a9a816b397454988ff14ce0954252908f15521094059800904f22a6c17d80b5050e2a3469a808701162a3c55081d107e62a9c6a7867502d6168436d8462850f07546888aa6816b3974549821f0102129447f8a6704aa0b5c860805d00121a3c37b8c5d0ce219746348075049e05d40ad80b484f33974549821f0102129447f8a6704aa0b5c860805d00121a3c13c86f718ba19746348075049e05d41ac80b484f323fc53382551cba2a4c16b90c100121a3c0e98a8d04f2093c61c865d1ff601d213cc1d3151a0d5c84442738102017401c82ab043a01c432e866518da1af46e7828704d20c1c1d585d30ded09a616a909684cb132c58c88b507e242642e7865d0dae11820c7c6a10cc905962528ce881672a7c54980b31522063c554908f217902ce16b806321761284004868f212a2aa426184c915422a9c04183f3016619e437b8c5d184e197462d842918520d5c288908a8167002434781d5151a23fc0598a671f6e1b4c36a8c270cce01d4288817502c9063e17f80d70d1e2b941b48a6682d70b5c86080090d1e198463480750b2a05d46f1816586ae05aa0acca8d03a6327a006c00f152e003454c40b582da2a32006c453154a03d486084bd02b2003454a865d18da059454982f90169003647f8a6700121a3c28c800d00e90596004868f1872329c1ab8cd9151a0d6454d82fb07c217842d0828c82b323fc53380f5097a1a3c04482f518e232f40358a8d153e114c5528de30a1e01d46578fb701ef391c55040b58d1e01a47dc82630bc22a5454885a11b9d02ce004868f0a16429c0b640138b8e0b42006c17502da378a004c433153e004c5478009096212ac1708aa6801310cc54f80f71552003455388ff14ce063c54680b300be09cc00480b504ca19c40e98d11153503de004800d154e10cc54f8159152602d40598362801309cc0ac8a93001a2a9c0098a8f031e2a3405980f90a8a2a8404180f700122aa417d8a9b03a6326a004c0f700262a3c0068aa70a8a2a841398159152610cc54f818f151a02cc2cc80091bfe2a6c2d182f3152903de06b8273001a2a9c0c78a8d01f202bc85d90c115462a5c07b82ef05d205945548a950d121b64134427382b22a4c0068aa708662a7c13990bb218202d45518a9701ae03dc17782e915522a542cc876b1aae09a2139c433153e063c546850f154a0564549800d154e008c013827303a62a6c47f856d05be299c5548279196e2a8c8478a971bd60f8c79990b3153109e606b8cc684e70d940c78a8d04e6056c02f80b318ba198403a90bc84e710cc54f818f151a143c552800d154e09cc16f8aa884e705645498433153e02cc2cc8365188105660068aa702b20bc454a82f91552020405982eb152e43040c78a8d00be0bdc54d81d30cf61b74134c013151e10cc54f85450dfe2a820acc00d154e004c547818f151a02cc07c8023004e00b434780b502b209a455482650992097406c835718ce074c54d855f0362082c1e8426984e609b4533843305762a7a0acc27308662a7c0ac8361155105660c78a8d04d205640ad800d154e02d42198a9f00be02cc07c8265099202ec5f1827884d309a42198a9f031e2a342878aa504e6003455380b500262a3c05980f9005a0d9415381d315360b7c55481b11866421a1b2c00d154e004c547808305c3151455042a798860d5c12e4273801a2a9c0118027196e2a8a05ac023004e1a3c06d90bb01b212ec551400da10a02d454b8433153e09cc554859905c2063c546868f054e0034346835706b2349c54d42e188662a7c0c78a8d01f20ba41768a9515360d641b28d00854f09cc55480b5152e004c54781a9054e0bb485c42a7816a2a5c0798433153e09cc5548599031e2a340ea851300262a3c05980230d1e003485d868d15460d646248a9b15322a841ef86fd041a05d48554273816a2a5c0c78a8d03aa10cc54f851300262a3c05980f90d1e0bbc6aa82650d9e319c0ba835706b22a6c1f180f3079606a4106426580262a3c016808101062a541328aa0816b4304006c18f151a) (q (ReplayFast.packedGroup 6 0x1dc267ec7a1177e1eec3d78ceb0f1a1f245a1c7a1019e03341ab83af07a62d0a3d7c5370fa51e167d88b3e8dbb1e143e48cfd0f0a1eec36e81150a291e1667e87850c3e1eba3c2c1750dba045467e8785169a185c3d7c62f0f2b14ac29287ae8f0b1e243c2851f18151b7606687a1019e019c032828d1ef2302428c83cb1b0a019c3e487950f1a0eb436e4cfd82ea033405f806700ca08541068537028e0a3267bcd65169933d60a385070c1e0d42679c1fd158533ae0338ce980d22e6e670836c9687019c5a18b390a1e2e725a1c06b00d2019c5cd8b428f432efc3d04cdf853a0e9266cc0551e45323614b8d910746183419981eb191a35ca658c53b19613306317861d8c3a187c3c44cb380ca019c0ce4cb1828236d4657c60f0a0532b62dd85c105ea3fe21eac0d707a92cce0178023163e2ccc69b4ca588fa1be2650c08719f92e4631b857895932e4456980e715912e4606f80e11721327e047800287a3031c6cf83d0993712cc2164c998a6e142264acbbd0a0d09e615d8278882b13cc021841498e31844633c4ed09d600ca62bcbb50bd22e4a628c5c91ca5310e25485e909a5310607983e3063530fe0ef857892a7055c2618d7285bb254c4be89750a36259210fc21f05ba0a22619c071153200dc00146a7852e1a9a48dc51d123530a62618fa68e2f022438b4c2780fe3262611c50d11fd06ce0f183990365308606e864e96c7019402490188097012c2114a81914237e444e48238b0a11d42e1482188e62d8a40cc3a715011ffe17787ff024a20622d9c60b0b66153228fc8210a3e20a428e88228a3f147c29588ee90432084471852511d12e962548c949717032c239854b0a9a345c30585c296c7156c2a54b5f81020b5462e4007976a2d8c5d78ba9000e2dea5a4cd1300764132597caa1194a3eda58fc37918112c7630784e709d22ff46bd4b1989362bfe71b8496852b0a542c38f868cef102c5a4413f89d204fa19bc3370ced2bee29d8dae95cb02141644ad9804e052a561c017004601940a9819c955f08ec1218032955b2ab4815811f023a22ea556c8471002049440d476386421d8a555c97d0a52259209fc0a1029504be097813f006522e667288b884c30b8c1304aa988d241ba553c1df1a652a962548cb294cf00b45334aa38a6e36ba550c4ab18a12a7e23d872a953b129468940b383b602ca54dc0dd1fdd2a6601a9008952f06247f34a9585da30ca549c4b71b512a460bc8fbe951f142c7de4a8d80d23ee2010c02b004112be0e384ae951702148124a8981de410a540cc0d1eb1299e00d8f668b570cb42d5402180320082360c6c11ee925b60758d58929b03ac71949438296053c02a8daa91ff0734800442b855a400a003c21b15f630e432e86ad0daa16642598165174a10ac003909908a229f2465c2f50b7235aa45ccbc1045122de2e4839d1d1a3bda45ac1df184121ce1db8c7890c72efc465483f88321402415c3ad1bc920762718f90902f102c24447fd823e2b7a352c15b1561195e5c58ad9055a2e5211cc237131217644c542378ba217544c3403f84360184158803f00fa1a9411c866b0cae1944661811b046d0ae604782b88fcf11b480b84ed029a01540268ac28fb317042dd876b85ea179237fc6491c191a363468aab155910ce0ad8432845b0a7411642f785020bdc12e46fd83c60f4a36ec15b16711b4e2be87308d371a6c293851b112d1ac670f88888d43102c55f469b9cd2225234bc4a509a1162602084111fd2024a0c9c19316c10be617c858917f600740a5468f8c920e2a346c08d15562c7c1588b2e8cf70074016814c8cf3030c7554675869a37722f3c7fd0bce047c09288168bcf210c08e88b68bc303ac05545d381fa19fa2d1c0d50182137a2cdd099094a2d7a2cac053009e0722296cd531f6d14461428f04895f03ac231c04d014d10ce08e817e885f24f470f88e08843171466043df80620a7c15282f51bad0eae2e38297059d0d860a1836082d305a41998e6087233da41a943698842141a1b2c2411a6d0d8e2e482d086c3091c6cc42f9805e007c0a542ef85de047c091886285df21cc08e88b885d7228444c84cd111d0aee71a82bb0a5614b44a142e1811613046f442df8c720fb215dce3512da38d4294894c854f141c29f427984f2214c423851b10a10a367c6828d15ce05f4538428d82f605e4536427984f23d5c41f42798a4e34c2132c6070c1e0dc212ac1d71f8d09465448a8b0c7e2a02127c65d2011093607f8cf682d7362479d8f7d1e0505660f5855e82af171c14b85c081ef05247618d98816b11b469440b18b8a1724114400f8c72125c24e80ef0149003625381d70ded002e17d8dec801320741d783b7105500162ee85e509861702001d0851532000c16b827b152d000e00290a5210a002454c83e111fe299c34780b11522086c00280db01860024006865d1872093c1ab800b18da003c54b8cdf152a094407b8a8d0006372412681cd151d002e0588a910436003432e8c39049e2a64004800501b623fc533805d016a1bdc1f0800a801b0034058c2751531002e040807f00162a545478e2f049d000e07b8a8d000a036c47f8a67010201fc0588a95151e38bc001400d801a2a42004c0f7151a2a6c0e9800501b623fc5338de11cba2a4c1ac81590012113454e400da13a0012004c03b050e) (ReplayFast.packedGroup 6 0x51c58f4ae9814a126233dc67b06a529ce18c8a7295cf03b405540138026325238bc0130e2d2b860098ca095bb004c6384ac58026319a561c01316392abe0098aae825f004c0974ab380262e2a45bc013116d0e46009839085c3004c1704a878026312a542c0131f89002e009800a94f3004c8364a75802641f2539c013196929c60098fd294df004c7864a6b80263e5a534c013189127460098fda8bdf004c2f7496b80263e3a3f9c0131cd91fb60098f008fcb004c7bb47df8026346a3e9c0131ec91f260098f688f8b004c73b47c180262ff23ddc0131ded1ece0098ac48f5f004c62347a9802637aa3d0c0131bb11e7e009879e8f2b004c649478d802635f23c4c013196d1df60098d168ee3004c65c40d98026036226bc01309ad00ce00980328ebb004c5de4755824a369a3a8cb6106e11cfe19683871b6d1c9e22e854e822304442a543958eaa0e52391c61517811c7e2e480a3059d1c767ce85ec8e3716c431e471589c62d2a383c2971d96055a382ce2d1e751b763078f3a8d431a841cd8fdc8d4317142368d110b7d02d66c590110c1602d2327c4c90abd02d623680b51fee152a30ec01318ce3f3401944278432374a1aec01319ad048609680d180263af2035c013047a2ff42c28c7080d3171c31e406780261d2c6c4829318cd0196009808520fe00cc5de841b0a01009625781c70296053c0838c108047004c0a18f6a802f0e0c1ae40138242005c033802300d2004c01283e306da1dc2011c27b0049005e00b802301a201ac0a580250e7e1f243be827b01a21c9c012801300d2019c032828d0a320f8c1b684330f1901ae0128013070601ac1aec27106a901ae009802500d609c47e440bf85ca3082035c0d10046005c0a684ef00260e0c05f8025062a0294035806700ca1dc4393875d0e7e1f243c6815b167a29c455880351532023c32f87a90d3a107459d832987de1042109c3ef1f5100961098453004a048600982030fa50096194801300ce01940118017004a1cfc3be812102961c9c146837d0e221e32090c01307120d72012c01300d20194012822f05020df43b840258652084c0118017004a03440a584490a11034609087d2804b0ca400b802302a6084c265801300d601a40338065004a0e2413a870714d22bcc5778af715f22b8407182d702f6193c2f58722804b005c011815300d2019c032802515860a3414087070e3a0924707871f0b8e1f4c06889d117990ca600983830652109c31845178b8a1bfa213c617169a1872109cbbf002601ac03283290efa0d741be878d0fbe109c61787e50afa145c22d87af0f761cc43d48ca30425145e3ef86a10fc9109e194801306ba0df43c68c830ef90d760348065050208bc7d543298fbe1f94009838300d201947d28280849732bc1a842139c9e1cfa0c0c5c70b790486104801281a31e5438d851d0e29033e0a38506819b30e432e8fac80b712942144013819a016c0098519019d033600980d100b7004c3d780130dba1f9410987270ea21eec090811902461df41bc878d0c521c14066806b00d2019c032805b0f92056c0c08b2914de109c6328b2b01ca3e7c194835c83031b7400987e504261c9c3dd875102461df41bc878d0f92056c27186290a32145c36e80130fca084c39387bb0ea2048c3be83790f1a092c0ad812102321c1428c806700b6109c328865f030242647d6827b08a62cd23a8c7bb0f92084c28a872682ff056c0bf462b84ea3662068c519181d004e00987e500263b643e240cf9ae21f12009cc150fe6004c3a8875c802730543f986dd04ea09ec3ef80d1019e1e84009862b0bca084c393806b00ce01943c4811502f205f45358b6b14e51e2610981b50dba01a403387890f6617545758b25165a2cdc0e380390d3e2aca3d9c06700ca175453a478984261c9c035806502f617543c48a868c57084c3f987270f6618ac2ea81b504261b74034806716d22e645a28b8302ee00e434f8b1b038e2b723d9c0d1019e17923c4c50f0f91004e05f8017014e1e2400987ec8f43084c06680bf06c608323c4c06b00ca173c2f584cb0d42116a3a8ce290f410ea61d48f81177118ae0348065150a29e2109c6dd07021e243a886dd019a02fc0cb82130c56326420587190fca2afc3ef462b8c561d4438c87ba8f131dc43ef862b0f761f943508eec86c7028c1b1462b8dba0e1c3a887b30f1207f43e084e30c5618cc3be831f0fca36f43ef47b38ee21f223c4c7510e321e243a8479b815e01ba3c4c73f0dba0e1c727877c8ea31e2476c878c8dbb1b7470887a100d2019c5cd87510ee3187431847518ea21eec29d87c90f422d0c675878c8ea31e843a883db00d2019c1d3836d075e1e323a8c6dd0ea21dc43e0853d196604543d98d8f0f360f6c3d047b380ce33a43d0477192d6149c3d98cf71ae21dc24b5c52719811ece36e87b30fa604544b585190a7a33ba4b5ccb30e4e1d463a8871a8f670cfc27786dd0046005c4b587b315d21f04573871b02a214745894ae780ce33ca3d9c7a10dba25ac19f84ef00ce019401187c90e4e06745619081036a07f43d98a7d15aa3b6c37d496b8a3236043e487270a7a36fc3e046dd80d6019c0328023002e05d436e8cfd09de05441468b8d0ada25ac3be87c902462b9c5868513162925ae0338065002e05d401184ef02a20a3428c8eb912d6))) (q (q (ReplayFast.packedGroup 6 0x30f240cc955126e25dc3698978880f3cc42a443c983c609141e4840702991f063e28c1b0931101e45a900a879304d43b281e3047a0e0c3e0891b06960904122862d0792101c5a285470fca154440c47e58e4222d465a861d05411e4642b895f0a5225e22d1caab10b5153e4a0898513121b4c4b24403881e2592123c40311f9078e2a781e307060d3c30482790a7e3f243b2861506aa1834197824716c6183c136845708a2111420484750bba001a2a7c383069e0d547e48765048e01dc3078d15177a1164280424787060d3c7e4832f0c1e0d54123828119d2097406980d70382157c2a4424787063f243b283130632091c5d7854f086207bc06c454f848e078c1c1834f1f9214ac1aa876506622f841978baf028609e429f8313062a097418c860d0c1e153c2ee85a30812112400345a387f2116c0f78a868a9f097414f860d000a17142a787e50b862f3c631878509ea238447b88e90da623d22a7c60d0c1e116c20485a3150d0946450898b122e1e4447d424787062f841a783131f921d94307835517ce352c3d482471fc6153a123c383069e2f841aa8d4b1f921d941898be70f522f3c19786a9048e09741f182511c8209e2128c31507060d547698fc90f0a094405f8cd6848f390429f423f975e08fc1238baa99df38144c04ceb892e12642e48c1a99d332d412e480b9016203a657c29b15c120363c888309017202c72b880c987b379c2e08c3d05bd2ea675183bd16832d841b645e39b3e178a4e8c2a1054a030c06980d713a12cf63e48cae9563022c23585ee80171f7c5fc800b0b8502fe3d38ba902f62cf455880bf16812ea656a8ba9017e2ed23d3cb7b02f62c9a0c7c18f0f4d001600285bc8b7f16f42df808b06b9336e5e68cda99af361441442bf857e0e9217bc34f065e0bda660cb5915820abc5b64c95992a25ca65cc02f003e053265bcd1506a932d606180d3041d2b7630a8d9f065a2b7217bc2f707d92fee30a814d0662041c5fd861086d30da40684cb3843600fc8284caf966a0d42631c0d718c50f560f583d502b1085e1a7835100a6085a650c81d12c532566058962992708e480e4c6780f613646334c71883a3672633c45b0b92411a290c7190a411416282819d03b61cca290c5210c6931962fa84f8925f022404282ce925b24b44974c5781ca01ba561cfe308b521162728f711c811ffe16c8fc68b370fbc2cd43a9875236ea177c7ff05de2112537c6790f29033e56180ce8f87037453743698c1e0da2090c32d0241078e3e181e280cf1cbc0334c4381ce310a215c0dd08552f563e18bd498971cdc5984c4185da3102553c0f5154d299e0178a668ce3018c3384c4980ba3e7a34fc0350d3d236e19588da84e70b541394ba585b62e9253cc08514f127466cf89d094df010469746f183a21bc2296c03b0a59174e0be85d2864b171c192484390863d82036c0e300d9241e0418fc08cff05f433f482d9dfa29ba295ccd51f2a05ba292c5250a3a14ac4174525905a14944834c47903e3afa5cccb4508ee03545a6c15516992c7602a8422929723ac39c43d181920f423e0cb350f820d521b4c32f166a0da43e445ef870e1f242f7491b8706183c27484e701a123ae20f8419166a1d7483d48e5963a08a2471c5d11de117be2f7802d01a1230629b8808917b14dc6d58daf09ca3a6c5cc841908ed04861c381211ef1213e1228df48a4f246c4a5852b109d148629088eb11c9148629385209167230445e88b28a4314844714c2f88ba363245ec527117929ee59c817b14f5308616b8ae291e7107424f461f8eba04bc0a580330832004a097c53b0a0614ec41f812e8c37187c30d88f2981f2edc16549498a4e2522475c51d11d52da60d78b6891cf06bc46f854b0c1e3df246fc1af0a9917c6123813d1b3113d631785f10c3e186c47384f511bd2ff673d8eac89eb13d447941e387062f520d9c1b303c605541a84bd5828e33d41a88bbd883e10643e44bb9975e091411e8baa975f0d3c1aa81430f910d4e01183529757008c3e483508dfb0cb45f08ba30dfa2fba5d1c32d17c235ac1cf467b865e19ea5d0c53b1b552e6e03d853e928b25141654b438aa22d0a5cccb451b412e360f2855e8783034c1e08f42820b04140a64b8b8666371a5c1c0c301ae137a5b5c0f509bd24ce2938932928f3f8c24c49459d3e0b32426ceff0abd210642090231289210e42689470a4a210a426c52b0a3a2132598c53b1b422cc46d547d388321f4a5b4cac50a9d2d3672084c116892d2e3bc836c85f30be47ff422b845616fa5a2c4e5202d1afe06086be8793184c2728610878f0f1c1e480d8966b052459a409b813603623a8c3330ea20e823a3c7470a0522c65a288110a4a22c25a2c51d20b12d0e22e8d7e844b13941124b3b83d6036259bc20b01b12cd609a80329083149428e88409663106409742258c263b0c1124b2d8f823f22595c10302992ca6235800e964b315c5d74489881613342444b238fbe29ba58ec32d070636da561c7c315850d6e19383b706b52c6e1db8c010aa2340c0cf8e40962b174438e4af99c020a92352c08f0d492bde08e83488867148c2194af38712358a577c0c317a92b4e06280d504192b465588b23055e2cc2567cad315a211f423d8ace95a32e842408ad095a72b4c5d5847f174507b60a38f7882e706740f6817295d7) (ReplayFast.packedGroup 6 0x22c23a85ee82d7002c125816b065a2f847bc8245165639ac2f1416b80160ae46db860f063a05ac0048bbf106220a431286450aa20e520b5c38504960ae4120872d196e01dc6db860f00160f345df8f5319aa05ac33d42b980161844117823d048a147c0048bbf1062216c4078829107220043948327060638e43228ac507060ae42a88d8b1075163e42d8df910ad147e005824b0c2208bc28f858f177e1bfc7a088351bca3bca37fc6ff1c7236cc4b98ca111011bfe4ba8965103a220a2c7c24b070a002c1e68611045e091428f82770a563ad433d8519089a106c6c28a81013638e432185d51bca249a28fc8d11ea6163c41a83af0a3d19ee53d8b9c8c23002c125867b196e01dc33c8bd3207d106e26c85c5093d0dc63ae894a84970e1429b824b0c220914120823d001609dc1a5862d0c2a2b4c1b8841b11d50dc629b85010c161d7479a870b018e0dc422d465788a21402308c34f065e183c00583850836252a304c9770ace25ba302c9790aa625c22f1c32d1ef22cac6d64517904e37e44124471829a040c78f441b817a031c10643d5977e3d4a1e0cf5304722e7a1b4c41b06d10e16005821087072efc004880f1062380c42c431388362ca46b741b39c1e36ec4c3409b9142178c42d400b81360824005401792f6154c4b9400b977e002c0d988e501361cfc42783831b3e04845f08f790782005c6588be1045e085a17bc5d11305085e11c825d042e25dc777893884bb262c7078984802f11a420b8017001e0efc82a41b3813606cc1bd8365109e34dc11e8383181204b417b800b177e32c4117823904b90bde5548f7b0065097612e854e83671d9404d884f0bde00c456281fb036509762f5821705d624444c085111305085e7078593127636ec207895a836700bc0f98e87080d002e1c1800b17c23de40d983bd16c506ce0058d9f013604842c28031109e18b456e4017882e1f02005c09b0706002c604812d1a6e08f4195884f036600cc1318779002d078e3d887bf0fae146c3e541b3801634dc11e838318120d940d98bf916c506ce04d800b1a6e06cc138802b07063024096823d109e01ec0f18c9505bd078e2c28baf0b8200141ff83f91706116a0d9c09b0706002c0cc8c08802f0dcc302870a8017026c0fd809b0eca0e0c42785ef005e00c400b800b05be0f5430e400b802e002c04d876507060d54396884f036617ba00bc0170017026c42787650bde1614018807b0706078c1208217040a09c41f68bf918c606645d78b6b00160ffc1fc845a842f078c1a582410136213c3b285ef0706185431c8271150e18b420241e3813601ec1c181e3062a171c607828083c72fb4307809b109e1d942f7807b03c6081412e831303e60364238901683c72fb4304860f0136213c2f78585006201ec30a8639195a2ac41ff83f90332116c5c18105853e001204dc38301361854082872d06ee0d541a88f790eca09143e4820303c62aa43248f3683c70e0c082809b06aa09141bb8f7906a2080c3b287c90662183c23a8fec820b026c101838305ee078c04d8649020a0d2c10b8385074e08f428b824113a2306c5df8a81047217741f1865683c7026c082823d0a2e09040f1808b0dfe172c20e84d919d5145e04d851705ee04141a5838304161924308872f11b6085c0138ab7070a0f141e180d909ae304c5de472f813604141c1864905ee08f409a81e30e5e0fb41d3870b0c161ce43e287f71bf21fa23e2cc0d0aa211243b3472f818e097c1f18f068c23041404d82f706960e0c10586490a6e236c10b802702060e141e283c3104203622f1c94112ca1ff4441438587da097c1b642f78136080c17b437189b2172c66d42f7820a091404d823d0eca078c0a6810702060d2c30a862d0dfe2fec2d9861083c723ac48d8738820b026c32483830c2a2fb469b8be10c1e1824306832f070a252c101810500ee078c12ecd3707060bda0f1cbed0136183c1c18be11a6e078c1898385041619240fb8e9b01b1078e1c1809b17c22fb4307816b9a9615b42a4409b8706026c1a881e304820ddc2f182450f923de411e852b04ba0e9c5fc8c6319f205ac4118bd50a7e09dc146880b177e20a4406885884bb0e0c04d83770a560d440f182410bc609143e48f79047a05ac5ea827105be06cc15285dd04ba098c17e425d84f214fc12e878504ee36141468828836711d4543416b8706026c1a883310c1e3de474388b50a91026e0b581b30e7a05ac0f18c3d0136032c0ac872e8137078c08a816b036604c40a3853f04f230f41e2883f04820f0c1d38b2d01362efc1b8409b882e1f145de8fe30862026c24c483f848a20fc120823d17f209143858b2d192b208c688861c987b0e0c5b14bbd84ee116a41fcf7b06b91f962c285bf17be17921b8c54f04722a0464a8f5b19dd06ce0f1816b03660e0c1a5821711b6040c083837107930f14203437187060f240f141b3836605ac1de8d9f026a078c1228241047a1f920d9c1b3026a05ac1b88607026a2ef441f8b2c977b02f4063820e86e30e0c1b84baf88d634a21b8c37103c506ce27e838302d6078c5b183c50366101a5b1c7790793098c1b6437186960dc41e28f5086e31de41b8416b83c609042f1834b048a08f41e48b63158a05aa5b1c1e30482178c11e83c9048a07bc5628d4b080d2aae2c285c2950f16142dd85c105ea)) (q (ReplayFast.packedGroup 6 0xbdc11e84f586e20842238c25904b60412217c1c51812002220cc96f12b236fc4bb4385870a1022201c403128110262c885f50afa13e44af4405924a246448f89211d222472200c97112be146c4bc43f7973210145a243d592b225bc28a885482d724ac492816b124d0f466ce844d1b410f1e1e3888c879b15ac71482ea87530ea449243c790d62b7c48c43c1883e36721d4c92712321b4c48e439b864a01341d54387840e0f1a1a8c31306a10d565a083a086a30d741258032869f3a047c1854886630e6c64a4313818e0f44385816d1f110c3e26c8417128e2ef217bcd370045095e6cf83d3177109062be859e845b13243ec41c586f2008a0c7cd9f02922cd42e283128273034c150881e80572efc4958ab511f5008e0058023177e08e409c8f530056305c4c4402b8016008c5df8009047204e41e68f530bba00ac1208b6705520cfc0e2827b04d609fc5cb8b8115060c1401c818f00e10716005833f1252249479c827b04fe2e5c35c8a828273002c0118bbf047204e40e28283045a262c79c8984845b002c0118139038a0a0c1968bbf047208b412b82b7177e387c79c88f8856f3ce44c3425793063c8447a41c584823664196800b188e0e94061830f189a0b240e28462845b2efc4948dc7124d04e65df8239027226244958e1d11f504e609c8bbf04722efc116816b1dbe1ac20b5c929056e2232011c023001605ac1208bbf04ae3d4c2e38df9125623ec74e891684af171c49388f71d3a244a0b5c023001600ae5df802a819f226c76f892480573d4c0b5822d1bf2228449588fb0752245a011c00b1b3e0cb412b802b004623040678d7b0832107c11e87ec845b249c4c488f71b362272011c00b0012095c5df83310c56002c004825700562efc0b5832d1b3e185408a834d028604c41ae822d00460bdc1a84331912a25944748d9b12390bde17b8ce484af0cb40058241052e1f341878c46845b08b414e8257188d00ae1968d9f00120e1c005861504ea09ac6cc802b157a05241ae822d0eba23f2015cd99065a1854198834f022a2efc015816b06a30d444c486d312810d461a8842f081e31943984351924e1b4c48c434f88e20154026841a866304541a78bbf00560cc41a885a3100a1e442ea8edf107214a449043518a9e13ec841840f0baa223c76f8918869f192c672434b92b225bc3a1887c866323d455a892482732efc09c88f51cde249217bc3f70c9505ce20c8b3482df149c779416b913605ac49283af11e905ae4c28de5124904e617b898480d721642e8885a805723a455a891c801f161c1ae8173011216fa004c009065a3de4007800b1e5a04e2004c00b079a00245df85dd07810026007816b06a2051c098834f048a36e4005813902de00ac5dc808b0e76108c004402b826218b41a782450c2a00ac035400980120f3413b83310cf62efc2c74331822a146422981c7159e13d449a8c0b126100267a986191ea6178c73c800882d704e400781fd001e18343858bb906aa11d4198834b02de002c1e683d5161205ac5df858f02f22ce20b5c00f069609dc131816b051a1e1428b416b888211340b5435586aa003c306870b1772183c23a81c10a990ff62ea885687ef105c2e2846b09b2125a1e9c1ad048f13ac23a854c83db035c744413982722f8413b800f065a36dc1148d9f17720fdc6eb8f791b7207b400586150a7e18b41fe8c3708b62e0c1238f0b1e520f4a1fbc139001e0cb46db8229065a002c30a864b07be1c6c1cf43df99f20bec744424783820e8209cc00f001604e4123429f92ba258209cc00b053e2efc09c832f879a0f0214fc01f005e00ac01881390b0a11d42dd8aab0b8e0a7c06980d70abe187209cc00f001604e4123cbb90f6e3bea09cc1390802003c123808b07fe2ee2125c3df175d04e600581390c2a192c67285dc848f151c2a684c91719085e06180c50bc905ce2ee835d0b6e16b406487e482d7183c30682468273003c10b816b1b723d8c198813904ee05ca0b5c00f042e36e4306860f02d611342ee824788121c2c5dc421782d6003c2ee821700ee114413b834f0c1e183419784090e162eaa10bc247042e102c005800f10120f3413c85931739085e22d84bd042d091e0078bd50a7d085e5c185e482d7003c0458bb908ea1772007c00b0c2a05ac2d9824b1b3e1cfc0908217048e1ca41fb800f0dfe339437e80c3014a136424c4729842e092c6cf816b02422f8437f872909b2105c5de47298dfe14f40b546ff848e085c1258d9f02d60484018873f065a16cc00586ff1efa2da237fc4eb0a8e157c06b84c91bae1bf2123c2170496367c0b584690241085e1258d9f02d604841968615048e05ac10b853d00f6092c6cf81210e7e0cb430a862d07fa116c37f85cb17991bfe0b585b304962f843168d9f024200bc196861500d5091e2008246842f05ac1258bff0b662f841178d9f024200bc19686150c5a01ac5df82168c2313ac411829b11be03622c9c8d1157e234a28fc911070726144928f4b1301092e005824b177e08e47a98c170a3d092e0b585b3049608f41c180870112009c06485930e150e0e1c185ee8bc7235c1d683af119d16ce1228df28b2716cc3f2451f977e08e44938e6f11ed0e562c983859b7639121c1c02f08ea2b147f6424b82d60d3c3078355027a04b412542b98ec20a143cc424b9fda) (ReplayFast.packedGroup 6 0x5560aa81b183de092a0aac37d0b3a099412c842f0b26306c7c4825b05be055409981c1036a05140ff8ea300660cc406c8471090e10c428c84530942403456481b1159a1e3c56890750e9106c631a84671131055612d8be70f2a083c07a88f30b260df45df84fb080e05540d881b28b3b2d840ed816d021a101a2c9cfa10a05161e5df885c8b0b0a040b6856b805a006c124454f96ea12c45be45278c9231ea28fcb7b17260b5c53e828101c60c1c1548de70eee3dfa28bcbbf15591456239854685730ae43f84511840609e227dc977130225bc758898489f307dc78344f5a0ca216a236c4bd0fb111ae407883b029e2ab40558c9f1001119e11c8f0f0c823bc4302801712ea225c288890c885f09247eb8ec0859b174477585ed0f5a0bfc2e482cc8843220409289628837257c092887e87372254092885c870b3e241b685c104ce0b7a19ac503089e141a125c8b5049506c6004833506663a8c6b681b1033e0f444a181150a320e140dc8e75073621ea19ac37902aa0f4214ac335052910260a28cd90a0d10160ff80d887fb2d8420343c1828a0f021fbc60b0c1e3db21eac3331ad90f1e4628bdb11750e6e2b58f4f1da20baa1c3c009070e0a021c8cb070a010a5611d8294870f08bc1c2cdbb069223221b8c371157e22721bcc4e5080d08b62e28d8b08da08b21b8cbc7157e23221b4c93312590d96029824886ab106c04681be85df0bbc6fc85e6859b022404282cc84ab0b8c12a435181122b921a7c02d066a09646a243318fa629c2195c75d025d04fe29b8009083a30446d88c5118ce04fa116c22d0b750c963258bc08627320454c430f8626182c18740d192920342189c46d1e750c3e23684212022239c32742fb980a1f7a0f2cdaf0a6e079217bc2970f9a0eac142808501421eec41681ed01d90ade3248bc30e7102d623681570e0e182c05a41e588da1714272841d1afe3f740f2884c85672d44285859c853318d440388410e9e22c2142c585175d01960268064849f00d41274025809a009205ac6a1016909ce0628ab284bb021c45b425781c609ca076c0ed14f1092e0ec8e40848b14fc51e416b82d60e6c6ce423d8c263b52098c02f02620e4210fc5c7052e001202cc09f00b1071628187471d05063e1bf818e83670ccc1de8dc117ee0d520c7c28103123a120c3c449089a15e20b9c4bd0992364a088c46d0842055c3ec84c901aa04420b5c32500a20eaa0a4c46d08421f6410b84bd1631050e14c8b22828324c40478894827b07543604139994e317c10f41358e6e36ac0b98da0801f003c49b4023804623a2096ce7112b1048630585ba8047008c47740d192d2254204dc97312f6146c4b140238a3623c2007c51b1269002e4aa840f126d002600580231a6e09141bc8c09022a0d941968d9f00122efc30a800f1e4e2bac5998bb9013622441ea409b8b8a33941ae8dd708d61f6425e81c708cd003e5df800b00460d9469b837918120454196809b17de067c0908c03001e002c09080231a6e08f40048d9f048a2b148358387001604840118379065a367c60483651a6e026c5f7810301a209140048ba30186096c052836d030e0c3a090c0090016008c69b823d06f230241b2832d013609146cf8ac517de040c06884690a8e04e465c836906e21afc6a08ae88137002c01183651a6e091411e83791812367c00485c5031e026c0908ab10b0a375c3ec8217097a029424d409b829a2cac0838fdc801f06e40b5400b8012003c5df800b00460d941bc837b163e34dc0a18131045e08f41a882390136245c450898520ee262a04dc09b047204b409a8dbb056d04d60e283ad150237e41428986825b244444d901b1305003e5df800f00160bdc11781b30a3d003e00485c500460d9421781350fce04b409e800f0e16092c2f741358012008c1bc83650016050409a814906a208f469b41c5922636ec488416b90ea21e46df887a8137259c4924009838a00241968db7013616ac0e2809b04ae0022067c2fb069d002606781c5177e002c0048b1f1a6e045427c40cf813607145ea409b977e026c0e2831317c20e14005832d1b6e2fbc7bc819f022a08bc11c816b019e0e7c1d38a81037238a444140cf85060cac841825d1b76033a04dc2b307ee07141898f79022a2f84122823d045e0cb46db8d9f177e026c090812d06620a0c1e34331992a0e7a159c3f7038a0c4c5f082451b3e08f4562822f065a36dc7bc8bbf00160acc090812d0b0a11d430e854d0ab60cc43ec87210b62081c30842b396560e941d08283074e0aca1fbc1c506262f841228d9f047a2b1459e84750a9a2ffc7bc8135065a0024198826306a90f361fe885a87531a6c44c409b80162efc0e28313080a0cb46db827901360f3440c42b387522a04159809a878f0cac8418dbb08310e160e2831317c2002c11e82451b3e2ffc27a432b881224e443e8ea111350c4e2178115177e002c0e2800906561854189838507ee13ea1c2cbbf085e045400582f7045e0e1417b822f085e181c80b83130a2e0fe400f803108ba347430b8bbf038a00241b2811500160dc46d58519078e145430486451b76181228bd01708ee3c5406a81550a91145646c8515075a20dc612451592520eb448a4313885e0454189800b177e13ee17b84f9845e0e161c2851e86270714004842f0282052409a800b0626))))) (q (q (q (ReplayFast.packedGroup 6 0xdc458d88f6864f0db4200833f064e07ec45f4327883e0dc447b832706ee0d1c1dd8580880313bc20d89710e8a215c104897109c613bc20084f6883f0dc464988f6879308e432143c586e223dc388820910ad0f0e11c864086ef227400488c906e223dc3b9898086e30f0c0fd836d06ee0dc45f4891286ef04541bb87e9007d0f0e00488c906e2244c190887f068a106c08e8857022a14ec6d043bb85060e6e117831519cd0e661d38f0f0c850e563028640870b38942d34371822200244b889870fd200fc4c4820911c625e21b6c00911910d9641a8e291e810c660048862853b12ec59d429b8102348214ccbbf11f508ae088822882830024104803f0282044454a907902220504101801900120824013814b011602241e1822b0b8a2efc14d85c30c1641ec80282990fc50a6e06585e48457032c04585e504550506104837d001200fc04480270116031c0b6838482230ccc5c280090222082401f41118e7a2efc1de837d0222415c16f83191d4607641998b850012067c6e0829d0536173410b820f16623c3c0a086408537415c1998b8506fa0ef408882df06321784004836b1b820a6c2dd836d0aa21e241ca8acf08160dc41b28b5113010c661b58333170a370414d9057063216ec1b68789093603ac1cd431980ee085c1cd411186d60df482b8399177e0c640888bad15ce2b5c1ca8ba708fa11245d84395927a2d444a04319a0ae00245df839906320ccc5c2836b1b820a6c14e8ea31efa150c3b8839b000e13ec09783951cea2d4477c439b8b8a2c621cccbbf073104461b5811087333a8c2a8836b0012067c82b8d7f028204461b6811082830e6c0dd81410732359c457439b9f96154c43c43998372023c1c3c39b110d0db6305854686d73a8c1998b850012370414d803f040a11cc5704365919a26145e388a086bf07ac3d0434f977618c219ec35f0715003e0078930866b018c04184ab18b90c2e16b8e2085df015c132429995960e52146c59504cb0884004824882931f7c1d041118b8a04440a441579b2218340ab423d846a002445141b182be1b843ce417381be2d7a0afc4a308f6314a0aac399067902fe34386cb0a2612c44308c4e80f3036465e81dd04c901de25e85e4807f001c05f815f02aa02fc003817300ee0f0c1e284d704fa080c5df837d07ae0d5c5568afd160a2c4416b80e7007e0aa418386bb18d2388413b8af4807f0df45828afd0d46000c16b835704ee2bd401f8e2080ef05cc05f800704fa01dc324837d1ac601e410180a505be115c22c844508a2394c5df846b155a2c445898b0d1616360c001417382aa02fc003823d07c6001c05f8155047a0f0c1e284d7074e0df45d4856104060bbc5368b11053206c405f837d000e055411e83a704060bbc2b08a6d07860f1426b8b1105322c4c42189cb07ee2ea40b9828d06ce3bcc2bd8387056625ba14ccb0501c62bf4226844116162c3401d908d094a2c5c578906708f62c3a11ec37d07ae080c1b68b61047a0a6428b835715fa2c2457683bb16010a66324837d1ac62ea45c7802d09f108f6324837d1ac60db40fb858482ab02fc003815502bf080c0a7415584da0df40aa83bd0eea057c101828d177e05ca0d8cb130a4a2fa44584173955a20c45f4881a82bf096c0aa83c506fa2efc1f184d70ac20f5c1018aad16222ab45828a6d04c611342208af516162c3401c8287094a2bc4332847b0d7a2c3c3fd9067162d05560aa815f0c920df46b1829882bf080c12d8aad04ce0df458981f7160a135c59b8b1102e63bcc2f48b1682ab146431a8203155a099c1be89cb05be2f2205fc37d000e19243098537040605540af83f718221d1c0a5802d02020db41d383c3078a135c59b83e30ece05cc262824b0a6e12bc1408365047a2efc2c78239017e29fa0afc37d000e096c101815502be0f141de8b4d166d057e133852682ab41ec64c860709d2107c1a7861e800f0df40aa830b000e3f940838101020609b41e4836c800f055413e837d061614fc13c8b13147a05540af83f7036209e41be853f078a01e41e180d9066a06d41eb827708ae111463580070f9e418219ac3a705dd06c651e83f703610c2e1be81550c26057c1fb824b88b2195a0afc26d02a9004e3098077002609641fb833480271d74009844f0a0505561be8155062a057c12582790a7e2ea41eb83e316f60d5c1b68b9d16c22d541dd8b89171e076c671424b82aa057c1be861307ee164c1f1837d1695057e133815482b340b4407415586fa05541e183c5077a0c2c140824b04f214fc5c98a7d02b20dd40a78ddd167e00b40af415986fa29f45c983bd07860f5c0ac8b1306d600dc1a78fad0d56147a1fbc60707ed0c2e0aa83bd078a0f0c1be83d704b21dd412582790a7e2e4c53e8b3f02b2053c0afc0e3147a352c01281ff16aa2b5406c8fb500fe073401a84a119160b6c16a8bb5171216c4803415994fa2e4c0718b3f02be0a3405b81d500ea2ecc33281590976132435e8b2506150cc65df8238849705541de83c507a2352c1bc415586fa055448081b186da2d840ed840682ab0df412d859d02aa09e429f8b9d172629f459f80e305b2074c0af814f03fe07045aa81ef01b2009403f84a1201e2b520afcb3f14fa0d5c1468b130bbe03ec0af4155836205541be859d04ca096c16f82630b26396c0e38be70f29) (q (ReplayFast.packedGroup 6 0x29dc0be8b7b01ca070c5a782b716ea129403180c5141615b42ba8b7d0c7a07440bc8b7300a2327424a8dc3015210045b782c10cc22d7c5b6417981b6070c5a781c715fa004c53b817d16f615b45be81d10ac205dc59381db006e0adc07e807f16ea0fbc07284a500e2322c5788c490cce0b4c23d8b870dca1e545bb84d30986175c5bf401381b6071c57e830500262c9c0bc836588b22dea182c20301b6071c57e81c3169e03f403f81b5056e2dd422884590a122dec71a812a80271164009412b80c6114413b8b7316b20fbc02184f3153a1b3434e8c2b0ca21054119812a80272dec06d8175152e076c0e18b4f038e0adc5ba8085141605c4009883508a209f45b98b6f02de0c142f4830116fe0d9432c8b7d0ae201a42ee404b8c7a125402542b7888a036c1c78afd183601340e384af14ee0dd40ba80c5072a076c6928bd7056e083a1caca7708821e9a1c7ca7702fa11045bd437581b60314505837515fa05f41cc437582ea12bc0e384951796076c21a87a6854311445b940db81b62dcc22882a086e303844388092854329dc15082ef96f61e9c0be877915f90a8606d8221889a2dca06dcac10902010420584cb05de088406d82a101162ddc24c83f1082200242778027003205d43b4815102462bf2150c2ff14ee0174240804101c201f40ba82d5050e2bc432f86670cc2158433586e50f4a1be426881b5055230c462081cb16e21c042f640db85de29dc56086c901b508861778a7716de2b041e284810cda1b6c37186f9012a2a9415482ad16b22dfc5b6822111960bd41508b770b421caa187c0b3164d0bbe5608459088a2dec6c18b7485ab12a42538b7f12d62df2127c4810b1105ce004814e81eb00240a840db8cce2a62067c4811ebe1e92062c39b01e229dc1b88b7b0182036c1278b73019e02f4062817301861ea45b780f114ee03d45bc8a9b1c16197433382a905620ab436b86e516b22db46488d6b16fe16842dc8a9f16ed093e06780bd018a05cc06187a916de03c453b824f05de382a145c4a316ed036e0ba87a702fa0c3a067c0bd018a05cc06187a916de03c453b807d00ba154407a8b7901b611e423e848116ee2dcc7f085450b422d3c0678b7f09520b6c2f4824f1536197437a86f70bb6073c603424f81e229dc1b88b7b02ea1e9c0be837515f9033e23c817301ea2de423e8b7709022dcc2a28b4f1fc216842a080bd018a030c3d48b6f01e229dc20d85af16da0b5415680cf051631b4127437581820dd2067ca0b071a0e3c5b88fb5019d0dc60b980c5198d05ce07a8b7916fa0dc42b18b7b02e60c4e2208b7482e7030406180c501ea2de45be8795158203c453b803501e62dbc1ca8b77062613340b98b7f05b62b8c5bc848116e62dbc177c2a905620ab45ac82ef16d90c4e1ca8b770182030c06280f516f21e54560807d01e229dc02e80f316de0c4c15482b1055a2d645b688cb16fe15545d243138182030c0628795158203c453b83130df10e5607a8b7901e62dbc06080c3018a1e5456080f114ee129c1f9847d072a329433483bb8dae117a1cac0f516f211f406182a905620ab45ac8b6d1ad6168423083c50db50dc65be839516ea03ac56080f107760dc45bb43bb81e229dc01a83bb01ea2de42538af102e703cc5b780f114ee01f403180f516f2129c06d80c5018211e4240841b16e62db41fc82d508ee16840b986b3188a1ad4330867310be2a6c0e88b2702ea2c845a74173855a0b5403182891b9e08645ac8a85078a05cc0e881d5169e0424593441b88f2120461483f916e50eee5bf83bb00fa018c07a8b79094e036c16d8c430dc61b7c33086f7184e03c40ea8b4f14ee2c9c54d817516c1100653b909b16b10f267f18b76878b198454c43bb81e62dba1cac395073703ac5604399886a2dea1cac0f516f22df425380f114ee00d4578848106ef10dc5b9437194ee00d407a8b79094e40d20c8cb4f03222c9a132c26516d90db62a28b4e864f382c04a82a9055a2d644658b6c861f0dd457e42f783920a0c73f41a9835a0a5c0d442bf861e08a2089cad30cf22b8465e8112850b002446482bf06da106c142892710fe257c193891307b61c4c6b383a711ee067c58142bf86e20afc1428927064e244c4c4839511ee0ebc3128db3130e0ddc17b439593020e544c382391eba08e4193891306660e641cf4395864e244c15f80b506e30afc1b6832712260dc44c3816b06ef08bc15f87e9130200244648e4d09ce13a4557437193120c9c4898285124e3c8447b83330ba23c3c6d98641074e15441cf8d7f050630ba15fc285124e227415f830313110afe14283dd124d06a6646874a82630d8419681a91e8e0afc098436d86da0e9c1938913050a249c70a83af11ed0db614283db124d0c9e1428f73124d0a16193891306ee0db41dd825d06e223dc1cd82390c4a0e5212ecd6d052e3e6c38382850746130c5e7825c87770eec1cdc39b10fe00241e288c887770ddc193891306da0e6c10b8987131224f44bc84cd077615a41d083a30aa2183c14187271b19085e2e382971f361c1c2618217179e25121ddc19f07360024464887f127a26244bc8f4f1ace06e428c895f022a36821cdc1ef04060db419389131d5206b4307840686db26041938913077e0ddc1b685c7052e0e6c3b7800486db0dc447b8625074e0f22193c32712be) (ReplayFast.packedGroup 6 0x6145bc8425005a1de459381f10ade153a0f8c17316f606845b9802d0ac2004c2878d130da21b140d2cbbf0a6506160b98b7b03422dcc067802d0ac2129411080e10202133c53b86e3030a316c7dd8b26834306842248b78834310dc5ba80cf002603140d281a10dc619840f88b7705162b0454d838e8517123c23141a1886e2dd40b98b7b005a1584009845114ee06845608a9b0cc61b145df839b0a650936067815283e305cc5bd8c5b07363eda0d2c4ef16ea114453b80e5034a05cc5bd81a1058a2b020e0c0131536199c372865f0cd603740168561099e12a42518b7f16ee022c19382d516dd06860678a8916f20314231802d0ac203940d041a5834a1b8a0b9c02d0a6e033c29e81728203033c0168561002608848188c8f18a5033e0678100834311e4247828b099d03d65b6842b16dd033e07a80cf16e606d401681c103e2080c5a78329002607340d0856f0ae62df45bd8c230d121a547fe41a194ee037402e807d16f2068407f84a5086e2dd20d0ca770026197454d40ff839a004c34386930dee30ec0d082d3076a0d5c1c683cb16e103d615080cf819e02a607080dd01522de2067c1b5005a158407a8b7b01fe11542218b7916ea129406740ff836a004c53b87030ae62de207ac32901ea143c5ba81c1008206d45a781cd01fe093423c80931a1a19a2126cb4f005a080c02081b500260934049866d0cd21a2c3498c3b034207f47048832849b12040c1c43d16f103d60da801303822d3c0e6824c80ab15bc5be402d8026015407a8b73030600b40da83bb08f21234560804101520f1e54d80dd1a590eee02a8183096e031426f424b91660f1a016c18300aa0314016848d08c500b6125802d071f29dc0a9c07b02e500b607a8b7300aa10f45ba8ac100262a6c32e86cb08a62dec5478b7d0cbe19ac0c184b7018a00b45ac84df08f2382c04a8cc116de077c3d7402d80aa004c0c184b704960314029800902a6137c016847904920aa470541838496060c0c28a7701ea2dcc5bb83f100aa004c21e8b7509560e3c5608a9b08fe0eec32e438f838e01341258bd703072ddc02a8013018a2c9c229843d08ae2dec5ba8a770a1e060c1538ac108c611e4597419994ee004c039418381ea2dcc00981b50f8604060e38ac081eb112402ac24b08022dcc02a81990202060c07a4199964e2de40cc8b7b08222df42008b73002610545ba850f08a229dc4378be311fe2d3c2a28b77165e0a9c23c838e8837132406c441588020dda0b0c6cb0d0e10a4008816088230ca45bc84a703322dec2b1841514ee106c208441583322dec2868b790ac6004c20a44118026104220dc50d03aa1bbc2ac441181ca197403a440196f210445be84a703322dec2b18013018a1004593850d083607545a781c103b2083c2ac81950de629dc3309030883710445be819916f62de42008b270a1a158c0098c2317c6198c8188a77082b06544244401849603140c181db030a083c2008a76882306645bd824b018a077c20881952026144410a441187fa2de20c2c1010092061407a41a594ee004c66e419983320692110c0c508f212042318ac0834b2de411081a508b229da0d2c013018a017407290310cba1a1c34984011992083c5be81cb03b607640ee84a7164e2d3c5b880ff1876309c1da81a48803004c0da81c70e062b021fec01314ee40c432e86d70f3a2ddc1ccc4c11989092e12583991b550f260af83c88733092c5bd839916f213bc20e8451086e29dc5ba838f058b0b141cdc50f06531de459342c580262a6c33186c50cba1a1c153852f16ee158c5be87790a8a0b14593424b87322de427784ff09fa2dcc125847907fa004c01d90310cbe1a741948312849713fc5b9839916f213bc009844116ea0fbc200824b14ee00ec1cd9030849713f4125440189fe2dcc240838e87fb092c53b43c5a06211ec1f8839b96a6197a1ccc44908a636aa1cac45316f50e3e2578ac086eb212c29842ef887a2dd2162c8ff169d0ade28782a7a0ba2a6a0bccbbf0a6102de2298dae802702dc53b801305dd04fe004803f02e1036e17a8b6c8027004c2298b78816f004c22b8b788153115c53b40138026036c0ba80c5141602a409f821114ee0a9c0ba80c5002602a409f820d02f202bc05b864907ae282c06d821105522f2c16382c516de3fd4200413f8026036c0ba82b71aa21a8c09f80090a2e053c57e42b783b62c9c00980db02ea29dc3d381770aea2bf42578c1b0e4614dc0a741798152004c06d8175018a282c0fb821114ee05e4153cc1b1d6a2bf400d817702da2c9a0bcca0b018a05d406d8013015207dc1088a7701ca19241eb82b716ea129403182c717962d6416082c502f108466a88ccb0d4502a600982b716ea018c06d8175018a083c10881cb03b2077c0ee83d7169e2df45b8807f01521a8c69182a90ffe2dba054c2b716ea03140ba8013041e076c59381d9169e01fc0e58be7042232d403180db14ee05dc57e84af1a7a11e45b78ba50bca2dfa009c2b716ea129403180db02ea031450581c703862bf45a7801314ee05dc0be8037164e2dec0ed80a9042a0dd4182817107ee0a9a1bac17503b607445be8d4f021a0ff2182c3d714ee039403f8a0b060a3ed469c8b7116de0b6485a430580a2031464e849516b2381c6e182c102f32dbc60f8b6c8153036c0e38afd0026))) (q (q (ReplayFast.packedGroup 6 0xa8202bc04f16fa02fc5a7805b15822dec22e80c500ae2de425b848d087a2dd402a81b52096036a02ac50b005a2bf40098a89177e2dcc2798375151d013e0168afd00b62b045bd8013009e11e4246848f16f22dcc0528a772062197c34e8fb316ea01541fe40a5809e016c56080a50146123c5b9848d16f211e45bd808b005a2bf42228b751f661b0c3658fbb164e07a40c4813f17b90296016805b1582013c2478b73018a2bf405f8b4f01fa11e42468b79015602940da801316f633ec3418663206229dc34286c91f6611145ba40ab805a2bf45bd8013003e011c53b90310cbe1a747d98d0f16e9013e0168afd017e2d3c07e805b15822dec00980c501ea2dcc02780ab01d206d453b8cfb0ba619f40578d0c809f00b457e80f516e6010c05f8b4f01fa01fc02d8ac1002603141548107003e011c0278f1514ee2d642d0805d05c20b4c1488b6d043a0a2435986610ca640c41f782ef16f1041e07a8b730a8200b457e80bf169e03f402d8ac116f6004c0628a0b014e06d467d867d0d26041c5338893034602bc0e681cf0cfe2c9c5b88a7706ce3332083c541141601a40ef8571080d03d6260805b158203145058e071fc201a40ef85710abd02fe0a5805b1582070c07a805b1582117405f8b7900ae2dec0168afd002635442478b730a1213cc03d87f881eb02fc5bc8b7b036a117402b802d15fa158c2538013024e2c9c286813c80af29dc0728056817f016c560845d018a282c25b848d0a8a2df405f81b51aa2029c7248a7700ae007c071847716de171c69c8bcd1a1502fe0168da100b62b045bd8afd017e2a245b98bbf09e621d205fc05b03862b0202dc08b002602fc53b8a9b00b603d45a7405b817e117402d814a817f02fc21f80bf097e2dec0168afd16f200440da81b7169e049c593814b01c2129c2868106817f115c5ba8b7b005a2bf40098b79002206d40db8b4f024e2c9c2a28b7d0ac602fa0a5c54516f902fe28780bf0dce0692093c54517ba364c5ec405b94ee037402bcb7b16ee022c0168afd14ee00dc02e8013018a015c5bc8563094e01bc32e86630d961a1c3628a91164e049c02d8b7309e62a3c2978b751b42076c06c82d30aae01243da86f6824f1b2c2b18b77002612fc2618b7516fe142c64d85970c6214ca02dc05714ee2dec5bc802d15fa004c01b806f0cba1bbc3658563094e31fc21b8b750a1610b42ac81d71bf1015e5bd802d15fa29dc01b801300de1974365844916e62a3c177403da0ba01ba008c03d16de061453b81530022015c00986fb05520ab4132403d84e200460c2801114ee004c37d4011829629dc0168afd024e03ec59380fd169e078400880f916f2038401e808d0026031466087af00de197432f86cb0cd6377c5bb84bf09822dd45be805b0a1602cc5bd412782a600b457e803d011a01f400980c502be2dec0b983f9030a29dc02e83c715361bec23c865d0cbe0aa46158129024e13bc278833f03222dd465d8b59029633041a0823504620ba4326831b07ea108c00e876d171e0dac0d0861b0bf5068642a81fb10f9064621b8152830b11440a9417382be2de4070802d15fa00f40098b7708fa024c33686810252054c009802d15fa00f45bc8b7b16ee11f41e38a7701c2024c33786e50946133c28d8b5d08722dd20afc44d02a72de45b987a50cda1a04009870314ee00b457e803d02a62dec0af812702e6110c5ba41738f4a19b43638c5b0cd2120403e806307de0594209864d046636ea0afc02d15fa03ec07e819082a71e94336868101c213cc67d8011049d0536252848106e1052e53b8b5900263cbc5b7410780fa00b457e8013018a03ec0ea86cf05a62b8207ac02d15fa06dc07e865d0cbe1a4c33580f5034504060168afd169e06dc53b80dd00262dcc38185d3072a2de207ac02d15fa06dc06281d1039e2df45b884c10f661e7c07a40db805a2bf407e84b10a161bc2067ca8f1e4a33ea024c437009101968188c8f02bd01265b98b790ac2004c222804880ab2dcc5bc85610026012653b90310cce1b941e4402d865206845b9817316f600b4009804902062d3c0328a770076033c5bc81990cba1a1c6118054819f019453b804902a62dd40d08b73020212a43ed8b7e80cb01240b981a1020e1404126404983422dcc0b980cf005a031450580db16fa15c40ef856f16f208840248a770382040456084a91dae118c5bf8723058e1c5c840839100c9012602481950012052a06dc0db169e05cc5bd80cf005a1584009850d18461a445f186ed0cc614bc277838f03422dcc067802d002603148188a9b16f22b042bb8ed708c61c8c83f40db80be06845b9817316f6033c0c28b7d0a1a07546a58dab029a065453b80db16f2129c08040db819e352c0d081731b5605340ca8a77005a08241c681d902a62dd42b08013018a282c25c857715c20b4c06d8cd3179a2b0403e8a9b01ba197425686eb16ee12d41ff848b1f5e2dfa06dc2d3005a1584009804d00a62b045ac807d1536037432e86eb18da12d46e880db16fd06160d08173019e15142a18e3f16ee14040a681a116e600b42b0856f032a2de40d88a76829b053c0a6805317c1054e0b98b7b005a1584009815309de1de4593850f1fe61b9c3658687017e3edc47f8b7d06da2dda0a9c185019e00b40b981a1084a13640a9845a830b031406784631582) (ReplayFast.packedGroup 6 0xbe0cf8ee0805b204c76c881a8037028c17b871e8027038c6e78039192d0046068809a800300041bb802d15fa006c5bd84f30026004453b804716ee000401b83c50305006e220800080231114000c02d15fa004c000801b002200bc0c4844b16e611545bd850909e620f2017ca77005a2bf401b801b008e2ddc5ba801320bd004600d8b75008e2ddc0168afd00262de47db86d50cce004453b803718ad00460238b7700362dd4017802d15fa06d40088ac103862d3c07e8b79010611640958b7a805f006c0008b75008e2ddc0168afd002600bc5bc804917b229dc01b80e5007901260178b79003600040ed8b75008e2ddc0628a0b0ac201240c482111582038423e8bd0809300bc5bc804716ee2dd4255804f14ed00be00d800116ea011c5bb802d15fa004c01785610ae62dec0248ccf031229dc1538ac11f6e2a243688b730d8a3752024c0011416012c017856f16fa15cc5bd801b00022dd40238b770026062453b82a700aa2b02017c01b0002076c0238b7716ea00b457e8013018a2f641078a77031a2dec1538ac11f6e2a243688b730d8a13cc0bc401b8002076c5ba802f16f6142c5be8051003635045bc401b96ea000400d805117b229dc0238b77002600b457e803701ca01bc32e86d700922dcc02b8ac112da11e4550405796ea011c5bb847d154101465ba802f16f6142c5be801b0002076c0238b770956282c2b0856f16f2013c53b818902e2012e1fb804a809f011c5bb802d15fa004c01b80e500ca01bc5b986670dca133c23c847d12da2b02025c04716c21532017c01b0002076c01680c501660634013810d021604fc089401b8002076c0168afd002606d40258a77006e006c05980a5009e04345a784070ada15cc5be8b7903a203947c2401b809629dc0da800116ea2dec2858b7d005e006c64381fd0002076c02d8d4115822de4028804916e500be5ba8b7b0a162df4025800103b6282c017805703f605c45b083f7080d015e00081db008e015c39980879b96153202bc00103b603140258b7516f6142c5be802f042a29dc0168afd006e06d40238b7707e6018c041801302ce015c02d8ac1010a070c5a780fd1a822de422d80e507f601bc213803280b700040ed805a80af2dd45bd850b16fa06d400081db00ae2b0402dcd410021015e02381c30a9900be0da800103b600b450581fd0ade15c40b8816d0022116c1fb802f1582164c31e84950845012e0da800103b62dd40168a0b031205c40b683f71812009c017803f152e41ec22c8b7b0a162df42b88aa700ae00440258ac080af2dec00081db02da03e40238b7716ea0fcc0318083005a2bf40098b73008633ec2798683177a211c408865516b208cc420400196ea2c9c02b80010a1e0d92000c001164e011c5bb8b751f6e00b457e80fb008e2ddc1f984ab0026031436686d10db22f8c2308163189e23fc81e835716fa2d3c5b880870efa31dc3c14057964e2dd40238b77005a2bf40098a77006e015c02d8fb680af29dc0008b2716ea143c5bd802d15fa00dc0238b7716ea004c2298b7901ca01bc32e86d7154101260238b77002640c432e86d70f3900060168afd164e03ec0238b7716ea12ac009800116f201245b9805716fa017e0ef856f1a81016e36886d517c6199c3cd8f7480932c9c0008b7916ea0124560805b089629da02dc04716ee004c22382b716f50126593800116f211e40238b7716ea12ac0168afd0026282c54481c3169e07340248b6f089629dc01b80e300b6111c5bd405b8a1e01bc0b0865c809301442498d39179a3cac226844b0339000623c802d15fa03ec0238b7716ea0fcc03180830026031423e847b15822dcc028896d1c0e25340da8b4f039a012407280e714ee2dbc22782bd05862dec5b68b590a1e000410e8d06809307340168afd01f632240e6802d15fa03ec0238b7716ea12ac031808300263dd4627850f16fa2dec0ef844f14ee00dc037830501fe1972023c04708a6011c5bc8313002601245b9805f14ee40c433386e50cba1b2c33080e500ba016c560804702ca02a459380b3009e076c00d8b4f00fe02ac0e88b7d0982331a055c4a50116031462e82d301b2130c5bf829b0bae0b6c5b6869716de11e46f840a9894a011c052801300922dcc02f8a7720621974343866101ca01740628c4f16fa15141708b4f05a601fc0e68c5c814b00b457e80f901f60c3a02fc459008d016e016804700922bf402d8b4f036e004422a810080b701f4023802d15fa004c0278b2701f615145be81d500b629a4169805f16ea153c28980a90d9d017e21d804680b7011c0278b270a8a2df40ea802d15fa03ec02f807d00922dcc0218013018a2de4070805b094e2dd425f8ae108860b4c60e819880b7129402bcc4f0a261a4436a8d12809f04240594049889a011e02b80a5008e10e45b94047808e06d405f8b4f009e2df40e8802d15fa03f45bd801319f6343433e4047814a016c5608057008e013c5be8b7b005a2bf400980c5014e12342478b7916e6158c27980ab0a5e14340248bd9164d02ae2b184a7008e03140538479005a2bf437386e90d0e1b8c54884cf164e039c6a38b6e814b016c5608057008e013c5be8b7b005a2bf40628b750a1602940538479091a123c5bc8b73153a41247d940a5809e2df45bd8b7500ae00b457e80bf169e03f400981b5019e)) (q (ReplayFast.packedGroup 6 0x294c5478a64848b177426580b305fa096c5df82511dd20a12106c4d50546136c02f85dd0076076426580b301b2072c224843d08a6065410b820d066228c210bc5dd066226aa106c0e300e219743658215041a27e44fd8a01151e280a10aca43148a29245478a4a841b038c16c8221041a28742588a1e841b038c03886650d7a095c2f5826883b3180468e41a1846a229a0cac189133e01144c9418d8bfe18ec23685ba807709d401d84491469021e16b8c2d1f5900ee4cd803b04c6000421e80b31446038c520908d146d00ee0598263087a17f43018a231336000451b80e300760fbc7d684530cba197c51e86cb151e28fc688836f1466021c7238a1919e21f1c1ac80f9178a276a043ca3d133602cc51180e30c0228e4296850f010e276a0c4c03b007227e2059c63b01660624138892e831309ec05980890c7617fc04585c10c062e140428019005218541248a19136e27d415c82af182a1d5a096ca651426423452c40f397fa04b2059c189016605d42fe86030c2609ec03d826704e2266c00089f5043600e4039865d187203cc5198cab04c2276c0c687791b9628f40d083a10bc614747a940f381e617fc176879f049e31d469d835712a638842ee82e514810626059820903e617f41f183e702ea180c3008a3302f6266c1338271195600044fa821b007201cc32e8c3904c2276c6e5840682f706242228459032a276c51b8a3d0a1e0682059c0b302f60f9c0b6417b81e6076410640b381e609f4122827b04ce09c40ec899b000227d410a80b3147a05ec072cbbf009102ce01c844108a611342b682c5146e28ec51a8a3f0a2603941f789db042e03e4059417b8c6e18ec0bd817d13b61de40aa42458c260f9c12241d98c02077c0ec8548848b080c288824485df17fc31d8ac685d3180428a42d59c4e27320b6c6370c2618ec30a816c858f177411c8a40858b114c2268441146e28ec2cd8a34858726544d0859913550af62e480a308d2105c24e411f823e36fa120c5d50c42190c2f5864103ae09042f682e304390ade79d803d056b07fc17042ad81be0ac418342a784d628f2150c59504910a6e19c8cde852325cc2108dbe801f0da4007428b91ea013c6dd428991de225c3b9896e84cb244411a88a484bb166400042558c2601a4422424f83ba3b3a126cbbf050908f65df891c83d307a4718407d80fa2fd2119c07d0ce1003603e800c846301f461a422180fa322a10ec07d1f8d085e03e8d48842301f46fe41f180fa1faa0f4c07d0ca102ee03e80ba83c301f437b41cd80fa317200ac07d002906860d08a3c838b25d4714889683830e2402441b3899233120d8c035184106960d282af0562285a0d2c9f1055a27ca0d0c58d1395066633a834d19fd063e004803e830b0b742e780108307220c2e888808093215403e885b001200b40248725050a0f346fc857d0c423ba42cf8b511dba09542f64159881e043e43b8590821b17cc18e85f701a310346e28db2816b0eb4086401b822a006a024c85b10aa38a440780b510b201242e48b1480d730945a186408093215405a88590afe01ac0248801001200b441d8e99108e214431180d0816b0024016885510b601244008e29101e3dcc08780b510763a6442384e51c9a08bc0b5404990aa216c7b9810f001200b41eb804910b206a40ac8c83105238541d3858e82f322bc432808f110d0206347863c80fb2efc03e407f82661eec66f803280fb01f46af874080fb05e43af807f0f4601f40408d790fe905e60c1807f03520612041ce4103be0de203fc179067e0ad403f8bc9010501fe31d86130f7a063c3a080830c9201fc03e8d771c1a1dfa0c8c5c7052e0bea0c7c203010506163f785a90fe9060e00481830efd020e041817980121dfa041c08302f21d7a041c7d5010601f404087f51ac21eac0c28d8d0fdd061603f8081016a31f43cb41838e6a1e5a0bcc07d0102368c3f0417386fa041a0b8c9cf139217a44e9416d829e145c0aa4165807e006456c412b8256036a0b1c08901160324065907282c329ac0afcc8505a1056e01987bb202905564e5863c82a7077c20d414d977e225a0a5c5430389050e104802c827b1334774413180120402095cbe9019d049e3198eb10509011e0d68046815302a40e18ad2822700241c5410f90623b64417410d87b231bc17f822f1fa20b2a054c1d9015101565c28054804f009c09840e181c2377a085c10f02a9041e08881b282032efc46640ff8192050a020c0410299033601c80cd061503d61be8d6281d3097410b40db977e2312068c6410137154404d406d862a0f5c75183bd06fa0b7c1f68e5b0c92070c07581d9041e063c5df81750f9a1774154823916ca2e545cf82d900da09b453f40cf921e3b6448540c5875a24aa05fc89f0b9e2282057c0dd1bb630ca055c80f110e048c44a40a9838629ba052c88b0d1a2434418815b11a9026e6bf845d0b49013e027888880df39d44c24065983214ec428853710a6154c60c853b0a6e146403288530aca13d46388115001200b40ac834880cb306429d885100ca01ac55d4065983214ec29b88530a32171c2b284cb09ea10745f9405b910e22541c38be480af371c4c140558fbe0e7a028c63d0c060e7a027c23d11e9012e1688fdf01420a4c0194049835a17447a48c2505061174023c6dd074900f614783bf0745) (ReplayFast.packedGroup 6 0x11040b789a6808300ec4d28073133e00b4037898f0c2618540a781b5134201040e3898c80df00b403e851900de3614810406f80de01f60168073133e184c4d384f300c32efc4b24043977e37ea016c073133e04644c78043005a00ec4d280f9134611ec1f88063132a01844cd82750336062c4c989a71322086c27980fb00f904660168117832e266a016c03b134a01cc4cf80f9134611ec1f884a30c76125c0498063132a0b5c073899b04ea06544c9802d0272263a016c21b00c2184c30a8117115222ac016905b115a04640f4823107720f3a08bc0e50246045c03e4139932600ec4d28073133e268c23d83f10c76125c04980e70166184c30a814f095e06d4168898d0b120ac444788031e26221207cc03b00e62b0c07c806f8076413c0598063050201cc4cf844100de268207cc0f9012600ec4d285e91356391c4cb904f13260aac0598063050226546768357017204e207cd04f1326024c01d89a50bd226ac723899701ce0f5c05c86ae81c702cc31b906707d901ce827803b1516024c03180b30c260a042268437134e268403982c301c603e40be850f02d205bc4c8830303b604fc41a417d934e18542c6805f131d05a605986130c76143c2858f41132226a407581db02bb1c5c16540f9934e02cc4c980930c2618ec168898d05623d02071c063016610dc4d0844d0502269c071858d032e263a071c9a70a1e062c4c8407380c610dc4d089951326086c049905119661ab44c686d500e5024e01d80b31456266481d80631412024c0718a23032e0392071c0b3139200ec515899900c6282481d80f9177e038c30986150166288c1c483dd1fa904a6309904112b1038e5df803b016628ac4cc8063141240ec04981fd03f6038c1ee892081c702cc51181b5006e038c32f8c2b0316276407d8129025a066c516412d8a361632082c6130a4103e604980e481df14742c6409381c6197c335865d00ba02cc0ba8a23012627240be8177145a27640c980ef01d6316451282e3001a28bc7f58cc90ada0df477a40ef816627a44e489b5036e1e942268a26812705d405986130c2a39f40a781b501de26d401a87a50126289c23c8b1c81df05d4309861500ed038e05986130c2a0a1c5138d43153201c403a89f3136a00dc0ba89c91446066473e814f01462c72037c40b084a066c22d40638076018c0374077838e053a037c26b1475018e1358263016600ec031903b00de2edc51189f5143201dc0098a41017316842ee406f977e27d46a186670dca00e40598a2304b2096c2ff863b050a0b1c002806f017217a4520876b09920ba205cc61312ca02e44c2406f8bfe18ec30a82a9020a044406f830300dd037e30a81a1124902e657180b90da6134204ac9850c2618ec30a8fd70eee28d424f840280ef00e430a85e902020b6c3098ae31f5a08d4333898512ae1b9430c8d95188501ce8228ff11345014605981a5136a26bc15589b28077114c300809500ee014401d80731402112421e8a5101be0a9c50840df807202cc5168fad0cba1b2c52b83ef0cc2038c02e82d7019a084c108835714c603e46888a610962079c0e68d1302ba277a06ecbbf113101ce126843d00ee014401d80b30bfe184c31d86150892065467c80dd0576078c079824b00e619743658bbf1dba0ea416882cb01de2a4c179829d0b76061412840dd8076014403b8449032a33e426584dd01ba07ac3d081d9053a0b4c5df863b0bfe16f405982391462281451082ab1dd22b8a06ec4dd00ee014405985ff0c761ecc2de8257177e038c11c8a3080ef01dc3008095896e12ec2a34077887a112401d805119f226ac133806384d6266a02fc1970049014602f81d900a218dc01d80b3087a114c26c8187032a018c06e8077140628bc52c82d9012a072c0e981cf09ae27844f68dcb20662d8204ac0b3145e038c038866104420cd42598a5d14ca391c2ee8095143d01de05981d700ee289c5278a5101c60b64258850b046503760598a25042a038c6a940778166075c03b8a2d14ae038c16c84b1044101de0eb805d016601dc038865d0d962a3c51489fb05b208b42568a5b14aa391c2ee8a1d012b168400940778166038c06e8a29095e142c2c689c880c702cc4cc899f133a269c4d089a905b2142c03184b1151e075c2c68c5b039a263c06f84af1319014602f8051170601dc04a899d135218fc4d54095807611240ca843d08a62e0c03b809515260374038865d0d96085412882e703e208b41358a3e812b18042a34051807602cc31d805105a20b2c0778491152606342fe805f0bba00ec05984d5087a085c04a825701c609145184095951a089c5db826b02d21d42028c4790c6e017c01d86030c761354106805107421dac26d8449087a114c0ca8095195e085a04ac0b30c2602545138a29145a28bc51884b30a160aec5a4409581c601c432e865f0d9619ac10a825105b208b450180e3012a26f40968a93031a2fda116c1d7096a0882106c5ff041a18041164267933e26844c98213132907c606e80710cba1984365821504ce296450684b503e1099e02e84b3211a07840eb8a12848b02cc5138a2913e6084c50440dd8166038c06e89b4841b017c05985dd041a091417882a50432112421e821704ae038c5138a291462315450442578bba00ec224843d08a60654038865d0d960cc4128ca5b14c6)))) (q (q (q (ReplayFast.packedGroup 6 0x146431a8285006e05fc1454039800200246ce804d05f100de14488c28053028c2e4841d1f16136426a8d9d057a0f040418133034e05840194013883a2e8420e80131f16063c0008aa30026192c31e401988a623ca009cbbf0b8a00241428013003200a401b8e29131500de78e8036805324944948815114d00662e285c900120df457d803f020e00a40448019200a0ae41248b5a80271724004841d0ec2004c4468ba1007d004e1ed85c50b920a1405f889f11360e9c0098333129d004e2e485c5113e0a1444b862711360024443888b0642004a01bc985102a040201ac2ab072500be2e88862805b17cc32140258baa0a12011c3db005e06e2009cadb0cee36f2006c0011781000e1048713023a0122000c00100f60034001861304fe11141368a41146e0974421400d80021164000827f1479000e001827f0001000e000861300062e6c000807b147a184c13c4003800628ec0598a230b9a000431b86130c761854222845908a228dc61f8a3d0af228d4078817b0e2e154450c8cd10092360c4db802504ee05544fa82cb055602aa001c457000302cc309803b012600b402e903b007200040018175070201d432e819b031600341808013020a00d401b8ab5004500de52f89df14c2129c0ea81e0806b00ec031802d000600041c481970316024c01c800d0606004c1c08175020a00d401b81df0c0201040d98cc5080e3a2c0e181b5047202bc4df404183be0bbc2af40138002000c0c5819b032e0e241c08175007200b4031803b172200d45df8012806b02cc81d89c502e227043ad82d48027024c01c803b00c600b4000800302ea066c0c5800d0ac207f430a80130bd22e440fa8207060602cc81d80750cc61b143098387008200d429a4041816618ec531827502b900d600181fd025213cc55f8284802702cc81d8a0f13ba389c1ed400d8002000c0cd8197071200ec3098615047a00344e78a5f025a03bc7ea81fd1241003601d800100060e041c48613047a062c0cd8197005a02cc81d817500ea199435e86630d8a00e404980630bd2004c01a81fd03f21c24006830705a60b5c3f989c5142a28444ea84c70a42054c096901f0a6500d63098615177e229c7ea871311b9004e30a8bbf124a3cf4453400d977e037a001c001005a024c031803b0c2618540018a0f0026273c0a7800d036a071c4ff869f1375004e049803b00c6000c5078001016600b481d86130c2a00dc38780710cba09d461c89ff019a0d5c089851707c207bc5238e43027e2772006c0b32076184c30a814f033206d40e382a900de26ea001c093007217a400080b3007600b481d805d00c609d401a80710cba30e40018a15140a0b5c06683570226418c1f08a4d001a390c53289e303be04fa001c0b3207601c432f866b0cba1a4c3098615000627bc0098041138a330c0da814e802727bc3878051036a330c4d880eb0386279c07e8053140e02e4009405385ea054c50981d10345014630986150a2d000e059903b00e2199435e865d00ba184c30a82d700a6014400189af1386145c075808518721a4c0da81c313ca03f403989f105ea391c0a989fd140607442564073994e347c1ab89f707c2044a001c2d7187202cc81d805d019a414c1ab86290226418c1eb83e1060e0aa4155800303fe07bc0398a1b001a390c50f8feb13ad01ce17a871701b212840f08643001a073c4de81c313d9000e309863b0c2a145c00189c701d617847238afe80a30b5c03886650d7a197c3358051019a0ab41ab83d7022501463098615138601440da870d15962ab2028c08d01220384039805080a701c432f866b0cba30e405986130c2a053c0da80530d3e02440d280e100e7391c4fe40538c2618540a781c7135e086c066835702260f840294001807202cc01d802d2076024c03185fd0c06184c30a828100e628ec00085e905ae290403e80870cba197c343866b00ee28fc688836f02da06d404a8ddd038e15ac4db82a92005025631b863b02aa333c04a4077894e01da04ac0010bfa180c4ed837301f605dc6a683df1465021e01d8063012600b401c80b3050201cc51d903b0c6e18ec30a8a9900e20a1c4db8037146a0554226802480fb02cc31b863b07ae0fb46888a3f094e01dc32e86b7153201c418389b7006e0aa460d815480ef017461381e113d607545b089da80e702cc81d86370c0205d403a807307da28ec2f48a411a22038c2a340738cca1af411780b3207601cc30a800105ae0c1c03b807d182a229a03ec34f1e7e249203bc2851596248a039c65d187208bc180800100e60a1438c825280e730542fe86030c2a0f6c6dd83a7118e0dbc64188f480bf2efc49540538c2618540a786a9038e26b413089b88083184c30a89b100ee271201cc041016600ec016903b0126018c0398053006a01c4571866505b21af41ed830c806b18540c48037006a00e422689c300be26ba029c615055201f45df89851cea014a03ec615020227bc11a8985182a25fa039c275008101be01a8ddb1531014e30a8101130a014c0378773010d01be01b8e1880a736ec4c240418c2a0404059803b005a40ec04980630502000416b804102ea01d433286bd06120aa45df8985012a08643b98fd8808318dc31d804102aa2efc81040418c2618540298151029e15ac0e382a9036226da016c06f131e045c01686130082) (ReplayFast.packedGroup 6 0x41e5df8236820b2efc17540ff977e3f5207ecbbf1edd03ee5df883681f32efc3c040f7977e1dea079cbbf0fa103c65df897481df2efc47740e7977e2432071cbbf118503865df890281bf2efc49040cd977e24c205fcbbf11c102ee5df888e81732efc45740b7977e24d2059cbbf127d02be5df8918815b2efc4a040a5977e21b2051cbbf110502565df88a681272efc4524091977e228a044cbbf1175021e5df88e8810b2efc44a4083977e2282040cbbf111901f65df876080f72efc4be4079977e23c203acbbf120901ce5df888a80db2efc48b4067977e2352032cbbf121101665df879280a72efc4444049977e21aa023cbbf10d101065df8886807b2efc432401d977e21e200bcbbf10cd00465df887480070c645df8065002e011c00180110092220408e8713007900465df898b041201e2001cbbf000601943f88011003a08ec195401d977e011c440800910c608bc03a4011808e08bc18c8bbf12c63734440400380062efc02388810012218c008819f1d92012400e8c4a80072efc023800910c601cc5df8017003a011c44080650006218c02985f112c601243a1897280072efc0328017008e22041218003007b01b447c401186322efc0238011007a005c75188f911021c441028048807b2efc00b8ea311f2019401e804711021fc43ef80d91c96218c38881f3009100465df801f008e220403280110c92010412a897312c608243a18048802303545df897b008e22040328973080e0de427089630022047c71e80491bee218a023cbbf002e01943f88203035a25ec03d804706c2027c32d8cd910c6365c02c81450092258c5a38972808f2efc00b80650fe2019c0238f3b05262b12033c065002e06b401e82b500cd01ee0d681ff007a16541118067158a0b8479d4017977e005c03e800900f6218a03ec1fb177e005c4b1891500921d8c18c4017977e262c03e820312f6005c0098f17127d01f65df898b00f2192445e4065977e0024431889f006208d40328d6880f710845f4891480f325ec093897280cb00245df80651cbe220203bcbbf112200c2032cbbf00ca25ec01a88f910c6000e5df800280cb2efc2b08065077a01dc1bf8759002e185c1e1407782e601965df88f90ac208a4440897300ca002403b886280cb2efc03c896312e623e42b082291102227c032886317fe2f8400980490a5602b4352893e80cb2efc03c89630ac225cc47c82291102227c18f8433009200c411a8347022a262c009806500f624fc244850480f32efc2b0822909de0024148886280ef10cc0e0407380e625ea03acaf7009101ce148896280e33e4c06c4069977e3dcc48a4063977e23e42e888fa805f00bc080403586fa00d202ec28d06a5015e18b8a6b0fbe06bc1d140538a6e04d201bc07b0702059c0ce853d1a163a2c5778079066d00d61048106806313ec01b80530062018c27d4031809200c401a4037806e01f201ac87d023a01a2018c009006a00dc492887d118e00c4024811d0e263a9447a4031806a21f4463803100ae2564092841880af14ec4638037124a368408a8713068a23d418e811100ad00c63f18037124a01c401888c700ba00d443e8da500e200dc49287e30062231c02e8ea31d5d00c62728649129603dc29b8e9b006207dc59b40318062030c07f407180c6012401a834a80c700dc104892480af015c142403780a600dc031803510fa0174389802311e9017601a805c80c70e3401a887d0fba25dc1ed83b3076225bc00488c70aa6188c2b385690c82146407984a907ba368408d80e7022a02ec83881b8806f3dcc488403592de00d44928623006e018c4888071074e01ca038c1ad0fc619142a8874b1b12183c1d082f300e220843c640718ea611743a582831caa260a031c035070500de4b78035124a25dc03a8c78806b00d41eb807c806b00dc0fd8034806f00dc0048062806f00dc488800d0fc60fa41f58ab9050601c40cf8077057a08fa038c00d07d6028c2e4815f06c607bc10187e30b2a2b142034037840600da031c1fb118e012403184e512b21d144b740638092231c0318959024601a40d6806f856e3622031c20312ee24e44c2807100c6244201ac97700921f8c03784e5006a244415f81ad045201fe2048f1107a601fa01ac03512ed01f61018924806b0e0c01a88f510e625ba01ac7e3031e226c1c6837b118e0c8463781fb124a236401a83d880ef31f4463407587ae0e9c46c8073875e385447a407189ca01cc28c87870aa235fc22e84830816141c08a814700e101ce272850310120454038cbe9118d01be4ac800917d6231a034cbe91221018e4c287e300c6260c471896e80c706b414b81a9074607fc13987de806f00dc3f181ef035a00f40ff80d907ca1194382405d90fa045408e812510aa14e44ac40538012231a028cbbf131501062e48028803731bc5f4822f003500fe5df891e80030004040403b800201a201cc00119c900de00088b8805300045e44019800218f2009c41d1b3a00640e3800103ca0064009862d1b5e01940048e39083a14dc28c8afb199e139439b8029057e089457c8039016e020c24c81a708ca29cc3178285014a00dc1ad828a807317745df8113065d00a600080191b5e14dc20e8ca300520c9200cc0130c5a07946d7841d15f600e401d85c9003100ee6d7841d002600246ce8065022a)) (q (ReplayFast.packedGroup 6 0x45c353402f804e03a4015c02b0062000c01783330ba215fc79c828301a20e7c31183a7007100be001802b0ba200c42bf8e39184a190422e855101a2183c2a3402b800600ac5c5824c80030e2400040298aa2152a010c0311e7e020a00cc047024a0192007c03501b5002e004802700420064114803300a600c401e8145046a003c005810e801f00bc2a985670ad20b74266800e80430064010805d0032009c1158029017e03bc14c84cd1dc6148c037405d8032009c1158079005300c40298773006600a402e4035827e0402014c027003208a401a802901f101be0fd80e480bb00cc00c80310012092c071811317e20222019c019004100a66cf832d035a091c14d805d07490066014806f003201da014c009006200a40298033028d00a60148095006200ce79f8052805f04a401f4019835a00640178b8507420e9417985b50ea6156c3c6402f835a0a6c1238019004e183c196833b0a921534150855b011616d401983a30cb6080c0fe878d188200ba03bc0270b960062038c0090129014e01380090082014c03e801900de02ec0388035006202142078be503fa02aa038c1ad000609342ec862119523b34321406f804e171403b405380a6009c04280dd003202c405d80311d220532029c02700fa08a40108035835a139403f4021816200660d68019017a031c06480cb004200a453a40198032014c01a806f0c1e0e841d282f30f1901be2b88548806b156c3a9845d08e600d400140538032009c114806f00a611cc3a9854d09920482037cfc3074a0e8c306906880a7014c325406781b20b840ee8e8f0a91014e0f78404809f037476e80da807b04ec0d684e50a9a0a6c20484750fd900e61ed803e804f06b4013402f867a3c22013c02f040600840188027007a07240fe80390ea606ac720854908ba377430783ab074a39cc0014039805e080c010804f040200e2027c3a307420a3c307878d0ab6152201ec02f0406008404f8099007a156c027855d00e1013e01782030042027c01e8099007100f60d5854909d6056a01cc02f040632342ad835f0079009e1968361004e0e940ad828f09d61534237878c805f06b40278ea31c72014c1d38f55005e00e2029c04f035a0e84307806e809f06b43258019009e0e84307854d07321522027c02f035a00f414982c10392077401c87530a9a157c27584ed009d00e601c8002809f3ccc09b8bde807b000c0d683a50c1e153401cc45d006b1214126402f835a0a5c0ab803b0746022c23981910c9500b674a854c80470824000c15d002e080c0118011000200b40ae803502d100060008011802e0024008802f0081004600b801102ce00e2008c011040600240ae837d066217740b28b168073057402740118c9200e400840018406000400480b88023080c00080090172050400b8203002100b638981bf00a6023c05f4023802e002401e815d0046011c01a8160804705745f440178c92005c0a080f5077a0e9c004806b02ba2fa41a280fb0059005e0af800900d6057438983450692019c14c85f7063a17cc11780d100450006004800100d600040aa837d02ce005a031ceb70061005e2a88649002e00ec001401782ba16840318d750c8100460b38017017e014c047815d037d0006004815506fa154400083a702a605ac000c091001200c4000815d0406082c664812d1b0e067c0a581b900223acc052409182aa0df4004815d02da019c04883b7012505b6004855102aa0df40ae8f4502a73004048404f809e0d22000c15506fa002400085c51c7215440a9816700c619020a9c1530c8100060aa837d001200020aac15f0c920fb400483a702aa05ae1d3855102ba3d120b4cbe900e601d456f8046825b00f409681be80cf019c1a2416782ba1c4a0b0c713002d057e18a82ff001209340af80311dba3c64041415f9e3204020aec15d04060024104851682bb045464c840b0062050e55f824c805f00a42e2802e8173053c04a864902861d9c0a1806b0172010401e84cb0ae6205c6d5414381c602240a78095007a1d0c0a1415581c6188c0a98642805f00c40808863005e3d6a0a9c025020105460358e290081053e0358041028f38a4080414581b6038c1258566822f0f8c12740f78b8e058a035c101006203dc001802f049a188455f811700d6044a08bc5c90e3903de01882a901ee0934310857d0baa3ba42cf8b51182e17b417181d7022e087209fc4cd017104e61268f1b01d1015e14b87cd12a6015a08bc3a7075a39bc04983d5012102d605a8046810f021c1db8064820f3ce4018406786420c7c03340b39d3e05aa034c3a706660e941ec819f009203fc0de40519b760932011c7cd0007008c00180130165000e0288031022e399c0018c6100d2008c08385510e99045e0018c61156a23b47b98e65022e0142083ce510c46041c320411787b60e9c581819f049a06ec55f84811dd1008e72c813f1cce008c09c88ec80470024001813f18c2399c43181171ee6008c732413f827e000c0348c60827f04fc4768003156a318209fc00318c2338470a41399c9e0c6209acbbf205d00c65df8030804b2efc0124133977e0992096cbbf02f104a65df81c482472efc0c140c5977e0312027cbbf009d02ae5df80aa80b72efc02d411f977e0e1a08ecbbf059904665df8e74822f2efc2104113977e416a005cbbf0015) (ReplayFast.packedGroup 5 0x385c73185f900c601d2016c029007a049400a8be5005a102c1aa402d800a00dc19f802d1d2600ca014c0710012054200ac003006e00e400a8009012a03fc0148be901c100a601f80410061005601b803900960054004814e802b000c01485d1024a0d2402383ad0762016470b8e9702360c8c1c285f7008a16941f88907002a1a6435a8dd10be635dc3dc8640808f190c2f98e168053000c0238123075a31cc7728647033e1174014404d9c52161a025c0050072000c01880411c520532020c4e30afe188c2fd831d01a100e6001895d0072001411e8edf010900f601c80051c52021201cc0651ee608f201bc03d006e014c01c8065049a1b4c01840399ee600e201ec039006e014c01e8f7300e900e601b8053007a00e411e8081015e038400480950ec6039402080031dd607f406f4041807607f43254037801600dc03880e118de08d40184037801600e401b803d06060f641d680fd00ea0c0c1ec83ad067e00c40998158806f00e4005882b006d00f601c804d0012012c01e80951056010201ec04d0642012c0188051046a00f4042405198de013601c804b001601cc0058e2901c1012e01c8031049a17546dd822f0f160d8a01ec031029a1c54126403980be002c03680c507b500de0048092806b36fc073401184120042019c0e71ee600fa017cc6f00320d22016c135025500ae2078030803f3704088833100060a0c083400d804e048c0154001800a00040d780c101aa052430780d300ce1532000c02d01860014188828f189a009c16480a7003e0efc16582df0e42035c02a8001001900b60028023001200140178033062a0036199860d000a003402b83390c1e009c01c8639005a00d408580368073183c165839d006900de579820e806b153478a8548806700dc00f802f0c1e009c01a802d01b2029c2378033059100b63e68003006200b407582c8805b183c141839d005900de18a8004806b00bc30780050b920034234854d073a0c54165400d801a172419d860f0f76012c0508a6b059e1194019c39d0a9900be0028fcf0006371c126402b9f963bc400e4005805600cc35383ab04de00ac01986a7052e00bc76283ab000a087c12f8fa2800b00ac01983ab005e0ccc6c8810904860012019c02b005e0a5c1ea85c7004e02340198035181200dc05080970166251417f8068806f009c015802f006a0ccc6c885c702c600144a6809d006e02a2002c2971d8a171c0b18004806b0ccc6c882971d8a171c0b18103009a00161ae8004806700ac01783331b220e04054402f9c7200ac018802f0f9a08bc028402f806600bc0f683a700560a5c076860d072e0602019c02f0056))) (q (q (ReplayFast.packedGroup 4 0x1c00080270036033c00c803500c9000600a801f004e001c0008ee71f96393c03c4001803a000c00b80270022003408688e3023a40dc0928347045e000200ec007002e004407b80251de240dc00e81251bde0002013c0230029006e190801b068a001c00a815d0269006e003832100363a4c70b801c803700440939036800f00540378031002e009c0038065003601d420780150406033c2948b568037005c013800700ca005418a8363045e07ec7a680e4800f005c00d8e13002a080c00381fb002203943b18ee7053e3bbc0664007802e005418a83510406009c19f8ce7050634140fd80e50ec6001c0434017805a00540118031046a021406e8e9302990046030801100f63a4c0784011802e004400a4017802a01840568029002e01ec0188e9101e100a603080ad00120404015802900da0c840188119068500a600580a30eaa03c200ac015026200a401b801500862fa4002806c805300540988031002a00dc04180a31d4e018200ac015005e02040148037009208f47538030805f00a419f8037002a03fc5f4800501c1005601b8029002a00cc002802e806700dc00a8029007a3734026402d9e7a00c200ac03d006e00a419f8015006208d408f814d00b6302c2c582b3049900560148015006e00142e380b50052001401e802d024a) (ReplayFast.packedGroup 3 0x1c2b4400380160cc4001824d001a160c04d8000801b002c1988ebb0499002e011824d000200c42be8009002600340078111001601ec08082991de231e418f85cd074e13947cd8ec70105002e007800b0002004c0188009001a093409c8eb1009d003e000801300620024126800f0002004c0188009001a00440b1824d0afa1884035801500f601b44398cbf053213840c78295025d0056154824d0c421754320824d000200c4009800d07ae154c07982408023000400980310b8e0934004800f801e020c76e8100801f0024774800f1dba0412006c24d016e40e409e80f0800f03742a9814c800300540048023028a)) (q (ReplayFast.packedGroup 2 0x2c00340018062000427280108007003c00680310006001400084e5019e004639c840b0285003600180050ac2192c00780e71de200ec07d4009801a0022007cf730013000c000800f000a0384004809517d204541e8400f8062000c04080091e7e0252006c009028e38a4010400b80260002003c10501ba) (ReplayFast.packedGroup 0 0x180010012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25470 : (runProg 6 (evenMask 217) (s25470,get4 s25470 0) p25470).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h80 h84 h94 h100 h107 h109 h110 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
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
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s25470 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4749 u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u80 Z799 80),Z6386,(R u80 Z799 80),(R u80 Z799 80)⟩,(R u65 Z1700 65),(R u121 Z2952 121)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5052 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1017 84),Z6852,(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z1937,Z3415⟩,⟨⟨(R u65 Z415 65),(R Z5516 u115 115),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1191,(R Z7108 u28 28),Z1191,Z1191⟩,(R Z2183 u110 110),Z3866⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u140 140),(R (R (R Z5855 u114 114) u115 115) u124 124),(R (R (R Z571 u16 16) u28 28) u140 140),(R (R (R Z571 u16 16) u28 28) u140 140)⟩,⟨(R u84 Z1428 84),Z7604,(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u57 Z2515 57),(R Z4308 u124 124)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4803,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z843 65),Z6490,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1756,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z292,(R (R Z5310 u120 120) u124 124),Z292,Z292⟩,⟨Z1072,Z6895,Z1072,Z1072⟩,Z1977,Z3495⟩,⟨⟨Z455,(R Z5636 u124 124),Z455,Z455⟩,⟨(R u57 Z1242 57),Z7204,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2248,Z4035⟩,⟨⟨Z620,Z6002,Z620,Z620⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7742 u28 28),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2719,(R Z4462 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4862 u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z901 84),(R Z6566 u28 28),(R u84 Z901 84),(R u84 Z901 84)⟩,(R u116 (R u100 Z1852 100) 116),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z320 71),(R Z5386 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1112,(R Z6961 u28 28),Z1112,Z1112⟩,(R u71 Z2018 71),Z3613⟩,⟨⟨Z482,(R (R Z5750 u120 120) u124 124),Z482,Z482⟩,⟨Z1296,(R Z7256 u28 28),Z1296,Z1296⟩,(R u109 Z2332 109),(R Z4115 u124 124)⟩,⟨⟨(R u80 Z679 80),Z6102,(R u80 Z679 80),(R u80 Z679 80)⟩,Z1582,(R Z2770 u125 125),(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4947 u115 115),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z998 84),Z6690,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1894,Z3353⟩,⟨⟨(R u7 Z338 7),(R Z5462 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),Z7039,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2083,Z3690⟩,⟨⟨Z515,(R Z5783 u120 120),Z515,Z515⟩,⟨Z1372,(R Z7522 u28 28),Z1372,Z1372⟩,Z2454,(R Z4248 u124 124)⟩,⟨⟨(R u71 Z742 71),Z6222,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u80 Z1638 80),(R (R Z2874 u115 115) u120 120),(R (R Z4687 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4777,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u80 Z803 80),Z6406,(R u80 Z803 80),(R u80 Z803 80)⟩,Z1706,(R u121 Z2957 121)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5220 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1046,Z6878,Z1046,Z1046⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),Z3424⟩,⟨⟨(R u65 Z424 65),(R Z5549 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1205 u20 20),(R Z7128 u28 28),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R Z2188 u110 110),Z3976⟩,⟨⟨(R u80 Z577 80),(R (R (R Z5866 u115 115) u120 120) u124 124),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u84 Z1437 84),(R Z7648 u28 28),(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R (R Z2556 u114 114) u115 115),(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4811 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),Z6506,(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z1787 u36 36),(R u57 Z3033 57)⟩,⟨⟨Z296,Z5363,Z296,Z296⟩,⟨Z1076,Z6900,Z1076,Z1076⟩,(R u7 Z1987 7),Z3503⟩,⟨⟨Z462,(R Z5648 u124 124),Z462,Z462⟩,⟨(R u57 Z1250 57),Z7220,(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2255,(R Z4044 u124 124)⟩,⟨⟨Z631,Z6018,Z631,Z631⟩,⟨Z1554,(R Z7750 u28 28),Z1554,Z1554⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z4546 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4869 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z915 u114 114),Z6586,(R Z915 u114 114),(R Z915 u114 114)⟩,(R u116 (R u100 Z1856 100) 116),(R u126 Z3306 126)⟩,⟨⟨(R u71 Z325 71),(R (R Z5410 u115 115) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1123 u94 94),(R Z6982 u28 28),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u71 Z2023 71),Z3641⟩,⟨⟨Z486,(R Z5757 u107 107),Z486,Z486⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z7309,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R u109 Z2344 109) u110 110) u125 125),Z4196⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z6126,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,Z1591,(R u126 Z2818 126),(R (R Z4614 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4977 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1004 84),Z6734,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u109 Z1902 109),Z3372⟩,⟨⟨(R u71 Z361 71),(R Z5471 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1158 71),Z7044,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u121 Z2119 121),Z3727⟩,⟨⟨Z525,(R Z5798 u107 107),Z525,Z525⟩,⟨Z1384,Z7563,Z1384,Z1384⟩,(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),Z4272⟩,⟨⟨(R u71 Z749 71),Z6250,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u80 Z1651 80),Z2888,(R (R Z4704 u115 115) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4789,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u80 Z807 80),Z6434,(R u80 Z807 80),(R u80 Z807 80)⟩,(R Z1734 u36 36),(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z268,(R Z5268 u107 107),Z268,Z268⟩,⟨Z1053,Z6887,Z1053,Z1053⟩,Z1963,Z3430⟩,⟨⟨(R u65 Z431 65),(R (R Z5575 u114 114) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1210,(R Z7132 u28 28),Z1210,Z1210⟩,Z2200,Z3992⟩,⟨⟨Z581,Z5962,Z581,Z581⟩,⟨Z1464,(R Z7692 u28 28),Z1464,Z1464⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4396⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4824 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z869,Z6530,Z869,Z869⟩,(R u100 Z1792 100),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z308 7),(R Z5373 u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1088,(R Z6907 u28 28),Z1088,Z1088⟩,(R u7 Z1995 7),Z3519⟩,⟨⟨Z472,(R Z5715 u124 124),Z472,Z472⟩,⟨(R u121 Z1271 121),(R Z7228 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2266 u36 36),Z4068⟩,⟨⟨(R u109 Z644 109),Z6050,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u63 Z1562 63),(R Z7760 u28 28),(R u63 Z1562 63),(R u63 Z1562 63)⟩,Z2749,(R Z4556 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4874 u107 107) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z940 u20 20),Z6614,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u116 (R u100 Z1860 100) 116),Z3319⟩,⟨⟨(R u71 Z329 71),(R Z5425 u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1128 u94 94),(R Z6995 u28 28),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R Z2053 u36 36),Z3647⟩,⟨⟨Z490,Z5770,Z490,Z490⟩,⟨(R Z1337 u94 94),Z7332,(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2401,Z4216⟩,⟨⟨(R u7 Z720 7),Z6154,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1603 u127 127),(R u63 Z2827 63),(R Z4665 u124 124)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z5016 u115 115),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z6754 u28 28),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,Z1909,Z3382⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z5492 u124 124),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u71 Z1167 71),Z7083,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2140,Z3752⟩,⟨⟨(R Z544 u107 107),(R (R (R Z5809 u107 107) u115 115) u124 124),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1390,(R Z7588 u28 28),Z1390,Z1390⟩,(R u80 Z2490 80),(R Z4278 u107 107)⟩,⟨⟨(R u80 Z788 80),Z6354,(R u80 Z788 80),(R u80 Z788 80)⟩,(R u1 Z1666 1),(R u57 Z2940 57),(R Z4716 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4796 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z811,(R Z6454 u28 28),Z811,Z811⟩,(R u100 Z1740 100),(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z287,(R Z5296 u124 124),Z287,Z287⟩,⟨Z1060,(R Z6891 u28 28),Z1060,Z1060⟩,(R Z1972 u110 110),Z3446⟩,⟨⟨Z444,(R Z5606 u124 124),Z444,Z444⟩,⟨(R u84 Z1225 84),Z7158,(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2242,Z4012⟩,⟨⟨(R u80 Z585 80),Z5986,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨Z1485,Z7729,Z1485,Z1485⟩,Z2632,(R Z4416 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4836 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z887 u20 20),(R Z6546 u28 28),(R Z887 u20 20),(R Z887 u20 20)⟩,(R u100 Z1848 100),(R u126 Z3201 126)⟩,⟨⟨(R u7 Z316 7),(R Z5379 u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6921,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R u71 Z2010 71),Z3546⟩,⟨⟨Z478,(R (R Z5741 u114 114) u124 124),Z478,Z478⟩,⟨(R u121 Z1279 121),(R Z7248 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2281,(R Z4088 u107 107)⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),Z6066,(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,(R u63 Z1572 63),Z2761,Z4575⟩⟩,⟨⟨⟨Z87,(R Z4899 u124 124),Z87,Z87⟩,⟨(R u84 Z945 84),Z6642,(R u84 Z945 84),(R u84 Z945 84)⟩,(R u116 (R u100 Z1864 100) 116),Z3326⟩,⟨⟨(R u71 Z333 71),(R Z5437 u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1137 7),(R Z7000 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u100 Z2067 100),Z3663⟩,⟨⟨Z500,(R (R Z5777 u114 114) u124 124),Z500,Z500⟩,⟨Z1358,(R Z7491 u28 28),Z1358,Z1358⟩,(R Z2423 u45 45),Z4239⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z6190,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u63 Z2836 63),(R Z4679 u114 114)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R (R Z5027 u107 107) u124 124),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z1013 84),Z6814,(R u84 Z1013 84),(R u84 Z1013 84)⟩,Z1924,Z3388⟩,⟨⟨Z387,(R Z5504 u124 124),Z387,Z387⟩,⟨(R u71 Z1174 71),Z7091,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3757⟩,⟨⟨Z550,(R (R Z5845 u115 115) u124 124),Z550,Z550⟩,⟨(R u84 Z1422 84),(R Z7592 u28 28),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R Z2501 u110 110),(R Z4303 u120 120)⟩,⟨⟨(R u80 Z795 80),Z6370,(R u80 Z795 80),(R u80 Z795 80)⟩,(R u65 Z1692 65),(R u57 Z2947 57),Z4741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4773,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u80 Z800 80),Z6390,(R u80 Z800 80),(R u80 Z800 80)⟩,(R u65 Z1701 65),(R u121 Z2953 121)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5054 u120 120) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,Z6855,Z1023,Z1023⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),Z3417⟩,⟨⟨(R u65 Z418 65),(R Z5519 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1197,Z7109,Z1197,Z1197⟩,(R Z2185 u110 110),Z3868⟩,⟨⟨(R u80 Z573 80),(R (R Z5858 u114 114) u124 124),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u84 Z1431 84),Z7629,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u57 Z2518 57),Z4316⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4804 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z845 65),(R Z6494 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z1763 u114 114),(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z293,(R Z5325 u124 124),Z293,Z293⟩,⟨Z1073,Z6896,Z1073,Z1073⟩,(R u7 Z1981 7),Z3498⟩,⟨⟨Z456,(R (R Z5638 u114 114) u115 115),Z456,Z456⟩,⟨(R u57 Z1244 57),(R Z7205 u28 28),(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2249,(R Z4038 u120 120)⟩,⟨⟨(R Z621 u45 45),Z6006,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7743 u28 28),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2735,(R Z4463 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4863 u115 115),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z902 84),Z6570,(R u84 Z902 84),(R u84 Z902 84)⟩,(R u100 Z1853 100),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z321 71),(R (R Z5388 u107 107) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1114,Z6971,Z1114,Z1114⟩,(R u71 Z2019 71),Z3632⟩,⟨⟨Z483,(R Z5754 u107 107),Z483,Z483⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z7258,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R u109 Z2334 109),(R Z4116 u124 124)⟩,⟨⟨(R u80 Z680 80),Z6114,(R u80 Z680 80),(R u80 Z680 80)⟩,Z1584,(R Z2771 u125 125),(R Z4596 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4949 u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z6698,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,(R Z1897 u45 45),Z3355⟩,⟨⟨(R u7 Z340 7),(R Z5464 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),Z7040,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u57 Z2086 57),Z3691⟩,⟨⟨Z517,(R Z5784 u124 124),Z517,Z517⟩,⟨Z1373,(R Z7527 u28 28),Z1373,Z1373⟩,Z2459,Z4256⟩,⟨⟨(R u71 Z745 71),Z6230,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u80 Z1640 80),(R (R Z2875 u120 120) u127 127),(R (R Z4688 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4780,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u80 Z804 80),(R Z6410 u28 28),(R u80 Z804 80),(R u80 Z804 80)⟩,Z1712,(R u121 Z2961 121)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5233 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1047,Z6880,Z1047,Z1047⟩,Z1953,Z3425⟩,⟨⟨(R u65 Z427 65),(R Z5552 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1207 u20 20),(R Z7129 u28 28),(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2194,Z3984⟩,⟨⟨(R u80 Z578 80),(R (R Z5869 u120 120) u124 124),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R Z1443 u124 124),(R Z7651 u28 28),(R Z1443 u124 124),(R Z1443 u124 124)⟩,Z2570,(R Z4336 u107 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4813,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z856 65),Z6514,(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z1788 u36 36),(R u57 Z3034 57)⟩,⟨⟨Z297,(R Z5367 u114 114),Z297,Z297⟩,⟨Z1077,Z6903,Z1077,Z1077⟩,(R u7 Z1990 7),Z3505⟩,⟨⟨Z465,(R (R Z5650 u120 120) u124 124),Z465,Z465⟩,⟨(R u121 Z1265 121),Z7222,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2258,Z4058⟩,⟨⟨(R u109 Z632 109),Z6026,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1556,(R Z7754 u28 28),Z1556,Z1556⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z4547 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4870 u107 107) u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z932,Z6590,Z932,Z932⟩,(R u100 Z1857 100),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨(R u71 Z326 71),(R Z5413 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1124 u94 94),Z6983,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2030,Z3642⟩,⟨⟨Z487,(R (R Z5758 u107 107) u120 120),Z487,Z487⟩,⟨Z1322,(R Z7310 u28 28),Z1322,Z1322⟩,(R (R (R u109 Z2345 109) u110 110) u125 125),Z4203⟩,⟨⟨Z705,(R Z6130 u28 28),Z705,Z705⟩,Z1600,(R (R Z2821 u114 114) u120 120),(R (R Z4616 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4989 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z6735,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,Z1903,Z3373⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z5474 u107 107),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u71 Z1161 71),Z7052,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u121 (R u109 Z2126 109) 121),Z3729⟩,⟨⟨Z540,(R (R Z5799 u107 107) u120 120),Z540,Z540⟩,⟨Z1386,Z7567,Z1386,Z1386⟩,(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),Z4274⟩,⟨⟨(R u71 Z751 71),(R Z6254 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u80 Z1652 80),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z4711 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4790 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u80 Z808 80),Z6438,(R u80 Z808 80),(R u80 Z808 80)⟩,(R Z1735 u36 36),(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z269,Z5270,Z269,Z269⟩,⟨Z1054,Z6888,Z1054,Z1054⟩,Z1966,Z3441⟩,⟨⟨Z436,(R (R Z5579 u115 115) u124 124),Z436,Z436⟩,⟨(R u84 Z1213 84),(R Z7133 u28 28),(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2207,Z3996⟩,⟨⟨Z582,Z5974,Z582,Z582⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z7693 u28 28),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z4413 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4827,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z873,(R Z6534 u28 28),Z873,Z873⟩,(R (R Z1817 u107 107) u115 115),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z309 7),Z5375,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6916,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R u7 Z1996 7),Z3521⟩,⟨⟨Z473,(R Z5718 u107 107),Z473,Z473⟩,⟨(R u121 Z1274 121),Z7234,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2267 u36 36),Z4082⟩,⟨⟨Z646,Z6054,Z646,Z646⟩,⟨(R u63 Z1563 63),(R Z7763 u28 28),(R u63 Z1563 63),(R u63 Z1563 63)⟩,Z2751,Z4562⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4887 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z942 u20 20),Z6626,(R Z942 u20 20),(R Z942 u20 20)⟩,(R u116 (R u100 Z1861 100) 116),Z3321⟩,⟨⟨(R u71 Z330 71),(R Z5426 u115 115),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1129,(R Z6996 u28 28),Z1129,Z1129⟩,(R Z2055 u36 36),Z3649⟩,⟨⟨Z491,(R Z5771 u120 120),Z491,Z491⟩,⟨(R Z1339 u94 94),Z7334,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u63 Z2407 63),Z4227⟩,⟨⟨(R u7 Z722 7),Z6166,(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1604 u127 127),Z2828,(R Z4666 u124 124)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z5018 u120 120),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z1010 84),Z6757,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u109 Z1911 109),Z3384⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z5494 u114 114) u115 115),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u71 Z1169 71),Z7084,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2151,Z3753⟩,⟨⟨(R Z545 u107 107),(R (R Z5812 u107 107) u124 124),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1391,(R Z7589 u28 28),Z1391,Z1391⟩,(R u80 Z2498 80),Z4287⟩,⟨⟨(R u80 Z790 80),Z6358,(R u80 Z790 80),(R u80 Z790 80)⟩,(R u1 Z1672 1),(R u57 Z2941 57),(R (R Z4722 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4797 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z814 1),Z6458,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1743,(R u57 Z3020 57)⟩,⟨⟨Z288,(R (R Z5301 u114 114) u124 124),Z288,Z288⟩,⟨Z1064,Z6892,Z1064,Z1064⟩,(R Z1974 u110 110),Z3449⟩,⟨⟨Z446,(R Z5608 u107 107),Z446,Z446⟩,⟨(R Z1232 u120 120),Z7169,(R Z1232 u120 120),(R Z1232 u120 120)⟩,Z2243,(R Z4014 u107 107)⟩,⟨⟨(R u80 Z591 80),(R Z5990 u28 28),(R u80 Z591 80),(R u80 Z591 80)⟩,⟨Z1487,(R Z7734 u28 28),Z1487,Z1487⟩,Z2633,(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4857 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z891 84),(R Z6550 u28 28),(R u84 Z891 84),(R u84 Z891 84)⟩,(R u100 Z1849 100),(R u126 Z3204 126)⟩,⟨⟨(R u7 Z317 7),(R Z5380 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1103,(R Z6922 u28 28),Z1103,Z1103⟩,(R u71 Z2012 71),Z3547⟩,⟨⟨Z479,(R Z5743 u115 115),Z479,Z479⟩,⟨(R u121 Z1280 121),(R Z7249 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u100 Z2283 100),(R Z4100 u114 114)⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),Z6082,(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,Z1574,(R Z2766 u125 125),(R Z4582 u124 124)⟩⟩,⟨⟨⟨Z88,(R (R Z4901 u120 120) u124 124),Z88,Z88⟩,⟨(R u84 Z948 84),Z6650,(R u84 Z948 84),(R u84 Z948 84)⟩,(R u100 Z1866 100),Z3328⟩,⟨⟨Z334,(R Z5438 u115 115),Z334,Z334⟩,⟨(R u7 Z1139 7),Z7001,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u100 Z2069 100),Z3665⟩,⟨⟨Z503,(R Z5779 u115 115),Z503,Z503⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z7502 u28 28),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,(R u109 Z2429 109),(R Z4243 u120 120)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z6194 u28 28),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),Z2848,(R (R Z4683 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z5040 u124 124),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z6839 u28 28),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,Z1925,Z3390⟩,⟨⟨(R u1 Z389 1),(R (R Z5506 u120 120) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1175 71),Z7095,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3818⟩,⟨⟨Z555,(R Z5848 u124 124),Z555,Z555⟩,⟨Z1423,(R Z7593 u28 28),Z1423,Z1423⟩,Z2507,(R Z4305 u124 124)⟩,⟨⟨(R u80 Z796 80),Z6374,(R u80 Z796 80),(R u80 Z796 80)⟩,(R u65 Z1694 65),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z4745 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4774,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u80 Z801 80),Z6398,(R u80 Z801 80),(R u80 Z801 80)⟩,(R u65 Z1703 65),(R u121 Z2955 121)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z5197,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1032,Z6865,Z1032,Z1032⟩,(R (R (R Z1948 u46 46) u54 54) u166 166),Z3420⟩,⟨⟨(R u65 Z421 65),(R Z5540 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1202,(R Z7118 u28 28),Z1202,Z1202⟩,Z2186,(R Z3967 u124 124)⟩,⟨⟨Z574,(R (R (R Z5860 u114 114) u120 120) u124 124),Z574,Z574⟩,⟨Z1432,(R Z7633 u28 28),Z1432,Z1432⟩,(R u121 Z2550 121),Z4330⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4808 u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z847 65),Z6498,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1765,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z294,(R Z5338 u124 124),Z294,Z294⟩,⟨Z1074,Z6897,Z1074,Z1074⟩,(R u7 Z1984 7),Z3500⟩,⟨⟨Z459,(R (R Z5641 u114 114) u124 124),Z459,Z459⟩,⟨(R u57 Z1245 57),Z7214,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2252,(R Z4041 u124 124)⟩,⟨⟨(R Z625 u45 45),Z6010,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7744 u28 28),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z4531 u114 114)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4865 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z904 84),Z6574,(R u84 Z904 84),(R u84 Z904 84)⟩,(R u116 (R u100 Z1854 100) 116),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z322 71),(R Z5401 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1118,(R Z6972 u28 28),Z1118,Z1118⟩,(R u71 Z2021 71),Z3633⟩,⟨⟨Z484,(R (R Z5755 u107 107) u114 114),Z484,Z484⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z7289,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R u109 Z2336 109),Z4191⟩,⟨⟨Z683,Z6118,Z683,Z683⟩,Z1585,(R u126 Z2806 126),(R (R Z4602 u107 107) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4950 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1001 84),Z6706,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u109 Z1899 109),Z3357⟩,⟨⟨(R u7 Z341 7),Z5466,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1148 7),Z7041,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 (R u109 Z2115 109) 121),Z3696⟩,⟨⟨Z519,(R (R Z5786 u120 120) u124 124),Z519,Z519⟩,⟨Z1375,(R Z7530 u28 28),Z1375,Z1375⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),Z4260⟩,⟨⟨(R u71 Z746 71),Z6238,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u80 Z1642 80),(R (R (R Z2876 u115 115) u120 120) u127 127),(R (R Z4702 u115 115) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4781 u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u80 Z805 80),Z6422,(R u80 Z805 80),(R u80 Z805 80)⟩,Z1718,(R u121 Z2962 121)⟩,⟨⟨Z247,(R Z5245 u124 124),Z247,Z247⟩,⟨Z1049,Z6884,Z1049,Z1049⟩,Z1954,Z3427⟩,⟨⟨(R u65 Z428 65),(R (R Z5557 u107 107) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1208 u20 20),(R Z7130 u28 28),(R Z1208 u20 20),(R Z1208 u20 20)⟩,Z2196,Z3986⟩,⟨⟨(R u80 Z579 80),Z5954,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1447,Z7659,Z1447,Z1447⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z4362 u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4816,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z859,Z6518,Z859,Z859⟩,(R Z1790 u36 36),(R (R (R (R Z3069 u107 107) u115 115) u124 124) u127 127)⟩,⟨⟨Z298,(R Z5368 u115 115),Z298,Z298⟩,⟨Z1079,Z6905,Z1079,Z1079⟩,(R u7 Z1992 7),Z3506⟩,⟨⟨Z469,(R Z5708 u107 107),Z469,Z469⟩,⟨(R u121 Z1268 121),Z7226,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2261,Z4060⟩,⟨⟨(R u109 Z635 109),Z6034,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u63 Z1557 63),(R Z7756 u28 28),(R u63 Z1557 63),(R u63 Z1557 63)⟩,Z2746,(R Z4548 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4871 u107 107) u115 115),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z935,Z6598,Z935,Z935⟩,(R u116 (R u100 Z1858 100) 116),Z3317⟩,⟨⟨(R u71 Z327 71),(R (R Z5415 u120 120) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1126 u94 94),(R Z6992 u28 28),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2044,Z3644⟩,⟨⟨Z488,(R (R Z5759 u107 107) u124 124),Z488,Z488⟩,⟨Z1328,Z7320,Z1328,Z1328⟩,(R (R (R u109 Z2346 109) u110 110) u125 125),Z4211⟩,⟨⟨(R u7 Z716 7),Z6134,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1601 u127 127),Z2825,(R Z4651 u114 114)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5010 u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z6738 u28 28),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,(R u109 Z1905 109),Z3375⟩,⟨⟨(R u71 Z363 71),(R Z5477 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1163 71),(R Z7058 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u121 (R u109 Z2128 109) 121),Z3732⟩,⟨⟨(R Z541 u107 107),(R (R Z5800 u107 107) u124 124),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1388,(R Z7568 u28 28),Z1388,Z1388⟩,(R u80 Z2487 80),Z4275⟩,⟨⟨(R u80 Z785 80),Z6282,(R u80 Z785 80),(R u80 Z785 80)⟩,(R Z1654 u94 94),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z4714 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4793 u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u80 Z809 80),Z6446,(R u80 Z809 80),(R u80 Z809 80)⟩,(R Z1736 u36 36),(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z270,(R Z5275 u124 124),Z270,Z270⟩,⟨Z1056,Z6889,Z1056,Z1056⟩,Z1969,Z3443⟩,⟨⟨Z440,(R Z5582 u124 124),Z440,Z440⟩,⟨(R u84 Z1219 84),(R Z7134 u28 28),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R Z2212 u171 171),Z4010⟩,⟨⟨(R u80 Z583 80),Z5978,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z7696 u28 28),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,Z2629,(R Z4414 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4828,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z882,(R Z6538 u28 28),Z882,Z882⟩,(R u100 Z1846 100),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z312 7),(R Z5376 u114 114),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6918,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R u7 Z1997 7),Z3524⟩,⟨⟨Z476,(R (R Z5723 u107 107) u124 124),Z476,Z476⟩,⟨(R u121 Z1276 121),Z7243,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2268 u36 36),Z4083⟩,⟨⟨Z652,Z6058,Z652,Z652⟩,⟨Z1564,(R Z7765 u28 28),Z1564,Z1564⟩,Z2755,Z4563⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4892 u114 114) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z943,Z6630,Z943,Z943⟩,(R u100 Z1862 100),Z3323⟩,⟨⟨(R u71 Z331 71),(R Z5429 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1132 7),(R Z6997 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u100 Z2057 100),Z3651⟩,⟨⟨Z492,(R Z5772 u124 124),Z492,Z492⟩,⟨(R Z1340 u94 94),(R Z7358 u28 28),(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R u63 Z2411 63),(R Z4231 u114 114)⟩,⟨⟨(R u7 Z723 7),Z6182,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1605 u127 127),(R u63 Z2830 63),(R Z4667 u124 124)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z5019 u124 124),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z6763,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,(R u109 Z1914 109),Z3385⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z5497 u114 114) u124 124),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u71 Z1171 71),(R Z7085 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3754⟩,⟨⟨Z546,(R (R (R Z5814 u107 107) u120 120) u124 124),Z546,Z546⟩,⟨Z1392,(R Z7590 u28 28),Z1392,Z1392⟩,(R u80 Z2499 80),(R Z4291 u114 114)⟩,⟨⟨(R u80 Z791 80),(R Z6362 u28 28),(R u80 Z791 80),(R u80 Z791 80)⟩,(R u1 Z1675 1),(R u57 Z2945 57),(R (R Z4723 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4799,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z817 1),Z6466,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u100 Z1749 100),(R u57 Z3021 57)⟩,⟨⟨Z289,(R (R Z5305 u115 115) u124 124),Z289,Z289⟩,⟨Z1067,Z6893,Z1067,Z1067⟩,(R Z1975 u110 110),Z3489⟩,⟨⟨Z452,(R Z5615 u124 124),Z452,Z452⟩,⟨Z1235,Z7176,Z1235,Z1235⟩,Z2245,(R Z4026 u114 114)⟩,⟨⟨Z596,Z5994,Z596,Z596⟩,⟨Z1490,(R Z7737 u28 28),Z1490,Z1490⟩,(R (R Z2634 u52 52) u179 179),(R Z4447 u114 114)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4859 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z892 84),(R Z6554 u28 28),(R u84 Z892 84),(R u84 Z892 84)⟩,(R u116 (R u100 Z1850 100) 116),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R u71 Z318 71),(R Z5383 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1105,Z6950,Z1105,Z1105⟩,(R u71 Z2013 71),Z3550⟩,⟨⟨Z480,(R (R Z5745 u115 115) u124 124),Z480,Z480⟩,⟨Z1282,(R Z7250 u28 28),Z1282,Z1282⟩,(R u100 Z2286 100),Z4107⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z6090,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,Z1580,(R Z2767 u125 125),(R Z4583 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4935 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z969 u115 115),Z6662,(R Z969 u115 115),(R Z969 u115 115)⟩,Z1871,Z3351⟩,⟨⟨(R u7 Z335 7),(R Z5441 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),Z7033,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u100 Z2074 100),Z3670⟩,⟨⟨Z512,(R (R Z5780 u115 115) u120 120),Z512,Z512⟩,⟨(R (R Z1365 u28 28) u155 155),Z7503,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,(R u109 Z2431 109),(R Z4246 u124 124)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z6214,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R Z2872 u115 115) u120 120) u127 127),(R (R Z4685 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5045 u114 114) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z6844 u28 28),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,Z1928,Z3412⟩,⟨⟨(R u1 Z392 1),Z5511,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1177,(R Z7097 u28 28),Z1177,Z1177⟩,Z2166,Z3823⟩,⟨⟨Z561,(R (R Z5850 u120 120) u124 124),Z561,Z561⟩,⟨(R u84 Z1425 84),(R Z7594 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u57 Z2509 57),(R Z4306 u124 124)⟩,⟨⟨(R u80 Z797 80),Z6378,(R u80 Z797 80),(R u80 Z797 80)⟩,(R u65 Z1695 65),(R u121 Z2949 121),(R Z4746 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4775 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u80 Z802 80),Z6402,(R u80 Z802 80),(R u80 Z802 80)⟩,(R u65 Z1704 65),(R u121 Z2956 121)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5206 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1044,Z6868,Z1044,Z1044⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),Z3422⟩,⟨⟨(R u65 Z422 65),(R Z5542 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1203 u20 20),Z7119,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R Z2187 u110 110),Z3974⟩,⟨⟨Z576,(R (R Z5864 u115 115) u124 124),Z576,Z576⟩,⟨(R u84 Z1434 84),Z7634,(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u121 Z2551 121),Z4332⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4810 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z849 65),Z6502,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1779,(R u57 Z3032 57)⟩,⟨⟨Z295,(R Z5350 u124 124),Z295,Z295⟩,⟨Z1075,Z6898,Z1075,Z1075⟩,(R u7 Z1986 7),Z3501⟩,⟨⟨Z461,(R (R Z5645 u115 115) u124 124),Z461,Z461⟩,⟨(R u57 Z1248 57),(R Z7217 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2254,(R Z4042 u124 124)⟩,⟨⟨(R u109 Z629 109),Z6014,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1553,(R Z7745 u28 28),Z1553,Z1553⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),Z4539⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4866 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z907,Z6582,Z907,Z907⟩,(R u100 Z1855 100),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z324 71),(R (R Z5406 u114 114) u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1121,Z6973,Z1121,Z1121⟩,(R u71 Z2022 71),Z3635⟩,⟨⟨Z485,(R (R Z5756 u107 107) u115 115),Z485,Z485⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z7308,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R (R (R u109 Z2342 109) u110 110) u125 125),Z4192⟩,⟨⟨(R u80 Z689 80),Z6122,(R u80 Z689 80),(R u80 Z689 80)⟩,Z1590,(R u126 Z2807 126),(R Z4607 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4964 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z6713,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,Z1900,Z3359⟩,⟨⟨(R u7 Z344 7),(R Z5468 u115 115),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),(R Z7043 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u121 Z2117 121),Z3725⟩,⟨⟨Z522,(R (R Z5796 u107 107) u114 114),Z522,Z522⟩,⟨Z1379,Z7538,Z1379,Z1379⟩,(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),Z4271⟩,⟨⟨(R u71 Z748 71),Z6242,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u80 Z1649 80),(R (R Z2877 u115 115) u127 127),(R (R Z4703 u115 115) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4782 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u80 Z806 80),Z6430,(R u80 Z806 80),(R u80 Z806 80)⟩,Z1729,(R u121 Z2963 121)⟩,⟨⟨Z267,(R Z5266 u124 124),Z267,Z267⟩,⟨Z1051,Z6885,Z1051,Z1051⟩,Z1957,Z3428⟩,⟨⟨(R u65 Z430 65),(R Z5570 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1209 84),(R Z7131 u28 28),(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2198,Z3988⟩,⟨⟨Z580,Z5958,Z580,Z580⟩,⟨Z1461,(R Z7688 u28 28),Z1461,Z1461⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z4364 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4817 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,Z6522,Z864,Z864⟩,Z1791,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z304 7),(R Z5371 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1082,Z6906,Z1082,Z1082⟩,(R u7 Z1993 7),Z3517⟩,⟨⟨Z470,Z5710,Z470,Z470⟩,⟨(R u121 Z1270 121),Z7227,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2264 u36 36),Z4064⟩,⟨⟨(R u109 Z641 109),Z6046,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u63 Z1560 63),(R Z7759 u28 28),(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z2748,(R Z4554 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4873 u107 107) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z938 u20 20),Z6602,(R Z938 u20 20),(R Z938 u20 20)⟩,(R u100 Z1859 100),Z3318⟩,⟨⟨(R u71 Z328 71),Z5421,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1127 u94 94),(R Z6993 u28 28),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R Z2052 u36 36),Z3645⟩,⟨⟨Z489,(R Z5768 u114 114),Z489,Z489⟩,⟨(R Z1336 u94 94),(R Z7322 u28 28),(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R (R u109 Z2347 109) u125 125),Z4215⟩,⟨⟨(R u7 Z719 7),Z6150,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1602 u127 127),Z2826,Z4659⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5015 u114 114),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z1007 84),Z6751,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u109 Z1908 109),Z3380⟩,⟨⟨(R u71 Z364 71),(R (R Z5479 u107 107) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1165 71),Z7082,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2136,Z3750⟩,⟨⟨(R Z543 u107 107),(R (R (R Z5805 u107 107) u114 114) u124 124),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1389,(R Z7578 u28 28),Z1389,Z1389⟩,(R u80 Z2489 80),Z4276⟩,⟨⟨(R u80 Z787 80),Z6350,(R u80 Z787 80),(R u80 Z787 80)⟩,(R u1 Z1663 1),(R u57 Z2939 57),(R Z4715 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4794 u115 115),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u80 Z810 80),Z6450,(R u80 Z810 80),(R u80 Z810 80)⟩,(R u100 Z1739 100),Z3018⟩,⟨⟨Z285,(R (R Z5283 u107 107) u124 124),Z285,Z285⟩,⟨Z1058,Z6890,Z1058,Z1058⟩,(R Z1971 u110 110),Z3445⟩,⟨⟨Z443,(R (R Z5584 u120 120) u124 124),Z443,Z443⟩,⟨Z1222,(R Z7136 u28 28),Z1222,Z1222⟩,(R Z2213 u171 171),Z4011⟩,⟨⟨(R u80 Z584 80),Z5982,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z7704,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2630,(R Z4415 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4829 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z885 u20 20),(R Z6542 u28 28),(R Z885 u20 20),(R Z885 u20 20)⟩,(R u116 (R u100 Z1847 100) 116),(R u126 Z3200 126)⟩,⟨⟨(R u7 Z314 7),(R Z5377 u115 115),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6920,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R u71 Z2007 71),Z3545⟩,⟨⟨Z477,(R Z5736 u124 124),Z477,Z477⟩,⟨(R u121 Z1277 121),Z7247,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u100 Z2279 100),Z4084⟩,⟨⟨Z657,(R Z6062 u28 28),Z657,Z657⟩,(R u63 Z1566 63),Z2758,Z4564⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4896 u115 115) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z944 84),Z6638,(R u84 Z944 84),(R u84 Z944 84)⟩,(R u116 (R u100 Z1863 100) 116),Z3325⟩,⟨⟨(R u71 Z332 71),Z5433,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),(R Z6998 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u100 Z2061 100),Z3661⟩,⟨⟨Z499,(R (R Z5776 u114 114) u120 120),Z499,Z499⟩,⟨Z1341,Z7489,Z1341,Z1341⟩,(R u63 Z2420 63),(R Z4236 u115 115)⟩,⟨⟨(R u7 Z725 7),Z6186,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1606,Z2832,(R Z4668 u124 124)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R Z5024 u107 107) u115 115),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z6808 u28 28),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,Z1920,Z3386⟩,⟨⟨(R u71 Z370 71),(R (R Z5501 u115 115) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1172 71),Z7088,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3756⟩,⟨⟨Z548,(R (R Z5841 u114 114) u124 124),Z548,Z548⟩,⟨Z1421,(R Z7591 u28 28),Z1421,Z1421⟩,(R u80 Z2500 80),Z4299⟩,⟨⟨(R u80 Z794 80),Z6366,(R u80 Z794 80),(R u80 Z794 80)⟩,(R u65 Z1689 65),(R u57 Z2946 57),(R (R Z4724 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4800,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z823 1),Z6482,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u100 Z1753 100),(R u57 Z3022 57)⟩,⟨⟨Z290,(R Z5308 u124 124),Z290,Z290⟩,⟨Z1070,Z6894,Z1070,Z1070⟩,(R Z1976 u110 110),Z3491⟩,⟨⟨Z453,(R (R Z5623 u107 107) u124 124),Z453,Z453⟩,⟨(R u57 Z1239 57),Z7203,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2246,Z4034⟩,⟨⟨Z599,Z5998,Z599,Z599⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7740 u28 28),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R Z2635 u52 52) u179 179),Z4455⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4861,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z895,(R Z6558 u28 28),Z895,Z895⟩,(R u100 Z1851 100),(R u63 Z3231 63)⟩,⟨⟨(R u71 Z319 71),(R (R Z5385 u107 107) u115 115),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1108,Z6959,Z1108,Z1108⟩,(R u71 Z2016 71),Z3609⟩,⟨⟨Z481,(R Z5748 u124 124),Z481,Z481⟩,⟨Z1288,(R Z7253 u28 28),Z1288,Z1288⟩,(R (R Z2291 u107 107) u124 124),(R Z4114 u124 124)⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),Z6098,(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,Z1581,(R Z2769 u125 125),(R Z4584 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4946 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z997 84),Z6674,(R u84 Z997 84),(R u84 Z997 84)⟩,(R Z1893 u45 45),Z3352⟩,⟨⟨(R u7 Z337 7),(R Z5459 u115 115),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),Z7037,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2080 u120 120),Z3689⟩,⟨⟨Z514,(R (R Z5781 u115 115) u124 124),Z514,Z514⟩,⟨Z1368,Z7513,Z1368,Z1368⟩,(R (R Z2452 u107 107) u127 127),(R Z4247 u124 124)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z6218,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,Z1637,(R (R (R Z2873 u115 115) u120 120) u127 127),(R (R Z4686 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5049 u115 115) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z6847 u28 28),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,Z1931,Z3413⟩,⟨⟨(R u1 Z398 1),(R Z5515 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1182,Z7107,Z1182,Z1182⟩,Z2177,Z3854⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u140 140),(R (R (R Z5854 u114 114) u115 115) u120 120),(R (R (R Z569 u16 16) u28 28) u140 140),(R (R (R Z569 u16 16) u28 28) u140 140)⟩,⟨Z1426,(R Z7596 u28 28),Z1426,Z1426⟩,(R u57 Z2512 57),(R Z4307 u124 124)⟩,⟨⟨(R u80 Z798 80),Z6382,(R u80 Z798 80),(R u80 Z798 80)⟩,(R u65 Z1698 65),(R u121 Z2951 121),(R Z4748 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25470 ok25470)
