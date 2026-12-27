import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s29853 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116556688949259) (lf 57349) (lf 57349)) (node (lf 11879637157) (lf 7896161332227578953792) (lf 11879637157) (lf 11879637157)) (node (lf 128107132035269) (lf 1103486374122078256) (lf 128107132035269) (lf 128107132035269)) (lf 876645)) (node (node (lf 918813498284261508) (lf 112160387203096) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040452267) (lf 9150593979034708475980) (lf 16040452267) (lf 16040452267)) (node (lf 53331750395977) (lf 107764488110088) (lf 53331750395977) (lf 53331750395977)) (lf 141303956185273)) (node (node (lf 117108257235077) (lf 14227767324) (lf 117108257235077) (lf 117108257235077)) (node (lf 136901614297269) (lf 1053965465221365856) (lf 136901614297269) (lf 136901614297269)) (node (lf 8120868937) (lf 1044936278552674324) (lf 8120868937) (lf 8120868937)) (lf 3211559)) (node (node (lf 35736342749213) (lf 9150485879449511854132) (lf 35736342749213) (lf 35736342749213)) (node (lf 7121298999747529801888) (lf 134702523645972) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 123709890896033) (lf 1044957171689521246) (lf 123709890896033) (lf 123709890896033)) (lf 3178857))) (node (node (node (lf 1335443) (lf 15435874315) (lf 1335443) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 126456722931776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314784459) (lf 1103489673596534846) (lf 129207314784459) (lf 129207314784459)) (lf 131407411994831)) (node (node (lf 1302667) (lf 8265123213309972791320) (lf 1302667) (lf 1302667)) (node (lf 106114751766673) (lf 963886876946251860) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229322190992) (lf 5903624713299868942348) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1720444884563509310)) (node (node (lf 100066162573458) (lf 136347495727132) (lf 100066162573458) (lf 100066162573458)) (node (lf 16711622809) (lf 128651317035108) (lf 16711622809) (lf 16711622809)) (node (lf 12765570287405265141786) (lf 936849888300892192) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3473717)) (node (node (lf 123708011454617) (lf 119858847760436) (lf 123708011454617) (lf 123708011454617)) (node (lf 1613893) (lf 1103496268250480666) (lf 1613893) (lf 1613893)) (lf 1053968771877191842) (lf 3424633))) (node (node (node (lf 11074117765) (lf 7379472332187444281368) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 9150548940839411433544) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082885) (lf 1103503968053215306) (lf 114912724082885) (lf 114912724082885)) (lf 2023651)) (node (node (lf 5436088337) (lf 954857684640038940) (lf 5436088337) (lf 5436088337)) (node (lf 29140480991253) (lf 981902373222563926) (lf 29140480991253) (lf 29140480991253)) (node (lf 1744981) (lf 693631313126834188) (lf 1744981) (lf 1744981)) (lf 3293449)) (node (node (lf 10404098780955983101962) (lf 7822338316140471222316) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953559213) (lf 134701314785288) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 1044936279626416164) (lf 15101305045) (lf 15101305045)) (lf 3211591)) (node (node (lf 15235063971) (lf 900819989488533558) (lf 15235063971) (lf 15235063971)) (node (lf 7822338331541218279556) (lf 1103473179177041956) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 131407143526567) (lf 918828887084204043))) (node (node (node (lf 221195) (lf 7822284261949826400280) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 1053952272424058952) (lf 3288719403) (lf 3288719403)) (node (lf 5436465223) (lf 720657306387382280) (lf 5436465223) (lf 5436465223)) (lf 8523800663)) (node (node (lf 1269907) (lf 1008916274136809500) (lf 1269907) (lf 1269907)) (node (lf 11437512784544503578662) (lf 1053959969005453398) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14967038163) (lf 882806691430170636) (lf 14967038163) (lf 14967038163)) (lf 3195163)) (node (node (lf 4228128799) (lf 123156845821996) (lf 4228128799) (lf 4228128799)) (node (lf 175926223028272) (lf 1103473177566429196) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025162959) (lf 999903583229689918) (lf 123710025162959) (lf 123710025162959)) (lf 3227993)) (node (node (lf 12148056197) (lf 12214632502) (lf 12148056197) (lf 12148056197)) (node (lf 40136939708425) (lf 1103489671985922086) (lf 40136939708425) (lf 40136939708425)) (lf 136904835915977) (lf 12885426187)))) (node (node (node (node (lf 286731) (lf 14630469643) (lf 286731) (lf 286731)) (node (lf 15637815463) (lf 9150539929242110165056) (lf 15637815463) (lf 15637815463)) (node (lf 15570903236) (lf 1103496269726875696) (lf 15570903236) (lf 15570903236)) (lf 827437)) (node (node (lf 253969) (lf 954846690597830680) (lf 253969) (lf 253969)) (node (lf 1450033) (lf 126457528238156) (lf 1450033) (lf 1450033)) (node (lf 12396644407632502259728) (lf 127555697704968) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1121531563521933496)) (node (node (lf 954846693886673028) (lf 1053959967663112220) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12416639129) (lf 8634112177562782056544) (lf 12416639129) (lf 12416639129)) (node (lf 6510157849) (lf 828750302701420570) (lf 6510157849) (lf 6510157849)) (lf 3326247)) (node (node (lf 35736342732817) (lf 9150503893848021368884) (lf 35736342732817) (lf 35736342732817)) (node (lf 9445602264933327044768) (lf 1103492969312894996) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1153045214564941984) (lf 999906875724578884) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3162479))) (node (node (node (lf 1089541) (lf 128652189614186) (lf 1089541) (lf 1089541)) (node (lf 11611234467) (lf 9150503904843137646664) (lf 11611234467) (lf 11611234467)) (node (lf 8043708269824413548682) (lf 1103503967247908926) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1076488969238724782)) (node (node (lf 1695903) (lf 1008889886126374936) (lf 1695903) (lf 1695903)) (node (lf 3691421747) (lf 9150593983432754987092) (lf 3691421747) (lf 3691421747)) (node (lf 6107603027) (lf 6493920523659648335884) (lf 6107603027) (lf 6107603027)) (lf 141303889002688)) (node (node (lf 117659959279762) (lf 16643981340) (lf 117659959279762) (lf 117659959279762)) (node (lf 12819259547) (lf 128658296356966) (lf 12819259547) (lf 12819259547)) (node (lf 122610245066955) (lf 8191237162221244547104) (lf 122610245066955) (lf 122610245066955)) (lf 3162431)) (node (node (lf 1008911880453079192) (lf 1035926877187637300) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 55531042086981) (lf 1103472079396962336) (lf 55531042086981) (lf 55531042086981)) (lf 6778560549) (lf 3219847))) (node (node (node (lf 13221798021) (lf 8264916047727113371672) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292645) (lf 119860189937736) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713566560397) (lf 1103509466014089296) (lf 112713566560397) (lf 112713566560397)) (lf 1859763)) (node (node (lf 14026940557) (lf 954862082686615580) (lf 14026940557) (lf 14026940557)) (node (lf 169328347742228) (lf 1008923970986836054) (lf 169328347742228) (lf 169328347742228)) (node (lf 121510330785989) (lf 7674566187574735667212) (lf 121510330785989) (lf 121510330785989)) (lf 3244301)) (node (node (lf 14698111123) (lf 9150503889449974857772) (lf 14698111123) (lf 14698111123)) (node (lf 11732696719620923834398) (lf 134702925594632) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 53332690034775) (lf 882806693175001126) (lf 53332690034775) (lf 53332690034775)) (lf 3342663)) (node (node (lf 12013887651) (lf 954863183272247350) (lf 12013887651) (lf 12013887651)) (node (lf 954875284611965060) (lf 1103486373316771876) (lf 954875284611965060) (lf 954875284611965060)) (lf 1071984270166999206) (lf 94567328940076))) (node (node (node (lf 1269899) (lf 105563317338136) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 954875277900152908) (lf 3154468903) (lf 3154468903)) (node (lf 6375989323) (lf 720660604922314760) (lf 6375989323) (lf 6375989323)) (lf 7986667575)) (node (node (lf 14161240211) (lf 1117002666804314140) (lf 14161240211) (lf 14161240211)) (node (lf 12416639155) (lf 1008926170010091610) (lf 12416639155) (lf 12416639155)) (node (lf 5839167561) (lf 1044936278015803404) (lf 5839167561) (lf 5839167561)) (lf 3375389)) (node (node (lf 6375858207) (lf 94566456524844) (lf 6375858207) (lf 6375858207)) (node (lf 106115691421881) (lf 1103486371706159116) (lf 106115691421881) (lf 106115691421881)) (node (lf 8265145767599913156766) (lf 936856486981271620) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3391835)) (node (node (lf 10846928735012479320070) (lf 128655075131446) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7047028807) (lf 1103503965637296166) (lf 7047028807) (lf 7047028807)) (lf 136355080093896) (lf 13422362635)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15033171979) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637880997) (lf 119859653066816) (lf 15637880997) (lf 15637880997)) (node (lf 58829979623499) (lf 134702926594110) (lf 58829979623499) (lf 58829979623499)) (lf 69826438324303)) (node (node (lf 385055) (lf 954846692342661144) (lf 385055) (lf 385055)) (node (lf 1369121227842879504) (lf 136353133035596) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 123709085573321) (lf 999906875724562440) (lf 123709085573321) (lf 123709085573321)) (lf 2105533)) (node (node (lf 954862087250813060) (lf 14630469660) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 106115288703129) (lf 128657893703776) (lf 106115288703129) (lf 106115288703129)) (node (lf 12691792315561036808216) (lf 828753601236353050) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 3178801)) (node (node (lf 87046200935750735069642768) (lf 954862083760619572) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5033730115) (lf 1103469879971020826) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 999913472794427462) (lf 6913040483) (lf 6913040483)) (lf 3342703))) (node (node (node (lf 4630585349) (lf 900803493189877784) (lf 4630585349) (lf 4630585349)) (node (lf 15772016811) (lf 8634031099575349706824) (lf 15772016811) (lf 15772016811)) (node (lf 8634058124478159274122) (lf 1103509465208782916) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 974899)) (node (node (lf 1140957193) (lf 1008889887871205400) (lf 1140957193) (lf 1140957193)) (node (lf 12148170915) (lf 1117009263874310228) (lf 12148170915) (lf 12148170915)) (node (lf 14295916739) (lf 666609715362562060) (lf 14295916739) (lf 14295916739)) (lf 3227907)) (node (node (lf 1677893641) (lf 9150395803058917769260) (lf 1677893641) (lf 1677893641)) (node (lf 104466222563482) (lf 136355146301546) (lf 104466222563482) (lf 104466222563482)) (node (lf 999920078253867210) (lf 999887084515278880) (lf 999920078253867210) (lf 999920078253867210)) (lf 3408193)) (node (node (lf 1335331) (lf 128654940913716) (lf 1335331) (lf 1335331)) (node (lf 112713432342723) (lf 1103486373048336416) (lf 112713432342723) (lf 112713432342723)) (lf 61029942616103) (lf 3408255))) (node (node (node (lf 581639) (lf 7896017195049270280216) (lf 581639) (lf 581639)) (node (lf 97318390243469) (lf 123158724870216) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793800333) (lf 1103512766159634536) (lf 121509793800333) (lf 121509793800333)) (lf 2007253)) (node (node (lf 936845490254913676) (lf 954863182198259740) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 9002857885867424759972) (lf 1008923972731666518) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653364884) (lf 7453223273088327909388) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3211535)) (node (node (lf 15944730714125) (lf 116559775957036) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575583) (lf 134704133701640) (lf 12953575583) (lf 12953575583)) (node (lf 69825364451407) (lf 999900283486847014) (lf 69825364451407) (lf 69825364451407)) (lf 3342667)) (node (node (lf 55528894341157) (lf 963870382527004726) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217785703672605851654) (lf 1103496268921569316) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1908841) (lf 98962757812235))) (node (node (node (lf 42334217805837) (lf 8265042148516679974936) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468967) (lf 8265105227498765598796) (lf 7449468967) (lf 7449468967)) (node (lf 7449862223) (lf 909815090625380360) (lf 7449862223) (lf 7449862223)) (lf 16577781975)) (node (node (lf 46732801155093) (lf 112156897542172) (lf 46732801155093) (lf 46732801155093)) (node (lf 16577405111) (lf 14630551642) (lf 16577405111) (lf 16577405111)) (node (lf 8120967255) (lf 7674539170375017906196) (lf 8120967255) (lf 8120967255)) (lf 3178785)) (node (node (lf 14966595743) (lf 11543756844) (lf 14966595743) (lf 14966595743)) (node (lf 106115691389089) (lf 1103496267310956556) (lf 106115691389089) (lf 106115691389089)) (node (lf 1004422578034032798) (lf 127555697705030) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3318163)) (node (node (lf 11745419427) (lf 7896107289032050409536) (lf 11745419427) (lf 11745419427)) (node (lf 44535120437257) (lf 1103489672254357546) (lf 44535120437257) (lf 44535120437257)) (lf 131407411962059) (lf 981896874993221643)))) (node (node (node (node (lf 1597573) (lf 819211) (lf 1597573) (lf 1597573)) (node (lf 127555698213028) (lf 9150593972437638709312) (lf 127555698213028) (lf 127555698213028)) (node (lf 120410416455883) (lf 134704134553680) (lf 120410416455883) (lf 120410416455883)) (lf 13503516619794991923246)) (node (node (lf 1187979) (lf 8634040080386325397528) (lf 1187979) (lf 1187979)) (node (lf 11879702701) (lf 963886875201421396) (lf 11879702701) (lf 11879702701)) (node (lf 123709085524113) (lf 127550328717320) (lf 123709085524113) (lf 123709085524113)) (lf 140753864720572)) (node (node (lf 14429708441) (lf 1117015860944044060) (lf 14429708441) (lf 14429708441)) (node (lf 136901614280857) (lf 1117015861346893920) (lf 136901614280857) (lf 136901614280857)) (node (lf 1558297154224275530) (lf 855785095008075808) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3326257)) (node (node (lf 123705863954585) (lf 963869283015376948) (lf 123705863954585) (lf 123705863954585)) (node (lf 15235326147) (lf 134702523695130) (lf 15235326147) (lf 15235326147)) (lf 15504007363) (lf 3506547))) (node (node (node (lf 2483200005) (lf 1035911484024258584) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131685) (lf 8043744296414825070664) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921869) (lf 134705073340486) (lf 44535388921869) (lf 44535388921869)) (lf 2023669)) (node (node (lf 2214731785) (lf 128653061865496) (lf 2214731785) (lf 2214731785)) (node (lf 12282388627) (lf 1053958869493825620) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 8559955859918876213260) (lf 14430134419) (lf 14430134419)) (lf 3178761)) (node (node (lf 12416458905) (lf 7822320301741961707564) (lf 12416458905) (lf 12416458905)) (node (lf 1581245) (lf 134700106678280) (lf 1581245) (lf 1581245)) (node (lf 999919527894007962) (lf 828753601907441700) (lf 999919527894007962) (lf 999919527894007962)) (lf 3178821)) (node (node (lf 3422871587) (lf 900819987743703094) (lf 3422871587) (lf 3422871587)) (node (lf 112713432342661) (lf 1103496268653133856) (lf 112713432342661) (lf 112713432342661)) (lf 108203214782563847118798886) (lf 83569594793995))) (node (node (node (lf 9740205143286557491204) (lf 819738701776470040) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 846773498580123788) (lf 13422592072) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 990904631520952460) (lf 738667307118723080) (lf 990904631520952460) (lf 990904631520952460)) (lf 8121147495)) (node (node (lf 1220755) (lf 1053947873035026460) (lf 1220755) (lf 1220755)) (node (lf 9002857885867424645268) (lf 126458199326806) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 828755799320117260) (lf 1761367) (lf 1761367)) (lf 3326223)) (node (node (lf 1279038238836817932) (lf 981879283478380588) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819292319) (lf 1103463281961631756) (lf 12819292319) (lf 12819292319)) (node (lf 105785658228184424395685918) (lf 1044936280029069354) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3342673)) (node (node (lf 12148056227) (lf 1008906378800791606) (lf 12148056227) (lf 12148056227)) (node (lf 1646665) (lf 1103475378334548006) (lf 1646665) (lf 1646665)) (lf 66527500738633) (lf 100062269456395))) (node (node (node (lf 95117487743109) (lf 9150485864056349065240) (lf 95117487743109) (lf 95117487743109)) (node (lf 12819243183) (lf 119860458373196) (lf 12819243183) (lf 12819243183)) (node (lf 14966972619) (lf 765702099425329160) (lf 14966972619) (lf 14966972619)) (lf 2039929)) (node (node (lf 99516071190675) (lf 963886874261880860) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651925158) (lf 128657491050586) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120885273) (lf 828753600833699860) (lf 8120885273) (lf 8120885273)) (lf 3326241)) (node (node (lf 1564831) (lf 7822320306140008218676) (lf 1564831) (lf 1564831)) (node (lf 141300197744801) (lf 1103469879568367636) (lf 141300197744801) (lf 141300197744801)) (node (lf 53332689952801) (lf 1044946176573243466) (lf 53332689952801) (lf 53332689952801)) (lf 3375461)) (node (node (lf 15503581351) (lf 918839883811356736) (lf 15503581351) (lf 15503581351)) (node (lf 7047094345) (lf 1103503965905731626) (lf 7047094345) (lf 7047094345)) (lf 130857656139978) (lf 112158642372619))))) (node (node (node (node (node (lf 90117) (lf 117656200593419) (lf 90117) (lf 90117)) (node (lf 12416508069) (lf 954868680830386240) (lf 12416508069) (lf 12416508069)) (node (lf 127557309112516) (lf 1103489672657010736) (lf 127557309112516) (lf 127557309112516)) (lf 876621)) (node (node (lf 7527046280383705464964) (lf 918817895323631640) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226791) (lf 13691027532) (lf 12819226791) (lf 12819226791)) (node (lf 101553310987325458780586000) (lf 12348604424) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1153058410315284712)) (node (node (lf 117110136316053) (lf 1117009263874179100) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953526455) (lf 15033204832) (lf 12953526455) (lf 12953526455)) (node (lf 5704851481) (lf 936830091722801172) (lf 5704851481) (lf 5704851481)) (lf 3227943)) (node (node (lf 53330676293663) (lf 7896125296833490157620) (lf 53330676293663) (lf 53330676293663)) (node (lf 9445602264933595545776) (lf 1103486372243030036) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 141302345375905) (lf 1071978769453793374) (lf 141302345375905) (lf 141302345375905)) (lf 3228009))) (node (node (node (lf 1597587) (lf 15436177510) (lf 1597587) (lf 1597587)) (node (lf 10994736874783047434250) (lf 136352327729216) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 129206509461699) (lf 134702925660222) (lf 129206509461699) (lf 129206509461699)) (lf 131407411994799)) (node (node (lf 1433739) (lf 981868288362102808) (lf 1433739) (lf 1433739)) (node (lf 12953460881) (lf 119860995244116) (lf 12953460881) (lf 12953460881)) (node (lf 1008921229322158224) (lf 6051198665889813790732) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 17249018081)) (node (node (lf 117658348617874) (lf 15435874332) (lf 117658348617874) (lf 117658348617874)) (node (lf 9150449853405433594008) (lf 16643981412) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 122610379350219) (lf 999900283084193824) (lf 122610379350219) (lf 122610379350219)) (lf 3359031)) (node (node (lf 123708011454609) (lf 1008905279289163828) (lf 123708011454609) (lf 123708011454609)) (node (lf 46734412161093) (lf 1103503964831989786) (lf 46734412161093) (lf 46734412161093)) (lf 7047258211) (lf 3449251))) (node (node (node (lf 13221601413) (lf 7527046284777389129752) (lf 13221601413) (lf 13221601413)) (node (lf 3288703013) (lf 963880279876485192) (lf 3288703013) (lf 3288703013)) (node (lf 121510062301387) (lf 1103509465611436106) (lf 121510062301387) (lf 121510062301387)) (lf 2023635)) (node (node (lf 5436219409) (lf 1008900880973791260) (lf 5436219409) (lf 5436219409)) (node (lf 169328347856932) (lf 8486484176279750525014) (lf 169328347856932) (lf 169328347856932)) (node (lf 5704933397) (lf 7674539165976971395084) (lf 5704933397) (lf 5704933397)) (lf 3326217)) (node (node (lf 85232590831888008332066826) (lf 8043699245025388494892) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685058221) (lf 134701583253512) (lf 12685058221) (lf 12685058221)) (node (lf 15101305037) (lf 828755801064947750) (lf 15101305037) (lf 15101305037)) (lf 3227975)) (node (node (lf 11476983971) (lf 918834386253217846) (lf 11476983971) (lf 11476983971)) (node (lf 918844288368394372) (lf 1103475378200330276) (lf 918844288368394372) (lf 918844288368394372)) (lf 135805726941351) (lf 918828891312324652))) (node (node (node (lf 352267) (lf 7896071238244798824472) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 136352864600136) (lf 3288719399) (lf 3288719399)) (node (lf 6376005711) (lf 81368558239752) (lf 6376005711) (lf 6376005711)) (lf 8523800631)) (node (node (lf 1466515) (lf 109957874253852) (lf 1466515) (lf 1466515)) (node (lf 1396180759832092722) (lf 136353804124246) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 16577716439) (lf 909828289194442764) (lf 16577716439) (lf 16577716439)) (lf 3244315)) (node (node (lf 6375612447) (lf 9150593961442522431532) (lf 6375612447) (lf 6375612447)) (node (lf 175926223028256) (lf 1103475376589717516) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025162911) (lf 1071961177267748926) (lf 123710025162911) (lf 123710025162911)) (lf 3277145)) (node (node (lf 99517413499013) (lf 1116992771199893558) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436416071) (lf 134701315047462) (lf 5436416071) (lf 5436416071)) (lf 16712016103) (lf 105561572507659)))) (node (node (node (node (lf 548875) (lf 14630871130) (lf 548875) (lf 548875)) (node (lf 15637880999) (lf 963875880085143616) (lf 15637880999) (lf 15637880999)) (node (lf 15570960585) (lf 1103503966308384816) (lf 15570960585) (lf 15570960585)) (lf 630829)) (node (node (lf 647185) (lf 8634031073187070640152) (lf 647185) (lf 647185)) (node (lf 35737416622125) (lf 128656551526476) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396644407632368042000) (lf 130854232637448) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1153058410180968632)) (node (node (lf 954862087250813074) (lf 14362001436) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16711622839) (lf 126458870415456) (lf 16711622839) (lf 16711622839)) (node (lf 8120967193) (lf 720660607472500762) (lf 8120967193) (lf 8120967193)) (lf 3162411)) (node (node (lf 53330676293661) (lf 7896161325630509187124) (lf 53330676293661) (lf 53330676293661)) (node (lf 9445602263833815416992) (lf 1103496267847827476) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1153045214564843680) (lf 1044942872669372484) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3244399))) (node (node (node (lf 872488965) (lf 16643981323) (lf 872488965) (lf 872488965)) (node (lf 129204227498147) (lf 7896161336625625464904) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634004080183119200394) (lf 1103509464806129726) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 131407344681134)) (node (node (lf 1695919) (lf 8634085116382599184408) (lf 1695919) (lf 1695919)) (node (lf 3557187619) (lf 1008922873220038740) (lf 3557187619) (lf 3557187619)) (node (lf 6107619411) (lf 828743704692031500) (lf 6107619411) (lf 6107619411)) (lf 3162371)) (node (node (lf 1253401) (lf 7822230229749414133804) (lf 1253401) (lf 1253401)) (node (lf 12819194011) (lf 136354877866086) (lf 12819194011) (lf 12819194011)) (node (lf 122610245066907) (lf 8560172043696106668064) (lf 122610245066907) (lf 122610245066907)) (lf 3326271)) (node (node (lf 1008911880453079184) (lf 12080414772) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 97926090784102505085681668) (lf 1103473178908606496) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 13134550210374361710628) (lf 3416479))) (node (node (node (lf 882795696851353733) (lf 774702705502683160) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 97318390292621) (lf 981894678385999944) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301381) (lf 1103512764549021776) (lf 121510062301381) (lf 121510062301381)) (lf 1728691)) (node (node (lf 11879587985) (lf 98962757812252) (lf 11879587985) (lf 11879587985)) (node (lf 99517816152213) (lf 8486511197877514797142) (lf 99517816152213) (lf 99517816152213)) (node (lf 117112149942421) (lf 8191075021639542636556) (lf 117112149942421) (lf 117112149942421)) (lf 3260685)) (node (node (lf 981871590588432522) (lf 918828890439909420) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 11732696719070564040734) (lf 134703328296968) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 69825498701915) (lf 101166210400294) (lf 69825498701915) (lf 69825498701915)) (lf 3162443)) (node (node (lf 15235113123) (lf 8634031089679745056822) (lf 15235113123) (lf 15235113123)) (node (lf 56630687899719) (lf 1103489671851704356) (lf 56630687899719) (lf 56630687899719)) (lf 1108013067185963174) (lf 11543085067))) (node (node (node (lf 1400971) (lf 9150449835259330035736) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 116561923440716) (lf 4228243499) (lf 4228243499)) (node (lf 7449731147) (lf 101165807435784) (lf 7449731147) (lf 7449731147)) (lf 16712130791)) (node (node (lf 1220629) (lf 963882476215304220) (lf 1220629) (lf 1220629)) (node (lf 105015777091751) (lf 8486511200076538052698) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120885333) (lf 828747003763834900) (lf 8120885333) (lf 8120885333)) (lf 3391773)) (node (node (lf 10805829787) (lf 126455380754476) (lf 10805829787) (lf 10805829787)) (node (lf 106115691421873) (lf 1103489670241091596) (lf 106115691421873) (lf 106115691421873)) (node (lf 1008928926708973726) (lf 1044942878038360132) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3539291)) (node (node (lf 10847144907794593103878) (lf 136351656640566) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4899528713) (lf 1103509463195516966) (lf 4899528713) (lf 4899528713)) (lf 1925227) (lf 13422911560)))) (node (node (node (node (lf 1138821) (lf 15033524320) (lf 1138821) (lf 1138821)) (node (lf 15637881009) (lf 1008911876358930496) (lf 15637881009) (lf 15637881009)) (node (lf 99739700883462732043010058) (lf 134703329247300) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 69826438324271)) (node (node (lf 647199) (lf 8043744270026546003992) (lf 647199) (lf 647199)) (node (lf 11215908654132681342992) (lf 13691240524) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709085556937) (lf 1044942872669356040) (lf 123709085556937) (lf 123709085556937)) (lf 2007261)) (node (node (lf 12282175635) (lf 123152013983772) (lf 12282175635) (lf 12282175635)) (node (lf 136902151184565) (lf 9150639026026098540640) (lf 136902151184565) (lf 136902151184565)) (node (lf 12691900401952093700120) (lf 828755800259641370) (lf 12691900401952093700120) (lf 12691900401952093700120)) (lf 3211569)) (node (node (lf 87046201075363972919820304) (lf 116560312827956) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5033746499) (lf 1103472078994309146) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 1044949469739221062) (lf 7181492323) (lf 7181492323)) (lf 3482023))) (node (node (node (lf 1409392645) (lf 954846689523630104) (lf 1409392645) (lf 1409392645)) (node (lf 15771984035) (lf 116561655005256) (lf 15771984035) (lf 15771984035)) (node (lf 1679437) (lf 1103512763743715396) (lf 1679437) (lf 1679437)) (lf 811059)) (node (node (lf 2214731789) (lf 10201366552) (lf 2214731789) (lf 2214731789)) (node (lf 12148170899) (lf 116556689080404) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 7453151215494289850380) (lf 14295916691) (lf 14295916691)) (lf 3252619)) (node (node (lf 2214797321) (lf 100067101294636) (lf 2214797321) (lf 2214797321)) (node (lf 104466222497946) (lf 15704506474) (lf 104466222497946) (lf 104466222497946)) (node (lf 999920078253867162) (lf 1044923081460072480) (lf 999920078253867162) (lf 999920078253867162)) (lf 3440961)) (node (node (lf 2617548835) (lf 136351522422836) (lf 2617548835) (lf 2617548835)) (node (lf 117111478853827) (lf 1103489671583268896) (lf 117111478853827) (lf 117111478853827)) (lf 57731273252903) (lf 3441023))) (node (node (node (lf 9739988966106397196292) (lf 810731502521712664) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 103915728511117) (lf 9150593976835685220424) (lf 103915728511117) (lf 103915728511117)) (node (lf 990906280989769924) (lf 666609712007053320) (lf 990906280989769924) (lf 990906280989769924)) (lf 2007221)) (node (node (lf 1204243) (lf 12214255644) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759956) (lf 14362116182) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098995421161226388) (lf 8560027917512914272268) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3244303)) (node (node (lf 18143888187405) (lf 9150539918246993887276) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691372719) (lf 134705073340424) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825364451359) (lf 1044936279760633894) (lf 69825364451359) (lf 69825364451359)) (lf 3178833)) (node (node (lf 10773348923200854310916) (lf 8634040096878999814198) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217821732469624815622) (lf 1103503965503078436) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 66527500755045) (lf 12080021511))) (node (node (node (lf 80999653353768227677749252) (lf 8486403077401597247512) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 117661435084876) (lf 7449600047) (lf 7449600047)) (node (lf 14027448523) (lf 936836688792256520) (lf 14027448523) (lf 14027448523)) (lf 16577781943)) (node (node (lf 46732801187861) (lf 1053954470104891420) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819292339) (lf 119855223963738) (lf 12819292339) (lf 12819292339)) (node (lf 6510272537) (lf 828750302298767380) (lf 6510272537) (lf 6510272537)) (lf 3211553)) (node (node (lf 1302683) (lf 100067638165556) (lf 1302683) (lf 1302683)) (node (lf 141300197744825) (lf 1103503963892465676) (lf 141300197744825) (lf 141300197744825)) (node (lf 1843297) (lf 130854232637510) (lf 1843297) (lf 1843297)) (lf 3342687)) (node (node (lf 12282290339) (lf 8633977051981774651456) (lf 12282290339) (lf 12282290339)) (node (lf 7047028805) (lf 134701583482922) (lf 7047028805) (lf 7047028805)) (lf 131407411962027) (lf 112156897542155)))) (node (node (node (node (lf 1204363) (lf 1138788) (lf 1204363) (lf 1204363)) (node (lf 127555698294950) (lf 1053947873035321408) (lf 127555698294950) (lf 127555698294950)) (node (lf 129206509478091) (lf 134705074077790) (lf 129206509478091) (lf 129206509478091)) (lf 13503584176538449985582)) (node (node (lf 1302673) (lf 117657945423896) (lf 1302673) (lf 1302673)) (node (lf 12953460911) (lf 8634040113371674230868) (lf 12953460911) (lf 12953460911)) (node (lf 1008921229322191048) (lf 999913472794427400) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 69826438225983)) (node (node (lf 14429905049) (lf 126450683117596) (lf 14429905049) (lf 14429905049)) (node (lf 12953526425) (lf 15435874404) (lf 12953526425) (lf 12953526425)) (node (lf 1558297154224275482) (lf 882806692772347936) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3375413)) (node (node (lf 123708011454623) (lf 117659824472116) (lf 123708011454623) (lf 123708011454623)) (node (lf 14161633475) (lf 1103489671180615706) (lf 14161633475) (lf 14161633475)) (lf 15504007331) (lf 3252619))) (node (node (node (lf 4630683653) (lf 1053925882802176024) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131661) (lf 8265105225299742343240) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336231399437) (lf 134705744511046) (lf 42336231399437) (lf 42336231399437)) (lf 2007267)) (node (node (lf 3288473609) (lf 136349643374616) (lf 3288473609) (lf 3288473609)) (node (lf 1466531) (lf 136353669906516) (lf 1466531) (lf 1466531)) (node (lf 14698569923) (lf 8781316788803793485836) (lf 14698569923) (lf 14698569923)) (lf 3211529)) (node (node (lf 101715631349909) (lf 7896107278036934131756) (lf 101715631349909) (lf 101715631349909)) (node (lf 1548469) (lf 134700509380616) (lf 1548469) (lf 1548469)) (node (lf 15101305051) (lf 7453250307880231714852) (lf 15101305051) (lf 15101305051)) (lf 3195205)) (node (node (lf 11208532131) (lf 8633977046484216512566) (lf 11208532131) (lf 11208532131)) (node (lf 117111478853765) (lf 1103503965234642976) (lf 117111478853765) (lf 117111478853765)) (lf 128108608643239) (lf 229387))) (node (node (node (lf 9740205143287027277830) (lf 8633895965198249279512) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 846771849111306380) (lf 1117002666804543560) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 990906280989720716) (lf 765688905285599240) (lf 990906280989720716) (lf 990906280989720716)) (lf 8121147479)) (node (node (lf 10403094675) (lf 12885426204) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 1035945570495938646) (lf 1499191) (lf 1499191)) (node (lf 5839151175) (lf 8560054939110678544396) (lf 5839151175) (lf 5839151175)) (lf 3195157)) (node (node (lf 1279039888305586188) (lf 119858310889516) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 864796144030826654) (lf 1103466580496564236) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 105785658223678075989245982) (lf 1044936280431722544) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3391829)) (node (node (lf 99517413499043) (lf 123157516910646) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535120453701) (lf 1103478676869480486) (lf 44535120453701) (lf 44535120453701)) (lf 1621353597059760200) (lf 918839882200645643))) (node (node (node (lf 112711552868493) (lf 900803496814116888) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040468655) (lf 1008918473428697164) (lf 16040468655) (lf 16040468655)) (node (lf 16040714443) (lf 792723697592205320) (lf 16040714443) (lf 16040714443)) (lf 206716307161192)) (node (node (lf 117108257235091) (lf 981901273039798300) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115288719541) (lf 136354072559706) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510256201) (lf 7453250299084138692628) (lf 6510256201) (lf 6510256201)) (lf 3195173)) (node (node (lf 1826975) (lf 8265042163909842763828) (lf 1826975) (lf 1826975)) (node (lf 106115557105825) (lf 1103472078591655956) (lf 106115557105825) (lf 106115557105825)) (node (lf 6510223393) (lf 1071967774337515594) (lf 6510223393) (lf 6510223393)) (lf 3391845)) (node (node (lf 15503646887) (lf 8633995066380284166208) (lf 15503646887) (lf 15503646887)) (node (lf 5436416009) (lf 1103509463463952426) (lf 5436416009) (lf 5436416009)) (lf 130857656139946) (lf 116554944118795))))) (node (node (node (node (node (lf 286725) (lf 119853479051275) (lf 286725) (lf 286725)) (node (lf 15637733541) (lf 8634031095177303195712) (lf 15637733541) (lf 15637733541)) (node (lf 13960290500) (lf 134701986136112) (lf 13960290500) (lf 13960290500)) (lf 876589)) (node (node (lf 918828891648401546) (lf 7896161310237346398232) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16040452263) (lf 1117004865827799116) (lf 16040452263) (lf 16040452263)) (node (lf 12396576851988690042896) (lf 114361557975048) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 9445854497302812360888)) (node (node (lf 117110136283269) (lf 1008923970718318620) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115288719513) (lf 1117015860944076896) (lf 106115288719513) (lf 106115288719513)) (node (lf 8120868889) (lf 1044916484390305812) (lf 8120868889) (lf 8120868889)) (lf 3260711)) (node (node (lf 35736342732825) (lf 8043699249423435006004) (lf 35736342732825) (lf 35736342732825)) (node (lf 9445602264933595545760) (lf 1103489670777962516) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1153045214564942032) (lf 1071984267011932264) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3309929))) (node (node (node (lf 1597603) (lf 15704342539) (lf 1597603) (lf 1597603)) (node (lf 11745468587) (lf 12885934144) (lf 11745468587) (lf 11745468587)) (node (lf 129207314800843) (lf 1103492972131467326) (lf 129207314800843) (lf 129207314800843)) (lf 131407344877774)) (node (node (lf 1695883) (lf 119856968712216) (lf 1695883) (lf 1695883)) (node (lf 864788446912544912) (lf 1008922871475208276) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229187940496) (lf 6124985642184786214924) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 17249018049)) (node (node (lf 117659959230610) (lf 15704342556) (lf 117659959230610) (lf 117659959230610)) (node (lf 12819341483) (lf 1032292) (lf 12819341483) (lf 12819341483)) (node (lf 122610379350171) (lf 1044936279357980704) (lf 122610379350171) (lf 122610379350171)) (lf 3408183)) (node (node (lf 864779649745617040) (lf 123157382692916) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 55530505183301) (lf 1103509462390210586) (lf 55530505183301) (lf 55530505183301)) (lf 6778806309) (lf 3539321))) (node (node (node (lf 11074183301) (lf 7822194189957278826520) (lf 11074183301) (lf 11074183301)) (node (lf 3288702989) (lf 8265123239698251857992) (lf 3288702989) (lf 3288702989)) (node (lf 114912724082829) (lf 1103512764146368586) (lf 114912724082829) (lf 114912724082829)) (lf 2023603)) (node (node (lf 10805715085) (lf 11543085084) (lf 10805715085) (lf 10805715085)) (node (lf 169328347856916) (lf 119861129461846) (lf 169328347856916) (lf 169328347856916)) (node (lf 5704818709) (lf 828750301761896460) (lf 5704818709) (lf 5704818709)) (lf 3178765)) (node (node (lf 10404368998033136959498) (lf 8265060173910305767468) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1564735) (lf 134701985955848) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 828759099599880230) (lf 14832804045) (lf 14832804045)) (lf 3260743)) (node (node (lf 12013854883) (lf 8633995060882726027318) (lf 12013854883) (lf 12013854883)) (node (lf 954873085387358340) (lf 1103478676735262756) (lf 954873085387358340) (lf 954873085387358340)) (lf 1108016365787996386) (lf 981879282806915083))) (node (node (node (lf 614411) (lf 864774698050256920) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 13422805064) (lf 4228259887) (lf 4228259887)) (node (lf 7449747535) (lf 936830091722391560) (lf 7449747535) (lf 7449747535)) (lf 7986798679)) (node (node (lf 1728659) (lf 1053952271081603100) (lf 1728659) (lf 1728659)) (node (lf 1396180759362289702) (lf 14362329174) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 135254830145746) (lf 936849886958714892) (lf 135254830145746) (lf 135254830145746)) (lf 3277083)) (node (node (lf 4228112411) (lf 11543543852) (lf 4228112411) (lf 4228112411)) (node (lf 1441187619047604256) (lf 1103478675124649996) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 122610245099727) (lf 107764488126532) (lf 122610245099727) (lf 122610245099727)) (lf 3342681)) (node (node (lf 810742502000967812) (lf 126456051843126) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729796874311) (lf 1103492970520854566) (lf 57729796874311) (lf 57729796874311)) (lf 15638257865) (lf 1008916277022687304)))) (node (node (node (node (lf 548883) (lf 119855223881739) (lf 548883) (lf 548883)) (node (lf 12416589989) (lf 8634040102376557953088) (lf 12416589989) (lf 12416589989)) (node (lf 127557309112516) (lf 1103509463866605616) (lf 127557309112516) (lf 127557309112516)) (lf 1957999)) (node (node (lf 385035) (lf 116558433779736) (lf 385035) (lf 385035)) (node (lf 35737416605713) (lf 9150639015030982262860) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912858317001) (lf 107756837699592) (lf 114912858317001) (lf 114912858317001)) (lf 2105589)) (node (node (lf 7822230218758660702340) (lf 1117010363385823260) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 136901614297241) (lf 9150621011627589025888) (lf 136901614297241) (lf 136901614297241)) (node (lf 8120770585) (lf 7674566195271317061658) (lf 8120770585) (lf 8120770585)) (lf 3195179)) (node (node (lf 53330676293657) (lf 8043735278220454035508) (lf 53330676293657) (lf 53330676293657)) (node (lf 1597507) (lf 1103509461987557396) (lf 1597507) (lf 1597507)) (node (lf 1153045214430625952) (lf 8191291225207982391364) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3285391))) (node (node (node (lf 1409359877) (lf 16644137080) (lf 1409359877) (lf 1409359877)) (node (lf 15772000427) (lf 8265096218100487585864) (lf 15772000427) (lf 15772000427)) (node (lf 8634058124478226456714) (lf 134703328313412) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 131407076245678)) (node (node (lf 927837191354318986) (lf 123155503644696) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12282405043) (lf 1053958868151599188) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 7010429357724455305228) (lf 14430150867) (lf 14430150867)) (lf 3187075)) (node (node (lf 18143619751945) (lf 7896017206044386557996) (lf 18143619751945) (lf 18143619751945)) (node (lf 12013887643) (lf 15436071014) (lf 12013887643) (lf 12013887643)) (node (lf 122610245001371) (lf 909815090625691680) (lf 122610245001371) (lf 122610245001371)) (lf 3350935)) (node (node (lf 8265006124671624741008) (lf 1116991671688265780) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 97926681079912863791333380) (lf 1103478676466827296) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1892455) (lf 3359103))) (node (node (node (lf 73735) (lf 94568200896536) (lf 73735) (lf 73735)) (node (lf 95119232770189) (lf 8486511190180933402696) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 1103509466953613406) (lf 114912724033677) (lf 114912724033677)) (lf 1108019663920054450)) (node (node (lf 14027071633) (lf 12080021532) (lf 14027071633) (lf 14027071633)) (node (lf 101716973625493) (lf 123159664394326) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330671253) (lf 6272631652368769122316) (lf 121510330671253) (lf 121510330671253)) (lf 3326221)) (node (node (lf 18143888236565) (lf 7896161321232462676012) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575607) (lf 16442245128) (lf 12953575607) (lf 12953575607)) (node (lf 69825498701911) (lf 909828290939273254) (lf 69825498701911) (lf 69825498701911)) (lf 3195211)) (node (node (lf 8338730055520019054755) (lf 116560447045686) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687948871) (lf 134701180829732) (lf 56630687948871) (lf 56630687948871)) (lf 1108016365787996326) (lf 94566456066059))) (node (node (node (lf 1663115) (lf 7822320290746845429784) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 9150539935839179931724) (lf 7449468971) (lf 7449468971)) (node (lf 6375989319) (lf 882793492458504200) (lf 6375989319) (lf 6375989319)) (lf 16712130775)) (node (node (lf 29139004497941) (lf 981896874993221660) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819308727) (lf 123159932829786) (lf 12819308727) (lf 12819308727)) (node (lf 5839167513) (lf 693635711173345300) (lf 5839167513) (lf 5839167513)) (lf 3440925)) (node (node (lf 1319071) (lf 128654404042796) (lf 1319071) (lf 1319071)) (node (lf 106115691421857) (lf 134699570216972) (lf 106115691421857) (lf 106115691421857)) (node (lf 1008928926708908190) (lf 114361557975110) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3162463)) (node (node (lf 10847144912192639614982) (lf 12214845494) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259986953) (lf 1103512761730449446) (lf 57729259986953) (lf 57729259986953)) (lf 7449960491) (lf 109959619084299)))) (node (node (node (node (lf 1204357) (lf 1117015862219309152) (lf 1204357) (lf 1204357)) (node (lf 101166882275492) (lf 8634085138372831739968) (lf 101166882275492) (lf 101166882275492)) (node (lf 99740291179273090748661770) (lf 16443179078) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 69826438291535)) (node (node (lf 647215) (lf 8265105198911463276568) (lf 647215) (lf 647215)) (node (lf 1369129474381430800) (lf 1117004866230616140) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 114912724066449) (lf 114354578571272) (lf 114912724066449) (lf 114912724066449)) (lf 2007229)) (node (node (lf 14429659283) (lf 1053965465221333020) (lf 14429659283) (lf 14429659283)) (node (lf 12416622745) (lf 136354475212896) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 828753601639006240) (lf 1794139) (lf 1794139)) (lf 3244337)) (node (node (lf 87046201075363972919787536) (lf 9150539922645040398388) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13624713411) (lf 1103473178505953306) (lf 13624713411) (lf 13624713411)) (lf 6913024035) (lf 3359091))) (node (node (node (lf 2483134469) (lf 963853888912588824) (lf 2483134469) (lf 2483134469)) (node (lf 8633859947400709554314) (lf 9150539933640156676168) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388921925) (lf 134703730999366) (lf 44535388921925) (lf 44535388921925)) (lf 679987)) (node (node (lf 3288473613) (lf 83571340247064) (lf 3288473613) (lf 3288473613)) (node (lf 1499315) (lf 126458065109076) (lf 1499315) (lf 1499315)) (node (lf 14698602707) (lf 7674512144379207122956) (lf 14698602707) (lf 14698602707)) (lf 3318163)) (node (node (lf 10805780629) (lf 8265006130714777223212) (lf 10805780629) (lf 10805780629)) (node (lf 103366039781530) (lf 16644030584) (lf 103366039781530) (lf 103366039781530)) (node (lf 999920078253801626) (lf 8560199065293870940192) (lf 999920078253801626) (lf 999920078253801626)) (lf 3522881)) (node (node (lf 2885984291) (lf 12080627764) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289283) (lf 134700912394272) (lf 117111747289283) (lf 117111747289283)) (lf 61029808136231) (lf 3539327))) (node (node (node (lf 79791760533807327459983364) (lf 98966247473176) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 846773498580123812) (lf 1008916276150272072) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 936861435992506508) (lf 693631310173929480) (lf 936861435992506508) (lf 936861435992506508)) (lf 2023543)) (node (node (lf 1812111379) (lf 918839882200645660) (lf 1812111379) (lf 1812111379)) (node (lf 9002839869819446395028) (lf 1117010363385938006) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002017000365523092) (lf 8781388846397831544844) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260687)) (node (node (lf 1279039888305635348) (lf 954857687458938924) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115691372703) (lf 134705744510984) (lf 106115691372703) (lf 106115691372703)) (node (lf 105784551419033653416149022) (lf 1071957877524906022) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3211601)) (node (node (lf 10773348927598900822020) (lf 117659958689846) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98531217821735768226848774) (lf 1103509463061299236) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 57731273498697) (lf 12080021515))) (node (node (node (lf 81000833945388945089052676) (lf 8633977029991542095896) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702699) (lf 9150548943038434689100) (lf 11879702699) (lf 11879702699)) (node (lf 14966989007) (lf 999887084514967560) (lf 14966989007) (lf 14966989007)) (lf 16577650871)) (node (node (lf 83418980732527781374738436) (lf 13690830876) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819292327) (lf 126458467762266) (lf 12819292327) (lf 12819292327)) (node (lf 8120885321) (lf 720657308937617428) (lf 8120885321) (lf 8120885321)) (lf 3244321)) (node (node (lf 12819095707) (lf 105565196386356) (lf 12819095707) (lf 12819095707)) (node (lf 106115691323553) (lf 1103509461450686476) (lf 106115691323553) (lf 106115691323553)) (node (lf 6510338129) (lf 936859785516154954) (lf 6510338129) (lf 6510338129)) (lf 3440993)) (node (node (lf 15503515811) (lf 109964048269376) (lf 15503515811) (lf 15503515811)) (node (lf 4899512329) (lf 1103492970789290026) (lf 4899512329) (lf 4899512329)) (lf 131407411765419) (lf 112159514984524)))) (node (node (node (node (lf 1335435) (lf 8456536075) (lf 1335435) (lf 1335435)) (node (lf 127555698294948) (lf 12885721152) (lf 127555698294948) (lf 127555698294948)) (node (lf 120410282221763) (lf 134705745166440) (lf 120410282221763) (lf 120410282221763)) (lf 13503584176538181550126)) (node (node (lf 1433745) (lf 9150548914451132366872) (lf 1433745) (lf 1433745)) (node (lf 12953460909) (lf 117661971955796) (lf 12953460909) (lf 12953460909)) (node (lf 8265082710607389065360) (lf 1044949469739221000) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1720444884563640414)) (node (node (lf 14429905043) (lf 128649974808604) (lf 14429905043) (lf 14429905043)) (node (lf 16711688377) (lf 15704342628) (lf 16711688377) (lf 16711688377)) (node (lf 1558297154224209946) (lf 101165807747104) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3391797)) (node (node (lf 106113677861009) (lf 9150548929844295155764) (lf 106113677861009) (lf 106113677861009)) (node (lf 15235375299) (lf 134700509741082) (lf 15235375299) (lf 15235375299)) (lf 15772442819) (lf 3375481))) (node (node (node (lf 4630814725) (lf 10200776728) (lf 4630814725) (lf 4630814725)) (node (lf 3288703019) (lf 8634040106774604464200) (lf 3288703019) (lf 3288703019)) (node (lf 44535388872717) (lf 134706147213382) (lf 44535388872717) (lf 44535388872717)) (lf 2007251)) (node (node (lf 5435957257) (lf 10201579544) (lf 5435957257) (lf 5435957257)) (node (lf 1466515) (lf 14228111444) (lf 1466515) (lf 1466515)) (node (lf 14698569875) (lf 6051225687487578062860) (lf 14698569875) (lf 14698569875)) (lf 3227913)) (node (node (lf 101165808427156) (lf 109962706092076) (lf 101165808427156) (lf 101165808427156)) (node (lf 1548461) (lf 134700912082952) (lf 1548461) (lf 1548461)) (node (lf 14832853205) (lf 8560054952304818077732) (lf 14832853205) (lf 14832853205)) (lf 3227973)) (node (node (lf 11476967587) (lf 109963377180726) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289221) (lf 1103509462792863776) (lf 117111747289221) (lf 117111747289221)) (lf 131407277777063) (lf 810742494416699403))) (node (node (node (lf 1138699) (lf 100065759117336) (lf 1138699) (lf 1138699)) (node (lf 846773498580074636) (lf 126457259802696) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695823) (lf 792710503452475400) (lf 1695823) (lf 1695823)) (lf 8121147447)) (node (node (lf 12013707411) (lf 1116998268757737500) (lf 12013707411) (lf 12013707411)) (node (lf 65425170161703) (lf 128657222615126) (lf 65425170161703) (lf 65425170161703)) (node (lf 6376054855) (lf 7674638245168773726220) (lf 6376054855) (lf 6376054855)) (lf 3227925)) (node (node (lf 1302559) (lf 1008900881242652716) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 1103469879031496716) (lf 1581121) (lf 1581121)) (node (lf 123710025195735) (lf 882809992917844030) (lf 123710025195735) (lf 123710025195735)) (lf 3490133)) (node (node (lf 12148121765) (lf 9150593966940080570422) (lf 12148121765) (lf 12148121765)) (node (lf 4899528773) (lf 134702523793446) (lf 4899528773) (lf 4899528773)) (lf 1621361843598311496) (lf 1008911876090232843))) (node (node (node (lf 112711552835717) (lf 918817893578801176) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745452199) (lf 8634085144969901506636) (lf 11745452199) (lf 11745452199)) (node (lf 16040845519) (lf 101166210138120) (lf 16040845519) (lf 16040845519)) (lf 141303956300009)) (node (node (lf 117110136283283) (lf 116554944118812) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416639157) (lf 14630764634) (lf 12416639157) (lf 12416639157)) (node (lf 8120967253) (lf 855785094202769428) (lf 8120967253) (lf 8120967253)) (lf 3309861)) (node (node (lf 14966841503) (lf 900818888232075316) (lf 14966841503) (lf 14966841503)) (node (lf 106115288670369) (lf 1103473178103300116) (lf 106115288670369) (lf 106115288670369)) (node (lf 1585320401457250336) (lf 999913478834339920) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3457381)) (node (node (lf 127005875298467) (lf 112163071557696) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729796874249) (lf 1103512761998884906) (lf 57729796874249) (lf 57729796874249)) (lf 130857655943338) (lf 14227767303))))) (node (node (node (node (node (lf 548869) (lf 119856096378970) (lf 548869) (lf 548869)) (node (lf 12416589991) (lf 116561118134336) (lf 12416589991) (lf 12416589991)) (node (lf 127557309112516) (lf 1103492971191943216) (lf 127557309112516) (lf 127557309112516)) (lf 827469)) (node (node (lf 918828891447050372) (lf 8265096191712208519192) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16040583343) (lf 112158642569292) (lf 16040583343) (lf 16040583343)) (node (lf 12396644407632502292496) (lf 122058139484168) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1153058410315284664)) (node (node (lf 810731505810817156) (lf 117654455762972) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 136902151184567) (lf 123153758847072) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120967241) (lf 8560226080294565445652) (lf 8120967241) (lf 8120967241)) (lf 3309863)) (node (node (lf 53328528777241) (lf 112162266251316) (lf 53328528777241) (lf 53328528777241)) (node (lf 9445602264933595480224) (lf 134700107087892) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1013431976714698912) (lf 936856480001867844) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3342697))) (node (node (node (lf 873787397950750852) (lf 15704612970) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 129204361732267) (lf 112163608428616) (lf 129204361732267) (lf 129204361732267)) (node (lf 129207314768067) (lf 1103496270666399806) (lf 129207314768067) (lf 129207314768067)) (lf 131407344877742)) (node (node (lf 1433759) (lf 981868290106933272) (lf 1433759) (lf 1433759)) (node (lf 1466419) (lf 123159530176596) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 6272559594774731063308) (lf 1728595) (lf 1728595)) (lf 17248821441)) (node (node (lf 117659959279768) (lf 1117021358502264860) (lf 117659959279768) (lf 117659959279768)) (node (lf 12819259563) (lf 136347898544228) (lf 12819259563) (lf 12819259563)) (node (lf 121510733373595) (lf 882793492593016864) (lf 121510733373595) (lf 121510733373595)) (lf 3424567)) (node (node (lf 1008894837821472912) (lf 9150593965840568942644) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 55531042054213) (lf 1103512760925143066) (lf 55531042054213) (lf 55531042054213)) (lf 7047258149) (lf 3187075))) (node (node (node (lf 13221666949) (lf 7895981166252251250712) (lf 13221666949) (lf 13221666949)) (node (lf 3020201997) (lf 8486484168583169130568) (lf 3020201997) (lf 3020201997)) (node (lf 121509793849541) (lf 1103503968455868496) (lf 121509793849541) (lf 121509793849541)) (lf 1859795)) (node (node (lf 11879456909) (lf 1116987273641295900) (lf 11879456909) (lf 11879456909)) (node (lf 1387137825643986964) (lf 9150566962934502342742) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1531270608053633044) (lf 720652910891106316) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3195149)) (node (node (lf 14698143899) (lf 112161729380396) (lf 14698143899) (lf 14698143899)) (node (lf 69823350956087) (lf 16443179016) (lf 69823350956087) (lf 69823350956087)) (node (lf 1826911) (lf 855785095410728998) (lf 1826911) (lf 1826911)) (lf 3293511)) (node (node (lf 15235080355) (lf 112162400469046) (lf 15235080355) (lf 15235080355)) (node (lf 954875284410613892) (lf 134702523777060) (lf 954875284410613892) (lf 954875284410613892)) (lf 9076870068535266394278) (lf 94564711235595))) (node (node (node (lf 1155211) (lf 8633941001194523066392) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 1117002667207360584) (lf 7449485359) (lf 7449485359)) (node (lf 5302214727) (lf 1044916484389896200) (lf 5302214727) (lf 5302214727)) (lf 7986798647)) (node (node (lf 12013756563) (lf 13422362652) (lf 12013756563) (lf 12013756563)) (node (lf 1396180759832092710) (lf 1117010363788755030) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 6510272597) (lf 999900281742016524) (lf 6510272597) (lf 6510272597)) (lf 3326235)) (node (node (lf 6375596059) (lf 1116987273641754668) (lf 6375596059) (lf 6375596059)) (node (lf 175926222913568) (lf 134702523580428) (lf 175926222913568) (lf 175926222913568)) (node (lf 1008928926708973774) (lf 909834889216999492) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3359067)) (node (node (lf 1368103) (lf 1035927978309894198) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 1103496269055787046) (lf 44535120453641) (lf 44535120453641)) (lf 16712016073) (lf 13422362631)))) (node (node (node (node (lf 548899) (lf 123154631262304) (lf 548899) (lf 548899)) (node (lf 15637815461) (lf 117660629778496) (lf 15637815461) (lf 15637815461)) (node (lf 1663051) (lf 1103512762401538096) (lf 1663051) (lf 1663051)) (lf 69826438324327)) (node (node (lf 385031) (lf 9150539907251877609496) (lf 385031) (lf 385031)) (node (lf 11215908654132681342992) (lf 1053954471447314508) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709085573325) (lf 936856480001851400) (lf 123709085573325) (lf 123709085573325)) (lf 2105565)) (node (node (lf 954862087049461892) (lf 119853479051292) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953526453) (lf 1035951068054077536) (lf 12953526453) (lf 12953526453)) (node (lf 12691900407449786155080) (lf 7453223280784909303834) (lf 12691900407449786155080) (lf 12691900407449786155080)) (lf 3244331)) (node (node (lf 87045020344130017658339344) (lf 8265096207105371308084) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 4765294659) (lf 1103512760522489876) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 8560226106682844512324) (lf 1859683) (lf 1859683)) (lf 3309935))) (node (node (node (lf 2483101701) (lf 810731499300290584) (lf 2483101701) (lf 2483101701)) (node (lf 11745452195) (lf 954873078876897352) (lf 11745452195) (lf 11745452195)) (node (lf 8634058123378647646346) (lf 1103492972534120516) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1076488969238724782)) (node (node (lf 1187857) (lf 9150593950447406153752) (lf 1187857) (lf 1187857)) (node (lf 1482931) (lf 14227898452) (lf 1482931) (lf 1482931)) (node (lf 14698586323) (lf 7231790286609372577804) (lf 14698586323) (lf 14698586323)) (lf 3195139)) (node (node (lf 2214797333) (lf 98967589650476) (lf 2214797333) (lf 2214797333)) (node (lf 104466222563498) (lf 1117019159881777254) (lf 104466222563498) (lf 104466222563498)) (node (lf 120410684874907) (lf 936836688792567840) (lf 120410684874907) (lf 120410684874907)) (lf 3375425)) (node (node (lf 1008911880453030032) (lf 126455917625396) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 97926681115941660810297348) (lf 134702523744288) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 61029942616135) (lf 3383707))) (node (node (node (lf 319495) (lf 9150359763266782461976) (lf 319495) (lf 319495)) (node (lf 103915460059277) (lf 8634085142770878251080) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510062301325) (lf 1103512765488545886) (lf 121510062301325) (lf 121510062301325)) (lf 2040053)) (node (node (lf 14027202705) (lf 1116991671687872540) (lf 14027202705) (lf 14027202705)) (node (lf 103915996881045) (lf 9150593984532266614870) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269653364932) (lf 7010501415318493364236) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3162383)) (node (node (lf 18143888236557) (lf 954857685714108460) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575599) (lf 134703730999304) (lf 12953575599) (lf 12953575599)) (node (lf 69825364451415) (lf 936849888703545382) (lf 69825364451415) (lf 69825364451415)) (lf 3244363)) (node (node (lf 1351717) (lf 9150539923744552026166) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 1103492970386636836) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1108016365720846502) (lf 918833285130780683))) (node (node (node (lf 1155085) (lf 7896107267041817853976) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 954875279644983372) (lf 4228243495) (lf 4228243495)) (node (lf 7449731143) (lf 87965628104712) (lf 7449731143) (lf 7449731143)) (lf 16712130743)) (node (node (lf 46731190542357) (lf 1008918473160097820) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639143) (lf 9150593986731289870426) (lf 12416639143) (lf 12416639143)) (node (lf 6510272585) (lf 7453178241490100633620) (lf 6510272585) (lf 6510272585)) (lf 3522845)) (node (node (lf 12819112095) (lf 136350985551916) (lf 12819112095) (lf 12819112095)) (node (lf 106115691389105) (lf 1103492968776024076) (lf 106115691389105) (lf 106115691389105)) (node (lf 1008928926440472734) (lf 122058139484230) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3277151)) (node (node (lf 10847144912193109417990) (lf 7822320312737077985344) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436416069) (lf 134702523826218) (lf 5436416069) (lf 5436416069)) (lf 61030076604459) (lf 954875276826345483)))) (node (node (node (node (lf 1335429) (lf 819207) (lf 1335429) (lf 1335429)) (node (lf 127555161342116) (lf 123158187999296) (lf 127555161342116) (lf 127555161342116)) (node (lf 99740291233317385788735498) (lf 134703731900490) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 69826438291503)) (node (node (lf 81605370723245044590002182) (lf 963853889852588056) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1369129474381414416) (lf 8265105231896812109908) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 123709085556881) (lf 122052099489800) (lf 123709085556881) (lf 123709085556881)) (lf 1810621)) (node (node (lf 12282224793) (lf 15033171996) (lf 12282224793) (lf 12282224793)) (node (lf 16711622837) (lf 15033417824) (lf 16711622837) (lf 16711622837)) (node (lf 52232909840411) (lf 8560081971703559094304) (lf 52232909840411) (lf 52232909840411)) (lf 3309873)) (node (node (lf 106113677910169) (lf 8265105214304626065460) (lf 106113677910169) (lf 106113677910169)) (node (lf 14161584323) (lf 1103478676064174106) (lf 14161584323) (lf 14161584323)) (lf 15772475619) (lf 3391859))) (node (node (node (lf 4630618117) (lf 83569594826776) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 954873080621727816) (lf 1417261) (lf 1417261)) (node (lf 5436448843) (lf 134704133701702) (lf 5436448843) (lf 5436448843)) (lf 1666396739890462770)) (node (node (lf 5435957261) (lf 126454038577176) (lf 5435957261) (lf 5435957261)) (node (lf 12282388643) (lf 128657088397396) (lf 12282388643) (lf 12282388643)) (node (lf 14430134467) (lf 8191020978444014092300) (lf 14430134467) (lf 14430134467)) (lf 3449251)) (node (node (lf 12416393365) (lf 105564659515436) (lf 12416393365) (lf 12416393365)) (node (lf 104465551409306) (lf 134699569741832) (lf 104465551409306) (lf 104465551409306)) (node (lf 990912328639266970) (lf 8560226086891635212320) (lf 990912328639266970) (lf 990912328639266970)) (lf 3547567)) (node (node (lf 2886000675) (lf 105565330604086) (lf 2886000675) (lf 2886000675)) (node (lf 117111747322053) (lf 1103492970118201376) (lf 117111747322053) (lf 117111747322053)) (lf 108203214782563847118798918) (lf 918817891967762443))) (node (node (node (lf 9740205138888510980100) (lf 7896026202248525037592) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 792728653582860428) (lf 1035937872303915080) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990906280989769868) (lf 720652908340805640) (lf 990906280989769868) (lf 990906280989769868)) (lf 8523817079)) (node (node (lf 5570207763) (lf 105559827677212) (lf 5570207763) (lf 5570207763)) (node (lf 9002857884217955877012) (lf 117656200708182) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653250196) (lf 828753600296828940) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3293455)) (node (node (lf 1279039888305635340) (lf 117659287601196) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12819292335) (lf 134706147213320) (lf 12819292335) (lf 12819292335)) (node (lf 105785658228184424664121374) (lf 8560081977201117233194) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3244369)) (node (node (lf 11611185315) (lf 119858981978166) (lf 11611185315) (lf 11611185315)) (node (lf 98531217821735768159698950) (lf 1103512761596231716) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 66527500755017) (lf 98964502642699))) (node (node (node (lf 81000834017446539126980612) (lf 109961363914776) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 981896875664425036) (lf 11879702695) (lf 11879702695)) (node (lf 16040730831) (lf 1044923081459761160) (lf 16040730831) (lf 16040730831)) (lf 1117028512710705334)) (node (node (lf 83418980840614172431630340) (lf 1117004865827602460) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16577454263) (lf 1035947769519194202) (lf 16577454263) (lf 16577454263)) (node (lf 5839069209) (lf 7674566191972782178324) (lf 5839069209) (lf 5839069209)) (lf 3277089)) (node (node (lf 14966579355) (lf 9150449850652492824628) (lf 14966579355) (lf 14966579355)) (node (lf 141300197744817) (lf 1103512759985618956) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510338081) (lf 999910180299456586) (lf 6510338081) (lf 6510338081)) (lf 3514795)) (node (node (lf 12282355879) (lf 9150485886046581620800) (lf 12282355879) (lf 12282355879)) (node (lf 57729259970569) (lf 1103496269324222506) (lf 57729259970569) (lf 57729259970569)) (lf 129207851638955) (lf 13690830859)))) (node (node (node (node (lf 1597579) (lf 9329164388) (lf 1597579) (lf 1597579)) (node (lf 10994466657705893576714) (lf 1116998268758032448) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 129206375243971) (lf 134706147819630) (lf 129206375243971) (lf 129206375243971)) (lf 110621361574202983892762670)) (node (node (lf 1695889) (lf 963853891597418520) (lf 1695889) (lf 1695889)) (node (lf 11879686289) (lf 9150548947436481200212) (lf 11879686289) (lf 11879686289)) (node (lf 941365585509941392) (lf 5682263784414951669772) (lf 941365585509941392) (lf 941365585509941392)) (lf 1720444884563640382)) (node (node (lf 14429905055) (lf 819228) (lf 14429905055) (lf 14429905055)) (node (lf 136902151184537) (lf 1117021358502264932) (lf 136902151184537) (lf 136902151184537)) (node (lf 1558295504352788506) (lf 909828290536620064) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3424565)) (node (node (lf 123705863905425) (lf 981883681524891700) (lf 123705863905425) (lf 123705863905425)) (node (lf 1017928978064244931) (lf 1103492969715548186) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 15772442787) (lf 3408249))) (node (node (node (lf 10000375941) (lf 1116976278524887064) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 117661166649416) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436448781) (lf 1103496271471706186) (lf 5436448781) (lf 5436448781)) (lf 2007219)) (node (node (lf 3288604689) (lf 918828887084204060) (lf 3288604689) (lf 3288604689)) (node (lf 1482805) (lf 1117009264277127252) (lf 1482805) (lf 1482805)) (node (lf 8043744303020015894674) (lf 828747003226963980) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3260681)) (node (node (lf 1269787) (lf 9150485875051465343020) (lf 1269787) (lf 1269787)) (node (lf 12953559221) (lf 134701180551176) (lf 12953559221) (lf 12953559221)) (node (lf 14832853197) (lf 8560081973902582349860) (lf 14832853197) (lf 14832853197)) (lf 3162439)) (node (node (lf 12013838499) (lf 9150485880549023481910) (lf 12013838499) (lf 12013838499)) (node (lf 954875284611965122) (lf 1103512761327796256) (lf 954875284611965122) (lf 954875284611965122)) (lf 135805324288167) (lf 819749693805658123))) (node (node (node (lf 106507) (lf 7379562404179991855128) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 128656283091016) (lf 1433647) (lf 1433647)) (node (lf 5436465227) (lf 693635708220506120) (lf 5436465227) (lf 5436465227)) (lf 8523800679)) (node (node (lf 14161191059) (lf 954873077803057180) (lf 14161191059) (lf 14161191059)) (node (lf 1396149973036711974) (lf 9150639020528540401750) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 7986667591) (lf 8560081960708442816524) (lf 7986667591) (lf 7986667591)) (lf 3162395)) (node (node (lf 2214846491) (lf 8634085127377715462188) (lf 2214846491) (lf 2214846491)) (node (lf 35738356162593) (lf 1103472078054785036) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025195727) (lf 104465953243198) (lf 123710025195727) (lf 123710025195727)) (lf 3178841)) (node (node (lf 11611185285) (lf 1053942375477182518) (lf 11611185285) (lf 11611185285)) (node (lf 57729259987013) (lf 1103486373450989606) (lf 57729259987013) (lf 57729259987013)) (lf 1621361843598295112) (lf 105559827677195))) (node (node (node (lf 774698310208405636) (lf 8633995044390051610648) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819226795) (lf 123158993305676) (lf 12819226795) (lf 12819226795)) (node (lf 1712209) (lf 792726996127137800) (lf 1712209) (lf 1712209)) (lf 136905775456441)) (node (node (lf 99516071190661) (lf 1053958868151468060) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107974297) (lf 1117012562812010586) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510256153) (lf 882806691967041556) (lf 6510256153) (lf 6510256153)) (lf 3162407)) (node (node (lf 1318945) (lf 109963242962996) (lf 1318945) (lf 1318945)) (node (lf 141300197630113) (lf 1103478675661520916) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025113761) (lf 1044949475108126800) (lf 123710025113761) (lf 123710025113761)) (lf 3359079)) (node (node (lf 1035927981531652258) (lf 9150503900445091135552) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7047028745) (lf 134702523875376) (lf 7047028745) (lf 7047028745)) (lf 129207784521898) (lf 14227767307))))))
set_option maxRecDepth 524288 in
private def p29853 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1abc00846ab8d56004273bc0b9009a39da715c04f1c553b1e0af8ec69c3f19ac70f4e218cda3882702c33b1c0937f619d8dfc8eeb01ac3ba468b8c9e1a2a6dcc64f1b7137a60228de89b77193c6dd4db1819a36c2214c06d0851021e03380868107019c04142d58ca60b5216bc65305ad10ae036842a885f01b4217423580d608d2341c64f0d05134632884d08103019c040407f80ce01fa042c0670109135e32884d689a7194426944cf8ca2133a26ac65109a90b4e32982d285b3194c16c42d18ca60b42342c64f0d091a2632786888d0f193c34340e980d203a20a5c069029539e609b8e789b9b194c6e64ecf850e3972766c13303213b2e0b68139024139de73b80529d9305b409a8e349d8f018406a814d0281016e2bd83fb00b53b162ce80269d8719b4341429384ca02fc1494dbd8afe36f2149c35f05253b062b6856f096a14da75fc0cd093d0e26347869707050e061c4869107011d4639687508dbf1e9c36f4ebd80be02d4120803500e53aee01183c69d73036c0134eb782da0bbc0904eb582da02b2759c025078d3ac6140862e9d0f393c0f5c04f03d51b560548e86812f1b5404b4eaf819e3ab623a80ac8dff1bfc03b4eab853602b2754c35f031d3a9e39f86b89d4b1b843a04ea382720692750c30905f1390672080969c5709a4715474d8f521d323a1c06b04ea02b2216c06d08591b4e06581a68ab71a6c2ad46cf812e1b3c36987a70f361ae43a18055000e0f3a74dc0970d9e1b4c3d3879b0d721d0c74d83ce886301b42184e9f84ee02b274ec3f10905016e02d86f503293a6e00380569d3300ac03b4e978d7a1c3a745c0bb08ce3a2a749c45f009a0e4c7494e95809a3a4e1f383d09d230a0431546d98db2025a1a5c69b06953a3e04b86cf0f4e1ae402b4da78af2369a746c6bd0ead3a2e1f686b3809a1aca744c6cf012d38b671681ea9d0f029c31547978f561e5c31b4e7f809a39fa742c6bd0e293a0e05c8e81809a016a73fc02f00a539f61af82949cf715e42444e419c8207ba39ec79b0e7939e606c8e588e931cb43a446ff8dfe025a368c6d1012d369e04b84891b4e1b3a73bc6f5031d39d602680b100e60154739c6bd0d9139c62a48b06843f018c10f46cd8eb21cb43664e3780ce031c1288e369cdf06842c64e6d8f421cca735c6570cf539a63d887698f561da23d0c7a30f411b5e36b80968eb71eac3ad4e678cc215343504e658716398e0628e249cc311dc31547ad8f5e1eb470e46db8db61ea435d4e5f88fa18aa72ec4770159396e23e856c9cb305e417681208e171e9c38547038f361c0a37ac6f50d7b1e6c35e4e57813a0692722ce190cf51c363868e450521386e70d867a8d8f1ea43634e4d8f521c32720ce410e0538fe0278e4c8e0f019c064807e8dff1b3c3d386c48d6b02d412082908d5b1bfc38386ad0d6a1ae43a38e3e9cab1b4c04b46b3812e1b3c36986ad0d661ae43a18e3f9c7e015a729c09707a21b4c728c79b0e85393e38387710e8d39360db81ea9c97025c36786ad0e220a42724c073051e391e3638e458f521c4a721c06d08e602b2720c79b0da51c5e35a87169c7f001c1e84e2580ce389271ec0531c4f025c71386b88dcb1e343724e339c661bfa71dc7a70dfd1b863d486e08e7f1e9c39f4e398de2064271bc04100fd38d606c81209c671e9c35c4e318f521b6a6e2c06d1b8938be35a87069c5b1c1c04b86b50dad38ae0db81e89c530a3c04b87111c4f1e9c3674e25807e01fa6cfc6571b3d388e32883b70a8a133a710c6510d0d071e0e281c70c99387e32785e10d05387632b86a09c370b1470cc79f0e3b1eac38e4e158ca6385235bc7a10d6e1ccc1b04e1785120d8270ac2ad05a5384e07582c49c2319bc32786a5060e1a1a707c635058938366e380269c17198c3504e09831a0d8a703c72f0e471ebc3914e058c9e0abc18c82d29c07062c1b1471f8e3e0d8c35b87329c031eb43d7871a9bff0aa41624dfd8ca20abc08182d29bf714fc34c4df98d4a193c18e86868ecf1d9c3d786e89bef1ebc3b34df58d6e1c9c17146ed8dda37ce3d1871e9be3008401185a08eeb09f411a44a58f421e8c3ba449b8936027c2524def837e06f419a4ded86620cd403581bd04fe08d26f5c68f0d2e15040d481a702de0e0a6f4c2cb1bcf03740834de58ca60c3c19f82d09bc704d46f0c0d9020d377e5418ddd9522174c544468b8d461a2a6edcdcf193a0fa464a4001800a000413181eb1bb30a4437f87a70e21375e19e83349bab026c04f856c8e531e9c3944dd386821a626e8c09f0152069a6e7c3f907c632626e6c33b055e0b426e5c1710ad9372605280269b8f06fc0e0864c9b8b11e42184dc38cda159a6e0c47d015936fe2a184569b7b11d40b885689b771a943454db98cd61a22243c45f090d36de01183970732043c165864c8edb1e9c3b64db581b204220d7c54308b506a60d7809b035136ce327868a9b6315fc6d7c475094536b605381aa9b57032c1524da989061cfc6d3c7a70ea5369607c81db004d160e13d862c8b03160c2c086988ad701b41ca8da48acf15ac05485669b4b110423984288ef71eac3bd4da38c7a150c34c4da1892212640564d9f8cf61a7c3ce8d9d8f5e1eb2074c0e90295366e6cd8aa709d62b326cdc4f109fa2a726ccc4b10966009a6cbc631058536560e1827d03fd) (ReplayFast.packedGroup 6 0x15047c347f58c121fd2807c06d00d214f480746698cd20b8a808c06700d60962807c4af0a6d4036033806b04b5402e1908ffaa0130c7c7fd500780563d562338f54a00b1a5c347813720073b241c24827903618044134df59bea1eca7c2c6531f09400625184569fff00ac02a8e730f213ff630685fc9ff719b43434cc382a605346614ff98d2e0e2a7fbc66d0d4a1a1a123c71d048e0b220e5c68d039307240e5864c9feb19340e583349fe715bc04d84a09fe3033c2504fef809e06cc3554fed88d60e4c2da83d69fd716d41ea4fe980ca11a43bb4fe784de05a472a4fe581fe0b627f1c65f0d3d3f86065816f01593f7e0658fdd82e202b252ec5d914b93f6e3048b249fb3175c2e98a589faf2c8c304896e8f5b1eb43ce4fd59f8602b403483349fa73d1c1e74e699cd2146a7e8c0cd018a32d2173c46107ce3d441ea42df85be18c4173421f8472087a7e7c43900e93f36022810c9f971a8c34c4fc982de3f0272bc37102de395c1ad4fc79d1a12127e2ce7300e53b8601d8ee09f8701ac13f80ac8db70fd426286db00a93f0613c835a8db71b6c07a4fbf8e620d8a7dec049004d3eee0da823f043d3ee62cc86730c993ede04f809d0c550a86150834100f609627dac261036a08e41104fb388de16bc1e84fb182e603840944083818e020a6f9cdf30e653ebe1a682b5065d18462a886110d393eb623e85829f5706842a083c89b770c746dd4fa983ba0b427d3c6a50d313e962a086989f4715042674111896a14ca085c111002a042a7d0c4af1c453e7e13f835a9f3b12bc2674f9b819212821e4c58d0b120e2c7808384877f0efc00c83c89f33032404143c1808611241ca83c09f2f14f425784d09f2b108479f4f93855e0cd27c8c4af09a93e3e18882d89f1b0a143174f8b895a134a7c4c2a9068e0b8a7c3c4ad09a13e1619f86989f070cfc1694f81845a375a7bfc34506613df629f84210a613dee2a5851c9ef31cec3aa4f77895e14c27bac33d0d3139b673683629ee703cc0ac4f71884218ec2fc4f6f845a17ea7b6c22d065d3dae0de82349ed30a741c14f6780c2017c7b2c18b02ad3d8e254851e9ec3013c3a38e511c5e395400481ea9ebf019423587769ebb019c06280ac9eb71a5c2294f598a7e14da7abc04301013b0e0668ec299bb02f405880bb19b93d561c983ed1ea70f447a8cea700ad3ab60b880cd1d593d3e0a980729e9b00c405d83f700ad3d2e2cb85f89e9300c41f083d11e8f3a9c02a4f458aca12d42984f43813e027476885970c55162e2d786188b0f162c34785869cef0d7c0b08e769e830c240944f3f896a14ec2ae85309e7b04f40904f3b816e00dc21e80768e1b08e43864f398d72015a79bc16d06ea06b279ac02f00ad3b162cf8ec49e6716843264f3186ea0692797c0a703493cb613c82a486ff1d241e7437b86fe0dec34c4f2b895a133a794c60b00e93c9e0d98e7f1e4b38cc0f44f23855a0b42790c4630eed3c7e0bc80ac9e3b00ac1f8843d1e37015478cce7300e93c5e3ac84889e2b04dc0834f1182da3c42789c17b02413c461be8ea29e1f09ec1524f0d826a0692785c0b10056014a784c26d1ca93c1e2a286989e0b0d6c15a83349e070d440564f0184f205f47574dc182fa370277fc62d0c563bf62cb85fe9df712b47114ef98af6120a77bc38f079d3bd606c81289d9f05e47674ef3872e0f12778c47d1da107be16d81ee9b830a1c6e04eef8b2e172a776ce811d1a120a37ac3fb0af63a0437a81909dd710f403a4ee98a8a1342773c57b0321113e064844f01010dce1b986989dcb00941e14e398eee38e2771c02103c93b8626280f49bcf0abc6f34edf82fa393a76ec5ff0b3e079276dcdc703c93b667198e2a9daf1af402b4e7581760fec73a4ed58ca6193c1914ed38d621c6a768c2870c593b0e2bf81aa9d6f05e471a4e9d81be388a74cc6bd1d013a5e064844d01053a5606681a69d1711b4744c4dd079d39f674b80568e1b09840da870d04410e5e1cc83970c9939ee0b387769ceb11942424e4f850e0d6a724c16f03493906391871a9b9f02d401a82411b9d38b6091867505f1376e72783d080b7013402d4dcf80be392237fc05f0dfd36de0278e2c9b4b013c72047af808e36da3d5c0651d151ab602886ac8f5303fc6d247a7817a3a723d1c4631cf51e6e1328e7c8ab711c42ad479980be39d23cac5d11bb51e4e2308e948f23017c74c478f87f6373a02bc04d00ad014e026805280b3013402c4055809a01520a0c061028107a602781e880ef017c03b422180c608820a1c06102850516030814487a701441e943d180a20f42039c05f00e510560328414879f01441e743d780a20f5a1eac05107a907b602781ec83df013c0f7441380ca104a03ac05f00e9088e0318222882f019420b478d8c9e3b0a3c4c1391d6d1c9e3d187268dd71eac37540118f3600423c1c79b0f051d863cd87608dbb1e6c36e47778f4e3a22355c7a70d551d2e3d387888e6f1e9c3a547358e6e1cd2377c7370ddd1d763bb875c8efb1e4c3be46b18f5e1ac23bfc7af0efd1cb639687908f0f1cb43c347738e5a1dca3b2c72d0ec91d6639687588ee31dc43c747858ee21e1237ec7710df91dbe3c6876e8ec71e343b146f78f1a1bda357c7a90d5d1cee3d4873a8df71ea437d46378f3218da358c7950c6d004635880108d5f)) (q (ReplayFast.packedGroup 6 0xcba8a5c32f02ea052a412c8250c0220628a4c545088211cc26784b1095e10c28a3c09f086145160c581851151442e1a0910aa28717644bf51418bb2239a89fc43108e6116a432c86511ad44f6054835a9077062c41d4eb980da133c26883951d712b062a68ac0a2770d047d3513981b6041a89bd109166144d60118019021944ce3008b24a2630d1417042c785520b1a897c495015944b60bf83629f97193c7e5512b896e009a894c663068e1a7a883d1070f65449e323864109c944960b9912381c2052a890c0cd0945447e38f8dfea23b19b4272511b8c1e2c2a88cc60f156943e627f90f8a22f13c42838a2aa22b17343cf5113804e0af43cac4b90c991e3e3ca878e9597153c56551118a961eb2501c6011405443e3008a12934718044d14fa78c9e3e9a886c3cb0b6d442e14e825ca213180459151078f4239aa882c92901e62aea881c16b0159440627d84fd14b521960c38864a1ff17942e450fd8c022b4a87dc4fb09fa139c52050f989f6139c43750f789e2221287ac16b035543ce23886fea1e30a7c12e50ef8c02247a876c601160543ae2ba857b177543a63008aaea1cf13ec27e8980a1cb26ac871c60113613b5e05e8ed69e7b05ec79e46f5817a1bd202dc0bd00b5425e05f9096a0bf02f482f474f87221d3a823c05f208d438606182949fcf013c7f34ecd81723b327f9c4751fe50b9e05e82e68b1711bc2c54d8b88fe362a79bc0cb1e6d423e06a908ea11300d484446af809e1aba841c3eb210541160b39044a04f14fc81350318ca240c27f5c46f1fd529762e98a5c9dd702dc7754fe184f23f827a7c0331e9d3c7605b8f1c8f4703043d1479b817e1e6a2adc1690ab51e660158798a1bf05dc84c50918066424281dc16d207543761a38e0aa1b703240404ec382e23b0a788c0cb1e211e4605887909fa70abc7e950d98d463fea18fc31f1fed113e01f844ea1af01040f250d58b6a1ab2869c09d013e08d4012842aa1a311f4867c2810159433615a82f89b77179c6dd50cba04a3b227e9c33b065d1b3e367800300163f4a864c0d9002a008c1e28cc7078507b67a981eca18f19242e54e77825a00b473b50c5855e0cec19850c3871e0f4a860c1271dea04f285fc0c9010942f611c8292a17711ec14085f50c511ab67a986aca17305f42b650b7808a043a83ad075163a181c54550758c0618045414831906620c4280883e965f150426846658cca196c3308b2e9b170f9c6c54795a0ea1e524bec335049237b23c7d0750f1e3272471c97d145e03cc471507587d641d252bca5b1fb2295a7e2c02b1f8942d60d9826f03d142ce2578532a16319341cb90af8b36009a856c35b06720cd23bac1c30ee93f160588fc500a53c360b680c51e1942ae2ce841f0bf1410600c9041055a041a313c1bb03fd189631280ab0c4d42a61168254a14f182c24250a5808601fa7bcc3ef087a00dc05b8461071e3de482a87411ca21cec3ab83ab09fe120a7bcc3ef087a00dc05b84ed09e60eac7bc8482a14713b427984f9155142860d38dd3034941ce2c885d320e619ea828c5b520a1425e0a99096a13f151426a509d87b6326a84dc5150ad14266296814aa12f09040394d8b9b160fc41fb8d929b17361c1fe8d8aa12b060414750938a7e115a848c15321211abe03181b70d5d42460598074a11f00cc0a880f4a11b151425684d4a11719c42e55089848201da6d2c2db1b49421e0d981e8a10b404c2514c819902320c1fa8d6499030fac1ee8c80a0fb41f41f483f3191941fe83f83eb07f635b2841c3f507fe362a840c1b71b6d38fe1348e3e8f5b1eb4735507f99060f8c642507d99320f74649507b969a0f745a5507987d22d3283bc65d1c8a37fa83ac3fb07fe364a839c6b10f39173638e82c88b93173432085c8998f15147c34cc19982342c0a88cc69983054c0a68cc0a0e3195c34e4c61884217e262fc3930825315e38e82c298ab31546308c53029e317a62acc5518ae05446344c5582a6053462a4f53801e00147a9506f8e761aea836c53f1f091a1635c873f079d0c1e33783070d0941ae2f3840a9e930e3c7a44ed39da60b0a834ce850521419e2f38688a0cb35bc2da8d82a0c70d84830c7350f69417e35f874507ce41761e7800700a9416e2fa85f70b891ab635681eaa0b3191c32581cca0af0cf41985055871e0f741e750538366414613881eaa09f0f4404a81ea9daf120c76b8756a09b006400f80251b32134a3a7c45f086a104c1d5873d0e9d412e2249049872a10a2823c267016a3952822c51702890d2e0b482730695410e062807ea08312dc81fc39d0c9940f604c8395008e009a81dc135024540e629f84191e8940de6d08584a06b03342c44faf88f617c41ce842a91970ce47d7485390a62226444883701e223f2444c0ed01e62222429c853119603bc4c847678ece055a819c3390d3140c6256902f8cea19326e9c6a71ba540b6337830b0d0d40ae0b78fc2a0530c74342502788421162812c67509c9408e15980fd05ad14662a585189d77005475d5021868e0d8a80fc043010d3bf6036806b1df9407633586858d4a1a1280dc06d00d619042ff5001814a02640368067200140660d0838a8ebb124c2c646378eba18da3fac60b0fe9405e306869e99d7179420447c999e633ac0a78caa8f871f0c30387c8a02b0aa407682c4a027) (ReplayFast.packedGroup 6 0x432554d19915522bba4f7c67523b1199633289eea4830ab47dc41118aba04423cac6710f2948fe034806b06691cae036872aa47b05f4198523ba1f240ba91cc4750add40be25a902ea46f09d413d85faa3c3026c8f0523582e6048a775c0371dd52b7e15782d2958f05cc070812088232b1c2088ade8e570e54013461b8c361cb43955233873610a2918c2f902f2048a38fc71f0585484e04d9212a22f445c29b462f850e18ba7c4c6631f1139068b18e411f1148be33990f90c9946ee13b85c6a37346ec8dc522d81ca1932915c3e507fa320a8f1c6750f29475615882b3004d43e615b90f89d2f010c74b51c3927e258c27d8952a1f30ae4013449d88ea1272438c87110da142c51648718a0a13f44384aa98a9a2b1a4cac9952386478c55450258cea12e415c864c9e07151c49d48a1a04a19d444ac64b05f1224e44988a10a9e2252453d0f923a9227e4538549113d2a6e5538acd09d22942367c0510d9d28c639387b29403037406f864c93e3027c05481ac93df196456d493ba20e41c2431c34f1e052186430893b0a0613a444f48619542224427b8a3690bf218442f850309d2218a430ca0113de13dc430485f90be13b44f8493b948613b443d4939933613d44bf488b89f2223243ac8751115223e447922b0a0613b45204845957622ec2768ae29083211428085051081211649c850d10892266280850d1109211e44c893b0a1a211a44cc4f509f2210243aca31113213a443a4a3d8ce2171a518c50309da28f2445ca9b111613dc518488f953e223c27b8a34a45721e4274889ca4533c4c27252278cb62b92912c6570cba27b2911c5d3135d4886351902ca43f027404d835aa43b10d476b4a758baa2caa208c41114e93e163538f84a43748241685219868e0d8290bc0b900ad48461d49210a42b25bc0e889b29cd319842a784ab1cd21a72909c09f0ae148461d38a289593125c24780ac915322a427c8ac8a41f13c42858896a41b13c454c49438c0e250a4c2c6071309252e303894aa15f19c432685998b3242ba8e5c59b23952b462758ad09eff153c7bf520b876a13527bfc79f0f3a1da46ce8f7f0a35253627884fd129948260ec81e1004d481e33981fb240b16642e55203896e3ee2900c6cd090547fe304860112d947f63008b12a3f714142758894a3f310446bb51f788ea15a28fac0970ede1552769c2a91da529c62a78a70a237446c58b51f3808a3b8a8f8c31d2345184e3098e4aa3df0c843444d8d9b1a18143008964a3db152c2a68ac4a3d7437470091629127152c2a688929feb3fd48ca51e9861a1a1a6f9ce091be60b12897c48d225d12fe01284bea3cf179c3c651d5a3aa28ac279886ca3af475c51d84ed10e1479604f856ea3c7142451a51e1815212728efc0e50249477605484a0a3b712dc1cf51d9896e1932216c4730859475e274850311294756277850911090c4e35283131b65402635284e709f613fc51f900910ed474e18586889f3f0cd47cf8330a3a303c416451cf84ea0cba8e6c4790855472e0fa85caa36706f48d951c985520b8a8e2c6730b9526564ca91c2a1cf13f4280850510e1265627f850314a5263e555850b112125ee154865d05c125e64bc8981134e13ec4ca497992f6439c283897892f725ec280898ea38722bc43c84fb111d106623a841908a5445e23c856ea1f7471487d91172385471e8db832e845f073411780aca38b47248e391c4a3932a5c55484f51459471e27585011475471652984e9159d470e54f84ef1469279e32b865d0cb2279a8e0c5cb0b8a07e431551bf86620ccc03591b6a37b01a40358332a377142c278850710dd46e68dc84f90a1a28ea8dcc87109ea22528dbc2bb057a009a89fd13f08b146d622c80c9094546ce13a8234a3630e5421551af966618144b851ad864236e28d5cb310c0a25ba8d2c4a70c6a4692831d0630d3d46a61a690cd060a048a8d3c54f20e1469670984d4a347178c80e51a18bc636e28cfc73106cd459e1219162a163009c15d90b0a23b232c1a691669f3b14f47ce442f872a10ba6c8c4ad2239363658e860912d9326e6c68d9107c2326a8cec4f10a0e28f2560c54b1581466e0768185163d46662a7854b159d465e1de845aa32b0cd4198827f0469464e15a903087f30fe41f983e91b0d46462a78ac8a31f1924197518d89ea2b228c5c3952313011c1e151878ce219328c2c2b506ae0cba8c1c6031385460629e84af0092011426a4f7f9c3a04fc7bf46b78d6e19ea8bfc2b5066d45f602483c4a2f71804543515983f645628bcc18b163d45de27e89d8a2eb19b4326517380e2339a8b8c6390c761712782c14b1e0a0cca8b7c79f01da17328b6c54d0d3945ae3bf879ca21b0aa433386b08b27164c307910c9c2f0d1470b51698ce63d928b3c775219945963069128a2c70aa4161503f873640fa8b0c4eb09fa2b228afc60111f9457623d80aca2b70ce415a834d0661456633990cc92bf18244af511f8082020250dc60714353d960fd85ca963f0d1c88f43658dde1cd40c5833d1bae0cbc09f83451eca0d94037828904b129f658f8b010c0e29f258fc6030c0229ea546ca8d163d455e3018601150927e630089f8a2ab0e742d04e0f9c1e131a546c60715192b5658284e715a9454e33885c4a2a3180430188f0a29f17443d64f0582963c128a6c2b506b2))) (q (q (ReplayFast.packedGroup 6 0x4ce41e3843308ae49a499d8b711742054403a533b88c212124d6c64f0ca626b299cd26d071a0e541e78461187d4cde00b804903fe085299ac73f24da305a999c3d918624c4c2058c3b019a1284936844118854cc698586390c7a1392985c99d1209091e05e8246921b193c329890c933b4cc40cc863f0d2a4c2c08d855d13394cc631c863d09ca4c2a997c0f321c94cb621c8ed6a6571a4c34681990ac7158c2c449818c9e19443298a35130203cc47453298d261a340cc817d0b114c5698a8c2d07d62d2a98ac3dd07ea2d324ced1231f3d24364ce864f0ca22a7c079890ca387197473651018c7218f493e48e38ca6193c3288979238607445589101160907e60fc88e2a61f169c8f548e3a61e194447193150bb22aba471c6510ca614044718653228603cc47353278a0a21da98ac651146507e698585d10c9e194c0fc891b26424c54992c64f0ca22aea991c30305f115862b09036a6434c64282932111654c5698a89b2a6434c642e989a8a63713f428288aca62b193c98449a98a0a22da48dc63b0c72194431e85c50b9613940fd828502f6048498880150046102c204912f078d07e62e8863b0c724c5448d81f90b95246e327931b1656194c98c9321135203cc48d5321a632194c911931f81e6248a98dd31b261d4c7612a8d8ca637174c98c891f0ca603cc4d55315a6164c5498753198ca24c5e55785d315694c562e880eb0c72194431e84e50816046c08c93111d5a368409e831b262a245c27e8900a62b151c329931509fa03cc4d253158ca2194c4e68a0713262af415483471be94c4e31c863d09ca11d420549ad935a03cc49053118c7e1a5491f530f8c9e24a432786510ca62aec07989b2a61b115c1e3530ba616194c4cd80f312154c2e3288a9ca61303c445d48858192102a428c6930d1a12640cf858c906b19443298851106a03cc44249978076499a482c64f0ca2366c571489f8ca2194c482899701e62a5a449c893113e22c2983c16b0da54c1618e8f688a530e6c2948430a60717948a953018452375a772c0171dc94bfe05d8e7e810f00fc04351e3a3c6009a926c47d249948f60bb923ca46712d491952fd817602fc0618c72a56f02ec95b41938af2064a97dc04d0176098404b4dcf86be09946e74e859d0a39fa838c54b20e14be641988d125ef0c2409e52f58a76052a979c4ad1f0e133c0238f14a5df404c2a092df808e133a65fd2ef25be32fa6ecc241016a37627ccc03f1f314bc617e8f22a49f01ac140924ea5df054c65f48958c862252976c5f50469435623790d4a5d702c402b52e982c2030436c52e78a8a135a972d061204140d681a85849ddf3bbc5c8815316b53bbe0a8814d16b933b66768cb099eb18ac777862c99db33d40a78cec9bb711bc6ed52e388de06cc6edc38f07ba376a65fccc5029a32fa970c1b708de376a96fc1511a114b7619f82cd07154b6e3539032a5b3008408352d7805601ca96aca01020d4b4e23c852d20914b4668383e71a094b3e23c9048a59b15042c452cb8a2a052a964c39907853a16742828ea58f11cc24f52c584de1dda78ac0d91e294b0e1c9846707a14b060158054a57f026c054849ea57b039409451b188e646c295cc01525714aee0bd8126a573008c1e152b784c20a52957c6a7255d4ad619c8384a56711d424f52b18882127a957c6512065419e337830b20cd4ab6351858c9dcf0304773523581c248d2829c5b120a61c243c385daa5573d841e892a980164a9e0078db69df30f8c77c46058c0a186230fc4710c3d4a9602782e49eb310847ac52a3826e4a8606c8124a53f02ec8348056a53b0a14313529b80923acc0f2529988be121294bc04903c94a56351878ca52719b43445291a3aa009c07c82d2a51f0cec16b439d8c8e14cc29b839d23994a3623c8428a483194c920528b8a8a116a944c69709a14a1e0cb835507014a0619f9280a50b0a748545283884e14c217dc2fb1c294a0617d8f22a4ff01243954f9b888a3e6a8abc6a30d0539063318e409beb198c6fa8e0a951b455c2fc8a8ca4fb3ab4272527b834e06942a1837aa4f3030c2424e8f809a3a3a93bc0c30522121493ac7590e3149ce01680d5029a02e40a191d900a949c62369054a4df01ac13e80aca4db119c1c983cea4d703540af81429e370fd421d8f1a9d9b15dc0b18ecca4d3038486f46db88e6111485f808100320104854842a86f300b436d436d86f20db434c5267871e0f7426283aaa4cb17d47485263819211cc2228081003210a2859c53d2165358e05d80568afb165c7b744a5881210142e8847f0cf612942be4d5f9ac616d46af526188de06cc6ed525f881e17e292ec5f50855496e0798dfea4b317ac3144d8f87c2363a7f7c545099d3ce60178fef1e713db619e8f6ca4af3dbc116918ea4ab0d0c15682ff05a5425e0199096a0bf118482f50e184ce4382903c5e5240d42a619e90a8a11302d48444f4f81663d3a088c53b02212b7e19d8adea077036481d519f8cde1a8c8f44fab8d4e3eaa6edc5b51bb64142123c3f100620152122c245048e467a7d4c3431f51494e1a18698a4a30acc169524f819a3972736ce6d0cf5493613d8fdea497455c59852498a96382a923c06700da11628f1d0f923c549167a280aca48707cc0e651d98dc21aea8ccc5c30c99131e25484c695df151c2c4410d808e) (ReplayFast.packedGroup 6 0xc6c09e819d02da1a54346931326223a7c0568283070500e6006831b03f203ac31c864f0ca218f460e8c150bd216b401c813d168e068417390fb183236c427240d784e2098c607400d801a035c3b28225007204ac327931500b21ae435d873f1c761cec1e085e90416084410985ad11be2f8c5e68c0511fb06cc470c26303d5237e86183d507a62f8404a800f03d50f060fc8651186230ec26292670c0e28ba112c039078204e432883bf089a10cc1d0812b11be0fac1128bb516da1aec363909091bf19441df844d088210cc09580590d721aec39f86c716b6424447e43c18ca20efc219812b133a0fec09c88df07822e645cb48df8d26115c34986390d1a193c32886530c7a16344bc90fb1302238427284fd24d23bbc46f499d825600e41d082250d761b1c35c8651077e10cc0fc8c3718920fac108821316762f446048ba121122dc2470ca2d01e623823b2c0d7001a00e409581f90eca2672112c65100b2014c1fd83eb016230dc616822516d92cee71d873f0c9e17a42d682e724da0f541e9809508da11bc00781eb1676312c2de8be6967719441df84411b6231024cec64f0ca2307460985e9077e16b460a83eb05ce016460c86b908824cd23b2c0d7001a194426283f51465035e006876501ae2d1c59f864f03f22d542f485ad0416084c5a08b4504c606cc0f587090e922d2c5a693152185035e3b28b3f001a193c0fc8b550bd216b432883bf08662d1c105821316822d1413181b303d61c0438486c70e92422459b804301ae2d323b2c1f90e732d541d7c211168d035e32880d707ba0f8c5a58b51044b11341df40d78ca2430c1e98b4b071a0f1201cc1f90c9e1944002802d006600ec01c8b5516962cdc59f85e9077e0f04102820f0b5a11345a68b4f16822d145a8846704c60f8c74383d4801b03ac4ce813d01ae1bd4108800d005a00e459f400d82562674075813d2622035c37a820b0422084c112800d080a194402183d917420f1c5cb83af0af630dc5a89339094b3a9c02c43af82562674075813d2622035c37a820b0422084c112800d080a0f645d086930d1a163416ecb030c0e29fa117d0eb17222ee2006c3d901921004117803b001908be5a58bb317c2300c61680b904c6435473b8c331d9e3082006c4c5045e2d345da805901721aec1bc873b001a0eac30383ae845f1314064838f045e10cc22283ab172a1ce402c873f24da2d3a117c22f00b22cf45a08b3f168a06cc6ed80bf16ae3b3c23b8b49094205841af8573031e14443b286f8845f1ae435f873f0ec64154288845d0ae61282112c0eb133a04f406b86f50426084410585e506124c441ec812b1b5203242008225176a2ecc5d68bab167a2ea4262803b0176098c0d98ddb1e4e01645df86b90d7e3b3c39f8763176249c4288851305ba1292112c0c926220f6431d863f0c7a05341128433091a11141cf8b3b02e60384117802700522e5402c8b4b169e2d345c9926d0e7e1ce25cac6b90d761cfc39d8b93185a49b46174b93898a499c1d5839118692cee5cd8b3b173a00ec933906f00b1089606493110d261a5485f8081046e0954014822517362e545c981b3173e016459d4b9f8d721b0439f87171d8649b45cf90bb1bb62e9a112c0c902e63ec489186db044a49126d4c99d01d604f406b86f50bca0844109820b07b204ac34a8651080a010c5cb814d17423d5c80f83c7013a027c11b8255071a36a401680590d721b0439f871726723b0e6028b9d05260cac6114da996822cfc5a692610c5a2d5a5d0cb97086611245cc8b4516a22d3c5a692fd0af611846d4926c973300b402c86b90e7e2e649368c370af6117c76b4b99986a30fc2bd84611dad2e5e0218651176a2cf401680590d721cfc9369339110a2eda5c8c5770af6311a442c449078d1bd6204840b110a03d62268f5681af03ac4ce813d07b204ac0fc80f5005a016406b86b90e7e1bd4621926d18751bd609583d903f22674075813d01ea00b402c86bb0d8e1ae439f80d70422084c37a8b9102a623f65da926d176d1bd601686510dea131448046f591fa2e4405886f497230f645adcb6f24da2db237ac0751d7a1bd247ec3d9179e49b447e46f587b2300c603840124da10e461b40f58d2a2d5459e8b370422084c0a98b3f04ba2d1412088c481af03ac4ce813d061204ac06b80f51dde1bd247ecb6d179a3af460246f5805a0f6402c86bb0d8e23f45b640f58c7218f407a40d7933a03ac09e83090c7218f406b80f59f6249a427240d7933a3bbc09583d9005a016435d81f901d604f436380f501ae131447e8b7516d62d74200815f0dea2dc247ec02d01623ca47e240f597222e945ad821104263d3c5c98241172d035e01680590d7e1d8c35d8e310d721cfc0fc80eb0ca2194c28992f9119223f407a865d0cf6003406b879d07a61644886499d87b204ac4ce930b02324cc409c8ba1182a2d1c01680590d721aec39f8e3124da305c7618b67211e49a45cc4ba1a61604644ce8ba1005a00cc59b8ec3818a06aa5d0c139168e4cc45d08ec30809311639f933324da0f3c61f8c45184a2e7c00580bd04e605947475333809a30dc61a8c3d18462e7405e827302ca3d7a5d0c139182a07e44ce930b098a04ac1ec80590d721cfc99984010bca1b0c3ac86bb0d8e04e408d933102321a4c32881ab013a02bc06280cb266e)) (q (ReplayFast.packedGroup 6 0x3ad297bc45f07221052972c20919514b8665492c7842632aa82ec2f5195909b66298cb10b7a32e4057802f07da015c35c86c104da1c5c65485c384c24172136c0cf196a44040658ca1019e32d4057809b005e16b40318b5919620b9c26c92c704d609b46568cbb0b82170c967c2f50252038c91652c7809a1ddc0af8161193e32b417a8fb0843f098410f50e7a1ce314a94cc3ed1971369e2318da6a4cf04cc740524582fa17d45ce8570a3a70f9c0f685ad0c5946c60b082650eed46a697b9123827232aa883ccb5220311846584e3383d238cc7404fbd872e3ef2875c17b0245439e1f18ca9018600bc02b86b90e7e3d1c65d847d08f632dc65984dd24d9431e1f1802f20e5423e0178f54a1030df46555073817a015a837c0c30911417611c8290a0ab0bbc655452988f214a26dbc04f0db236dc3a8800f082d41460319080a03f0cac64f4fff8e22314a3c5c5b508de394438183d10e97003c8284711818609c41f390d48c3b11048d8460590fa32aa2c5c2670186162c14885af08c218743c586048c3b099c061858b052216bc1f287830c12176a2c5c5af07ca099c06184610e2a1c4438c8e510e961d647d983d50b16187493c8489071a0e4c2a685eb086632cc8e68cb69e8f32a413380c307ce43546528f471f8b080c6554f4799523d1c65c83e704ce11840618ca3005e015c35c86c30e961d642c5860324f13d1e13380c307ce43546528f43841632aa72bc3eb18a521f643e8ca11d9604e40708c9f02ca395c656487d82be058c0b08c9f196e32b45638fb1025613646298cb107d621f472886bd20b921f61958ca70e1e3d0c6528203040e328c43e8ca89e873ec41958ca719622b1c62983eb09b204ac27084e300d22d647a38cbb1b820ca47a1864c9e8f4b847f580071e8d26568288cb090fb06d410f4871932a21c4873850d0a0e221a425c2d11c2a011408448439086212c305887c929718244a548438c12181c4214cbf8a0a142c55247c9997e1f227c9c6270439375e19e8dd69ed32d141af8b489293181c4a44f6598a23d3e61d85b517d53d0602483c69e5302c47ff4eff807e043a442c0430ca22212777c047021d22161ca88849da710d494c4eb38ca2005c7594ec3817a0fec2448e8d00a93a9675285b10b6630f2752cbed0b5e2f8a366c6cd09093a1e41a83e51cef0ff45a64ddb828e43126ebcdd702ea0cba6d4c1990b11324e90482d48a470f9c1ed8c92888f111c29192ce99db005c01283c4998312b48c34c7f8cba3b4a63dcf4102792e4e0fd821a904701b4035806906660cdc34b864b0a6d206e62b881b1726174c4114c79a5ca437262ec06d00ce115a62dc06700d61a4412d4c59867248fa62bcefd104d311677f85fc985f19bc8e94bbf8d2248fa5d8c2b5247d2e9e0358069056a375a5d0c0a301320a925cdccc119d92a6654c8b9b18b208e462e4b9b847608fc63d4b9397362e4c4164b9f8c8a431a5cec56f0a7614da5c9cb932036209a5c9c0a301421744814835b17252e6e4168b998cde17448e94b9780da01ac2ff4b95829e06425c9c06b00d20ccc348868297231a3c3c64b7186823da25adc06b00d20cec7c94b3b9d4a411254ccc5b18f2090463f4a2f867a092c13c833502ea02b24cec027029246fa4c5c22d067a42a44c0c25b018e02024bcc32d0c99253631d86390c9e17a410485ce906b2d5441a8c48923711ec768490d9ce61e42482c64f0ca2194c47cc9b326122aea46fc5cf0bd1227e31d86391ec920e62e988b6906b0f9c61d4831a44626aa417c77b18ae18cc2d54765817a02ec60445659d3e171a0dcc1b303720b0a261c65d1c8a458a1e0c73f0ebd0896753926c83f3111406492c6807308b4465400d8ca20034112803901da240201cc6510ca6264a006c00d078207e4006803909861944079888c8987194432988530c9e20cc41f8831105e131426185651072164432c867b20e61e7c160877b0b5515962f2891a8ac31a4c346856101590f063298854844b193c329850501e203bc46740398ca2194c41a890d0a0a23e4076898a801b03ac006831b007204f40d0819d26220f042b28765044a24123b2c6950d1a179410482051b2a0e0c12a82831e3e1d940ff4565a6220f04006831b03f21a5434682f50706082460e43c18072003418d80eb027a05b41e085e5034207e431d86390d2a1a34329863d0aca0a6c1c1834506a609fc14385fb120a13942a3889f11be13f4997891691bf26b432786011661227e32786511576279c3288abd220e1a822b2c00d063603ac09e816d033a068431c863d015a159423c84e512091596006831b0aca085434a868d070603ac09e819d02da02b434986390c7a227c7a285371f6203848d4489f807203ac006831b027a06840ce889f080a01240b6863b0c721a5431e9123120a139408a8dc11bde17e401383b120e9227e88089048acb003418d80eb007204f40ce81a10c7218fc328829d06ea0be42b29101113d1596075813d02da02b43b283d902561944202856507720ec46e48115113f227c48684fd129a182454c456582da02b422e86390ca218f475d812909ca49342b2847902962d1c0168059188a1ae23b2c16d0d2618e4328863d002e0084012807f025213948808479261a10121e0c6510ca6102420582190436012414d829d03ca4a6c00e912e844b) (ReplayFast.packedGroup 6 0xf5c2ad8ca687af11ac1eb82f51b290f5e39f92e116b216b42dd85bf19620e4c1eb84d9259d156e2f792e51f6a444a218c3ed1f65105e0b18fe8864b033c72e42238b6a05167b092a907ad025e04b805681cb358c04bc00503d102369858ca48113025c0448cbb05020a1c07080e3066d02260448701012e0c946548277194a09d4072408981c2327c04b8325195209d46538277194a06dc04480ab011a034c0118e4d0dc2088c0a285eb0bde14542188cb2864b32c41928ca518a601340708c9f012e0a0c65692ff01120274030808d25c211bc36b8717082e0d741af8ca11d4632aa20bd2ff265d0c9699e92ff18a6022402780e1193e01840468e5519620fac3c540e5994e06dc4ca4089812e02740708c9f011a006c044816702ca32dc6568dc1050632ec6298ca519620fac86a40979962039465d801b25c2025c05680af064a32940708c9f011a16d423784171942057c2f94417815e3f441f190d518a5039604b862d16b24b8407080e301ca156c656862b082e32cc2d6861f1961105e2f885f5082e1932315c0970c55187e00d92e1012e02b40578325194a038464f808d08ce17cc0af8ca11fa20f8c3568c528be7395c955441785ee42b204bc0970ab632b41928ca501c2327c07293350c3e32d465d847508e632c465b8539196616d428b8c53017602e46548ca109ba0fac99d8ac3148e04542488f36812f11742ad8cad011a025c65582ed10f9025e22e8325194a013c0708c9f00c2023404b86d71caa1b947178e51082e32ec2f98473196232d42da874b08ba0f8c1e845f381c2327c030808d08ba0c94652804f012e1b9420b8cbb1caa39440698cb3208a32dc23a8cb1196a16d47498c52882f034c20b455b81c2327c069855b0d661b942f9841788fa11ec20b8cb68be71acc372855b0c3e038464f8165068a0c94652806101ca038c046802125c22d6438285ad19621dbc65385c10be617ac2fa8cb7196611b428b8db68edf059404680d3004606dc8288e3f028a119c38085151966393421885eb044517ce2e085f30bea19343388b9d09c615c2382c62d0ab51ace071855b01c2327c0b28061011a0c94652804f0c3e025c22e8705068a00846588467196618b42d68e3f194e17d42e0461f80364b840579335015a11dc65a455b81c2327c1928ca500364b8465d861f015e4cd40568cb508ea11cc6588cb71966145c26e8fed0ede156a30fccbb01c2327c0b28325194a013c030808d267a3954728861f09b232c42da92a707ad187e0708c9f00c202340b28325194a013c99e86d70ee225f465b861f0b6a32c230fc69b011a187c2f586b292fb4cf46588325194a16d402780e1193e018404681651caa1af4728897d257604ac72b930d18a525f61928ca50b6a038464f8061011a05946d246b381c2327c0b28345064a3294071808d00421704653933d20a1170682b8234864b41546588b5901ca038c01081ff064a32ec2d680e1193e02348478c530d6617040b38cb708f211d46598cb512fa3d1a359c46f01a64cd405d8cb5195211cc23a8209196632dc65c839307da2cec1e845c196b20c946298cbb08de01442d680610b821aca847cc5300364b8405680af16b20394071802103fe0c9465d846f00a216b40708c9f00c202342e0908f0d671acc71e83ed005e32e4889c2051945423e00d92e1015a059c0af8cb719423f447ef8f468b832d641928cbb08de16b403092e10256049c338864d0b7632e41f686050d6502360108b5904be02342e08cbb211e07fc07180e50649423e046930b1952099482e497d996207fc10085ad0412328c629908f1971170604682672629105e8228cb2864b17048cc408fa0ae1dd419b408d84be32941388cbb011a18ac6528269194e09bc656832b0046006c00a808d04e232ec01092e116b217cc0478cb7064a138c8894325a48a12f42b8408f994a09a46538271197617d465985eb04de32b41958c9f012a034c28b90450dce1d4420b8393196102366528271197611ec6598cb1072611f465b8269194e098c654826f195a0254047808d01a6008c00a801b236e0cac1928c9f0a2e411437186e70ea2105c2f5897d194606cc008802f18a54d0e048816910fa0bb465653419d1a41ba99fc57508c63b0a6d3c1631b4d4cf62378cb09cbb09ec72e533b8c1a4b1c2e453398e1238ec3a486b907a2001c02c53378d861d643d15335817a314a999d0bb19654c3602a800707a14bb62d98cb0a5c3314c99c933319724b8499a816d194202e40bd8cb702ba0d7c976857703294bb60b68ca1017205cc64f806102f632dc9768ca504de013c0ae86f1261a1dda999d33701724cca99bd33725da32940ae8cb10b660fb4955826f267305e4656533782f632dc986c46d19614bb66299335262a4bb497fc0bb18a54bb699b815d014e32ac1018c531946013497f930d0d8232dc38b8179195a09947f48cb302da32841af90bd05264cbc65382371976070c97653378d724bfc629532f84ce0a5297fd32f197208241028ca925fe328a997d31501764cbc740530d82fa05c49868ca08edf1dbc3a2533582664cce0b68ca0a663082c652532f87da32c298ad30b19514c3662980b9195a4c2c654879b0e2a3f1435e8e7f19454c2e1038caaa61316bc1f684a507a94bf605e8e8ea5f305e409441ed87da16cc0f64eb58196)))) (q (q (q (ReplayFast.packedGroup 6 0x1a3c229870708b111ae324864105f10f4e23181690eed0dfe06d814a85e3054c6e7426d88c602dc21c851702861b9c37287510d96104c00380748447088c6ab823f1a7d088e120823b1a79087e0608f2083db0cfc17d414594ae297453140d18c4a18b423d85fe812f1114042408d88363d2a044c2af251d003e0da821e8013025c629800f01963284099814501a238ec04b800f019e32d4057809f013a314c04482db011a329400482711976474c6584009811a32940688e3b01120b6c7158ca7012e003c0f68675028a032c65080af18a6013479381e9194600241068777219a057c80f4145812e003c067910681cb15e42ac408da0aa0226007808d1962034439f8097001e032c65080cf196a07b426c80af18a602241f384611fd649b41ea8cbb196616b485d8ca704d21b3c0b1887d0c55034635c8097001e032c65080cf196a02bc62983fb24cd003e6588ca904da329413181ed09b2039435c873f1c76395c06882f103d6003c1e940d183da136407286b90e7e395c654826d194a098c04b8e3b011232d40688461079e003c0f482db1d9632aa072cc53012e02bc04492e101ca04840958e571d0103966298ca904da32940f684d9012e02bc04c808916b20b6c33a80e5196e13841f5862700ae3a0465180310446371c7de8cae81cb098c629809708da05140b18ca11fa20f8c21880e5000e0dfc3844145812e02bc629804d028a0bc465a83e708d509b604492e104da4154090446b9d36000c218426d996204ac04b80af18a609b435c8e7f1946081494c8e8084db07b40958ca909b2025c0578c5301121cfc65587891cae080c068926d194632cc73f846b0b5a0f54861846f195e32ec30e826d0bea329a0f6c08925c207b204bc09719610f5e01883f120e5088e04492e1025604841748caa812f022497080970126088c26c81ed824646a4094409787ae329404b8cb505e207b41318c5325fe0fac356455b88e616ea178c5b505e1088e11184670ab632ca111c097196a07b41eb8ca504c64bfc0a2822305e316cc1788cba8ab7025c65a8c5325c2390c1f58097196a07b41eb8ca504c6314c97f90d519760bc414085b3194e38fc3848e3b0e921ae41e980071ac5025e0f683d7194a314c9708711012e32ec2ad8ca700d6433a2c5c5250295156e1eb8ca5036e018c2308c5307ce07b413192ff009a0224970858b0eee3a6c35c84d90ab63a022c5c46118a60f9c0f683d7194a098c97f808925c2162c0f487091c761ae46b18e81000e04ac09184d906fd162e0f683d7194a098c97f82db0c090f5e0f6828918a60f5c1428cbb0b1632d47a38cb08b7b1c5c2e1458b87ae09f46538285197607b497f8c531e8632e47e28ca30e1a170c2f585ef0e2a32cc35e861d1e9a32ba1ebd2e10b1632d47218cb31962162c65a92e107ae32dc23a926f015a329c40d82f1197617bc40d82f1197632e423a81ed18a60fac2de911287af314c1f5846700ca162c65a81ed25fe314c2f98cb905e232ec13383d71d1e00bc88943d798a6022497086b302d232b41eb81210d7204ac74045f388ce07b497f8c5325c2206c0568477197616bc13387ab268632aa2c5c1ed25c23d0c65c881b015a162c658870520aa07fa2c5ccb9196216b422e8c5307fa07b497f92e10b1632ec23e847b0c4232dc6598e930e8e39443a487170eae1b0c83787a31d0215cc650812b035a0d7495b8297194e08dc3ba41ed83da32a22dfc5f11ba6128a2ddc401256110c61f3907283db07b42f941ef8dfa1b020f6c08d25da02340f68cbb1036314c970827103de02b42dd8cb108de10c20f7c27118a602ac22e81ef196210c61f686ac83df314c04492e1086216fc3a3812b1c5e07bc09041ed9036314c970832504f632d4056933507fa117423d8cb119663a4c3a387491c5e1b0c7aa802f194608046528c5301124b840f6861f1d01025e6588ca504c64cd47ff8cbb08f611f46598cb707c6022497084dd18a649b43a387491c5e1b0c740861f012d1c1614481bb21ce328a359c16920b918ae79e8cb688d7080c65186c10e2e1ae438580890c5632b4177878908d60584650446b815e02742358d952202329c7e890bd194118ae04e820319460bac0ff8d950362087c6534627805e02bc02b461f82560b6c09045bd805e4bfc02b86b90e164b841338fb521aa329c9378ca485e332ac65c9331197217cc6548cab05e2328497f804f04c608446298ca3036604cc73f86b90d821c2c71d871703d61e6c2d68cad1de2087c65b8ca7082e4cca178c0cd25fe11dc30f82f1194e1ae43858627194a0a142de42f198a6033423b808925c22d643158e8100ae04ac01480311d96048c65782f105d210048428ef28c570fac6584627811238ec71582db1d95187e970924e8b7b4b842de926f040a18a46538ca30bd63ed22f9d2c7197117c624f8543094516fe05c8ca12246206c97f8ca9266a32d497085bb19620fb40578e5d197616bc75780b919423ad42e88089024604842df89f10cea13946d086470b8a21ca2dfd2ff195202e48408ca08b77314c97f8ca901160224970827b04ee09d465d8ca5194e16c471f87090e9232c41f68feb267213642adc12b024510c697080af266a32d440d92ff1952397465d80ad196211cc2188393196511ae0268d950c4e329c651806304d600bc71e43d78e16) (ReplayFast.packedGroup 6 0x2a0a656c31b1959148e2918c9d1b1e364a64cc3111bf9237e10288de8a47362c2918c98a4f318344ca51e98cde47a2939c651140249c62658e0c99ef10e43c84cc9999205440a78cf6999300240a68cc8a20701a488148298d1a1a541c5481f903e180441443d588de0f52920c33d065d478e6cc84d493df27bc8f146e58ea21b92729c05108de394a515d05109a50e6e036839b145512f625e84bb004d0e6e1cd9240a4d705bc0d5526786220e027e7c03302a23f3a932c465091149762c681710b09444e88988a6a4a711447ab52458c0a11ec7b751d99b362c5457184e71575429627e8abc836f06dc13482209e8f3d1c8ec90a4a487167c11585faa45b36542fd520b867a08b412c488b89d6222a902c47b24b9434603590d09cf7018473d506984c602ec000929e9e9b02ec8348f4ca3f702c486a5191813602a42514b07a3222c1a521c54b0a92290a8fac59d0b3e4142783c6511e0d47be17a8cbaa3af03bc41e80f310a9429601680b9025a014a252c3e109493bde03182611ca921e606784a289e713648dc8a5309e621e26e7cdcf1669129677b8031094929068dc889d14821424567496788ae4294229494992922a143058966929318244a449478c12181c4a351d38456167c92151bf8966041a493c601124d46a62a586a0996b32d41b14e47a112391c35a51999df641d28b6d0f9004e167c818515d91b625d40768868a28711ec214514180ce095a899cf2f1bc2404a895c10b1e5e041a891c0230032043a889c6231e95443e03e83b9035d441e030851708d247d2880c1d703be009a87fc4ad1f452bbe0bf8aeea1fb11c413381630312392a87bd1431365439e58a84ff1575436e1858ffa942b443c50a4b33a2662cca867c9e10c0227a2856c6011171428e45c89158c0222ca455c07d020d09ae137826b1a8520ee41d8a15122a0614455508f915a21a40c5883ca10b181c5925081a282247a82ec0e325f1415687e8adc95ff2aa457f505181f604040134b9582be2e52716c53d1c5932a60af8ca8a08b19848b6452387ca148a660c6511981227e2f2889ea0830d04982501f80c64bea80ec0bb1d011b6e06486da9fff119493c4c5f88ce317a7f6c43525ed2a5e0678a968f5712643d54feb864246822ddc3430b753f760678f0e9fa315149054fcd83824a5a7e2d31926493e6e05892c09f2700ac9754f8f8ce248127bfc4731f353dde23d92649ec313749384f47829a49aa7a1c305250d199633c86649e6f14f47bb4f2f895a4bba07ac0c901e9292e2a084d6948b19d482042b9857248b2447c0bb1ea9016e099805a8ccb195c33246e78dce223a3aec5430eb9106629f8418947328e4525854d14893c9e19c91be9e473e4c10d4f21818a3d5a706c0451c192e560598b949b8b0c8486c4d87820e042c0238f9c992b08ec96b4c8f80860e5422483c28b1711cc958437782ee036c2c5436b86d60ddc34c4c8d8a5a3712140c2810bea3daa46cc8d907d60f8c1ee8c8e91b323641fa83ef192923666c383fb1919219e2a086a30b0920ee41d8187031a236241dc83b10cd3b9e39382e09dc3153475a4db9864236e22f0c5e120393ad60c58c789d6304041dd84d283fb07f40e64ea38d461a1a73fc123233e04a272ed2bd1dea134272bc3b3099d38f62a18f749c5f0c843454e2d9f3a18747bb4e2b8a8216122dbc5910baa16da6dcc5e11b71381e81a849f0b09380665d8d95065d373e595860f16612a5e23b84a2945b38b40904a2b85fe4a4407f8e14914f17fc2fc8899850218b2373c6e709ea2262373c6e709f214145154887914e475c516888709ee2a5a6dbc4af202636962ae8f3f0c3a355e86585869a7f03649144d3d8cda47ba66fc2330399334e10a8cbb850607fa65cc17506b532de1808f22996b381c1704cad833a32b225ac4b51ef932ce3da86a099630c347fd45c788d6171a657cec50bfd32b6151838a825f04bc7734cab825e3b82654c12d24e5329e3c585a11be2005c0834ca5819649ea651c047226a0f12650c0170042042264fc09d1e5d324e1668fcc98a703140424b9d80863bca3a0c46d0aee13741e783c10a21022e3a086bb079e022c02a4b5988e610a21bcc0d506f11a161f08b3a886310c4230868496773d449364b1981be44aa575c3150a82040c268864b096212cc649462f9d6218bc1974ac3862e3ea254fc03f21b51d2e06d874a94f3031453ac03f010129763298a57a3aa19324acc60b0c0e2562523c5ff04b611ec82545d795522c620a2c145148e17642eb8b1a948f29d459149f1845a0cf412d4995a2c63804894497d877a427a43ec33f1f1d21ce347845a85f70cfc940804505f50b5615682ff01fe0b52437c1fb21fd21b61a181dd25e11eae0cf85868f17008c00c810681df1e2c07780f111991e2e48080ed13251d4685187510a0a142c54b478980da0a148ae476f80da11e47ee42238446337c669823919b51d468518751159d06be24981ae8ea3428c27f8a9e8e9705ac0a5474794f2181c57847118a962b32386c54915c91c16561854d15d51bf657691ed15f91b9e43784eb10d91b9645d86e523f6221a372c4fd21ed1b3e2cb85e88d974b242fc46b38ca6494a315c3b725cd189e2558f7e8c3f05f42b74605845a17fa2f9d027076a17be013859f0466170e21085fe8b77078c08282d68ab3)) (q (ReplayFast.packedGroup 6 0xb5418285d90b8e046c98c42d5860a174c33c835505aa051456c839d06a6174c28d439d860a0b542e98ad9073a146e27c88b6873b0c1416a85d314422b6433c814506aa0e7455a851b15ea2cb42a790610c86181c857451b9f42495a1cec2d5060a174c2758ad885ab0c141ce853b09f20b541ce830510aa21b4304884c85ab0e741aa83050bb219e416a935321ee21b497742d583f6044c40d85d10f5643dc16a91c4873b45649a48355060a17641ce8a3f141e1eac44d80ed030a18244ab8d87068a0d8c39885a70b990e7618283550bb24c341ce84f910ed0e7618285d906aa4c3415f8673111613e41ce88a5117a0ad4255854f10de1da4304851b109a4bec851486f8f62469c306886ea61b206c2e881130f5613ac519930d165e04042cc9168a6934564485934909f220f29a4c3550f5642021aac3050ba60d54938cb0b09e22b6292bc6071bb93f361d9840898f718244b54355860a17641aa8a5109e228fa1aac355115914ee4cd886d0c12255a206d12522b50d56339881b0ba207ec903830902262e4c10c853b22020d546d582a50136033c6cd865118f649c42064355a40e206c18481fb0226174410c910124122e4c9a7846b1f9a0d544378325080d22b692b8acd09f222b292bc50b09e2226a8c9c5051179397e30488c49bcb18244b843058cf2206c9a483051cbe051408d935b0a823bec7958f871e5e377c1d990f924ae008406d91930b423e046f25257820e45b492b535b955e14144594e5f860a397c52c811b0a1a22ca893c11d1095397e18285c78cea206c2e881fb240e45a443791cb0b2e047489380271cbe09ec2048049042d0c16569830509f222ca182d3490cf20c140a2935b0b8e2c941a98a1d15e22b4c2a78309103617442758aaf20c2190c3208b2f1f46388c1d98ddf20a2180c0f98b1d0436086491b81d705494d6e569935b09d62aba9adc3050cf20514184881b0ba23e847cb8f9d1bbe0ecc82881f30432075c6f24305860a4d6645984f915a54b8607e8026860b4b849a486a7060a068495a52e195a64b8427a8a58a5c31eac9a443539036174408b83531b42102a1a9c35305364b82830c3091036174408b906103ee07cc6d0840d07760ecc9abcd9920a22cba830c21b219a0a241a2836120c238729aac30305460e0295ac34d25694d4e33981fb0606044c0d0881b0ba2481c9a786470c760864706813c9b0f0ad46c347aba6a61eaa6c3d23520ad28061d990508f57481c0fd881b0ba20c240898b930432440429d82a50b8f484c3d5453b8ce6171a1cec53b0ca23e847cb8d8701b628042cb839ca6a7481c0fd8673103617441848b9304324d4c0899209220242dc09e8dab0b8f09e413d85c6a6a719442578f9701f638329a8c65123023b6a9a7c5d122d14d362cb9074a6934d245815159869a0c0c8ac534b89e22b4a9a4d18709e24c9e08d8ad2a38b16648e2525790da363292ac2b924610b560f082d4a30f142c45950af9c46377a6f2c60b12c91ea627e8aae85ff0d0c156925505fe1ea416849c1867a495a3f3c7e7067229644e0881b028a4bb49788a5f053a4c9a07cc30f15be0abc6f281d903c23eac3298b19230e42bc2cb80fd01f24d128c3cb19230d4d1e25b90aea68b0abc19c8de5061e07846f68adf2687036c0844ffd883e15624e0c9c125e13f5621386049383296452f89bd14ca27043cf871d0fce4bb47ea897f05524cf41614fd5845a0a8419c82af1fa6375c1a2834f1faa367c20d8ffca67b073c9425327845a42a42be85970bfe0a840ef8621083e218c8e35279863640627d5c2af061e3ea23f4c31b1f551f9e4de87e714ca1fa40a28a5913ea43dc304893d14be169c93c857c8fd339ac3ce872313ea3e244bf47e793ea1f9c0a287e925e22d6c157833b0b764c140ee88772046166466084f9147d1fa6993930525e11f9e4de8a6514b20d1c7358d9f0f5a1e94238873511ce40840c0818924321f9c3f482670c12392a99dc60d039e2652970c1a125c128ee51c854b0a9e28ea99cc5411ba54cd67ca8db6a0331a9c80c5327a64e28ca4e0c67b1cd619744e053338c42188c05647678ece147a5b8c31b16e14cc614490a8a65f12b485753259b3213426d6c299053e02b26bac09d1b59359e05e8f5499c7027c05481a499c335d46718439086a3382671cd67087a338a6bacce51aea10ec6b4531990ee142c528531583ea4162986c64722d1328603f845485af328416b4eab85463aaa985c0c701094c1615783151f514bfe7628f6ea5f704fc7c052f78a864bb252fc60114bd4bc652c92ef8c1224f225fc021097d4bb6513860714b1463e116918f0c0917ce2f983bd204d4bae06382a4a42348441958f58a42310842e185fd0b2e3bc252dcf7d0c8e14fc21085c3065614d251aca352422296a941c4bd2506009a2f7c3c31eb205242f752e59d8a1932520c0f9243513ce2798a40a5c30c6c1c052d782d60692967c0671dfe009c6cc92c9876a3fba74eca79020e3a7408552c7a41608b430285fd0c92375c19252c181b2048a8fdc27123f54aee1c783aaa4c30e3c93052b786220cfc958c6a703420e127c2c5431f094aae2e8840a9f2314f47c852a9a2ae190c59752a79c761ae46b1529988c20f3a947c51508514a1e28a8142a4f731843238f7c9bfb08cc19a4d8f895e03a26c5c9650c16) (ReplayFast.packedGroup 6 0x241c2828a02920f1434309865d080627e433d87a50e6a241c0c286032042282c77d917a9417241c4fc865d080619ec3d28735030a408427c860115ad241e27c89071df64542483c601120d27e628686130c06282c77d89f8941713e45054a139b32192c509822903ce44c492049a381d637fc4d14a8f830a2192479c38f086121fe43f88f3151d45168eb80ef111926e630089b8a0b309dc0ff45c18b820cda509cd9904524162505c6011415129e25384d091b709546ca821490b3180442c486591b6063448b4837906e45144328a129e3702ac78d4ef981623be2158c64b056129061578a4081f32d6c07c51698bca45a27e7c0b71f9d463e0619264992b02c464a40e588c6039246bc0c111ad064e06081929403403c50050f1867a463a820c6a520814176179905c9fa312c47e850d58cc20b8a74dc0511d3537661318dd8948f291c2fd4a4580462912425c2ad1095408e2379308945f019c5174f1b814a49f277cc0371e3510c61f384308d0b00c4342437982620de24cec0bf2361087e0b1821e81cb058c072426d82ce09b22f9d00f0be5208e411899c9d0b02ec7424a1584e2435246bc4611df1064e0b18192915346f48e3483b9076180441b914510ca285241bc8d7106e063448946b380d6006c05080a3201e3c121edcd6b1ae20f6c6bf42b3a54204941598f8281134d24044407b80f643c2044cd8d068607744549075011237347d5886d0cf2222c35985431b6a01f4023825d0426102443846b38d661aa48118db523cb006403e8047227d408e56381109153363483a81dd01120abc5ad8343204604148f2859911524b2443748f391e627149a7c18520414d2e02383c6a65f19c42569228912314042868890a5230ab4329811d2406482216cc86f24120b6265cc02319710ac6158886f12fa4752907c33b2435184618a91d50c21428e187833f0c9612cc258921a915307d4997442da41e22a2201c42d2692100a308d2910042486a128cb250ba62cb2041c2510105100e85186110ba24d2c83a8493076e100a9a5d0a30c2246644564839907222ca851d0a30a0a4d2a98dd31b13994d2e8748ab6a56f458497c4a41862a0cec5208ade90fb0c540d092b702f2430207fc1e101fe21f29a4d3051b194cbe11481cca3cb47946cc531b8a0a217298cc601165139be3538e6ea55713ac483442d885a4aac308489b8d4e06843ae488b91162a74282889a9c5b38b44ed52799246174c48f51f985aa27842e989e4a383068409e4e2d89fa2732216cd8d0c22470421648ab93a213e442c45c986820a7493c442d8c224c6c8cc931b1156184445693190b9222b47f98e2d085a29f42788add14e62b94562831b23da47e298dd0751b36184490690af0ba60e741dcc67107714c6693885d326962c0a1dcc81b0ba210248e583b1077204540135315955e13ac569530d934a13f44c948ab915641d43088493261a0edc2e88408a61b0e742e9920ca44b29cc3018adca2c3036409e48aba2c2184483a85c9076e1514711862b1f4212c425988ab227d1726246881b0c56388c07d84b122021722748c81b0ba2190c8e58d988b93206c82881f520b23a442e451e584524c528b0c61122c247062499074a2c3184433c85d10d5241d42468d9b067a19c48e0863b0d32112c204508184c64a7a727c1751c9d395e1dd804509ad2ba66cc8ad1020e009c1d991e295a3134472b905095832b045744aa1954213f45684f478a2e3d1a552d16115492b2e55684fd16011c16382854b15953f4e30e8408916b2acc28288b49b6f34fc7c34cb9896e48a258fc2af067637345758cb91bd92bae157833b1b9a3dac1974a87814e08d43f442d785620b5a3f4c3511fa50d5640d85d10ce212b408a8eb10812472c1aa47e7950e09521cec39d1569184630882d50c2719e43f34611a3ca17649868d8d09ea143411b82d5244a206c58e89e11032205c56988b3067a404c87f8aeb0fd22c9407590811b6e26ac50e83471bfe2c7c578871b0e3a06040c48d9d0e6244a4308861306c11fa63f488b2a61b17642838b02a5f71944997522ba45632141f68d6c94f712b42a292c920a23e1a4aeca7b12b94b8632b869ea5bf042c00451e585aa19e48f291c50fcd495e16a89e0a41b1ea458151e585aa19e42ec87e6a38b140455750eb81b243aa175c21d05d6085a8d3c60b130d43e61a68380a1ef13ac57250afa6362a9c285888ca04b068480c8f01870a1624780858c86e7027405584a086d30da41b94df187da0f946324aab861208724c1c2c31306182c4964aa1955613c45504a87a23e096220cc4190add29a604f80a9035525a64b4860b150d253e4a7860b14d12c1e6f8902494033e5c5008f9c94f7182c53d4ae9960e2ba2830c6470a613e3e04d91e49d73363c6f645c98ba217226c3c353004d2e7629886930c992a969068aa495eb0d5c1ac80ac93530d4c75c486f820a4b823d5c5450b8e134426783b520a1171e2a284b11b3241441de84d68a7715bc0bb8536811f0ad48669235011d146e2298b9d08ad0d4e96f84d0860b12bc9a842d58cf20c1416a8353028a174c33c851b0ba6046c4d4451b956a3bec92b439d89fa2c2a1aac3b3004d0d4e16a83050bb20d4c08d881b0ba207ec7c785c710ee141451990131e5e43fc87c811f07864cd41bf85d90c1224f47c08a5e86a7))) (q (q (ReplayFast.packedGroup 6 0xe2e30488b285f7290c6c642b393ce19ea158c0bb0d0907be15882b30d4e0c3c0f7833f0ca63e9408d82ad067e26e2158ca1303ba0acc353830f067e0ac480c838b03362a1a158c2b1061e2b7a158cb5b05660c3c17d837505620e6c7c283be8737284c5ad82fb06ea083c19f82b3061e1a9c0f790d91e02150c4fd893e85f70cfc159830f0d4e400a158c6a70562150453042b3861e07bc7fb82b310da0e6c15981ef10fa0c3c19f86530c220bec583811b10950bee0f78675055a0cfc32982fb1de64a040ec81ed15661a642798acf15732ae44f74acf80da026405285f108a92ae608e8ec49567156416b8ab28c230acc0f782ad05f607b443e8545206203f46c690011d890e6e159928103de315c94842b395c22d6c55c887d061e0cfc15782d103b217a456781ef067e0c3c15782d105a60114438861103b23ea414d82a305660e6c59042b395d60acc81c8862964317a438692f095c321f41878b5b056121f618781ef067e21f41568ae10d4a0c7c71089b895c321f41878ae10bd221f4436849b0f1e4bc2570c33f25020ab40f79291023626e44e28089105921f6187887d1fee07ba43ecab9093617a43c7887c959f380410d4ab981f207ba559c2ad224d2a1e7649251024129862c68589019e4aca514c8b3074e2232136c0d504d927ee841907c8f2b165c3ca9347004d27e682488a6938b165c660484f8462440a420c84112a6140c427489d80460f1243ec61314c507be18781ee8fd30acc19f865303923fd43f4837e85670abc19f9195150e0dfa0f7c1ef19320acc0f78c9910f348d48ad41a383464cca188c31118f913ce71b8e6486270c4c27946e7a3aa2712189d1b911390c1e2a2845885af01b420f861083df0c4c0f7830f067e1b9c43c928105ae087418385e890f30c3c0f781e103ba21e4978830f190121e61e2802302122b7a373c1ef23e21b9a189c30f06263732330d2fd1d1e02c4672431383de1b9c1078312860f1a948f889f283df284c0ec830f067e07bc330901921f61a9418391f1139119863308879034243ea43cc66110f21a9c87d4879861e0cfc1c292b5256d19860ee92f10cc221f419f80ff03de2d6c308839b061e1c321cdc49b152e42aa0f7c1dd01fe198419f820f10f217a41cd81ef033a065c5ad8611266642ac1df8a2887370cfc187820f203221e42f481dd03b203fc330849b23220e6c77e819d0c224ccc8554879867e0c3c107901903ba03fc09586610bd61a9443c91f1195a2d6c03f8611071a16746fc8a29077e27ec219906d114e370c22e907f13f2298435c8737082a35da530cc8719ba3a02514c8d925e10c466a583e71a9d07be18890f903dd24fe3098a290c1624fa521c0d10bf528ee648909d192d28e62fd85fd00da3b1250dc5811d2921d669c8cd7047e350a330d3490cc221d2509c30f1b99283695b83848cc3198433c93490dcd282e0f682fb2686456a502c09d014e069a0f7c311256e499a0eac1ef03a9280e12491b28b9f0c942e7439b867e194c09e90c10716499c16582f707363bcc2ac49fb872a0f124fcca3b1472290c52a49c9843632ec1c148798d4a0cfc43e80ff093621e434380a508e6190c320861113920e7a291c0b903290fe61fc852293e7334c1c149df88ea1622386d22b0e1922764ef850909de22724efc8af09ee2b3a158c545067e428c7f784d1076a03f4158921a93a706cc6ec88e08e1b32246bf83e71ae11bf638686fc939715346b749c590de0b4a330c9c51f564d122c9c6610b2527164e2910910fb467c43e49c5938a4422240c481152127164e28a9a9393112c7d349c5938a402451949c589f613bc54e49bb81d6381243cc87922420e2a37ecacd162e153c37e470da3da1c3437e49b985a20b4c0228db49347179c3454999a2d619ea4c8d2130b0d225e28684f5112d2476249840490b33ee42cc922e894f129c86746b3a2ee2722253cd8d10b24c1435989b1055241d432e84031c36129c49280f3156d129e4d88b1d0806130c2a282a90cba386c075867b0f3e16942538796904f467458846b39b1a216435993050cba100c33d879f0e3a43bc92d90e48d6721649829075104e100c42c891d21d2150c19e84ad09a20d4c87f86b3076a4cd48db885a923b197433d879f0e3a43a4256854509a2268c77d85070c25245699a90fe921312b47f7490794fe23d47018347152523fe790813c91cb180498a482790b24d2441348ab953a13d451948278806209c4558601133213ac4c848ab8cba19ec3cf871d0c0243a492d92aa904f363445590e50a821974201867b0f3a1c8c3cf871d0552130c6ff81cf01d62cbc26b9075104e0ef4509485b867a48fc42d90509157439432e84030cf61e7c38e8dff01d641d431586130a0e43b243fc33d10b70aec11483351bae0dfa42cc85910fe216c27c850d0a0a274c4dd89cb1df6271430389de90ff216445c88590806141443f8a0511fe06148e18347157121fe455850d10b2197420189070cf61e9439a887f11ca4d3c530487f8cba100c33d87a50e6a3bec43f8607123a4d3c590490790b227cc77d8a1b13f522ae27c88590cba100c506867b0f4a1cd4484818520422b8242cc90710b2241c98d850d120e22ac4dc8efb0c02460a455c6011155241e48a840313f2197433d87a50e6a241c282915f030a40843008ab293f3) (ReplayFast.packedGroup 6 0x2b7c19d8b5b1162194c19f8a4105ae167485587af114e0ddc23b8ca0867f0b3c4dc80f9062e0cec53642cf81f226e418b8dcd03b20abc5618adf11620cfc4dc866f055a21b418b88b101fa040c91881f30e0e0b3c65b45a18ca607640f084bd0b42295a55cc0f9244226e607c886d13712a467c79239194128d61168334937302247eb42cf840a1a22084c109055a373416789b89163339445843a3874628d2536c2ad1371279e4f38a9093df1754586490392a629b4038890293933b941cb85a08113022443680f892d3262c01f89f08e0f194c08280fd0e0d252e91a83309157252c4b44673804e109c65742b98c1222fa044cd8d057207840ec80f919ca0224567867316b62b3c4e4886e8ce74a2470a42b999ca3732044c0f9055a339432989ef0ce607ec0448597057222ac92a920316b6483a455c0890ce6194c2cb82b902362d6c6e69209240e22ac2758501147d27be6c680f9055a33943298b5b1b9a07640f089ef1572222a4f7c65319ca03e41568b5b067637340ec81e10cf229042ce89ef06d60b5c85588a706ee11dc03f8dbf08aa0ec487d47078d2e1c1c2d080270c9a132c9234707876a40fc18387071eb5359e23e88a688a71c1c2294d1d8c1224ca68dcaf30c1213f44a84cdd906e337464c4ce585fa03e219fc33b16b6041419f886e99bb397c0c58af298cf165c8a949458c0e18244a24a198c12258a435ca1910d6063448c4a77a5a2319a4acc95914ed23768ca8cc106fd0cd619a8c6b06fd21ae4358a1911b9334e1db928a9983029c11a8c6a993324dc3048a1c992f18242e9896a9107151c306927a862b181c44140f981f2042418a833b055e2b1c7cf817906613246023803f035d2b6e3048adb1099321e197835b18d70cbc0ba833498af18244a8484591162112590c5e907f12c7e120896e963311f42b84b0f819e3cb48e782a4927f0d1c593483f927e20fa57fc6a91e0d042619d810895ef2c0c579c60912c12bae92e81a50b190b2e2cf82ca956748dc1524a858e5636fa509c17b218121f6534912085970b2c762434f98d60d3c68d469f815644f225bc4b722e9156655e9119156d12ee0178d6686ef027404f862c83bb198c34f8ee70f6504262ac8b5b0212290401182af01f20ddc0ee812901f204241578b5b1482008c2ac83771566077679f811903b90dde2ac8a1316b60424520930501f20ddc5598023055e077429f84bb0a6215bc055847d21562c7a382c70510f9253e2c885aa86ef03e40848a85260a2d6c5208a1306ee2b7c0128b190ab2008c157811903ba14fc27185308ab3284c5ad81091482008c98282af150a03e416b841d163e029c0ee437796b62b7c0128b19055e194c81f839709ca156491e8f9f06ee1a624a0c94f0c0e18244a04a1394260422559cab302de4ada4c0c60715210e964c0825487470e941d18ab095cf4c5c55d4a8583c23f923fac21d20b20862165c06b01460b2a3e1c7f50f850e8e1d183a715090e961d283a714d92b86347868695b71824282895087170e2c426425184a22cd2554d0af155128660c38185143120e641c88ba959f191c5cb8d9893934b241b5493f915e062c43548b1855e3ea41b545399102181c45944f38a863f2a1a8c607138d0d3e1f08d1c867f0ed47fe8f0682130abc0848ade861f029c04d82a483bb052c7cf4109958e3adc19840f983ba03e207fcdcf1b0503e608493051b1a042407f830f16b6290456f80250046167407c834d22b644942138ddb026a232c118834d256a4d5434780ad0bf211f494140f9821207bc07c830f1b9a2d6c5208adf260a03fc19f8ab3256e0d441a7819d10c6108c279836a81f32d6c0848a410b3a00941878adf01fe07bc07c8b19127e109c45889c9065614e477885f889e70ec42794ab3855e2a1e7d8833091630abc19f8b5b1482046401280f91c020c3c56f8dcd065e0cc411888b1041e499c1c4819d150e440a458c0ff004a008c187821b11624014941493f82120abc0f7833f16b6290408c8023061e2b7c6e6930501fe052c19a833104fe24fc1d882d709e5284e982836a941739c457949c98b3a19dc2ff8a43072a0dcc20248b183de0a6c1078eaf0815042608481dd942607747c2836a8fd318244f04109861e042456f42cb8b3a28e46e4862c821304241658a0a8897190417d42cb861e04242258a13059607bc329893f076e388c321864724aa08142044677883e17fa2f0c50511610b6688b85328213112c2f0810905b219dc37244f38ab244bc27984548cef284c0ec830f03de0cfc35285e71391178616c844b03de0c3c2f086e485b3112c5ad8a13059607640ee830f03de0cfc32990a301fa0b641d98ab31b763e7433b864d0b3a1fa2559c0fd067e2d6c50981d9061e0b640f785e51f99112e0848a1303ba07bc2258dbb215e3f5a554d0e711752a1e2128f4494c32a443038b2293cf0ea455d444b942607845ad81d916320c3c0f7833f01fa0b641d9844b1f3a1a3c96e8dd11b96432a49fca1303ba0daa225c30f03de0cfc07e82d907663caa1b5c9471b1504265098b5b0212482406d830f067e07640f086e7041e07bc329840908160f1c225836b21891c163828af70a922b6a43ec705161d212e1928e430bf118463048b228213284c10781e103de008c7e681088baf2aa42eb8aff0a922b9a1cdca391b19)) (q (ReplayFast.packedGroup 6 0x39ac4e685a50d4217cc4eb4627858a0b2415381cf128117ce075901313aa189c597452993e2250403e91b6883344a444190dc873b08b464341a3811206fc29485d90806068c40d861308320e743288545076e3bec11686770be6165c2c7864b0c8a0af48db84d500fa38344f845f38ba649c21cec1bf0a52176420181a31036184c20c839d0b2e08b42c78677057a46dc03e910113e10e762e9839c88330d0411b835d086615cc2a186a7195e226c2498699021645145c5829d16fe030c14b92750915068e0d18529037e176420185f30c26106477d881b067222b46e18e230c564144325833584660cd22f9c5290bb206fc30990af1b360ee464b4539a14a2c5a0d1c1bf0a864abc0df85290a864b6c2ec8613113606fc29485d90c26124c35385430806206c2e8888b2642163492e81a318cd14a6044853888ab124c2a183b71c563e8c525858d0a52398c22a45398a722ccc4118539136a17cc4f648238a723792311c609125d14e63008089037e14e4735879f0e3a26c44118623219e496c6ff80eb156e1514588862b1f0e4672311c5391362188c735879f0e3a17246e548238a722492311c53923fd14668388ad50a311696210860521e2191c52d458f845a3db492282a110c514e60448538883310842578efb076e3cdc7ac8177083114e641186230b1e14e4735879d1b3a16942f989a1134a41c45ac92488b4b39ac3cf8609037e151438e8657125e256c26182a91bfe169407587971f0e12ac4ab48238b1e14e468e86a19cd61e746ce865713ae276c838854b0c1a1a841a289c08c4714e47168881261a17ce99e84c28b1f163c0df84210be6191c30245f39cd61e746ce86571efa151c3508b591275163e0df858f0b2e188c25788d48b1f06fc29f8e6b0f3a367432b886d0c8e163c2ce859f1eb23df42a386a1068a235468e8e6b0f3a14fc3cf871d0c1231ec497910d0672052441185f30086469246acd1d110339ac3cf871d0c1229044974539837e14e42a18dd3195e3e1414e85c9021645145c08b8d042242a2311cc611efa18347814539837e3e1430481bf0a8639ac3cf871d126624bc9578a4086ab08b42be8623190d06fe04488bf039e181c6e681bf06aa271c8b1871d0e62241c4fe4355837e181c33c898b080617646ee8a7f0c26142c44084f106360d5453941bf9b9a181c45f81cf0cf2262c2e8881b0806176429c8ddd138e23d44fe86130552458c6ec871b14d6150472b81bf1b322b44549919b110106fe01081bf25f629cc46a8a928a73181c4a38caf0b9229ac28285389317373445f81cf09860d421aac5d118ce102c1aa8477094203345234987808a3b8c08348dd881e146245fc8bf05ae2a0a2cdc2bb0b3523561a3855f8e46435216bc08920ea0b5c83a88dd0abe182c46a48dd917e483246ac8bf11aa17444c38aaf0a02184c46e8408930f22fc4b248d5917e23546e6898701e641dc4f04987917e2aba46ac8bf123d0cee19d9012917f41d445f82d785ae0daa45fc08920ea181c45f8a928abf0ad41b589f113163e047b690a9145e00540ba814b25ea49142af842520c122fe303898705aa195c73586090f3e1bac38e875b056a235445f49419eda385c85448d59b9a23544a08ded81e60b242d48e0e91ab27c47c0806f027e3dcc53548bf99be235445f8f6d21520d1414486b69bb7165c9174dd18b2e45a24c3c0890c0e37444c38cdf13fa271c4b485a71c81376692d84eb0e3629cc6ce8c6722ca2a4a6e8c60706a2197433d87a50e6a25a41b58cdf094e0d444fe933124310b9615482e48e9b1d343894dcd92b226aa523c13d148e33aa6e5c8b9124a40544f44cdf86d64a1483a44b78c9e12da2cdc59f19bd07f62cd81fc8cef167433b4dc389624b226dfc64b1d7136d60448eda9b4f00fc9674d8b82ce441a68dc0c11b4d339601f8e9c8a6b14d49414a5ba422296a517c0c7145d33060ae856892d3181c54942d7845a262c46e8969002a00647c88cb70c920b5c7c04cb78c0a49142144caf8ca24ce2650d23d0add2d661a2860d1381256630389868c4f192c313453580d201b429a494392b218244a14adf85de08724efc9df0b192b56306925e959f046c8994ac383e6337a55cc67512952ac6087813c83fb0adc0fe4a91895a3e1c1a98a6d823a041a0aac155128203cc536458588021612536d1a7125d295e09e8a47a2c23bba520c95124b6231251bc9a50a0e25fa4b0c961137310843024961867a08b4523490d921a3c2a490c69704b923764c5804313e122c60bb80ac912304f40b6812890f72584283893c90db108463088a706ee11dc4b347af956a2a741e58a328bc313f42f04707a24a415a2d0c891146e141443d44bd81364772167c397059d1076897845a867f3f5c57b8d1b0f510cee15690310b3e21ba18bd12f08150bf62a2862b2002366216bcdd702950b3e6e38f328107010404141e19b4216320eccad5156104263038a6a81fb2c14490818b143d03e62498b588113022407e80f910da0bf48d08fd681fb076407c811b13720abc18b8adf021226e418b81d921b222c42a28e211df612b407e86912592400490d41d9937203e433783171b9a07840ec82af15862b7c19d8b5b1162194c55c82cf1bda330446e80db0a7e168425e841d1f7a2a4429842cf859e26e407c866f062e37340f082af1586) (q (ReplayFast.packedGroup 6 0xe0418f86a70d1e1a3446585f7056a08c48ad9125205e14bc212894b033a440a18cc303056a31648ad820105fe045c18c431f869a0ce4181838522b60e0c15a8c5902d60c66755842522490c06139847106961a6c30d42ff869a0ce415a8ab911a5076e5058ee88207239c51d92ed14b2040c53181a305aa299473586090f3e1e7449e8a191b3a28cc0ed8a5105fe4b8470e860d0a8e297c93d8a490a9e28fc19e82b5146a404a17fc10314c6068c304893d05a2297a0edc10314c6068c53282d51cd61e746ce8609127a297c0ed82d1868a262a0edc10314c64b8470e860d0a8e152c93d8a488207299452c866314622944081887725da0c644fa88e703b625fc70480ed25e21cbc6f98a5f0b4a367431891a91491076e473831913ea0bfc9768a590fd610644de8a5f25e20ab418083430b76076c1684319a5da0bfc2a2913b25e10bfe081887714622b04528410391ce28c45288a590fd60c7c4bf81ef063227d420c89bd02060ab45198a5f25e2139c17f8a3f0b3a12da20cca3114a2062c52c8a651d6a40842a5872f14be181c5248d9d0832289a18fca3114a2198c52c87b51466263c18f89f5031628647df47b59462294452c8a65151e26f470889f50236297c9788a3f056a1ed2547ca3114a2299454789f522f2062c0758c791f2e152c5244a8f94b21a94977860706823c1c5134a31a5ee1a8c3278f7525e119a63348df50e4e151c399912d0b11198e9788a650cc626f41a38a8e8cc70d1452c92ef1316297a170c66305c228c47054ac189fe28ca547c345208227d251dc08912fd28663ad871d1bd9282e259864725ce0ef42e349dd824648ec09049b98c9a371c073927e934f031488f496380a201942338e5492c3098c843486590ca061c5478a1692bb175c0d18a0b15822b5a4a2c94512b9253e51d83df07ee31ba499c1bd0112079248cc53f137221b2457cf810c92181240ac8151b862c1445789192202286248ccb05143222bc40a8b0523fa151425683531fde3b144b048af8112269c2568fef0742331c582854506a63bec328802101f603744578cc91232277480a87210efa24cc0e88cf112c524ce40a860116261e545868933129d33c666380db01ba2c143008f811625332608e84ad160a15141a98dc3102a45b48fe4cc389c2138c6e34c6d816a3bda21ac45f086a1e9a62accc71ead2e6e0168f5494172b045054a41804626da51dcd2707da31b244ec015113927be6718ebe936b315451d83e71735252e0b68a40910f252c44383131296042c33786870d1e26d46f04887862619bc4f786870d1e13444434c9b8a8a0daa4a5c313185e07ec2f4866f0d0e1a4417a894a992f11dc3164c7f9c8a0b2263dcdeb18cf1a3c7fc40ff8c4a159c37e80fe98c322fc5304b59804200540f24b339a9611b46a84ad585aa367a51dccc91a1a33246618cf087e3326c51d83e707e23622561c78b20992a567d08a01095e005c1d2cdc707492a0e29f913a84af440412b4a7f88ee229a22ac4930a8638ac22a925d145e15c252dcd8f06fe2cba4a9c66f1d45021e629808692970ad44a548c78b3a3f5451a4087810e04f23dac22d1eda0d941a287b51ccd1bb6376815a85a7254c07988c682070ab48f481030d220b4a218c3930861291e3c58fd092770adc49d4423853a3f5a1cfc42307660e7a520d23505b128be04f841b091e259a445c62b1922222a4f7c66f0c9e191c3259254938f179c94949b79dd20f0c26949b5802a0d4c3259230931f139c51f498b856a3db21d4ca9507522afa4bac3771e1d25ce29b856889032c542408a62874b07241d24941867a28d249dc1d723a5114e2a28453060d24de7be8c610b863d647c7817721a124ce4f78a52920f01140f248d5892a1012373c2b51585076e0ed834311aa1b9a1e2c013003e0f14923404b80fa04041de804a91ab151433b83b5083e093422c48d3869a4332466c06b228122b601082b703e648c2445ce23237e18aa441cd9915a122061db891c909b165c99991528d4307940de8edc8c4f359c2fc4613883e009a2f9ce731f250ec620f83b10b3a476a2f0c5e1131d17660de82148b8f42ac2fd8233004d168e20d88628a731a9c81241a38112068a1dcc3a10b5506fe2a285c715a1068e2f985d90c26068c40d84a7037e19e444185390c4e1a841dc833d045a1f4c33b81cf1c82094488082bd06a90ee664b8de51cbe466c304895b109a0ee44ab85a30b4e2202350c1a30be6206c25381bf24461824350892e8c4f17cc0d1881b094e06fc8fc86090d4224ca29cc8830be6176430981a3094e06fc21085a51f42222c31388ad0a722af47ca90f6915b325c7a5860d225226543d881d10e3a2902445c1bf0346129c2d28d1c910717cc2e9881b0346129c0df8a210c1224dc350c33d045a1f4c1aa86770d4122062558c7e90473f442578f9112fa17ba350c2bd2201189e30485a5125d17ce0d184a7037e17cc35086270986073c3e98de48c4f068c2f986a10cba068c33d879d0e460aa495286090f4a1cd46ce84a7037e130c0e787d31cbe24dc3e586268fa70cf411690a913e219dc033807d236e22a434f8a2e8d4323344da865d0cf61e9439a879d1b3a188c11b89750faa1f4c313d0dd243244a487e90208be727b40df81a312e6234c4db84a71cd61e7c3d2871d0e6a347431380f3067a) (ReplayFast.packedGroup 6 0x393435e86d11f36093c0b3812b0092344407089dc836308ec130805104423ed40d88d3924fe21b4636816701c23442072c0e518f9087e219843d240a0e546a440e580e6353c23184bf015e03943ab843f0905039601584bf0d7a485a005cd550016351463e80cb1a2a014425f80731a9e026c10f87a30eae1d4c35e83d50eda3e6c30b82f701c90f5625f809b1ca21af41ea8f9b05ef1364095812d0fd5087e63e802b1a2a017c0398d4f097e087c35c92168017017c02880731a9e118c25f80af013e026c5ee8267231e1d5c3aa87530d7a1b1c1e98e7b049e351c6888c7d0a5600ac7cd8d4d01c2214c0958433087a048491a8d4905ee48cc6e3927e8007352c0288d51097e01cc6a780c7018a351468a80031a9a01940058d5504ce346a005cd4d18fa01cc6a78d51097e0f5c0058d4887af118c018921c801735341c980c51a2a058c0638d4500a201cc6a78463097e02bc0058d431dee3944744400b8086353463e80731a9e002c127824d1265093e63e90c71a71002e0398d4f0d721cfc0058e928007031468a8163018e351402880731a9e118c25f80af00061ae436186bd0e7e1d6477b824f0906463c6a1838d086648146aa4003818e35140398d4f08c612fc001906e849f12fc0398d4f018e35148c78d5518fa1e4c005c5ad06ed000e0628d1518fa01440398d4f08c612fc05787570ea63944127821f000639ec005812b1a220f3c26c9234849f031c6a28c7d00e6353c04f826704c235546a185f507ae10ac869838d049e1e4c2d6862e87af31f40398d4f08920f5a436c6bd1f250f5e1eb8d48800701343ab87530d7a087c001805490cb04c467c452b98fa00ac0398d4f08c64cb425fc073062107061f18d4a831f33e4049c8d31a9901ce0648cd718fa14ac7858c7d00e602461f58d4a80e71aec36386b90e7e1c2c63e80c919ae00ac0668d15019e35140578bdd00e60244049816302c2057c6a88d471a220cac9348d4310a635347dd843b1a7235240e08d4a80e71afc37b86bb0d8e1ae436f852b18fa033468a80c919ae033c6a280af00e633e40a9818f192a0d7c6a18d4706563b1c68840738d761b1c35c873f097e355463e80c919ae00ac0668d15019e3514057809b10ca352c08188cb080235247b08d5111a601cc75e8c95046e21b2469c14f1a22036c84c48cb8d761b1c35e8c7d009a10247e9856b0bea350c77b8c951666053c2968d1090ef3ca48448237047621b669c82811a8521966a68d4b0d721cfc25f8d5518fa01340648cd700be033468a80cf1a8a119c93692c3133a13742d68d471de23542295cc7d019a04cc68a44bf897e35240678d4504ce31f402680c919ae00ac02f80cd1a2a02bc1fa92170d7214ac6a8847102c61dda295c0cf0192335c0668d15097e352463e802b07ea485c35e804d1a8a2194688815f0a56411a432c6bb0d8e1ae425f8d49019e351463e804d0192335c015805f019a3454057852b133a351c429843b24d23532429c07704760cac6a1452b88de352a25fc0cf1a8a099c63e804d0192335c015805f019a34540578bdd1a9611bc1f592170d721aec360873f133a1ddc36387171a8e058c0af8d511a22070469c8ebd048242520e0c0e1019a02640e0813d1e7a48d433a82f319863ef20e0c0e10132070426c84e309c20f3c1c68e0c83830384066809b0132430482e82f71f7a0e5c0e08dc724e614ac25f47eba58233e23dacd1518fa04b471a8cf88e9f2e3434c434d869a0e0a397c2d50f591c360bd92388ddb2194847469da0fe040a339d1051365198e095890c8c370fec76b45f782c21dda2ddc3770b061f9a292c1490ce5061e0769015030e1bb225bc4410ad6162c77283bf257240f47cb446b817238e220cc853034623e21c4c625050a365452141f18a5a4a320e2c1f1038a321a1a5c01725b10d0e16a81a2863f018c784431986320fac1f18c72863334bc1fd8c6e85ff322c2d785b51912082463e423193d605560d189e080733aac10a402986720d34181831900524ac443c8f3f081900a615a8c5906320c0c8ac8089119608c4119803922b60d3417f838107120d0c1a58cdf05aa05542fc81e5252e241c235831f005210341028ead0a2a35e46bf8d011ad60fe4262874e82ab337c16a83030702314c0b5817f0112183464b837721a2069c08d86650cf61e746ce84190a4a19ec3cf86eb027e22ac25b81548a4b4a5c670415582aa23bc2a688ea896f3cdc37e44199afa35dc673869d08722a4a1a5c34d06060bfc1c0803907120d0c708894886870c6415a8c5922b2232c1188039068617e418f840d1d5a424c06289668687325c1bb896685ff00e47088fd705fe0a8c18c830306720ad462c9159119608c401c915b05aa0d0c91e8fad1d5e449429289672616337c100820f1aa61c346448d851ae247ec674434385aa0c0c8ad8d81041e0d2a17fc31906064564465823122b60d3470885470686080410782ff08d6046c8928f370bf2325c20590fa8687151c8ad834308320d2e45f9125063245641a54419a2b64c1c08d85470632456401c8e110bae25241a5c53f063e2462169c2d312610d0e2a382a306320c0c19c9159119608c401c834d070a1a3c18f85f9192e259c66f431f8c8e14c42064319a2b2232c01c915b1c2217dc18f868f06323f5c45f886d22490c66181834d0632)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ac5ee8d110222362c6a68a4501f105060498d4f00b634540a081908327016c68a816d0256000c0c88f310126353c02d8d15028315fc63e813119f240ec4508ec881bf042c08380df099d048e0498d4f00b63454095800318fa064c0d3813119f229e42498140812731f4091809300b6345409580030326069c2a18a7510c9048e095800300b634540c981230349064e02d816d1a29048e0c885731a961184049847f00b63454095819b18fa0c4405e819318a6410c21980150086120c6a48757071e048c72884d9079d064e5ee80030256016c68a8191033642820c8c05b1a2a000c095818f82da069a0a0c03f1e1a07bc6f14093812604ac02d8d1502da049c00188790349024e049814100b634540b6812b158e048401180150006063c79381a4831f05b4090801b06ea1a7c7f040938282024c67c805b1a2a05b4095800317ba1b4c0d290d9202607b447c82d51aa6083c65288be8127047402d8d1502da05040498d490256000c02381a5020e0dd41568a2c80eb02dc36680748283024c6a4808900b6345463e8215009204c46f18cf88127024c66b40e5871e352a039c46508c635549268d5080b704cc63e400b8112041a001c09b0006039468a800b19ae31f402d812b025a1ed467c82ad007e378202dcc7d00b635440728d1500e6353c25f93371d05002e02d8d5101ca34540398d4f0af2118c25f80af031e120c3aa86c7001601d40158c7c8017050467c80e51a2a002c04d814f049d05060398d4f00b635440728d150af2118c25f80af0066054c1c08d490282480403a4141801601cc6a7809f086610e48248d4c81cb016c6a8809f013602747ae80cb19ae35140c88cf903261b8c15780e51a22059c0a880d502810abe0c986c90136027404f8f5d19ae31f4015800b00e6353c0578f3b19ee01dc6a48d4d086641220c9c19119f2026c04e809f1eba335c63e84bf0d7a04c47cd41918016016c6a8874b1a22059c001809b013a027c7ae8cd700be31f401580cb1a8a01cc6a7805b1aa2118c25f866104ca09846a383271a85002e28a800b032234440c98cd7029e054468a8cf901960abc0228214855f000c28a800b032234440c98cd702a233e406e805b2166087a0c9c05b000614540c890b31a22002c0628d15029a33e406e82af1dfd06460398d4f00b63544231800301360ca46a3832d056a05a46a1819119ae031c0628c7d1a8a345480f857906be1bdc291812b0f690646001832d1a86018c1948d4704d6016c6a8816918fa01cc6a7805b1aa2118c25f802b25f9002e0398d4f00b635442ba81911a2a064c66b805b1aa214ac6a5800b1a9906460398d4f00b635442318003015e026c2bc82f30322351a1c0c43d24023baa179c05b1aa2064c66b82f31d9a31f2179c05b1aa2058c0398d4f0af2017c23184bf015e1bc437c876d0eb2155c241869b087235547db8d4d0bea09ac3bb80511a95064e0398d4f00b635442318003015e026c06380c518fa351468a804d0af206446a3838106be09940c986f107a6161c3ee419181c6058c82e82f309b204842aa812b0ee61be40c8437f82a60dfa02dc00300b6026c07182b5025106c60248db481cb000c32486450c962f7411d81b080b7136402d8d4900e6353c63e8d4b006223ca02dc0731a9e039402d41b192f2350a02dc05b000631f40d88133026234541798ec919f106c602d84d9000612fc0398d4f18fa06c468a857b05e6038c79e8d4b008e417c3b185110982087e044810e8363000c17980e31e26067490f405b89b2000c32486450c9612fc0398d4f013e027404c8bdd1a8e016c66b81b11a2a3f7c63e8d4504ca0f5c0b28d111a9610ac7cd86b90e7e4a64936838d1a9a07c44dc8433043d10ae09582b5158d0f5e63e802b00be12fc0578e8e8363351c63e816100b6335c02f8003097e01cc6a780af009a00ac2bd8133242e1ae435f87770dee09ac5ca832d1a21016e0398d4f018e031463e8d451a2a0d7c0b0805a81cb11846a540038006335c63e80c51a2a04cc25f8e8300e6353c6a584610006335c0628d150af6031c6a284bf2681000e0398d4f01ca352400180939ef2352a001c0e51a92063c04c809f000602740498d151fbe351463e84bf00e6353c7cd8f290d721b0c11b824104761cdc3ac8d391a8639d47b58d550bd617d47f68d4c81cb063c04c809f000602740498d151fbe351463e84bf00e6353c0d88f9b1e521b0c11b824104761d6469c8d431cea3dac6aa85f501ca0f5622f8d4c8363063c04c809f000602740498d151fbe31f40398d4f01362f74095813119f24b0406c84e309c20e5c706821f1a95063e039843f1a9d024e63e802b000612fc0398d4f0af6485c09986bb0d7e1b0c36386f70eb22e54688818f1a92024c21984390361024e25f80731a9e02bc04d909100ea120c67c845f0125063e63e802b097e485c36187590d761b1c0398d4f0af6000c04d843d1dd610d4848818e86ff234c67c42f7829e1454127c37f1a21087e6a28d39049e39cc84441b1a5a63532001c0731a9e35442ba800281cb12fc0398d4f015e3f1c7c940039aa2352c0018cd701ca3454005852b1a99002e63e802b001601cc6a78463097e3b5c0658d4518fa017c02880731a9e118c25f80af013e026c04c8bdd086610f410f8faf1a92350c1ca904904c210ac2f581b10e1e) (ReplayFast.packedGroup 6 0xde4091807502823522087c40f021e49a46a841ed881e043e63e80b100a7353401b8cf918fa00b402d8053267e353a029cc7d000611cc02984a108e600dc67c802d00b6000c5ee8433088a110c2208cd71a920fd402a810f0d721aec0a981510e521b1c68a8d11220643d412f835d06f60db46a28d4710ee05a41a4869b1aa9014e01b8cf918fa00b402d80530d721cfc3b681ed1a9207c67b08d4a83db15cc63e856b0a2a151c036803719f200b402d80030ab6354c6a58b3309ba408c2aa8d5502d23b3c6a341ad806e33e4016805b08e635346a583eb09ba059e1128054829b31f401b8cf90066016c087860b0f3101d66a7843f1a9e352c23081c1006e33e401980748287000c7ab4123806e33e40a880d50d721aec36f86c7028600dc67c81510006059c0b28d511a8e11e48158fe1024504be01b8cf9029a04bc63e4171806e33e43718ec6825f00dc67c815f025e353c05c83791a9215ac6a5851507d632a20a0c5150ad503e605f8ea8816f091c7468434806f00dc6a540738062485a01bc0f9006e01cc7ce90ff098235241ee857300b6000c81d91251a2a344463e80310172015435d86bf0e761bdc95d8b95086607c201bc037043e335a01bc0b701f201cc0378543006e116205bc0731a920f7402d800314ea335c05b8d4d087631f477c8f9b031e1ae426c84dd0e6e40ec6a88c5f1a2a05ec17b40b7800629d466b8037816e353c0398d4907ba03e402d8c7d1f361ae439f8f611aa215fc0bd92691a2a0dfc01b40b780e63524230817118f901ce07c857300b6000c6a5805100e6353c07a8cd700be02dc6a68467022231f47cd80b1031e1ae435f84d909ba1bdc6a884750afe05ec68a8a13172a344403480ad15ea097c2fb8d46822305046a540b79a9631f41f580731a9e31f41ca844101ea335c6a5804700b63e6c35f86f70ec602dc26083c6816f03e42b9805b0a22136426e80d92076354486f81ec80e7352c02d800307c601cc3ab86bd016e35340d6811119ad06b62248a7480e7352c03981ad07c6118402380f90ae631f405e848308660f1a0f6cd11172a34520d6c089224502de1f180f90ae6016c72886bd24da136463e903b1f3634541578cd680e7000c05b8023072a370c6a68f5719ae10e40398c7c816f13046a583e3016e31f405e81ad017a0f8c23080f90ae6093c2418cd7086607b205bc4cb0982352c1f1846108fe03e42b9805b09b214443af87610e7e1d5c9368d4d1aae157423c928d209610cc66b80b7090501ce02d83fb1f361b0c3ac86bf0dee1aec36380b101f215cc241846308ca117c6a88d551a9a437c03688771a2235145ca80731a29093e07a8d4f000629d407c8573017a0fec09a41ad849e1d5a0b8c0f90ae6016c0d64135886611241ea84828247350c64a8d44806f344401b80f90ae6016c1fa810f1e3a3be47cd84331a9e353435f84730dee2e5468a857f1d9240ec33a923309c9043e7cd80b11e3103e609182ad000603e42228a7481f331f409a8d4902e20ab46a583d919ae016c7cd86b90e7e3d846a886bb0d8e048c239800301f234e425084331e52422443a8d4502f61d0a07cc171055a016c091847301f2000c02283d90112043c25080210866079411b8f28843f03640448efe824731f409a8d491a9a0e44156817107b2016c6a58467043e335c7cd843b02461ae426c84dd0e6e3544209847502f6426a193c25f0159087e01f80f901b2087a179c0f519ad0abe060805b000629d421984491a9a117c77642ad855a352409ac0f901b204d20d6c2470d861d640d687a6855b0e842028170849f31f402d8e98835b000c219843d03e105c60b88d4918fa0fd4081417182e2011c07c821e82e303e444e413581123bba07ccd4b01f2353c001813502e2136407c8d4f07c6130402d85110ec6417c63e417181f2353c1f1817100062f7451f84dd035a354408080fb207605ec77a8d150af61f942b38f9d0a7a12bc15a8859149a15bc52a847908fa35543078a4f0d9616944b3417181f210140b883d901f2353c2608003076e0ecc63e8d4b03da07c653a8cd683db016c7cd86bf0d861bdc3ac81ed09ba354481d8d150af62e5446b8d11087207c46a641ed80b63e6c35f87630a2215ec81d8d1482e303e46a584d907b2353c260805b000631f482f87630a2204d62bd85751a2a35440b88135034d06b626e90eb1aa1064e45985d3117504467cd8c7c81f303e4001811108e61282088c11118fa0f6407c80031a9613046a681931aa211d425041938726016c26e8741031e345453c8cd683230f042894111893603e66a584c100b6044468a81911a923fbc7ce83dd071e12b43a080f91aa212340bd85688323044468a84c100b611342208cd71a9a0e4c63e83eb031e1d0426c870d1aa1063e1f5812282830fac63e4111826a0442091c2251f350446001818e81f3352c1ee8a3f09ba35440bd91f681271aec39d92ba80b7000c095805b1a2a024c6a78c7d026205b467c903b1d9219d407c8111035a384443884ad1e364482088c05b1a2a31f40988cf9207603e4001812b02da03640d281ef225503e602d8d1518fa04c467c8ec90126353c00181910922050407c806915e903e60c98d4500b6345463e816d0126353c0c88491000605047e18d4304c215fc6a88573026233e481d84d91d92048c66b80b1009a)) (q (ReplayFast.packedGroup 6 0x13c432d8c7f13490c9e413860106450c461938a7d0c560c42193c50709e228fc31592248623209c30083108647040c2838310863f4d6430090ad09f22b72188d18d02050bfe41c808900aa03b493c892885fb27941e589d485ef12b469f42f3a2362c22172c02100361eac44e42d79f2e363c520814a8597419c1858886855f022419142ad8c620aae16a867a81bf037c26b427b8afa4cec854426b8f16462212fcf870d1e38820a6c94f0299094e32e91c8849f12c41cf42478a8628ba122c59f0dcd0896014911c812f032404b407387ea01ca110c0bd13650236310808c843f0bf477441f1a48e10720f6c597059507961ec8840838312a431b84c6835b2e447c341a7805e4a9c4b0419185aa39aa0c7d20b041e27c20bbcaf5131505c619e839c81ab0edc77d84931f46035443984af1c4a398c4c841679166140c557415f96aa054e61d83e11861054616a805502a22cac078819282a30b5455d414d9a6634ac1f08c768287133c26b864b09620cd48284135848a056a097c43305ad024681384af1f2202447ac4111856a1c1a01bc2db1afe32246748d5900060fec01b410f95ea45fa07fc6990c7e0cba07ccdc31b0d03de53d8a4681cf4ccc2be40e591f24b7a06acfa108a9030629780e8817b02f44cd80b309d6264a05ec9ab0166264c0d185050236215205bc029034502ce4d58959016e26ac0d180b3134a2b3c1db8938816f26ac0d180b3134a2b3c48e893880ff44fc03f914708a502ce2b984f1146e3bec4cd4091807e44e2045c10b171501d632c89990b71016e012801903c9015641889b280a702ec7da802f1cf900ee1a39062806f3b647c94033813a09ec2b240038066352c0298d4d006e33e402d80031a9e31f4188802d017a059a001c03300a635346a58393006e33e402d800318fa00b40c783eb19ae49b404580f50e8a1cec6a48763132e13142198513223e0b5a019c0331a2a05b46a584d909ba3544048803b2472353a01dcd4b006634540488c7d07d600dc67c802d000605b40d584db09be13640298d4d0726119c028806500b600ec05e80751a92015427884e70d721aec39f86c71c624b0c05981291f6200540698d110d5603dc7e785950556335c3cb8f2124a6410c392913b05ca273c95e8ee88167352c0198d15012231f41f580531a9a016c01b8cf9005a02f402a86b90e7e4b0c2d686bb0d8e1cdc233807509e2136401d8d49000605b40d381ab0726044c70880b319ae3c842198c5f082a14542f580fe816700cc68a816d1a96014c6a6803719f23f3c21c8d112596317a048cd4b09ba35440198d1500a6353423385730afe353c1f18c7d00eb00cc68a80531a9a00dc67c805b005a02f405b80551a921b0c3ac8483086610e47908cd68077014c6a6805b048e02f436187591da500ce001803b00ea335c0488d49006610cc7ab4033806600ec6a78d4b07c6014c6a683931ca200ec6a780b3253100ce01d80331a9e15e406080531a9a1d5c2434091807600cc6a7857900a6353402d80b718f900ee072875f006e33e4019803b1a9213142bb805b0122035428840e580763524019873f03e102ce26e8032807700ec63e80b31a2201a40b980b9009a014c6a6803308d2058c032805b000615dc0d6832708d502ce63e803719f2014c6a68f470065024626e8d4a807700dc67c815305e500ce0298d4d0066119c6a54033822200cc6aa803b1a8e05846a880531a9a019401b8cf9000631f401680b901ca09ac0bd90d0806700ec6a3816100a63534032803719f2016c30682730122335c01980b302a604440728d4b00a20e4c7298f5f05fe1bc407c8d4481cb013408740918122352407281c101cd043e713921681cb02446a4803b1a8e09cc6a5805101ca039e07a8d4e81cb014c6a68065000603042bd92e90eb204d47ab40d587ba352a048c0531a9a019401d8d4702c209cc63e8085809a0fd405c8e2700e500ee6a8817f00a6353401b8cf9000605f404284751f86350c0488d49007613141c88c7d027a01341fa80b900e61aec35e873b075610ec66b80671b82355418f815f1a22038457a8f12812331f4048803719f2021407a8cd702a60532042c03719f2016c6a7857b18fa00b47614075806e33e40a98074810714ec2b34053810a35440878cd7081e31f4029812f0176353c6a284450106352c1f584dd006e33e402d80f5117e352426281911ec1021601b8cf9021e335c02d8085086611142248d4f1a9231f412386bb0e76265c6a54085821e335c0018085006e33e40a18d49007611e40738d1101aa01840878cd7000608dc0a88019008210a48e68c7d1a7214542f5804d07ea32a468a876f04be089c6a181b504421c3c072801082a3043c66b80030101050e087814319ad048e00a82bd1f0201fa073c10f19ae01b400181231a9e05446a884790a5a05dc056904b04be35241f790df002a008c073808100fe32347b68433046e370413c8d551a8a119493b4151881e048c6a7812f98fa02f40294123821e335c207800317ba11140918d51025e149c85f8c7d00a602ec05c8d451a2a0dec129858121e904be087926319ad048e2969262821f07b46a8810f24d23442087c10f1a2a00dc67c815300ea03540af81710dba32ac0978d490de615ac3709286821f01b401b8cf900b631f40588d4b07d63e6c0878d1102a2) (ReplayFast.packedGroup 6 0xabc7cb8f8b01ba0b9404d921f1baa052c272864506610456809801b00ce045447f8f8a822b06a408a80e3069e040a08ac0f50d39038e1c681a3106d037662a8f8a8037019c3288efb00d204541dd80dd265e008400d80e30f2a41d206ec24f00ce03740d1834c81bb037465782b081bb0e04809824f00d2019c15781151df612b426080dd0ae60f6426c84a71b9e1894287875f0e7e36942178d7b24da35ca06ed013011201a408a83bb020e036c06e8f808703019c15881a3049e0d3677d8a608563093c0348efb14c2461c581424f80d2019c256866d23ce1a3c6db411581123e2c0348115029b01146f041159e561a3c8f38efb18c101a68cc811500d201b44574115822a3e7477d84ad049e0534515424f822a43fc77d8f8b23ea093c7958405089e3fc49054115895a3ac477d83b323320ac429e814d022a449439588ae829b167c0a642b1a3320ecc2568eb11df63e1c07d81ed05622804013806b073d0ac68cc83b31df60cf4328822b248617fc1cf8425152a19c42dd414d84560e7a088c027236e4c02033c3810017002c08d814d02220ad40338675095a19441a690311b8e0b3c8aa90ff056213642f481a9028a34946448d711af20f5c6b542b1869a046c32884ad0cea019c15a814d0016044416790ff2062371c8aa81a909b208341088145107634d463b8d2b1a660ac468b434d801607bc08d814d056a019c33a84ad0ca240c41678ca7067a12b426a868f0699002e0a681df056a002c00d83d480170f3c2a282b502364bec800800b20250d36181829d0699053608d814d0703019c8cc414d867a40340a682b5095a04441c08067023a4bec4be83d287df084c17c414d822217a40a684ad07023ba20a6c33d0702404c08880670ca20fc47c888bf02062c1c1f791e11436052c8ad838d02990fc615a80670cea19444e4903087df0ad403386750ca240c44e483f887af02e434243d5895a194408e885887030e0408880671f3a0f541e9854523c9044608d81111f0e12b41a983d5811229b2088c68f0a7a3884658811d1cb204421e9c8bf24950f3e0339074878301b4309439f8bf6450c2ff4067856a00de08d83cf073e404c818859d0b3e271433a833d095a19447c58ee91f0e1a3c08e8037201a22fc01383bb0352126c816838d0d9e05141e0403780923ef46e4806b00ce206c808820d04023fc41078036879f046c818859d067a0f3c08e83d2879f04741e743d3853a404488043cf873e19d419e84ad0ca240349728303053a442c03c804318f613521e0c4811a6d0e7e818811d03da12b402380451fde3184795868f21b50e7647c8cf2871b21ac41f438181120dfe08584cd15210d2620c833597021a6218ec6711971021e18e808682cf12b40b3922885fb013c96241c18c0e27820b3c4b9004600544db40878112021c4d590e3010e059c04489aa82cf022435286872036021c320864512b2163c31140878d4a3fec3438087066a0bf41bf81671b66179c0818a9d15a60e9c2c882a90caa07043048ac50c0e255c5418a7282cf0bf40b386a51b66179c081834909d213bc55385c918ad0dfe17e86a51b663fec70889d5139a179c1b6c4e902050bf617e86a50d0e190c7fd836d1b76040a1b6cfa31f3a159c37e8fef07b2126c1f8416785fa1a9434386431b663fec2f3810302ce3e8c7f78f9d09361bf42b383f082cf1a946d985e705fa0afc0438ffb021633fc081816714520e9c27b8a9c85fb0bf43528db30bce040c1a4c6a51ff62b4c27784e916060d2455742fd9c220db468e86a51ff60db470889d513da0cd42c883a11b66174434386550c82468c2f3837f0206073c17e85ab0ef21dfc2c985b713d218347b7437f86fe44ec228910a86ff0a7435283411b66179c8d18e111dca27ca1b6c2a9066a16441d080870d4a36cc2e886870caa19048d18ffb1c22182416287210e361df42d581cf0d620db41a0829d11b50db61b58d8d12ae2464255895a85cb0b9495c43358d4a3fec8d18db3066a179c585837915b10cd619a83498a82193c96d4335a3462ad435291a31ff62b6427688b7066a1a947fd8e110342284a19ac1a10d4a3fec70885890d2e2832043c3350d4a1a1c32280eb1f06468c4d7833523464c7c8d18335156a0cd48d180eb0d4a1a1c3228f83135e0cd48d18087124603b445b4087866a468c49180eb0d4a1a1c32184d3066a468c5978ffb1f2e1c142b38ee90c822a243018b2913f249144b5808722e50cd63528ffb069236ec51f83350d0e03ac3218a9d165e3ba424d907e86931a946d985e7066a03ac343864306920db4774837b954e0de6277810286db0cd41b680eb1c221a947fd86870c860cd46d985e706920de426992b911210de61b68f9702060f2c2b38d6f09ee224a1b6ca6b0c0e2aba1a4c6a50d0e19140758f830c862cbc1a44335866a130435286870c8a03ac7c18349a382451219ac6a50d0e19140758f83066a0d243528ffb13350cd619a834981e61a946d985e7020613ec48b43358d4a1a1c32280eb1f06139c4d2432d93f6040a194c78f02050c9e2ea8102863f415427a8311063e040c4409074863f0c7c2758ab70c020c7c27588e515590c7e4728adc8623366c044831f08060c440758327065a26c456e84f10cb60ca470d81cf054e22fc5808dc31f42216c4af432d8c022b4c27890ec8653))) (q (q (ReplayFast.packedGroup 6 0x2c0a241c2bb1bf911ae0d1867915ce13f4581446992a21824557443d8a0210f222ac71b22c5114604480bc889f190432290a9045a375c9228dac888f458455844438bca422a0e0c1c1138510fe49584eb12590c566818c6307fa3412159c2b305570b547358315244e0aaa18ac31500ce0b54735897105aa39ac7ed443d8a0e2a9a18ac2ab0cb20b547358b2d05aa39ac18a811b0b410c5690382d5088639ac21f843d0236111c8878314888f10f4223833d201a04742cc9168862b141418a88b4888f0b54735843d023a440477e881e88870b547358abc887f0b54735811b0bc110f6155865905aa39ac596843d05aa39ac2cb8abd0a0245a4532443d85aa39ac8d742fd8ca2371c0d8890709a500de01b82fc810b00dc0424435806e3a6a217c0371a3510ae01b8e8e885300dc79c4425806e3f9a20ec0370d55104e01b86d887f300dc3bb43d7806e39521eac0370dad004601b801087a700dc72543a3806e38a21cec47d0c3d0e0624d83bf09020e8c6b4437786ee189464b84770b16444a1b2cf711bf50d3630388ec866f02244c2430792b6182457843018c022be2166c00d17010b060b6924e855b324c16691f2854f100c89b427f91f20b5420c41fd84fe06460358f1e82b309dc6ca8c8682af11d445840758a06040a038c22d0a4a3e02032c10b03520e341ce40639eda08b41a28365196501864c488cf00e224c202fca051d590176783810a806f05640ab80370f3e10bc0c887cd02ae00dc3cf842f05561964410865b032220944018067100214046e887ec806f022402f805d104a055c03181cf00c201940c882ab056a200432d80371005019603181cf00be055c45f882508260d743e9406380c61c740ab81a30839018e02e871d02ae06441558d970fad018603280610ed23d8c02f805d104a104c1ae8157084a0f5c40681910fa5017e044805f0f961f540e8881880bf056402e871d02ae1ef48b182c3055a1efa02ec34d00ba0e0402f86090c0e1f0202fc7c70c161fca02ec38102ae0afc1fc871d104a017c031805d039e458c03a83bd076e1a844998435191e0b5466d821119b101d61fc871d00ba073c16480eb058618d41c08f9100e901761fc8545104a0e0438e805d077a46940fe842100eb1da4030806500e907f62a2871d077a46943b4806100ca0c1c01f8f9100eb10a4304851f0f8901761fc8dc300ba1c741fc8157054e15143b4877b104a17ac030806500be10ac3198635055201d41198d9903fa478c21a83a1076e0b542f7833700120b042d58cd1197a20142fa832b0a4233541808cce866f151402e882500ea08cc8f1806100ca0f4c2248cef0582343a0fec05d104a0a9c03a823301b2009a03ac2a90c6607f402e843500ea009c06d83d5066d10d621e815683fb0aa4319854502ae01740fe84350892478c03a843d83461f6221ac06500c634ec1608cfa83fb017c0318ccd0582002203ac15705aa209402e80210b36167c0fe85c703ce2084306807488570fe4412805d08563664122842f82ae068c40c442b87f21c7416280eb1dd10f4e02e88250466038401342a78c960a9c16280eb1fa225f48db438188261e9439a871d104a017411683810cee14a441285a5039e0b0c15391251f010e06412871d07f2055c3ce8d9d00ba0e0445f81cf23020b0c1538f811eda05241a292ff0c1a4b841e9438182ae0e040e788be87031c743b482c30c6a0e04214c06100ca147c40243f98ffe022403086eb00be0fe43ea4425917e055a209c4130fc110763ec91630fa1104e0ab8819016e20921fccf730f750f3e0338878869f042c32892d482af05640ab87ca82b3182440c4157883a20441fc8157100a0cf41fc882b09e60f3a0abc82b0d461eec327806100ca017c0ab834f0c0e0cf434c85410ff63d8c254876b0ece1bbc0c28f7302b21ee44dd87d4869f0d3c209415790560d3c0ab87db067a13ca0abc06100be10a43b586ef02ae05640c280eb067a20ac030805f09e610943db8f731c0a1f3a214c06100ca3d8c19e842590561a8c327869909e615043f7441d8f760d3c1fc882b00c2019402f841d101a1f8c7b3818b0dd21d9c6fb84a90956147440088030a8e364220ec06100ca10747b386e91bee3dec1fc8808883b0d3c3f044138c0e1f7a1fcc3d70fee181c40c43f1845a3e047b68527068a405c2fe43d78b4a20921eac06100c60bb468943d3903a181c3fc43cf8c0e1fc21cfc1ed0c090e0630387f6869f021c415434d81121f5218cc22d21e222bc72785fc85631944438426d80d601b405180a51889045606e89151e5e43fc00d833d2192449408a806b0142028c782411581ba370c08840dd84da019c08a80dc84db037400d806704da46248c5839914c21814253426d8036093e640810281c703f430388f713fe062c54040dd9f163e5c00d806701ba404c12780e300363e2c95c8f970296019c19e84ad05621392071c0a923c2412408c8ac701c605b415787c919e634846918cc51a1209b468f424f82f6093a158c6451f3d093e7cb901300ce396c6ea81ab00363e2c95c814b093a12b426884470a8e037419e824f0786012445f8a8d0c923e7a127c3990bf2129c12788e9137e27dc5338eb514a5093e2538319136a249c07e40dd81ba093c54f801b0d39093e0338115826e0aba06ec01b00ce0cf42569013022a) (ReplayFast.packedGroup 6 0x12ec60b42499e22028460e86930d2a1a3432786510ca60922125c0650159092617f822582160cd20eac64f0ca21b920bac0a9013e02ac31d884a814f193c89b40a180660284054809f015618ec327840b062e0c9472185f9063e492a050c0a10c7618e431f80a710a205d40ea830f1e5a2acc74f8ea1094d075605386930d1a36b40bd8da882eb029c42880a10d1a193c0ba8dad03321d7453041758c7e1a541878f2d065d029e0538dad02ea00cc31d863d06d6363449b86fc82eb029c328803303aa15bc0ba8224843307444d641d5814e36b412841758612306a053c117025600cc349863d014e08340ea8fe102fa05d4299803902fa0f645dd8b53189a2f4c74186c10f0a0864328822583462a920eac03303a908662d385de83ab18fc34a8a86814f026c05380330d26193c31e81d51fbe440c299895d03d5075601992b703a907ae31f8695247a306a0eac63f0d2a05cc19840a181420a6c34980a903aa368473741d586360a7431c822501520a8c14e829b00661a4c31e81d503d6390c75785310dfa306a0f5c0a9080e07ac010812883d7194c94b87f483ab02a401986930c7618e431e85ad0b9645c4100832508fa1e24298803916a6313461c8bd3188e12ec62040a186360a8c14d86950d1a3aac0cb8f1f070900e6327895c806700cc31c863f014200e499180a100660dbc08d84d90ca2194c2874039814207ec01c40a1814200cc1038209183a206c5a38c1507da040c26d811e814300e431d86390886040c05080a5015211e40f585ca814300cc31f8695014248fc75540a18c7600e42218103006602840ea831b09c2464425f41d58c7600e4221843103a907c634986950d1a04b471a8334823f1a4c34a868d0c9e1944329810b069100ce31f8695023e2c3c01c80330bca040c0f5c213097d031e2588b468067047c1878ba1007216b426c863b03d600cc15280c72116081c1008c19168e2d9c5e38c15006a0b9a019c63b0c7202ac01941eb861e2e8431d8639019e0c948dd82a4823f07ac08f817905320d6a0f5c1eb007218ec31c8213040e172a0f5c039023e0a640f88c11046e1a4c31d863f0d2a1a3413b835501fe09241258b6707de12a413c8b4703d6082410c93031cc2102a10cc64f0ca20e0415884330cc507ae5a38bc70b5a193c3288003043209bc0d981eb0bca1c041c086c708661e4213cc039023e1a5431f8355247e0a7c13c44a98c9e24fc50f43ef8c9e19445048347157d0a7e01c863b26061b5414f427989b219443298103074e304c44e8eef059909de31f827683e318fc0f882779eda129a0f8c64f13d5047e08f80390c7618e431f81f1014602ac13c827707de00ca0f8c1f10196046c0d244798c7618e42e741f18072046c44f86930d1a19440ea89df0b121634067849f078a3aba0eac64f056100e6032803882b318946e78c1e80cb18fc34a8279239d00e63278159042600e40ea847900ca17a408c81f10357032c0d541f180ca046432886530d2604f48b08a571dfe07c43278a6080cb193c328865300c911e63278159041e00e425485e908620a7c28944318d261a340b6856283ab193c0ac820f007212a410482130bd21a3421881d5117e1d740b6829f1b55075632785e909b2075408d842283ab19441ec85d103462f1c0018b47056600bc0d9879f0e3a003465f86b300b237fc0ea44318c7618e431f82790999108e32890ae8073056410984d90ca2194c287842302b20a8c14e829b0412084c10786930c7218f408c931100721394757847912ce22fa211c29d04a3193c7eb41598c9e135c21184d709b218ec0ac84d516aa00bc12892370996160c64b847b189230ec2188c428997135c0ac8c1d040e2fac3278b2b09be3142128c64f0c4a373c62841598c9e135c9888289028a13e40ac8207041a3b54989858304a204646d642518c9e2cac128865f0ca601544b784cb0b622f04281c1d11645132e5eb81d1099505663278b2b0c7e1a540ac80030b66305227cc64f09f2194408d8aa889f34c4432784f9028a140c288811f0a3a0a7e14f82990ac1147632781450d2a144c13a91848a271a4c3468dab03c1144626c864f0ca2194c157850f82160b32281c64f09f2051431f86952656046c42893131f820cbe3a1832e89f3136434986950d1a307427c800d026e1d3a27cc4d90d261a5434684e9001a1d3a274c6510ca6042a271c10b0e9d138634986950a71136e08c93131d55135e26b84e109c61944327865305661e7c11084db1569138e26b8b1a89c30b540d18b1a89af18ec26b923714864c442708fd905aa3654752865105aa18ec91b86930d1a18b47d680a9206e11aa270c63b09ae48dc52184e11eee31442718f4e89cf06cc7928f3489c7081c60e44e18c76135c31c863d0c4e139226fc5b51875135e32984030c4a314426b8a0304ea2f5426f84e103460b6c60e86070c0226c40e8820706062fac5aa8271210e1c04363879116ea092c97544e1963a183c59244dfa6322c6a26bc6510806189462884d70ab1136e50c892289af100c5fd85ed163a100c60e81a30a0a0c2445c44d597aa083460e44cda46e0be425344cb8c9e287c4f1803b164d131e5a08b4d0b6a2d5a25fcb4709733064258c3e7182912a634a900d1741018e15a8062893b0d1c334428f816a0904147431594ee37c418a44878346)) (q (ReplayFast.packedGroup 6 0xcc34a868d070e025c5d98bb5071e2ebc105817b010a2eaa04bc0bb00ae1b0438b86bb0d8e194484b819b098a025c503835f1845066e6108b6b052608dc85f4097801a02ec26c8651071e1314503835f182205ec1058bdf010b069c21482db01a604a2004cb7b170a2e1c5c18b79167209940b0835f026602147428467046e09045c48097001100de01986950d1a0e1c1ec805b180630145a28bad18022f141c780b900e6058435c873f1c762ffc1058bdb036642d4827803705b60f3476a800d026e2dfa01ec1d9169600f459f405f8d1a066c2bf8ead00be2dc46ba419b8afe1944327833e82eb194432780330d2a01bc12e833e825f193c09784010bd104be02d803316aa30345ea8c2b187602ec01780d71b623ab42bf83d906e6015c219844d0d762dd4363908881af2d540178033181a099434986950d1a19445de816101ae119c6218885072a11045ba934b05e21d3a06bcb550066303405d81e080b718ec31c864f00b604bc02480a50422080c2e580d7165605d423b88a7033507861f5842a8337016c10882030c9e18e431d85cb01ae2cac31281759d4a3d9206bc05b025e080c31c82110c7601242e580a5006619440b984030c4a30ec6218b55181a2fac62880d708ce02ec2da85590a021ab20b9c63b14fe17e20b6c6930d1a0a1c0be81e10739054e5c385b316f904be09784090422016a097c05b0422040c0af812f07e6040a097c05b0422040c0a98b4a814b19441ca8441078d016e02d80330d2a194c5a38c130092029410281bb183a4a5c60a83ed025e16b42d78fc5183e11dc142929d0c520b540b68885217609620b6cb4700662ffc05d863b0c9e19443298c170bfe09345b3802b167613b445d82c1088d04be6098c1507da00cc5ff80bb0d261a5434686510ca604bc7a08395182e2e6c96183350e9244d4361812b203904be0198bff0176304c220812f200e305a052c05b18262d1c019821b0802040c1f58c14814318ec3278d950bf6373a02dc05b00661a4c34a868d0c9e19443298bff168e307c13380310142086c60e81bb07ee4a7c11b8907066a13145738aaf15762e4c0d140a1968e016c102800300662ffc05d8c1f0c7618e432788df182a0f6450a4099863e373a02dc03300b6086c31c863f0ca2194c5ff8b4700063054018826307c20e3c0818d630bca1ae435d873f1ec2306c77882f9013242ec5f786af01a605ec09484d9216e0b3204ccb4707c200c40198bff01761a4c31e8c1708ce1a1421584d902ba43047d885371b79016e23b863b0ca608140dd828500b6435c12680a10bfe026431440a1874210240fc405b850a06ec102803300b602841408bff168e30745b38bef047609847a640a180661a547bb825880b7016c0ff80998b5a30740198bff168e305460b8031111d016e1d0869308b2193c0fd8c1d16ce305c21d8dde8067016c0ba85d1006618ec31c864f02e5016e02d8207168d016e0508213182a0284109803302060f9c60c803302060f84050821300b602644a68325257e10cc052890d025f304c2268b66814b04ac0b68224814300cc08180a107d630ea050c03307fe040a02dc0330206194432982370142016c8be820f0335028611b80a1025e02920a9c3ff02a50766018802f179504be04c803302061a4c34a868d03aa084c4a68325025e3f720eac0c71d2e066e0af812d83360f7c1f68b4a818f2dd45b683ed166d0296052803302062d4461b83ed1892084c60c40a58066040c74380330206084c06340a1814208dc019812d02ea02940818e77186d02962e88033020602940cdcc2d07ee2d320bac12d187604b41098c14825b00cc08183eb025904be54b819b079104b6096812f16a904b601983e9020502960678275013200cc31d86390d2a1a3432883bf19da110411a85f902ea0c947ee8a9710c6066c1c2820719e902860198103014202941f6812c82e7172c0a2412d968608fc59f40a5814a08fc5fd821317dd02965ea8213178d02865e6823f17e5026601986510d260f143e180a50066194434983c5103602640818695201a127c107883480674c440194065989e2fa450a8c3880732a940ec403380ca028410782090bca04b410981d507b200cc12580330d2618f4117817b02e6045c299803903d508be01990c104920b6c5d78003168e2f1c05c84e7005e0254134827117de307c19290bb1de2306460b822f086e186a125c6930d1a1624509811703c1092631c863f05f24302106c6390c7e04e417c41d583aa04b409580a107b200cc31c863f0d2a084c2f28209041e2d1c0018bc7005e016435c8e3b041a3a84543420d819618ec7f08fc91e5a0b6c92290870c4a09c460f41d5825a06840cb863906ea0df405080330d2618fc31e82091d423ec416c85670072306a097c213168d04b632886530216028434986950d1a047c1098334823f194432991448143193c32886530142092408f812f025a042c13f8b7902662ce2096c6930d2a1a343288653177a2d5409684e2825f083432783d9006622ec1258bbd16aa075405c8e830ae61b0c3ac812f117e124c2458c488497193c45d82d51daa0a741c5411f8492193c0508c1d044a22ec16a811e844b2d1c5d786930d2a1a343288653025a0892124c63b0c72032c7888c1d02da092c12485ad182a172c8b8820108ee11ec5e38b471832) (q (ReplayFast.packedGroup 6 0x2d601982151cf22e1c5bd8b8516fa4b8c5c740378012016c34a868d084600dc85c811b016a487c2538365094102d634a868d195a218a04bc05b001200442d680b10932025c0be8fc30c7617ec01986952639025e008849900be002401986930c7618e4346864f0c7a13942c4902b0bf6025c18f80bb1b9e303a058c5ad1da1017e008805f01072d3431d86390c7e193c31e847308ee11d42468491169e17e45a984e5173a0c4426e841080bf00445aa840100b600241ec85e51da22d5c03280fc8023002402d864f020602c42f485ad00be41ec59f8033168a040c34986950c9e19441df844d08660f1412e8b3700220904844848f092e079436493290e0602b447e82831681017e02d81030106017a058cb5501062f52057cb5500cb082c5a340518066301447e8be28013002402d805100ca17945ea406580a2002403285e516a90196028800900ca179461d4065805e002402883d90b5a00cc31d8639015e10046068c2b0b9645c405d826501ae0a1402b8065019a1ae4626873f0ede4b0c62140af801233ac028406582d20192047c13b19c901661ec80330ca6015c90b805901462eb4095813119ca2dfa042c1b3209d014602d810300be040c02d80330ca2020c5a28b49169a099402883dd16960efc220844d08662d3c59b8467006a02d412086ff02c205a459e8db116a5020e08180330d2a193c32883f507d630b460283bf089a10cc12e8b6d0482243409581e480bf2cfc1f58bcc8023040c328843d11c50026004805b006e004402f8c4d185605a45aa8bd5005e00cc60682650176019461d407381062fea032c3eb0109017e346863900b600cc349864f0c7a17a41ec84930b0a13942c4803d00ca017c0398bd3181630e4132808f02ba05946d08ba31f6248d40fb820c811f00cc60580bb00ae1af4215896308de310462790bb0c4a020c5fc4073806605a40398c03185a02ec132846d09ba10d202fc0331802017c05d8f50810b11b4215407382d20134019807300ae1ae439f8f61180a2f3413281751fd230f461a90bb0c4a2fcc041c5eb00a501ce01980bb0146301453c84dd001a2dfa032c033168a2d2c5a48b4d16a6099426e805108da3d840b4800d1ca20f5c59c80b514f22cda008c6390012016c32786510c7a004424d837307b2325c0ca840109ca01945a58b4916a62d5c01c869b15420ea2032c05b0936100401e8373192e0f640328f7f0146015c35c873f00be021413980e302ea082c60d406582e641d2008c05b00661a54327801104ba0954064844d1efe05cc0af86390012189402d80330c7a0f64246819509ca01cc0328097017602c46074065a4de36541058117011d0046219868d0c72002402d80330d2618fc34a863d010603fc1988899015e0f6424a8195080200f42728065168a0044427807280cb18f431c84e50066193c3288065180630146058c0f08de13743a884a480cb02ec02b86b90d761cfc363805f010a09940ba8bd3017642245b980651efe05cc3ba419580662d546068bd51856313462880bb005e09940bac16908e210aa057c00900b600cc32784a30bd202bc0648b55181a2f546158c4d16ea3144026802f04ca05a412090f282bf040c2f4815e82af17cc844412f966e014c5b140fd96962d3459f92611681038e05180570d721af439f805f01c630e45f184710849038e026846f142a0fe40b48be8816300cc6018c05178a49845ed40a3806602ec0588b64813300cc10b409787b2189402d86390c9e18f4200803d09ca015c35c873f0132021661e8c33189e0e3c74540838866002402d80330c9e117424681030bd207545aa8c0d17aa30ac626802b016a0904026826502d21bfa039c6250c9e02645ab405f9842308c7b08c28806f00cc31d806b0146233417d40098c7e1a5491f847500b600cc097803d001230c45aa8c0d17aa02ec01b80cd1b623ab42bf84a107b210cc02b86bb0d8e1cec8448b751efe310c1c883ab00661a4c34a868d0ca613143a78ce51aea04ec1c14037806600245aa805b17aa04bc6188bbd00e61b0438b821700663034615835f04ca18fc34a90bd051e2fec5ba827d0192055c198400980b604bc01e864f0bd20f6402f80370012124c00880bb00ae1ae435d86bf0d821af439b86c70dee1c5c07180bb086600cc34a868d070e11d4844808304ca02145d98bb516ba11145db868518be258c26c85151981020e23a86930c7a30846118b69088a309434284d90105021609980bb0c9e1944329816106be0a4c0ca8a0709fa03f40e889768023193c01985e9092610cc1ec805b007a2d2c59e8b49169a02fc7b4826502c205d4028838f166e11145a7846712c60e8c39e86090759002602d803d0c9e17a41ec803700660214004809716962cf45a48b4d167e3da4028838f168e082c5a081b303361c543818011216a034c16d81371e25066e1328293051e08dc7cc8b36812f193c2f483d90176015c3608717012e038e5e4879b1751025e32785e907b200cc34a868d070e025c5d7820b01c62eaa04bc64f0bd20f6405d80570d7e1bdc04b8c1104162f7c071c1a705b604dc76a4097826602ec327865102c20d7c0ca8a070ae613f4071408580661a543468387007a194404b808516962cf42628f69140d025e01986950d1a0e1c3288bcb17922ea4262835f140d021605d800d09b2) (ReplayFast.packedGroup 6 0x1c004864f0ca6003c01e8c4900aa0044028850300660024003864f001e00f4624805304061a54328865300c209546ca830902a2022a029c009001e306201ec20b1831003e003805b00be00f400782370416193c02980111fad014e0198c0d17aa08e45fd403d80be001c007805f0416016c0198009000e1a5412a8061106a017c1058033000e1a5402d825500c2014c01e40618c9e00444b74053806618ec6068bd500a6314414280d080bf016c0198009007a1d94003821d0c9e17a41ec85d100662ffc5e3805f04863cd43618759005e00cc5ff929f012a099c13284851b3e421202fc64f0bd22f1c0198bff07b23cd43618759005e193c32982211646074494f80950c0e121202dc0070012016c1018205183a00440fb81bb00c218ec02f822d148501863278b230d261944329929721ae304c22d89e680bf193c0ac405b8376001c31f86951c0100f601e8203168d00f6003806516aa004432780331646194c34a821d167e485412a800f85de3652003c007015e002403580330012003c01e80070b5a1a546248c3b106a017c60e820300b5014e017826704864a7a007c033001201843b281f5007a001c2d6865300d6312461d9171106a017c23092971ea62f540178d630d721aec39f86fb2586310c442800f17f6088c02980738c02074a035c5e5041612e40814061800e02ba02fc835080e040a02dc25d17aa22140178d6318863a9c749403d800e00240198c0d18122d1460283e70bca040a007c5f50ee9001e00785ad001207ec01e83d900be080c02d80330eca16b43c087870e7e1b0c02b8f35000e01443c98bcc80bf16b40078009007a0f640fd8c1900be1e043c3873f0d86305483980070f25017e1ec85ad00b501661ec80330eca193c02c805b8bba068c2ed40598f061e1c38a86c3052a40741ae812b055d01465e88203183100f608183ed07fa30da007c00916a2003c08183e5169900de44292c3169d003e2e8840b001300242e88037001e1022008c63b05aa100c1c4922c801f003c00485d10dea00da007c0591d66014401e805b001200dc00780110146017c0358bcd16be00ac030406b814600cc34a825d0ca23aec75980110c9e194c017806116da090477788bf05a62e1a030c3d90ba200cc327888f167616b47e281ff09da2aac0c9405f80b6002400780110ba200cc6028bc5005e3d542d68adf03fd0166028803d00b6002401b800f00220f6440d85d10066193c32884330926123422683170146057402c8c05178a00bc59d84d923b101660518059179a2d7c233802b0856223c59d826704ca16b426e8bd717923bc45e94059805e358c35c86bb0e6e1b1c8448b6d111e119c1c985ad0b5e105492c8b7680a300f401b83d900b600cc0288433088211345e78c0702ae2dba028c009006e174437a86511d76016c01986950c9e194c12e8eef117e014430e8059178a2d945bf890300c2086416940598bd6016c45f80330d2a0974007803707b200242e886390c9e1944329805916be03940978aab20b6365202cc05b117e193c328865300b219cc5bd40598c9e2c7a028c0330d2a097432786510ca62f3c6038b6f17120904169403d80b600f45a7888508820142008c5d10c7618e414285c5002100f600480370ba21bd401e805b00a32cfc0198b45166e090434a825d0ca23aec32786531dde22fc1698b38807b00dc5a6839308ce020c02d8b3f00662d1400783d9001210cc2268b3721121b243628e510e6e3ecc961841516ae16b42f58f8c806f00242e8805b020600dc095805108660fcc02c844d018e00f483c405987fe2d2a028c0090ba2040c32883bf13f500de02d8033001217443278217028a07ec08186510ca604b46518419006d00f601983ed121a30141208bcc806f2e1c1f68b388023193c019863b0d2a09f40fb82550bf6100c4b780a1181e2f5c11c8bfc801f00242e8805b01310026004863b08e6004423b85f9091a41d2004c05f00220f64004805b006e01cc200803d001e0144052805900661cfc71d808500d602ec6b188fd0d8216f45ec4085978238fc5e1405187b200cc05386b90e7e38ec0288bc5179a2f0404b80bb142a0a1c5eb405187b200cc028806b980a2f6c601838f010901461ec88fd00a22f841c792c321863d841e88be509b22fa4237806d02da2fb2007c05b0022002402f803700e6100401e83d9001e01ac10580a5014e1ae439f8baf017204cc60a8c131e92430c7b0846f09b2306c0b68c1e814f00cc90b8d6317590296066902a801f003c02cc6b907b2358c02c400f850610041ec873f012e003c5f88bf321863d841c792c309b22fe41e88bf502fa11bc0368da1073a2ff204bc3d9179a2f2c1c792c321863d841e88bcf09b22f4c237806d1d5a05b45eb400f8e7e1c2c02683d9006606d40078c0518060e3c861841d09b2034c17a92f880e70f640198c0d17aa102461d80bb005e015c35c86bb0e7e38ec36392c311fa310c5f5861d00e60a0c5ea8033181a064406680c9177a2dd41958ebd029e2e9201bc05f00220f6402d80330d261a543468037181a2f542048c3b017600bc04b84d9001a2cec3a78c43008e029204bc03700b616b4004803305d6085c65d802125f100de3278651012e476404b805b0012004420085ad016218ec31c863d09b213940068037016a47bc05381c30bf5))))) (q (q (q (ReplayFast.packedGroup 6 0x3c12006c59f004208cc15d84830b86452a004c1a31439001e16d81a3143a0b6c0d18b2505b6129c2f5865d068e0024003867b1b3e1eb4736879d0f4a11c40b187230e6a0d8413380bf001d001e044800724321ccc39383470019003e0078618800f00442e882db034602240048347094e17ac32e8679102e2c6c11089650b2e0aa4145828d000e079c015860d147a2b4c27a855f20a61152015c0890cf20884121899480230a24044800905b6129c0d18679163609ec110400f8e5a104c02782de801316b41a3865d0cf20224004803b24321ccc3d087271cd616c44bd8054801302241a382db0346197433c8817123e0884004867b0f3a1c8c006400985520d1c32e800f0b62185c30a897b196a1c940c481810e3a0022007c3471fc61ecc3938089001b19e412982208013459c1e9400783ba32d417084710c32058c3b883d4800b0f8c0814001806600240008765009a0044081800f000e193c3298221001a001410a821b039e17442f28c1900062ebc131842f005604ac740802f0d72420471d80348057194c3278033105230640268263175e10bc60d8221005601441af8c1102fa07c445d84c310b900ae32786511446281c2828868800b00343278653044200cc00480010eca004400780070d2a1a340158263006e0d741818387052a08c41a2871505521af43818f3500ae001401688e1058e199c38d872305c500de0078009000e0044000800d0056098c32786530442194401b8ed505b6069c01e805300a2288c5038869055603c488a40538d2a1a343288653175208445de82d5120a2de489a82ad046e01747a68f4117650146131804d0ca210bc1af80510e5e464c55e40518c9e1a4c34688bb031a163458a403d8c9e2ee45e8821118920bb416a8c2706be288a01bc00f0012001c0088001001a00ac13180330eca013409583091d021ae436086bd0e2e0a443f4805117721e6c029803d006d014e5dc823704c6105c0b18c3f07ae11c4625824317a20a0411e8bf680a3003c004800700220004006802b04c600cc3b2812b1d021b0438b82910d861d64028805308c6429a029c30900661d94131812b1d021b0438b82910fd200cc3b2826302563a04360871705220a5463c8fda806f00cc3b2826302563a043608717006e0a42028c033001200043b2800f000e0044006802b04c604ac74086c10e2e0a44184804d085e1e6c3f48033001200043b2800f000e0044006802b04c604ac74086c10e2e0a4401b803d8c9e194c1108033001200043b2800f000e0044006802b04c604ac74086c10e2e0a4414a8309020600f40e781d1042e453c592403d8c9e194c11091eb09862c942e98058805f193c329822104c63a04360871705220a54002802f1c6647ac7ed402b80661d945f38bab00a2014c018802b007a2f845b0812b110a3a045f286c30af6117c78b405380ae1b0436187170eb21e6c3d18bdf17d2014c1848edf17da099c232918f21c2060c215405385da3b52028cbab020600cc31d86950d1a0d7418d8387262200f402b86c10d861c5c3ac829521c21e8c04a8bed17d212246e08ef10ae6110c7c7400d8066002400087650022003c003800d00a20d74181831b06e2014c11b805b17be099414a87150d7a015c01ec02d0079016e3298263052a1c5435e8f3500ae00b42748b7b16b23b2a029c0330eca1a4c34a868d052e1c5435e8f3500ae00b401e906909d22dec10881530e9d00f6328865300790146006817f0066002400087650022040c007800700a2085c2e885e500a6016c02b9081253e1b0c5f3809504ce09843ac848517da2f6485d843717c9016e329802d005600bc5bd808f16bd014e019876500a600dc131864f0ca6088432882b30c121e7c3d28aaf143a2c9438e8735037240840d391d11c65014e1218bc080a3003410880090022102c081403d82162df201bc64f0c2100363278653044200cc00480010eca0044081800f000e085410d81cf0ba217940018263001a04ac74086b90d8238ec38b8291006b184426181e9056638640dc400d8c9e194c11086930d2a1a3432884e9066a00b48408609111100060008011020600242024001801e00340248035166e00dc0038b4104c600245a880c30022194414887190eb200f40eb8001086610e475d927f169d000634a8033006a00440048b51001e030c0068b37009200dc0038b4104c60a4438986c70e321d6401e825924ee01dc7ff845f00022d5c5a785ad217500f632786530ca24a6c4a8896f086613f42454037846e08ec4998b42806b003439c803500122d444428b4f001e001c5a082630186004414887151ca22d342d992c2806b221400680490ca608dc35083af0c9e0a9c5aa400d8c9e194401a800d09b22112006c6510ca6003459c80d9021900d60038011020600cc10b8037098e2d045a682150bca2cfc0078263007a221485d8a99166e2d0c01a80510e261ad2028c1b31c9a1bec03981b6807b0c24004803d001a04dc59c403d8d261a3431e84d909ba2d4c09c8fb102f611f42c68972806f00440038b4d16822cfc0d9800f11c2274c3848b370e9200da008c00900222d441f18b4c802300241fd83eb186d003e00786510ca6042c019813717fd003e0198b7f0c9e1944329800f0ce600cc5ff83090346193c328865304422abc079891e801f00cc08f8b7e800f) (ReplayFast.packedGroup 6 0x2fc3fe80948077031c0818451057e068c16a80110cf202b402b80670a8a2e9c19e82b50b4a08b44c5803b215202144a0918518d60d1404682890d52012c56485e90cca0c5435b915c8097012c49d8fd10186044c01340c38a8a2e5c8008647165d015e02b801104da02b4063810303460b5433c833d056a16941168f81007631ac0a5841b011a0c2444e85fd0bd211dc1ed4057802209b405680c7034642bc2a180c3056a113c02b803a8187004485780ad04da123c01d40ad802201540d180ad079e42ba056c01106820a7412a82272216068c03d83030cf209b41ae85eb018e0b547a180ad08ba106c04685e91a8235e46ad81a305aa19e406385e90866004411b85a91ad603d46bf8d7101860e4c14b874d0829031e0d180c700220ad47c085a52249031e300802308a2068c155879f0eb61c74059c9251bda2ada053c545232d01ce14c822704aa19dc88040118c02182400880b712d900f6298802a806f42cc0154011807a01cc01e801119ba181c0d182ab0f4a1cd43cf86eb0c1224d4461884906c60d9c1328089134a03b401b85cc812b154413383d280af106c04a401183460ad401e80110cea015c8098f2f21fe0474083806516b60cec6c64057807a2b6a008c0890c12015c0d182ab0f3e1c7401e8623014e22fc0e782c90c0e210c0768010814f008c42340578c12022462b81a305561e7c4628a19087d00f602b8c57034647fc01e88bf00d309b412287aa807b18240348089039e068c155879f05aa029c01e80b2814f251c011887a80d302240d181cf05561e7c02b86091256230405385cc80af068c155879f0eb61c742288ded1cbd002608d80090342068c02b40098012014c03480bb80460daa004c0bb0012068c0ce819701121ea40d189d9134a2a9c489880f01e641dc2e88403109a11aa05dc1a306ba001c35940458d52011205cc9c1045a17f415085a2816b12ac8228e690f6204fc3b488dd115d02c60c280ed026902be557806715a602bc08180b109de2c0a058c067067a41d4279831f164502be0119074814f24bc0798950814b2364202810281470efc024889d1509000600081b081430004167409980020e9204bc0011bb50256000851a812700041b44091800216fa047c0011de5022e00090b0810b00047ba40838002374a03fc001038d01de00081c880d700047dc406580020e5a030c0011b8d01160008698807f0004326402380460edc018c5e70811008e7d083b7006218ac0118fa31b860cf40d7887f096601146d340319f423bec2b38031076e151492380610bae00fc032862b037e21fc7eb4065855e0e340d48d22807f022401f4045820a1514923886f001a21fc03f403f8a8a0ce403083b700ca18ac06f8045007e442c7eb40658a8a0edc9238fa10c5606fc0a1887f23550186000854500623bec0d180612066001c4ec84f113a1018677d831f0d2200c40d18545076e491c77d800d037e10b2018c3b70a8a491c01880651f3a18ac07d84cf1b8601843d5913f0c86191c32581f31c4a10147509101091a07f40e6406581120edc2a28065002a037a032c0890c5615141db8031020e00fc669914908b100c62a283b7248e019424a848d00d605dc018806509262bdc039c50b071501961db84048063019404483b700d6222c04890671df60194035887900e618ac1c681a90bae00c2039c62b00ca01ac77d90ea806302241db854509820f6463a8031007e037a018cd29006210cc6658f93012634c2035c545076e491c184862b23ea04043d584cf00c207cc49d88951c4a114c669841b1d9e07f42fd4065a0ce44da030c3b711a9017e24d88d90205017629f802a80a7068c0298057800e2782029c10300a610f402b805b8a86000496d40538002015c029854525b5014e029810300b3141c57b405786d6014e0d180531606141c08140558d4e00ca029ccaf0346471408140519ae213746c0404f85520d1c38f404d8a12040a01ac2a9093900be1a3871b0e3a367439890dd15de0d8a015c307005600bc01a86a315f500d601780330e8d00b61d38102805700ac01682ab006a24443cf8af114322a8a01ac089005e01340d182ab05aa1e7c01a88bf039e261401ec71d0ef6173416180eb0c660ee45254035807a00d440587aa806b00d4452403d806a229402681a3056e007401e8306809b0c1c01680351146201c3a387ab056e00f63d58021002e370c42d82290222375c31582d6806b00bc044812b007a040c01a804d009e222c45f81cf005a243c4cf916f0555013e01a85051545013601a803d02060224095802f009a013c44585051319013e19b804d807a040c044812b005e0134027888b0699013e01a804d0a0a23ea026c035034600f4155879f0e3a040c044812b005e141407682c9039e22fc4458aa2807b143401ac03515f500ee854833d045a1f4c8a68dac806f391c0ad4035922200f4017802b24422bf48cd89d6805f2bb404489a115fa2bc401d803d006e0aa44888035005e062c1a3871f0c122be43a381cf0fa6256a01ec02f142100ee3008af0806f275c01ac307056a2bc48928f81060100ce0008e3c805f10340438afb005b068c578402b81122682011c0d50c55004615c88f0801f22fc0e782ab0f3a36743cf87690e3a003c45589451286146431a84ab1305003e19e898b045a32dc1ac83570046)) (q (ReplayFast.packedGroup 6 0x72c12a8fc1115102ee0758c8481330164256866d20161a3c795807f010e040407d833d01321cac18c907480ff0404256801b011219b402c900b06423fac34782fd1e5602ec03f83c323160e6410a83890bf2363203fc0bb095a0224336900b05fa1a3c6e2832101f6006c800806d00fe085205dd00b0cda3fac256808701f604045d0897506d601b40e5839a8037006c05d40678cda059c02cc08900ce1a3c86d805881170194561405980ce151402c40679f0e3cac08d837e80b3019c02c405b8b12277c06c403780b600dc034c08700aa023201bc08700b100d607980351d2200dc01a80691b7200dc03480351c3e1a3c26880f30cd6008c1d9881b269a29741a74037806e11d407985d100d200d4335915710361a0c8c8849b096e1a3c2b780d7076a3b04256808a806f174403480350cd6455c01b808710f900de01b8069006a19ac2e880c90ba201a48d68034819340a42e88069006a19ac8ab86ec806f01a46c880c9006e050407a80f701d234b428b8d0a81ef31a428b8c708193174403480350cd6455c24d919101e60324965802101b6087a07acc7501d234c2064c5d100d200d433591572322363c25b9239017d022e064808a81e7174403480350cd6455c1dd83bd093501a6003881b00d200240358441089a4b1a05fc0bf007900d601a80f1028900d601a80f7093615148c880f505b617440798e5c81f3487c34f84a281ef00d407a82db0ba2008c25e837301e603dc09340f5973203d44f040f7810e03cc19090c103563c8a07acb9901ea0c9c011835081eb2e644f240f39a7a06b433682f681cb01c405f84d0806b00d407285d101e21a8c3c685d125520b6c951868a81cb174401a80e5185e03c6011808c81cb008c1a881c0806b17440a28e2f028a174494a8035116e039456c4035828a021c2e892950112455c33786a3064e15045698b251356287401a89e081db32246b880eb87d6040a074c3ed0205039e1fd810281cb13dc08140e38796040a06fc4fb0205036628a857081af14542b6402b884200aa06ac1470055034e297802a81a3109c01540c9829200aa05fc53d005502de0e180be803f007c05b40c79dfa039a061cb21020502fe0f981c4817b0cf41aa406d8a8a03e2025cc590b1d009e204832c801b0cf4006806d00fa1124013804b01b6048a05bc02501ed02ce300800a800f001c59140b1800e22ea057c007071902b60038b2a812f001c40a4095800e1202046c00714c101ae0038fd680d3001c4c04059800e2522029c007105901160038ae28073001c4944029800e2c52008c0071669003e0038aba8017001c5984009a26e001e003801112ca002c00780071b1a0024035802919321144155879f0dd6004448f80b100d20e2a007c089017a002400580230206001c02c800f039e0024005806b05561e7c38e82c901d6404c2a28007007203b46c6838b04da091c3d581db022e08cc0068b1914b61a4481a810e801f073c004800b00d60aac3cf871d059203ac04480070046403c18288230cea0c7a005c36b000f0114004853d011a02542ce80290016014c004867901ba001c044800f02a902560158029001622fc0088053011a08b419e80090cf2037400381df11520d1492b82dd09e2444456b404580a60cf401486790089014e0468053001622fc0ef81d7001202242a0826d11062ba49928de701b63e02046c00b20e9014e19e800900a62ec415a81030052002c33c88bf01ba077c0eb8011011a0c7c44b8323264a231c9ab408d8012002c08185410a0e0b72005c009004601ac005808d001201ac04a81d7174e1eaa04ac009012a15140424095801201ac011800b0206004444b800900d6316c011800b0f5624ec18f408d8206004444b4071895e00aa014c071001232bc0388011001200a4029801b085a002403588bf03be075c029801b053a0ce418d831f241640444d38d9918ce2b42014c071001213040088029015d01c603880291b1901c6004806b06d50026004801126b50026038808d012a00a400485c909fa121a04ac0070022278408d80112629023604684a702360c7a046c01100e200242e48acb09fa43b2038c011155d013e027857723d5002600484688073004448f400986d619e419f80710a02040c01c80111136001c00489e101120c246488446801301c4275801100122b4a01cc4fd00e2023400886790072002408d813d13b20c6c003408d8a02040c27580710022226c00389e100224c9a038c505071501ae011805280af12d401540118c0e004201dc06b012d004601d80110c0227f405b8a8a8023004401d8a92802300ec83a835d068600ec02b86790022037411681a3056a262c7c083450e5e367c30692431ede17f4323808d00e200ac8888a7080e30ad45d38071230222fa046c5411351015e0d18607011a015c04a865700220aac3ce8d9d0f3e1da401d82b5131608b47c08345027e2b54397860d0a8e490c2fe840f1ec600ac1f88149117e14d40f18959143223d204ac03b12d1023601d907480af042401dc057007611440d182ab0f3e1d6c38e86010165015e00881a30076019c18f404b8a8a491c8f1403b818e040c0d182d505561e7c228803b039e20bc1d383a10b9a03ac3d28735002208dc19e82b5016e16941168f81131600ac635834501d2427c5038abd06c60d8456a872f0aa6) (ReplayFast.packedGroup 6 0x1a040c6a3000d01f633f800680f319f4003406f8cde001a036c66b000d01ae00c8a0e80d30064503406780320692032c01910d1018e00c8a2080bf1a24003405d8d0e001a02dc019142d016600c8a2480af1c44572401f803e240202ac321000d014e00f88d0809b007c419404b803206a2024c0751325011e00f88c8808b419c0034043a0d6001a020c00720d601ba01fd1a1000d00ee8db8229248100a6054809f015611d4014401f803e00ec01f8abd0032281c5538ee1139900fe557860912a2001c3518033021100ee0039221000e2a9c00f906706f100e60448014803f007c55740378112264a00fc089000e007c5538a9d21b20c2c00f8aa7007200dc4c94039800e1a8c303860914de00cc4aa40378032001c00f8aa7153a281c6e2888d23362732018c30b000d007e55e8089153a0064503818b003e273463c85470a9604248748057156d007e00c8a070316264c08490e90c122adc4a8801f006218c432f8ab505a2001c1b187310e3a0b147f59144806300640318a06802b00648a280148057179c00340299c86003a013d1b5093500660438006802b02240d486ed021633ca009c00d2542477c268400d800e1a3c00686830c8636cc0098c9a801b001c2f3800c8023178c003400d993600342a0854500bd003600685450a82126c34e400d8992004400640138022004c006c00700360c8400a85e700190056003854106420c2c2a2801b002a12f4093401588160ca2009cfa3099e134c7f780a5000e1a3c54f80131b66179c24d4013802624841098026802708440134011800e00441dd803080230d4c2a080170026005403680190022134a00cc3530a82005c009801500da126c00383530092010c490868f0652006410986868033001c33f869c8023011c02f400d800e151434783c325720494044866f01160ba43434009867a001c3518541010e00347d180a500e2368c4f78008801b022400386a30a82021c783826b01ca00246718ebf1c0e497406c4009800e1a8c95692bf00b5001e0358019006e001c008806b011a151401190010012008c2cb822d248a18140258677054246dc0068091014d004600380f1000e006c01b8313000e006c056831b028a17a46b880e30089003e03880be801701fc0388060800f0234003806b0072015400740078076001c035804500a61804005801100ba00fc015805d003202e430290f10c8e0e7401e4011802201040148019016a183405c40418a8600fe0418018807701ac02980070c02002c1d8822d00320a8414e920b21524404070812280730064035401f8a8e152c02b400f8052037c0074001985e178c08980490cde0004323864903da0282000c30d185e0814089801f00720124044866f126600043508a391236225201cc01f172e0c34089866f03ae440493f90ab15c20ddc22b401f856a30bc1028113009219bc01f8065011e3a848f48bbf02f21a448808dbe8033002400f89f100320ad47c080e103be00e200fc01f0012006415a8f8101c200e615a8f81045a0cf48c2914d04da3b141cf8a43018200ea00fc07d0119006600f8019243e0024116826d067a00e485487e7008219dc8db8171017a0a1c2fe86db089210140614039803e002471b87d30119007e00c8009241605e47e04019801208b487889c1248211ec00f822d24820aec15e89c121e211ec19e833304da00e402680d5003201f41e0401981020064947404d845a490415e89c121e211ec19e8333018e4b2c2c1802b0fcd00e61169241057a0cf419990f1013601e496580d1236d007e4f8920b0402160c0c78b9e801b107c006401b80ce006c00f84ad01ae15141a98dc3028a001c40d8601001646dc4e2401f8036019c01c80f300d2021405880b303de0134108801f03be016424d80952572327408381310191016600d80b303de01342a292f2809b019c034801b010a02c402c804d012d016601c80930092019c04280690036016424d8095078635fc18e85e8812702cc00d81ef010a00e40a68f8a803f01a407980b3003607bc042833d0072035c2a2801f2002423404991011bd2036c198408581e602bc01c80f303ae0a7419e90110f56035a034c0f300ce01a408a4039816600dc033801b00720264058403980ce006c01c809508fe15140798c5d067a001c48480851f0d02ce033806b015f019c06e833d022a2bfa042c0af14f500e601c8067000e006c25680d70a8a0214484835305ca110430080b30016123c13681ed14f617fc453867100ed021602c80bb00ce0abc06b8545010a019c003801b20263cbc0768de70bd2180407440858d52021403540b3921215147c38067000e006c8008a7b01e60cf4057c0af016502ee06b84ad1fde00e406b844d00ce442c03540afa01a08ac8fa825b089217fa01cc0390036035c2a28067000e18040058c5d14f601bc0578c9d01d6364a057c20b0b3501be05d8d6c807302240338059016202bc01b80f30442442c037803881e7019c03540af80ce022402c9133015d03a64e2800a81af019c04640c998ca341c0748d02807308c40148187007102be15781a9015e348204cc04d005101fe01082bb1bde06f463592ca80cf01fc12f832100fe3e1c34791e700cd01fe336805905ee371403f833d01f60404256801b011219b404380590132151400f90011e2a04640368ffb03ae))) (q (q (ReplayFast.packedGroup 5 0xefc0198956804b0db400f401180222752010c00d0102001c2c4808f1425006600380190102023c035836d00d2284c966401980b200fc03180050082464402d8019003601ac91c80e31395006600c805a803b037c55e401981be01a2004c0df1399001623f80430009001e00480b3001202c4003802b003100461b6805280130024003802b0022448400cc199011e02a4172824e8023001c015869c80130024047804a8013012c008808100ba1914004808102de49740b586970661002601f80070056002400880bd0032029c0ff80671eba032c10a80a301490026008803f000e00ac044800d0096029c04080ab017a497405a80d90002032c072800903fe261c10a4011800e00ac01f8089019a44842f8808100ba190c32286410022133c26884b7015e229c05380c306961702008c0cd0186001c0159121017a00440498861068e014c03a836d10ad005e6af800280230224085914519f9003e8c89239094611cc01e40078142021c0078095000d003e02f8645010a1a4405080bf150d002e1b6837a800300041198017003a00847628011013a290a000c001004a007400b803b1b19000604a800f000201bc018808d03e61a440058214804f008400e80171d8a08cc2fd400f8002027c67680a5001e01dc04a80b700de00c404680bd042a1a3c03f80611bde034c013407781360084348808d00ed003e012801d002e00ec04e8011001e363203bc129015a0482007c017003a0084762823314850006067800104261a72002c0e7000a320a000c32d0002027c04d8ced1dca006c006832900ee11042b7800f00f21a440508025002e00748db809b00424b2c0484079865a33b400d809b004202340944077892e0262036c5490a9e2c5a000c0cd004a01b400d80a5002e004419483c30196031403b8691010601e403e81f3115a000410a407d8196025403e8d950bb101f60128017115101de0668025013e01b400d80110652022406580c50136008400e808d00ee095c03e80ab033e03641a580e480fb027402580550896017203bc09b0036004406680cb013e36540de821500fa015403b807101b202ac025406d819a006667680a4802301b400891ca800f006493540018002001a063c01901f1030e00c8e4881830b2c00340b7803202da05fd293000d02f64a980068177271c00340b99346001a05ac01915d502ce00c8a688163006467140af80324b5a056d00b000d02ae4338006815339fc00340a78032327a050cc2f000d02669568006812f4a5400340958032487a049c01910bd024600c8f9e811f4364003408da05a001a045cffb000d021e3458006810b36cc00340838d02) (ReplayFast.packedGroup 4 0x2aba004c54d1579000e000802b00be190c042868f017202ec00280410046133c7f9803500a1000600280410112002404680bd0d1e464424d9001001a48e406080110006038c00583791ade1eac58b854f000201c40074003802a004400480bd011a1a3c002804109364004044800d0182464491c8a9d0f5600040f984a3000611dc014805720c9005626080df001a002405e8a9a8023002405e800d007e2b64005800d007e2b6400480bd011a1a3c00280410936400404480c1232248e43d58001094611dc014806d004e360c1bc82f2801b002405e801b0112046c00a4009807e004400680091616037c55a4009800a010400880c7000e0064004800d003a0d1c68c800b0936022400b8aa713262abc54e8577009e18240458d61039e2544348807b1b5d005e00c8009002200340028041018e00741a3800b093600fc06f8b0310262b34016808b15e618046ae869116222274676807303fe325c00b401d803a2c5a004c011001a00244ed400d800a010400891910036003472e4011803200fc044808100ba190c0088b2d135e27941548021001a13440178e12804300fc008808f15b20db455a4011810200fc047801901120084008802501c61ebc569899b15ca181c5398543005e496c4854025811e00840408025153a2b4c0168d650c12)) (q (ReplayFast.packedGroup 3 0x1427689d4801f003400480051399000e006800f00120014001400f812e003400289da801b0024006806909da13fc035809700b500366ff871b0e463e2400684ed09fe2c5c04b8ae4801b00246ff871b0e463e2455e400b809a002600d80050002004a003c85509da266a000c055000100160188000800713fc4e64001800202e40028003098200e2002c0030982001c044813d22c23bbc000802b0811000e000802b00be190c042868f008a02e405d80050082000c54e802309a212f477a4003800200ac02f8645010a1a4402280b901760014020808900062a9c004800b1b0211d4650400b80d22af44e68993261e) (q (ReplayFast.packedGroup 2 0x2c032885d117a4514003400d8012007a005c009001600040248854801700ac001c0010005001e6ff871b0e463e22001c003011221540058007117a01944598a190e4a00147c4885c800f20f4001c089001203bc0038009000602244d284ff008d001e0018097025600240448007006d000e0078003001a) (ReplayFast.packedGroup 0 0x224001802b001a01d400480050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29853 : (runProg 6 (evenMask 217) (s29853,get4 s29853 0) p29853).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 54] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h56 h64 h68 h75 h78 h84 h93 h99 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s29853 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4587 u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z997 84),Z5608,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1856,Z6498,Z1856,Z1856⟩,(R u62 (R u54 Z2777 54) 62)⟩,⟨⟨(R Z295 u78 78),(R (R Z4856 u56 56) u120 120),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1171 71),Z5736,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2041,(R (R Z6840 u28 28) u68 68),Z2041,Z2041⟩,Z3115⟩,⟨⟨Z481,(R (R (R Z5018 u56 56) u78 78) u120 120),Z481,Z481⟩,⟨Z1424,(R Z5839 u114 114),Z1424,Z1424⟩,⟨(R u44 Z2256 44),(R Z7135 u28 28),(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3500⟩,⟨⟨Z761,Z5361,Z761,Z761⟩,⟨Z1653,(R Z6130 u28 28),Z1653,Z1653⟩,⟨Z2495,(R Z7766 u28 28),Z2495,Z2495⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4699 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1046,(R (R Z5644 u56 56) u120 120),Z1046,Z1046⟩,⟨Z1905,Z6570,Z1905,Z1905⟩,Z2863⟩,⟨⟨(R u71 Z324 71),Z4876,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1222,(R Z5760 u127 127),Z1222,Z1222⟩,⟨(R Z2080 u120 120),Z6886,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R (R Z5045 u78 78) u114 114),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨(R u84 Z1440 84),(R (R Z5859 u114 114) u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2321 u61 61),(R Z7448 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3568⟩,⟨⟨Z803,(R (R Z5394 u56 56) u120 120),Z803,Z803⟩,⟨Z1712,Z6274,Z1712,Z1712⟩,(R Z2556 u114 114),Z3860⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4772,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1088,Z5678,Z1088,Z1088⟩,⟨Z1951,Z6662,Z1951,Z1951⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z343 7),(R Z4927 u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1296,(R Z5790 u114 114),Z1296,Z1296⟩,⟨Z2136,(R Z6925 u99 99),Z2136,Z2136⟩,Z3357⟩,⟨⟨(R Z620 u29 29),Z5258,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u126 Z1541 126),(R Z5978 u68 68),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2386 126),(R Z7529 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3644⟩,⟨⟨(R u65 Z847 65),(R Z5453 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1760,Z6350,Z1760,Z1760⟩,Z2652,Z4211⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4828,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5704 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1984 7),(R Z6733 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z4995 u78 78),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R Z1363 u28 28),(R Z5813 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u75 Z2228 75),(R Z6993 u28 28),(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3443⟩,⟨⟨(R u7 Z713 7),(R (R Z5295 u56 56) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6050,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2432,(R Z7738 u28 28),Z2432,Z2432⟩,Z3727⟩,⟨⟨(R u84 Z904 84),(R (R (R Z5496 u56 56) u114 114) u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1822,Z6418,Z1822,Z1822⟩,Z2700,(R (R Z4459 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4639 u56 56) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1003 84),Z5615,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R (R (R Z1868 u68 68) u99 99) u108 108),Z6514,(R (R (R Z1868 u68 68) u99 99) u108 108),(R (R (R Z1868 u68 68) u99 99) u108 108)⟩,(R u62 (R u54 Z2790 54) 62)⟩,⟨⟨(R u7 Z304 7),(R Z4862 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1182,(R (R Z5744 u56 56) u120 120),Z1182,Z1182⟩,⟨(R Z2055 u56 56),(R (R Z6846 u28 28) u68 68),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R Z3121 u108 108)⟩,⟨⟨(R Z488 u78 78),(R Z5025 u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u84 Z1428 84),Z5843,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u44 Z2260 44),(R Z7297 u28 28),(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3506⟩,⟨⟨Z772,Z5371,Z772,Z772⟩,⟨Z1657,Z6146,Z1657,Z1657⟩,⟨(R Z2503 u108 108),(R Z7800 u99 99),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3818⟩⟩,⟨⟨⟨Z35,(R Z4720 u127 127),Z35,Z35⟩,⟨(R u93 Z1054 93),Z5661,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1919,Z6590,Z1919,Z1919⟩,(R Z2874 u120 120)⟩,⟨⟨(R u71 Z331 71),(R Z4883 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1239 57),Z5772,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2089 57),Z6890,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u75 (R Z545 u67 67) 75),(R (R (R Z5054 u56 56) u78 78) u120 120),(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨(R u93 Z1485 93),(R (R Z5863 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2332,Z7465,Z2332,Z2332⟩,Z3606⟩,⟨⟨(R Z807 u78 78),(R Z5403 u114 114),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1729,Z6294,Z1729,Z1729⟩,(R u54 Z2579 54),Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4777,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1103,(R (R Z5684 u56 56) u120 120),Z1103,Z1103⟩,⟨Z1957,Z6682,Z1957,Z1957⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z364 71),(R Z4942 u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5796 u114 114),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2167,Z6941,Z2167,Z2167⟩,Z3375⟩,⟨⟨(R u93 Z644 93),Z5266,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R Z1577 u29 29),(R Z5994 u68 68),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2402,(R Z7589 u28 28),Z2402,Z2402⟩,Z3651⟩,⟨⟨(R u65 Z854 65),(R Z5467 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1764 u114 114),Z6366,(R Z1764 u114 114),(R Z1764 u114 114)⟩,(R Z2662 u99 99),(R Z4232 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4835 u56 56) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5711 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1992 7),(R Z6764 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u65 Z431 65),(R Z5000 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u75 Z1370 75),(R Z5817 u114 114),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R u44 Z2244 44),(R Z6999 u28 28),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3451⟩,⟨⟨(R u7 Z725 7),(R (R Z5302 u114 114) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1633,Z6066,Z1633,Z1633⟩,⟨Z2449,(R Z7743 u28 28),Z2449,Z2449⟩,Z3735⟩,⟨⟨(R Z938 u20 20),(R (R Z5503 u56 56) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u44 Z1826 44),Z6438,(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R (R Z2713 u114 114) u120 120),(R (R Z4503 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4663 u56 56) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1011 84),(R (R Z5629 u56 56) u120 120),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1879,(R Z6534 u28 28),Z1879,Z1879⟩,Z2839⟩,⟨⟨(R u7 Z314 7),(R Z4867 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5750 u56 56) u120 120),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2061,(R Z6860 u68 68),Z2061,Z2061⟩,(R u126 Z3203 126)⟩,⟨⟨(R Z492 u78 78),(R (R (R Z5033 u56 56) u78 78) u120 120),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1432,(R (R Z5847 u56 56) u120 120),Z1432,Z1432⟩,⟨(R u44 Z2264 44),(R Z7322 u28 28),(R u44 Z2264 44),(R u44 Z2264 44)⟩,Z3545⟩,⟨⟨Z780,(R Z5376 u114 114),Z780,Z780⟩,⟨(R u1 Z1666 1),Z6234,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),(R Z7824 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4739 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1064 93),Z5668,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1923,Z6622,Z1923,Z1923⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z335 7),(R Z4888 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1270 121),(R Z5777 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2117 121),(R Z6894 u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3321⟩,⟨⟨(R u44 Z561 44),Z5206,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R (R u93 Z1496 93) u125 125),(R (R Z5869 u56 56) u120 120),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R Z2342 u125 125),(R Z7471 u99 99),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3615⟩,⟨⟨Z811,(R (R Z5412 u56 56) u120 120),Z811,Z811⟩,⟨Z1739,Z6314,Z1739,Z1739⟩,Z2620,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4790,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1114,(R (R Z5690 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1968,Z6710,Z1968,Z1968⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R Z386 u68 68),(R Z4956 u78 78),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1336,(R Z5801 u127 127),Z1336,Z1336⟩,⟨(R Z2185 u108 108),Z6953,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3384⟩,⟨⟨Z657,(R (R Z5274 u56 56) u120 120),Z657,Z657⟩,⟨(R u93 Z1582 93),(R Z6010 u68 68),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2415,(R Z7594 u28 28),Z2415,Z2415⟩,Z3670⟩,⟨⟨Z882,(R Z5475 u114 114),Z882,Z882⟩,⟨Z1788,Z6382,Z1788,Z1788⟩,Z2666,(R Z4291 u114 114)⟩⟩,⟨⟨⟨Z267,Z4842,Z267,Z267⟩,⟨(R u7 Z1148 7),Z5718,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1997 7),(R Z6787 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3058 121)⟩,⟨⟨Z456,(R (R Z5006 u78 78) u114 114),Z456,Z456⟩,⟨(R u75 Z1377 75),(R (R (R Z5825 u56 56) u114 114) u120 120),(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨(R u44 Z2248 44),Z7063,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3469⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1638,Z6082,Z1638,Z1638⟩,⟨(R Z2453 u127 127),(R (R Z7752 u28 28) u99 99),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3756⟩,⟨⟨(R u84 Z944 84),Z5589,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1831,Z6462,Z1831,Z1831⟩,Z2757,Z4523⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4683 u56 56) u114 114) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 (R Z1020 u68 68) 84),Z5636,(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨Z1899,(R Z6550 u28 28),Z1899,Z1899⟩,(R Z2848 u56 56)⟩,⟨⟨(R u71 Z318 71),Z4872,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1209 84),(R Z5755 u114 114),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2074,(R (R Z6867 u68 68) u99 99),Z2074,Z2074⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨(R u75 Z526 75),(R Z5040 u78 78),(R u75 Z526 75),(R u75 Z526 75)⟩,⟨Z1436,(R Z5852 u127 127),Z1436,Z1436⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7444 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3551⟩,⟨⟨Z791,(R Z5384 u114 114),Z791,Z791⟩,⟨(R u65 Z1695 65),(R Z6254 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2547 121),Z3840⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4746 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1077,Z5672,Z1077,Z1077⟩,⟨Z1928,(R Z6642 u99 99),Z1928,Z1928⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z339 7),(R (R Z4898 u56 56) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1277 121),(R Z5785 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2125 121),Z6899,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3351⟩,⟨⟨(R u75 Z578 75),Z5248,(R u75 Z578 75),(R u75 Z578 75)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5958 u68 68),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R Z2347 u125 125),(R Z7491 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3632⟩,⟨⟨(R u1 Z825 1),(R Z5448 u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1751,Z6330,Z1751,Z1751⟩,Z2635,(R Z4027 u114 114)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4807 u114 114),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1126 u118 118),(R (R (R Z5695 u56 56) u114 114) u120 120),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1975 u118 118),(R Z6717 u68 68),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z4987 u78 78),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1340,(R (R Z5808 u56 56) u120 120),Z1340,Z1340⟩,⟨Z2189,(R Z6972 u28 28),Z2189,Z2189⟩,Z3390⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5286 u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u93 Z1591 93),Z6030,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2426,(R Z7650 u28 28),Z2426,Z2426⟩,Z3696⟩,⟨⟨(R u84 Z892 84),(R Z5488 u114 114),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1818,Z6402,Z1818,Z1818⟩,Z2680,(R Z4347 u114 114)⟩⟩,⟨⟨⟨Z285,Z4847,Z285,Z285⟩,⟨(R u71 Z1163 71),(R (R Z5729 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),(R Z6794 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3071⟩,⟨⟨Z469,(R Z5012 u78 78),Z469,Z469⟩,⟨Z1389,(R (R Z5832 u56 56) u120 120),Z1389,Z1389⟩,⟨(R u44 Z2252 44),(R Z7097 u28 28),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3475⟩,⟨⟨(R u75 (R u71 Z748 71) 75),Z5353,(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1642,Z6110,Z1642,Z1642⟩,⟨Z2463,(R Z7757 u28 28),Z2463,Z2463⟩,Z3775⟩,⟨⟨(R u84 Z950 84),(R Z5602 u114 114),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u44 Z1835 44),Z6482,(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R (R Z2766 u118 118) u125 125),(R Z4551 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4619 u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z998 84),(R Z5611 u114 114),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1865 u99 99) u108 108),Z6502,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,(R u62 (R u54 Z2780 54) 62)⟩,⟨⟨Z296,(R Z4858 u127 127),Z296,Z296⟩,⟨(R u71 Z1172 71),(R (R (R Z5740 u56 56) u114 114) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2052,(R (R (R Z6841 u28 28) u68 68) u99 99),Z2052,Z2052⟩,(R Z3118 u108 108)⟩,⟨⟨Z482,(R Z5019 u78 78),Z482,Z482⟩,⟨(R u84 Z1425 84),(R (R (R Z5840 u56 56) u114 114) u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u44 Z2257 44),(R Z7153 u99 99),(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3501⟩,⟨⟨Z768,Z5364,Z768,Z768⟩,⟨Z1654,Z6134,Z1654,Z1654⟩,⟨Z2500,(R Z7767 u28 28),Z2500,Z2500⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4700 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1049 u29 29),(R (R Z5650 u56 56) u120 120),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1909,(R Z6574 u99 99),Z1909,Z1909⟩,Z2864⟩,⟨⟨(R u71 Z325 71),(R Z4877 u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1225 84),(R (R Z5765 u56 56) u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2081 u120 120),Z6887,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u75 (R Z541 u67 67) 75),(R (R (R Z5048 u56 56) u78 78) u120 120),(R u75 (R Z541 u67 67) 75),(R u75 (R Z541 u67 67) 75)⟩,⟨Z1443,(R (R (R Z5860 u56 56) u114 114) u120 120),Z1443,Z1443⟩,⟨Z2323,(R Z7450 u28 28),Z2323,Z2323⟩,Z3572⟩,⟨⟨Z804,(R Z5397 u114 114),Z804,Z804⟩,⟨Z1723,Z6282,Z1723,Z1723⟩,(R u54 Z2561 54),Z3861⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4773,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u54 Z1089 54),(R Z5679 u127 127),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1952,Z6666,Z1952,Z1952⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z344 7),(R Z4930 u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5791,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2140 44),Z6927,(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3359⟩,⟨⟨Z621,Z5260,Z621,Z621⟩,⟨(R u126 Z1544 126),(R Z5982 u68 68),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2388 126),(R Z7568 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3645⟩,⟨⟨(R u65 Z849 65),(R Z5458 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1761 u114 114),Z6354,(R Z1761 u114 114),(R Z1761 u114 114)⟩,Z2657,Z4212⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4829,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5705 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1986 7),(R (R Z6741 u68 68) u99 99),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R (R Z4996 u78 78) u114 114),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R (R Z1364 u11 11) u28 28),(R (R Z5814 u56 56) u120 120),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨(R u75 Z2234 75),(R Z6995 u28 28),(R u75 Z2234 75),(R u75 Z2234 75)⟩,Z3445⟩,⟨⟨(R u7 Z714 7),Z5296,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6054,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2434,(R Z7740 u28 28),Z2434,Z2434⟩,Z3729⟩,⟨⟨Z907,(R Z5497 u114 114),Z907,Z907⟩,⟨(R u44 Z1823 44),(R Z6422 u99 99),(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u84 Z2701 84),(R Z4467 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4640 u56 56) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1005 84),(R Z5619 u114 114),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R (R Z1869 u68 68) u99 99) u108 108),Z6522,(R (R (R Z1869 u68 68) u99 99) u108 108),(R (R (R Z1869 u68 68) u99 99) u108 108)⟩,(R u62 (R u54 Z2792 54) 62)⟩,⟨⟨(R u7 Z306 7),Z4864,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1184,(R (R Z5747 u56 56) u120 120),Z1184,Z1184⟩,⟨(R Z2056 u56 56),(R (R Z6847 u28 28) u68 68),(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R Z3123 u108 108)⟩,⟨⟨(R Z489 u78 78),(R (R (R Z5026 u56 56) u78 78) u120 120),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R u84 Z1429 84),(R (R Z5844 u56 56) u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u44 Z2261 44),(R Z7300 u99 99),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3517⟩,⟨⟨Z774,Z5373,Z774,Z774⟩,⟨Z1658,Z6150,Z1658,Z1658⟩,⟨(R Z2505 u108 108),(R Z7801 u99 99),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4723 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1056,Z5663,Z1056,Z1056⟩,⟨Z1920,Z6594,Z1920,Z1920⟩,(R (R Z2875 u120 120) u127 127)⟩,⟨⟨(R u71 Z332 71),Z4885,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1244 57),(R Z5773 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2095 57),(R Z6891 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3317⟩,⟨⟨Z546,Z5198,Z546,Z546⟩,⟨(R u93 Z1487 93),(R (R Z5866 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2334,Z7466,Z2334,Z2334⟩,Z3612⟩,⟨⟨(R Z808 u78 78),(R (R (R Z5405 u56 56) u114 114) u120 120),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1734,Z6298,Z1734,Z1734⟩,(R Z2584 u58 58),Z3875⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4778 u114 114),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1105,(R Z5686 u127 127),Z1105,Z1105⟩,⟨Z1961,Z6686,Z1961,Z1961⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z368 71),(R (R Z4946 u78 78) u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1322,Z5797,Z1322,Z1322⟩,⟨Z2171,Z6943,Z2171,Z2171⟩,Z3376⟩,⟨⟨(R Z647 u78 78),(R Z5267 u127 127),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1579 u29 29),(R Z5998 u68 68),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2404,(R (R Z7590 u28 28) u99 99),Z2404,Z2404⟩,Z3661⟩,⟨⟨(R u65 Z856 65),Z5469,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1773,Z6370,Z1773,Z1773⟩,(R Z2663 u99 99),(R (R Z4243 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4836,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5714 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1993 7),(R (R Z6783 u28 28) u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3046 121)⟩,⟨⟨Z440,(R Z5003 u78 78),Z440,Z440⟩,⟨Z1372,Z5818,Z1372,Z1372⟩,⟨(R u44 Z2245 44),(R Z7058 u28 28),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3452⟩,⟨⟨(R u71 Z733 71),(R (R Z5304 u56 56) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1634,Z6070,Z1634,Z1634⟩,⟨(R Z2450 u127 127),(R Z7746 u28 28),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3741⟩,⟨⟨(R Z940 u20 20),(R (R Z5506 u56 56) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u44 Z1827 44),Z6442,(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2719,(R (R Z4504 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4664 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1014 84),(R Z5632 u114 114),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1893,(R Z6538 u28 28),Z1893,Z1893⟩,Z2840⟩,⟨⟨(R u7 Z315 7),Z4868,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1206 u56 56),(R (R (R Z5751 u56 56) u120 120) u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2067,(R Z6861 u68 68),Z2067,Z2067⟩,(R u126 Z3205 126)⟩,⟨⟨(R u75 Z522 75),(R (R Z5036 u78 78) u114 114),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨Z1433,Z5848,Z1433,Z1433⟩,⟨(R u44 Z2266 44),(R Z7333 u28 28),(R u44 Z2266 44),(R u44 Z2266 44)⟩,Z3546⟩,⟨⟨Z782,(R (R Z5379 u56 56) u120 120),Z782,Z782⟩,⟨(R u1 Z1672 1),Z6238,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),(R Z7825 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4741 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1067 93),(R (R Z5669 u56 56) u120 120),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1924,Z6626,Z1924,Z1924⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4891 u56 56) u114 114) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1271 121),(R (R Z5778 u114 114) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2119 121),Z6895,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3322⟩,⟨⟨(R u44 Z564 44),(R (R Z5219 u56 56) u120 120),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R (R Z5870 u56 56) u120 120) u127 127),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R Z2344 u125 125),(R Z7472 u99 99),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3616⟩,⟨⟨(R u1 Z814 1),(R (R Z5415 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1740,Z6318,Z1740,Z1740⟩,Z2623,Z3883⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4793 u114 114),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1116,Z5691,Z1116,Z1116⟩,⟨(R Z1971 u118 118),(R Z6713 u68 68),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z387,(R (R (R Z4963 u56 56) u78 78) u120 120),Z387,Z387⟩,⟨Z1337,(R (R (R Z5804 u56 56) u114 114) u120 120),Z1337,Z1337⟩,⟨(R Z2186 u108 108),Z6957,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3385⟩,⟨⟨Z663,Z5275,Z663,Z663⟩,⟨Z1584,(R Z6018 u68 68),Z1584,Z1584⟩,⟨Z2417,(R Z7595 u28 28),Z2417,Z2417⟩,Z3689⟩,⟨⟨(R Z887 u20 20),Z5477,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1789,Z6390,Z1789,Z1789⟩,Z2668,(R (R Z4301 u56 56) u120 120)⟩⟩,⟨⟨⟨Z268,Z4844,Z268,Z268⟩,⟨(R u7 Z1149 7),(R (R Z5722 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2007 71),(R Z6788 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3059 121)⟩,⟨⟨Z459,(R Z5008 u78 78),Z459,Z459⟩,⟨(R u75 Z1379 75),(R (R Z5827 u114 114) u127 127),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R u44 Z2249 44),(R Z7072 u28 28),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3470⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R (R Z5324 u56 56) u120 120),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1639,Z6090,Z1639,Z1639⟩,⟨Z2454,(R (R Z7753 u28 28) u99 99),Z2454,Z2454⟩,Z3757⟩,⟨⟨(R u84 Z945 84),Z5594,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u44 Z1832 44),(R Z6466 u99 99),(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2758,(R Z4531 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4684 u56 56) u114 114) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 (R Z1021 u68 68) 84),(R Z5639 u114 114),(R u84 (R Z1021 u68 68) 84),(R u84 (R Z1021 u68 68) 84)⟩,⟨Z1900,(R Z6558 u28 28),Z1900,Z1900⟩,(R Z2849 u56 56)⟩,⟨⟨(R u71 Z320 71),(R (R Z4873 u56 56) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1213 84),Z5757,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2077 u120 120),(R Z6875 u68 68),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3231⟩,⟨⟨(R u75 Z529 75),(R (R Z5042 u78 78) u114 114),(R u75 Z529 75),(R u75 Z529 75)⟩,⟨(R u84 Z1437 84),(R (R (R Z5854 u56 56) u114 114) u120 120),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7445 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3563⟩,⟨⟨Z794,(R (R Z5387 u56 56) u120 120),Z794,Z794⟩,⟨(R u65 Z1703 65),Z6262,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2548 121),Z3854⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4747 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1079,Z5673,Z1079,Z1079⟩,⟨Z1931,(R Z6646 u99 99),Z1931,Z1931⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z340 7),(R (R Z4901 u56 56) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5786 u56 56) u120 120),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u121 Z2126 121),Z6900,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3352⟩,⟨⟨Z584,Z5249,Z584,Z584⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5966 u68 68),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u126 Z2377 126),Z7506,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3633⟩,⟨⟨(R u65 Z840 65),Z5450,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1753,Z6338,Z1753,Z1753⟩,Z2643,(R (R (R Z4111 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4809,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1127 u118 118),(R Z5696 u114 114),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z1976 u118 118),(R Z6719 u68 68),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4988 u56 56) u78 78) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,(R Z5810 u127 127),Z1341,Z1341⟩,⟨(R u44 Z2191 44),Z6980,(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3413⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5289 u56 56) u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1604 u127 127),Z6038,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2427,(R Z7695 u28 28),Z2427,Z2427⟩,Z3708⟩,⟨⟨Z895,(R (R Z5491 u56 56) u120 120),Z895,Z895⟩,⟨Z1819,Z6406,Z1819,Z1819⟩,(R (R Z2689 u20 20) u56 56),Z4427⟩⟩,⟨⟨⟨Z289,(R Z4848 u127 127),Z289,Z289⟩,⟨(R u71 Z1165 71),(R Z5732 u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),(R Z6795 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z470,(R Z5013 u78 78),Z470,Z470⟩,⟨Z1421,(R (R Z5835 u56 56) u120 120),Z1421,Z1421⟩,⟨(R u44 Z2253 44),Z7112,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3489⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z5356,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1646,Z6114,Z1646,Z1646⟩,⟨(R u44 Z2472 44),(R Z7758 u28 28),(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3776⟩,⟨⟨(R u84 Z952 84),Z5604,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u44 Z1836 44),Z6486,(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R (R Z2767 u118 118) u125 125),(R Z4567 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4627 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1000 84),Z5613,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R (R Z1866 u68 68) u99 99) u108 108),(R Z6506 u99 99),(R (R (R Z1866 u68 68) u99 99) u108 108),(R (R (R Z1866 u68 68) u99 99) u108 108)⟩,(R u62 (R u54 Z2781 54) 62)⟩,⟨⟨(R Z297 u78 78),Z4859,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u71 Z1174 71),(R Z5741 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2053 u56 56),(R (R Z6843 u28 28) u68 68),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3119⟩,⟨⟨Z486,(R Z5022 u78 78),Z486,Z486⟩,⟨Z1426,(R Z5841 u114 114),Z1426,Z1426⟩,⟨(R u44 Z2258 44),(R Z7156 u99 99),(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3503⟩,⟨⟨Z770,Z5365,Z770,Z770⟩,⟨Z1655,Z6138,Z1655,Z1655⟩,⟨(R Z2501 u108 108),(R Z7768 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4711 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u93 Z1051 93),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1911,Z6578,Z1911,Z1911⟩,(R (R Z2872 u120 120) u127 127)⟩,⟨⟨(R u71 Z326 71),(R (R Z4880 u56 56) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1232 u120 120),(R Z5768 u114 114),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2082 u120 120),Z6888,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u75 (R Z543 u67 67) 75),(R (R (R Z5051 u56 56) u78 78) u120 120),(R u75 (R Z543 u67 67) 75),(R u75 (R Z543 u67 67) 75)⟩,⟨(R u93 Z1475 93),(R (R (R (R Z5861 u56 56) u114 114) u120 120) u127 127),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2325,(R Z7451 u28 28),Z2325,Z2325⟩,Z3574⟩,⟨⟨(R Z805 u78 78),(R (R Z5400 u56 56) u120 120),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1724,Z6286,Z1724,Z1724⟩,(R u54 Z2567 54),Z3864⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4774,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u54 Z1092 54),Z5680,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1954,Z6670,Z1954,Z1954⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4934 u56 56) u78 78) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5793 u56 56) u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2151 44),(R Z6936 u28 28),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3372⟩,⟨⟨(R Z625 u29 29),Z5261,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1553,(R Z5986 u68 68),Z1553,Z1553⟩,⟨(R u126 Z2391 126),(R Z7578 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3647⟩,⟨⟨(R u65 Z851 65),Z5460,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1762 u114 114),Z6358,(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R Z2660 u99 99),Z4223⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4832 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1987 7),(R Z6743 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R Z4998 u78 78),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R (R Z1365 u11 11) u28 28),(R (R (R Z5815 u56 56) u120 120) u127 127),(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z6996 u28 28),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,Z3446⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5300 u56 56) u114 114) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6058,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2438,(R (R Z7741 u28 28) u99 99),Z2438,Z2438⟩,Z3732⟩,⟨⟨(R Z915 u114 114),(R (R Z5500 u56 56) u120 120),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1824,Z6426,Z1824,Z1824⟩,(R u84 Z2702 84),Z4488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4647 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1007 84),Z5621,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1870 u68 68) u108 108),Z6526,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,Z2825⟩,⟨⟨(R u7 Z309 7),(R (R Z4865 u56 56) u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1196,Z5748,Z1196,Z1196⟩,⟨Z2057,(R (R Z6856 u68 68) u99 99),Z2057,Z2057⟩,(R u126 Z3200 126)⟩,⟨⟨Z490,(R Z5027 u78 78),Z490,Z490⟩,⟨Z1430,Z5845,Z1430,Z1430⟩,⟨(R u44 Z2262 44),Z7302,(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3519⟩,⟨⟨Z777,Z5374,Z777,Z777⟩,⟨Z1659,Z6162,Z1659,Z1659⟩,⟨(R Z2506 u108 108),Z7809,(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4724 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1058 93),Z5665,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1921,(R Z6602 u99 99),Z1921,Z1921⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4886 u56 56) u120 120),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u121 Z1265 121),(R Z5775 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2112 121),Z6892,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3318⟩,⟨⟨Z557,Z5199,Z557,Z557⟩,⟨(R u93 Z1490 93),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2336,(R Z7468 u99 99),Z2336,Z2336⟩,Z3613⟩,⟨⟨Z809,(R Z5406 u114 114),Z809,Z809⟩,⟨Z1735,Z6306,Z1735,Z1735⟩,Z2613,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4781 u56 56) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,Z5688,Z1108,Z1108⟩,⟨Z1963,Z6702,Z1963,Z1963⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4949 u56 56) u78 78) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1328,(R (R Z5799 u56 56) u120 120),Z1328,Z1328⟩,⟨Z2180,Z6947,Z2180,Z2180⟩,Z3380⟩,⟨⟨Z653,Z5268,Z653,Z653⟩,⟨(R u93 Z1580 93),(R (R Z6002 u68 68) u99 99),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2407,(R Z7591 u28 28),Z2407,Z2407⟩,Z3663⟩,⟨⟨Z859,(R (R Z5470 u56 56) u120 120),Z859,Z859⟩,⟨Z1782,(R Z6374 u99 99),Z1782,Z1782⟩,(R Z2664 u99 99),(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4839,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),Z5715,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1995 7),(R Z6785 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z3047 121)⟩,⟨⟨Z452,(R Z5004 u78 78),Z452,Z452⟩,⟨(R u75 Z1373 75),(R (R Z5820 u56 56) u120 120),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R u44 Z2246 44),(R Z7061 u99 99),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3454⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R (R Z5307 u56 56) u120 120),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨Z1635,(R Z6074 u99 99),Z1635,Z1635⟩,⟨(R Z2451 u127 127),(R (R Z7749 u28 28) u99 99),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3750⟩,⟨⟨(R Z941 u20 20),(R (R (R Z5507 u56 56) u120 120) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1828,Z6446,Z1828,Z1828⟩,(R u54 Z2723 54),(R Z4511 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4668,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 (R Z1017 u68 68) 84),Z5634,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1894,(R (R Z6542 u28 28) u99 99),Z1894,Z1894⟩,Z2842⟩,⟨⟨(R u7 Z316 7),Z4869,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5752 u127 127),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2069,(R (R Z6864 u68 68) u99 99),Z2069,Z2069⟩,(R u126 Z3206 126)⟩,⟨⟨(R u75 Z523 75),(R Z5038 u78 78),(R u75 Z523 75),(R u75 Z523 75)⟩,⟨(R u84 Z1434 84),(R (R Z5850 u56 56) u120 120),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2295,(R Z7413 u28 28),Z2295,Z2295⟩,Z3547⟩,⟨⟨Z783,Z5380,Z783,Z783⟩,⟨(R u65 Z1692 65),Z6242,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2522 57),Z3833⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4742 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1072,Z5670,Z1072,Z1072⟩,⟨Z1925,(R Z6630 u99 99),Z1925,Z1925⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z337 7),(R (R Z4893 u114 114) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5780 u56 56) u120 120),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u121 Z2121 121),Z6896,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3326⟩,⟨⟨(R u75 Z573 75),Z5240,(R u75 Z573 75),(R u75 Z573 75)⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R (R Z5872 u56 56) u120 120) u127 127),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R Z2345 u125 125),Z7477,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3619⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5416 u56 56) u120 120) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1743,(R Z6322 u99 99),Z1743,Z1743⟩,Z2632,Z3886⟩⟩,⟨⟨⟨Z163,(R (R Z4796 u56 56) u120 120),Z163,Z163⟩,⟨(R Z1124 u118 118),(R Z5692 u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z1973 u118 118),(R Z6715 u68 68),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3018⟩,⟨⟨(R u1 Z392 1),(R Z4980 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1338,(R Z5805 u114 114),Z1338,Z1338⟩,⟨Z2187,Z6958,Z2187,Z2187⟩,Z3386⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5276 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1585,(R Z6022 u68 68),Z1585,Z1585⟩,⟨Z2423,(R Z7596 u28 28),Z2423,Z2423⟩,Z3690⟩,⟨⟨(R Z888 u20 20),(R (R Z5478 u56 56) u120 120),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1790,Z6394,Z1790,Z1790⟩,Z2669,(R (R Z4303 u56 56) u120 120)⟩⟩,⟨⟨⟨Z269,Z4845,Z269,Z269⟩,⟨(R u71 Z1158 71),Z5723,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2012 71),(R Z6790 u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z3060 121)⟩,⟨⟨Z462,(R (R (R Z5009 u56 56) u78 78) u120 120),Z462,Z462⟩,⟨(R u75 Z1384 75),(R (R Z5829 u56 56) u120 120),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R u44 Z2250 44),(R Z7075 u99 99),(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3471⟩,⟨⟨(R u71 Z745 71),(R (R Z5349 u56 56) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1640,Z6094,Z1640,Z1640⟩,⟨(R u44 Z2459 44),(R Z7754 u28 28),(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3760⟩,⟨⟨(R u84 Z947 84),(R (R Z5595 u56 56) u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u44 Z1833 44),Z6470,(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z2761,(R Z4532 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4691 u114 114) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 (R Z1022 u68 68) 84),(R (R (R Z5640 u56 56) u114 114) u120 120),(R u84 (R Z1022 u68 68) 84),(R u84 (R Z1022 u68 68) 84)⟩,⟨Z1902,(R Z6562 u28 28),Z1902,Z1902⟩,(R Z2850 u56 56)⟩,⟨⟨(R u71 Z321 71),Z4874,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1219 84),(R (R Z5758 u56 56) u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2078,(R Z6876 u68 68),Z2078,Z2078⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u75 Z535 75),(R (R Z5043 u78 78) u114 114),(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R u84 Z1438 84),(R (R (R Z5857 u56 56) u114 114) u120 120),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z7446 u28 28) u99 99),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3564⟩,⟨⟨Z801,Z5388,Z801,Z801⟩,⟨(R u65 Z1704 65),(R Z6266 u99 99),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2550 121),Z3858⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4748 u56 56) u78 78) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u54 Z1080 54),Z5676,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1937,(R Z6650 u99 99),Z1937,Z1937⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4902 u56 56) u120 120) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u121 Z2128 121),Z6918,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3353⟩,⟨⟨(R (R Z598 u68 68) u108 108),(R (R Z5255 u56 56) u120 120),(R (R Z598 u68 68) u108 108),(R (R Z598 u68 68) u108 108)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5970 u68 68),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u126 Z2380 126),Z7510,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3635⟩,⟨⟨(R u65 Z843 65),(R (R Z5451 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1756,Z6342,Z1756,Z1756⟩,Z2646,Z4191⟩⟩,⟨⟨⟨Z194,(R (R Z4810 u56 56) u120 120),Z194,Z194⟩,⟨(R Z1128 u118 118),(R (R Z5699 u56 56) u120 120),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1977,(R Z6720 u68 68),Z1977,Z1977⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z421 65),(R Z4989 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1359,(R (R Z5811 u56 56) u120 120),Z1359,Z1359⟩,⟨(R u44 Z2194 44),Z6987,(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3415⟩,⟨⟨Z705,(R Z5292 u114 114),Z705,Z705⟩,⟨Z1606,Z6042,Z1606,Z1606⟩,⟨Z2428,(R Z7733 u28 28),Z2428,Z2428⟩,Z3713⟩,⟨⟨(R u84 Z901 84),Z5492,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u44 Z1820 44),(R Z6410 u28 28),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R (R Z2691 u20 20) u56 56),Z4443⟩⟩,⟨⟨⟨Z292,(R Z4853 u114 114),Z292,Z292⟩,⟨(R u71 Z1167 71),Z5734,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2023 71),(R (R Z6808 u28 28) u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3102⟩,⟨⟨Z476,(R (R Z5015 u78 78) u114 114),Z476,Z476⟩,⟨(R u84 Z1422 84),(R (R (R Z5836 u56 56) u120 120) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u44 Z2254 44),(R Z7128 u28 28),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3495⟩,⟨⟨(R u71 Z751 71),(R Z5357 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1649,Z6118,Z1649,Z1649⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7760 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3780⟩,⟨⟨Z958,(R (R Z5605 u56 56) u120 120),Z958,Z958⟩,⟨Z1837,Z6490,Z1837,Z1837⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4577 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4628 u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1001 84),(R (R Z5614 u56 56) u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1867 u68 68) u99 99),Z6510,(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,(R u62 (R u54 Z2789 54) 62)⟩,⟨⟨(R Z298 u78 78),Z4861,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u71 Z1175 71),(R (R Z5742 u114 114) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2054 u56 56),(R (R Z6845 u28 28) u68 68),(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R Z3120 u108 108)⟩,⟨⟨(R Z487 u78 78),(R (R Z5023 u78 78) u114 114),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1427,(R (R Z5842 u114 114) u127 127),Z1427,Z1427⟩,⟨(R u44 Z2259 44),Z7165,(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3505⟩,⟨⟨Z771,(R (R Z5370 u56 56) u120 120),Z771,Z771⟩,⟨Z1656,(R Z6142 u99 99),Z1656,Z1656⟩,⟨(R Z2502 u108 108),(R Z7798 u99 99),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3800⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4712 u56 56) u120 120),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1053,(R (R Z5660 u56 56) u120 120),Z1053,Z1053⟩,⟨Z1914,Z6582,Z1914,Z1914⟩,(R (R Z2873 u120 120) u127 127)⟩,⟨⟨(R u71 Z330 71),(R Z4882 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1235,(R (R Z5771 u56 56) u120 120),Z1235,Z1235⟩,⟨Z2083,Z6889,Z2083,Z2083⟩,(R u126 Z3306 126)⟩,⟨⟨(R u75 (R Z544 u67 67) 75),(R Z5052 u78 78),(R u75 (R Z544 u67 67) 75),(R u75 (R Z544 u67 67) 75)⟩,⟨(R u93 Z1484 93),(R (R Z5862 u114 114) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2330,(R Z7461 u99 99),Z2330,Z2330⟩,Z3575⟩,⟨⟨(R Z806 u78 78),Z5401,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1726,Z6290,Z1726,Z1726⟩,(R u54 Z2573 54),Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4775,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u54 Z1095 54),Z5682,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1955,Z6678,Z1955,Z1955⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z363 71),(R Z4935 u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5794,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6939 u99 99),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3373⟩,⟨⟨(R u93 Z641 93),(R (R Z5265 u56 56) u120 120),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1560,(R (R Z5990 u28 28) u68 68),Z1560,Z1560⟩,⟨Z2401,(R Z7588 u28 28),Z2401,Z2401⟩,Z3649⟩,⟨⟨(R u65 Z853 65),(R (R Z5461 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1763 u114 114),(R Z6362 u28 28),(R Z1763 u114 114),(R Z1763 u114 114)⟩,Z2661,(R Z4231 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4834,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5707 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1990 7),(R Z6746 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4999 u56 56) u78 78) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1366 u11 11) u28 28),(R Z5816 u127 127),(R (R Z1366 u11 11) u28 28),(R (R Z1366 u11 11) u28 28)⟩,⟨(R u44 Z2243 44),(R Z6998 u28 28),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3449⟩,⟨⟨(R u7 Z720 7),(R Z5301 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6062 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2448 u127 127),(R Z7742 u28 28),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3733⟩,⟨⟨Z917,(R Z5502 u127 127),Z917,Z917⟩,⟨Z1825,Z6430,Z1825,Z1825⟩,(R u84 Z2712 84),(R (R Z4501 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4652 u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1009 84),(R (R Z5622 u56 56) u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1871,Z6530,Z1871,Z1871⟩,Z2836⟩,⟨⟨(R u7 Z312 7),Z4866,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1203 u20 20),(R Z5749 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2058,(R Z6858 u68 68),Z2058,Z2058⟩,(R u126 Z3202 126)⟩,⟨⟨(R Z491 u78 78),(R (R Z5030 u78 78) u114 114),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u84 Z1431 84),(R Z5846 u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u44 Z2263 44),Z7314,(R u44 Z2263 44),(R u44 Z2263 44)⟩,Z3521⟩,⟨⟨Z779,Z5375,Z779,Z779⟩,⟨(R u1 Z1663 1),Z6166,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,Z7810,Z2507,Z2507⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4735 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1060 93),(R Z5666 u114 114),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1922,Z6606,Z1922,Z1922⟩,(R Z2877 u127 127)⟩,⟨⟨Z334,Z4887,Z334,Z334⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R (R Z5776 u56 56) u114 114) u120 120),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u121 Z2115 121),Z6893,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3319⟩,⟨⟨(R u44 Z559 44),(R (R Z5205 u56 56) u120 120),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5868 u127 127),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2339,(R Z7469 u99 99),Z2339,Z2339⟩,Z3614⟩,⟨⟨(R Z810 u78 78),(R (R Z5409 u56 56) u120 120),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1736,(R Z6310 u28 28),Z1736,Z1736⟩,Z2619,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4782,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1110,Z5689,Z1110,Z1110⟩,⟨Z1965,Z6706,Z1965,Z1965⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z370 71),(R Z4950 u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1331,Z5800,Z1331,Z1331⟩,⟨(R Z2183 u108 108),Z6950,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3382⟩,⟨⟨Z654,(R Z5271 u114 114),Z654,Z654⟩,⟨(R u93 Z1581 93),(R Z6006 u68 68),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2413,(R Z7592 u28 28),Z2413,Z2413⟩,Z3665⟩,⟨⟨Z864,Z5471,Z864,Z864⟩,⟨Z1787,Z6378,Z1787,Z1787⟩,(R Z2665 u99 99),Z4271⟩⟩,⟨⟨⟨Z247,Z4840,Z247,Z247⟩,⟨(R u7 Z1146 7),(R Z5716 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1996 7),(R (R Z6786 u68 68) u99 99),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z3048 121)⟩,⟨⟨Z453,(R Z5005 u78 78),Z453,Z453⟩,⟨(R u75 Z1375 75),Z5821,(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R u44 Z2247 44),Z7062,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3458⟩,⟨⟨(R u71 Z739 71),(R (R Z5310 u56 56) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1637,Z6078,Z1637,Z1637⟩,⟨(R Z2452 u127 127),(R (R Z7751 u28 28) u99 99),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3754⟩,⟨⟨(R Z942 u20 20),Z5588,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u44 Z1829 44),(R Z6454 u28 28),(R u44 Z1829 44),(R u44 Z1829 44)⟩,Z2735,Z4515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4681 u56 56) u114 114) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 (R Z1019 u68 68) 84),(R (R Z5635 u56 56) u120 120),(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,⟨Z1897,(R Z6546 u28 28),Z1897,Z1897⟩,Z2843⟩,⟨⟨(R u7 Z317 7),(R Z4870 u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1208 u20 20) u56 56),Z5754,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨Z2071,(R (R Z6866 u68 68) u99 99),Z2071,Z2071⟩,(R u126 Z3209 126)⟩,⟨⟨(R u75 Z525 75),(R (R (R Z5039 u56 56) u78 78) u120 120),(R u75 Z525 75),(R u75 Z525 75)⟩,⟨(R u84 Z1435 84),(R (R (R Z5851 u56 56) u120 120) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2310,Z7442,Z2310,Z2310⟩,Z3550⟩,⟨⟨Z790,Z5383,Z790,Z790⟩,⟨(R u65 Z1694 65),Z6250,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2544 121),Z3835⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4745 u78 78) u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,(R Z5671 u127 127),Z1076,Z1076⟩,⟨(R u54 Z1927 54),(R Z6634 u99 99),(R u54 Z1927 54),(R u54 Z1927 54)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z338 7),(R (R Z4895 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1276 121),(R (R Z5783 u56 56) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2123 121),Z6898,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3333⟩,⟨⟨(R u75 Z575 75),(R (R Z5244 u56 56) u120 120),(R u75 Z575 75),(R u75 Z575 75)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5954 u68 68),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2346 u125 125),Z7481,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3620⟩,⟨⟨(R u1 Z823 1),(R (R Z5440 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1749,Z6326,Z1749,Z1749⟩,Z2634,Z4007⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4804,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1125 u118 118),(R Z5693 u114 114),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1974 u118 118),(R Z6716 u68 68),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u1 Z396 1),(R (R Z4985 u78 78) u114 114),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1339,(R (R Z5806 u114 114) u127 127),Z1339,Z1339⟩,⟨(R Z2188 u108 108),(R Z6961 u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3388⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5282 u56 56) u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u93 Z1590 93),(R Z6026 u68 68),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2425,Z7641,Z2425,Z2425⟩,Z3691⟩,⟨⟨(R u84 Z891 84),(R (R Z5485 u56 56) u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1791,Z6398,Z1791,Z1791⟩,Z2674,(R Z4311 u127 127)⟩⟩,⟨⟨⟨Z270,(R (R Z4846 u56 56) u120 120),Z270,Z270⟩,⟨(R u71 Z1161 71),(R Z5726 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2013 71),(R Z6791 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R Z3069 u127 127)⟩,⟨⟨Z464,(R Z5010 u78 78),Z464,Z464⟩,⟨(R u75 Z1386 75),(R Z5831 u127 127),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨(R u44 Z2251 44),Z7077,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3472⟩,⟨⟨(R u71 Z746 71),Z5350,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1641,Z6098,Z1641,Z1641⟩,⟨(R u44 Z2461 44),(R Z7756 u28 28),(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3763⟩,⟨⟨(R u84 Z948 84),Z5596,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1834,Z6474,Z1834,Z1834⟩,Z2764,(R (R Z4543 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4692 u114 114) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1044 u29 29),(R Z5641 u114 114),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1903,(R Z6566 u28 28),Z1903,Z1903⟩,Z2851⟩,⟨⟨(R u71 Z322 71),(R Z4875 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1220 84),Z5759,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2079 u120 120),Z6885,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u75 Z538 75),(R (R (R (R Z5044 u56 56) u78 78) u114 114) u120 120),(R u75 Z538 75),(R u75 Z538 75)⟩,⟨Z1439,(R Z5858 u114 114),Z1439,Z1439⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7447 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3566⟩,⟨⟨Z802,(R Z5391 u114 114),Z802,Z802⟩,⟨(R Z1706 u99 99),Z6270,(R Z1706 u99 99),(R Z1706 u99 99)⟩,(R u121 Z2551 121),Z3859⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4749 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1082,(R (R Z5677 u56 56) u120 120),Z1082,Z1082⟩,⟨(R u54 Z1940 54),Z6654,(R u54 Z1940 54),(R u54 Z1940 54)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z342 7),(R Z4926 u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1288,(R Z5788 u127 127),Z1288,Z1288⟩,⟨Z2131,(R Z6922 u28 28),Z2131,Z2131⟩,Z3355⟩,⟨⟨Z599,Z5256,Z599,Z599⟩,⟨(R u126 Z1539 126),(R Z5974 u68 68),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2382 126),Z7520,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3642⟩,⟨⟨(R u65 Z845 65),Z5452,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1759 u114 114),Z6346,(R Z1759 u114 114),(R Z1759 u114 114)⟩,Z2648,Z4195⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4826,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,(R (R Z5702 u56 56) u120 120),Z1129,Z1129⟩,⟨(R u7 Z1981 7),(R Z6732 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u65 Z422 65),(R Z4992 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1362 u11 11) u28 28),Z5812,(R (R Z1362 u11 11) u28 28),(R (R Z1362 u11 11) u28 28)⟩,⟨(R u44 Z2197 44),Z6990,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3441⟩,⟨⟨(R u7 Z707 7),Z5294,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1614,Z6046,Z1614,Z1614⟩,⟨Z2429,(R (R Z7734 u28 28) u99 99),Z2429,Z2429⟩,Z3725⟩,⟨⟨(R u84 Z902 84),(R Z5495 u114 114),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1821,Z6414,Z1821,Z1821⟩,(R (R Z2692 u20 20) u56 56),(R Z4447 u114 114)⟩⟩,⟨⟨⟨(R Z294 u78 78),Z4855,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1169 71),(R (R Z5735 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2030,(R Z6818 u68 68),Z2030,Z2030⟩,Z3106⟩,⟨⟨Z480,(R Z5017 u78 78),Z480,Z480⟩,⟨Z1423,(R Z5837 u127 127),Z1423,Z1423⟩,⟨(R u44 Z2255 44),(R Z7129 u28 28),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3498⟩,⟨⟨Z758,(R (R Z5360 u56 56) u120 120),Z758,Z758⟩,⟨Z1652,Z6126,Z1652,Z1652⟩,⟨Z2489,(R Z7761 u28 28),Z2489,Z2489⟩,Z3784⟩,⟨⟨(R Z969 u67 67),Z5606,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u44 Z1838 44),(R Z6494 u28 28),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4579 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29853 ok29853)
