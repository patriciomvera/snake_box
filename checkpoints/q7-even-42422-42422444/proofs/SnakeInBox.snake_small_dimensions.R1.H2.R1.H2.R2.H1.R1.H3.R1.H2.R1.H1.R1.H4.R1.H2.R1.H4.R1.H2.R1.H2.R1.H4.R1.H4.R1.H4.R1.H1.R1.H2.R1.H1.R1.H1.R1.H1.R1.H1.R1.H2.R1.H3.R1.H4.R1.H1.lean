import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s38474 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408201) (lf 936836688792502304) (lf 90117)) (node (lf 1008911880453062800) (lf 1080992560946429963) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1581121) (lf 8633913990591875072044) (lf 1581121) (lf 1581121)) (node (lf 1585320401054597152) (lf 1103503968992739416) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1138699) (lf 3391869) (lf 7969786166841337839658) (lf 1138699)) (node (lf 128104447402121) (lf 131953610063926) (lf 128104447402121) (lf 128104447402121)) (node (lf 99740291179273090748661770) (lf 8855401024664405458996) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411962059) (lf 972852292208803848) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10805715085) (lf 819740903148535836) (lf 10805715085) (lf 10805715085)) (node (lf 4228243499) (lf 7822194192156302082076) (lf 4228243499) (lf 4228243499)) (node (lf 6510223437) (lf 1080966172667314234) (lf 6510223437) (lf 6510223437)) (node (lf 1108019663920054450) (lf 7453223273088327909388) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10537361555) (lf 1008905279020367883) (lf 10537361555) (lf 10537361555)) (node (lf 99517816152213) (lf 8633850937998068514856) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798001593970114710) (lf 9150666047623862812768) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227925) (lf 8191246162823429537812) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1138823) (lf 3473749) (lf 8191102056431446442020) (lf 1138823)) (node (lf 29140078370853) (lf 10469802012) (lf 29140078370853) (lf 29140078370853)) (node (lf 5033730115) (lf 8855392013067104190508) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 7674512142180183867400) (lf 1859683) (lf 1859683))) (node (node (lf 112710479126669) (lf 128651921014795) (lf 127555160490032) (lf 112710479126669)) (node (lf 90068884532267569981440010) (lf 128655746220096) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 42336231399437) (lf 837769592960401462) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211023) (lf 7969930263337716285448) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403094675) (lf 1116978477548142603) (lf 10403094675) (lf 10403094675)) (node (lf 91880723694654925561987088) (lf 8855247889082935050268) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1745107) (lf 8855392024062220468288) (lf 1745107) (lf 1745107)) (node (lf 2040055) (lf 1044931879968833548) (lf 2040055) (lf 2040055))) (node (node (lf 10478020865789331144716) (lf 963870384875814966) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 100617260679318) (lf 7822257249148155150376) (lf 100617260679318) (lf 100617260679318)) (node (lf 1117015867454570708) (lf 765688910319009804) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3178785) (lf 1044926383081701398) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1409392645) (lf 3506533) (lf 909817289648881700) (lf 1409392645)) (node (lf 810742502000967812) (lf 136350717116456) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 6778691653) (lf 8855256909476329340980) (lf 6778691653) (lf 6778691653)) (node (lf 16577847529) (lf 7231862342004387381256) (lf 16577847529) (lf 16577847529))) (node (node (lf 385035) (lf 12483387450) (lf 1071965570347876414) (lf 385035)) (node (lf 26941055131661) (lf 123159664394326) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886822541) (lf 8634031089679745056822) (lf 130305886822541) (lf 130305886822541)) (node (lf 202317723467824) (lf 7231790286609372577804) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 117108525670547) (lf 810742500255236140) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030833297) (lf 8855274910680699322396) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311307530389) (lf 8634040108973627719756) (lf 119311307530389) (lf 119311307530389)) (node (lf 1941725) (lf 1044953870201716748) (lf 1941725) (lf 1941725))) (node (node (lf 2214846487) (lf 1116998268757737483) (lf 2214846487) (lf 2214846487)) (node (lf 1405158271735988264) (lf 963862685945610280) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 122059885199514) (lf 1103500665894404116) (lf 122059885199514) (lf 122059885199514)) (node (lf 3457325) (lf 8191291199919214952470) (lf 3457325) (lf 3457325)))) (node (node (node (lf 319495) (lf 3506545) (lf 972868784883220518) (lf 319495)) (node (lf 1384489) (lf 112162266251316) (lf 1384489) (lf 1384489)) (node (lf 963883583311200390) (lf 8855301945472603127860) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1108013066850189478) (lf 8781397851398063046664) (lf 1108013066850189478) (lf 1108013066850189478))) (node (node (lf 1433759) (lf 1106020) (lf 1044949475913236548) (lf 1433759)) (node (lf 130303739125925) (lf 6641584557038233780252) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449731143) (lf 7896071256936496496698) (lf 7449731143) (lf 7449731143)) (node (lf 974947) (lf 6272586616372495335436) (lf 974947) (lf 974947))) (node (node (lf 10256777044239291965446) (lf 1080958477897957420) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12550840499) (lf 8634031075386093895708) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748167) (lf 1080980466318475348) (lf 119311441748167) (lf 119311441748167)) (node (lf 3383707) (lf 8191075026037589147668) (lf 3383707) (lf 3383707))) (node (node (lf 53330676293661) (lf 1053958870366240852) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362575931) (lf 8633886968994110799916) (lf 4362575931) (lf 4362575931)) (node (lf 15101321423) (lf 1103496269055787046) (lf 15101321423) (lf 15101321423)) (node (lf 3473723) (lf 7453250302382673575962) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 155659) (lf 3195211) (lf 7969876233336327274528) (lf 155659)) (node (lf 2886000675) (lf 1117024657037197323) (lf 2886000675) (lf 2886000675)) (node (lf 4362592289) (lf 7822284272944942678060) (lf 4362592289) (lf 4362592289)) (node (lf 123710025179345) (lf 5460866824533992112136) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 614411) (lf 3506557) (lf 1071950177185021994) (lf 614411)) (node (lf 128104984289417) (lf 116560715481146) (lf 128104984289417) (lf 128104984289417)) (node (lf 129206509478091) (lf 8855446060660679245876) (lf 129206509478091) (lf 129206509478091)) (node (lf 1071986469458493610) (lf 7305793433487435923464) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 11879456905) (lf 918820090991050763) (lf 11879456905) (lf 11879456905)) (node (lf 7449600047) (lf 8633850931400998748188) (lf 7449600047) (lf 7449600047)) (node (lf 7583965201) (lf 9150666026733141884986) (lf 7583965201) (lf 7583965201)) (node (lf 958549) (lf 7453232280287582666764) (lf 958549) (lf 958549))) (node (node (lf 12550627475) (lf 98962757812235) (lf 12550627475) (lf 12550627475)) (node (lf 134152566636692) (lf 7527082322370501181480) (lf 134152566636692) (lf 134152566636692)) (node (lf 66526426882133) (lf 9150666053121420951658) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277079) (lf 8191327227616722354196) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204363) (lf 3490135) (lf 7674611236765148987428) (lf 1204363)) (node (lf 55528357404677) (lf 94569274638376) (lf 55528357404677) (lf 55528357404677)) (node (lf 14161584323) (lf 8634085127377715462188) (lf 14161584323) (lf 14161584323)) (node (lf 1925347) (lf 6493929528659879837704) (lf 1925347) (lf 1925347))) (node (node (lf 112711552966797) (lf 11275395112) (lf 8191237171017337569328) (lf 112711552966797)) (node (lf 102815948431523) (lf 117661435084876) (lf 102815948431523) (lf 102815948431523)) (node (lf 1495237412451287052) (lf 7896071254737473241142) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175194347) (lf 8191327221019652587528) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013723795) (lf 810740301231980584) (lf 12013723795) (lf 12013723795)) (node (lf 91882494649641645491159056) (lf 7822239228152575868956) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14430134467) (lf 8634040102376557953088) (lf 14430134467) (lf 14430134467)) (node (lf 2023607) (lf 972854491232059404) (lf 2023607) (lf 2023607))) (node (node (lf 86322065875085) (lf 100064887078966) (lf 86322065875085) (lf 86322065875085)) (node (lf 135252212498582) (lf 7527136365566029725736) (lf 135252212498582) (lf 135252212498582)) (node (lf 136354476007638) (lf 1103503963892465676) (lf 136354476007638) (lf 136354476007638)) (node (lf 3162407) (lf 882787994900611094) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000343173) (lf 3441003) (lf 1044942876695887908) (lf 10000343173)) (node (lf 10846892702916925472774) (lf 105564659515436) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 116561924366530) (lf 7822257255745224917044) (lf 116561924366530) (lf 116561924366530)) (node (lf 16577798311) (lf 8191093033839028895752) (lf 16577798311) (lf 16577798311))) (node (node (lf 81605370723245044590002182) (lf 13691314252) (lf 972891874627551294) (lf 81605370723245044590002182)) (node (lf 33538393350181) (lf 136353804124246) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854109071898132620) (lf 9150548930943806783542) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192074449) (lf 7969660049559096819724) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 117110136348821) (lf 918828887084204043) (lf 117110136348821) (lf 117110136348821)) (node (lf 132504104607889) (lf 7896071240443822080028) (lf 132504104607889) (lf 132504104607889)) (node (lf 121510599237781) (lf 1053954470105088076) (lf 121510599237781) (lf 121510599237781)) (node (lf 210014640652382) (lf 6272586620770541846548) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 4228112411) (lf 1053954470104891403) (lf 4228112411) (lf 4228112411)) (node (lf 1531963) (lf 8634085125178692206632) (lf 1531963) (lf 1531963)) (node (lf 1810589) (lf 134700241240086) (lf 1810589) (lf 1810589)) (node (lf 3211569) (lf 6125039693076896153626) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1368199) (lf 3424627) (lf 7305793449980110340134) (lf 1368199)) (node (lf 3288670247) (lf 12080414772) (lf 3288670247) (lf 3288670247)) (node (lf 5973352519) (lf 918833286741590068) (lf 5973352519) (lf 5973352519)) (node (lf 16175145129) (lf 1044928581165465608) (lf 16175145129) (lf 16175145129))) (node (node (lf 1187857) (lf 15704612970) (lf 1044949476047454278) (lf 1187857)) (node (lf 130303739076749) (lf 7527028272577902870556) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966989007) (lf 8855301948771138011194) (lf 14966989007) (lf 14966989007)) (node (lf 679987) (lf 7453178237092054122508) (lf 679987) (lf 679987))) (node (node (lf 118209782210711) (lf 819754091852234763) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282388643) (lf 1008892085149630492) (lf 12282388643) (lf 12282388643)) (node (lf 135804250415303) (lf 9150666041026793046100) (lf 135804250415303) (lf 135804250415303)) (node (lf 3293449) (lf 7453232284685629177876) (lf 3293449) (lf 3293449))) (node (node (lf 106113677910173) (lf 117654455762955) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362575925) (lf 7084369473998944649260) (lf 4362575925) (lf 4362575925)) (node (lf 14967038159) (lf 134703328297022) (lf 14967038159) (lf 14967038159)) (node (lf 3244351) (lf 127553684095002) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548883) (lf 3375437) (lf 7969930276531855818784) (lf 548883)) (node (lf 15235063971) (lf 98966515908636) (lf 15235063971) (lf 15235063971)) (node (lf 4362477601) (lf 8633941012189639344172) (lf 4362477601) (lf 4362477601)) (node (lf 123709890961569) (lf 630578718783406088) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1663115) (lf 3408255) (lf 7674755355251759988778) (lf 1663115)) (node (lf 1044928033423917192) (lf 128655343566906) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13893198019) (lf 1116991671688265780) (lf 13893198019) (lf 13893198019)) (node (lf 15906726093) (lf 1044942874816839688) (lf 15906726093) (lf 15906726093))) (node (node (lf 14027202705) (lf 954848892238331932) (lf 14027202705) (lf 14027202705)) (node (lf 11745452199) (lf 6862999529118679597084) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069898670284) (lf 918839883811356736) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2007221) (lf 7453250294686092181516) (lf 2007221) (lf 2007221))) (node (node (lf 18143888236557) (lf 1080962874132037639) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228309031) (lf 810740298614734888) (lf 4228309031) (lf 4228309031)) (node (lf 6510288981) (lf 127552476585992) (lf 6510288981) (lf 6510288981)) (node (lf 3244315) (lf 6272613643467817746454) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597587) (lf 3440993) (lf 792723698531827748) (lf 1597587)) (node (lf 99517413499043) (lf 105564391079976) (lf 99517413499043) (lf 99517413499043)) (node (lf 15235342531) (lf 1116987273641754668) (lf 15235342531) (lf 15235342531)) (node (lf 15772442787) (lf 7674521149379438624776) (lf 15772442787) (lf 15772442787))) (node (node (lf 7527046286980976582794) (lf 11543863340) (lf 891820483057057854) (lf 7527046286980976582794)) (node (lf 6862972516324592599178) (lf 131955086458956) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082829) (lf 9150449851752004452406) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943823) (lf 5534689831825006821388) (lf 16040943823) (lf 16040943823))) (node (node (lf 7748434236364146507923) (lf 92365687947275) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751783081) (lf 8855256896282189807644) (lf 106114751783081) (lf 106114751783081)) (node (lf 1744981) (lf 9150593972437638709312) (lf 1744981) (lf 1744981)) (node (lf 136905775456473) (lf 7453376395475658784780) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 121506572181645) (lf 954865381221548043) (lf 121506572181645) (lf 121506572181645)) (node (lf 8120623157) (lf 7822338313941447966760) (lf 8120623157) (lf 8120623157)) (node (lf 14832722075) (lf 1103469879568367636) (lf 14832722075) (lf 14832722075)) (node (lf 3309863) (lf 127553415659542) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074117765) (lf 3285391) (lf 7231916401692590342182) (lf 11074117765)) (node (lf 11342766243) (lf 123156845821996) (lf 11342766243) (lf 11342766243)) (node (lf 954875284410613892) (lf 8855274923874838855732) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15235342503) (lf 6494001586253917896712) (lf 15235342503) (lf 15235342503))) (node (node (lf 1433745) (lf 14228217940) (lf 127557845057598) (lf 1433745)) (node (lf 11068262641749675245580) (lf 136354475212896) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5436465227) (lf 9150593966940080570422) (lf 5436465227) (lf 5436465227)) (node (lf 132507057856689) (lf 5682272791614206427148) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 954862087519248530) (lf 954857688331354156) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8855301943827497320592) (lf 8855301932278463594524) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 9003002018649834406036) (lf 9150666036628746534988) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3187075) (lf 7674539170375017906196) (lf 3187075) (lf 3187075))) (node (node (lf 6375858207) (lf 1008922873824018516) (lf 6375858207) (lf 6375858207)) (node (lf 11584834534455804051482) (lf 6715425585324827770924) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14832804045) (lf 1103489671583268896) (lf 14832804045) (lf 14832804045)) (node (lf 3424565) (lf 7305631313796454940698) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740061023700435124228) (lf 3408249) (lf 7674737338654227218470) (lf 9740061023700435124228)) (node (lf 26940786647049) (lf 102266795671606) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436383241) (lf 8265096207105371308084) (lf 5436383241) (lf 5436383241)) (node (lf 1925227) (lf 7453277314084833198088) (lf 1925227) (lf 1925227))) (node (node (lf 5435957261) (lf 16643981323) (lf 1044953874765119568) (lf 5435957261)) (node (lf 1062944631225090188) (lf 8633832917002489233436) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040714443) (lf 954865382295502906) (lf 16040714443) (lf 16040714443)) (node (lf 2007251) (lf 7231844329804901122060) (lf 2007251) (lf 2007251))) (node (node (lf 963870386419851398) (lf 864790093561856052) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 6863008549520194945170) (lf 1080949679992897564) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122609976631447) (lf 1053959967663226966) (lf 122609976631447) (lf 122609976631447)) (node (lf 3293453) (lf 7969759133148945661972) (lf 3293453) (lf 3293453))) (node (node (lf 123705863938193) (lf 1053965467436007520) (lf 123705863938193) (lf 123705863938193)) (node (lf 4094074909) (lf 819749696892747820) (lf 4094074909) (lf 4094074909)) (node (lf 53332690018385) (lf 16443572286) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473729) (lf 7453223284083444187168) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138821) (lf 3490125) (lf 6494001601647080685604) (lf 1138821)) (node (lf 12013887651) (lf 112160655638556) (lf 12013887651) (lf 12013887651)) (node (lf 1581216) (lf 7896161321232462676012) (lf 1581216) (lf 1581216)) (node (lf 1013431976714764448) (lf 1044912088490803208) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 81000834017446539126980612) (lf 85770966892555) (lf 891809487940730928) (lf 81000834017446539126980612)) (node (lf 58827831877675) (lf 116561118134336) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634004080183119200394) (lf 7527109351664846848054) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906480301) (lf 8191246156226359771144) (lf 15906480301) (lf 15906480301))) (node (node (lf 1812111379) (lf 1053928083772227612) (lf 1812111379) (lf 1812111379)) (node (lf 35737416605737) (lf 7896017197248293535772) (lf 35737416605737) (lf 35737416605737)) (node (lf 1080987069898653840) (lf 7896161332227578953792) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8121147447) (lf 1044928581433901068) (lf 8121147447) (lf 8121147447))) (node (node (lf 33537050976269) (lf 1116991671687872523) (lf 33537050976269) (lf 33537050976269)) (node (lf 34638307581975) (lf 7896026211044618059816) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622509781) (lf 1103464381473275916) (lf 123709622509781) (lf 123709622509781)) (node (lf 3440925) (lf 7231862349700968775702) (lf 3440925) (lf 3440925)))) (node (node (node (lf 872488965) (lf 3375461) (lf 7674638258362913259556) (lf 872488965)) (node (lf 99517413499013) (lf 123156577386536) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 7822239241346715402292) (lf 1613893) (lf 1613893)) (node (lf 1603345245796859940) (lf 7674539163777948139528) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 253969) (lf 12214919222) (lf 936857579513495614) (lf 253969)) (node (lf 8633913991695749628042) (lf 14227898452) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121510062301381) (lf 8633995060882726027318) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129856716849) (lf 6124985642184786214924) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46732801187861) (lf 1080956278606266408) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318390276241) (lf 7822257242551085383708) (lf 97318390276241) (lf 97318390276241)) (node (lf 12544308436063486623764) (lf 9150639008433912496192) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1121531563521933528) (lf 1044946173620207628) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 990878240020267148) (lf 105562176782400) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362510377) (lf 954855486690852904) (lf 4362510377) (lf 4362510377)) (node (lf 122060556353738) (lf 134700107022356) (lf 122060556353738) (lf 122060556353738)) (node (lf 3244331) (lf 7674728322658879438870) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221798021) (lf 3408241) (lf 1044931881713664038) (lf 13221798021)) (node (lf 11745419427) (lf 136350985551916) (lf 11745419427) (lf 11745419427)) (node (lf 118211393151171) (lf 7896071253637961613364) (lf 118211393151171) (lf 118211393151171)) (node (lf 16577519783) (lf 7453232278088559411208) (lf 16577519783) (lf 16577519783))) (node (node (lf 1695883) (lf 15033171975) (lf 7969885260326791331908) (lf 1695883)) (node (lf 97318390292645) (lf 131957099724906) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214727) (lf 9150639002936354357302) (lf 5302214727) (lf 5302214727)) (node (lf 1085498367919587504) (lf 7231799293808627335180) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1237015) (lf 94564711235595) (lf 1237015) (lf 1237015)) (node (lf 3691421747) (lf 8855355975473992138780) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 1008922871475208276) (lf 1761367) (lf 1761367)) (node (lf 3318163) (lf 7231844334202947633172) (lf 3318163) (lf 3318163))) (node (node (lf 10671579287) (lf 116554944118795) (lf 10671579287) (lf 10671579287)) (node (lf 12550815914) (lf 7822230229749414133804) (lf 12550815914) (lf 12550815914)) (node (lf 6510338135) (lf 134705744969760) (lf 6510338135) (lf 6510338135)) (node (lf 3277113) (lf 7453232287984164061210) (lf 3277113) (lf 3277113)))) (node (node (node (lf 756683911430455428) (lf 3506553) (lf 1044949473899970598) (lf 756683911430455428)) (node (lf 92919941079177) (lf 117659958689846) (lf 92919941079177) (lf 92919941079177)) (node (lf 1477229060987322376) (lf 9150539922645040398388) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 1630363545428901930) (lf 8781442887394336833544) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 3288604689) (lf 774704907143184412) (lf 3288604689) (lf 3288604689)) (node (lf 3288719399) (lf 6715389547731715719196) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 1008908577824047162) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 6272631652368769122316) (lf 2023603) (lf 2023603))) (node (node (lf 10404224882845061103626) (lf 918833289358835764) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 4094074901) (lf 6862963506918730334248) (lf 4094074901) (lf 4094074901)) (node (lf 8191327264458147414166) (lf 1080987063388242016) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260687) (lf 7674728321559367811092) (lf 3260687) (lf 3260687))) (node (node (lf 1008894837821505680) (lf 131950724382820) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 4362592311) (lf 7822257251347178405932) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457315920) (lf 1103500669920936016) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227975) (lf 7453250305681208459296) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 155653) (lf 3424585) (lf 972865486348337184) (lf 155653)) (node (lf 1335331) (lf 1117021359509012586) (lf 1335331) (lf 1335331)) (node (lf 4362592317) (lf 8855274919476792344620) (lf 4362592317) (lf 4362592317)) (node (lf 123710025212121) (lf 134705745428568) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 106507) (lf 3416479) (lf 1044931881982099498) (lf 106507)) (node (lf 97318121808009) (lf 136351656640566) (lf 97318121808009) (lf 97318121808009)) (node (lf 12175328513094792527882) (lf 9150548929844295155764) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131407411765419) (lf 999873890375680008) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 11879456909) (lf 837755296490422283) (lf 11879456909) (lf 11879456909)) (node (lf 7449468971) (lf 7895981168451274506268) (lf 7449468971) (lf 7449468971)) (node (lf 7583965261) (lf 1116994970223149114) (lf 7583965261) (lf 7583965261)) (node (lf 2007157) (lf 7674584201973245181964) (lf 2007157) (lf 2007157))) (node (node (lf 12550643867) (lf 1008905281906409524) (lf 12550643867) (lf 12550643867)) (node (lf 134152566751396) (lf 9150359772062875484200) (lf 134152566751396) (lf 134152566751396)) (node (lf 1777753) (lf 1080992560946430052) (lf 1777753) (lf 1777753)) (node (lf 3162391) (lf 7674755343157132083220) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1204359) (lf 3490133) (lf 1044926384021225508) (lf 1204359)) (node (lf 55528357437477) (lf 128653330300956) (lf 55528357437477) (lf 55528357437477)) (node (lf 5033746499) (lf 9150539918246993887276) (lf 5033746499) (lf 5033746499)) (node (lf 7181475939) (lf 8191020976244990836744) (lf 7181475939) (lf 7181475939))) (node (node (lf 112711552868493) (lf 10470088732) (lf 7305793455477668479024) (lf 112711552868493)) (node (lf 96218878664867) (lf 131954281152576) (lf 96218878664867) (lf 96218878664867)) (node (lf 44535388872717) (lf 9150422830154240180278) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584210991) (lf 8191291192222633558024) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013707411) (lf 1116978478823964700) (lf 12013707411) (lf 12013707411)) (node (lf 91882494649641645491191848) (lf 9150395794262824747036) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14295916739) (lf 9150539929242110165056) (lf 14295916739) (lf 14295916739)) (node (lf 16712130775) (lf 882782497342472204) (lf 16712130775) (lf 16712130775))) (node (node (lf 10478020867438799912972) (lf 1008906381149601846) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 135252212596902) (lf 8264979106917989695528) (lf 135252212596902) (lf 135252212596902)) (node (lf 123159866687700) (lf 792710508083281932) (lf 123159866687700) (lf 123159866687700)) (node (lf 3244321) (lf 6494019608349008805910) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483134469) (lf 3539301) (lf 972867685371592740) (lf 2483134469)) (node (lf 810742502202318980) (lf 98967589650476) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 55531042086981) (lf 9150404814656219037748) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040927431) (lf 7305649318299359805448) (lf 16040927431) (lf 16040927431))) (node (node (lf 385055) (lf 12886007872) (lf 936859778536783934) (lf 385055)) (node (lf 33538124898341) (lf 14362116182) (lf 33538124898341) (lf 33538124898341)) (node (lf 8707854109071898132676) (lf 8855392018564662329398) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192107241) (lf 7305577262904345001996) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117110136283283) (lf 837764092583575563) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751733905) (lf 9150422815860589019164) (lf 106114751733905) (lf 106114751733905)) (node (lf 121510330785989) (lf 1008918473428697164) (lf 121510330785989) (lf 121510330785989)) (node (lf 16376496348) (lf 5682272796012252938260) (lf 16376496348) (lf 16376496348))) (node (node (lf 4228128799) (lf 954875280517398604) (lf 4228128799) (lf 4228128799)) (node (lf 11511308769138041061416) (lf 8855401018067335692328) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 1843421) (lf 1103503964429336596) (lf 1843421) (lf 1843421)) (node (lf 3506477) (lf 1044949472826228758) (lf 3506477) (lf 3506477)))) (node (node (node (lf 581639) (lf 3539313) (lf 999890383050096678) (lf 581639)) (node (lf 26940786663461) (lf 116560312827956) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436399685) (lf 9150449850652492824628) (lf 5436399685) (lf 5436399685)) (node (lf 1108016365787725990) (lf 7231889363602151653384) (lf 1108016365787725990) (lf 1108016365787725990))) (node (node (lf 1695903) (lf 819211) (lf 8191327254005001420868) (lf 1695903)) (node (lf 97318390243469) (lf 6715371533333206204444) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 8265006138411358617658) (lf 7449862223) (lf 7449862223)) (node (lf 974931) (lf 693631312589963276) (lf 974931) (lf 974931))) (node (node (lf 84023517546408279781031942) (lf 1116987273641295883) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148170915) (lf 9150539909450900865052) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748119) (lf 1117009263874310228) (lf 119311441748119) (lf 119311441748119)) (node (lf 3178761) (lf 6272631656766815633428) (lf 3178761) (lf 3178761))) (node (node (lf 10625612834976808796176) (lf 1117009264881107028) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4094124085) (lf 8855247897879028072492) (lf 4094124085) (lf 4094124085)) (node (lf 15101321375) (lf 1103500667102363686) (lf 15101321375) (lf 15101321375)) (node (lf 3506491) (lf 7674611231267590848538) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 286731) (lf 3244363) (lf 8191237162221244547104) (lf 286731)) (node (lf 11208532131) (lf 1117024658312331376) (lf 11208532131) (lf 11208532131)) (node (lf 35738356162593) (lf 7896071249239915102252) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025179297) (lf 6051162634893771505672) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1155211) (lf 3539325) (lf 7453367404769078444074) (lf 1155211)) (node (lf 792726454291169416) (lf 117660227125306) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13758980291) (lf 9150593965840568942644) (lf 13758980291) (lf 13758980291)) (node (lf 1062978719843958954) (lf 7453367386077380771848) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 14026940553) (lf 918820095219302428) (lf 14026940553) (lf 14026940553)) (node (lf 11879702699) (lf 8855211860285916020764) (lf 11879702699) (lf 11879702699)) (node (lf 132506252353741) (lf 7822338327135587500096) (lf 132506252353741) (lf 132506252353741)) (node (lf 958517) (lf 1044926382410612748) (lf 958517) (lf 958517))) (node (node (lf 6862900449933387776138) (lf 98965375451188) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1499191) (lf 7822230227550390878248) (lf 1499191) (lf 1499191)) (node (lf 6510288983) (lf 1103463281693196296) (lf 6510288983) (lf 6510288983)) (node (lf 3293463) (lf 5903651740395191353366) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335435) (lf 3318163) (lf 7969759141945038684196) (lf 1335435)) (node (lf 55528894275589) (lf 98967321215016) (lf 55528894275589) (lf 55528894275589)) (node (lf 15235326147) (lf 8855446056262632734764) (lf 15235326147) (lf 15235326147)) (node (lf 1859779) (lf 675614715057192968) (lf 1859779) (lf 1859779))) (node (node (lf 6346382602072256233604) (lf 11274616843) (lf 8781532981377116962864) (lf 6346382602072256233604)) (node (lf 129204227498147) (lf 123158993305676) (lf 129204227498147) (lf 129204227498147)) (node (lf 1495239061920055308) (lf 8265006136212335362102) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507192090799) (lf 1044953869933281288) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161207443) (lf 819747500218302504) (lf 14161207443) (lf 14161207443)) (node (lf 97318524526761) (lf 8264961085922410414108) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134419) (lf 9150548936441364922432) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 127552744570892) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506572230805) (lf 1080963975187660854) (lf 121506572230805) (lf 121506572230805)) (node (lf 1107986125593821334) (lf 7822284270745919422504) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136354476007636) (lf 127552745021452) (lf 136354476007636) (lf 136354476007636)) (node (lf 3211559) (lf 891795194289569814) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074084997) (lf 3457387) (lf 1044953871812329508) (lf 11074084997)) (node (lf 10846928735012546469894) (lf 112161729380396) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 954875284410613892) (lf 8264979113515059462196) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15637995687) (lf 1044925282630533128) (lf 15637995687) (lf 15637995687))) (node (node (lf 1187979) (lf 13690830859) (lf 999913472794427454) (lf 1187979)) (node (lf 26941055082509) (lf 15033204832) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 1008906378800791606) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192074417) (lf 8191020978444014092300) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 117110136283269) (lf 918828891312324652) (lf 117110136283269) (lf 117110136283269)) (node (lf 7084346957107568115856) (lf 8265006121918684200988) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 119311307415701) (lf 1080976068271964236) (lf 119311307415701) (lf 119311307415701)) (node (lf 210014640652350) (lf 693635710636474388) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 6375596059) (lf 1053954472319729740) (lf 6375596059) (lf 6375596059)) (node (lf 34638710399019) (lf 8855446054063609479208) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101305045) (lf 1103496267982045206) (lf 15101305045) (lf 15101305045)) (node (lf 3244337) (lf 6272613645666841002010) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1630343) (lf 3506547) (lf 7674728331454972461094) (lf 1630343)) (node (lf 26940786663433) (lf 128654940913716) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436399625) (lf 8633995059783214399540) (lf 5436399625) (lf 5436399625)) (node (lf 16712016041) (lf 792708305369038856) (lf 16712016041) (lf 16712016041))) (node (node (lf 1140957193) (lf 16107233392) (lf 1044953874094030918) (lf 1140957193)) (node (lf 792728653582860428) (lf 7822176177757792567324) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040730831) (lf 9150449853951027707962) (lf 16040730831) (lf 16040730831)) (node (lf 13651122103079349665842) (lf 7674539165976971395084) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 819742003734659206) (lf 837768490630152203) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12282388627) (lf 8634085118581622439964) (lf 12282388627) (lf 12282388627)) (node (lf 119311441649815) (lf 1008923970986836054) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178765) (lf 7969741118750436147220) (lf 3178765) (lf 3178765))) (node (node (lf 123705863954589) (lf 123152013983755) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362575917) (lf 7527091331768779194412) (lf 4362575917) (lf 4362575917)) (node (lf 14967038111) (lf 114357061681214) (lf 14967038111) (lf 14967038111)) (node (lf 3309887) (lf 1044942876024799258) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548899) (lf 3391821) (lf 8191327234213792120864) (lf 548899)) (node (lf 11476983971) (lf 100066027552796) (lf 11476983971) (lf 11476983971)) (node (lf 11806208975238779502624) (lf 9150449846254446313516) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 123709890896033) (lf 7231754255613330292744) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1155085) (lf 3441023) (lf 8191264189316566958122) (lf 1155085)) (node (lf 1044931881915957384) (lf 131953878499386) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 129206509461699) (lf 9150639001836842729524) (lf 129206509461699) (lf 129206509461699)) (node (lf 15906726061) (lf 8781532959386884407304) (lf 15906726061) (lf 15906726061))) (node (node (lf 7674638256168252833928) (lf 1008892087498440732) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040452267) (lf 7084360458003596869660) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229322190992) (lf 8633995066380284166208) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023543) (lf 7674611223571009454092) (lf 2023543) (lf 2023543))) (node (node (lf 15944730714125) (lf 1080962875676033076) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228309015) (lf 8855247895680004816936) (lf 4228309015) (lf 4228309015)) (node (lf 66526963769429) (lf 134705744773128) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277083) (lf 6493974572352735019030) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597603) (lf 3473761) (lf 7231916400593078714404) (lf 1597603)) (node (lf 99517413531813) (lf 112161460944936) (lf 99517413531813) (lf 99517413531813)) (node (lf 14161633475) (lf 9150638997438796218412) (lf 14161633475) (lf 14161633475)) (node (lf 1603345245797105732) (lf 8191029983444245594120) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 7527046286980775231620) (lf 12080701492) (lf 936856480001851454) (lf 7527046286980775231620)) (node (lf 8633859947400709554314) (lf 136353133035596) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886871749) (lf 7822338321638029361206) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943791) (lf 5682263784414951669772) (lf 16040943791) (lf 16040943791))) (node (node (lf 1220629) (lf 92368305684520) (lf 1220629) (lf 1220629)) (node (lf 132503030849705) (lf 9150404801462079504412) (lf 132503030849705) (lf 132503030849705)) (node (lf 46734814781461) (lf 1053947873035321408) (lf 46734814781461) (lf 46734814781461)) (node (lf 1121531563521933528) (lf 7674737324360576057356) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 720662262378037388) (lf 102261292744715) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4362526761) (lf 8265060171711282511912) (lf 4362526761) (lf 4362526761)) (node (lf 14967005339) (lf 1103472078591655956) (lf 14967005339) (lf 14967005339)) (node (lf 3326247) (lf 1071939182068744214) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221601413) (lf 3309935) (lf 7305703377987562766374) (lf 13221601413)) (node (lf 100617059377319) (lf 11543543852) (lf 100617059377319) (lf 100617059377319)) (node (lf 116561924366468) (lf 9150422829054728552500) (lf 116561924366468) (lf 116561924366468)) (node (lf 16577847495) (lf 747672309095251976) (lf 16577847495) (lf 16577847495))) (node (node (lf 1695889) (lf 14362402902) (lf 1071975465952673854) (lf 1695889)) (node (lf 11068316686594672508940) (lf 15704342628) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 5436465223) (lf 1053942375477182518) (lf 5436465223) (lf 5436465223)) (node (lf 132507057660081) (lf 6051207673089068548108) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 954862087049461892) (lf 963864884028997643) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8855301943827497287824) (lf 9150449837458353291292) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 9002984002601856041108) (lf 8265105231896812109908) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195139) (lf 8191048004439824875540) (lf 3195139) (lf 3195139))) (node (node (lf 10805829787) (lf 1008922871206674443) (lf 10805829787) (lf 10805829787)) (node (lf 11584834534455803985946) (lf 6862999537914772619308) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 14832803997) (lf 1103496268653133856) (lf 14832803997) (lf 14832803997)) (node (lf 3473717) (lf 7674566195271317061658) (lf 3473717) (lf 3473717)))) (node (node (node (lf 92918464454789) (lf 3424633) (lf 1044946175365038118) (lf 92918464454789)) (node (lf 2751766537) (lf 105565330604086) (lf 2751766537) (lf 2751766537)) (node (lf 5973254153) (lf 954862083760619572) (lf 5973254153) (lf 5973254153)) (node (lf 61030076604459) (lf 7674638242969750470664) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 2214731785) (lf 16644137080) (lf 8781623070961850581072) (lf 2214731785)) (node (lf 1062946280693858444) (lf 8855193845887406506012) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966972615) (lf 8634031091878768312378) (lf 14966972615) (lf 14966972615)) (node (lf 2007219) (lf 7305631306099873546252) (lf 2007219) (lf 2007219))) (node (node (lf 7896026205551422750854) (lf 864790088797028363) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1482805) (lf 1116978477548732444) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 1117010363385938006) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162383) (lf 7969786154746709934100) (lf 3162383) (lf 3162383))) (node (node (lf 123708011454621) (lf 1117015860944044043) (lf 123708011454621) (lf 123708011454621)) (node (lf 4094009373) (lf 8633895976193365557292) (lf 4094009373) (lf 4094009373)) (node (lf 53332690018337) (lf 1103496271069052996) (lf 53332690018337) (lf 53332690018337)) (node (lf 3547567) (lf 1044925284241145888) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3539277) (lf 7231871364596804927524) (lf 1204357)) (node (lf 15235113123) (lf 116558702215196) (lf 15235113123) (lf 15235113123)) (node (lf 12953452704) (lf 8265096202707324796972) (lf 12953452704) (lf 12953452704)) (node (lf 1013431976714698912) (lf 6051198663690790535176) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 86321394720901) (lf 98965106622475) (lf 936845484885524528) (lf 86321394720901)) (node (lf 58827831894059) (lf 117660629778496) (lf 58827831894059) (lf 58827831894059)) (node (lf 1679437) (lf 7822257256844736544822) (lf 1679437) (lf 1679437)) (node (lf 1080994218401956012) (lf 1044943974328483848) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1812127763) (lf 1053928081825431563) (lf 1812127763) (lf 1812127763)) (node (lf 62125695672361) (lf 8264952078723155656732) (lf 62125695672361) (lf 62125695672361)) (node (lf 1728595) (lf 8265096213702441074752) (lf 1728595) (lf 1728595)) (node (lf 974935) (lf 792710504392294412) (lf 974935) (lf 974935))) (node (node (lf 10477894764999764770828) (lf 864791188308672523) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 93696104730988573316399126) (lf 8264961092519480180776) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136903762043093) (lf 1103466580496564236) (lf 136903762043093) (lf 136903762043093)) (node (lf 3473693) (lf 1044925283570057238) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409359877) (lf 3391845) (lf 7969786163542802956324) (lf 1409359877)) (node (lf 810742502202319010) (lf 11275108392) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 6778560579) (lf 7896026217641687826484) (lf 6778560579) (lf 6778560579)) (node (lf 16040927459) (lf 1044923083607244808) (lf 16040927459) (lf 16040927459))) (node (node (lf 385041) (lf 12214255627) (lf 972886377069330494) (lf 385041)) (node (lf 1417261) (lf 128657088397396) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 7896161326730020814902) (lf 130306155323589) (lf 130306155323589)) (node (lf 202317723713616) (lf 6272559594774731063308) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 10182836931262867980292) (lf 1116985074618007563) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 132503030833321) (lf 8264979100320919928860) (lf 132503030833321) (lf 132503030833321)) (node (lf 102762974708232082422267924) (lf 954875277900152908) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 136905574121688) (lf 8781559983183671934988) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 990879889489035404) (lf 105559827677195) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8120705077) (lf 8634031081983163662376) (lf 8120705077) (lf 8120705077)) (node (lf 122060556353690) (lf 1103489670777962516) (lf 122060556353690) (lf 122060556353690)) (node (lf 3309867) (lf 1044942875756363798) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1105927) (lf 3441009) (lf 882796790993633318) (lf 1105927)) (node (lf 12282290339) (lf 100067638165556) (lf 12282290339) (lf 12282290339)) (node (lf 13893165251) (lf 8265006135112823734324) (lf 13893165251) (lf 13893165251)) (node (lf 1108016365787955398) (lf 7674593206973476683784) (lf 1108016365787955398) (lf 1108016365787955398))) (node (node (lf 1302663) (lf 15033491552) (lf 1044943978355015748) (lf 1302663)) (node (lf 97318390292621) (lf 136355146301546) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 9150666024534118629430) (lf 6375989323) (lf 6375989323)) (node (lf 1085498367919390896) (lf 7453160222693544607756) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10256632915856606773254) (lf 94567328940076) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3959857203) (lf 9150503880653881835548) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 8634085149367948017748) (lf 48934106488855) (lf 48934106488855)) (node (lf 3416479) (lf 7305631310497920057364) (lf 3416479) (lf 3416479))) (node (node (lf 14966579355) (lf 116557561495636) (lf 14966579355) (lf 14966579355)) (node (lf 12550815898) (lf 7896017206044386557996) (lf 12550815898) (lf 12550815898)) (node (lf 6510338127) (lf 1103512761327796256) (lf 6510338127) (lf 6510338127)) (node (lf 3359035) (lf 1044926383350136858) (lf 3359035) (lf 3359035)))) (node (node (node (lf 92368171745412) (lf 3187075) (lf 8191327237512327004198) (lf 92368171745412)) (node (lf 128104447402149) (lf 123157516910646) (lf 128104447402149) (lf 128104447402149)) (node (lf 1477229061658411016) (lf 8265105214304626065460) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 1630361895557480490) (lf 882780298319216648) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 5436088337) (lf 810733703893778460) (lf 5436088337) (lf 5436088337)) (node (lf 4228259887) (lf 6862963500321660567580) (lf 4228259887) (lf 4228259887)) (node (lf 6510223439) (lf 8634085135074296856634) (lf 6510223439) (lf 6510223439)) (node (lf 1859795) (lf 738667308863750156) (lf 1859795) (lf 1859795))) (node (node (lf 102815008792731) (lf 954862086109429812) (lf 102815008792731) (lf 102815008792731)) (node (lf 3557072917) (lf 7084324435803647606824) (lf 3557072917) (lf 3557072917)) (node (lf 9076798002144061571222) (lf 1117015860944076896) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293455) (lf 7969876226739257507860) (lf 3293455) (lf 3293455))) (node (node (lf 1008911880453079196) (lf 136348502524004) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 34638576148511) (lf 7896044227642150830124) (lf 34638576148511) (lf 34638576148511)) (node (lf 1585320401457315872) (lf 1103503968455868496) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260743) (lf 7305703374689027883040) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 286725) (lf 3457353) (lf 127554086748192) (lf 286725)) (node (lf 2617548835) (lf 1117021358502264843) (lf 2617548835) (lf 2617548835)) (node (lf 35738356260913) (lf 9150422824656682041388) (lf 35738356260913) (lf 35738356260913)) (node (lf 123710025212113) (lf 134705745477726) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 221195) (lf 3441021) (lf 972870983906476074) (lf 221195)) (node (lf 128104984289445) (lf 105565599039546) (lf 128104984289445) (lf 128104984289445)) (node (lf 113813212455107) (lf 1008905279289163828) (lf 113813212455107) (lf 113813212455107)) (node (lf 1071986469458690250) (lf 127552476135432) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 14026940557) (lf 864776899422322716) (lf 14026940557) (lf 14026940557)) (node (lf 4228243495) (lf 8264916049926136627228) (lf 4228243495) (lf 4228243495)) (node (lf 62128917192781) (lf 8855491099955487916090) (lf 62128917192781) (lf 62128917192781)) (node (lf 991349) (lf 7969732107153134878732) (lf 991349) (lf 991349))) (node (node (lf 10671579283) (lf 98962757812231) (lf 10671579283) (lf 10671579283)) (node (lf 134152566751380) (lf 6862999535715749363752) (lf 134152566751380) (lf 134152566751380)) (node (lf 53332287348821) (lf 1117021358502264932) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211543) (lf 8191291198819703324692) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335431) (lf 3359063) (lf 8781397866791225835556) (lf 1335431)) (node (lf 55528894308389) (lf 131951865233436) (lf 55528894308389) (lf 55528894308389)) (node (lf 13356277955) (lf 8634040091381441675308) (lf 13356277955) (lf 13356277955)) (node (lf 6778806339) (lf 6051207670890045292552) (lf 6778806339) (lf 6778806339))) (node (node (lf 112710479093893) (lf 10469212171) (lf 7453367408067613327408) (lf 112710479093893)) (node (lf 102816082665643) (lf 136352327729216) (lf 102816082665643) (lf 102816082665643)) (node (lf 1495239061920104516) (lf 7527136373262611120182) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 7449960527) (lf 1044949471886704648) (lf 7449960527) (lf 7449960527))) (node (node (lf 14161191059) (lf 774711497837576203) (lf 14161191059) (lf 14161191059)) (node (lf 91882494582086001678942224) (lf 6863008536317934354460) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14295916691) (lf 8265105220901695832128) (lf 14295916691) (lf 14295916691)) (node (lf 16712130743) (lf 909804095509348364) (lf 16712130743) (lf 16712130743))) (node (node (lf 88521223397525) (lf 100064618643510) (lf 88521223397525) (lf 88521223397525)) (node (lf 135252212596886) (lf 8633913988392851816488) (lf 135252212596886) (lf 135252212596886)) (node (lf 1117015867454570708) (lf 134699570151436) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3277089) (lf 792716001950433302) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630618117) (lf 3359083) (lf 7305793448880598712356) (lf 4630618117)) (node (lf 1368103) (lf 100067101294636) (lf 1368103) (lf 1368103)) (node (lf 117111747289283) (lf 7084387492795500675124) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040927399) (lf 7453223270889304653832) (lf 16040927399) (lf 16040927399))) (node (node (lf 647199) (lf 12885426187) (lf 972888576092618814) (lf 647199)) (node (lf 24741897609229) (lf 128657222615126) (lf 24741897609229) (lf 24741897609229)) (node (lf 8117504253868195217548) (lf 9150539923744552026166) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192107217) (lf 7453151215494289850380) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 99516339626117) (lf 837764098019508268) (lf 99516339626117) (lf 99516339626117)) (node (lf 132504104607913) (lf 7527136358968959959068) (lf 132504104607913) (lf 132504104607913)) (node (lf 121510330785941) (lf 8634085144969901506636) (lf 121510330785941) (lf 121510330785941)) (node (lf 7986864223) (lf 8191029990041315360788) (lf 7986864223) (lf 7986864223))) (node (node (lf 6375612447) (lf 1008918476045942860) (lf 6375612447) (lf 6375612447)) (node (lf 1405189058732671016) (lf 9150548923247225389096) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 1810645) (lf 134705744871444) (lf 1810645) (lf 1810645)) (node (lf 3522861) (lf 8191327228716233981974) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1122439) (lf 3359091) (lf 127554489401382) (lf 1122439)) (node (lf 2751782949) (lf 117659824472116) (lf 2751782949) (lf 2751782949)) (node (lf 5973270597) (lf 7822338320538517733428) (lf 5973270597) (lf 5973270597)) (node (lf 1108016365385072806) (lf 7453250292487068925960) (lf 1108016365385072806) (lf 1108016365385072806))) (node (node (lf 1695919) (lf 1138788) (lf 1044953873959813188) (lf 1695919)) (node (lf 130304007577765) (lf 6862945485923151052828) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448523) (lf 864793389747929146) (lf 14027448523) (lf 14027448523)) (node (lf 811091) (lf 7231817308207136849932) (lf 811091) (lf 811091))) (node (node (lf 100615985488019) (lf 1116987274916986924) (lf 100615985488019) (lf 100615985488019)) (node (lf 12148170899) (lf 963856088875843612) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881991) (lf 8855491114249139077204) (lf 122610110881991) (lf 122610110881991)) (node (lf 3227913) (lf 6493992585651732906004) (lf 3227913) (lf 3227913))) (node (node (lf 10625756950164884652048) (lf 1117009263874179083) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4094124077) (lf 9150395803058917769260) (lf 4094124077) (lf 4094124077)) (node (lf 123710025162959) (lf 1103496269726875696) (lf 123710025162959) (lf 123710025162959)) (node (lf 3522875) (lf 972862187813453850) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548875) (lf 3293515) (lf 1044942876427452448) (lf 548875)) (node (lf 11476967587) (lf 92369446043676) (lf 11476967587) (lf 11476967587)) (node (lf 4362575921) (lf 8265006130714777223212) (lf 4362575921) (lf 4362575921)) (node (lf 123710025113761) (lf 6124949611188743929864) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1269899) (lf 3359103) (lf 7674728333653995716650) (lf 1269899)) (node (lf 1044931881915957412) (lf 123157785346106) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 129206375243971) (lf 1053941275965554740) (lf 129206375243971) (lf 129206375243971)) (node (lf 1071985919098699946) (lf 7674728314962298044424) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 11879587985) (lf 954848891969896476) (lf 11879587985) (lf 11879587985)) (node (lf 11879702695) (lf 9150359765465805717532) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556881) (lf 7896125303430559924288) (lf 123709085556881) (lf 123709085556881)) (node (lf 2040053) (lf 7231889365801174908940) (lf 2040053) (lf 2040053))) (node (node (lf 1286173) (lf 1053941277911760948) (lf 1286173) (lf 1286173)) (node (lf 4228309043) (lf 7896017203845363302440) (lf 4228309043) (lf 4228309043)) (node (lf 66526963769431) (lf 1103496267042521096) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326231) (lf 693636810148102166) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597579) (lf 3375457) (lf 8191120070829955956772) (lf 1597579)) (node (lf 95119098552483) (lf 100066832859176) (lf 95119098552483) (lf 95119098552483)) (node (lf 13624729795) (lf 1053936877919043628) (lf 13624729795) (lf 13624729795)) (node (lf 1859747) (lf 7231799291609604079624) (lf 1859747) (lf 1859747))) (node (node (lf 7526974222789667537028) (lf 11275427880) (lf 7674737344151785357360) (lf 7526974222789667537028)) (node (lf 129205167038635) (lf 13691027532) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912724082885) (lf 864791190724673590) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175194319) (lf 1044957168468213768) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013756563) (lf 819747494782369803) (lf 12013756563) (lf 12013756563)) (node (lf 106114751783085) (lf 819740900799725596) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728707) (lf 1008911876358930496) (lf 1728707) (lf 1728707)) (node (lf 2039929) (lf 7674728317161321299980) (lf 2039929) (lf 2039929))) (node (node (lf 88521223348365) (lf 1116992771199516683) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362526773) (lf 7896071247040891846696) (lf 4362526773) (lf 4362526773)) (node (lf 14967087307) (lf 134705744805900) (lf 14967087307) (lf 14967087307)) (node (lf 3227943) (lf 972859988790198294) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221568645) (lf 3506539) (lf 1044928583178731558) (lf 13221568645)) (node (lf 10846928735012479320070) (lf 116559775957036) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 112163408068740) (lf 837768493448773684) (lf 112163408068740) (lf 112163408068740)) (node (lf 16040878279) (lf 8781388844198808289288) (lf 16040878279) (lf 16040878279))) (node (node (lf 1187975) (lf 14228185172) (lf 127557308121150) (lf 1187975)) (node (lf 33538124849165) (lf 128657893703776) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854109071898083468) (lf 8634085132875273601078) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507191877809) (lf 1044916486805815308) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 810733704834072708) (lf 954857688062918700) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8855301943827497320616) (lf 864776897073512476) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 121510330671253) (lf 1117004865827799116) (lf 121510330671253) (lf 121510330671253)) (node (lf 210014640521278) (lf 7231817312605183361044) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 4228112407) (lf 1117004865827602443) (lf 4228112407) (lf 4228112407)) (node (lf 34638576050203) (lf 1080956277062664232) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305037) (lf 1103500666028621846) (lf 15101305037) (lf 15101305037)) (node (lf 3309873) (lf 720660606935629850) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122313) (lf 3252619) (lf 7969876236634862157862) (lf 1122313)) (node (lf 2751782921) (lf 131953475846196) (lf 2751782921) (lf 2751782921)) (node (lf 5973270537) (lf 8855355988668131672116) (lf 5973270537) (lf 5973270537)) (node (lf 136905372803241) (lf 7231916385199915925512) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 2214731789) (lf 16643981319) (lf 1044957172628963398) (lf 2214731789)) (node (lf 1062946280693907620) (lf 8264898035527627112476) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13893198023) (lf 8855355991966666555450) (lf 13893198023) (lf 13893198023)) (node (lf 2023669) (lf 6272613637970259607564) (lf 2023669) (lf 2023669))) (node (node (lf 963857191810515078) (lf 837768496066019380) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12550824099) (lf 9150593952646429409308) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415255) (lf 8634085150467459645526) (lf 135804250415255) (lf 135804250415255)) (node (lf 3195149) (lf 1044926382947483668) (lf 3195149) (lf 3195149))) (node (node (lf 123708011454623) (lf 123154631262304) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362575901) (lf 7822239236948668891180) (lf 4362575901) (lf 4362575901)) (node (lf 1008928926440472734) (lf 134704133701694) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3350935) (lf 1044953871141240858) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440973) (lf 1044953871543894048) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 102265050841116) (lf 12013854883) (lf 12013854883)) (node (lf 12953452704) (lf 7822338316140471222316) (lf 12953452704) (lf 12953452704)) (node (lf 123709622460577) (lf 7453115184498247565320) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 42334217805837) (lf 3473791) (lf 7969930282029413957674) (lf 42334217805837)) (node (lf 1044931881915941000) (lf 136351925076026) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 15772278987) (lf 9150666023434607001652) (lf 15772278987) (lf 15772278987)) (node (lf 16175177933) (lf 7674737322161552801800) (lf 16175177933) (lf 16175177933))) (node (node (lf 1204243) (lf 1008892087766876188) (lf 1204243) (lf 1204243)) (node (lf 16040452263) (lf 7527082315773431414812) (lf 16040452263) (lf 16040452263)) (node (lf 1080978823360118928) (lf 8855355995265201438784) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 991351) (lf 7969759128750899150860) (lf 991351) (lf 991351))) (node (node (lf 33537051025421) (lf 1080962874132037643) (lf 33537051025421) (lf 33537051025421)) (node (lf 3691307031) (lf 7527091329569755938856) (lf 3691307031) (lf 3691307031)) (node (lf 8120901717) (lf 666609718516678668) (lf 8120901717) (lf 8120901717)) (node (lf 3293467) (lf 6272631657866327261206) (lf 3293467) (lf 3293467)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 7305703376888051138596) (lf 7158066364012550996100)) (node (lf 95119098552453) (lf 116559507521576) (lf 95119098552453) (lf 95119098552453)) (node (lf 15235375299) (lf 9150666019036560490540) (lf 15235375299) (lf 15235375299)) (node (lf 1603345245797105700) (lf 1044917586049024008) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 139275) (lf 12080734260) (lf 972885277557686334) (lf 139275)) (node (lf 8633913991695816810634) (lf 117661971955796) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 112713566560397) (lf 7896125297933001785398) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080995317913600174) (lf 5903624713299868942348) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 29139004465171) (lf 1053934680841994280) (lf 29139004465171) (lf 29139004465171)) (node (lf 132504104607919) (lf 7084387479601361141788) (lf 132504104607919) (lf 132504104607919)) (node (lf 48933972254741) (lf 1080969471202197568) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905708437736) (lf 7674755338759085572108) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 990879889489084564) (lf 1053944574500093963) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8120705079) (lf 918826689671823400) (lf 8120705079) (lf 8120705079)) (node (lf 14966939803) (lf 1103473178103300116) (lf 14966939803) (lf 14966939803)) (node (lf 3162411) (lf 7305793441184017317910) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074183301) (lf 3342703) (lf 7453277330577507614758) (lf 11074183301)) (node (lf 11745435815) (lf 128654404042796) (lf 11745435815) (lf 11745435815)) (node (lf 1630279) (lf 7527136372163099492404) (lf 1630279) (lf 1630279)) (node (lf 16577847463) (lf 7231871349203642138632) (lf 16577847463) (lf 16577847463))) (node (node (lf 1302667) (lf 14362001419) (lf 130857453862974) (lf 1302667)) (node (lf 11068316684945203691532) (lf 16107044964) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 6376005711) (lf 1080963973644058678) (lf 6376005711) (lf 6376005711)) (node (lf 132506789224625) (lf 6272568601973985820684) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7822230220957683957892) (lf 1008900880973791243) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8855301943827363070096) (lf 918820092602056732) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 9003002017000365523092) (lf 963886875201421396) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227907) (lf 6272613642368306118676) (lf 3227907) (lf 3227907))) (node (node (lf 10805829783) (lf 1008922874092453972) (lf 10805829783) (lf 10805829783)) (node (lf 11584825526706189451290) (lf 7084360466799689891884) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 14832738461) (lf 1103500666699710496) (lf 14832738461) (lf 14832738461)) (node (lf 3522869) (lf 6272631660065350516762) (lf 3522869) (lf 3522869)))) (node (node (node (lf 756683911430455428) (lf 3449251) (lf 7969930279830390702118) (lf 756683911430455428)) (node (lf 3288670217) (lf 112162400469046) (lf 3288670217) (lf 3288670217)) (node (lf 5973352457) (lf 8634031088580233429044) (lf 5973352457) (lf 5973352457)) (node (lf 1630363545429098570) (lf 8191147077034557440008) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 3288473609) (lf 774704900767711239) (lf 1044957173836922968) (lf 3288473609)) (node (lf 1433647) (lf 9150341751067296202780) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 8855392020763685584954) (lf 16040714439) (lf 16040714439)) (node (lf 2023651) (lf 7453205258689818394636) (lf 2023651) (lf 2023651))) (node (node (lf 1269787) (lf 918833285130780679) (lf 1269787) (lf 1269787)) (node (lf 33538661834789) (lf 9150638988642703196188) (lf 33538661834789) (lf 33538661834789)) (node (lf 122609976533143) (lf 9150639020528540401750) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211535) (lf 7305793440084505690132) (lf 3211535) (lf 3211535))) (node (node (lf 123708011454609) (lf 128649974808587) (lf 123708011454609) (lf 123708011454609)) (node (lf 35738356244535) (lf 9150404810258172526636) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332689952801) (lf 1103503967650562116) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162439) (lf 7453232291282698944544) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 7453232293481722200100) (lf 1335429)) (node (lf 1351717) (lf 117658213859356) (lf 1351717) (lf 1351717)) (node (lf 12953452704) (lf 954857685714108460) (lf 12953452704) (lf 12953452704)) (node (lf 1013431976446263456) (lf 7231790284410349322248) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 95117487743109) (lf 123154362793995) (lf 972874282441359408) (lf 95117487743109)) (node (lf 90067113590792198824411146) (lf 123158187999296) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921925) (lf 7896044233139708969014) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 7674755336560062316552) (lf 1957999) (lf 1957999))) (node (node (lf 3422740499) (lf 1080949679992307723) (lf 3422740499) (lf 3422740499)) (node (lf 62126769446957) (lf 810733701544968220) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839167571) (lf 954868680830386240) (lf 5839167571) (lf 5839167571)) (node (lf 974903) (lf 7453277316283856453644) (lf 974903) (lf 974903))) (node (node (lf 10478020867438799962132) (lf 918834388870463542) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 100617327796375) (lf 8633895973994342301736) (lf 100617327796375) (lf 100617327796375)) (node (lf 136904298930391) (lf 1103469879031496716) (lf 136904298930391) (lf 136904298930391)) (node (lf 3490077) (lf 6494001593950499291158) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483101701) (lf 3424613) (lf 8191147092427720228900) (lf 2483101701)) (node (lf 774711505958748292) (lf 128654135607336) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5704884293) (lf 8264961099116549947444) (lf 5704884293) (lf 5704884293)) (node (lf 15638225095) (lf 6125057697579801018376) (lf 15638225095) (lf 15638225095))) (node (node (lf 647185) (lf 12214951990) (lf 999907975236206654) (lf 647185)) (node (lf 26941055131685) (lf 131955623329876) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724033677) (lf 8265096208204882935862) (lf 114912724033677) (lf 114912724033677)) (node (lf 202317723713584) (lf 6493920523659648335884) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10182981059645083369476) (lf 810742494416699399) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 106114751766673) (lf 837755299309240348) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544308434414017740820) (lf 8634031101774372962380) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 25502318652) (lf 1044949472155140108) (lf 25502318652) (lf 25502318652))) (node (node (lf 1302559) (lf 1053947874981527616) (lf 1302559) (lf 1302559)) (node (lf 8120606761) (lf 8855392010868080934952) (lf 8120606761) (lf 8120606761)) (node (lf 122060556288154) (lf 1103490770289606676) (lf 122060556288154) (lf 122060556288154)) (node (lf 3375405) (lf 7674737329858134196246) (lf 3375405) (lf 3375405)))) (node (node (node (lf 73735) (lf 3457393) (lf 891803990382592038) (lf 73735)) (node (lf 12282355879) (lf 102266661453876) (lf 12282355879) (lf 12282355879)) (node (lf 14430036163) (lf 864790091213045812) (lf 14430036163) (lf 14430036163)) (node (lf 1108016365787955366) (lf 7969741112153366380552) (lf 1108016365787955366) (lf 1108016365787955366))) (node (node (lf 1433735) (lf 15033171979) (lf 7969930296323065118788) (lf 1433735)) (node (lf 130304007577771) (lf 136355548954736) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731147) (lf 7527136375461634375738) (lf 7449731147) (lf 7449731147)) (node (lf 1085498367650955440) (lf 7674521151578461880332) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10256777031044682629126) (lf 1053936877918584843) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3959873587) (lf 8265096193911231774748) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 9150593983432754987092) (lf 52232641372183) (lf 52232641372183)) (node (lf 3482023) (lf 7674566191972782178324) (lf 3482023) (lf 3482023))) (node (node (lf 14966579351) (lf 1053958870097805396) (lf 14966579351) (lf 14966579351)) (node (lf 12550750362) (lf 8264952087519248678956) (lf 12550750362) (lf 12550750362)) (node (lf 6510338079) (lf 792723702222815268) (lf 6510338079) (lf 6510338079)) (node (lf 3391803) (lf 7231889373497756303386) (lf 3391803) (lf 3391803)))) (node (node (node (lf 92368641532038) (lf 3219847) (lf 1044953871946547238) (lf 92368641532038)) (node (lf 97318121824393) (lf 12214632502) (lf 97318121824393) (lf 97318121824393)) (node (lf 1663051) (lf 963869283015376948) (lf 1663051) (lf 1663051)) (node (lf 131407546245323) (lf 891787497708175368) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 5436219409) (lf 810733698323546123) (lf 5436219409) (lf 5436219409)) (node (lf 7449485359) (lf 7084324429206577840156) (lf 7449485359) (lf 7449485359)) (node (lf 7583965263) (lf 8855446063959214129210) (lf 7583965263) (lf 7583965263)) (node (lf 1859763) (lf 7231862344203410636812) (lf 1859763) (lf 1859763))) (node (node (lf 10671595675) (lf 963869285364187188) (lf 10671595675) (lf 10671595675)) (node (lf 33538661720085) (lf 7822194198753371848744) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076770979996205891734) (lf 8855491120846208843872) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326223) (lf 1044942875622146068) (lf 3326223) (lf 3326223))) (node (node (lf 8265006124671624773776) (lf 136347495727115) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 4228341815) (lf 8264979109117012951084) (lf 4228341815) (lf 4228341815)) (node (lf 1585320401457250336) (lf 134705745363024) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3293511) (lf 7969786161343779700768) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 548869) (lf 3490121) (lf 7674728328156437577760) (lf 548869)) (node (lf 2885984291) (lf 1117021359777448042) (lf 2885984291) (lf 2885984291)) (node (lf 4362592305) (lf 7527136367765052981292) (lf 4362592305) (lf 4362592305)) (node (lf 123710025212065) (lf 134706148212846) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 352267) (lf 3473789) (lf 127554757836842) (lf 352267)) (node (lf 128104447385737) (lf 112162668904506) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893214411) (lf 8634085131775761973300) (lf 13893214411) (lf 13893214411)) (node (lf 1071986469458690218) (lf 1071931485487349768) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 10805715081) (lf 918820090991050759) (lf 10805715081) (lf 10805715081)) (node (lf 7449468967) (lf 774704904525938716) (lf 7449468967) (lf 7449468967)) (node (lf 7584096337) (lf 9150639005135377612858) (lf 7584096337) (lf 7584096337)) (node (lf 958565) (lf 1044925282898968588) (lf 958565) (lf 958565))) (node (node (lf 12550660251) (lf 98965107015732) (lf 12550660251) (lf 12550660251)) (node (lf 1098977826827436180) (lf 7084360464600666636328) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5973401685) (lf 1117024657037197412) (lf 5973401685) (lf 5973401685)) (node (lf 3227927) (lf 1044949472692011028) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597575) (lf 3408215) (lf 7453250307880231714852) (lf 1597575)) (node (lf 55528894341157) (lf 136349911810076) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713411) (lf 1008900881242652716) (lf 13624713411) (lf 13624713411)) (node (lf 6778806307) (lf 6124994647185017716744) (lf 6778806307) (lf 6778806307))) (node (node (lf 112711552835717) (lf 10470121500) (lf 7674728336952530599984) (lf 112711552835717)) (node (lf 129204361732267) (lf 116561923440716) (lf 129204361732267) (lf 129204361732267)) (node (lf 1495239061920104460) (lf 7822284278442500816950) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 13503521126143666798638) (lf 8781587002582412951560) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 10403111059) (lf 810740295393411083) (lf 10403111059) (lf 10403111059)) (node (lf 91882494649641645491191824) (lf 7084369465202851627036) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1761491) (lf 963875880085143616) (lf 1761491) (lf 1761491)) (node (lf 2023639) (lf 936825693676224524) (lf 2023639) (lf 2023639))) (node (node (lf 88521223397517) (lf 100062269456395) (lf 88521223397517) (lf 88521223397517)) (node (lf 1107986125593821334) (lf 8855274917277769089064) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136354006221012) (lf 1103496267310956556) (lf 136354006221012) (lf 136354006221012)) (node (lf 3293473) (lf 7231916392896497319958) (lf 3293473) (lf 3293473)))) (node (node (node (lf 9463472261) (lf 3391851) (lf 7674728330355460833316) (lf 9463472261)) (node (lf 88858040197222780681601030) (lf 102266124582956) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117111747289221) (lf 7527109350565335220276) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577798343) (lf 7674584199774221926408) (lf 16577798343) (lf 16577798343))) (node (node (lf 647215) (lf 12886040640) (lf 127556905418814) (lf 647215)) (node (lf 33538124898317) (lf 131955757547606) (lf 33538124898317) (lf 33538124898317)) (node (lf 8707800064226900869260) (lf 8265105215404137693238) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507192107185) (lf 7674512144379207122956) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117108525670533) (lf 864785690750451723) (lf 117108525670533) (lf 117108525670533)) (node (lf 132503030800529) (lf 7822284264148849655836) (lf 132503030800529) (lf 132503030800529)) (node (lf 117112149942421) (lf 9150593979034708475980) (lf 117112149942421) (lf 117112149942421)) (node (lf 7449862207) (lf 6125012668180596998164) (lf 7449862207) (lf 7449862207))) (node (node (lf 2080595991) (lf 112156897542155) (lf 2080595991) (lf 2080595991)) (node (lf 1405189058732654632) (lf 1008898682219397160) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 1810637) (lf 1103512760522489876) (lf 1810637) (lf 1810637)) (node (lf 3178801) (lf 1044953870872805398) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1237127) (lf 3391859) (lf 1071947978161766438) (lf 1237127)) (node (lf 22542605918217) (lf 123157382692916) (lf 22542605918217) (lf 22542605918217)) (node (lf 4765294601) (lf 8265060178308352278580) (lf 4765294601) (lf 4765294601)) (node (lf 16712081641) (lf 7674611221371986198536) (lf 16712081641) (lf 16712081641))) (node (node (lf 7600842271574581133446) (lf 15704342539) (lf 7969930297422576746566) (lf 7600842271574581133446)) (node (lf 130304007577741) (lf 7084306414808068325404) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448519) (lf 8633941019886220738618) (lf 14027448519) (lf 14027448519)) (node (lf 811059) (lf 7305604284502109274124) (lf 811059) (lf 811059))) (node (node (lf 118209782145171) (lf 819754097288069172) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550856883) (lf 8634040082585348653084) (lf 12550856883) (lf 12550856883)) (node (lf 122610110881943) (lf 9150639019429028773972) (lf 122610110881943) (lf 122610110881943)) (node (lf 3260681) (lf 7453223277486374420500) (lf 3260681) (lf 3260681))) (node (node (lf 10625756967207516225552) (lf 1117009265149542484) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4094124061) (lf 6863008545114027376684) (lf 4094124061) (lf 4094124061)) (node (lf 123710025162911) (lf 134705745100848) (lf 123710025162911) (lf 123710025162911)) (node (lf 3162431) (lf 999883785980330010) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 286739) (lf 3342667) (lf 1044943975939096608) (lf 286739)) (node (lf 12013838499) (lf 94568469331996) (lf 12013838499) (lf 12013838499)) (node (lf 4362575905) (lf 864785693166534700) (lf 4362575905) (lf 4362575905)) (node (lf 123709890961617) (lf 6272523563778688778248) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1400971) (lf 3383707) (lf 7674737340853250474026) (lf 1400971)) (node (lf 8560081976655523119240) (lf 12483067962) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15772262603) (lf 1080962874132430900) (lf 15772262603) (lf 15772262603)) (node (lf 16175177963) (lf 7969876220142187741192) (lf 16175177963) (lf 16175177963))) (node (node (lf 14027071633) (lf 954848888546885643) (lf 14027071633) (lf 14027071633)) (node (lf 16040468655) (lf 6715425576528734748700) (lf 16040468655) (lf 16040468655)) (node (lf 132505178579089) (lf 8265060184905422045248) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007253) (lf 7305676342096147333132) (lf 2007253) (lf 2007253))) (node (node (lf 18143888236565) (lf 1053941275965161483) (lf 18143888236565) (lf 18143888236565)) (node (lf 3691405335) (lf 8264952085320225423400) (lf 3691405335) (lf 3691405335)) (node (lf 8120901719) (lf 1103500665089097736) (lf 8120901719) (lf 8120901719)) (node (lf 3195163) (lf 8191048005539336503318) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335443) (lf 3408225) (lf 1044928583044513828) (lf 1335443)) (node (lf 99517145063587) (lf 102265856147496) (lf 99517145063587) (lf 99517145063587)) (node (lf 14161600707) (lf 1080958476085919788) (lf 14161600707) (lf 14161600707)) (node (lf 15772442819) (lf 7305586267904576503816) (lf 15772442819) (lf 15772442819))) (node (node (lf 7527046280383705464964) (lf 11543830572) (lf 1044953872617635888) (lf 7527046280383705464964)) (node (lf 129205167022243) (lf 128656551526476) (lf 129205167022243) (lf 129205167022243)) (node (lf 130306155323595) (lf 8633941017687197483062) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175194287) (lf 1071984263790706696) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161240211) (lf 864783491727163403) (lf 14161240211) (lf 14161240211)) (node (lf 132503030849709) (lf 8633895967397272535068) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728659) (lf 8634085138372831739968) (lf 1728659) (lf 1728659)) (node (lf 1693419988264583256) (lf 1044942875085275148) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 121506840682645) (lf 864793387331960843) (lf 121506840682645) (lf 121506840682645)) (node (lf 3691421737) (lf 8633941009990616088616) (lf 3691421737) (lf 3691421737)) (node (lf 14832787659) (lf 1103512759985618956) (lf 14832787659) (lf 14832787659)) (node (lf 3260711) (lf 999881586957074454) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000375941) (lf 3539307) (lf 792724798043455526) (lf 10000375941)) (node (lf 100616656707747) (lf 117659287601196) (lf 100616656707747) (lf 100616656707747)) (node (lf 116561454579844) (lf 8633913994989921583156) (lf 116561454579844) (lf 116561454579844)) (node (lf 16040878247) (lf 6272640657369000624136) (lf 16040878247) (lf 16040878247))) (node (node (lf 1302673) (lf 14227767307) (lf 1071971067906097214) (lf 1302673)) (node (lf 11068316686594672508964) (lf 131956428636256) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 1695823) (lf 8855446061760190873654) (lf 1695823) (lf 1695823)) (node (lf 132507057856721) (lf 8781316788803793485836) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 954848892909928580) (lf 954857684640038923) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8855234388183685070992) (lf 8633941003393546321948) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9003002018649834406084) (lf 9150639015030982262860) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 210014103650366) (lf 7305604288900155785236) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 6375596055) (lf 1117004867103031372) (lf 6375596055) (lf 6375596055)) (node (lf 11584834534455804051498) (lf 1116985074618499112) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 15101304989) (lf 765696606900404250) (lf 15101304989) (lf 15101304989)) (node (lf 3391797) (lf 7231844337501482516506) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2751602697) (lf 3375481) (lf 1044942876830105638) (lf 2751602697)) (node (lf 3288670245) (lf 136351522422836) (lf 3288670245) (lf 3288670245)) (node (lf 5973352517) (lf 9150503893848021368884) (lf 5973352517) (lf 5973352517)) (node (lf 136355549880488) (lf 7305703361494888349704) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 3288473613) (lf 16644104312) (lf 7969930299621600002122) (lf 3288473613)) (node (lf 1062946280693907596) (lf 756690506016423964) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966972619) (lf 8265096210403906191418) (lf 14966972619) (lf 14966972619)) (node (lf 2007267) (lf 720652910354235404) (lf 2007267) (lf 2007267))) (node (node (lf 963870385950048390) (lf 864790088797028359) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12550824083) (lf 1053928081826021404) (lf 12550824083) (lf 12550824083)) (node (lf 122609976631495) (lf 9150593984532266614870) (lf 122609976631495) (lf 122609976631495)) (node (lf 3244301) (lf 7453250299084138692628) (lf 3244301) (lf 3244301))) (node (node (lf 106113677893777) (lf 1053965465221333003) (lf 106113677893777) (lf 106113677893777)) (node (lf 4094074925) (lf 8264961094718503436332) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 118755108257854) (lf 1843297) (lf 1843297)) (node (lf 3408193) (lf 6272631663363885400096) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1106053) (lf 3457357) (lf 6272640672762163413028) (lf 1106053)) (node (lf 15235080355) (lf 105563585773596) (lf 15235080355) (lf 15235080355)) (node (lf 1581232) (lf 8633995055385167888428) (lf 1581232) (lf 1581232)) (node (lf 1013431976714764496) (lf 7674476113383164837896) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 80999653353768227677749252) (lf 3506559) (lf 1044953872214982698) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 112163071557696) (lf 1400875) (lf 1400875)) (node (lf 15772246211) (lf 7084387493895012302902) (lf 15772246211) (lf 15772246211)) (node (lf 16175177901) (lf 7969885227341442498568) (lf 16175177901) (lf 16175177901))) (node (node (lf 1543675923) (lf 85768618082315) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 7822230220953321111580) (lf 1450033) (lf 1450033)) (node (lf 1080987069898670224) (lf 9150503900445091135552) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8121147479) (lf 8191120057635816423436) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143888187405) (lf 1116991672695062580) (lf 18143888187405) (lf 18143888187405)) (node (lf 7986405415) (lf 7822239234749645635624) (lf 7986405415) (lf 7986405415)) (node (lf 8120967257) (lf 1103463281961631756) (lf 8120967257) (lf 8120967257)) (node (lf 3375389) (lf 6493992586751244533782) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3514795) (lf 7453277329477995986980) (lf 1089541)) (node (lf 99517145063557) (lf 117659019165736) (lf 99517145063557) (lf 99517145063557)) (node (lf 8338874188302428700867) (lf 6863008549512073887796) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13134604253569890156580) (lf 6051225685288554807304) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 139271) (lf 12214255623) (lf 127556502716478) (lf 139271)) (node (lf 8633913990596238000266) (lf 123159530176596) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130305886871693) (lf 918834386253217846) (lf 130305886871693) (lf 130305886871693)) (node (lf 1974385) (lf 6051198665889813790732) (lf 1974385) (lf 1974385))) (node (node (lf 29139004465157) (lf 1053934681110429736) (lf 29139004465157) (lf 29139004465157)) (node (lf 106114751766697) (lf 7527109337371195686940) (lf 106114751766697) (lf 106114751766697)) (node (lf 12544308436063486623812) (lf 1116998268758032448) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 136905708437720) (lf 8191264172823892541452) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 990879889489084556) (lf 1116994970222805003) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8120623145) (lf 8855355982071061905448) (lf 8120623145) (lf 8120623145)) (node (lf 14161633435) (lf 1103478675661520916) (lf 14161633435) (lf 14161633435)) (node (lf 3195179) (lf 7453367393773962166294) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221666949) (lf 3375473) (lf 7674638259462424887334) (lf 13221666949)) (node (lf 12282306727) (lf 131952938975276) (lf 12282306727) (lf 12282306727)) (node (lf 12027664488512300269574) (lf 7822284277342989189172) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040648871) (lf 7305658325498614562824) (lf 16040648871) (lf 16040648871))) (node (node (lf 1433739) (lf 14362435670) (lf 7674737355146901635140) (lf 1433739)) (node (lf 11068316686594672459788) (lf 16643981412) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 7449747535) (lf 1116992771199893558) (lf 7449747535) (lf 7449747535)) (node (lf 1085498367919587536) (lf 6493929530858903093260) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 954862087519248516) (lf 1008900883859898412) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1466419) (lf 8633995046589074866204) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834291348) (lf 8634040113371674230868) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3252619) (lf 720657308400746516) (lf 3252619) (lf 3252619))) (node (node (lf 14966595743) (lf 116557293060180) (lf 14966595743) (lf 14966595743)) (node (lf 102816351084699) (lf 7527082324569524437036) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 1103503965234642976) (lf 1826911) (lf 1826911)) (node (lf 3408183) (lf 7453223280784909303834) (lf 3408183) (lf 3408183)))) (node (node (node (lf 79174032212100) (lf 3473785) (lf 8191291208715307974694) (lf 79174032212100)) (node (lf 97318121824421) (lf 116560447045686) (lf 97318121824421) (lf 97318121824421)) (node (lf 1477229061658427460) (lf 8855392017465150701620) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 1630363545429098538) (lf 1044931879700398088) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 5435957257) (lf 774704900767711243) (lf 1071984269159415896) (lf 5435957257)) (node (lf 3288719403) (lf 6641602571436743295004) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 9150539925943575281722) (lf 16040845519) (lf 16040845519)) (node (lf 2023635) (lf 7674566187574735667212) (lf 2023635) (lf 2023635))) (node (node (lf 85231410240267290920763402) (lf 918833285130780683) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094074917) (lf 6641602578033813061672) (lf 4094074917) (lf 4094074917)) (node (lf 9076798002144061571270) (lf 1053965465221365856) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3244303) (lf 7453367392674450538516) (lf 3244303) (lf 3244303))) (node (node (lf 864779649745649808) (lf 131948912345099) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 4362592315) (lf 7084387488397454164012) (lf 4362592315) (lf 4362592315)) (node (lf 53332287299617) (lf 134705745264708) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211591) (lf 1044926383752790048) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 7674593222366639472676) (lf 1597573)) (node (lf 55528357404707) (lf 123155772080156) (lf 55528357404707) (lf 55528357404707)) (node (lf 4765294659) (lf 8634031084182186917932) (lf 4765294659) (lf 4765294659)) (node (lf 1013430876934635680) (lf 7305577260705321746440) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 95118293082253) (lf 9060515851) (lf 999895880608235568) (lf 95118293082253)) (node (lf 90068884478223274941366282) (lf 12885721152) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921869) (lf 8264979114614571089974) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211051) (lf 1044946173351772168) (lf 7584211051) (lf 7584211051))) (node (node (lf 10134659219) (lf 1116978478555529244) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446953) (lf 8633886960198017777692) (lf 62126769446953) (lf 62126769446953)) (node (lf 14430150867) (lf 8634031095177303195712) (lf 14430150867) (lf 14430150867)) (node (lf 7986667575) (lf 7969786150348663422988) (lf 7986667575) (lf 7986667575))) (node (node (lf 10478020867438799962124) (lf 954863185621057590) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 135801968320663) (lf 7084387486198430908456) (lf 135801968320663) (lf 135801968320663)) (node (lf 136904298930389) (lf 1103473177566429196) (lf 136904298930389) (lf 136904298930389)) (node (lf 3522845) (lf 7969741119849947774998) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3457381) (lf 1044931881579446308) (lf 4630585349)) (node (lf 810740302977712260) (lf 131952670539816) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 6778626117) (lf 8633895980591412068404) (lf 6778626117) (lf 6778626117)) (node (lf 15638225063) (lf 6493992579054663139336) (lf 15638225063) (lf 15638225063))) (node (node (lf 253963) (lf 12483354682) (lf 127556636950590) (lf 253963)) (node (lf 33538393350187) (lf 136353669906516) (lf 33538393350187) (lf 33538393350187)) (node (lf 130306155323533) (lf 954863183272247350) (lf 130306155323533) (lf 130306155323533)) (node (lf 1657386792661942320) (lf 666609714825691148) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 99516339626131) (lf 810742494416699403) (lf 99516339626131) (lf 99516339626131)) (node (lf 132504104607917) (lf 8633913981795782049820) (lf 132504104607917) (lf 132504104607917)) (node (lf 12544308436063486509076) (lf 9150539935839179931724) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2007277) (lf 8191327223218675843084) (lf 2007277) (lf 2007277))) (node (node (lf 2214846491) (lf 1053947873035026443) (lf 2214846491) (lf 2214846491)) (node (lf 8120705065) (lf 9150539916047970631720) (lf 8120705065) (lf 8120705065)) (node (lf 120960373571738) (lf 1103496267847827476) (lf 120960373571738) (lf 120960373571738)) (node (lf 3440941) (lf 7674755344256643710998) (lf 3440941) (lf 3440941)))) (node (node (node (lf 188423) (lf 3482023) (lf 909818389160509478) (lf 188423)) (node (lf 6715398561535624495238) (lf 105565196386356) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14430101703) (lf 8633941016587685855284) (lf 14430101703) (lf 14430101703)) (node (lf 1071984269831225510) (lf 1044926382142177288) (lf 1071984269831225510) (lf 1071984269831225510))) (node (node (lf 1695879) (lf 15033524320) (lf 8191291225207982391364) (lf 1695879)) (node (lf 95119232770189) (lf 6346436651858344083484) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 7822284280641524072506) (lf 6375989319) (lf 6375989319)) (node (lf 1085497268139327664) (lf 6125012663782550487052) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10256777044238822162438) (lf 1080958476085461003) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12282405043) (lf 954848889621086236) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151174) (lf 1053958868151599188) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3514795) (lf 7969714097152671875092) (lf 3514795) (lf 3514795))) (node (node (lf 1318945) (lf 1053958868151468043) (lf 1318945) (lf 1318945)) (node (lf 102816283967642) (lf 810742497637990444) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101321431) (lf 134705745002532) (lf 15101321431) (lf 15101321431)) (node (lf 3440955) (lf 7305676349792728727578) (lf 3440955) (lf 3440955)))) (node (node (node (lf 92368641532036) (lf 3375485) (lf 1071984265803972646) (lf 92368641532036)) (node (lf 128104984289447) (lf 128655075131446) (lf 128104984289447) (lf 128104984289447)) (node (lf 12175202411205714526218) (lf 8634040095779488186420) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 130307900137643) (lf 936823494652968968) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 9731940489) (lf 810733704162213916) (lf 9731940489) (lf 9731940489)) (node (lf 3154468903) (lf 7527046286976412385308) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192783) (lf 1053944574500438074) (lf 62128917192783) (lf 62128917192783)) (node (lf 1728691) (lf 7305649320498383061004) (lf 1728691) (lf 1728691))) (node (node (lf 102814874558611) (lf 1008905281637974068) (lf 102814874558611) (lf 102814874558611)) (node (lf 93091568025196665124454420) (lf 774711501595705384) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061472918) (lf 9150639026026098540640) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3195157) (lf 7674737328758622568468) (lf 3195157) (lf 3195157))) (node (node (lf 1008911880453079184) (lf 136348770959460) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 96111964126363120197550110) (lf 837764095402262572) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12986944728738332016672) (lf 1103512764549021776) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3342663) (lf 8191147090228696973344) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p38474 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e2064c7790191493e1db8ceaa367044427380e68f0f04443b5c4e901cd02663b580988eef0a2403c407f809a0a2403f477380ba032402e87730eee21ec43687630f0e46cc038524d8c1615f23d1c7a303cd48fe211923ea39b4734064487d85fe46a23fbc7f7101321f4404524b811e0c2c07352498682039a923c10d03f1473e06491cf02b94916034830d01cd490e1cc87b0a35f46bc064477d8efa0322920c05d02b948fe3398482a47b1dcc064523b868a106a91cc0c90eee21b43d6824890cf220c43386eaa46f03d43d8523580ba099c01e8070a4670f341ff52318eca1f2a917c0f304d60be43d851b788160ca23d8c05d23b620ac3d88247001e00148db51db80ba1da43c591daa39b473412551bf8daa0d3a8ddc0c92376079a3a9c015019246fc3a947bb90561eea916c56b0cc948ae03381dd0ace05b23ffc7ed0ffd1dae3b580c88eeb1dd40645229a3fe078a913c0cf0695056e08d815a853b0f3414e519f80d2467a912c0870539488e44887dd91061f72910c05d01e607040f1815b0f47474c3d1521f8b0618623b8c7bb10561dc28f6c08b02060b8c8f6521d94d6486e55d8139144548660ef8418a42f0c3412f4075819e036c03a52158d3a19923afc75f1045467e186919e90e721d4439477b8ef6032240ec8831039484e38d85d90e99484612b83a2a41f1f6c20e51a1808e03fc03b519586ba0ff41e847db820246823b0c7610fb52236447888d23294836025807aa41713ac0735209809201ea8f1c0ff23c5481e14f80c9237e1eda3dac87b0f69455e0259156a40b08241265203819247348d4520190da1eb28ffc7a30ecb21b43b251fd80be03248e78162a3f71f1c19451f9911e1f6a192c7b723b20c928d2d1a506494476375873d223a21928fbd1f30e9947d6382919523e71cf488e888ca3e3442441c51efa28218d2442c8850e7947b602880aaa3bf021c030820923be0a7c3d591eb90fa1eda8e6d1cd0f5947a60f9841ca3cf01848ef51e5887e450a3b5c77310f61daa8f1c08b008e02aa8f0c77701911fe643687f8a3bf082412451dd8846157422b47cd809244ea3abc05f0f991d4602f80f504ea03243b987770ea21d5c3b1878723b701c4001815aa25f012c8974327864e03223b6c09706421db48ecc87d0f9101d60248074a3af0124083807ea3ab024427280e68f9b1f3406451d390da1e1a8e8c69f147d473e3c391cd90da1dda3e6c7792296056a193c77b064e1d663ac87cca343022c0d691a08f0721ec3c151a380e203248d187628f2721443c951cb86f628aa8d9c26104be0e2c0ad47a9a3661ea28e4c1c702b5471e2088320a38b21ec3d451c380ca01d23c7c87d0f1d4706080841c8feb21ec3fa51bf90fa1dd28dec0f9237946be8d7877aa37b078c06491bba3461e828dcc11f02d51e263c488510f5d46de0ad8071236b1e0c8d9c87b0ec51dfe43e877ea363017c0ad51af848e46b63ac87b0a3572244423c883108d090e3d880c90eb21dea11dc23b003a090a8d4c209048d469e19091a581921f1c8d1c87b0ee5468602780aaa33f082c12f407b80ca01ea42ec6bd0ebb1d7442e519d8e2a1d2c885d10b0e5d449e0269126a337163c527519989e6185a8b0c5970a0e458239bc70f0b361cda10bc215042e1c028b6c5d522d91d7e3af8878a32f1c3c3a151958e2a1d328c9c72f0e0a1d6c43847cf91061f3a440c71111011d863b0887f90fe1cf28c8c66d0695463e283913fa30e17e2440c35f070917f639e85fd227e22028c6c69f21e5462e392917ca31317ec8c3c82f0eb71d6c440873c8e671c343995185841e00d28c0c70d0a3e166c8c051838e3a1d328c0c1490aa144fe441882e8fa31cf489f87d0a2ff171c3a1517d8e1a1cda434c8690dd545ee3cc881f90ea207a8bcc70d0cce1c8439a47338cce1cca8bbc1f30c3d20964478824a2eb0f6c1ee836d056545ce43a87d0a2e3106c8b7c349066a039a8b6c1ef014206da8b5c6ef223d45a618882b2a2cf1a448b2c5c7091e130a8b1c7490d7622344478856a2c31cbc8afc5f90a3321cc43a88308a2314440698518a2bb1c242c3851d0a6d456e00d8031089545662ba856f0261455e032828700f545562e6841703f50e0e38883828fcf21ec3f3515381a6038c0fc515188d23a6a8a7c06b0e4e11828a6c7fb229721443c451498c7a191c380514786c20e0a8a2c0d901be00d28a1c7070c72450639e883d227f21d4442420f841e0844380513d80d613b42304f898b9a13227c0c6f50df615ea7a2cf891e8a156c7c0513b820e01de03280768403047c0a741fb8402033c0fd51398d321d0a39dc70d0e7544de306913589d2145a899c66f0e421cda898c06502120a0c03c512f80ca0a1c03c457f821a0d422bcc57f0dee15e2896c6130e8544ae30287428c0f075c0fc86070e8544a6393857aa24f01940858078a24b01940858076a247139c23051218d321bc488fc5d50e854476447887ea2370c4c15a511984260ac288bc8711077220c41d5115859e444e39e87c110be221a888c6f1221f1a64886c5cd0e85442e4379109911e2232883c6fb0dee198432d831504bd441688283e107da2d02882cb5107ce33a2881c5230a4a00d2880c31d0d8143fe1ae83f521fb0f841e74d258b1e165c69250fb863a0b3a397c7050e5d43e628185071a8d) (ReplayFast.packedGroup 6 0x13e430052498a4216e2197c32f24914c7e3768742a43f077c90f531d8de21d0a98dc1f103d6039a98cc149070d4c5e18e82d2a62b1f043f0531382720682988c7c505a94c3e33e8742a61b0cfc20d479787aa47e43cb530b855a1a1a984c87f06b647e41ea5307855a0f62982c36107b14c0e1ad83d4a603083415952ff8112020c97a52fd8112021c97852fb82920e2297cc87310914bde19b8416a5eb141425352f383c2067a978c6230cf54bbe0a48550a5db1a4c3a152eb810a0224041819b094e1e6e40b879aa5d301843fe87f9235a478400582489fcf022c08080e69f1f171c2df4f8d9f1a071c9744f8d9f1e3e340e78fe69f1f07340e481d11f1d4ab608792aca5d3072c0e48fae9f4b07440e78fa48ed7075c087876aa29b017c2ae8883229a058a973c2fb08160ffa972c6290d094b8e17d840b25c31dec3f483fea5bf173c0dd52dd808e02b296dc5e90a4e16e296cc1d9024e062a96bc699099546fe14291bea5ab0e4c8d852d3825a0d840c5407f821201fa968c40b038648a2967c5270b86177c2dc52cd8242074c0d2818aa59708ec11e836307090a7e15e8207053d4b261a780e50a2949f602b927ca35f02140308305039246ba3dcc2ff04120f341cc87b8a58f1b4414852698c6249a2326c64d0ca61c023edc10d0fb606b402782e705c602b495291978ba2465a962c5d30e854b0e218842f0e01223e084888ea583054c2e981b6a57f147c2a747b98f720a828d9d1b300e11ea610292350f52091a95ec35f07054aee3e8837ea57307740b552b78d221a2a95ac39523614ace00c80768d970c3c365834ea56309848e1525580ce4952957c6d30e854ab630681fca55717443a152a9879a07240bb52a7870a08fa952c14f02ae048c1c152a38d6a4a86314868aa53f042403b529d8ab205b294dc6950e854a660b6803108c14a5e260844e8f03006c03b476f8ec20f3a09dc42508c1025e04b813b0f021dba94ac68f0d1547fe8ff81e4a52713cc2304325864a21f2948c7d90f5d010e1628042a51f17442a8528d89ce144a945c6cf0e854a26212856508c14a1e212844aa50b00cc2265283841e08f2940c70d0e8549fe2ae8162a4fb152c22751b7841e09023dcd1b70f710c963d787d907810a7e17b8325053d49ee8a08636a4f300bc0948385048149de212844ca4eb109422747718d260bba021c043040e025c3b8829ea483012c8e15155812e45543b7523f821e07e2260c42b08521c02174c05105d21304057523d85d21d0a91cc071236a4722917d1f30e91481641a85f8a3bf043c28951dd903221aa8e6c04b00ed46de900887ca3671d8c8e2824a87531cac1d143a187421be41d451558eca01c23b9c0690ee51db6041876c8133020c04c515180c248e287dc0612399223e0248076853b021c14e488b85f646da444c089247d221e03192049107136c8ee487b8baa455203cc06500f11dde035877690eb01ac8d9486d83824902434c1c1245d217e17f91de90ab11d48a8407180ba01c231bc7070c6d05de0428176848f0184123429f810e0a7a0bcc08502f1025e041809689030224240445780c6115a126c06104990926030824884970184125416380be058a0aec05f02b9057e02f815e82c3017c0b0447f811211fa429c50509490dfe385837e8a771c2429d453f8e1214fa29ec7090a7914e638485388543021c15044838112120a29bc7090a6d21461f590fa8c731c1c31c46338e0e18ca31ac7070c6920f643a8868900721d4401483790ea20f2409c8831025005643680148f0321b43c047f390f648f23f2c7f30fc91f563f987d48f8b1fcc3e2479f8fe61e7a41ac837106920a641b8828904720dc4114819906e2062403c837100d1e7641b879c9097217c425481790be205a402c85f100920fe42f883e8eab223c3aa4845911e21123f6c7ed10a920ae41588528fb321443ec47a590a21e9239ec88b0e7921ae444873c90cb221c39e46eb90d61baa3aac8650dd500563aa8014a45303cc02e9228a4e70f340e4830107fd21f6030887ca393046c02f91c8a4e303fc02391c2a42f01a490b51818ba6460239bc7230e6d45a60479168a24701ac8915137821e44da059c08b016502be04580ae870f1c441c3425f80d2097a24cc09109310ae604782b88563023c15842b3811e0aca15ac08f056944660479118856f023c15b45518e1e15420b5c06702d505c6033817082e7019c0b9407d80ca01f2056c08b015902ae04580aa8163022c058416f80ce05ba0b6c06702d9155e38785568aa71c3c2a9454f8e1e153a2aac70f0aa90e16388838487131c441c447358e1a1cd239cc70d0e71062e046818a88c301ac23047338e421cca8a3c711228d44f6216913ca4df042c897526d809a44ea914d22900e149ae0ea91b980ce46e2934c62f0069499e34887428f83217c3e052658d320bb28ecc2fb01f2102c19047ad87221eb23dbd1d90f6d498e025913aa4c31a64261415b839201841cc815aa4bf075c30581f8a46f182c0fd523384d648da8d4c5270b7d1fae08785148fd320ac3f547ad860a01840e492330f5a46a23d8c3950f611eb63d6886d0fd1203e3f6880ea4bb0fdc5f3525b811a076c3c352598212470a92bc121006944c60259130a4ab07540735253841608f288dc08f2235494602691248ef3098c8d340798cd2)) (q (ReplayFast.packedGroup 6 0x36847c8511d8e124dbca06490b8b8e0f943a08edf0122023c4e187090a3a21ac88e88230c424e54345890a92f3023404885c10bae0f948be8edf12f24b0438389daa583160c43588351b9f14042fc4979a2fa160c386802900561c2428e911d10d618844118701272a14dc1b8813312f1272e06c80d50122023437b85ed0b8125e6435883510ca1f04048808d070a0e2437f821d0b82175c8c485f903be128c20e831705ad242e1f287090b8e21ac41a890b139604e414c89792582373aa06c51d0b0a4e5429b8133070a503409c843d1215503621e8978a817035406593df0b9250260fc8418a80f4dbc9ca4fe58b3a4db24c1c98311793d262e68f4893073b7c458898307ca02440468fe50b795016884874a9ddf0244045802d00321a44777508987fa42229fec3fd27a94fd63728389026614f24c1c8b127ea4ff42e18982a543024404792a0a7ff110c31949838b8e275448a835d07ca1c149ee808b011e271404a83b113064ffc4f882991daa0e4c9ea53ff8e820244047868b13da1bf42218383043a450a9fecfc911bd1bae048808f0d1627b431084430dd64fe64118536a7eb22c49fc88bd27ea229c045808d0ba606e40a483b111694fd69fe93ff11a2164c0ef93f5106a17eca00c5d72801500e2ea84c8a803024404685c90b794ffe045808d0b9206da9fec8bd1222164c38c93fca7f34fe445e51f58bae47d29fcc8b127fe500438283e510fe442438c93f8a8031c14472835d0e323b7c1f2873d0f8a21fc048808d13c20a6431187550a363e3c4e18417012a0c5c16953ff9162164c9fa882327fe1b8c38c8537088226a27c8c3e50ec23e429ffc59327fb0f948c953fb90e21cba9fcc091011e18a4346869d07fa1d2a9fbc345082d3e461ae818d07ca0a649ea83d507263b540c881f91f214fd61f2870510d5256e221895aa58302440468133031e0e142fd86ff0bae17027a4c69525813bbe22784ca9da33d2477783cd1da14fce41f87d2a7db022c047833f27d93f26045808d1f914fc609981b8a063172c2cc93449e3720ac3bd4efb8e7a1e7c0d04ed1811602347688eee93170b1415e8f1a92673bec1609030925324a41108227126524a6494822313154b06048808b0a1613227aac6230c693d260478f49258206440c98f54a5833d24045808f1d76063c7764fc98b9e07cc0db4edf812202342e28ede9f17229c45a813911a13d0e04580290032023496081b29dbf14842df4ed19dbe0e647a18f8b032e3b427a3c03900e118ee31d87009dbf022c0468fc91e8e065c76f53ef90ca1d7435d4dcf811e02341ea8dcf0ec14fb634b82eea7d70a641ea867727d3212c3f0485d90ba21927e5c865107e18ca7a4c08b011e02347708fcb032e3d229f3c84b0ced47ce8f9874aa7ab0f943b74fcd84660bc2777c08b011a3b8e77193d51eae064c7774ee39dc63f329f2d13108394f8e4118538a7c3145c2644fe58bae0ff48fa4f299fca400c0c88f28a7bf024404691a8a7bb00a406a816aa7b71d7c29c4eeb832e063c7754893907a224a9ecc0d90196145a9ebd32f11093d2e9b785369dc73d2c0cb8ee2a7ab063c0c88ebea7a746d48d853d184ee494a9e7c053015d2ec65dc843f17614f3637086e50abd1dbe14c876ea797086410d8700a79320bc2fd53c7810e0bdc3bd47f789b2108c22b87f70905473e30585eca1c7046c8e744db8112136c3f9500b860a07448f05009a01217c42fb900aa013438c2fa9008a78b17342598742a78704340eb80e6a7831b542738514a77f0c2c16c93bd841a0ac282cc0312746440c0a74e77a77a39dc1369058a77b09a413a8e5e911b223443753b180ce4ec29ddc52726614bbe2e785990a3e4bba9dcc6230c6d4ede24f849d1d814ed635e93b38eba21da9d8c06b0af14ebe08781011d8d4eb602a8152a75703440ff53a98d221a1a9d3c11702363aca8e7c05f239d4e9602c8034a74718ac3948700a743034c06886b48f6f0bdc19087b724494e7e35c832882e7076409381728f370fcc04a84ab0f3606829cec29707b10d561738103015d0d361aa80d10699422614c869f21114e6e1b383d8a733175405481baa72f2ce41f68cde9f3f0e4c7cf53958a3a161429c53918a3a4e429c9c835112d4e462c292130a72207c449538f8df20e129c6c5cb0e854e2e2e5854ea713149c2dd41578242062a0a8c157003605429c3c69f0e954e16425933ea70714842a753818b3e4da29bfc68f0e854df637b917ca6f718cc9bcc8371091114e02b844c8893112400f8452a6ef12c4288537590ca4dce3ae86c0a6e30414057536f904621aa9b6c72322f94dae40b84a6a6d317142908550a6cf123c967536586c20f7a9b1c81d107618cc3728536a6c314842aa43d387ee0f4a98bc083010e4c5a9afc361070d4c860549320a6bb0d841c2535b8b8e02a49acc18303714d5e43f88450cf14d563958580a6a71cac1d25351868a1b629a7c51f0aa54d3640f853ea697207c29b5349a2260b529a3c865109619ea9a2c51f0aa11ef642287bca6871c443a15341855a0f7a99fc69f0cf14cf61ed86f30e854cee0f98418a673171c24785b8a66f17249985335903a1764999c82f0bf14cc60c185baa65f207c29c532d8e224bb2995c79f0e794ca611992bca64f10e43195325828e1552991c84510fd4c860dd84cd03be) (q (ReplayFast.packedGroup 6 0xeec52e54df88864ee2a6ec3f107e62f92a6dc5cb0aa1529e56a8ab108862af2a4bc46b294d2156a428ea510aa3aaaa42d49729094e4609c9390a2ab00e48aa54d98c72275435e54d7840a0c1412352dd81fe4b72a6acaff160e110c58054d3850a0b64a68c20d0479533e29085baa99b076c0ab54cb8e021304a64c62d0069442e38a910b0e91531e2129122a98b164c8c95169842645a2a61c305072243ea8aac0eb22a95306083807ca97f03cc03854bd8d2218bc2468684a977173ca4854b9855a0bb2a5bc04d00ed52d60849454a96701f403d80d3003e1182a58c5d5037552be2e88554a95b20744178600a91f0814a475187a30e1802a55c06b00ce1bc438786ed0b021682a54c60f0e853c2604180891e11529e86d847121d152962e99344a94716ac2d485d10a3e1552718c4631c6152861cc8868a3ff47fc038549f853243fa3afc75f0e5d5206a408476a93b1bfc37c8580a937436c23990eaa933119c23690e4a92f11b423590f0a92b08248a851e785fe479aa3ac0df019a12eca3a85148f53099c3d454939d36119474854918d2e1d0aa47c26328a1523601380170e1e113aa45c54b21d9385e74e84a11c2d522606f80cd0d9e521e2578514a90b43a423a90ea8ff31fec3fc914b23c200240ae54838e22447aa40c80710f151fe40487aa9fa30c1492146638cc61bd432f4ef38ba24d12773cee71fa2064c7794ee7832e063c773547d8f0646c2a3dc7150e9151e62478684a8ef1a6405484cca8eb009c00b869508993ab606f80271d59438e0e390e2a8df089c31c4ead8d2a1a3c24c49a3a8de268a74cc3b311510fd61fa81e102723d5a45fc8bf28ea1cd474c8eaca8eb22fc333946aa8e7171c9a14e1f80d6387c7bac46b08e23dd270fc06b00ca387670f84631c3951c60ef9188a8df141c4d550ed804e005c2274ead80d60194876846b1d5951b63918734a8d7236c28388eaa8d3147429b4ea98e4601ac033851f0af93a6606f80db0e4617b2719c06b00ce01947548e330ab63a6245fc8bf1305515e126878902c523e606f80cd0a2645fc06f80cd0a2e1a5428948bf917e160c06f80db019a01a4032866b0cce22a428b94570e6e17b4751826d20ed1d3644b874c917f037c06d9467117251a439a86f90e4617b406d80cd00d2019c47c83fd117e0f6c20c818303f151a645c88db0b06230c1fc9183112f481444b54678e4a1cd2a32c017004a1a6412054638b921d0aa30c33f0479517e0a78388a8bb22e445483af1165516e2ea814ea8b301a4033835f074d515e46d88e1119a4ccea059332a8ab0a2403e52e783864b9aa29c40704d20ca2a28c2f922a1513e15c944d86ce0f6aa25c5c9037551261029447860e0922a22c04d00f5510e314868ca883289c50b83bb142150fe35886290cb5085e10b825ea87b02ac88f80aea877071c08d8162a87310d43805437824600741b1814ca86b0334065842700ae00d2a19c2ff049950c60e68162a85f171c24392da9e373c6c353542d8e2244e2a15c1f52853143430d468189e21a0421a8498a84f21944258674a84b05b41d5542394d2288409c8ab8a843228c46681391165507e52280951425507628f941b8e561c02a0cc5230899505e22094158c4618caa09c5cf0c35504621f8632a81f19d48d58748a81b1c54397540b8b22500622093628a671b942998636a7fb0fcc80d537b8e824b060db81b5009e02ba88ec48f0995419e31984a520c72064420501b812a3ece432881709553ebe39585769f231a7c3118f23a6f619d276ec36502860e1a768c6231072211433a4da1a3ba214a4f8c69901520bba4f3c0530165278642c841713b70c5c35e49d5906e216a4e7c0390131248e045808f066e230611982ea8dd71834289444b918222f422586eb1245272e7d9839520cd1bae7e486eb114d260e390917c8dd71bac7e4872122fa167c2e180290032053c9ee8091011a16f43058ed09247112c7e488bd1306036406b808f12ca248c4e58f490b9a282c76f8eef0d6a422450349cb939e02544ff89cf011600b400c8edf13ce114422183fd1e45112e4c1844b11e52716384835d27f9112ea05844a938741ac1ca8fb892f33e641ca901a92b7088c31c444b8896235a4abc6670e69254628186ba92231b4420b444b88965004488494b92963b7424e8ed89297127c2508fb8922322f42ac86eb27ba036406a85ed12211bae37589158e421cd2488c3fd11f33ebc1ca90628dd7035c015866b04bd112e2ac8091011a3b7c4e5873522fa160c37585bd0b7e175c28d86ff122a112c4ab88f912a2252c4ad83e70e12242e282913e88971cd48be891501b2032c045802d0032144c225890b122227544e180950a023cb421f89da921724541f2911d1215245606c80cb0122022c0168019089e131426586cf0a2d242e2c1890b01b2032c048808b005a00643338517089e1312485c70907ca271421e8f4a8dd715644e5917d0b063b7c45e871f06ba022c0168019011e1d042e3844b1216255c48a89d5138a10f404a87090a3a1bac786829913e125861a7841c92b7199c4b0490b8b8e15644e5917d0b063b7c45e890b11f225444a583e70e121474435882312b614da485c5c70e8215644e5917d0b063b7c38f835d27ba035406580910116023c1f2890b12f21bec37f868b223a24444f080950532) (ReplayFast.packedGroup 6 0x3c44385894912a6126c49880b3009e2492498c089010e02147f080831e2206a4492c37b1edd197e4f482d1033626bc385894f12a6022404191690cbe0344159801d041a1bac36881031e711bae04480830dd63c247808f1d04c6251c7b487bd820e3f7a375c9490936021404480ff016624940d487bc8cbf0b4438589490336253c4a9916913d226bc24d8089010624c432f86eb047619a479c465f810a020c0448ee903b645a436886c706160acc012821b249613cc32f46eb8106022478080851dd2076c78480811e3a098c7b48669051e019450086dd09d21bac4a34a0189ee0c4c07349478112020c7928f1d1dea106c205950d128d24c68b489490936021404480b1015e00740238051009e0acc18587bd124b3f647eb8e711fbe3da23dec18d0112020c04381a7140239c47ef8931124a3da43de4fdf8cd20a3a7b4c931044e2492738ce711c8a09ac81b4e7184c6099c7384a01a03a417c7b490551fea396413892d093d30b440cd870b1292253c4a9849b010a020c04384ef093200cc00f8427086a10b42da89e91dc23f747ef937108c63f8a4f4d169056e0acc18983db13631be433249af8e1625244a7895309361a6a4aec4f32511254e34b89f726464bf24a7c3ef11c6250e4a480890106243c8d98958921f252404480830d2e239e8d989f691c7280434b895c83370b440cd88e686fb14142fc419b83360b444718693135e175ca76874107c60fbca8089431362205c419818306fa253c29085bf0cfe0f721bed4ed121e252424d837d13d253fc28285f90b0a164c4a9936d12c527a63a081f30c3e06dc082937a936353b448786931292022404184a9136226fe221894e91c70b4438591dd05a225240418089095226c447188ce936302240418949095210e4a7692ff29fe27a4290938a935f53b44a4870b0112020c4d78865102e53e24d7c3e92a3a1a4c4df419b85a2066ca87951f13620fa41f189ae9363543ca8f94ed010a021c4d889bf135e1a4c1ad9503262a0f524d8d4ed262e239c34989b0a62f205ca8949b1a9da25243a0808901064bfc25484a729fe13e430b89e911c626c44a795150f824c5aa87c9490112020ca7c94ed2a02543aa81c083010e251ca8189baaa1f205ca8748e7a9da239aa8fd4ed0e82060c2dd85bd0dfe0f7c33f88e6aa3b0fa41f7894691c7110c471550d844e26ea0cdc2d129da25240cd94ff25fe205ca8695130e82546e0c195198b76545e37f83daaa275454a8986931369545638583e310c9544ea87951187c60fbc4a1550f8e162192a86d4ed0e165404432550b8df20f62a84c083010e26cca818942aa0f0cdc20d550187e20fbc48d869311ed4bae38588650f870fc41f788f683370b44a7689490e82021404480832a02185c30c84f903be043c0f984a710361e7c97587c30336246c1f8819e83370224041894909f2129c40d87c50f3e0214043869326d204cc0cd891711ee54161f79503844e0b52975c49b05a214c40a892eb0d2602c4a8181391149540e0448083010e3aec33f8ec4a5d7246c90d92eaaa0353b44f487c306fa238a487d50112b10df62c189490e16022404184430952205440b8837103e14fc29b853306fa21923e1c9490e8202140448083010e277c349894f13b20fbc11382d50f861e7440c84a709f2186c0ef81f3033e243a4f4c58329da252404480830b3e166447389e90d26140c21f84a7102a21cc41b86330c721b84113872f12c527a6044808313fa27a42818717094e1cbc4398814aa031a4c4fa54ff92920224041808713de1a4c4aa89eb29fb0fbca7dc22705aa26043e154eda9da25240448083109a2064a7cc503094d53de0f99412a6d7060ca6749c7a6d621924a4c9490e16271c34c86950d2225644fb89f507de4c8ca76c089010e4cfa427d2fd044e0fbc988884e8f7b0b543de92fc93930d9c1d14995844a18d24a4c99513921a4c34889489393265438589c90d3253b44ae54f58d82077c18b841c93931c2c4e494eda5fa188c424884b106e21941bb8634932b1c2c0418087044e0fbc9a442d185a253b449f899512ee1a444c4898f0e0e4bf43118849108a53d2a79c59f22f92656a76893f29e626541688989087e02240418503094e205441b88190e0e18e4164886aa9db022404186930d3253b2a7ac8370c6a0b2443f54f38112020ca7942d18112020c168899529e71a3c34a94ed931e25dc4c491b3a5fa21344c0c819087e12a2168c2d1131e53b4168898f108e216434f86bc85a31a444bb8989087e0b42431c81910c10b46349893f0106021c43182d307e623f41f589730d2225dc4c482d10e8202242548815103221cc41b88610c661b0437084f90a0a26043df81f31332187c2c1872e90c71a444bb87c510c6140c36047bf8cd62452168c92705a2263c3498691236624fc4c489770f7e088c41b94f1887e18e2168d4ed109e1f14a768849106e0b4449f8699131225dca77c62328210b464938083010e0b42a76d2fd131146ce04180870d2624fc168c98904460b4205dc6fd0cc100ee1ca826d022e00ec05d91b1018602e48d940bb807609b43c5914b235a1d9c12580bb00e153ae37f83a6a5a300ec96854e986c20f6a8cfc277233d476615e91d8a9cf08141328246a8670824a1954e587c60f8452f5397a72e0f841f38b46a9c70f841f38b48a9c3)))) (q (q (ReplayFast.packedGroup 6 0x7f26c7c31302aa02443a1870d0dda1ad436f80790c8619146e88dfb1d52039c0ec85810b42363c6f18dc1007637326e8cdd10bea37d24b7c96f1be53bd662783e7163d3bbe59183e718a53bb664a8c931dd34c8c99f4ee198c6317c62e940d0c464be433d4dff8a6a3e142f98f5c9bf7164c5374df38e8637b46fd87471bfd25be6f982db062625bc0e98ea91fcd25be18982bb12dd3aa6220898692df1d0c20d8dd31bda37946fd840b038603e417d86b512de1adc2ed83269be737cc3a14e7181e647fa3b6c11f24f103be077876c93170beca2947b184da1ec2499c98b126539961f293ea9c1f03f49cf49f580c2402a4f5c0f9238d27a60e7914c93cf0be491949c789f2525a4d7c6932971257ea4c949a92ab171c88e49538e1e50724a7c111278125260eb91ce928f04448df4943839a4b5214ec3010539222e07c888a9113136444448878606221a441c063110524762e4891c924b17149b5490f80b2534a473c5d528ed238e2e68eee909f07540b6481b87f2460a3dec5c927751dde0eb92ac8dd704243bb465f87c626ba1a3c59b1d510b4618891188337016422640bfa11e42342338e6681371a5c34786950102026c06989d30161026e34b868f0d2a020424c89d3003e02ca040c93101fe02ba023c0470d1e066c4fb82d11292020c04480870d2653f44af404783360b444718047010602244738948808f011c04180890136197c79b80811e4a1ab440d40818cbe011c04d808301123cdc168819b11c61d0439f87bd017e02049458f38817f020c04380891e221a5c8b480d1056600741068f01017e0d1c4a381ef2a3a1baa40dc7471e751ef6023809b0106022434b865f05a225243de881b09f2129c40b92ea8f7b020c02380870112026c788869722d20b4406882b3041a3c0405f83470f7a251a40dc08901063cdc040c08301123cd440d8f310d2e021c78882d101023c0411d820d0cd20acc189830b0db9020603580830112020479d87471e49206e041808701123c4434b916905a2206c780820d0482012c2358e149037115434b8089010602fc2358e1500ca0204334866281031a5c042808301123ba40438f1101021b1c18980e703a6251a04dc2d10336252424d892501361a6a0f2c4990a42069e213855481370b440cd8925008e252424d87410e7e020c043809b01a624c440d409b85a2066c32f8925008e252424d87410106021c04d81a7109e139427884ed1e263c3c4878ef903ca11ac707490f8106021c78980851dc23c5c1bd8ebb034a3bb430d85f512aa089c4f5484f808e021c041874105a2252424d865f0336249404d81a70e7e206e24c8427085a3c34787881b25163c6240dc083010e118c78941a7a2d2069c07284f109da0acc15a821b0f87060c2dd86f70cc9069e24c803308664cc415b409b85a2066c49287c305a2252438580890106026c0d384f9138d069e16880470106021c4a4849b1e26069c00f849909da3c3c2358e0f0096012477c837b1d75069e0238083010e3c4c168819b124a021477089490936069c27884ed1e1e11ac70781e51df20dec75d8811824205320f2c23b050e0a0c36e41a78106021c7898499084e10b478684631e1d026e168819b124a252424d87410e7e45a407f809b0d8a4a2c2728499085a198a07fc01d003e02d615980e50931026e168819b124a45a44a4849b013603fc0728313093210b405a40ffa2d2252424d82b30066126427884ed016b02d43688662816b01e436e409b81360b440cd8925008e252424d80830566090407283130616126436e842d0cd202d405fc81b1ed1026e168819b124a45a402389490936020c019820d093213b404d80b59e063bfc2358e0a81370b4440d8f69258e0a2a023c2d10336197c471894909362044487869b008e04143a081010c3603fc08180d111c6243c4a4849b0112020c04380b5013602fc84990911ff217d44aa884f13d502fe06888e322d20acc106894f0dd502d6044808713ce02cc00e82b3211639942389090808f238c487894909361a6c4a4849b01621d0439f8047123a5442023c49b015e014402380b1031a1c2c05a8001017e02140448083010e250c8498fe1204e39940d3881b1ff201c43b387a503ca17d44e34943893602bc0278051008e0074058916905660c4c185895310363da44a1928b051d250e24d80b1015e011c028804f12a6250c36e4953831a02140448fd7206e39147b3901d2082069c13592d11fe1250e40d86691ed124760c185bc90230b440cd865f11c6252424d87411286034c08284990066007c21384330b76247449880b3035215541688949093602cc4e995110482204248ec70b0d2e027c48e83f112a5250e4a4849b0e8224949e780b1015e007400f80511286126407284e50566274ca88881093a71d044dfc18312b316ec37f83de902325243a08085010e20444ac8fd5205a40a40d3861b1fde17d44f5844313a525664ac843d13b1256611389be903708941108958902302140448083010e12a47ee88111036060c8fc87c5135e5422492c90f11c725240448083010e238c1f78924935f021404393029287013c9b0493181a2034c15980330931197e0cd82d1129202240418087129e197c4718925a9f627d232fc2d10336253c3858083010e27a432f8925043a1cf49888942924b021c04490270106) (q (ReplayFast.packedGroup 6 0x212441e838f071a37221a0c50f068238162668db180b20bca6bccde510ca4e146bc49cf939e2d761f883e9169524066bf83bb1a5d016e6428b1b190e316c383862307da4d1a022c901008a05d414b847d1b62244c02d49cf939e2cee6bd83bb1a59273e3858de480b7016c4bfc70b261233ea489c3e307e22cea3cbcd7f076233323bcc58715810b6e22784cc80b71c2c6f2930919f1011648085c7052e11f43a18703008a31c46ac8b5d1c0a356a022c70d0552062448082db090e122c048849b05761de4256804513a200d40748111021e042c2878037139d01160ba801700b60194034806b12fe244c3cb8d9d027201123bcc70d0552062448082db0b8e121c245809108fa126c15d84cd08721de44e88035286a01641798341067219bc7b48dc50272287a7b4cc85190e3e44644477982ea005c02d806500d225fc48987971b3a04e43bc4f6783c2461a7b0c3bb1ac53cee1dd8d66905b47e44164f3987c60fc459f4f3796420f9c6284d8f8e7a21943f2884b1b1d3cd69bc86349e630fa46f24f2587e20fa45a74f1d863e4dd278bc44127712ee61dc8bb89e230edc52d4f0fa6122cf2784d309167d3c0e6f18c4507ce2c4a780c3b1077a28b277fd3091a0d3bbe62e83ed16393bb677683f107d22d1a776cb1707da315a754cc7318ea381e3838de49c0b0fc46f24e018a0e1b026fecb1f07da317a6f8c1391bd245ec29f4de983c206724b8c50726e92416112914291f724144b883ed11f526f64c38de5131924161f883e9120926e64dc8de5137935566f48de50b1635526f4c58b1aad3666385930919bd24064808da71b32121c16d85c7263e37326f3c3b1165937661d88cac9b9b367c28b8da70e861bbc6db8dcd0daa1b3432e4dcd85e6083411f82b90cd237326ebc3f7088237a26e6c3130db136fe19f84169b6f084c18882b89b5b492c0e984189b4f007400d82b901c2062a6cfc0d1019e0ae4017818a9b3b04840aa4d9985b6171c266848b089d362e55f858d1569247e432887f109647e46c783d318bd07f60e981fc92030b6c2db85c7090e122c14b809109360aec0c483d705521d0c386890113a200d40748037123e0444087810b0a1e273e1798dd1046a19bc6ec8df11c0a36b46f38d931c0e071417d805d09c6026248fc70d099a0164179810d06820ce4337891e933f369c6d485f51b39247e6ec8e050bea37f2480c6ed0e1a11f424d801700ce01a40358155075616044e784f9095a36dc4cf806b00d2019402d870d1b32011409c891f07622402022cdc31b7236ec6da8dbd1b160744022830509be03ac04c4d9980d2019c6d28d971b32367c09c8399120136de4bd89871b9a26344be86230cf61764902884c939f5234266499f93c60ec44cf47799b8636fc6dc8db51b16135407881d1060a273a1fad34b10910b6e2e384870916024c16f82db096a12c405380a307ea1de2677cdb10e1633bc3858dd31bf22cea6d8cc4b190a2c6c7778c868ef302440ba829708fa0aec3a187030f2e27446eb877919df37549848cee8ef305d43cb8703052e105c6f0877902724c2459d47799c02038417a83130622055c0fe8dc71b6a36cc6e18dbf1b7236dc6d884e300c2074407e87789c030ae4073802f042606f40e981551b6a36c46d98dc31b7e36e46db8061060a03ec26a877988161de26ebcc4b190a2c6c7768c8693a30a940c380e68f2f25fc4898dd313a10fd616d80930b6e0fd4754829708fa1e5c77c4dd587c60fc459c4d8d8e1621fc9848845267e33d23cbc70b25b202440ba829708fa1d0c20b8de10f2e01e439e8e0126121e7c9798cde80f31bb438686db0dbe0c4c15c864500f2190c012858101ce16840e98d8d1baa17c42fb8dd68f2f37846798b611a3e0d6c3cb92f29df71c2c6fc8cf29df331cc58b8c4918ea3bbe3838eed8c460f9c9a34ea9852e024423e8189055200d4486c9dd121a25ec1f8870b1bca275a6f6ca6f12df297c1da8a5a87eb1c2416d809302ea0a5c23e896f07ea062420b8de11bd92d0e5a183b116493806984887f1682211499f4df987c64c221fac15507e937b66e99309167e2cf46f2c623268d37861f183f107d22cd26e5c3bb16e52d461dd8b7493f72d3c673813906b61e5c0d04993877627ea1fac7090b6e05d414b809108fa1d0c38686f30dda264c20b8dcb03164b6406d81d3006a084c1d583f516a20fa443f8dd323f2211433d86e70c460f5459e4b519ba62d4459a933f109654526e9c70907e204e477d43f59ba60eec6838b7507ea33626e9cd39195f0ec46574dcb812237e26c6cdcb1bc2374c6f68de5294236326e8c3130d69264e376870d0dbe1b6c32184171bf2062c96c81d30b0237442d089929bf31c341548187006a07f4a558dd1132737546fc496f85b616dc14b847d12de00bc0c482b90626264a6ffcb13188a31841f38ee89ba3160c6e885f10bee402429a8f609ba337fc86f85f3200d363e33d86e70c460f5462649938e121d0c36d870d082e37424b7c2db12de363c4c94ddb989a0f9c58e43d387a6313a6e6c5930b0a320a4c9c7430db637343868709052e024423e841b132600d41548dd19bb63b846f18dd11beb1d6c6f9c8712819378e1f683e1162137566ea85f51c01376e38485931ba33bbc776499391f626344b8899303c21a7c6ed4d8f85b6363c6e6c1d3082e) (ReplayFast.packedGroup 6 0x4a046df8899006a2744053833d1c092266450889b113a24346578898a39f17442569382a38f139428b51bf8e4219928d9c7270cc9460e2728616834f024401a814d034d45ee2cb8acaa29b07845114f258122153c2a8842724ad37f67928dfc937b17442239324937320dca0a43d787ae381c3828c90932f1c143838c9093274b3430c438d932e26f44dc838d1bca264a4cbc7050e16265a890c01f047d44761dd8a98a2330eec1d88ca69bb30eec6ec4d359a6a0ed466a4cd39a660ed466950df866e0bca849c5290069424629f853706f614ca847c84510ad423638e83f90e95422e62b83b518713fe67fc8c5aa0bf054c0dc50558062007c0a950418dc21cba79cc5cd25013bd679c8ef4a06f1c9c2bb502d8b3a40a63918576a04f208c420500b87762a82804c5931599401e08785169ff30ed461e4ff587e20fa45a94ff196460fb46314fe3a68e3f8c4424fef89e21ad2682cd0528193f9e2c185890aee31fa657c70b07e204e46579347110a164c7f1c6e5265d3f86439940c9fbf1c2c6f28dcb16993f765a88b4e9fb3208c29e4fd7a6de14f27c2c507230d3cc64238f1d90b21aea4cac62313293bfe390865a9df71cd439d87230b45157e29b855f08c617e26ffc5910b0e31ea6fcc52b0e01375e0fb861a9b330edc61e4d798c463f5c3194d0588824d8c4384cfb80b2113a674cd1f1bca347259dc6230cf621244bfc837282d20b67768ea88ec30fb4a20467989e21b6a022c0910916121c2e3804501520cbc7ea82a3189e05d40c0817d07a6146416dc82d0152024416d8d990e160a5c23e821d1bf21d8216dc091105a02a433c830b24960ae428682da8cf302a414b82f3041a37fc11a80591686239c27c897e8a33024424584870b8e02a47ea8c4f03020cbc33c851905e51d8659d83e919d21d846724b438e1637e24bfc70b1a0a339c5d283e91e3919e61e980910916121c2e380a91faa313c0be82a3105a0cbc940924b021a04449cc84cd026625fc21c870b02ea0a5c23e867907c62d0c6bc8caf1dfe4c0a33cccfb0cf22cec1f4869f19d12cee3858de51dd2340233cc70b16764d5c1f4867919c6212440f8dfa96771c2c6818f3119d525fe21c8175052e2cec6eb83e312fe3bec9814eff8b264d343ef4efb8fbe207c77d8dfb8b2614fa6ebc3bb19cd0f4e048848b0b8e02a47ea83d3189d3666179830b24964c6ca144c4f837216ec2978c4f05e6083402a8dfe989f0c2c15c801d02a50f4e151832f1faa171c243848b02ea05f4054829707a636641798c4f0e0e1c246394d99905a02a4185924b0572044416dc01d05b5313e14b847d043a0f5c62783e118c21d8462e4c4f98a231343b0d33f0c463cd21e9cc7518be313c38483e10ec20f4a28cc20d057237fc068851885473f5441684870916024415181ef03d2363e92584169a0f0f8c9814bb9877a28f259dc70b1a0e0f8c77f42a3905a02a42e39399054606da416c02501ba0ae228cc0590a2e239a151c18102fa20b4151830b0a3237fa416c2b901ce08343f1c33d05e5146602a82f2865f02a4243848b052e024423e8fd50fc605d40c0817d0a320cbc15c8dff06160bcc11a8417105a2cec3858cfb07c637945dc8d9899f71c2c6788f3119bd2cee6248c5707c23aa2416cc751a3e0ee45dd47e38b8e3e1228cc0910916121c7ea80a90b8e0a5c23e8175030205f419782b91bfe0c2c1798055046a0164473850b082e1d0c38685190fc6363a28cc70d0a321c346fd8c4f1bae32323f1c7e307c60fa45cf83bd19d51f8e3848de5105a4c0c3f1883519f62cea416cce50776340a28cc8e709f24e640ef851912020f8c981882d19f71644990451999f6341c2c887150e5e14643004d8f9b1e37ec1f08fd9170937ee62d8dfb1dc13f661df8c529b1f1c246c74fd7a6f219ea197c025041a0cbc1794fd58b8e060c7c2d1210b753dbe34f910a87af37941eb93569ed311048ae4045808a36c26e3cdc70b753c3e411887928193c2623086649df3161409c81e1295a4e526ffc2b901ba00d26e4c58322f9371e378917e9b63171c6d6d31d0b75363634f919c995f37947748d86968737947748d60940704e49eb498d877632ba4c3cb73272235ca4bec3bb1a51247e5ba93911ae91c0e59083ed18c10f5e34f8c8e808b028c022438f9e76347a1c6c3bb1405028e1c680a31b4e36742e3847d052e05d496c8db7090e1c0c6e887430de61bb41d5870d071e0f8c1f88b42871f1c2c1eb8de51e1e0e3c09c8d8c87af1c2c784838f02724c24679438f9b8636e43a38dc68147171c243848b01221d0c0518dd1123e0aa40c485c7071d028e1eb85c70552062424580910a16186c4be80cd01460d0401a497d830e07da1ebc5c70e861bb438685b7090e0244a1589d100ce01ac2c083d71ba2247e03486ef0dda01ac33243d78a16169c30b438d82ea171c243829708fa0f5c1c68703123d259e382870918f1247e77c891f0e12378c6ff8dfc923f3aa4384891e8e07367c285861b03a6062c01780230572492c18986da8a1f074c073438d890e0f5c6cf85b70b8e0a5c23e87430de60e346d6841687af16dc2e3848709160a5c048847d03120f5c1548743071a0e3e4e880350a1a028c30d84cd021a36c21c6c6ed0e1a1c0c033806900d6261c4c6899712f60eac2c086230e2a259c4be867b0a3a))) (q (ReplayFast.packedGroup 6 0x2d4416d8b2316e62d6c5a9844307d227ba16dc70905b634dc68b8c6316cb110c1f889ef90d6219440c883f13dd0b6e38483ed16ca1cf409c879f05b637a25b2c709192231bc4efc86b10ca110c40c883f0952277c9dc4b51808a0f4c2c98b6516ce0eec5a68b5116892d9e58e8b5116292d962c98709165a2d941f88df496cb317462a8b518c46110c5014b2d8b261c241f68df4940718cc4fdd117281927de411853e93df537c25489df843a024c17849d9a9be418c25449bba6c637ca1c7c38f18e926ce2e187428cf3139433c49178a5e06242dd483d906e50421fac5830b120fd45b3482d87e2288228cc4e509310fd6293903686eb36fc14b8045113e0f4c23e83f50e160dd4293882d1dda33a428c8e071a7a21ac40c83bb1ace40b46ad843f136520b61fa8297008a0f4c23e882d1bfa0fa41f88b4d168a4bc42218849109a20dc40c94df09520874112809305e60cec573482d86ea149c1fa8297008a227c1e9847d105a26ec703870b13a240b4224815103f6486c48b8b571a263514220883c93a3381c4e8844313b204e47ee49d98e161d824e8cd4f0776344a416c3750a4e0fd414b8045113e0f4c23e882d1377160c2bb86f90dda0f6c2d8874291fb35342c98d42905b1c2c416902d089205440fd9423155a3f8c6998b6f1aee10f441ec1e11eb120b6416870b268e21ac37288230a7204e47ef437587ea1c2c14b8045113e0f4c23e83751dda33a428c8e0716c2355c41e858f1ace4a042e18d551ab520f638583bb1ace4a042e188fd1ab514663858d5f268e4d5c310869d1ec20e363338efe86eb0fd43858297008a0f4c23e838d1bfa0fa41f88b4d16922d1438d862325e21474424883d106e0dd4a6f438d87ea0aa4152804507a611f41c692810b8616c428c89b58b061cca4b5c70b027226ec2c88d6c8a331c2c14b89b51c0e25ac09c85191a52501c697496b96ce25ac5ab45199c0e1c2c09c89171a8214646a249b5936a34cc6b88d7716de14660f085d90a324f224dac70b136a349c5a68d2d0272501a4dac70b052e26d45b4875b16ca1764448881b289e2cb24dac70b02723f8a1c6c3f50e160a5c02283d308fa0e3470389b50b2a2dd46a78d750272110c4ddc51d1fad26d6703870b137634a44da8b4e9377381c3858b5102720eec6a7891788861d869b7853e871b0fd415482a5052e01141e9809108fa1d842e19519122e160c30c8617021e13941c689d0922f1c2c48b8d27169a26d628e8a02922f245c09c8dca922f1c2c1dd8d73113314749eb4761905a1c2c14b8761113a35ec2c28d72905b34cc1dd8d848ec31c2c14b8fdf02721d8469394071a591d8614b8fdf0ec205d41dd889907f2513c66b4761877635346bd8d731df237c42518dd287eb0a5c022889f07a611f441683f52502170c2d787610e4615dc2c189171bfa3bbc9788441109a20644da83ed14bd26d658a8b1b136714042524917905a1c2448b8c87163e317c635899f83c214048c349178e1237944358c692846208c21e853e8ec31d846fe8eef25e2212440f8dff122e0fb462a890318b1245e58a8b191207110ca3447618e121d846438b1f18be31fc0f0858511411d863848de518ba321463e858512050fd623e804507a60a5c4168709113e0f5c3b085c30e861bc437683f50aee160c7708df51bfa0fb44c743f5922e37f44cf83ed18aa31741fa8c58933f2c5458e8b1907eb110c978851d0b120fd24c7cb15163a261e2218d78922f1c2448b8c8d18fe31ac7f3896b8a3a110c7a549178e1237949a3875b18fa1b8443885890e5d1d8623e804507a60a5c1eb882d123e1d8448b491f8e12315462e8c5b1626317c22192f10b263794424884d103e206429f81990951246e393865a922f1c2448b8c870b2637d248bc7091bca37d42c98c84921b0d9c9d149039bca2c746428c7d11fb0784450c5d92311227e21684ed093122667fa88991ac6381c1c7489d8b2616246b68de51ad5226644c891f1afd22663858de5130e35ea28cc70b0eb50f5e6488ff11c0e324a1e9c5c90683060c6d6432f875a331216dc17507b90a8e31191ee808b01142e381fd8e86028e37983d880f319a411f405b8c46509a022c05b0152175402280850122122c243832f1faa0a8c1e98519189e06040be82da80b7028c022808500b6020c03c84b10b8e121c3a186ed1b9a366a03cc0a30b8e016c022829708fa01e40fe83d725020d021ebc70b07ae379477489f687af0fc41f18902868323f41eb83e712d507f60428083131e246c6e989de80f311f414b8045010a016c0418cef0b8e121c04880791b8e11f414b8085010633bc6cf8da71b3a07f444c889d1bc20d043858de513b10d066f087091bca245c4dd8341136522764b989891bc6381a44cc08501063bd44c7891b13be27ec4da834183c204e41fb8f5680f31d0c19f86f10b76367c96c8da700f1016e02d80a3814636c202dcdb10312171c243848b055201140418297012211f402d84b10e8636a46d28899113a00d44e883411ba21d1c6d748998b8e1d0c3868487052e024423e8dbf11322744087889b8222106a02dcdb10312171c243848b0552011414b809108fa226c44e803513a2029c266805905e604343a180830e1a267c4f789cf00b5227644f88a111f6381a44dcdb10312171c243848b0552011414b809108fa) (q (ReplayFast.packedGroup 6 0x144059498f876232fa41ec83d11090fd61f7822708860fd45ba870910d6221441188370c6e1b944da853687eb1c244358885104620dc31b86e507ea14da4c3c6f90e6925ae221870910d622146f28819106e12a416294de92cf17244df4931886650e248fc709182e30b4619844310d6208c29f853d0b06146c28e9029184923f609c83f10e12305c616844310d60ec44118bf30a7e14f42c185890a363ebc61245af8cda1cd2197d1791a9907f64358819087a12a20cac195065e06540fe43d787e60fb45ea40b58886188c3848fca810302d407f8081189d065602280b501fe02040ca83d70b5e23f462e8b6091fb0a5c23e83d316022d7c1f78e068b630fa41f78c088b5f0a5c23e8c6518ea31cc31192f1107a21221ebc195008a0a5c2d8870b07e216bc3859169052e227c23e83d68b6311f40228297032a06622d7cc1f1a7a2d9c6af43d787e2381c69d8c1d012a4d5c39e886b0d3a1f1440c866305aa12a43348221176106665ec83f31d5106560229169052e227c23e819507a606641eb83d30b6223f438485af160e0fbc4e848fd96b62dcc4988b0c913b20dca6f45b18e122c5457b8b1d08864bc4424884d106e2064a6f84a9059a247a0ccc3d3032a01148b4889f03320f5e58f8b0916ae2dbc1f782270886450a0ccc29708fa06641eb85b10b9251346f38e0707de19e61d88af887af1c243a186f10dda1bbc2dd818307ae16be70392f107de2124a6a89b887af2c1c1f7921526ad066614b81990b92263a0ccc7430de216ec0c1898e832b0f5c02280b501fe020414b889f031a055433c8195033204e41f88709113e11f459689672502170c2d785b1289a2274221886b104614fc2c1902912d5227660b8cb9044e17c61ac92ba83330a5c23e813907e21c246f2886b268e4d5c41186e50d3a14f429c81990b8610f4310838d11f9066694087431862353404a8d96832b11f43e18709113e11f444e847d07e653745ef8bd725024bc422185c30b6221244268bdd103e206425484a5032a06647a985f10a7d22769ab93471bca1a74310838d192119e68b48297113e11f433c889d02720fc4384808122d2227c23e8967130e170c2d88b6d08860ec4a268b5119992db61d88cb9139f1ca44e4498787e210041e487430de236f46da8dc31b2e16ec39e806309be020c0ba879f033a36e41d881c501da0c149704967985a352404a873d10d63b2c6cb879f10321d0c0d184a70b8617d46bb489d82720fc414b870910d64d1c41186e50b2a14e233cc6790f872f841f989668cf31f0c1f986788f872f7c4c38bd68cf31c249ab93471bca1a7431091b318fa16246fa43d78e1201140409169052e227c23e867907ae22743e18d39139e318a3e1c70916da0fa43e18b751a9e36142e481830372110c2dd813310d6146c7ec47c39bca4d1c9ab87c316e52db65b68c92913b0f5c0228709016a03fc0409169052e227c23e8c1318fe32bc6088d13169e34cc1f785c9030606e4221886b113a33a609989f6995f1c244e7ccaf07de301c60789cf15f932be6f2934726ae2d343e1c6210d3a1f0a63fcb1318bb1724627c18320bd304e1eb8045010245a414b83bb0e12227c23e8b6d17c22c7c1f585c9030606e443585bb113a04cc411851b0a712db6384891f07d62f7c5eb8af7139f110c97885c9030606e442485bb0266207c28d853c923f4d5c9a38de50d3a188458e87c38b921f0a1ebc0450cf20a5c23e891f07ae345c69c8c631a6e304c498c62308864bc411393790c6d0f5e022891f0cf253743848297113e11f41eb89cf165919e64988679093200cc159830b06261b6c2898b658b864a02596cc331a9e2d9c6c2467981ca1394278867923221b5a4e7c3ed031a1c2414b889f08fa2d9459685c313a2273a596c13907da0a5c23e92810e1237946bd8b2d243e3f8a5b2c47d052e0fb43848de50272078459689b51fc52cb66188d4d0e7a02543cf81a287af063438483d712ce27469ab93470d3a18841c6491f808a0a5c4e8847d123e1c2459683f116ca30446898d3316cf089c04a934896cb04e41f8872d031a1c2423e8de5139e303c68885c3012a3f8c5b3889c965b2f5462f8c5d07e637924e8c0450776274244ec5830e1211f42dd9389086622748c1849893a30fb423e889f052e247c384916912ce379464285c313a1259e384896693a34d5c9a3869d0c424c7c332491f8e5a06342f78593165a247c1f889d1153d02d601780310169259e5f08c8d18d6110c1c7c09510d62064254437580a202b2022c375008a4a04197c5b107b9028e03c8c79065e348a03cd11921150116051804507a60dd403c838f008a0f4c051837500f23bb44b38b651a460f641b3832e96cb1c2c1dd8d0b10ca20fca778d1c92cf259c6328865107e53bc63949efa7e60dfa374c84110861f5441186e906fd0b6e1d68cd081470dd416d80a313650b6e02283d306ea01e416d49dfaa1615da03cc33f0cf20bb4177849900a200cc056810500f21b7a16dc375008a0f4c23e82db13be35fc69783bb190d1ba6374853c93bf1c244f78d311af62db46a383ed13bd27be4f78b4b07762c6a4f7c70913de316c6968b651a1d27be1f683bb13dd2d9e0ba8dd293df1c2464289df18cd0b6e1e982db15b637f44f74b5190d6208c6fd49ef8b261c246fa42db8e120dd402283d308fa) (ReplayFast.packedGroup 6 0x2bf239fd00b14d514de2c884410a6d129e2138cfa87eb110c9b1419f84ae273a0aac623281a21c441d88470c6a0b0c97840b587de304a04dc7230e0102061da8c08808b026c02286950d2e1d0423e8081016a055469e8b61183e02546af822707de1c2c432886b0f82205c3ce82d505ae129c14b831709f225640ba819f03be186c6ad92f3083a347a0aac0b5008a1a5c34a8081013605545af869716020cbe11383ef07e90b4e2ae8eca82ab055405a804501360b4c197822707e20fd6311870b23dd0cbe34b917918450b4e8bc8d6282ab02d404d804507e21c2c3a089170d2a3ab434b873f02aa304c39f86971d5a1a543a0891702aa188c1f8870b107a30520aac199131d02d602286970d2a020404d8bd918ca2c5c1f9809518e61c1c34a8c6508fa260204dc0450d2a227c34b847d0102026c05a8b6f163e2c241fa8b56816b1a5434b87410e1202d43e1813907e2055411381a390ca221441f9173032b0dfc373863482ab0fc409c88fd123d02d63848d49191a30b404a813907e2374c432886b02ea205c3ce88232712129c0d18d7109f2077c9ca861b1aed026e23e8195016a0fbc197896b008a1a5c34a80810136065475687410e7e246448b80ff8332379a04dc32f032a02d402286970d2a020404d80470e82025409c83ef0e12245c23e886510d6374c3e088170f3a05d425381a30b7625640df80fb08660a5c8b480ff09320b4c16a8155099e1ba6a478eb8865f011434b869501020cbc34a8a18865f065405a80450d2e1a5475687410e7e11f4197822702720fbc3848de5110a0a5c8b9837f06ae0f62197c917065e0ec40cc8cb68b6f04e437493b8816b065402286970d2a020405a80450d2e16dc596484d93ee21022dbc0450d2e1cfc75686950e82245c0cc8678816b16dc426819507e202d2426c0450d2e1a5452545b7808a1a5c34a81950e823ab439f891703322fc41d89179186107f61b3939b0e4a45a41d14195808a1a5c34a808108fa06540fe85b7088625ac34092f1058e0b0c4ec46818886212442688371032537c16684a88b6f1a5458a83f316da45e463741fd98d22c741f980950e1207f20ccc729012251349cd85b701fe4f2c4868034832b011434b869501022f7c5eb81990c46065434080450d2e11f434a8af717be2f5c311894d17aa0e2c221897b0d3a3c8a4bdc69717be1a545eb8623032a110c44f874108fa198c8b489590b6e25ec36e84f9094a25fc40a497b8d2e2f7c34a8bd708861cfc19a8345042e1c9c5ed8589140525365ef8bd707da02d2340c91517c90d062ec874881031d0404089d2833b1c941d141998d2a1a5c39f8bdf17ae2f4431183670e5206540cc84f10d021264219870083331a5444f86970cc645a49cd41958886199c5f28595140501160ca85c7250206542e3819d008a06644a685c706822d8c5a383bd27ee2baa4a6c19d008a06542e3819907760eb45b18cc50697060ca264199aa362c5a022c19d032a171c243804503324a0428586170b06186c048847d069625ec4a689d7044e278c4ee89a51a3d278e285809108fa188c7aa8839107e211443b86750d3a1b6ca0689e3182e348a4ebc50b0c36275c4d28d1c929b142c30d894d134a30224bdc50b0c3625ec4d28c5686970d2c79d8c7f0776358c11386231eaa20e442286750d3a1b5c33483b9177d0d2e5ec8c7518e631e41da8c3906965034438883b1eaa088c3348b8a833306542e39281008a06740cc83f10e16306c6778d0f195e359a687cabb0e16304c2cb8d5899df1c2c6778df51acd33be3858caf197f1c2c6fa4c1b9846306c6fa419988fa01140ca819d0b8e1d0c0cc86f32739306e6118597183532be6098d6298ff0eec61148298b2e37d22afc8351052208c38d851d0bb2157a62ec367189f1ca41d34c258a4e3eba586c0e103ed1bb63848f4a833b1bb40ce81950b8e0114586834125022dd2586c5c70682171c6128c4f161a2d461f7822716a12c369408b0c989f4a045914c2586824a045b94b518e12219441f8f16965b45e45864919a2f22dca376c19d032a171c243804501222d443768b2d0a16186c1a08919077626945a74b2d8b8e0d043848b6b1612164c1f78df48ddb2d440ce81950b8e01141a085c7165a27441f787430dda2cec33c4c13844e0a8a596c3410e862cb46f34b51833a06542e38b5106822c7a5a8c19d032a171c609850b0c2e160c5ad8b50982f07b48b74c138b8e0d045a88b1b0b262d6e4fd941696a30f4c58e4b3b96b64e6a4dfc3eb13a10d2e20086d70dbe0c3c08687290696095c4e445f183060f6a0cec195008a2cec0ce813907e21c242e389bf16a2304c60b8227250217c466c4c17a50230ca609d2811b092fce1d88a7e937f0fc45b649a58e8650ac37981ed22de039c60986da833b01140ca8b3b07e21c240ce89bf0b8e4a0456b419d808a065459d83f10e12121c0488bf3137e04e41f887090b8e37643a186f10b7605d40c3873d0f3e0ec40ce89a503be45c25f9c04516a2065259dc5c716762f841f98b6d2502324a59dcb3b17e5304e18983d89677171c3a186f308fa4e7459d4bf38b8e2f7c1f9928119222db638485951be92d9e394895696a3171c5a84b2d965a4e6a5add16913912d469cd8743165b45a437689c893a31c244dfc97f110926e625490630c6d26064c0886a936b))))) (q (q (q (ReplayFast.packedGroup 6 0x17a42df83db09320d841b7801f084e35ac5b5815293bf277c37f85f09e7717240c18f3b27be1ef429385eb0bae3e3c45f848b07b60db40529175275606da79dc1832a2e3cea4efc5c903064cdc2df89df1a6d3d2e8a0941485ab0b543e288429e77060c7c79337090e277c2f64f23844628aa78bc9d50d813be628393329ddf041c0dd4ee18a0e502c78e4ead90ca188c9f34ea987de2922703c59b0e6523f628e88fc913b22744424e059082201c23d4dff843a451a6fdc4c1089937d62c889189be31c1c1514deda04e18e26f3c44311f9379628184a49bb306d40db804f02a5375e18a82169b9b034c2f64dcb830653a23f8c75d0fe1371e07185129b870efc5ca4dbd876e29ca6dccd9f0bf136d629487009b6311f421c84c29b5f10248fb485d863a21726d6c133110136a62c58ab49b4f164499a915c9b4b054c6b54d9f906a21826cec75b10b253d48c34d9b80a606e26c5c43d0dd935e610586609aeb1a7c38e87489ae313bc24c475f8e2e1d7c8ae4d6f887a45726b6c817104135ae0da81b9020202ba6afc6e30dd9357628383ef1ab70c6c9ba4cd18b2233426aac3b11735354e93591289a37165c68d4d499a8e322c2c88c789a8f165c2ca8c709a8b165465e4d4187760ef45184d3d95a2164455f4d3b8772290269ccc1b1bd9277e06a89de9a6f13bc2f64d33863a4dd2697c08b0122032c06c93e09a5b0db41ec4d179a2e16446c54d179a5a165468b4d2d9aa6163c6ae4d2988c2198a68bc5871add3446a26817b1a1f05b41d04cef8cc2196c12a86b4997f0d840a483849973162c5324caf970e0fac5bb4c8d94ce16345324c7f87b60f74047836c98eb023404783dc98d705fc1ed4ac18b1e2b021b6c36d06de00d2632c08d011606e2616ca73075e28c2614c7190e2e32a260fc1ff036d306e60d8401139e0eb45414c1b939e2a9260bc507220130560da81b9020207fa609c30b05652fc6213849897d71a7ca3d4be1876229ea5edc1ef08352dd6275851696d7147c2cd854e963f0b6c1d883bb1955288e330865d13c713d423049df81c245d24e9c29707b9267e04993f0931f19ac39d497d844e0fbc8a14917903e216a480c03506da532a3cec2272285114e3948b3a834f41142ae8f9883430bf48d3419987d22a8205ac16b0b01011602285210b8a066405a859f2702185c9c591cf08a502d6022870f0b8a524429085bb02ea245c49280b5034212a44eb8583034e324c58f8be10cf31c541f99192834f288c25483f112022b6a0d0c0450e1e17140cc85210b76061c48b89252536069a0ccc0450b8a14842dd8175124a02d4387847d033252445358a2307e21c2c2e2852110d61e7440c8aaf034229520ccc199008a1714154c6952501066602285c50a4216ec0ba8925016a1c3c23e867905521d0c34b8199163e31ac5f0899707e6274a0ccc70f0b8a1d0c34b892503320fc41f78b0883331c2c2e285210b761c3c3a1869702ea249423e81991a9e2dd44e98c328333171438787431d5a1a5c48b892512fa0ec40cc8b2e92fb171429085bb02ea245c480c70b0e1e17143a18ead0d2e148423e890110d61e7440c83bd03424fdc5c049018e1e0ec40cc8cb8855301142e285210b7605d449280b51bfa0aa46498c5f163e321c382886b1bea1e742c1898f1bd10aa638580b5008a24946fe86790b8a14842dd817513c60aa46a78b751a7235fc435879d1bd204cc9b48583133d0aa644f85c50a42245c4808cbf0b0616349b4854f00ae109c24c91450552277c4be49e3808a02d449285c50a4216ec0ba86790e1637f423e8b6b17b6353c5ba8d3913c630ca5edc0b520152dae6a28b6b13a630a207fc3ef044e03fa05ad17901692efe1fc921296c7069420c4b618e5218b438042db85b634c25afc04f165b040c0554b238e4e16a23cfc6fb0dee1e7a4fbc3f107de2c1a4e7c3bb076229ca4d2d1170e5d25361b389528f3f096c3324679808a12a638786952555055637e83d8816b0114387847d0a42171449285bb02ea1d0c34b8695016a05544cb8b2318de2f94a6e89d282ab02d402281550e1e17143a1869714b1055605a832f15ad03fe4429173106e0dfc4e78636816b01142e2870f0e861a5434b8925016a03fc57b8155163903fe05a80450a4217142dd870f0e861a5434b817508fa03fc31184a917ae275c2c1894c895311f402285210b8a16ec0ba870f0e861a5c34a80ff02ab1c1423e89d70b0605520d0c3f3095103fe3828bdf134a31a41f981a0816b011438785c50e861a547568697122e24943cf81990cf21c3c2e287430d2e3ab434a8917124a03fc38280b481ff1c3c07f479f808a0fc4382870f0b8a1d0c34a8ead0d2e14842dd8175122e11f444288650e7a20dc40b879f076206644fb862328221c1405a8bea93ef2fc42548cb68343219439e88170f3e06824ebc5c50a42275a4f1c09510d61e7497949dd8e4e1c024ecc7051be9275e2a7936908a7109c22949d390d602543ce88190341069e4e984990066009c00f81a693a7034c2728dd6895302540d0c4a90342273e21c81330aa92696634809517bd263e099936893031ca4a65497f8b8a148402c80550aa925ee38683670e4a1c020aac1551be925668af940c929b10fc501491f8a3a246622088fda82e20f69fc884087af0f5c57b83eb16251f0e1f483f107de) (ReplayFast.packedGroup 6 0x4cce2129320a6630fdc1ad93d49583165c560532f874e04ac38053258e5637e2355c68b0d560ac2991c13f00694c861b1836500694c261b49308a2db01a48b6531f8ada4c762b18700a62f149c8ba53159b4a34f287ad0f721a21d1c87a531189d6144a984c36b00694c0e2748512a5ff39bc2ae8e28a5f333ac1fe8cb0a5e706042df46db8a261b6a5d5cbab15494bae395852b06d61c02970c5d3220600d40a08550a5ab35241dd8d1aa5a302a4a0152c78b1e29e2956c6ff07454aae2c78a6499a333446624d318b26326a68dcd1b1a4616446984d1b8b2a346a7fec40708123ff287ec3f721f936a62c88da89a7729bc69d8aa4a5370efc5155289954a49e654183b31481495e1da83bf145948ce66f83fd194d488e1fc83f71945486e1f0921aa43f17240be85bea4370fdc1e792230e9d481639291aaa3ff173c94051f78246049438051ab86d60e8a8c8c7f7217146262ea92d6a2eb17242dc500b8a02402a8b6c0670741457e04f81b6a05b14bc2dd500b887a164486e4fdf8a2e13327dac17b07b9320604f833d05dd317e54c858715352eae62f8589153517c634f9162897f01e45d580ff0b9e160c0f9861f0a1a060c2f881b70de6029425f943c97570d2c5d54c338b1e3202501ca0315752eae5d58fdf0de617c25d5cbab186632fc8a04da58b2a2932619cda518662eaa6d2cbab00f23694716c595157536962ca902715792ad62c785951569355e014915e983316542c78c189a3316542c78d5698bf163c68c4bab9b96317c5d54d11895e1d0a62fcc5f00f131ae2c38a6498bf160c6354a038b0e2b124e7c7270cb9263655f8587159125ae1b0896a80f3445c03c496f9f7238b42358fb491272a0c1d78a408aef15f495c857680f301e41b38c5f131a273c1b3896e80f3317c03c889300f2402c62f48938776224c52440799a22317c4c680791b4a29ac31180ff0b9e40b428f854f0872280a816c0ff0b9e5034438883b282a10e42a786f7205945064e7896e9a2303fc03c85991a22369662f872d131a34e2630c2971b49317e4c68c610be21be41b38c5e9edf060c2df4c878b9e1d0a635cc3f0be13186630836718d601e407f8599190d369623e867a98c301e407f859f131a2eaa62fd17d175530fe37c917c9837188c33a49bf85264734146498d997e01e2449c227096f1c547f14079a22e12dc2f8836106ce26342f8889300f217c41b084b718360eec4df8da517c5306e2f883610dfe12dc39693370bae306c7b78c6080f312dc2f8836106ce01e24c6c98d076a0eec61f498d931a317a6d2cd8d080e310a64ac7172325324e5a8838298871a7c9da940c896f17c425b88938de63f7c6d244b78be212dc07f9141112603fc0f985cf06c20dbc8b6489386ce0d841ab889318370d9c60d48938e0e318c63c8c93192a320c62186230d3e147438d8892a2e34a2c30f516d8306376225bc4b71b4b0d841b786ff01fe173c0c193370b7e178424c801f1b49457e00c815318c9224e449908c896f03fc2e792810df21bfc0c193370b7e12dc0db860b22f9457634d8742a283177c3de4f1d90763c7288cc44129b1445e99d80fe9fab1a7c56e4c8787b60f640bd91691a1d274e3118707044e0d647ea4797887e256a0fec5d30aa103fe07f85f103fa0d9c1b0868194fa0ec453441fd8d0203fe0fe85f106c20d9c4e980ff0f2e321a07fc0ff13a617c41b08a6681ff03fc4e985f106ce2f824e9c5f113a6445c88c836717e544664e981fd15b5445e2f889d306c229aa4f7c22707de27bc9dc49d381fe17c437f81830b9216fc23e8597281a21c442389d325e10b1e34f850722c503fe0fe8a5903fa1c1c2f8835706c2188c16386ff14de174c07f4d11a73645a46358d10a1171bec2918a22a0bf1c9c38090378c565322816cc6b07b20f6c8b4817b2849094631682510cc140a65b080349fe311142aa4fe780b21134637c033047930ce52483b514892e5e0998b9697eb0bec07e91a69757306c5374b978872155a5a8c22f046e00d24b5c3db034a0e124b2cbab076a2e5a163c1fd15ae07f416385f10dfe1bcc37c86fd06ce2fd40fe8c330c4625940c185c9266e16fc2eb917507ba0c4c14b91691fe2199461a8fdf113d0b1e7f38dcb0be20d9c37986ff03fa0b1c5a88ada858f07f462181fd1926188c0c185c9266e16fc2eb847d205231bc22182c712d540a67ef8c9513a63fc2813c69f05453fd629493a29fe31a7c6ba91ab0ced1a060fe8ad685b70b6c64542bf9bfe3f8a151c707057e1d6c43f82a310b2211435e82bd1e750b1e340867b05860b1a15fc2bf10b220ec4238f5505863cea7f3c1fd157d2276383889c9fc71cbc88b8f549eaf20ec40e8f551eae14e27efc695223d3f765ed80e69fb3501442b42c7858e26e27ebc59b0e713f563aa88391ea93be605294b096d7164477c4b63900e21024efc59b268907f65b589df16c607f40c185c90f7a149c2eb85e90bd616fc1ed88bf06de05ac7ea916d1b1e0f727eac723113e12642be801f0b3636927d7c69f0e923e668f88f549207161448142a98baa0aa25b1c36129d22d8c1c24f619e7646ac3a74f57826608741c34f358a0a461a164c3eb14a50afe31186bd057e0b2479a8f3a9e971c1c7a54f538d3e3cea616cc2d075a0ee45164f3b8c4619da5b5c1830b923cec4ef87bd0a4e)) (q (ReplayFast.packedGroup 6 0x44f2aa9d1f7006955467c794cd0b710b3e1f282ceaa9f4d8c9fd5285803a4a125f0cbe114cd246e48d8034aa9b09cc13a8f179e2e18e24ddc43d1375552e27b84ef25c955260ed83daa46354941389230a9571c3ca5555478e820bbaaa2c05126e1550ea0b85951349550681885cb0b3254fe02b854eaa7b1a7c33b503b8c5240eaa9dc5d30aa954e635492e4aa6f023c1899424aa6b285c51383b514254ab637b92ac84a31c9c12894f5006954ce18982b89f9f19b439d4f5b8c2e043c30c4f598e121d6a778c59f0e713b967728193031e3bc2772cee5032e3f3a7a7cf4f1d853d367a681911eb13d3e7ad81911e9d54c676084651d8554be073802b04bd549601e9524aa5b1c3c9c6552b84d60012a94c02d0899549e9e582b0a46348c4190552584e201c2a90c74309765482a91c7a503cd548695781110a29547e06780e30a292fc62728bf0aa3b11f42dc551b8316544e00d9512aa330ec4536551783b6062a3dbc207057a1edaa89c03108991e8e0e087a323610bde04382f7057a469a82ec39520b95446085807caa1f1a4c8ff550d94ce1764532550b84260c4412f4075823e01d40b54c1582120c341a941b5982a07540da537b824e4dea3c0c17102de033c3c055098476494c8a8c35f00aa0e12009c00d00264542a81c4271ae117e627184d70bf1540634b82eca9ff123c7c754fd8d42176c3a454fb823e05ba8c1c5e1230616e26c7cd8f260953e602c8240930f261c1c154f58c5611743304f0f8a3a16247878538a9db1c1c8c986e123dd53660a48880886b1bec2dd85bf086a35c2a69c5c92501533e37f86f90af5532e60c8a58a73f1c449cf54b98d224a02a56c69f1e3a3d52948c503087e1aec4ea863287870e44a3b92910785526e37c8382a92f11042ca9481934a18e293fc257074141ee314865c97eb13540e88bf4a0ef52043975013866e26ba7ffc4970b713cc6311883f1096525c31a46759e6219d27fdc0591e293ab63838eac9adb16144298d6d28d1103620686bc8f0b074c0c5477f8416097a09ec7850efe04f27e2c08f0622039a10dc2b50562086c3424f93839e49fa7a2c10b0c124c0a6e8c6831ba13cfe7ff8ffb0aba3e4a719c5c5299d00e671980390e5a16a2719cf3f11b500e606f80db0bda236c01c8e331e7f52e44774e3391a6019c03580690b1a52b4719907b1f8a00ec7a240398046005c0a980df01b617b4a6988d3116622fc46d88ef1c66008c00b858d20ee14842e285bb00ce3f140118017029a06940d490131e7e070401c83bb077a48a283bc18d02993f061da88b89d47176446d49a388fa1a12495cea32936536445994cb077a0ec406f80db0bda1c4c8b6892b13462232751c8db2996526c2c688d2934701ac03489a30cc626ae34e910a9347037c066806900ce0194334872f1356145c4d188771f8241dc751875d039a279c36054dd86b60f8c1e854d9a936534ea5688daa0bb0e4c82e54cb91de526ca64c8db297352b445f54b188ce4382a56c5d911a552ae2e28742a9371c8c47788b30e560ec445c54598e565162a4cc6fd0dea0e9a3aac3570ea9069e22081a6a7b74f6c39754979e76087414b82ec8db31a5c19f86d8a91b0c5c20b547ba61650ae1568154a6171a4c9855383910208fa6f4c3ed1bd1383e17e8e0e93cf0e544f351898e4650aa81dc68f20753dbe05491888f8717247b743d78f860f5a6f1c3e91bc525563488954a6d7170c9b5502d8b9240b2971c5c52705265e3858996a0b300cc82c47f983864b8a263c05f0ff113162638741098951de1c894d6800b1ebc3b38071000a0922871c08521c5514e38483e10ec1513e19d8233052950f6383875aa8730cf419680e6a86b015c8ad814ea857167439c542984660e0aa13c36507095096087920aa83b087431c541b87d60c74209540787ce1d6aa02c233228d40260fa841a8bf707842fd4d199a32177c8048aba911b2234a0653f985e60bc419682b88fc7298c1de8a34813f027c3f153f381c2038c35a4c1f811a022c60f53f18116024426553eb811a02442df532592be3aaa48dd30926491ab622f86ad123504c637b86f9026142761dd88b49ffb1ca412b8a229ff33ff484e841120052c7e58f8ff8a78317249e053e78b2e237a9f0c6fd0dea0e9232ac6550e014f5e0f992dea7930fdc53853c1a2ea16fc96d81db01cd4eee394866099a3351466853b58d521abc15c53ad837606dc09093aca757015c0a953478a5210da6dac72b1b6935068258eab04ce41f269dcd411a754a6e2ec913e9a834d1c6a0929aa74736f4518502b837606dc09f902aa73f0d7c9d142cf85320b3a9cec3e117a54dae2ef9388a103165c5c7503b8d521a1a6fcc7271bf140ae04680349e3f0b449c84c1f8196035460f4f1581224daa782cf0521023c7c162903a9e0b3c1415e82cb1e293c1678282c1205549761fc925ca72b46a42de84e90bd94e4633189cf227940b60c0902c9a53273c694538586160ac26e3c0cf1b8d4dee0ec816ca44f03849135379841a0ada9b7c1d9024e05aa9b5c42700692ff61f783e317f94d5e08b815ca69b0cfc179534b8aaa4d2637f83849a8b165c6a253479a82297a69bcd370b7d4cfe1af941aa15b0f948ca50a79ce6429c23390aca66f35c42df533582fa16ea988c6df26221b6297cc72926121c02911d22325f1) (q (ReplayFast.packedGroup 6 0xc4475d8087061a3af418a8ecf00be0bd407e84d70d721df43ba87ed0f1e1a9c33987471d8a3b2c2da8eb3274e0f340bc45ad9d9e1ae426b80fd05ea03942ac8f1b1d62017c0e690e31d720c4475d93c710561a9c33987471d8a16b476550e3839a017c1cc800b23c247f4007d201001e0932005c0090016515a78dc45d2b6d34660438209291e514475b826104d6490470445ad88ba0a5c3528ecf0ab2021c17a80d10aea177c2da8eb11d66017c0e38d191d7a16b49818d711d8e19c435c80fd1e3516b62da8eb31a323af42d682f51b2e438c6888ec69a330bd41868eb91d7e08241cc8d18a1c703f48714d19849a1e24a1d46a59d9e039406884d709c2138c26e8ec71d863b2c76285651d921a9481d85df0a2d1a962b2889f1de6177c89a87330d4a34646bf85911acd0bfe23a8e0884cf1adc35c85171d8d09260e18ebe840f081c17f8267049157ce2358ec6abe305ac75855ef9d6a574c9d755ed8c8a3b32af5d43b1d6157a63d88eb8abcf1564af387af22960e540b055e7860e0e5412555e5801e0922adcc26102164904adc55e380ca042407355e188d611b476386091d91577e1e4818d03155776043830123c14e9627586090bd949b631f8ecca4bf13049d24f4580d2365ca9280711d6e00dc105803f006a130476042a9a4da3b0430595dd1d86041c92f82a908c63b1a154cf45226a0aa4a5155dd8aca52ccaedc7bf0b511ba603184d1011203ec23184692bae3b047648ecb00fe3af413195d923c2480437455d9837a07040df8eb11d66159c093816cabab07740b646e989a202248ab8eb70dd2575476146e98c961ba2aead1571d6e5754ae7d4452b9d575613082812ba9575e0448ecd08c63b0403f8ebd04c6574c75a80fb09a6018c0e2877b235a575a131c2f905fa098c75c55d788c63b04766804d00f6455c13082811d6e575675c94771d7d56f606994b788c652dc760557f8822079a3fec04b04c71914767404b84c6012c75e426385125302025c107009644948e195bd1d8d012e08394b71d8257540258eb704c63ae4140807c84c7098cabf87fd235a5122a5ad4b51d7957562ac95d51d62041c0ea816d003644948e18ec72b7a0a2475e55d58ab2041c2ad855d1d923b2c936860b24be168c2e9936085a7041c032925501ce3ac40eb82d2aba711ac2318e0924da3b02aded5bd2ba311ac70455cf88c63b02ae6d1c91d6552560439494ab9706f40e281c11d963ac427486090ace17b2ae4d56307223afaab1c24b21f647140009562ab8f0e5487d55c584c609ac7668eb71c12570c9378ec6ab873b3423591571c112fc62568bf0ab83098c15e885eab7f12b476049e793ce3ac2921d2431d6156f617e86b904c203f414082871d723adca24846324023b043e5926d0652104475a55bba24a3822adcc2651d6d56de9268460aaff107c2708456a49b15d4750c7471d95190692685808c77190431d4e8f9d423a3c23590dc9d43118c2338ea09a7b34f4ab2c5952ac9497650d8a1f0b26289a7cbc38311023b5e02a814e8edf0f941ae876e9a631a5c19d957e988b56d41f283eb188932866508cad07fa3392650c3f907ee32822b4c5690ac21c02655d25d17d20ff45fb4c9f99560fdc64f83f91a6132ae919859319560ff467141e381e6078a769ced3058a0af476b4ed39da60b047cb53358b924cd2adac3e907de0f8c5fb55b38baa130aa72d4e5150a0fa452e55b1956629841dd8a96a76f4edc7bc4f83ab623e0c2508ec6ab63128c24e8ec4ab5f138c3f955ad945628d409c8a0c9ecf0fb47b3507b8d5241ea811d02304e6397a9e4d3c914e5406e21f901a993f0fdc1fc8c9eab5704b40c546038e761a3c301868f28da52ac2d155a9821252da301c6032501569e23584631d21569628f89dcab370d1414a496d829256924a2c0d701960a44acd8292928325144b683e5128156962e98c64ab47141430055a18a3a162429c4fcd8116023c7e6494587c60fbc4a2559f81fa1eda84ed09d118d56760b683a480433b7c010808b005a00a400c802b029e054c2e4902aab3708cc1a85599858a0b047b255978d264a8202dc70700b5565634c911ea8874d94491844aa71f02440479442a5671be437e865a9e9f095c1494ee79dce3d3a05dc6f9017539869c787349c9f032c95948838b8616fa3fdce4f0ce639820aec51f0b3215f208dc1c70236157444187fb22960572ac9cc7525ee112a9b2c08f011a4d92ac8c03300620dc2ac7c257067619a4146558d8d2e4a02ac5c71713495626018852d1f1e545ea8b85b8934b2694a0a5587899a132421c847d1f215616222848b25ad121e24385e10b71560e15689af05e2560608180acaaff08cc176557da28e4d7402a955caaf70fcc3ad55798cca44f434253ed8d3e47ca8e5ca9f077629a26efd3ed0895364e6ef91cb00fa364aabbc3bd146d472e13991ca9b330ef46cc486390c612aa831c4ab20c618e2abac22317b155ce2ca8a62aae316543f14fdda8723f72ab7c3bd147155b61de8a3aaad712c408284e50a2955a60f98618aacf0ab49cd55658b2e2adaab1c76300e15586537822715ad273e33789cea3e71c741fe83e723e53e667cc9386aabf1a4c3148686aabb0ab4157823caab71744a5c555983a6491a798c3171e614b1638792c4842b097c10a8382aaaf088c7aa55558aca) (ReplayFast.packedGroup 6 0x12c75a84e9021601fc76495d90c12145c766926f0daa3adc75e826f00963ad436a8ebd01f21b2476782fd09c249bc75b86b70216018c032801103ba3ae47e28ebb010e0af48d241dd8daa3af43648ecf05fa49bc75b810b03cd01fe766815b1d86099c75e807f03b9099e9378eb7021613a40258eb501f2098c1e5912704c20a0475c841103ce3b3c3648ebf0a2e070ca3b85ef2a461eba0f3c04b1d6a104410280f9288e1ebc90087a50f960ca413385ef1d7e070c0f343cb82b654c20eec4651d81056e0ad801f1d9a449400f86eb1d7a10b47628089084a3b0476384d103ba11bc76441dd84c6012c75a80f92bb2190c3258ecf1d721ae403087f3082209a48fd415b82b605968978eb882b713cc23085751d6215640b28ec702b603ec766864307963b3a0adc1651d8e135c0ad416589e611842ba80c102b73b3c3218ecc81e71e2c75d91ad286503060258eb51d620704adc95e6802306f40088eb901e63b1c07d815b1c12012c75a80c11d9607740ed8eb11d7e3acc9d38305073202143ab84fb02c903060ad8e0901e63b1c07d80111d7206f406784d5239a3adc060948f0f19056e0798ec701f6056c76180111d72038c23a84711d923b04766813b12ba190c2ac856b1d963b3c758945707970c1c0ecd0e31d7d059620487a2818303cc76380fb02b63b0c0088eb901c6022404280c11d8a3acc21681d91d623afc871855908c103ee07b80fb0f69056e0798ec72ba203cc76380cf296d03ce76680f31c12012c75a80111d72365c0b28ebd05f203e40ad416581c6033c07082890daa0d3c28b910f2a3d056e0088eb902b63b2ca2b888b010a002475981d91d623afc0b283990795056e0ad81dd1d61056e0ed8eb31d7e004475c839902b60f2e3c480111d7203cc704926f0795222e0798e0924de3adc0088eb900c206f43bd91ad00223ae475f839129cd1d463a88ebe82cb004475c81bd256903ce75f8ecd00223ae40de80e3019e0c140b28eb103b207740ea8eb31d963ad404280f311163af436a840929ae1e840f385ef0a2d535e0088eb900c206f43f9945789c6137c76789478c863b0a445c1651d62075475a80f303b23acc04281dd1d963b340088eb9037a038c067826b0816251c0f385ef0a2e004475c830500c206f435b86c911163b3cad787c6928f059475881d51d6a03cc0088eb9060a00163d2800482cb004475c8399060a06f44a381651d6a03cc3d8494780223ae43c591ad04da004475c83991d9a06f40708fd129ae21f407a8eb71d763af416c8946a7a71b3428b4161a7960ae2008c01102c2490675e827f1d99476607180cf0a2d1f9e07c80f50f6b3ad40258e088ecb1ff470441618eca004475f8161040709ec76641619c120c5c10187e7002206f475b829502c20e4c75881dd0c8a0aa476542038ec6080c70487658ffa0042101c0111d9a09fc13d8ebd1d6e03d4a92416583aa074cae68eb082c303d420382fb24620ffc15d82bd1d760f24168401180220584704401182ca49040ea8eb501e601740ee8ecb03b23acc75f8011037a033c07080710ec61d9c3b487650f6a1e943ac93d304be542c101820b1d763adc8ec95dd053a3af427184d505760d3c76786cd1d8d4f4e92081d51d6a07747658ebf002206f40b48a37081217640f34165a482038406d80d51b2e00f401f8eb71d82082c12f8729073a059492f524182c23ac470493d324823b24236943ba7063b329e9ceb51d7e075c76595ed055149069209303abda3b3a920ce0928764c0c01e92411d6d4c0e00893c701e606f4981807100124f4a981c05d002206f40799225234544be3258ecc8f1b52d4766401184c200441308161819e01f2037c4e11d9d004676686451d9e004475881dd2531004676686451d9e192c76184e11c1205840088ecb03ae01ba0b0ce0901c2097c105912e80df4c0c75a40119d86157476781bd071605843c687ff08ae01bc0068011244a1d5aa28c5cb0aa950ee27084e309ba3b0c76595551d89250e3b1878312854f1e1c98ebea707192c761530384c2382489792419d9a382410592410c963b0c2338ec100b24e0a94ccea11d7d49060ef8ebf233e3af420a840b072629ca912c3091d7d47ae09d8ec0a3b7470c704512f84e63ada78dc46b1d8520ae2388ec08ffb0a047664751872608141328305048e1ebc900914b23c200248d846a187263ac2306c60d0bd90aa63a38ece80973b341548ec300963afa154c2a9078b192c75c42a98552190c76742a9820e44bc75b94c104c23afca3b87af0fb2452c1448ebd080e0e443508eb105520f1476446a1820e44bc75b94c104c23afca3b92010f960a2475e84071c1e3b1c27381d5249a4a621e2cebf039a0f142c7816080971ff475c804b29810f2ea738eb68647574c76342a9839a0bec20382a91c1203d43d882751d72476c3f4875907fe0c8419483c905760b4475d80870ea21a84169c6571d9d0aa618b81070552473403e8ecb0e8e3b3c3218657051903f600f89e28097041c8978eb704c251dc90087cb0f5e452c3d591eb05123af42038391060a08140258ecf01fa3aec04783130646038c0e981d505a657ac75943238626023c08380652a6e3b1cade80e681fb012c083912f1d6e365415e922506460c841e580fd27dd1fb607280e10e8e3b2c2f685ef0c1a3ad420581e68d4f)))) (q (q (ReplayFast.packedGroup 6 0x3acc09780310036008c014802f1b2e1ff412f926d25f106fe0968ec308d6002c765812b024e3acc0968ec301923ac402f8655022a00c40118029005e0044763876b09d23ad407381c1021638242da8ec50112108c3ba8773101200fc01e847f1d823adc24d819a82f30224098c5b51d8904ae0118029002203a407d80e709d23b1a005c00b1d723afc0df812b0fce3af418683fe82573afc0968ec3022a032475881bf1f26474c0058eb9039e157402f865523fa577475d831102560aa2005c2ff02623af40968ec302f2032475881cf0aba195408a83ff001647f20bcc12d1d860324758811506163aec75f8399048e3e4a095c1271d6600bc04380891d7604ac76241778d0654ca098c7e701923ac40e7812d1d86157432a95c5002504ae34181890571004e974801308ad049e75f812b1d7a04c475c80c91d620e64093412b82563b3c0988eb901923ac40e3865500520044187876502ee578c3d88e0882ef04ac767812d1d8613c427b84eb1115049e09387e702563b3c0988eb901923ac40e38085025a3b0c02f8655005e05e43ba864f02ee202475d83c9057219c43418ec50846120a0bcc12d1d86032475880230052004426784d301ce3b1c08593af1c12528475a412782563b3c0988eb901923ac40e38655022a0c4c75f8ebb079a049c0bc412b82623ae40648eb102563af43f38326825713940968ec302623ae40648eb1038e04541858ebb1d7e0f341cc888702561eaa272c1311d72032475884e5072a0ffa272c0c91d6204c475c8327872a04b476184e1064d0ffe0968ec301923ac408a80230052004407480fb01ce3b1c27484e51d9627a4762432781923ac40e380850caa04543ab4131819205d4098802f1d9a0c9c3f383fe864f3b340648175026200bc19383ff9d7a09fc90b836b07490c9e0648eb11d7e3b343228ecf037e017c0968ec309c2071c32a80850fe61e8408a91fd0ab214ac2ad8ec90aba3b2c017864f1d7605dc1e482b11b6e0aec349954b025a3b0c27080c91d62071c042805f0caa00441fb83270d7217b43048ec682ef04b476180c91d6202140e381150caa47f42ad8ec90aba3b2c02f877b0fd21dd43c787f907fe05dc75a8401031a48da327c12d1d8603247588085038e045432a91fd0ab63b242ae8ecb00be1dec3f487750f1e4aa41e69273031a1fe420092371d6914ae0e3830d0d4e3af43f68ec6825b04b40df8ebe85ff03241ca8eb0839309b475c416581923ac4014801102223afc92283991d71057e1ca8eb8825b04b42798ecb01923ac426781cf09ce3b1c07d81150caa13b476280890ead04b600d812d1d8e56ec0e48ebd0fce00c4230865502be452ca958164839304b4763803108c2008c01480110392044443a81dd24961a92096c03108c204b476585651d92056c17f429d9d961594133412d81f600c4230852b0ab203247588655022a365c0e784d523fa02140058eb31d7204b40e5415f81923ac408a855902bd07260648eb1022a00c40e4830d06163ae475f8ebb08c21564a1882478f1250ca0e4c0c91d62195408a8023005200446cb80e701d2043475a81c10eae0214759812d025e452476641bf81921a82093c7950fd21eec3c8920104120e6414e8247063249ca064c0c90f263b3a064c1bf01923af4185830d1d7e3aec75c81270f560e44a194127824e3acc0df80c91d7a3afc1858ebb079a072408a812b8f1e05e2064c12b0252365c8878eb90c9e04540938eb3037e443c75c8ebf06223aec1e681c90fce021432a91271c12017427080c8a24f049c75981bf221e3ae475f83111d760f3409483df01a2006c9588ebf00963ad420587e7062e1edc75b8279082a2e7a887c1bf01a2006c887826104d6476a887c1c9024e3acc042910f1d96138c3f394c31d7d443e018912709ae1384763910f1d85449e3f38ebf0392049c7598085298507260938eb303923afa887c5752245222e4458ec6837f06fc75f4ea188da3b220dfc1bf0f2704ac0948d970c763b323b2c0230052004407480fb01ce13ac76341bf804600a40088ecf037e03a407d876501cd0e7e8988e08837f00440df87270e5205c20dfcecf024e3acc0e481bf1d720184042812b0252195408a802f1b2e1c04314839f1d760f3475080c98f260322750c129024e00c427184d709c23b2c7638ec322b2448a3c9c79302f10e7e1ed82b8837f04ac0948d97037e0e7c936870093eb574c75a47659d8e13a475041bf825604a46cb81bf0c9f3b0c0e5c6510cb21c020dfc12b025200bc12f81271d6619540df87fd1c121d9432781cb1d9613a4af9476581ea4902327cd970c9e1ff47048ecf09c2018c130808513e906fe017825f0eca00a4011801101ce03a46cb812b025200bc3278ecf09c2018c12f8261024e3acc0428655037e27d68d1803d1d9a09ec75b41bf8052008c00880e7037e3ad423593ae92bb0bec75f46558caa4894767488b9d963b14235888a8cab57b44ae464f8c9e19524aeceb9060b0c1475f488babae38223cfc3690f3e2d823dac1cd00be03ec3b180090fe60c143c6d5ed1d711bae235943a89f7073402f80fb0002000c8d891d308d63b0c32b8ecf09ae0c248f043cb80c2082404380fb04da0e448d7887d1d6648044fa95dd1d96073475881272456099e23a8ec883cf0444a2a41dd861e482a03fc15b1d86) (q (ReplayFast.packedGroup 6 0x326766938301920c541888ebf05ea039406b806900fe012c70486490c7e095412e8259025e3b140b2816320762fc2097cecf09c23aec04383170096382423e86730d1a04bc5ce84671d82076475b82eb057a2e020ecc7e70096382402e800b1b2e016492f823f047a0d8415d8ba5080e0fec8d3412f809609d470440c980d201fc0258e09002203ec76391d51d8a44bc761827501f63b1c034807f002211f40648ecb09d23f140738ebb022a3b3c339812f09d2012c70495e10a2d04be08a8ecd1d761f9c35b86cf053e1a2475b827b126d032607d8ec7022a032476740fb80961bac704407f9d7a3b3403f83c500963824136812f1d8e3af403f806b0096382400880fb1d6e076475d81e703ba3b1404880e7061e3b3c75f84d70795077607d8eb703b23aec0978ec70096382426881dc83cf04bc763804b1c12133c0eec3cb1d7d07660978ec71d7a3b340258e09038f243c41540fb825e3b1c75e807f00d6012c704801101f61d8c8e2820728923aec76784f5249503ee0258e0901f648d2097cebd1d9a01fc3258eb91d9a1b5403f84e7022a3b3c008806b24963aec18180f3129e126c10481c71d7e12bc25d8ec51d82137433984210902202c40692010f7650cc1fe82a080ff3b34761812f00fe1b5428a80f3009638240e384bb02c9071e6cb8742837f1454079913882cb119c7604163895a145203fc07f1d8d056ea84919e825f3b0c0258e092be6039406f80d9002204543c392991d9d01fe7618063aba2012e0258ecc80bf04bc0c5404b80963ad40318eb100be070403f8ec701f6056c130828905020a1c75e8eb91d6e098c208839529ce1ebc90091ad22961e943e591b102f20ca400484ff0ef5056e0ad8ecf128e01fcae78ec682b7030475e815b1d8601fc76381651d7257140b1415b80fe3b1c26b80c11d7a098c07d804b1d6a018c75881c100be10440ad8ecb0bea05e43d387a10eb21fcc7078087001209a475d87a31d720e2ca8540c1821201f203fd4b5022a3b3c0318eb100963ad403f8ecb09c649bc75b81c100be1f9c0df80c105021d4475c40c1822a3b3c031810b2386007c891864b018106fe13187e7022a3b3c0318eb100963ad403f8ecb09c6070476191250aba01342638ec1083e115a031c0631d8e0454767807f253105e63f3957e80c7012c75a824900c652d2096c00b002205b2031c12d04c6012c75a80631d86104475a80fb09f2002c008816d0ad615d4765861d09aa237446c91ba80c7012c75a86e91d8a002c2318ec100ca013478a84d300c603ec0088d97082211a47649157288a05b475b82610ada158c17b93cb1d7504b60258eb5001617d42fb812c82c73b0c0258eb502ca3ae4ae18eb7289248043e5816282cb1ff4ae741638822383a098c1c51d6904be1e492e6825b3b249158eca824f3ac40e692428183030475c4115822a3af476684f90022049c06580cd275e042c75a8e090c8a3ae409681311d6204bc75d816302ca07147658567274905961c582f904ea10443f3869d1b2a0594760803f297e48a43b387690fb21d641e0832907e24fba0b2c2f90fce0e2c3d48eb7041a09d400580591e2a00d476284251d861364ab141639d7a3ad47048eb902623ac4005801102d504be08a8ebd09f23b3409393af1d6a042c70486451d7204c4758812d05f209d402e87e7025d04c61ca8868825f021c0058011245605ac765838b28ae0714901412d824e042c0968ec8824f3af42758011024e3b24098816301ce023c75d812f0c8a3ae20b1cec900ca01ac704846d1d8504be1348ec923ce04bc2088eb5009604b2097c26905f21f9c09741318fce0bd418983151d7e3aec75c8391080e09a443e812fa4021f2c19082bd1d6e49bc096ce0908da251a093c6c909d6145c75e86090c2a3b2c75a9457038a19140938eb88257279c70441278fce004417c82691a32572475d8e09011e0c4c03280e6822b3b3436484eb1b2e04440f386431c123b0c07984672a423b02079c5150b9a145a064c7471d7d02f608881dc817338243c680bd018a031c3d8400b825a3b0c0938eb30016137c26c81311d95002e0058ecb0172049c759812d1d86006c01180f31d7a496c76380c904c211ac92c8e08819302e40058ecb0046049c75980f31d7a496c763812d1d8604bc75c812b02f203247588655002607044fa40f3825a3b0c0978eb900163b2c05c812b02f203247588655004600a4ae280130382081475a40b982f204bc75c80c91d6219540ec80e502f204bc75c80c91d62045405c80fb0fce3b1c75e8165061603cc0b14179825e3ae40058ecb02f203ec3f3812b1d8e3af40728165061e0c2c7678ebb286651fc0df4179825a3b0c0648eb10ab63b242ac800b1d96008c014817903823ad40e382058ed60c8a0e3c0e5129105e60648eb1025e3ae41ca81c7025e3ae40058ecb024e3acc0968ec301923ac402f8655004605e48f090fb240257141268ebd040a496c75b8ec708d60e7a0bcc00b1d96049c0bc8eb2838f002c76581271d6605e40e38ebd025e3ae40648eb100be19548f09201025a3b0c32a95c50495071e0978eb901923ac402f865506163aec0438243286504be0058ecb025e0c4475d83151d9e021c32a830d1d7a1f9c0648eb100be3afc0e6877d101e06fe0938eb3025a3b0c2da88891d8904be0df8e09024e) (ReplayFast.packedGroup 6 0xd42126d02304da099472542498bc64cd2123c69128f1090e01982b1056e0c4ca5e42138c62017a104c02f003608f2103c693055a0bc2102c5050d75080e34a910c83cf147c2918ffc83c71a5c19f86de83bb111ca5741d9a2a24af20e7c35f07064d4c11c816700690736315845d0cb5072634c82f2838f0d7c95e8881082e0e8c02a93d08387172c30f41b1863a506c3f886bc833b140c9f741798062007c0a6400b80163c8478382bd1e3105961de8a6c82c7454c2f6415f8dee1bfc1d241319d1e11c474b412f8e1a1c94a33918b033a0e9431f931d26f504b613f84168257556420b41278a421c549b485550b0610e44d2411587e60e3a089c6930d0903ee21c847d1edd03a614c835d07fa0f941e740c98d3a4ea2063c43928390316349955f05da1a744ed40c387ca312a05cc3eb287901fe34982ad0d1501be4aa844500c700d431882af00bf123c95b404b8472052c1c3403d8ba6029422384ca80271a6496840118dfa1bd41d1400f87060e24091804f036202b42e8814e801b4f241fc83fd1509002e0059083058a40fa005c2cb058240ba004c4b126e2007c28c40078d3200162e384cc80071a449724001800a3ac49e3800100063af2000cebf000e0444763800b1d7200240028eb10096382400080c7018603a418484fb1d9e01c43b187b528f9002e18280008013012c70481c900023afc184930280072574000c0051d62001c074804b1c1200040628009000600449d7400980263af40258e0904d6002c75c40038002012c0048ec51d6a003c76180051d6238240058eb900061d8c3c191c5227a1564af2886c80130014758804b09ba0032001ceb500163ae40028eb100963824009800702263af4000800f1d8603a4038800900063b04a6385592a56452c436400b80160002009c001018a0014758800701d2012c70481111d8e0046af4800f1d86135c169400f800a3ac402584e1001b02e4767400b9d9a192c322806f1d8500060028eb1000e03a40258e0900ba3afc0e680011d7a002c75c83990f523b340078eb68017000475e804b1c12001c088812e8003002c0258e09000209c413580131d6e082c75c4001800e03a40258e09000a3ac475f81cd00023f4475c40018016012c7048001007a3adc105800701a2080c12f4001800a3ac475f81cd0096382402e800701d200048d140098096382401f80108003002c75f80051d62021c00080091d76003475b820d0026250c0084013800e03440258e0904c209ac12f8eb88023001c074804b00e23822006cebf0096382400480051d62073400380e90726018a005cebf001a3ae400980111d82002c0438ebb042602247628007019a3fec02f8eb680c746c48da952480bf012c704825704e622aa008c007009638240088ebd022211c476340118026021475980090716001475881cd000e012c704800b0022018c9d78eb5081646c4910878b031a1fa402f4063809611c470440138716001475881cd000e03a40258e0900ba1fcc8f087a123a603ec0028eb1039a001c074804b1c12017400580111d8e4ebc0888eb51d7a472420587f91d66577c0f1400f8026478400787568027001c0888ec70096382404381c71d750036002824507410016003800502223b1c096804b1c1211d4764856b1e35001609680131d8615ac7648ebd001a3ae417c804b1c1209ac00380e908ea3b1c002812d00263b0c2ba8ecb0ad63b2475e8007021e3ad40e285f302f1004e0258e091d7a003475c812d0ab2004c76585671d41004e17c804b1c1209ac00384df00260714af74013800e03a4009400d9d7a04b400380e90196012c704800b002205ac395839d04ea00343b18f44801b018c7618ebd1d9a0044005816b1d7e0bec1ce812d0e5615646cb863f001a1c042b88eca80c70044005816b073a04b46cb85730395003626f87f5000e03a40258e0900ba115c235800d275e04c43f94007801600440038ec300c603242798ecb039e3ac403f816c819301fc08a8ec7000e3b0c0258e0908e247aa03fc063022a3b1c0038ec30096382403f8eb1039e0a7203fc1151d8e001c761804b1c1215ac1334063822a3b1c0258e091056001c761842500c63aec04781151d8e001c761806b00fe004406480e708c23afc18985ac81933afc03f80c91d720be43f3804b1c1201740038ec309da3b142798ecb09b61f1c08a8ec709ea3b3c35c898a80c7018c03f80c91d720be40258e0904d61f9ca4a4115822a001c761812b024e3b140448ebf00c601fc0648eb905f2012c704826b0fce002c00890fb07160e64af8412b9d7e139c00881cd03a2070c7588ecb1d6a15d430641279d9e3afc0038ec3227a018c03f87e701923ae417c855921c64934758406380fe032475c82f90fce012c704826b00c6049c75f4063800e3b0c005801102da15d476584d509c63b1c08a8ece800f002c0088007018a04aa003c00b0022001c1c595f1000e03240af400781923ae40318ec70096382403f826b05f2092c8e287630f661ffc0b187e708da3b24005801100e2001cae584571d6a15640b68eb1039e3b2c274894882c7002c008812b82564a740b284d909be3b140b18eca82cb01fc0648eb905f2012c704826b0fce004a0b1c0631d8e13a40258e0908ce5784adf8512825701fc0648eb9009604aa064c04b1c120324097c6eb1d8d))) (q (ReplayFast.packedGroup 6 0x305612386fb267130360f7915e97e3015c6cd49f793ee2f7c1f98b1c978b2c2c1f88be293431c5c38c89a0976b10fc83149c7938e3a94a5890e8976301649654b9da09a09b473446618dfa1be437f86611bae4aca5ccc27b0cc92e06342868b0626549a5b0c43f2901271e4e395a71d352d4e2e98556966b43548638673210d064e38791f70a8e1d8a0c7c18f032606447ae418f8002063c77b4b339b6e0bb2287c08d0a1d2ca63878d171c05041e083841c859f1f141674b1fa1ca43ac23190f084f309e49064b138e0e1c246b14af5a2061552571c4431f65246e6da891a9297252c5718d2b076e2eb2571c3b507662f124a5cb9919920efc65448ff86be0e9247dc70111bb14bc29680348e070fb41f38c97249e2e7a206c5931651025e04b840d164e0edc5a9440d87660efc599409795c62bd41da8ae68083010404b439988664e7a1bac94b07323b6c2518fbe86df1a7c869409d87ae2c4c6f182ad11fe23ec5b08b0f163e01fc04e80cf07b20dbc20683b315c20cec3b889af10fa12341ba440d881a1c0a04ecb131bc60f5c58f930b0d662d845878b3500fe23fc47d80e7013a23725b0c3d71626559c6f14b3580fe13c49854b1f9626378ca1583d6881b2c4c6f183d728f61a7458f8367161e423444a875d081a2c4a58fcde3260e0f5a1b6c36d07d20fc45a2436d98aa0fb458a409d86721dc404e89af019a032c24b887d06da06249a04b0d8b1e2b1a57ecaa3077629b257dc5a913ad1dc61568770944b08cc1c442e985d206ea500c589157927d60478a00808b01143c749e9872a3ec24f3c0650092554a4edc3e315f526ae293857a93270ec4531498d944a04e4536498b94ee2a0c2c48a788233075420c9226812f04640c980969303044428b495da65637a24a7c6ff0a4614945a89318928f1be437e865c928705e40f24937891e000a489c3290cc9243e533859114c523761d98ae091b314143604631a61200d4318895291570064a94488b8a0e3d9a444c69f27dd221ea708a9490fb08b411a803490db03ac7a348698a3e4e2a433cabf144e04e453747f18b321fc48184857814e111c7ef41979eb220bc384843d0a0216441cf8601032e3eca3fcc7f9153d206e5518a3f077229b236fc50b0dbd17ee2fd881a9067177c3ff482b82ea4652407c27f1b6e0baa3a7c74f159920365678aa303c228923ffc52727124b6489447fd8b2a31da3fcca3b077229a23fac56725b24e223f9d1cb15ad1fc69b585df13251fb637c86f30dfe05823f4cf3707c60fc45a047e78b2e30f23e7c6fd0df21bfc9e58db72a6619723ddc9130f762c6a3e3d5170b7d1eee48983e718951ed61f1875a8cab12b432a455f8b0e157a3d9c3af083d0d0638d83408f631c3cad247af8b8a56123d5c48b2b111ea62e191828ab704442ad47a78d3251ca0e6c72703991e9615d8c448f4717447f844878b86121a13ec27d18291e8619f95008f2b1c9ca7a479389e237423c8c69726991e3e2e29248855306b4154478d8d1e54e23c5c51f2a811e2601690588f0f149c9e0478386d64cba355c68f0d551df63908f088b6f0fc42db477b87e24c4a3b6c01b0ed91de6388933e8eeb42744794773956a26323b5d25724f11da61b48b608ecb109421785548ec701548c24761829a054402b92e28eb3173430f44b580a6109c25a844c88db1bdca75413182623a3c236846908ca3a32098c1310eb211cc2378e948eb3435c23a8e88826304c486c47578b96167c30b4751828e050481b474fa29a2a823a6c4430b26553a375c705110a464c41b86e128211ba62cb8dcf105e20c441d887320825042363c4f90d811a9e3ae820489b7136c30046a58bb21d32350c7231fad1956aca80fe8bf74e4c2fd44dba6e620ca1e7c4db079d075ea08843f1c09058e0eb81628c9f1884319460d8d324b122fbc5cf22ed17d627b86b48be705e422645ad8b9e55a22bec4491ef515d628e8d8a8ae30fcc442456d8b2a26ea098c13121cd158e224844f00a63e222adc4eb27a514ae2f5933489ff0fcc04a911305ad13ee2e481831ad513d624795510a5e053c02b804f12a9139634f8f1d2829138e7ec86ba89c336a43bc8ab689bf17442a7438f8a960e3a26dc087240d0b2e1658ed31da913662908edf0e1e40c42cc85df26d64b3caa0812127622fc4894861d24d64b641b3898089af354c30c41ff821a07fa26ac57d023e15da269c0570a96456c0a944d186b60f8c1bf412f86ce04bca2644c7987e0e0a258c59f0e7512b6348911e893f0d744334195844e20ec3e7819489031644220909088af0a64683442387ee484a20fc3b314bd102e35e885722121d3a1ffc6c70e850fee290848f2aa215521e6c3cd15fa0f8457d43cd87d60f9459a43cb87e60fb460643c580d64cca1cfc7090ec10e76746849f1d150e664a58fb686230c141888bb4871f015c82a844e8597024c7698f9505963e8a194d2c308c10c9e00e802f029d0c8e0688b0c838307047384311887a2ec2185c145027e40da182c44117610c0e33594668203040405842ff9aea0bde8f8941485eb43c487284711d550b6e092909285a7179430e84e70af10b1633b93e9079d0b063499280857b0d7c9cf9028855f1a5ca5542a982020a8602780ac853f10fc3119066853b1c44990870084cf26ac3324263963e0b6a12ec68f0d26) (q (ReplayFast.packedGroup 6 0x383c5a994db00b25062758c44500693a8e3b280ba9d33275c3c74e9785224a7c1464e95852256a414641b5a6de06d2747c1492691079e37d81e692271bec37f891283270c9c1c34103820602c200bc01703252bd600b8af493eb005c4fa450f802e143a47dc01711f5237600b88dc9237005c48d4631802e18c23b1c0170ec5253e00b894e90fb005c43e4751802e1d420e7c017039d0b6e00b82da9ccb005c81b4e23802e417a185c01706150a7600b829c857b005c15e4e1f802e4752709c01724bd382600b8ffa817b005c05e4e05802e3f72701c01725f1094600b82509bd3005ca9b4d2d802e34b26ebc0172a5d367e00b94389b37005ca124d8f802e363a3c3c0170f0d365e00b8f149b17005c8154c93802e4b8263fc01726412d4600b93089397005c5a84979802e31fa480c017120124e600b8f248f13005c3c4492b802e4f0a47cc017263523ae00b916e81cf005c0734035802e00d2470c0172205236e00b9106873b50547aa8439043a0e72469d37b074923366ff8df09193029c178415d82ba4f6a256d139095a12fa461c5a3231522fe89e866491731c449bf48b384ea395241ec69925011d36221874d0dc21b8c41e8632915f0fd49fd48a98e22080a451c5d529710b3e1678f548ae3188c73245638e325312236c69901520bc21e9c75d1e621af21cec8e71ede072408891c6859f0b3c421415584660cdc1c482950f9a1072031c445088e018a03fc2ad02aa01fa037c01700de111c4aa43478dfe1f0a0d3c56322cd0576099935c81bf005c46e8fff0069037648e83d30cfe259a031c017089a53fc0c4806281b7005c93440cd802e324a057c017045e2d4431788fa80d7367c10240698b8e499a033c44509bd019600b8145264500e639793b312a1009e08f816c804b18a4349868d05a246fa011c39d1c25005e00b88c302ba009401c80230712131c2cf933b2549008e01c815d1fca00e4461815d0e1a03740668023002e009c2b8859f0c12054c8768e1f284247fc8f480af27ae0b9c3df834e804f0574390803902ba009403480650046005c39a917d0b3e054c01388b311a62334876806700d622a47048e2306f63922035c7bf02b9019e4598025118601ac034806700ca036c145833711c222bc11381a681b700e40ae870d00d2019ca2e846d0b8616e449c861a804f005c01c815d0046167c0a988c3004e07cc30a9421089e387a01cc8c30832057401c8025070622fc2eb8e03098e0e2406d80cd2916168c49a81f880730574495873502ba22fc2eb802501be03340348067004e008c00b88a30cda145c01c83471396054c2278e1f119a22cc45c88e108820dec4bc48a382ba22fc2eb8d97007100960ae802511463f9446948a3804a228c0ae88bf0bae43b4464806b0e46019c293858091930574386806b00ca168c47c8130914705741a388d2804b00942ac815d0ae2167ca64457193060572012c57102ba362c45188db02ba230c6eb917d0e1a037c0668017004a08f40df88a90832230c0ae870d0046005c0f98611029e4d0c70286991b3623ac28188c89baf05744618d958e6a23be142841691b7228c4618023002e1be41c2933b029d228e2ac815d0072236c39088a291b70574461801723fe173c0f991e9275a51941aa48a382ba43b48be80170046054c38680df019a0094a108e1f1d62375c6ca81bf048121ce233906a8ae3057475188be85d3160c4c1415d9186057406685710e1e174c45181f30e8621cc0a4893505d20e22451c8db11de3a5c4618de9068a0c5c475946b0b2e1b047f0885a8ae315c42d58e9701be230c6f48345130201ac0328e8e8ae3057499d88c282bb23bc6f488c310e615c4a2c88b90e323a5c19b88af11460fcc035806502ba087414288e1292e23344d088db0b32172c434885528ea4d0a4d0c59729d905766f488c310e615c4a2c88b90e323a5c1a288eb00d6019c011801707120e0c0a786f91c0605742eb916111b521ce74a88ee8ae301a403383a111de228c74c89a110e63a5c4618de9066e22bc38285709d63036c066861503f137a66f488a89d431a4474dc5cd26853a662c788d29d2f105c4614e959d2a01a403383a111713a561d888b29d1f43b40984e898b5604c270fc06b00ca387c7bf8f7908ce38826cdcd9b00d2019482b826d1ce537a6477806900ce0e846f4449f8a3a127a738c14926321bfca9d4e0f82924c6437f8550934326843974e0984e609b48104e05802e1d0c17292ca9c0701ac033949c9bd30edc45c4de38d2a4d0a6ebc017004a08fa6e8c14f070d366e03480651a0f09d468341af835e4c326cbc9cb28b9362e6c588a90cce230c0348065002e009473b94610499365691d88c29b17230c0668069068a19b44df40af9186033400b93d72976080c0574d758dfe536a6a9c1492a7534ae2e29360836702bc0d94d1982922d4a0e4c0a90391272e035806900ce11b49aa493582924d24a9d48998e122262461c06900ce0e8449a88c31f8223ba49cd4890e8524d68b688c3122a22e449a866d1d3124d645c88c307f2272c38e891507663464335872108d624e449a869d09c5272e035806900ce34aa49ac06b00d2019c3328629126a1a7c4e54d2ba0ba3eaa68cc06900ce019472983951c55341e1348e5a999309a471f4c558d2e4d0a622c39307223e824f4c9e920c9) (ReplayFast.packedGroup 6 0x3ada162cfb70589471622e8664a34f4f7c2938e229d630d7c3948257074e1c440b38ff513950b168d391c5058a3ac44ec51c7a6763c92758c36126ca1cb42c187730b1e172c5618ac50c461a7c9488aa90a4a0e0c1c2938b1f9608bc0a18eb0858b1c548c9858f151629e45278ac3158a0d741fe82990d3e188c16251c5a34e46ee56089d8a34f469c26c91ad236f1c1443f91f913b216546d28e2d14ee03a454444d9a5de166428f84d9271546d638883c51c4546c6a2183c5019946be69e89d8a35b4d944ee51a793b246962cb8a51159a409c5654ef792da052477b51a39ef6272c1c4519588ba457a8c2c3631ef6077463f5183a12e0c9483e4f158e321cbc43b875d10e2211c7f186231b1a1a7c621953d07fa3c524f0c69f13c14566382887f23f20ed48ac515197560ed44c550e78e0a221441b875b10e21cbc370871921ce29dc9ff8a74a1cf1c6453e45258dfe14947ebc52301992e9e5c983e3174d32be1f283ef18a12de68738ae507e62de25bdccaf07de0fa45bd4f03866e0a5262bc3e3148d16c62d88bd907d6315a60cc72d18320fac5d54ce596d20fcc6134b4d969a2cf41f68ce497c731441f28be29807294c1f28a8e816b4fcc2fa80b49683349cad08d1c9617300c5a083e51615300e1f383f318052b1e34c8ac6969b0f841f38b4c9acb1a7c1a0417d819e05f2610cd65184203a467a4cc78bbe40b2588ca81076e28fa563c71104660cdca0294290f9e0bb2500ca01158d2bde8a88af707ca2c4265ecf03198e32f2781c5930b1a32ea61ecccf0b26330a61ccc3d0b2630e263dc58918f52cc61f88b309bc31bfc37c8217128d331e2c48cc697ff37847814187830e2ccc2de86ff2a912cce0c385be851f2ccc14746618de619825e2c417083207a44754b0797fe3f5a573cb07178a2d3256fd0fb15ce0fac56f4b7796ee45de1f883ef15bd2dde57083f316ed37460198031003e08f46e8516f82ae0e128acd15914e545b68638237045e2f9a816c52b0a4e40b405a515f8dfe0d942bb50c787060e240a28c7e97bf431c62683e517bd2f9e63f806507092f565ea83eb07c22f9a5eacc9707ca2fa23d2d5b50f4a4e745ea4ca9877632a28add41f14e945665508a4901d22a128abc361228e4c041ec4ed787060e146bcc2091dad064e1b1819291b735e446d515187e60f9c5e9514d8bbe135a8a5c43d073d452607284609f2b175c7ca512fa0524da2893d03102f23f027efc7b10c5a17147ef51258d32465a88fca81076a2a8a88ed51915013ade3878eb6a22728c41da8a2ca21f28b41d88a2aa21b076c2f6510798fe440e7bd8384a11b147c2e285b90b7e3fc42f595aa981f40c47e0845d09a92f161f98c0e96432f1484683f3164143ee1f983ed16f543b636b94c70cc53e3e2e187c6830b23740c28f8ea1d70fcc1f78b10a1cf0f9c1f28adea1c70ed454f4bff87c20fac5ff50d9a3420a5286bc43d1a9526fe0688255137d43564e28d00a18f0f8c1f78bfea13b165455c5093a3ee053a5cfc3e3173d40266cf9008a12323842a7508d86e60fbc5e25087866e47a2841c5951579419e2eb951ca0c704949d5505f81c2033c1a74b75a7422dd282cd11d14c53d767ae8ac2960f0fac1f68b06a0ab2884556809514a53f5e60783e519c90f361e68fd707ce0fcc5fb504d8066007c11e5041a6f60e8281bc51f0b0131f671984ef20512f1e64283bd178d2f065e083bd18f905f60f485c902fa4b02295c5270a55086e10d8688a04340841f783e316f140be695951b1c6540ae0f48418a05314842e287c7024216fa810cb8507ca2dda6e6c0cf1b993ffe08293109ffb1a3c35486d69ff755b45344ff18e1e14843804fe18e1e23847014789803e1e221d5c35f07564deca744fdf8df618ac7bd85509fbb163c51b4f7b82963dea3a8c5d30df61d442a84fd986ce234c1ed4fd787da0f322b7c6fb0ade196a7e8c6fb0ca216027e0c78b1f813f2ea9f85509f8b1e2c2cc8fc1889a21a27dfc6dd24a20a3a7dbc2571f131ca47c44fa394c616245324fa1a4c648ea7cac47d0f1d3e4e5a883a295eb148457a4f8986be0e8a612c5df18493dee0a180349ebb162455c45198bc216e424394f70922125428c4af58e1e25fc8db450b82822bd2253c50b0392004c25388e693bb4d741b08383045e08dc38882db13ba388c18581431e49277616d89dc9e8f35241d88cd09e8b272c79dc5291c45363e1b083db030e363c79bc1f51e630d0c20e4f2586c20e0c11b8f2187b64d7478ec121029d3c6e47080669e3310e4099953a9e2b567c35d4f098d3e081277bc94f0aa13b6e35493508dbf1a5436f44d78a3e172c26b4ed58b3221a226bd0310b32135a4d5c5df13553b4e34a94728eb3142c3ac4ecf87ca50f2766c47d259d3b2e0a48e8f29b53b269b384d89d8f0a647a94ec5aa164e421e9c69f07a53b0e31493a89ae31a44a4149438b9a50b23f0c6b10d66039a276c6b1287e13b497247df928635c23e0c549070919ee9e582b68c6f1c1c7e544a18c461f7c3f088370f82212c31b9505094219ea760c05911c13afe21c8133269d3af621c948089a3089c2684ebb86860cc40734eb99072211479d4eb78a3e388a70bc32b1c2b0ce407344a381a6038c0fb417b82f6367a24ec0db0d19008e0118e17093a128c70a4eb586a60baa759c5d30292)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa3c04083cd25de0e7495e8bd50e321cbc4389401160d0e761ce8c0907ca337a1cec3eb07c22fe2147c0810e224d941b0832b051e05fe8a3823707b605fc7a2432ba6ca3ac495e428f81d205745a7808126ca0d846be9147043a2b9c7f186e30e32246453b415d8e5a05745938d3d07562a7c1d58b2706560574a02823301d20a3c6f9883b2802293ca77839d1a152c9e689832a82bb501404080e902ba2c9c5a0859507c22a625a0c59515112c9e040940502ba08cc14783ab153e03a49948df304c250045278d3519e90eae074940526520f841da8a70865703a4a028c7c82bb4ca411987272062147c76e814b0b321354434845d089a1a647e691b4810303a4195815d079a0b247db80810b0630640fec1491d1e07f20aec15d065603fc07483ab1607301c47eca1707e629223aacb2707e62fa227dc3cb1695127e64b83e7164d0576074832b02ba0b247db8bab01032c1c5a6872f10de21c45ea83cd0e0a26947f1862308720874738875501020f9466f84fb19c1020638280811816127c5fb4755879a2d344d284391fc6087473886230e5e21bc4388bd50e0a0fac1f0808117f613ee28e87551ead0b261648c1107ca339a164c3eb07c230020aec32b01d205742c18c191d963f7c15fc3eb07da283a0aec0e907560cac27d88fd057e12fc1648c291a3a349c28e815c91fb13ec1b09365057e3a3c98c81490f460f6c0bf89ca857f0cac0748b4f15ce0eac6038c29057d13ee1d5832b193a23f403c8b0318521cbc438881d168204cc9af823709f52c0e19580e90756327447e83eb00f2294a47ec0e907562d3c5738b4511fa30a44578c0907e62d1a47ec3eb07da2c0ca6a88fd16010eae39482570755327665f832b01d22d1457380e906562d3c64e8c29087e269264ec0e90656301e1f583ed076a2be25a2cc9d168a0fcc6034c9d87d60fb457f4b4f993a30441f98b4e993b0fac1f68b08865708cca02828f06552eae396858318fa3b2c5d583e1151216245454c7d98fa2a141f38a1698fb0fb41f08a14969b1c5c38c8c2907c23272527ccf307c2347a195d40526520cac52780a70e2a03a4130872f10de44246698b4d18fa33d44578ced07c2345267accf507c2348263ecd35115e31f41f083b5193134d669a8f15194d34d61f083b51935334e38a8aaf157622bc6694b4d969a34d2195c32b1a2708cc97d4b4d99424e1a195c715280a03a45a6880f0656550c9cb432ba80a08cc14791250655203e4078aa0851f19a4147432b81d25014195858f1977538c545480f87da0f8459f432b8e2a03a43978871107650148828233169a32eca14880f0656344a407c6fd0df21cbc43b875d10e2204c21f89510a0641dc255869d08aa024c332880f256532ee8828b4d26520984a77832b18fb3c54652432b87da0f8459b425584aa0cac145427d8b2a163c65d40e981d208cc8a3827c940352a4266427d81d208cc396827d1402289419b8e2d1f7e248e1198a25066e38b449180ad08924a948f485ab18f938b60278049101e0a2a056c337144a08cc97d814b1182203c8e080ac940303a45008e2d014d440e39386fd238a31fa053c69904662894a148363223e4a9405382f322060bc288fc46d0392440e19582b89f7f08cc9328db7118138b60749125140328043828885106e38b44ec4c7da8521bf437f8a25046645b40a288c10cd2203c3258281086e55ac0984a0181d250a451293290296280463e89d928520d941b186f92652160c9f3915f08ba468a63ec5cb0b320d9437c86ff0a9e457c45591b4940303a49949103258e2762460d42904660a2c8d08077118203443f648c98dfa1be437f84371fde19920abd0290932038c0ab8c7c84fb03a4119871104fa28941c18337158e1f3c46082a9083909f613e80e904661c4450086991f9a2894a1487cf119211b400f92a491931a6438887cf119231fa500c0e9265209f42248a0113b1130e220843f154d09f6074815501d208cc147872d0e223efc34c8fcd144a50a40a586ff0f9e31fc74b9265088a09f426f84c30b5211740e6855b138d130e2e885992952130c86cd13d138d0a3e34b833b051e46841794fbf81d208cc7df8e710e222894a14814b0dfe1f3c84e8339015a0bc43a0854f0b0627627dfc0e904664a1486c8d31067636dc9da8fbea1b303a494288ab04663b743888a2528523a548d1854b0df21bf43e78425213a33bc959827d09d62152817c0e3205d427611990d9118137ee388804b1bf533f614a87cf25ba2302074cfb701d123364a787a322d903a607493f701d233f44664e2d9c5a42742ca862328222a9a67ec66919f9233646691b6996711046594a4f8e5a4542500d09d0b2a0034553843f216d23365008a4f26ca0d846be910314fe233453e510393b20ed47efc58f153535f6388851f20621e2c0a18e22949f28043f889d90e0a163c5628a79001a293c3b78a8a8fe3172c3f84a018e5a28048d74cfda2ae0ccc4df4cc38c5a440a500d1bb13b2160c500936506c23f7a500d159058b165c53d40c7818e24d2074cfb7058a03a467e8a0113b130866108cc299fb03a4162911f288627748db4c2b89b21d0a074c2c50e2a03a4586919289b3363c243869a81d3474ca2182c513ba1c54382919310fe13642cb91f9185635f466780e919f9474e162911ea3934d941b0935d0286) (ReplayFast.packedGroup 6 0x1eb403080f10622026413283071c99287695e838306c6105c90b9147150e287208dce251c6e390c722811b1c912a1e139826d204a405c339901c917f105c390917d0b461efc45f8419021a184436582e52685292e5438aad059e292a45fd1ed0e4245f42d18419021a1854308934305ca0d3c76b869b061a1bf41c08bb1117e131250ecc5b143a337a706ced11ea9382e72a84631cad37fe0388ded84da21ce439847108d641a2439c87320e136e673684631cdd1fee3fd8e589b63398c74986731d1502fe05f8db108c641747174db192de0e4c73d4071878e1f643b3807110da03dc79984671e591eb67058e0d073a384205fc0bf1c72396c3d68e7e9b1f11c42338fbc9b1b015c02c83889a973a9c74e86731ccd34d674f8e690ce63aba696c50718e9185e4af94928277185c42a84f30275236e37d86f711b5349e08892c8965b1a6c59684c49a3f473403b814b0711347634f84e29a2b185420c4d138a962fae2228bea9a172b442c58ac899fb14449ec8cf58ba2149426f8551088a050c679ca47019933c6904920d071133b628881308d7343dc85786b921e1258607280d322a62582673d19f242e0e0ca1b8388981f1c449b2836126ba330c6074ce38dfa10da661c6fd0c56330a545c88110521ca48fb491f9592247c56b4a1d99c6287454583e719cb3d644f04ce38a3a338448c8a7c99c31474384891914424fb45474cdf957228d434f862313c24a4441d8aa71eaa1734a1682231499075e28181d6983b33c414c8c1c909b1104426941699a70a646114c9d8a02354264bc981200e107263acdb90d81318627987ab08c1316e5de8bcd123e2f0a100c383070a01541004c2b8ca20e9a614c4411bda3da260cc05724fa00c40a74c11815a19ba607c5410e012306460838898171c24432883f088218cc37286ec91af163c46b4c099076211ca0a8db118352f562908bd5084e16fa4a6c75112992e7e5cf8b86960716248c94ae788723eca24fcb03093d1d565738754980f022c06580d706a60bba601c6330a7b1b9429e4435830610d217ec505040a568c1be86c10bf20bf40e291bc9803023c04582f097f74b4c8b74bf99d923b525fbc3b717512d765ae8c5a97eb1a7c4a84beb948e0e125eac521266e38ca5d5c3e907d6290a5adc3eb16092d3e2c78aa8969b163c50e4b4b87da0fa458d476b8b863152063c0c725f503a6074876b24ae29ca3b5c0e90ed52d1e22e8b458b5615da5a0c6f9167f16ac8af4b0b9bfe31f23b5c72d0ed62c2a59cd50b26092c9e4738d9700252c4e97d8149176224d2585c3b714612c2634f8c431b1a2fac5fa86ba931b263455e4b078e4e147c2cc8c0e8367141c6a1417388720a3a0b8c17102e653ec06781d503652c0e1f683e116492b9e1f683eb15f12b1e34b952c948f1bfc8c247cf8dea3f422b7c7270add1d362c9874c895b175425646f38de61f3a0cac3ef0329056e19f815a93bb0f9487545478a8e418a4d2c5c926b1253e2e98e0e927325b44a747ab8b8e1eaa434c70516251e8e29187a289eb171c27a42bd8e220af2414c35f1f2d18b6382882887f7171c1fd415b850a056a037cedf00dd189634995828877163cac543c38b8e55421d5c0f524610e7613283c2865731d4696428f88da31847b7415d8876189431940e9a28202067db828f02ba02040749443065627741ce8da52aca0fcc1f2933b0b2a2ce21cec28f0b060204195944313ba057407483ab27ee2c2c8d294430a4a40c43c58869028618b2195c081051e0574074839d06564cec560439d8102510c147836107b60e748e39564873b451c11b822f0b0614942e289390f1e2b042f08d8e851f0a3c0ae839d01d226945238b5b1805291e52683e51511269652a83e515210e761ce815d010205244b688cd27ee248e34d92c49183015c952462d8e4e135422e91b089b353eca13816e873b03a40ae828f06550b2616483f307ca2cfa195c32b07e60f9450a432b941e0f9c52342c998020f9c584428f82ba020488b80e901024d944ee87150e5e21e441a887110760574792935d06c2451c1ed85c50a4a04840668237045e0874396828f0cd20b242d4854f127210e4222878f0c72175c6728dcf22c2352a164c71118550a3e040936513ba1c54397887110760574792935d06c2451c1ed85c50a4a04840668237043a1cb414785a90a9e10e42228639016641547a0428f8e221d0c9fb84d882bb020419b823302ba0724a02872d124605520aed405066e2894119815d1c5a02b4952415da80a0cdca1482330e222b1c67e40ad944a052ca0283371f7e23040568db721390206074872d0102057414782c90b060cac1e683ab262a0e741f583e50b26338a1d5c14929490cae2c1956506c24d9428f87b10c5618b47bd935f0aa63bcca8989ca85930a3c0ae80e9065603fc16483ab073a269495e8881160e08740998f551fc6210437193e2934b03a40ae828f065603fc5ea871901d20574147832b01fe0b241d5839d2a862c1a1d5d4d902923a3c5ea953b0e3210e44d28b068657057404080e9079a0cac581428f82ba0204074828f07564bbc6d283eb149f165454c43ab851e057404080e9079a4d941b08d7d1b4a16541f983eb168d0a3e0ae808101d20a3c1e682c925de0e741d5821d160e3d547f188410dc61c6441185391b5a2f521d5c0e902ba)) (q (ReplayFast.packedGroup 6 0x18407e833f228e1b7e9c2903a8da7105c369935d01fa01849df903a8da703f420b833f1af103f636f80fd03264af436987730b4e338446090e5146a110451d46df8cde1b4e07e8193257a01842638383228e0e242d186fd254a006420c861103ea07b416087e10d9a44f420b93850d191b368df9217082d03f607e806106c24d7402a814f024255741ef4101996632da01fc03f072a3b6207ec0fd02021dcc66f85a7043a3aac366827504da42bc83e919f27c21fea366ca41145e283451d83e729d91a2618982b0897328845138a1314361c64a4b415b8d0e1a2404880da8203018439d87350df20e1402a84190b46053c30882c1041103f620c841700c24efc337872119be45f408685a30e62184447f82c1233e1b2c31491bf227a1a32030c06102b603f4080923b04bf1f341c4410199e203f603093f702b6451c20b806102b64af40c98dad130e12e436680fd056e1dcc2d3921704be383c36f81011e0a33845bc8b8316da2df2366c7a12a661b6225cc15b228e01840ad8dad130e1dcc2d38e4c81fb056c6d6898700c20d243b985a71a8212e442a80fd0892109434a89e321d903f642a913d21ca0c4434a84c50dae03f405544b98e221b3495784b9264a251c3694e4d83264c3415b92bd1cb210041b98cdf049a36c26d6c15b1b5a131c3b98e4d19be105c26392bd19ce143a6d6c41900c224446d64e59a42e106a72ac0572125374602b844e82b701840ad8fa124191b4e6e8912282b701849fb815b0832393472a86d31cb21d0476b8363047a007c72488549cb31b4c0ad8e4d1caa018436b8ed706c608f400f8e5793c62152369c0611cae1b4c20b4e578832056c72680610e22382c07084170d9a1c4476b835f1bc1395603085a70e6a1be49fb8ed69c9b36fc0304e4988c246648a94e43889204c2705d12d247d056e20b841900c20d1419f86d102b6337c1d08dad1c161dcc287c8730cf112668a9850f000a12642e046799506284c33c8a449c17390c8be4dad8b4e168c30892809a9f1b4ca544c9593c6194e32992c287830f0472e44b989721122501c05525050f06836847120e90c96136832507821f643b3886d1e1a11c4789487390e60e541c88fac90e73e7c8304717a0a2119c82942c9872a0e447d48e2b04da0c420aacd67087a353a030c0610e2e382c50181551e4a0b246d68ac5192a2b6a04cc8730131382e0308dff15b636b63df871699c33aac8258d4104e2485c857471780c2280c6708e0b0e762b6c5628abb147a147438b83b727b636b453f4e4595b62aec5698e398e2a525a705c66f130633867058ce10b4e0e24952801f07061be439a86fd257a168c20c841703ea339c71c4e0b99c20e24952804f07061bfc8a381930b464fe43a084190c164b342dd4ce18b4e338470587351c871be476b4e0b8b4e3384705826b0b463b5c37e8363047a007c20c841703ea38e61a786cb01ca1df2705c88103b20c9c11e4ce18b461c4420c84170c220b943a14c6f98de113a135d19f082d018638880610e5a169c3b9826b19c2337c7058e3787060e2437c86fd0092424a705c26108020dcc13c8287045e08cc79282b71b613386678826b80c202041354b75884a2152135cb751c16018439685a704d6112474d85cd027712ec09d426b9c16018439687730b4e09ac75590e5264a11c487891230062007ca2f426b96ea09ac588c0590892113c4a18c6e84d72dd4030872d0ee6169c7058eab0e224394588836119c22ce4992847120fa43c489184e71ba2250c0df8311022209ac8574ce19102076478e944c9623018439685a70ee6382c8728b751d562c44992847121e2448c019801f047a250c2618ce1294d2c4610e81d916212dd6030872d0ee6169c7058eab16ea2304872932518b611c49af90f122463896018801f029d3846952838898b73aac872932508e243c428887ab22452dd670580610e5a169c5ba83611c2201642278031084a053c4408b3918b62152708c0610e5a169c3b98e0b21ca3aac1c28055029e00c49928c6188e2448c8784b7580c21cb470587730b4e318402c8b7498c308745884b759d564394992847121e214445ba8c6121e92c460308b11105200c42278e0b1c220182588c72d0ee61c545888fe319c329f455c8ce11585384639687730b4e1c44440835f10523e2409281cb2649383e06880e103f1382e0308dff8e5a02043374db19f8e41f41ca91829a97251c05d845b0d6934d6072830f1a51247e93193e480c3018448f4cdf89b20d7c100491f8ee6247a62dcb750cc52e7611e834f0066084406993a11a512e562738980817b02f4891866495171ca41d1491f923e2afa543c10d03f203841a74a1d8c8e0ca69619145065122fe55f8a9514b2271454147fb8e222a2a030c7bf19e2018448a47ed889e271a3d6cd3504da2e7483f867320e5133e13a827304da406208dcd2701e3185420e40bf9c86391c2318e4080c322fc263840107060d8c1c49147257a1efc1b985a309b24a9401b8057009e018432286432a66106420b86150c164b341878fef098a37fc011811b0132099405f8b948133382c72d406188020e24952804f00ae00dc00f92bd09b2131c2d1858307060d8c37e86f9228e1efc1b98419082e043430a860b259a485c7c686650efa44f407284cf0fda0d3c15d8a1d098a1fec6a580231b62) (q (ReplayFast.packedGroup 6 0x413433189c687ff19bc07883ff00c2003c13586291306167c82689610efa106420b810d0d950ffe030800f03371a4ca55413b80c2152c388869304624e343b383c70a2211347558425290903c607886d68237046c4e340f186be0764440800f00c21c4411886292b2e1e247f0400f80c2003c0cd85cb01e24af41c1838909b20d8c0a59343220e04ec222869b27ee03c495e838900c2003c26c83830276066c2e5934302960d8c88384450d36109437e86f90a1e198436186648277066c03085cb01e24d0c2a283ff05220a2c368833102763fbc07883830a8a04ec89e86fd1361124624880e6827704ec1ff854501e20a2c0cd80610b964d0c14886d1001e0e240a58b2c87ff105c030819b01e20e0c2e59343257a1c443ed833507fe1b446f047db801e066c078806107061bfc9c58d150712172c20c87db155e066c078806107061bfc9c5859f0cdd1516030819b01e2172c9a1838902964af4007813b0a1e105c1a2827f1821143e6738416827701840cd80f107061bfc68a938a81e304ec9fb800f0276018407884a91fcd03c60cd88d704d604ec03085cb0e2203c49c586f70df6148ca968a230d864a2c3328e490c3d03c609d819b001e018438880f1082d137e1ca832992de363c2a240f1a09a03c4194913d138e1b44a55432981e254b436889c708c213cc3c740f19a9e03c209dc00f11ae1364030819b0652143c2e5813b19ea137a09dc50f0b961c447f3913302764d0a46bcfb7001e1b5ea848f888a1f172c2a5888109b2344c26f432980c2066c007850f065113669b2844a86534e2c29186f70df645f42e59343065213641358a2289b319bc34d944319e90ca69c586f722fa172c9a583810286052c38883a30416238419484d9264a235c479450f8dae01840cd85cb2696003c2878a870b962abe4e3913d098a137a543cd1503351b5e030819b0b3e23bc337450fa3da483a26cc66f04f63e220cdc00f00c21c440cd92bd0706451c1c483630896052c88384d90952143c2a584250a9a4d0c4888855255e2aba287c19b00c213649718061071216a42a4898712224a0226cc06103360e0c1b183890296003c95e91470896441c26c854d088a137e34d934289b3066c8a386d7098e0f1c62d819b0dae131c03083c707061bfc26f8511257a04c400784d90c96143a36bc06103360e0c1b183890296003c95e91470896441c3888549150e1d0a2a2ce311c5d0aa62888c97095e139c21b419b85524fdc15480610952003c7f3819b0552018466f85a9078e003c192814b24a608f4826821114461bdc2a787410a8a395c36b4545a2464c920cdc2a900c212a4007904d0336337c007871100c20aa42d484a9196e0c940a5823d082e1c4436893430a8a083c670c647026132de3678cb699bf45e41544cb78daa371c705841c955f10748a991de9497292c557403f813237b401f4c11a1b22cb25ced4ab150f1eac34d42a9801e01841548983078e2a1c11b822f19fa2e746088cb71e9e510c5ba9106996f01841548983078e2a1c608822f046e09ec7c49443220e109c0078b9d0f1e058c20a4c1180c20aa49714b9d845e09842008373066209dc14282b31f122e72543c2a913060f1c0078a87182201644c1840106e619bc92994d11f1239dc5ce4c11950e0aa40078061064a052c4c1840106e619bc92994d11cee3e245588b9d89b236c2543c2a91306003c0308b7d19862a1c02c866f047a494c0198d3517392df606580d7069d2a1e1548061001e260c192814b150e349c337823d24a6271c019914917392a1e26f86f70df6148c337925314450aa61548416862702641348ded1cde429c2318e6c8553003c2d487bf015b2a1c20c400f80c20c4c1c4814b07060d8c6df9147257a02b400785cb128632cc2cf8c110de62df420e82a905d52df637e86f9065a485c6a58a22801f01841898389029636fc1c180ad001e1d0434c8cb316fa105a659c6ff257a131c2a7866f11560f143304b7d86260e0c1b192bd00c202b490b832d0712052c6df854b16fa024489e88c9220d2df618980610712451c814400f87060d8c37c86ff228e1c449fc800f05da05847078414801f0e0c1b183890296022c8838dbf257a02b4196833d242e56040078d4b107a19ba558cfdd1481278e2e884451a5e441a4a3c5a90e6a4a043e0c6f90f8121b617284168fb314042838ab08ecf15342228d2f1ef50c4e1898416878f2b046854325a692154a189c06105ca52aa030c71100c238dc48f806083f31bdc21b40718892113c2138691297a00c4317868b062607e201fc3c70fb21d9c192807110da00fa35cc69321bd07e6158814f26b903f635c94a680c3018420b40bd872a456a030c0fd00c20cdc0fc92bd032623041c1914707121be437e9385254a007c331944306620d0c1a287bf0b4e1dcc992813104fe2e0c05e8ea12a3d198e89e89e30d1907e65be85a701fa251ca21828504ee0cc41a1834500c218a420c81f91d4207b438c80e70fc2198c9c892e508b61d0472441f98ee6169c0fc8b8322a6074ca74885508c2109462d4b838a2247642ad8e1f00052df63df80fc944318544e3494781fa23fe13b8f8890eb44f4321868c8ff711246cb92b6893b14542758e1f01b2127238cc5152a3e21d4275866281fb33c407e46d3a1f235446b4900b1b0103f620b86d30326) (ReplayFast.packedGroup 6 0x15249a186d1020d23fe28f94cf0af60e0c826914e91df147c2c086f91d6d236e20b83491b8e50221bac37514ea0edc55948d7a4d6509c0b548bf96ea113a436c86d117316ac12f41118c3e186408892af09d2145244dc66f05e921d607f83db035622e2436c51f1aa51f6e56a844115791f662a59434861b0c3410b47c181ca034c1a7477da19211c485a47198c7a15a236bc855250e097a361c61726491a2e345806180c2119c23890b88d1742cc73d846b216103c60788e348a9b18a409e42f58a22112417a413d9bf23cec01a4117822e04f49ab45259eea3de42338f7e89cf11c423590a288eb387471044739f064edc7bb43558c521ec214ec71d1a39097e17a825f08e611bc752425f9d2211d4870411b823614042838bb682372f2c2818bb2820f1c9c3ca8e6505390166931825e801f003c02c891f0711003e02c800f028a1f349048f3100ed0166007933b001e041c02c85a3126a046c97d88ef0ba64d0c97d886d1625041e02c800f267616a202cc983020e153402c800f09ce16b4227842506aa14922d6c96d02922faa2a6c1071b1a003c4a7835509ce113c212852590aa12eca4144e7820e003c1cbc6c5089222ac9428149129e3b042a84355872e003c99d83c7020e36341aa866f1f6e510c67a916d09ce08741198525085610a401880330e2252f43fd863b06c2090a292cdff01fe22fc72244e78cde510c67a83890266520c3488dff07832b6c56b884d157d0e5e007810706aa1b143378ef708910286050851685532b6c8c68adc820f003c99d800f1a321dcc08382f506aa003c68c8773020e4c942738c96820f003c0838d190ee6520c34885d5285a0d543378dff1f6e13648b682a9026244f432584c5078214941c4821d15b62a0c56e8ad7072e0e447cc4525835a1062154c62b0cde325c15484e709d61bdc37f8b990705041e0078355020e07cc2d685f709d2226c28a4107801e34643b983550a220bd41aa85110e2215343a1866f1f6e23bc1aa866f001e510c8b6862b0066451c098913d0c86192c1458337270a041a1aac68b001e14941aa86c30d8a25b408d92fb1a2619b4ac68fe686ab003c2d385a906aa25b4689435582924f5c02981f3261a54b41aa93ce8a4b1a2c00786d70e3205244a785250aa11c663458de308911b5e345800f0d8b174c2ea84488d171a2c00789350d874cec2d1435586aa2f6a345c6c3001e1a2c39d89350ee636fc9fb904d02751b0e2a6800f0d161cec49a877326861a54388933b257a0e0c1b193250d8a4394acd87730622093436192170db91b1695782950d2a4a3436280d11bc11b0e32b8d408d17153448893428a9b172400745458d521e34762903a8a4b148c02c84a9089904ee872932518c23aaa083c68d0d3503c67e184711f75018673e84631cfd003e030800f1a3e33c41a18106801f03c49fb80f1001e018409d854d0a4a36342a28edd257a0e0c8a38389052a510c1b183c518fe4e142a583310686111432e88548a8b151420b46599b1a024421391068a8b03c41a1833104ee08bc2928d8d027601842a29443220e109422286588cbb547c24e465981761c641c2854b10a9151647f80f08a4b03c409d854d001e018429292bd07060e2414a829128861bfc1b1814b06620d0c8838659227a1512292c525082d19663148711086e072c32c865706c2549c346452581e208bc11b813b001e01841a18525012244f488385458926123428a89c68a4b03c41a1833104ee08bc11b813b0a9a151400780611f12510c29291070c5e10dc22d80e70cba1d042a785a90cfb07b420c465d8e224b943458c9506c24e122a6c2331e05151609d891487ff454c20c413b80c20ffc6c6813b1dba0e0c8a3838906c6150e6cb90288a1f1f64567850315550ffe078800f00c218a409d92bd0706510c37f83ff19ea4e2c2a785110e8204c489e864325c90ffe1c183630712052c95e9443220e1be437f91470a924d0c349812d05164e1443a8437064b19f4332413b91de03c600780f1257a0e0c37c86fd0276143c34786a92af104ee03080f10712052c1c183630dfa1be437f92bd228e3b74007871102760c946cb854b07fe13645c083c50d222154693841687ff0e242a5854d02960e0c1b187110d264e344f18cb2864b03c48a3800f0276261c1c186ff00c20ffc9c5832487ff03c495e83ff09b2003c09d898707061bf437c85a90a1e197420c81ed03ea1f821ffc0f1228e003c09d898700c21c44349938d128e0c961e38c5a827719bc030838902960e0c1b186fd228e4af4263850f0b3e152c2a482c125021364883813b227a190c34682b11c1e106209dc6fd0dfe10dc33e91be81e3003c030871101e21a3c9bf813b0a8615349ae83850df21bf41b283631c1236fc5c042138e6a1f0439d413b81e20184007868f2a5a04ec2d48325029636fca68903a827745e4078c00f01e204ec02c8fe7047a5344109413b80c20ffc078811b00b2003c3888693046204ec9c6894713c60e141e388ab0a220f14a428eaa82371cd439d86f90a960e12078c3ff00c203c400785450d861364104904d0dae3a842e5934b0296534406d86630b96236c08d854e8daf41342d483c7064a3aac314814b12be534433146c38e221a4c9c6894725c515161ff800f00c212c439a873b2ab6144437c86f5070a052c2a482c129a2)))) (q (q (ReplayFast.packedGroup 6 0x3eea128c00f000a3f940408193046619bc11c89430e220b949c6841926861c4489686110dad064e20b84d904a20a841c286fd01020014007919f03250a860078005070a3cdc198808106ca272c37c86ff083207b407388d708b21902128c25101020e0426c8005001e35f476b4251810213641428331000a3cdc02a800f083249ac0f680e70bca135c0a78031089e117c51085788103105c00283830df2106437f800f071249ac3209147259a09444a1833d05421c44040830d0dfa3f94337864d061e424c72a8311006e3cbc7f58fbb1d2242dc837839101d648e2187c5991daa10947e04251882e0e0c38880810df21bfc18686fd000a003c0c9cfe5083204341a7830f139d020620b833107120e0c0028f3728861be437f800f083249ac0f6864108be039a002c00522f2001404087a70f7e02b420b4005832636fc002800f0e560d7c12881bc866b4a842a64251800a4af40c9823101021a64007835f110217444a9876727e2330a0c9c0050233003c39581c681c71a4469780da800f0d7c76b4005882e001c19f84d9066a0d140c980e3001e1c9c22f88eb023200141c286ff083216ac495857a800b001c1a2833f0326038c0408b5f04a2003c22e845f0e4e0cfc26c83450d2a1c441c186ff0dfa244418680050daa156c6944007800e105a1e2c71106ea01541c0822f027a18f4328829286eb0a54325828a800f064c0718081172a0dd40038389070a47b41b28911098a10b44e583c4800f02040718193172a001c1bac0190116024493a84c4800f064c0718081001e1c44393845f13020dd422591ed00aa0e041289297000d112e1c18911078b19bc45c43758326003c22f83310686039c00791ad0102038c2d585c70bd61ffa128c3811dad083e3e089808327038c0c98711003200b406580d928864d942258ddf037e19bc3f64193801e038c1078385070601541938192841f2d0400741938e4e0b6c2d584d481c7020400785d11bc6038c107845d0325083e9b282510895064e6618a470f61038e04080e30ba2378c007851f0e221c9c0c9820f0cde19841c287b10296330c11e82518d3234ba0c9c3750705038e040944319ea344ca518143029617446f1800f0a3e1c44711889b19860e0421b848d090a038c20b898104fe271a071c7272886147c1458117066202d2040c00f0e22064c44081d906be1cac040873728ce424c100863f074d020600780e30a22064c95e888103b2094404083c50e560ffe1af87112126080461543c586be1cac38892c30a3e050c3b188ab0cde072c627856b04bd094612881931102038c288866f078909460c980e301034af410e835f001e095c7588c4f04020d540408a0b140e27fc87c94ac8327038c12881930ace0ffc007936d0aca158439187350e6e1444388871908ba190c22483610832383c20b91ed277e02b4086955f05ca12621ffc0e304a2064c1ff8567801e1c8c39a87bf0c96003c39b88c108020dcc1cec511073a143c3d6827304da407a1cec72d0a220c4408d90b3208e0e74835419384a2038c0c986870ace105a303c395145917060a7812107b5159e135800f0e461cdc9b687110f260cb419e82e50472112429385670b02181c20c45678a4e4dbc9ee85670402170463f849711911e4e007826b0e461cd439b8ed70dfa236c3324687832609441ffc00f0e4636520c9c251001e038c3df83830dfa1cdc0c986cd082e0e2439b92a5009e00641c183650dfe1c8c18788ef07fe02d46cf869305e217ac3c9868691df1c8c39a88db8d96043420c489fa3721602343c58126de17021e2c9c70fb22152128c3c52886105c0718511001e094422e889b0d0e112445c4687801e510c22e889b06620d0c22f80e7235a1c9c19b85110e220a1431e86430706112437f95270b5634f43438081113e1b4c87990dd212a43bc33981548d0f1a1c2f587410ffd226e66187b106ca0d8c8d14251878a105c071851104a2226c22489c69137003c3938285167e0e0a128c3c52886105c0078cc30f620d941b191a3003e226c8cf828504a1226e1e29443001e330c3d8836506c6468c00f872722be1c4420b833101c614441c485490a964d1c4e3827f022e4c3c46447ad9c8e099472d43c5878a226a326c383049a0d8c90b43c5882e339c071800f0c9a0e143378661070a14443d68d8d11560f123d6d34f0ad603c42878f8720f200ec752464d882e339c007851f01c61444388814b0286472446d8381277e3adc1aa8091115619bc4e3864d11d21eb445648db99ce003c1c183630cde11cc12688ad1ef5226e07186798b5634f444d447388ba19821bac66f0cc10c4e1af81bd84020e92071d17901c5041e04c8329072a0c4c51640e3801e105c1a2833f01c64af4440835f1dae1cac388851f1405038e20b8349020e038ca0441178e4e39943324107882e0d1419f8335069213640738119020e003c20c85ab1256533c76b410787fe105c1a2800f0a3e236c1a4833f09b20cd407381bd0232041c1c4935d070a4efc37c88ef11fe244419f83850dfa4d741c493bf252a0dcc00785590a620d149a7858302060c5c10e92cb006e19e438e891f06ea045c2398a4a923f2de48c98a40922336341e248ffa076227a477c119083224ac2c04107882e0d1419f833506921364073811919ce003c28f814b0286106449588ef11fe) (q (ReplayFast.packedGroup 6 0x136e794953489af19a481d86290f1a1aa478f4499806218bc0a7935d092e11ca1a4c27b090904660028123042608dc11780710a2212641a4814f02420e042d586710e2218a426b9093023233841284119845e098401d828704f2034408c83db05610d269ae800d0691135e38884d709b331fc2a644d78a5209aa24cc2010eda1bfc37c8c7f168e05ba24ac2bf11f912464398ff9195a5204658439d95ae438c53e4213873a1a3c1098123232e125424885a913ae1e3224ac123045e08dc88388e108bd084e940866d0425124611b91c8880f0e442038a7288e71a3c3558684873b048c1178237220e18bc47080050e220e7422f836126ba1c04018862f11c2171424b8b3301be175c6e685ed09e613dc0728437297a0d443ec872108e512167fc887314e511ce0fd83c71ff2143c54e8959154904661e385a90231117e01885c5092e1f1a1cec123045e08dc8e4839c88b30384067835088974dbc1ed439da20e0e741c286f90c5e125c846439d8e220cc61c0854c8247001438883890706451c09186ff0df21bf41b18331254a2304024839d0d1e2e042d785ab1a7a112c89e800d216a3a0423390ba889716bc9528049168a1b7c1ba439d86620e248a384f507390ea6006868a873b00148a3800d0f7e0d2628885ab1a7a143c864433187060e248a383631ef6125c814430f8dfa083c63f42c9982645a414942b9892e3e3a0f6c41708320cc40f680e6841f123495b41d98c5e1a320dfcd370b7506be24a92da832714ac248878682c3121421b4119a0fa425c7e38fed0f724342083c51d1bcd00fe61a8d891a12336c4e28d688077473403b80490711003e17582f30d260582002c00f000a44c402c841c80473f0c83c80bd1e79003e00283890f9a1074002888f07110016002933b000a008c440800f007606bc62a400f8046003c395800529b20d7c0ec871100764ca494b803f019603640df830f28ce565c1af83a90c7e1de428d88df11a223946fa88e8807f008c1af800f000a1c4401d8ff507a100ee08c8023800a4cec01d8dbf007600140078711032646049b6946d2b2a144422482b9011e022c06580d501ae0364a2193dd1bae008caa382eb020e31941c087188047003c0c9800500761c44aca85112302112415c93dd0832077ca2180cb01aa036406b8dd726da160c396840106e60c5c1a4821d0896008c22a820f135227b44fc85071385008e06580d501b2035c6eb80910116023c2248099007e0b24011899c869311241ce42b9800a003c0c9918100761c44aca844907a24bdc0198031003e399422e86cd268e13c420c81e91b3e105a0c9c03b000a003c3888193003200b406580d9288625b40df866f089e21b20c9c03b057600140c6800f07a200c400f82b906c232fca0281931a7a16ac33c8b391d5641f4054826d22aa3d0215cc00500760f4497b8349057210721e8d0c7046208e45f342b9800a07a40f7803b001e1c440198031003e0f444f88b271bd206fca5e80e505710f463378679029211cc1c2434980764bdc00287112b2a19e497d82e5258909ae0188727168d094645f825e83271c440c9866e842352b455d420f898618e45b18458807700ec20b41c78a0e17fa01dc4d9000a003c128826b00760d141a4820f070a051463781c728da16ac388886d0d864a342ea92ae841f001426c803b178a1bf400786ad038f00ec00286d10b924d0a01dc4d904a209ac8cf8005001e1c4401d8385027e05140e3823d18de083c108830f26da4c7c2b481170d3a0ca404c839514f62a0453e8ee114ed0c3e337886c838f00141c28145027e003c38881939e7645b201dc251007613641358193041e0e045d88363047a0144262919f0df21bf41b0830f08aa4efc10e8317001e19e49b687350b06190c346841903be112c22c8801100e20ec4308639159638040e3403b84a21be41c084d904d6064c1078bb1000a003c01d873510d900ee128919f0dfa0d841c084d904d6064c1078bb106c608f4028830f08fa11549df8357043a0c5c002800f0cde190c9b685830aca15ac2e4944b25024e240ef817507a21a4422f84d7038e12642838f7920d63ee401d8e8c89af18e441c884123f2201c23b84d70a0e3e4456644d798422a0456c8a93138a295a22fc45f15a6294c55c8a7d138a2a3a24ccccb19f235dc8448c26838f30bc0e38cd488bf110455d8a4d059e2a221e8c44b08b22004403883b0fba218431c83d11c0230bc66a90ad1a010f466658cf9184e0ff41f283d088b3143c23b444b8986112c22c850709b5116686b8d608897356421e8d42861f00144e3866f237e1b2c150c1ef0831064e1b286f9000a003c8b682850e6a064a135c005001e24d45898d8d0b5a1134213833106861e1a128c00507061be437f8389028a04fc26c90c725f6003c388819304a20c34477910284a300141c1800f09b24bec8638389027e1efc0c941c79ac243546c141938df21bfc5a34081a4d61902003c5991daa13047e04005882e003c040872b06be001420c81ed000e071c76a89431bf5001e395835f03b2220495e87111052424c1008029074e09dc3e780070bca367a040c417000a02040078345067e136420c81ed11d6179426b88d71dae1bfc37c845f0c810206002800f1fca02040c98943046609ac3378251083a39dc0f688d7229a1124188906f0c0e) (ReplayFast.packedGroup 6 0x46e495c80e10c3a003c27c8317001a31f426d8869021e4dd456e410fa6ea420a01bc339006e0e1437c917d006e0e141c4823718fe058408787ab0891043e01b8389070a08dc63f833902c20014087800d05e21dcc85a90d1073a09ec220887314ed043e1b282f102dd0336098845d0ee615a201bc1611c4a0ce46e8898f000a0584712833900e21c440d880370946184c24e92cd0eee043c3a180cd22461b0c3678515095e16f2066c7110199044686290850ce6434a01bc1b102c2389419c8071006e170c08840cda99e3e046fc80cc82231d64388811125161b0c1e291228157359c9ea8cf6806f06c400281611c4a0ce40388711098a00dc2e686050ab61dcc16994cf0af23e04066914f23ed00de002833902c2131400681b11c4a01c42f7871104be02ac00d8037009e08dc06686ff06ae062c3b983270d22145a0c5c261216a400c7d68e810382119c79490bb03c2062a055c50d254a053c055821d024212e4794936b0ee50c9e895912884bf001419c81611c4a01c4388825f003608dc06686ff0df2044414582950c9613543b9855a84bf06c4002833902c2131471283cd00e21c44952814f04be13a489581110d360c9c230877306921b0a12fc1251c4a04cc198877305a615e48a7857a8363058419c825f0262158433481b08ac301c42e185608363001419187110afe18f432381b1046e424a2b0c3390c3e01c219cc16106721efc00280711286160c2adcc7d0ab6439c56b455b98fa439c2a4cc0b157d12760ea88d688b318541d443398f7e0ce21e0c69b13650ce619c838506ca0e241178237006a058403885a707820e1437c86ff0bbe4b3c216858087834dbc9b543398f7e058460c800502c2169c09985830672116407483c088b301c42e680050e221a44a5483a9099a2d7c1e2433982c2160c0028133079a0cc68738abf22962aca193c3270e220cc4952416182c250a451286ff06c63dec22c816100e20014563859f144a50a41b18f7b067203a456d8ad715ba188c34f92910f562aca19cc5cb265905860388161067235d41c2433982c201c42e581430a92153c24e83388a931bfc7eb449d888a33ca0b0c0710b9605841c48385269608bc11b86ff06ca365c7c7416180e2172c0a1854102c21e1430585ba83630a54145864b075105862a5854100e2167c2e58161000a01c4388937f01d2289c52c83cd040606c427c8ad715661c1c80d41b1800a186c1d494cd2aaa16fa0b0c1430362272c5ce8143036205844e541b1800a01c42a5814b0e220e0c63f81b120521eac216869b29520ea20d8c14b18fe05862a0845e814f547c28a80e505621272038c00503f601c49b280218042022c046800d1dc6229a038c1b1144a08cc0b092a528521bfc1b086f9042613d403880a70a2200140fd855b1c5a0c5c0068c7d0a1e40046f59375101905860d894290dfe0d841b18a251ef6058422cc0670673275c81442f18df246520b0c1b1144a50a41b18f7b04661bfc1b086f9042600142a5854905e250a411986ff06c21be410984f50dfa058419c41b183623c940d8807108b20014074800d131e34f452c8a9515062b6c6f7876e898b001410094fb23721be41c081e122bd11660d8856083c311641ba41b1800a01c407481b1098a0d849ae83db026605d40f08fcf092a289c5688aa515ae1c1c4ae44c5800a06c42628fcf00e203a454a8a8306ba145a262c005036201c4262838506ae1be42d785168a87042c01d451781d2003452c8a9515ae2b6c38393d4898b13141c0822f046e441c0d887110a2e16a439085ae8a2f00c479d44c5800a06c403880e907120e0c76e814b0df231fc2d785a9098a00ec8d08109019e05ac91186f90b5e31fc1ab80050ad6117434e90370bae296454a8aa51266486a262c3830df216bc1c4854b0a92001438884c50b5203a4911845d0d15131694592af052906c603881b1228e4d748ab822f046e3dec06880e511c202ac28b84c500ce150a262c54b098a122c2a144c5898a150e34d94aa83c30c3c60741b1836208bc11b910703c24da4018822f046e150c97141e1836208bc11b9107006223840f085c51a56365c3e341e183c20c3e3908b2283c306c41c0822f046e23843888cc30e0106c6002807107061be4187917d001a03a456d8a59144e2b745688aa50d3e07840d8430f870601c41b18edd23460e240a5830f00764e84aed856ba2060a040e6430f87060d8c76e91a307120e0c2a4854b061e0ce61c186fd0dfe00143888375086e0ea46888510861f001437f854b0dfa0c3c0b0c511172a05844c0430f8a960bc61d4842d205101c60028071285208cc51286930dfe1be41b0821309ea0c3c95288c1009e0bc417982a706721584006898f170634f42b34569801a159e3be8e808ac31efc2d5455b8a22003428790cc89eb19a4a27430f80e250a41b086ff06c628940a5845f220d084e388803b23420424068800e8247168c2d587230b5d01c61098123046e01c408c8385029e049409094fe82330d8463f8243061d01c6109811900e213663368efa80e30464038898e893330fc1c24071824608dc109822f0e22168c03884d881671c1c8f74071800a08dc018814f26ba02cc11780710a22003428790b31e4e130c82a4119824608dc1178213000a046424c8c7f006a0e140908d3d0b5602cc0fd83db001a))) (q (ReplayFast.packedGroup 6 0xb4400781e1803e00c40168171022e16a41cb41c18382016431781c38cd63bfa0e0c059001e109c3178171926a05c4039c0730cb505c6288893500e619941408e8880e71be439383830b4201ca02cc00f000a0164069c17122d901660078059036a10bc22e80d2836b0244216916c80e3340c66b8c3100e2358a0b0c865073e1bb441f853280b31efc02c41318c5e090c10740598262003c02c85d502c2003c02c85ad026217540028c1f22da10a413580d282c3003c0028c1f22da00cc00f862b02ab237421b413180b2003c048848b22d9048e7e785af0df20e140a4812281a717248ba85bf09ee443202cc059001e034c098844902923982098c9351df5034e335805880e714441cb81c280b30164a14836300e64ed4698407380b250a437c86ff04660554007821303fa11246764059801e0554039805901a5042e317847281a707f422486c30a86058202cc1fd0e221b2469e84490262070c01d83890706034406780d3027e1bfc37c952702d60162039c073001e05540fe851108920582039c00f02aa07f408585111c860a1c01d83890706032c0688073274204fc37f86fd06c645b415887fb086d0556002800f02e245b40aa823325f616aa0d8ccc51962514c65141718b92307a0aac15502161a743c68005001e03a491185ab061e16a40a485d3127206d42c085d715b6296454a8ad705323d820aac62b000a007c018802d0216003c38885ab061e16a4288814925f6174c49c8eb70ab206d43a185810d36175c3388171017609e4006815482e3160c13d81710a1e4644861417184ce488a085c7bf0216003c048916d006605dc69894290df2109c1198935086616ac1098cec8217003c048916d084e24d400f803309e207040d881710b46042a0d8c711001e02448b681b10e4e24c20e1c131050e05820d8c00f012245b400f86f90362457c0b880330382109c49a84f10217138402cc0590a22144c364810b0d85070634182b680b300140988161234201641448281050e3fe44398f0517d106c6007809122da109c49a81b10b4502f60058cab219a02f485f41b18df2003c048916d084e24d421980310f7e2d120b0cb1f02c2438423490da83232c7c6688d1b02c20fe485b418b8d521abc8ab416188de1194874409989be02620aace85219a11ac85f41159d0642f423590ca815f3284911811502aa110429f8821104620fc43c872f0dc218ca055c0ab015e358a01bc0e9244600da0aad2230b2a045691983f707f2326a01bcd0319ae36141ae8036821342d48428155015602bc60e40f18d224adc3448684815f10f42208d4c815710fc2208d3e80e327146c240379a064f5461840238156308a010c76d02dd003e00280210076468402c80cf00e6003c0388e11050e008c39d803680e301c401080590076042c0e1800f804200ec067800500e6003c7088287234201643df80ae817b118c85b40af804600de5fd8e11043a003425c90051e5606447f4402386c23c82007c583004200ec0858005234201cc06880cb00da01c438885cb0b32167c3c0800f06c2451c9ae83d928520874117828704f23dec0a185410a960acc037862f26fe02bc24b80df0e2610dc2eb8455004641947d880bd1e55008e011872f10e221dc437883b100a209423c839d0c6a10fc9e68cb507f23432007c0210076468406881090e2200dca1482330dfe1be40074037804200ec038859f0b96042c00280cb0212016438880f107060e1411782871ef6050c2a0803726fe186c36e80e90bae1a7456d8a9514b22a0c552835d0532486a078c0710b3e172c00287110dfe0d94078820326fe03a43e3847d15ae29645138ab30e0e10fc08a40f1804200ec37f8711019601cc63f836500e200de3d585cb0e860ae434d40218f7e00841b0935d228e08dc2e0803700420d84a148071000a1c442e580f126fe455c191833322e226fa078c02126ba050c9b291470e2208bc1b080710b9600dc11b88e10a9e384c3898f7b084a196421c8067089604cc10e9429000a058425187eb10aa09ec58383db02ea03c452c8ab315ba289c281879a81e3062c5a78b0d0a0603c20c5d48110e629f20b0c7130872172c30f84f907b605d49678e990bc254840b08a5915661e6c513416181e252047fc8a9e81e3466c5a7879b169900de010836126ba451c11b85c10042451c10e8361285201c400287110b96125401b820326fe03a455991e515ad00de0108071228e08dc1178361285200140b08021228e00149ae854b00e216640a1823726ca08bc4708f7b0b96160c1b0844b043a50a438883db07b200dc30485b50e86062c96181cb143a1c4c16482930d222d7c1ce8023290203c486684711d09008e5598add0a06008a078d48101e210fc1c98a748317399421b40378042451c9ae854b00e216640a185cb06c2112c11b822f28524d940028711006e062ca5480df0f1e12bc34d418b938e1a2c194827b050a0e4c04c8a7314f2101c2048f3e82c34d740a185cb26ca0c8c30580df22ad00de9ae9365228e08bc7bd842d0f1d00860028037019603540fb8020821f03a44794037800a01c43888161067200dca148233144a13d437f86f906ca23042638e25021e00340c58773299e179c2bb84f304aa38541ba418b8ace42d47408467073a42ec26191230d320c9a087c4c7254a013c388936f093a) (q (ReplayFast.packedGroup 6 0x2ac33490b68017001400780310b9e1c44004937f01d20e0c97d86ff0df252ec10185af0cf6488c00580218892169c3b981088017003c01883830df21bfc0114009801e001400487bf00160d8465f9429004203a43b9807915ad0086005800f26ca01c48b6400b800a1efc007800b00420e140a4800900c10086007800b070a052400494290706008400287bf04f61dcc2d38873150603a401b88bd22d900de016800f00620014005800928520e0c0108285050e09ec3df838502921dcc2d3848503e207ac3888237027e08bc50e87e1297a029c721400b806e00c43df8009001e173c002805922da0234045896d18ca06dc1c0803f0102002a01fc0d901ae03a435a803e8103035c065938f2b2e195c1a8828c8017036406b80cb0122022c00c808f0dfa1be49598cef2546565c471825d08a2002c05e8cab299618548684059801200dc01887bf001e173c002808100b21d9403040598102289401b86ff00621efc0078005256602ec18a80590bea3fbc8ba4059871202ec13c80592565020601b800f0292002400287bf00c31dcc2d3800d21a100de37f800f0062173c01b93eb22d900de00f866b06ca0d8c37e86f9000a0024007816f006e06d4212864b0c8624d43b985a710e60204abc94bd03b2018434993bd050e034405380cc810303a49118cd906de336a030c3630dfa1be4abc81d90d260ac49c280d100760dd201bc365001205bc016866b0dfa1be40028031001e00dc5128389050e09ec5cc805901d2018446687730b4e21cc54140618e220f0202cc69d003e00b437f86b10d66046447c92df26e200341d48427072e45d42c185d7111a296456e8aa5063a102a01bc009000a19ac37e86f9001e05243b985a7006e1994140805901d2488c85d8e8108d6119c56d839d09ca2b7202cd4bd0892125c0f040378cd6002400781490b4e1dcc1b2816f000a1914439803701d22a0a01bc645001e19ac0048031000a09843388149070204cc1b185cf0e22499c2d3877310d211240f080af02ee418484290bb216a410c42f846309860b0cae0937515a90026007871100124d941b0817e801300c400785cf0e2200241c18385046e04fc8d34009801e00c439380091fca001401b916d0136032c01d89450cae4e3c074803e806f003c01887270dfe00241b281cd08ba0bc43ca8315016a00dc00f802d0e220464348848d2952004a01bc45d039a4bbc2e7871108924c3c0f040238b9e4fac96785df22da10b4816400981a600140188fe5001e00248b6938f021d0026069800500623f9400792ef06ca0d8c37e83570dfe1c9c2e7802d003e117417881170ad62e642c18245071204cc0408059297a447c0749223001216042eb860915062b6c56e8ad700c20bfa004d4bd01d2488c0ac936f257206dc0049347087212f406f81150e8a488c4348037004606c4a0087d70735002621380090d1501660998fe508920164304951f113d034e3938031001e190c663409b86c61bfc2e7916d0032022c9ee86411b150166057868a8063003c018836126ba50a443a805880e3060c2e4852d092e16fa02cc09b001e00c41b08cbf01a6263c68b800500e250a407f936522da0164a5e914726ba112c10e871107b60f640d581a50e8619fc085842f03964b0c28882f50e260a0c07e8490821711240b840d3813600c40078cbf0b45026e018800f26ca45b402c81cd00e300c40078361285203fc9b2916d0c5e4d748a38cbf000a1c44142827b00e2026c2d184e101a5026e294809a80e300c48a38287001e0d84a1480ff26ca45b402c94bd0c5e4d7409f8237045e32fc03840d388960f6c0d2848480e31c4409e8a1d089214447444059801e00c49b2916d06c250a407f862f228e08dc1178cbf0e2201644c7813d0b450166018800f06c250a43888005197e4d948b685ab00b2062c32a84490a22194c0c84059801e00c41b08cbf0b564d74a14914726ca45b4388828710ea190c31d8655085233b201fc091011e281c9118b348063003c00280d302aa00fc02c803100e250a43798d3080e30014007803f024601640aa803101d2488c01982b700e2109c212842b039a196c1878d0b02222b6a038c033056e0014074893509b2488c03881cd1a2e168485a810b210900c6347862f00621a14a14842d25650556334803e8217110403940dfa182433c2358e868063007c0188033297a1a3c085815b09260ac49c280d10db501ce6b38cd319ed00fe02c803f039a01cc00294bd01d21efc9118d0b0b52434201fc073001e001402c94bd01d219ac911803f036a109422e8f6f126a345c2d0824300e2044485a84411acd00fe002800f00b201cca5e80e90cd6488c38880df0b5a109c21494832b2a12ec121803f02aa345c2d081112192141c6bf41558cd609aa06fc62b003e00b4019848b02a901ce0398431084a003c49a81b500b2001422e845b0a22037c07487bf1a2e168491186d32191037e00f8031005a00cc34281d90e821a4c15880e10bda037a0b8c62b03f2196a039c00f038201cc38881fc80e705c402c800f126a18ac0e1807283fb1b142248149144a45720f0c6ff19c505c600780590cd618ac0b8844903c209ec97d41c1803e00c4016803300b2003c31781c10d0a07643a0869305620384072852d01be10dc2f681fd230211220fec0590c5e0704342869303b2) (ReplayFast.packedGroup 6 0x1cbc438828907ea0f6a058c7151605026e1a892bd05b602c416b8ffb0e0a0b741de8a33141a28fc1f8886b110a1d6c411883713c22ee41ce87e3088604e404d42dd86a24af405882db05ae3fec382847714da2984242839d14d62784423875b05ba1022242cffb0fc612844dd447786a24af40588ffb090a1f8c2b68a6085af3fec16b83bd22ee28a42498a3285af3fec3828a6d04ba290c5158a6114221cf418d8223012a1f1416b40b1a5ee0d4495e825d016211462e589d90b06114437b86ff242102c60588351257a097423b8f5d13b111de1a892bd04ba1272135c47704d502c61a892bd090a0544251942320aa000479b80b089470d4495e825d06a24af4242849d8732130c4ec879d1b490e66ab989d885b70d446df92bd27ee1274251870f0b960e6415b937f05b50e6624e8399094512be41d932687333fec3968399077a28cc55886ea87330e645358f4b13b210fc5a744a388ca12863f18fa30b1255da24ec48504ba2db43f1449184ae49fc8d595d4890b166489344699642404c3f4435186a2117e002845486a30d44004846886a30024340835108be122c248849d073a1c141d8848514fd12761d88a75148a124e11391e489230d4400489d90b06449c955448b80124472242c75b13c10d46004835108d34bdc12e4351801212141d88a7506a211a2242d2f7001255cc2324479879a376a23bc9bb046511ce1d88a7488df1cb47d183b1131511a64c98a7688cb09744ec445f82ee116e9fb845486eb50341ba887088ab3c04788910e86eb0dd44ec44518aa23f2c2f9854e81872ff40614193805a064a225c52108bd10de0048cf0886717145ea418580360612218c0091671083e317820e80cf148c033442f89de1f7a216c0cb201110ae3848ae2824f1714093418581aa0612214c2270941009601292e4884f1c34594440b8e361a920e9c1d31c65102650883e714b9101e43888770d4e0f6e58a9407188d055e1f883e315c9043e22185b681033f242e785190101014e029810f1a55002e2e5852102ae002c16843cd87e20f8c59e43c587e20f8c50a439d8e1e0e721e0c70f0ba64bb20bdc2ad00fe0f74a3d84f102f50bd641d94ef14d50b76387839d14d6172c9cd8743052e0b74978841b08fa0bd4305878e87532da45b88f0916dd0e76349938c873726bc62643998d1e54b21cbc5971b9e140421f94ef0bb212943fb847686eb5004135436f97220fbc5bf435d8b2a1d7a1a8c595087a0ca21a4c3bb14cd0ce64a88de50d3a268a199c58f1fbe0eec53243319a4a0eec64643298e0a1d6c4388d5f0e5d0c9e39692d4864732341de8158861f2ee453542f58b96513429094db1f962042117c5210b8a08bc7f842f186ce2cec16d86f512a50b6e1b3939b22d20422169d021077a290a168c1571a550ade57b89dd07e2276a15ac72922d20adc15a911b0cf60864072879f189e15cc48942c9aa064b8a161cdb707450af63f185932ade351a15cc1e9082905960b28a3e8567165c53342b194d60f8c5d2427b97c609ea061c0c317b90a4e28184aa85132c5ca038c48850f0fc41f18b24850b0fc41f78af8850736646aa8b8e85030a0c1de83b105010a0e84083b70fcd0a062cb8b9a82af05e40ab427b98ee32242b18c40848b091458d426b84d60fc41f78b0084d72f641f98b16846708cc58a42678b2e333a12fc5971911097612e83f107de283a12eca4307e6284212ac5970493091458283ef163509161f98244846f21bc88488770eba0fcc1f8893f127a08da122c3f117b9090e5f98a6a846f2c24535423387e60fc45eb422fab5606fa029c62500a6081a109c81310a505de00281768407170c2dd41fd92ca0efc1db8ca680cb04fc1af87110462019470983991edd07e60478c1f0e82301a0f8ca3b077e2a7a0f2c9311edd078646e82bc83b3023c04580cb01ae3ad20adc15b14b1072e314957883834a240dad257274506ce004957c83633ae47aa41ab904e4f320c8ca7d076e28ea0c5c3e5227d05fe0048b1282ef05dc1df8dbc82ef0024889417195de2bb4575874d15d1012e02583830462441a0adc59714a1056651c858d146d01ae03595a280133edc00441558b3e462a09ed0a70247139c6dc41198a0606ca005c00b2a263e3a08bc70724f504567728f4d0001044601a82db023e15ea087c625009e081a06fc01901bd042e0a58f1b1ef5042682083da81fb4f9c4ec40df805a113c9f840238286052c38880350982008a069c62101e1033635d84f9181102f63489196816b172c9c58fcb24ed02be2eb869d1829029e221809b8a7a4ffa04cc3eb10b9020612480e6806f152c01b40619f5238ac2338faa80b33f5456d403f95ae110455f403b8aa24d1437b908a806f38946e840318b064afc1e3402382964242010c59f26fa4e2a007c00f07fa0fe466e400f99320fdc652400baa0640bc0f240098e22003c01885cf00124dfc005949122ae173c388937f06c2451c454833301a225ac2258cbf000a03a4224803b137e19b4945827b1506187c30d85a70aca0262005c0310e220024101800b046600c400780090046173c388937f26f208dc117800501d219a43df9223004205244b691070eca0e146b592b306ae05d434e8a9515b62b5c2b88a58804700c43888009040600140188fe5001e173c388800926fe03a491192ef0892))))) (q (q (q (ReplayFast.packedGroup 6 0xb7404d8255050e0a7c16b826713b10b5e04d86990e2a1c1c4ec8865187a0f4c1ae429f81360a1c247829f225e1e3c2c185d70006442a14fc00904aa0b5a143c00904aa0db213dc00905ba026c2e382b706420a1c1d8829f14d609ec2908127078627642c192e3239e097c2598283896a561a13dc3b114d61c1c13d82830d3e409c8f98bd2853f026c247829f0136123c1d882b70b8e1c54383828313b21cf43f282f5298a312400191f285eb0bd4625882b23510a1e00482dd050e0f2c1d482678b0644bc971826708fa10e42cb8f9119990f2e00482b705ad0e6e38a902706bb3334a628cc0850f002415b828701350c8600482b705ba026c1cd83b1064229ac1ae8bf90a42049c1e1847d13b2160c61992e308723e421aec3a90b060d747d143a9856e27621cdc009056e026c1b6c9d90b064b1c1aec5c710650c8600482b701364d9c247800913b2160c897846e85bb0b74074809b091e1e3216ec09b1da6116a057d19d015e223214fd12f01a6160c4fd42878e2a1cb43838865232620fc0698cd080c714840319166830b173434c87430dde444424787c7090e091c0178185085a1f82069c5d10a42123c1fd87c7087200bc069863285070adc5878b170ac62c6a001c69d000501fe247807e84ab0a1c12a42459662310204dc09b00120914002829e848b1cb404d8009000e087412280e9012e479414182dd0e050bce27d83cb16b50b761b09306853f0a7c1da8bf6853f370c65242838e5a025c3aa83b721f50916002809a836720ec4f0417183664c1204dc171013611ca0b8c09b14c1027694294f88137450404d8007043a05c404e8a6b000e08747aa8df11076278422a825d1b7e122a04ec09b000e087404e817187e2479204ec007043a05c404e8245053e014c141429f8d2605c4003821d0e2a10fca408639108220ec31482dd1032216419c825e848b0874029824482e302740b8839d04b905c638a8007043a10fcab99480813b001c10e91e4813728441d88a1280a71c5421f85972901001e190809b2396026c0b882f3000e4af41b6400782e24af4179829f07d20fb400380531631001e04d82f3053e0fa41f6809d1bfa001ca778b4b108214042cb8835081e180214fc09b05e60a7c1cc805381360bcc5ff83d7087e10ec1ae8dfd00a63bb21cccc5907e22d2214fc09b05e60f5c5ff800716ba1d3477680531bfa14043748f95053d001e04d82f302e22ffc39583670ada3bb4387800685e70c841794351952e0efc519432988820ca2179c09b0e5a0bccad842f598f631c2179c171257a0bcc1a8809b05e60bd454e435185ea0d22179c2f306434af40b842f381361cb469d82f308a205c2179c2f307760e62179c09b149e2762135c69d0d0908163148e0282e3026c0b881b482ef05dc1d88ca882ef31641da8c3a82e3026c0abc72d0257002469c409b8466026c0bb92bd1ff5026e119826b02ee4af404d812b077a2982095cb8907e22ba204dc12b02ee4af413582330136055c1de825d02e208149cd9567052e29ac1908164840b09ac0bb92bd02ae026c095825d02e2081442c885b10c220ec4098803106a0e5a102c7e90a0a3c2410288d91dea1a7418b826f04ea1a4c97282f326ee4b7472342db962e0f9c6244171877a4af43dd8c892736559c14b8a6b1ea61a7c42381b110b209bc35e4157825605dc95e826b0466026c16d8b770e9a0d441f8815706ee2bcc0b880530a0a52b45784351a57a2ddc16d8ae117262e2c1f38b852736014c14b8a6b06433d4c8478f08825705dc95e826b013636fc15b944d0256106216dcb8f07e22bb2135c62d05b60ef413592bd0136299a16dc233013609ac95e82db0c5a0a4a16dc2db05eb165c37542db813608cc51c429398ce0ef45d9426b800a09aa140c6290a8909ae119809b050227620bbc23302ee115212acc3707ce2c3a124c43f155508ce1198009049209ac12a8c6907e22d52135c09b001208cc2cb8b6907e2321212ac233001209244fb8337057609ac130809b0802503443b886f0eba442412a82931312323c58e898516120f9c1cd8a6a85270f341f88053075109561198009049236fc4fb424981360d44119d2f70466002404d82550466165c04d8aab0e0a221441b809b052609245284293a7ee026c119800904aa165c004809b0e0a21ac40c8c67143e2f74644809518ce10fc1494249887e51ba119c9d904d6098404d8401281a21dc437875d221208cc1f183f107de287c9fb82db04922d644848907166e2c240298b5685b7503443c883510ee1d740048b2111ea23dc17e8afe8493503443c883510ee2014438881310760e5a119d40d10de442443b875d10e22764135800904c210043828469049208cc4ba897718da0f6c15d8b0900a629aa124c469281a21e441a886f221221dc3ae887110261c544ec800904c2026c200870504920aec19b82f50ce20b6c4d786b90f76101c04995a311b21414a7e86a325ea12ac07c83210842120c40487c88493503443c883510ee20144388813107600241cb824888d336fc4ec800904b90b7634782dc87eb089ca7642dd8cd23b6a135c09b04d60b744168351a2f6276216ec26b01361cb416e83f124ba28644dd8a1a85bb1cb404d91ae84d70024534800901360b746a3800925ee09aa16ec00907310b6e004846885af35144ec42898e0a) (q (ReplayFast.packedGroup 6 0x1c3c43e8ea31c25009e12782370ed6009a13dc35f00520354ace425f8e520c4a06fc0cd180100e638a8289078a2762013c24f000a009c395824f06be0e0c118821d110201543968711046e1a5c01c871504be0cd469e826b024a0d442ea80df00c909ae7f188af1575099e1af83830462220471281ce84bf0d7c4a9863f0021009e12780050e5a00e4127802704be345c1af8383043a220438a8729024a01945b08350804f0d7c44080d5004e0e8432483a484bf093c12ac35f0706220402a8231220e5364388878882b305641df8d24849f08dc01c872d1b7e34ea11bc0390e5a19ba100c2bd281a21c440e883b0fc61c54457823723260ddc530412586be1c4439482011052313c092863f0e0108de3f18293298a18d4372853906f22982066c02b003208fa04dd3971e1e32ea01cd2f704ae033401c8009038e08dc04d9058846f1cb43ba872b0b321e2c0338f928427059c62741c780121cb4ad8856d20b2166428f80b51849069e0a687a2819b4bdc00480cd064e07f482c940b1be503363348009019a1a640fe859715fa503405e887707a61cfa093cbff13410336004872d03fa56c433480090072156457e843f0a02165c38a940d09ca41dc43887f70425014e003821d0e5a07f402995b0807308dc1279087049e00e411b80cd04aa03340048333049e00e411b8afd024e0c5ca068c4310ee1cfc3ae86c7038d049e00490590392087471c40cd8cd200243968333046e093c01c8699281a21dc3ae88710eea02a42ea8afd0e52095c066873f03961a7435986b10d7623e427c81a7024d093e1278ac1046e00e434c800903fa183482c866900122bf439482571dc2502c34e887103961cbc39f86e3123100e611b825f210e002439695b10cd2002421f833315fa1ca412b85030e2a139401c873f0d3a1a4c0e542638a221124261850f21b9097e12f824f866e093a12fc72d0b520024ad881fd0e9a1ba482c85d71d31095619d84a6849f095c394841524fe46ac42742458e5218a47f0824387461bfc7e54237a5ee0024116c2570459033634f80cc845b1ca419983a306ce2ffc4ec421b80121cb4199944103fa141c7b3862d12b217641cc420f8ba2083c222848d05be132a0fec349153907b61b4824f074507ae2278dd11df1071e471800911ce004c244810503d6071a082c0a90baa4e6408281b6824f019c0048f432732049c0a08c9310fa0aac23641c791f2385c15389f0834f1754266838f25bd06262478691034d01c60388130830b08b411a850b10f905ee002809681cf02a434890df0baa039c9d640af80ce324a04bc003267611549fb8097080202bc88e8be100060634a06887110ee21e441d8813100a1d7441a817b072e29820bdc3b108e622ec45b82fc812f000c22d933b012e02f488e8243016202be2cb8be0812f000c99d845527ee000c20c84550baa355c88e817b012e503443b875d015e105a0bbc69101ca12240bb821a815f1a440f483171d761af48b580ae82f7447404b80b1048505de348848909d656ca0abc52b285e3aea093c1471df1041609093aa81cf07bc0f4869901520cdc86f89f1054e039c2448f6f0026366ca5e8cfa81d305ec3b840b78d2a45aa057c48904d500ce01991208147312c1cb8c468137165468240978e5a3d1a001c00302ae06d2001c45f0136025c00180630a423b7c25485c7001201bc05783b114d6028c2c192e304be10e47c8906705fd028e00180090136025c03180af076229ac25484010792028c88e40af8136025c0018edf0a4201bc03184a9058a02ba037cf37090e07b2031c5211dbe12a43878691267253fc4d98063031244d4082806e8007000c22f40a3a81a21dc3ae8871108e1c547f1869f18863d4c35d826f2b3d000e04b83c90e5a00249fb8003014603a41d88d49001229ac13084010e2a50347f1887110ee21bc423875d22124bf4093902718863d4c58480b70f6d049e0048a6b0e2a550c63b40e9801202bc61e8c3901d20b5c1f8840d165503a638a828507362fb4a628bee815f002438a809b0e0e5034057919310ee1a6412283d314d60fc459740a380064fdc00492f701460ec453580e90ffa278434f884718363b3423740e981622c844ec40b1a91a310a051d2f700064fdc051858304fa149c2ef936b26de44a2051c00904c210044ec8245281a0a1411b8b0e8007026c04b80090146000c1d88d4700fe0dd2001c09b012e01fc24780090e2a1c1c0578cbd1872149c14293390eb6175c44880030e9102be0048715281a464c4388285161e55ec5e840a38b8e123c0c3869111c626cc79b86ef0fc2091a04bc09b015e03a4247809707f644bc3c784390b06175ca06910b10e21a7441d864f048d025e05780e90e2a026c39680a30012025c0fe8703232616244a593670a4e327c8fa9338814702bc074871501361cb45ff80a3298a098c9b380b102ed02be22f82dd0136171c004827b0d3209541d88185015e29ac1338521024e0f0c0e3858325c6473c141825e84cf026c34c80090e5a35240e3c715281a464c43b83d30fd102be04d82dd04f609541d88185066e00242478267225e1e3c2c185d7281a02bc43c83fd106a10546288c4b03be071a133c09b05ba09ec12a83b1030a00243968d4900121c542049192830b564c0048185224a102488e8a6319ca29aa12ac27b0012) (ReplayFast.packedGroup 6 0x3b3c52e40158046028c00a80638752018c178401581461484387804900460d2c061872b00e2055c57a867b0952005452a80b114ad0056254940d10e2126c290818514d602c442392fd0a4206146578c5113220a6431185c510761f744238635282a057433b92f10452087c21c847d09ba4b8c695878f235211fc0a0922b02ea06a440582cb07aa047400a40c3814614844de870f0e5a16a43b480ae8147008c0518007043a2bd44bf8713048200bc0a68ebd1a55028e011834b281a21c443b88791076204c402883513b2030c0518c57072e2f5a051d40d10f220d443b880510e2204c41d83ef07ca028a0b2c22702171c1c0d140dba4a60e8a024c04900120d7c0118383110201549298a8a8093008c3968d3b0216012406d815920b20f5c0b241598e561e2c818814d06d6059c12b83a681b70124199802307ae2762024c0230e0e036c524815920b2012452f83ef044e2214059914322e61b9c29a837e80930564011804882b3056401180db1492042c76a843912fa297a0acc0db066605620c2c83b032a3c64a3740db80462eac06d905902cb165419440db80460eec5218bab02161cb469d870702ca1cac2cc878b20623b540a084391e961cfc31880db04ae253426b845d0cca2bf434e809882cb008c5d5833313b105660118a490286297a085c1fd0216008c1eb862c82870fbc1fa410b804607f4316834b0f4901c628f89bd29fe01c40c086308093276468285b0806319a483d4027853210a422b402380620014024808f004600c4004810b0062012495e80090052565c013888100aa032c8e1871501b2022c0468023043a1c441a88143029e09ac2e794bb036e160c3f58250828700c401180490e5209ec0168fc482171a647a48c06809300c4024810b02864af4118888100aa0d7c39582670e222f9c94b81e4828700c40858049257a220402a835f0e22009c39684370b4e1dcc755872900ca4a5c1ff895e821700c4002804900624af4118821d110201541af80090e220d4438a810b1236188431a883f10ee503452783bf0ada28d2085c72d0ee62d82024c2550061008e018800500624af410e80090e2a012434c8351021600c400480490d321a4c3a092bd04620874440805506be1c440a194d9220e23840b2858302b21cac011404980624af4440805500121c44024808f0052022c04881c7180e06140d385d128b5069e95784c8830b012401892bd00121c5410e835102174f9c5b040498062012408594d92906050e0188715257a0874004818506a1042e02480310e2a4af4118821d1102009c0a1810b1c4a073c0fd872d1a2e16947f1874f2029042e0fd872d257a08c410e888100aa0d7c3889107021611142c18fe30e9e403421b85a91c761cac9618467201d050e02480310e2a4af410e800906a2050c0c2d56504d5050e018800900924af4118821d110201541af8711004e441c0a188e102ca160c0ac872b086e4b0c709861682cb1c547f194ed121a203a024c0311102012409f8031257a220402a809b84620782024c0310e2a4af4440805502660d7c0248f1d2682099c3968d170136464a024c03100734af4118888100aa0d7c3888789220d00c60248031267607740d387e3009236fc0b28039061e1654058403983ba012438a8185067a069c3f18151004e00c4ab380390b9a4bb46e28d93043a525a01cc7e30b2a00e20d3c0491b7e07740b28031073a0c3ca968699000e0874088c1b31ea900c60248185066e00c40888699040104460248185066e037c0248185066e00c415e8111004e36fc0b283170e520804621940d0baa02a4187887709da1d746cf86c103d213e408284cc806301240c283370222174c6df8165062e1cb41e0830f0c461a7c62186bd006212bc42c41118092061419b81a702220af468287e2834f1a641728006822301240c2833701be1c3c01380491b7e061419b8165067a1ca438a820f0a3e084c00385d10ed2069c18780b107a61a7c2c188950e923bcc0338fcb0bae04420d3c5d10e5218a42768857034d084e28f870f0ed225fc11f420f804e01246df8185066e059418b8729064650346218877061e1d7431486bd0d3a4b9489e865a834f147c38792eb034e380a0eed2f70091071e047808b05dd061620b804880a711045de4049804e1cb469d8775030a012412b81270f1608d482c8e95052216542208df7234243940e386990b9a2802024c1850e561cb43ba8d3b004e07f42cb825704fa2bf42838127046a0a441468049062e1b0442c940b20b2079c0ee8052824f095c3ca8e9716a2084c43e405380a6174c3968d3b004e079c38781fd04ae165c0c2872b04fa2bf428387752b62144421f90f121c21da4a898e9509a608da029c72d1a76009c0f3825700a6049c1488e9700920772093c02703fa1cb469d8257030a1e543ba821d10fa049c0b38c5c830b1cb469d802704ae0ccc0c290590b4e11048728e95046a33ec93a862b2775061601383330e5a34ec12b821b0eea079c2e58283043a08b414295b10d321c547f194810e7e10e41078184850b009c3968d3b0436095c0f38283043a0ccc38a8b6085073a541488e9700925142116c72d045a34ea10dc72d1a76009c38381fd06621ca412b827d15fa16a4213850721e21444aca821a84fb1cb469d833b20f60a3439f821d096d093e1f68398846f))) (q (ReplayFast.packedGroup 6 0x2431c843928a205e43b189e705160d0c9c286630cca19f43f0401d80464fdc00e92f700450076018801d000e1c1c07f87bf014b21fc4228adb152a2b747638a58806300c4039d3f70045018e63c8cf709a2308a018c0070062018c3df80fc80c700c400481510046001c3df886700c60aec19b86990b5634f412b8261071637047b58f7305f2092c90087cb13d63d7c43d874280c700740188007033e00243df85ab10ce054469e80a51b8201cc15a8f70803b007401180630b9206da07ecd3d0b5602ac22480710a224372078c52508e9018e018800700c600244338d3d157e0296220839e80c7008ca33801d02fa105c0b4827f0741007601193f7000e00c446180fd004600c40318009003901a624785c7267216f437b86ff11a5018e01888c31a2e16940048151000e219c6e080630d1e45fc055857c80c700c44618d170b4a00240a8800710ce370403480fc806300c4011873700c6519c20c91530366075405240bd8b8a03c41174063a056519c09681308063067c01193f7017a008c018819d035e1ca40f682570ba216a4033824311c200d403181a2835f05f40b4927e833b0024168843302c74b6493f4031817a008c0b185d30061058e05e802325ee248a0abcdf115b502f605e815682b3058c0e9415782ae05620bec4170832454c75d41598a421714387872904ae067c314876908961e0c12287c715f61fd493f415782ae008a0a3c5d3028e2fc4a9d41578a420564247921f02ad05660ab82b9066e05f20abc5d3035e039a098d2051a1d03c637d949926f606fa073c2570e5249fc24892ad26f616ea05bc00902b1029609683a0806314841a589bd00621cac0ab80a5015227c43d78b5105850296395800915ea055c29089bd04ae0a2c89d84148063148438785a9006102860ce8188803b039c1a58131003a113c9fb80a0803b04c4348848f003a0294078895528061bec05b81eb226e4ce20e2c241013a00bc0a68d2a836f14ac0d7c1af03673aec20b41a795422a7454d81a18bb2141c38d85f0833b182499c40238606008a093c58b231d0476290804929fe1bf44694023800e008c55f8007001202be22081a114dd008e01180af023a40c428f872b0e1e095c03186690f2a1d8c141411d800e02bc011811d15b61e2c81885990b96001c0048add0d3e188c28f870f00c6053494895b100631da4018411d8046172c387937f000e002456e80af00461e2c28f85990e1e1c1c12b82050c52019c22e91b32b621a740ce40bb8d3e0bdc3a540af8046095c394852123560e849bd95d5040500ee4438cea8063019c6498447028e155a011c0230076067c018403b8076001c56e8ad10e0e34f42838c0b1f0a4dd42088d228077067c011803b0063001c0048031015e2b6c3838a95154a29bc9988a58815f19a4ac78235024d00ee011800715a21c1c56e850700760d9c1aa888915b500ee011800715ba2b4438380070eb6216443f91f90e1e095c28393ef0d3a1a7c56d862906aa4bac8d9835708ba2a54552910121fa296414b811c8047067c01d800700121c1c442887f106e207c884802315a2120455f403b815e16a433485c503ce1ca40f682570076090c2a78063074600d421280ba83474a3c2268552815f001c1e385490012001c56e85a9078e1ca40f682570e0e068c12188e10a9e154403180af0299018e1b5811f00c502be0578751192601c4212921527dd068e2e885d30a2201c40fd93752022104455241438882050a0d0c707228622141bd8837103e300a0cac51d0b0e24620c2c5031e2d05de6ea82da80bb110402e416d82da2f941f28c5282db0fbc1f18c0482cf141c205415f8a0e4a6a07ec5110892168407e415b8b220582018c72904ae00c2050c95502ee02848b341438e0e21ac4428823106e14dc3728632823b21f406241098e3617646d788a081eb1c1c1cf837b02c101762838b6b28163b842c88801105e21642fc847b0c021b0402e80f5081e07140d040fd8156345c03890dc81234114823846b017d022e28394ac80e343e464e8d8080934ce4123805f29fe37340ed89f48047322c6318c830846314a00ac7290e1e1484a55869b0c521c041b387c7227a0c92003c72d00460054015808f003200a404580cb01ae012411e88b101fa4af469d892902a601c47e480071f163d240008f63069e5662038c015004601240468071289a24a44a093e729d9012600a804901224b3c04680d5012200a40b6815f110503f676f8014809300540468009289a008c4a080fc802b01240028109023a55c4084811d009200542c18ab50b864cec39585df26d6149c4d586191eb61ea496c925504a62722084c049002a008c084933b0476001c03885cb0e1e09740618df124ce0c3a084c049002a008c08e85832676056408485cb0e1e14849719369225e3f2c3b0802f04824f1400341098b961c3c1b382f10212105c9338277000d047600a80490046276499d825c8187089c79140158092001400a956500461194061834b281a21c400a8023023a50045ec411da81a21c44ec83e528023122061c0230696050c62b89d88163089c4be8b970215028e75f810a80e3290c1de8a2880c7095c6274015802a008c396815b002a160c971843912fa0aca00ac023002a08ec0388063000d01c600a940d10e21484011834b00e20b4c4ec4071830a) (q (ReplayFast.packedGroup 6 0xd7c02e854d1102012c02987250e6a2adc0998015018644ca02ec0310022220495e804b0e4a168c2708739024a1ccc02e40c38b062134566405396ce0044018804b00a6230c39287350e1a4af4118823906be15344408015043a04cc8998583018604444268ad881872af4283821080a7005451c8b6700a501964268a3c80a700440188015009603c4029870d0185014e44092bd0e4a168c399825f177a014c5e180650236369a078c70d002a004402580310d6e03c4061d2bd047208c410e835f0a9a030a078d2bd11021c942d18da90e72049402ec06504c500c65b3804b00220aec00a803101e2206c02e80f5121e0ee40a940f582b60ee40888a9880bb206c0788a31026203d402e8b8a81eb0fa4069cc0b146900c602580112316160c097803114ce05e455b844101e900c600a918b0b0604bc069803114da462c2c1815b8222298a096c4412816042208ec6ed0dca18da018c22500622af4549844107c6450a018c03107c62a24088c4412816141c084c8012a9a11ea069ca390576034c5c58b9300bb249c02e8c0a81a728d451780c987c6302a025c0c929b20044386835f00961e2444040c98e4a255c3928dc90022044400a80f1103604243928737002a206c07880d329ca0d9c08e80c918b2141c38d85d90be24c1c535411d87724c1c0d340d3802a206c0788707023a034c0af8c58823b0ee408e41098e4a372400a810906ce1cdc383812d02b62e1c5c685070806102a0adc3e906ee022c9838bae82130054383873702b62e1c5c68b8507c204220adc12d07d22e7a096c12d146104460888acf022200548c585830e4a1cdc7ec815b14da08940b483e31525044600a918b0b061c9439b8fd902b605b40b881730f76174c1608179022229aa0bcc3e3151905ce6f89143159a556c12441718e0e0874112826f04e605c43dd85d3058229ac31189e103ae20ec4238c6702e650520b8c75b26ea27842818a6b2ab6319a0b6c7250e6e3f6400a918b0b06056c0b6816902e2022c0cd8a6a82e30f8c1e285d301160b0454841698e6e1c1c6f8914302d22b1421f955b155105b6112826f29561a4c53585070c461a7c33a8f9518e9056e39b870702b62f2c5e18ba702d1056e0ad816d171e2e8c1f18df122862f2421f955b176505b638394ab0d26036c04582b082d34864450415b8e0e056c5c78ba32a2a1ed440b875d13c22f24349955b0c522ecc21f833882b71cdc38385c50582036c1bb82b103422e3206dc5071b3900c6383803103be107418b897081930c7ca868d2c81731c1c0b040b7a286026629a810a80e70d7c039401196ce0042039d2bd1102051406d401180e602dc0088099019202e454e8acf156e294418f8441223218e478b88430a1e1f1442882970d3a1a7c7618acc81731c1c0b480b914ae2af43ed83eb02b502e618f85071e2e1b042208859017229320b4c1691a42054c2208639108233a444041698a0e292454c831b08823c5a064c0990022005451c8a31146a28a42c883eb1815026600a8011016e01cc0b494d90e0e05b41798a9d143e2b3c528831f09fe2aac18f8707204e44540598099159a0a5c31080c882db00540b494d902da0afc3838179063250f43f78859182e20342098df107ee2b640b88a9282f30afc52b831f12e105b6a6c87071546292424a85071ab505a651c94d915be28c43838a3f1452141c69940738e4a255c03940fd94920ee452140d382122992039c015002202dc06980fd00e60ee45d58a63121e302a039c0f102a601cc7548a5e82a7164454c40738e0e01cc54c40fd81e22dec07e81318b2228d207ec70700e628d2069c011016e1c9439b801510360d34078823b01fa054c069813082a70c7c1dc950d207a141c6e69135207104c600a881b01e2297c52483ef023b1c1c54d81a70bb2242c08e8a9681fb00540788b7b01fa162c51b40fd802a206c07880fd0e0e04b60848a3681fb1c1c5d6808b0bb22ebc485811d175103c651c8a9d0772299a069c58b153502f650b83b9142102de10e92bd016d01ce220816080631c1c7c24011a2f2106405e902b002a519c8c587250062105c0f787c1248a0044039406380c61062061ca3f1472022c51e40bd882e00540578418816f005401140afa48e45e482f40ad815a28aa048c0150046054411d80af01222634813921c815f295452b808b14a102b651a8a0d147a04e442640a5817a18fc11740919eca09d470d408fa06609d47204063a05607bc047403b8076018a047c41702621f04922407383de0e84365922c806300c48158131006240ac00a84170f820a849224063899e332471e403b84de09941398e508047030c0114031882e00540564023945208945214015800e00543df88f2803b0064016844f0052054c06580d700ee023c01588e30cba00747c5950f116222d42618241044e024200ec0cb003201dc06b8029011e238c32e80f0802b00540048007003a0c0c011819f0075008e1f083e318c5007697b80150f7e0024003819f02d900560398023003a4cec01192f70f7e001c383801508a6029200ac7bf000e008c00e80090e0e00544338885106e00c41bd8a6e802b1efc00a819f000e0024383888522e602bc0314015803a1c1c38785cb016e1ca412b819f0c521e0c442883701a60052018c72904ae18a41d186ff0e1e1e0c05b81ed033e) (ReplayFast.packedGroup 6 0x1d1c34f87dd19fe53745354065a91a31d2014c015000e00a400a8007007e00442e98001000e45e41608acb15861c6c2ec805d15aa04642f88ad2805b04547738463031e3f4c0c78eeb1ea1004600a800700221fe2014c8c3007d00460168015000e1fe401480150002001c5658065007e001c008918b00ba04bca118ab90b0611e41cf80db294d019600a80070e6e00fe7fd8ad6805300540038029178e00fc5e085d90e2a4582014c029000e35cc0038d7b0bb22dcc64883f11b0e265c0934029802a001c01487f880bb171c41e4029a8ce462c392802900ba168a031c87d05d500b66df8000802b001c00a83030fe5005697b8001805a001c8e58007005a3fec00a933b00c600b411989b5000e00044bf81c480030544a11800080c7005499d801500c64d9c9b5845302c5018e00a85cd01cd00b600a8007005a3f9456b402d805a00740038ad7002a4cec00a800702aa2ae40978bdf2316160ca1188991585014e8f18103136a0a52016c0070f7e2b5a00ac02d002900fe5e683bd191d005600a800715ad00b60168261007d00b60168007159500fe0038ffa805b001c016803f0b2e0dbc4ec403f805a00540038bce807344fc7ca8da0805b0054003819f17be18b456b401d800e1fe200ac007002a0c0c3fc4015800e00540089179025e2f7c565918b0b06036c56a4015802a462c2cd91790f7e018a00ac7bf0029005e09e826f04ea02fa00ac419015e105a000d05500010046384870b18e5001e003801111e61ca400b8015003a4af4440813f0057051404d8072803b1ca400b835f037a005c01c801706be005476b801706be005444092bd1516052c92940178022001c479801680331c1c43f4017802e00440038a6e802f005c00a80111a7636fc00c8011000e296401f897c803300540088d3b002e36fc008800714b200644be8133087234aa00cc3ef02c9005e008800714de00540088d3b000e006411280172676289c1f8801d00560e740ab402b90ce042a00ec0110032001c00a8017044a2b740328d3a802f00640038011044a005c55f802b003a29640168a9507c602da00ec22507de02644be4017800e004400c8add044a0074034802d152a0f8c00b80a32285005e003801100322b745688015003a1ca41128ac90e3617647d78adb0c5219bc1e3805326d200cc9068017027501a6008800714b20c6c1f7870701624dd42e890f880a719bc1e3904a803b00440038a6f00a600640038011003a160c1128abf00d200b40648a9480d3001c0088add14b20c6c00a823b15ba2afc112866f0b4e110488c90490d3a016422481cd182a15bc0504053800e004453780070022006400e8add002a34ec1128065073a014c56d40658cde08ec52c831b207e030482f87c1049a49140fa92191fe50076008801d0b5500ae003801115ba1c1c1128abf005629640168a9507c605846f8810b0872110c56d8867156602a44aa402da736559c14b8adb00b206c2015c2250e0e0c6c1f7832f02c250f456d84390886216455986c10d2213e48b240298e523f6200ec5830022001c2d4801915a22b7400e8011000e29bc15d85070022001c383822511da022c56d956706aa2a541ab83e3227e1cf48c393ef26ea02cc2ee85db0fca03e435187470c4e0f3a00ec00700220064568870714de2b746ae8a588033004400a80071481004600880d500521c9400a801d06be00647f2959c803300b4014801900564af411e8881029e519c002866703f100b639b872504f500760088015003200b43928065012245f439a859f089e234400e84410cce033406580192386035c0ec835301fa24a4047401da2f20044048872522fa167c7e4812f1fca036401684610b06019400e85c300d220f40614091a2f202b405280650022032c00a801923864f7c2e4874101be4a845be8090815b462c2d180a59dbe0042032c011002a22b2008c7250e1a0054008917d0b3e029439287350cce0044056872522fa1cd4032859f01f6110406980bd2a1e1c34aca85c30b06044408e851b29ca10d44bd40bd80221c948be873500ca02b42cf80fb0882034c2e185831fca1c3405e811d07e2093c97680f081a7005440d823b01fa0d34111831b12b640cc41d944510b200ec71f864b206a11ac36040ad80221c948be80650b86167c2c18fe5025e02b4160883d2676030e06180d314ca03c60ca8a6a81a70f1460540c382ee298c2618904815b0044392917d025e01942cf8fe5267601a603482b70b06302a034c0f1157a286c3838a4d0636409c27f8abb00d22a9a032c7250e6a199c03240698f5601a2032c725002245f42cf870d002a0194052c35f018622040698145257a0c2c11888fa80d301a4304818880cb0044392917d002a170c2cf85830e1a0294032881b146a500442c92ed227228cc5fa8a3c80cb0294008872522fa00542e1859f0b061c340978743058220f4188811b015a07cc8f482e7037604cc032411b97162e845dd83e31e950296052801082232464605819914d5030e1af80c281f7298c1dc8a9881eb298c6148a6481e30894aba40d38e4a45f42cf825e818701cc76b40a58e4a45f42cf8583002a029499d8a3516f6302a052c0150e4a45f42cf858316ee034a02ec0a502b21062029c9e110762652025c4e501f619d2018c225185100465b3870d0062004495e82310472)))) (q (q (ReplayFast.packedGroup 6 0x29a422080af1082208ca3440af814202dc5348a630e1a1734a0b926714d502860818a6314d2028404b8a6d1dc22dac34e869f0bae30545354097812e02ba05bc0bf14c6299405b8a670b46157c43c8733281a29ba05fca6914da54345318b6b14cd02d65318a6d14ce126c28284430cd6112428890e0812b299c530805114de1c1c21f8501015e29b439b8a652a1a32e404a80bf25360df46968309105e20c4202883b1026200c31c84ab08f60b341d540af94d229840288a6f0e0e1ccc2c180b514c6381c2cf8a652a1a299c21f8501017e4a6c6e7869d105e02bc41d881314d612ac9dc82cd0b8a563452140b594d2014453786670e66298405a859d14ca1efca33828101e102d6534805114de1ccc2c1870714ce140405a8a11032e3d9c12e8dbf14bd02d6533853100a229bc39985a30a02110c0288a6f0e66160c39087070a4e1724ac68a4301ea1294062847d02661f0c05a839e81eb290c0288a6f102a20dc3cb85af1455031625584a5012611f44d2931714ba175c0c540b587ca2972050cfe514cd02565328cb9081501ae2e2852100a229bc2cf93810fe24b8c53284390e3601ac3a584e3112213e441d861f282a4b34535888329fe275a035c05114de167c290869d0d3e29ac49b89d7016a0092028c72d0129013e4aa85211a56013ca7f403380a229b4052849b018604bc3338733014201ac019821d0046563434b833f0f22183c7ff406b83c63ff4011803280a328ac534843f0a0613945358051043a008c10382ad0126218c06240518a0610fc0358f170d3a0c6ca3d8a42806729a40618a6b1eaa20ec42c803300a22fd4536405194d229ac7aa8841106a014453387330b06199c534849b087e373c824950d1c0e1122028c6670e423bc48c480f4806729a4061823b0066014434e869f14da199c36c40519eaa20e4884812f14b61c740d88e0d0e920a5c23e85d707b20cac03586ff00a216e4536833f2a8d040e5378095812a026207ec099000a030a06dc3b30181008e01180da81f70d1c1ef404b8d3e175434c804a81830004541400380a6000c0048a390766001454e409d8fc251ea04ac00102f61a02029c91501320004541817b14f90136000809902f62a0a001c0010006013448a8a82809b000c07d804d122a289a026c9150132001404c80c325ee000c0268ab314de0d64003805314b21c3c56b85cd065e499c56d4053800629bc1f8870b01f6219c95d404d809a245402940778e0e450c4358637043a208c9fa4053800602646df8add093603ec002850315ae10fc029839d09ca2b6a029c86702a211247be404d8006013448a8a58809b126c00180fb0182014c48a809901fa2b740818ad7068a025424d843f013a3cdc03b91cd009a3bf204ec009052a027479741038012000c00340fd818200240018915000e02540018503176a2b5a060c3f3000603f40818a41018212c44118a350e1221aa081c21d075e040c8c4873b09621cd407c8583293615d45314103800602640028a6e81fb025424d80fd000603ec3848103148212c451a4103821604440818daa8223368c4da8ddc821709d46d592dd1b2103f604a83f30936000c07d84ff10d60c5c41180c104ea09a407e810b25ba26d4725410b9e0e09e470c40fd9cee49c478540c1948246242588a371ade28d2001c72d0132001407d80010006030207dd33b122a026207cc0bd00122992052c0010149030e0008455112629ba04cc0c30131035615283dc809f013c09081a90299025e34a809701323ce404b80990002296c3d98a2b0b5e1c8c5328fcf0b0619b43868a5f14ce54345df85fb112228443ee86552b2a297452190ff293e0a5c06a8a6a812f45e40008a6f012e29a2073c4010131032600480c881bf0b8c96540a39306028a052cc2d0149036e5298a69044228ea046c151029e01548a3405780ae02340d281211202533206cc71d0e964e1c34e81131479012e31180a92b0e13e402540d580be1bec301933881a7089ca4682ce806b23749798034819b060429794fe81971c2c3da40c98002064205ec00114f228dc05e83b3000a2a6a061c009014503060008680817f176444b8340817b28dc1d78a64816f161453340b1988a27a2057c6290f1a44f41c640ad8d26557ca8581ca814318a405040a594b6107c51540a380020702050c6670a89026e82d826d1cf502660008d3881230834120800929a1023e3838f4b1be2219421c821d10960a3a039c12b251101ae21f895113aa18e2034ca5905322a52032c051247a08f201fc03f00ca2922015c0e10055019618f831914ad00fe18d8319154500ae0678352805307fc0708028802b002490485c9002900a60868352802b49c4777807c800f558452c40018002001c472400180020054440813f257a1ca4004802a802b000400a825f00020d7c545825b0e221e247bd401d947e28a418e8a30802b2204000401183e22b5a000c011002a001c0008fe5007d000600a80070002519c01f4001802a001c01f872900220054000800702aa199c00e917d15722b0c56a812f0b0614745b2802923d207cc815831705ce367c2f0944b29ee04cc27c8539122e1b02014d42308f22262008c015000e1fe40148011002a0004003803f000e2b2c8c5812f0b0645e456a805d02322ab403285d70b92149c2dd82c102ea4864ad1806b105e) (q (ReplayFast.packedGroup 6 0x400c817b134e0ec44c4405d8032000402e899b12e60edc004892e80bb006400083b11335011e383873c8033011c0438019008e270402e89990012036c49d405d8032011c1d689c0808f006400088bb118a0eb41d9805d0065006600c88f11306167c46789830b061674002807f114a011c8ff407f80fe1e6440f8057027214e428e88d480ff0214041877b00ad006600c80050e1a022403f94631149022602392812956171c02b88cf1306160c042808302721dec3cc881f0a7e10f4465407f800a011a00cc00500fe248400c80470306172499e401993fa00144cc89b70cbe0f8c8fc8018810f00044d6407f80fe00144cc407f8e160fc403f89630e7a1f1404c407f87e21c2c04389e523ba01fa043c0850106374a03fc70b13e602240418087055e282497a89cd00fe3ba4502407f810a021c03f8b43136d026604180872a0a27f2031c1030ba6018c07881b880c7018c28f8103028e25e439b80630ba6040c04c8c0d01aa064a031c1030a3e051c0a481410e6e000408580fd066e106c0d695930002147c38787271d6e0dc4ac893cb00c5040e39b8109034a040c04c41098222174c4ef8109082e04462e989df0131042e39b809882130cdc07e4103aa0e03f207dc5b31f9620442a840c994fa256c522406b8b16059a028c06b0192014207bc5d30bfa44fc0ef858303762d4c0498ae681e3148469584b50b7d03b651f80d995020ecc55140c5818a09a41368e28818b389c13a8f9c811b048496681a5011901de13488b280c3060c07d4003930617bc0018009018a0364030903308ce40d4325803b00ed01860048061027a192c82b826d004501867f2860900020014004837301f201dc136904d0412448c0b787170862003403090990aba427a06cc0c51fca00247398e3f0c1239d4000904d0412448c0b792ff017903167f280090246190c0628e3f1cf241349498e750e8e39aa062c47101ee40cc32190ab227a429426e808900020024325904d04124144949816f060e09b48548fa71f4a571a05bc0d900460314542800500ae000405b40c5818a03663df808e818b008c00083b314e102fe7aa9557004600241138056811f2a54000808f14e102de1d78a70811f0ec41db805700bb00240114039887e0612011c0230b0601dc4c180c2804702fc51d8707004628cc4428837007201dc02b837b00b900e60118a3b00720c1451a80bf073d00e603b80c30e4245e4a798023146628fc2818a3b087e02fc383803914710176a788a3a80470314520808f00ee015c05f8a3b0e0e0174011873d0faa0004516835906fe56b439b8a3722f2260c51f85830b3e057c51c405d818a0172047c077011e228c061408f80ee015c51d8a3d011e0cbc514408f947628f431180bf011d017602e8a4080ef001405b80ed257a28b406c8077147602fc3838a3101e228f4311808f0e7a28a407f87e5293e28ba078c0b71ae201da076c077147602dc05f821d1be235c451e40d981e228fc06c8077147602dc51e91d100960a8c51440d99d4201de05b80ed000a01dc51e80d91472040c2cf8eb2820702fc51d8707110a20dca0b8a3481b302fc51d80ed016e036451b91810205036605f8a3b01e228fc0028077147a50f44488d6480ef28c451980b7017e28ec03b8a3901b205fc081c1431469036605f80f1147e28ec383886b104650f444880b7115a0f443178103145a0fe424b80d8820702dc3888a3b29b20d7c6da8a35120628da03bc0ed016e543c51d80bf016e05fc03b8a3481e345e407640b781e228d405f8a3b016e050c51c4077860a01da05bc0b7000a28c205bca3b01e228d405f8707080202dc520886b10463da47f28a3681e3001405b8a41000a28c45069179147628fc3838737146e03c451c80f58b3e260a078c58b111503b652080c5947601ae000806a817f02fc0028a3107c228bc1f68dcb141902fe02b83f107de0f8c5068a29145e03f451d870d095a28cc0628a3d017e1a5ca6940bf817e28ea062c70d0d26518a05fca3f0c464744948406b8e5a01aa05bc001036901ce0008072816b14ac3de85e90306035470240af9d0a09b4832403f8eba205c41f9411087e188419c401d807e0072050c503087e4ff2021c3e30e161e3c23e8e3302ea1484338933915663cd46d0887f10ca2d0c39e843923f2205c3ea855529ba4bd4099830101da010c04bc37f00020d64541406b82f60262033c72d0185015e05780c30067028439b809714da00cc02b850714cd015e04b8a6d14d200cc27c80a10e1e172c2cf87570c3e1c842818a6100ce4b8c21c93810a42015c44194ff08fa3e44535403394d201ac0198a6a80d7025c5368a650e36028434f86230be23e5433a40338066025c5368a650e3601aca869163012b1a7449b406b8e4202d2019c09714da02bc0508a61012a00cc0aa8a5d14b60ff403540af8142025c5368103015e299c28387210cd602dc532950d0e3629a404a82c722c629ac34e86910c5213b40e194bd08c102de081866b0d420282057c103015e028205ad4f3014102be390866b1de10286534805114de298c0508a610886025c5368503015e299c48780b52816042451540af94c602845308a690886025c536850300a229bc05785830b3a4d8c532880110b230a43df847b0d8209c451540af80a2260c53740a1820602845328a6318d6) (ReplayFast.packedGroup 6 0xd8c1c48b110086173c032845925bd010e000849f181629f201ac2610069009e0218011004e0984000917901d9010e008872d00320014019401184c2030402182610021010e0028066807f000453b402784c2009c002803580ce006402b402784c2009c008c04d0021009e1748035004d00f63908c0f014500d62838261000229cc0528a7d063e1c1c00986c114ee216441d888b018e284a013c00114f5006601391791306160c01883af04c200040298a810e62141c53e82250026022c53b8a7f0e6e29e42ec871b22c61a740568019148900c61d7800114f6260c1d780011fca167c53c8a77006229f2013c3af018100661f7870b253625f4a1e80b308c606aa009c5070b2204b2005c387218e4b4a004c2e10121001e02e80570012002c00980070a4200641f783f107c62964513808f00c624943e185a905910066042800915b6016400c847d00b62b5a00cc009010a017402b870b00b2004c3c785d7007a48ba003c0130952004c2e8800915b6017402b870b15ba016456b8007144e0fc419793ef1e96016c52c84f9008d001e56b800900b22b740058adb00ba012c07f800700d206c2009c01900ba015c0098a2707e2219c3858027006a1a6403f8aa500ba015c0098a2707e2219c0048adb0e162b5c39e87d5012e0894520833705da0a5c756869d00b219a436c403595ae2acc02e80570026289c1f8870b110a207c41b8867014e2afa013c21d0091004e55f800b00122b6c02e80570026296407f80b706b600d455985c915ae001c221802700e627bc0ba899e806b175402e80570012002c00980ff016e2b6c0348a5907de00d423e8ad10e162d0c0ba91a90b7e16f468b852f0bae51c46ec4013807e017405485d5006a11f496b810503be004c27c800b15a2015c3858043016e0f8c69e91868087017405485d525ae4d6c2a387c2807f002c01f8add15ae0aec03f803508fa2afc0048adb00ba015c5598071088617240218045011e1f0c0c18187123a149c06a93950bea169468b82a8808b00d423e800b157e2b4402e80570e160f8c5a1888502ea207c8d489031591010e311818d08fa1c2c14b867300c202dc1f1829b0196045c7d988590456089407786be807f01fc6df8aa4806b002456d8035052e2afc01f8849106e505c56b403f80122b6c9788ad6806b01fc5528019157e002c568805d00ae23cc01a821d0f422b7456b822514820cdc93282eb156601c40498443085635b41f883e31592289c05a808e806b01fc5528019157e002456d805d00ae2b5c3118083066e00fc1f883e3144e023c4f8803515661a5c22182ef012626e201fc00915b62afc02e80570e161cf444e87d51566025c4f88866806b2b5c9cd8a8300122b6c311805d00ae016438e805b281e0fc42eb8967144d006602e800700ba015c01a800915b601fc552870b291a006201ac00914b2017402b83ef00161c2c07f88670091002e043803500ba170c01f8add0016001c157949110ce054422480ab1b75002e01f8add15ae170c02e8057010e289c01a8ab300fe2a940048adb11e6043c55f85210016011421785df0bc2178c44188eb01f6252420e403f806a2acc0048adb0d3e2b5c3119290806b00d403f8aa500122b6c02e8057007e013c52c8ad7097e010a027c1c90d32444404f832d010100fe2e6803500fe2a9402e805711e6013c56b803f222244e489281511b6608940378a40807f002456d8ad7009e017402b8a2707e22964003803e809f002456d813300ba219c56b862320622b2438785cd227212a400386351072442402c871b1c1a3e543a44035806a01fc552805d25ee030a024c7d1012d011e23e843924c100d602e803515ba08ec03f93f7154900d602e805714b20fbc0048adb15ae087435b8035007f025c3e9883f017d00d602e823b14b22b5c03f8aa500122b6c02b88f3026600fc433870f20622b2401a80010d362a0c38f89d30a3601ba01fc13327ae00fc021c0d3016d00fe25f80792a8a160c2fb403580ba1d0c64385cb10cd002656b807f154a017402b88f3007e2acc00483ef07e20f8c52c8a27011e02a407440098012021456e805d00ae1c2c4768035144e010c0248047287a22143ea8859112220dc04b803d026e04d4917874b03a205749f780b30d7a142427e862705f61d4a024c05d000e087403f8aa500ae08945208337135e02dc0218035144e1c2c8f980c0808700fc04a8ab2806b00fc559803d012a00d201ec71d018100d601f8ab300ba00d402b870b245e175c99c40358a3600fc5598035157e017402b870b110a207c34886f1190e14dc56840358d22021402e88f30e1e321c2ea8691091e013c0668521007a111407180491d6e00d410c805e807f017402b803f0d2629640428add0e16010c0508a268087021c02e8057007e1a4c52c83ef000e1d0424d808515a201c402387d5012e04cc0218abf088634f405c4043831a021456e805d00ae1c2c07b85d701ba4da405b85830085021e03f933b154900fe03f8aa500ba015c479803f07de0fc41f18a59144e023c1568c81055a3ed404e403f810a2b7402e80570e1600fc432408580fe2a949fb808380ba030a03fc05d01cd01ce05b8a5907ca01a416a94de80bb0014039401994b202dc03483e522290026000807f00ba00641dd83bf12d20024496407f80320ed402ec05d000a))) (q (ReplayFast.packedGroup 5 0x2402b801900261264007826123ae006c086800b002200ac00c81f702920072009c019001e0044130800b2982006c015810d005207dc2cf801c801f003c00582610cde004400b800307662a7c00987211b92000c1d982610022002c00080d90f660054439803d0b36167c00680bd00d62a72009c00b0002036400183b30f66098454c801308822a747f28c5f017a04745858c28802f003c13080030022005c00583b30f66231c21b801b069a0f4400f801d25f6174c0a480df03750076130800b069a000c3d983b3153200747f2950f1286317c05e8aa1153e041c54b401d8016000406c800307662a740098a9e8037005400180c5072a0e4c00d4015806a001400c8035002a098400580030766000406c936f02d605bca74802b1fca003454e80cf0016098403e91d90a0e341c84d401b9ca609d48274019801e005e00582610cdd00560048129023e00541c38056802b047c094801b005e0984953400f8006003c1ca8265001209840008015049a3e6c03a838900ad0056001800f072209a405791312141003e00180090002005403690231cee02c400b8ff724d63db400782bb05c63c2c075804126de3f6a007c01500da0984811823b000a003a00bc1df0832003e00a806d204639dc130800b069a0024057800f00ad005600480570022397c1308001002a01d49ae800d20c9005605880028023001401a400f85b20004982800c8017000c1db9179000d00261de80188007009c2f78003002200c4019400384c203f401382610016000c8a3800901ea2c42004c00b0006009c13080090042000453e800514e6284c1f6914726ba01541b0803f1e3a3b5c4e8934114fd00260058003228e4d7402a802723fe0024982400b804e3f94130800124e201f4a608e4f288a01ec904920d29665444067801f002a002c0168a128007001400080271306167c01f80170006250c224801d001a026a001c017000600ec002826122f20d32001c02704c2260c2cf8b11001e08748bc8002801f0014000898322f2036410e801704c2009c2cf803f1622250c00e809b00ee328401c800e803b10f40804003800a09841a6801d0005005e01382611306014c3988711000218fc02180170dfe0e0c3bf820b00aa035c47d401784c2009c4c1800100a61cc4021863f0c961c4410b830d0e0203841c0804525a600dc1018609002d01160138fe506e603e402989830e6209843888001061a085c072859f22f2010c31f87010702011406881330c9600fc28e858323fe011c30480170872112429d87a7104220fc0644047a826521c8ba40458c160234101404380a6167c3258001000a00fc2c18711070a) (q (ReplayFast.packedGroup 2 0x40058006800300d4004826100021dfc10a400b8002002401a82612a164c14388800b00060ecc06880e5062a096406c800d0e3a003c1b28011153e01f400984391b1a365c05d80251541004e34584f901e6145414e926715410046390864b0e69003e1c2838300aa08741308a9f047a3e64aaf8aa08013) (ReplayFast.packedGroup 0 0xc3df8000800701440034001804600d40028003076e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38474 : (runProg 6 (evenMask 217) (s38474,get4 s38474 0) p38474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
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
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h52 h54 h63 h64 h76 h94 h95 h100 h109 h114 h115 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s38474 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3653,(R Z7456 u95 95),(R u1 Z4 1)⟩,⟨(R Z810 u76 76),Z4711,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1606,Z5231,Z1606,Z1606⟩,⟨(R (R Z2480 u46 46) u64 64),Z6690,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨Z194,Z3874,Z7639,Z194⟩,⟨Z1006,(R (R Z4810 u12 12) u76 76),Z1006,Z1006⟩,⟨Z1894,Z5387,Z1894,Z1894⟩,⟨Z2757,(R Z6852 u95 95),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z362 71),Z4062,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1143 7),Z4927,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u36 Z2041 36),(R Z5574 u114 114),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6953,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u109 Z632 109),Z4287,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1322,Z5069,Z1322,Z1322⟩,⟨Z2241,Z5850,Z2241,Z2241⟩,⟨Z3415,Z7155,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3712,Z7498,(R u65 Z24 65)⟩,⟨Z875,(R (R (R Z4745 u12 12) u76 76) u114 114),Z875,Z875⟩,⟨(R u1 Z1666 1),Z5274,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,Z6743,Z2507,Z2507⟩⟩,⟨⟨Z288,Z3959,(R (R Z7703 u52 52) u95 95),Z288⟩,⟨Z1049,(R (R Z4834 u12 12) u76 76),Z1049,Z1049⟩,⟨Z1931,(R Z5425 u114 114),Z1931,Z1931⟩,⟨(R u63 Z2833 63),Z6874,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u65 Z418 65),Z4115,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1203,Z4949,Z1203,Z1203⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5614,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u121 (R u115 Z3046 115) 121),(R Z6990 u52 52),(R u121 (R u115 Z3046 115) 121),(R u121 (R u115 Z3046 115) 121)⟩⟩,⟨⟨(R Z677 u46 46),Z4334,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R Z1388 u92 92) u95 95),Z5105,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R Z2289 u100 100),Z6053,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3469,(R Z7225 u52 52),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3782,(R Z7533 u95 95),(R u1 Z40 1)⟩,⟨(R Z915 u114 114),(R (R Z4766 u12 12) u76 76),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u36 Z1726 36),Z5324,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u115 Z2644 115),Z6798,(R u115 Z2644 115),(R u115 Z2644 115)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z3996 u12 12) u76 76),(R Z7781 u95 95),(R u7 Z309 7)⟩,⟨Z1079,(R (R Z4869 u12 12) u76 76),Z1079,Z1079⟩,⟨Z1969,Z5469,Z1969,Z1969⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6893,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z473,Z4192,Z473,Z473⟩,⟨Z1224,Z4976,Z1224,Z1224⟩,⟨Z2166,Z5721,Z2166,Z2166⟩,⟨(R u126 Z3207 126),(R Z7032 u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4463,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u28 (R Z1415 u12 12) 28),(R Z5159 u114 114),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6154,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3531,Z7284,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3831,(R Z7601 u95 95),(R u7 (R u1 Z100 1) 7)⟩,⟨Z970,(R (R Z4788 u12 12) u76 76),Z970,Z970⟩,⟨(R Z1813 u100 100),Z5349,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u115 Z2663 115),Z6817,(R u115 Z2663 115),(R u115 Z2663 115)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4026 u12 12) u76 76) u114 114),(R Z7810 u52 52),(R u71 Z330 71)⟩,⟨Z1109,Z4905,Z1109,Z1109⟩,⟨(R u7 Z1996 7),Z5512,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2939 57),Z6920,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z518 u12 12),Z4244,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1268 121),Z5017,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2217,(R Z5776 u114 114),Z2217,Z2217⟩,⟨Z3341,Z7079,Z3341,Z3341⟩⟩,⟨⟨Z774,Z4576,Z774,Z774⟩,⟨(R u62 Z1504 62),Z5204,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u109 Z2429 109),Z6430,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3594,Z7337,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3663,Z7464,(R u1 Z12 1)⟩,⟨(R u1 Z823 1),Z4723,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u28 Z1612 28),Z5237,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2485,Z6713,Z2485,Z2485⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3878,(R Z7659 u95 95),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1015,(R (R Z4816 u12 12) u76 76),Z1015,Z1015⟩,⟨Z1900,Z5400,Z1900,Z1900⟩,⟨(R Z2769 u125 125),Z6856,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z366 71),Z4079,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1149 7),Z4933,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u36 Z2049 36),Z5584,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6965,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4291 u114 114),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5077,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2245,Z5869,Z2245,Z2245⟩,⟨Z3427,Z7167,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3722,Z7507,(R u65 Z28 65)⟩,⟨Z883,(R (R Z4751 u12 12) u76 76),Z883,Z883⟩,⟨(R u65 Z1694 65),Z5294,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u115 Z2544 115) 121),Z6753,(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩⟩,⟨⟨Z293,(R (R Z3978 u12 12) u76 76),Z7709,Z293⟩,⟨Z1054,(R (R Z4850 u12 12) u76 76),Z1054,Z1054⟩,⟨(R (R Z1949 u46 46) u54 54),Z5434,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u115 Z2852 115),Z6878,(R u115 Z2852 115),(R u115 Z2852 115)⟩⟩,⟨⟨(R u65 Z427 65),Z4128,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1207,Z4956,Z1207,Z1207⟩,⟨(R u121 Z2123 121),Z5621,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 (R u115 Z3059 115) 121),(R Z7005 u95 95),(R u121 (R u115 Z3059 115) 121),(R u121 (R u115 Z3059 115) 121)⟩⟩,⟨⟨Z683,(R Z4348 u114 114),Z683,Z683⟩,⟨(R (R Z1392 u92 92) u95 95),Z5116,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6090,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3498,(R Z7257 u95 95),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3805,(R Z7544 u52 52),(R u65 Z63 65)⟩,⟨(R Z940 u51 51),(R (R Z4771 u12 12) u76 76),(R Z940 u51 51),(R Z940 u51 51)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5330,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u115 Z2648 115),Z6803,(R u115 Z2648 115),(R u115 Z2648 115)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4006 u12 12) u76 76),(R Z7787 u95 95),(R u7 Z317 7)⟩,⟨Z1087,(R (R Z4874 u12 12) u76 76),Z1087,Z1087⟩,⟨Z1974,Z5479,Z1974,Z1974⟩,⟨Z2910,Z6897,Z2910,Z2910⟩⟩,⟨⟨Z485,Z4211,Z485,Z485⟩,⟨Z1228,Z4982,Z1228,Z1228⟩,⟨Z2175,(R Z5739 u114 114),Z2175,Z2175⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7056,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),Z4539,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1447,Z5174,Z1447,Z1447⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z6198 u95 95),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3546,Z7294,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3837,Z7605,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z975 28),(R (R (R Z4793 u12 12) u76 76) u114 114),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u36 Z1823 36),(R Z5367 u114 114),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u115 Z2699 115),(R Z6827 u52 52),(R u115 Z2699 115),(R u115 Z2699 115)⟩⟩,⟨⟨Z334,(R (R Z4036 u12 12) u76 76),(R Z7825 u52 52),Z334⟩,⟨Z1121,Z4910,Z1121,Z1121⟩,⟨(R u71 Z2012 71),Z5518,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2947 57),Z6926,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z538,Z4255,Z538,Z538⟩,⟨(R u121 Z1276 121),(R Z5036 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2223,Z5786,Z2223,Z2223⟩,⟨Z3357,Z7101,Z3357,Z3357⟩⟩,⟨⟨Z787,(R Z4599 u114 114),Z787,Z787⟩,⟨(R u62 Z1513 62),Z5209,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u109 Z2438 109),(R Z6570 u95 95),(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3609,(R (R Z7368 u52 52) u95 95),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3671,Z7479,(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R (R Z4735 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u28 Z1623 28),Z5243,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2493,(R Z6722 u95 95),Z2493,Z2493⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3882,Z7673,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1020 u92 92),(R (R Z4822 u12 12) u76 76),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u109 Z1908 109),(R Z5406 u114 114),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u126 Z2806 126),(R Z6861 u52 52),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4084,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1167 71),Z4938,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2077 u100 100),(R Z5602 u114 114),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6976,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z654,Z4301,Z654,Z654⟩,⟨(R u28 Z1346 28),(R Z5082 u114 114),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u36 Z2253 36),(R Z6021 u52 52),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3445,Z7190,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,(R Z7513 u95 95),(R u65 Z32 65)⟩,⟨Z895,(R (R Z4755 u12 12) u76 76),Z895,Z895⟩,⟨(R u65 Z1701 65),(R Z5301 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2551 121),Z6759,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z297,(R (R Z3984 u12 12) u76 76),(R Z7769 u95 95),Z297⟩,⟨Z1070,(R (R Z4856 u12 12) u76 76),Z1070,Z1070⟩,⟨Z1954,Z5441,Z1954,Z1954⟩,⟨(R u115 Z2863 115),Z6884,(R u115 Z2863 115),(R u115 Z2863 115)⟩⟩,⟨⟨Z436,(R Z4167 u114 114),Z436,Z436⟩,⟨Z1213,Z4963,Z1213,Z1213⟩,⟨Z2136,Z5636,Z2136,Z2136⟩,⟨Z3105,Z7016,Z3105,Z3105⟩⟩,⟨⟨Z696,Z4383,Z696,Z696⟩,⟨(R u28 Z1398 28),Z5138,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u109 Z2330 109),Z6110,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3505,(R (R Z7263 u52 52) u95 95),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,Z7580,(R u65 Z67 65)⟩,⟨(R u115 Z947 115),(R (R Z4777 u12 12) u76 76),(R u115 Z947 115),(R u115 Z947 115)⟩,⟨(R Z1763 u114 114),Z5337,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u115 Z2655 115),Z6807,(R u115 Z2655 115),(R u115 Z2655 115)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4012 u12 12) u76 76),(R (R Z7792 u52 52) u95 95),(R u71 Z321 71)⟩,⟨(R Z1099 u54 54),(R (R Z4887 u12 12) u76 76),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u7 Z1981 7),Z5492,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2917,Z6901,Z2917,Z2917⟩⟩,⟨⟨(R Z489 u76 76),Z4216,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1232,Z4988,Z1232,Z1232⟩,⟨Z2185,Z5750,Z2185,Z2185⟩,⟨Z3318,Z7063,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z725 7),Z4562,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1470 u61 61),Z5193,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u126 Z2391 126),Z6318,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3566,Z7300,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3859,Z7613,(R Z162 u12 12)⟩,⟨Z982,(R (R Z4799 u12 12) u76 76),Z982,Z982⟩,⟨(R u36 Z1831 36),Z5375,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2719,Z6833,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4043 u12 12) u76 76),(R Z7844 u52 52),(R u7 Z338 7)⟩,⟨(R Z1127 u94 94),Z4917,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2019 71),(R Z5545 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2952 121),Z6938,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z544 u76 76),Z4262,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1282,(R Z5044 u114 114),Z1282,Z1282⟩,⟨Z2228,(R Z5803 u114 114),Z2228,Z2228⟩,⟨Z3378,Z7114,Z3378,Z3378⟩⟩,⟨⟨Z799,Z4660,Z799,Z799⟩,⟨(R u62 Z1519 62),(R Z5216 u114 114),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2459,(R (R Z6594 u52 52) u95 95),Z2459,Z2459⟩,⟨Z3617,Z7405,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3677,Z7490,(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R (R Z4740 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),Z5268,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R Z2503 u128 128),(R Z6729 u52 52),(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨Z270,Z3899,(R Z7698 u95 95),Z270⟩,⟨Z1032,(R (R Z4828 u12 12) u76 76),Z1032,Z1032⟩,⟨Z1920,Z5420,Z1920,Z1920⟩,⟨(R u126 Z2818 126),Z6866,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4106,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1193,Z4943,Z1193,Z1193⟩,⟨(R Z2082 u100 100),Z5608,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z3022 57),(R Z6980 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z669,Z4307,Z669,Z669⟩,⟨Z1358,Z5093,Z1358,Z1358⟩,⟨Z2269,Z6034,Z2269,Z2269⟩,⟨Z3454,Z7207,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3775,Z7517,(R u1 Z36 1)⟩,⟨Z907,(R (R Z4761 u12 12) u76 76),Z907,Z907⟩,⟨Z1712,Z5317,Z1712,Z1712⟩,⟨(R (R Z2586 u52 52) u54 54),Z6774,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z3990 u12 12) u76 76),(R Z7777 u95 95),(R u7 Z304 7)⟩,⟨Z1075,(R (R (R Z4862 u12 12) u76 76) u114 114),Z1075,Z1075⟩,⟨Z1961,Z5460,Z1961,Z1961⟩,⟨Z2888,Z6888,Z2888,Z2888⟩⟩,⟨⟨Z459,Z4178,Z459,Z459⟩,⟨Z1220,Z4969,Z1220,Z1220⟩,⟨(R Z2159 u46 46),Z5648,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3121 u92 92),(R Z7025 u52 52),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4446 u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u28 Z1405 28),(R Z5151 u114 114),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z6134 u95 95),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3521,Z7267,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3827,(R Z7586 u52 52),(R u65 Z71 65)⟩,⟨(R u115 Z956 115),(R (R Z4782 u12 12) u76 76),(R u115 Z956 115),(R u115 Z956 115)⟩,⟨Z1802,Z5343,Z1802,Z1802⟩,⟨(R u115 Z2659 115),Z6812,(R u115 Z2659 115),(R u115 Z2659 115)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4021 u12 12) u76 76),Z7799,(R u71 Z326 71)⟩,⟨Z1103,(R (R Z4898 u12 12) u76 76),Z1103,Z1103⟩,⟨(R u7 Z1990 7),Z5504,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2926 u128 128),Z6909,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z493,(R Z4231 u114 114),Z493,Z493⟩,⟨(R u57 Z1239 57),Z5009,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,(R Z5768 u114 114),Z2189,Z2189⟩,⟨Z3326,Z7074,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z742 71),(R Z4567 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z5198,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R u63 Z2407 63),(R Z6342 u52 52),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3585,Z7326,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3863,(R Z7625 u52 52),(R Z190 u100 100)⟩,⟨Z999,(R (R Z4804 u12 12) u76 76),Z999,Z999⟩,⟨(R (R u36 Z1842 36) u52 52),Z5380,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6838,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z342 7),Z4056,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),Z4922,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2030,(R Z5566 u114 114),Z2030,Z2030⟩,⟨(R u121 Z2957 121),Z6947,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z625 u45 45),Z4272,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u28 Z1300 28),Z5059,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2237,(R Z5840 u114 114),Z2237,Z2237⟩,⟨Z3386,Z7147,Z3386,Z3386⟩⟩,⟨⟨(R Z806 u76 76),(R Z4684 u114 114),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u63 Z1560 63),Z5225,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6674,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3645,Z7428,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3654,(R Z7457 u95 95),(R u1 Z5 1)⟩,⟨Z811,Z4714,Z811,Z811⟩,⟨(R u28 Z1607 28),Z5232,(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨Z2481,(R Z6694 u52 52),Z2481,Z2481⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3875,(R Z7641 u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1008,(R (R Z4811 u12 12) u76 76),Z1008,Z1008⟩,⟨(R Z1897 u45 45),Z5388,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2761,(R Z6853 u95 95),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z363 71),Z4067,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1145 7),Z4928,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u36 Z2042 36),(R Z5575 u114 114),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2965,Z6954,Z2965,Z2965⟩⟩,⟨⟨(R u109 Z635 109),Z4288,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5071,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2242,(R Z5857 u114 114),Z2242,Z2242⟩,⟨Z3422,Z7158,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3713,(R Z7499 u52 52),(R u65 Z25 65)⟩,⟨Z877,(R (R Z4747 u12 12) u76 76),Z877,Z877⟩,⟨(R u1 Z1672 1),Z5275,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2512 57),Z6745,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z289,(R (R Z3974 u12 12) u76 76),Z7705,Z289⟩,⟨Z1050,(R (R Z4835 u12 12) u76 76),Z1050,Z1050⟩,⟨Z1937,Z5429,Z1937,Z1937⟩,⟨(R u63 Z2834 63),Z6875,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u65 Z421 65),Z4116,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1204,Z4950,Z1204,Z1204⟩,⟨(R u121 Z2117 121),Z5615,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3047 121),(R Z7001 u95 95),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z678 u46 46),Z4342,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R Z1389 u92 92) u95 95),Z5108,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6057,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3471,Z7227,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3783,(R Z7535 u95 95),(R u1 Z41 1)⟩,⟨(R Z916 u114 114),(R (R Z4768 u12 12) u76 76),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1729,Z5325,Z1729,Z1729⟩,⟨(R u115 Z2645 115),Z6799,(R u115 Z2645 115),(R u115 Z2645 115)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z3998 u12 12) u76 76),(R Z7782 u95 95),(R u7 Z314 7)⟩,⟨Z1081,(R (R (R Z4870 u12 12) u76 76) u114 114),Z1081,Z1081⟩,⟨Z1971,Z5470,Z1971,Z1971⟩,⟨Z2905,Z6894,Z2905,Z2905⟩⟩,⟨⟨Z476,Z4199,Z476,Z476⟩,⟨Z1225,Z4977,Z1225,Z1225⟩,⟨Z2167,(R Z5732 u114 114),Z2167,Z2167⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7037,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),Z4516,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u28 Z1416 28),Z5162,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6158,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3533,(R Z7285 u52 52),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3832,(R Z7602 u95 95),(R u7 (R u1 Z101 1) 7)⟩,⟨Z971,(R (R Z4789 u12 12) u76 76),Z971,Z971⟩,⟨(R u36 Z1819 36),Z5350,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u115 Z2664 115),Z6821,(R u115 Z2664 115),(R u115 Z2664 115)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4027 u12 12) u76 76) u114 114),Z7812,(R u71 Z331 71)⟩,⟨Z1114,Z4906,Z1114,Z1114⟩,⟨(R u7 Z1997 7),Z5514,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2940 57),(R Z6923 u95 95),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z519,Z4247,Z519,Z519⟩,⟨(R u121 Z1270 121),Z5019,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2219,(R Z5777 u114 114),Z2219,Z2219⟩,⟨Z3351,Z7083,Z3351,Z3351⟩⟩,⟨⟨(R Z779 u12 12),Z4582,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u62 Z1507 62),Z5205,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u109 Z2431 109),Z6434,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3595,Z7338,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3665,Z7465,(R u1 Z13 1)⟩,⟨(R u65 Z840 65),Z4724,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1614,Z5238,Z1614,Z1614⟩,⟨Z2487,Z6717,Z2487,Z2487⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3879,Z7661,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1017 u92 92),(R (R Z4817 u12 12) u76 76),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u109 Z1902 109),Z5401,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R Z2770 u125 125),Z6857,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z367 71),Z4080,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1158 71),Z4934,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2070,Z5598,Z2070,Z2070⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6969 u52 52),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z646,(R Z4292 u114 114),Z646,Z646⟩,⟨Z1341,Z5078,Z1341,Z1341⟩,⟨(R u36 Z2247 36),Z5958,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3428,Z7173,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,Z7508,(R u65 Z29 65)⟩,⟨Z884,(R (R Z4752 u12 12) u76 76),Z884,Z884⟩,⟨(R u65 Z1695 65),Z5295,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 (R u115 Z2547 115) 121),(R Z6755 u95 95),(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩⟩,⟨⟨Z294,(R (R Z3979 u12 12) u76 76),Z7711,Z294⟩,⟨Z1056,(R (R Z4852 u12 12) u76 76),Z1056,Z1056⟩,⟨(R (R Z1950 u46 46) u54 54),Z5436,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2855,(R Z6879 u52 52),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z428 65),Z4130,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1209,Z4959,Z1209,Z1209⟩,⟨(R u121 Z2125 121),Z5623,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3060 121),(R (R Z7007 u52 52) u95 95),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z685,Z4358,Z685,Z685⟩,⟨(R Z1393 u95 95),Z5117,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6093 u52 52),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3500,(R Z7258 u95 95),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3806,(R Z7562 u52 52),(R u65 Z64 65)⟩,⟨(R Z942 u51 51),(R (R Z4773 u12 12) u76 76),(R Z942 u51 51),(R Z942 u51 51)⟩,⟨(R Z1760 u100 100),Z5333,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u115 Z2649 115),(R Z6804 u52 52),(R u115 Z2649 115),(R u115 Z2649 115)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4007 u12 12) u76 76),(R Z7788 u95 95),(R u71 Z318 71)⟩,⟨Z1088,(R (R (R Z4883 u12 12) u76 76) u114 114),Z1088,Z1088⟩,⟨Z1975,(R Z5488 u114 114),Z1975,Z1975⟩,⟨Z2911,Z6898,Z2911,Z2911⟩⟩,⟨⟨Z486,Z4212,Z486,Z486⟩,⟨Z1229,Z4984,Z1229,Z1229⟩,⟨Z2177,(R Z5740 u114 114),Z2177,Z2177⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7059 u95 95),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),Z4540,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1449,Z5175,Z1449,Z1449⟩,⟨(R u126 Z2386 126),Z6214,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3547,Z7295,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3840,Z7607,(R u71 (R u65 Z127 65) 71)⟩,⟨Z976,(R (R Z4795 u12 12) u76 76),Z976,Z976⟩,⟨(R u36 Z1825 36),Z5369,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u115 Z2701 115),(R Z6830 u95 95),(R u115 Z2701 115),(R u115 Z2701 115)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4038 u12 12) u76 76),(R Z7828 u52 52),(R u7 Z335 7)⟩,⟨(R Z1123 u94 94),Z4911,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2013 71),Z5519,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6927,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R Z540 u76 76),Z4259,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u121 Z1277 121),Z5038,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2224,(R Z5796 u114 114),Z2224,Z2224⟩,⟨Z3372,Z7103,Z3372,Z3372⟩⟩,⟨⟨Z788,(R Z4651 u114 114),Z788,Z788⟩,⟨(R u62 Z1515 62),Z5211,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u109 Z2440 109),(R Z6581 u95 95),(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3611,(R Z7375 u52 52),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3672,Z7483,(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R (R Z4736 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1630 u64 64),Z5245,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2495,Z6723,Z2495,Z2495⟩⟩,⟨⟨Z247,Z3883,Z7675,Z247⟩,⟨(R Z1021 u92 92),(R (R Z4823 u12 12) u76 76),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1909,Z5413,Z1909,Z1909⟩,⟨(R u126 Z2807 126),Z6862,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z386,Z4094,Z386,Z386⟩,⟨(R u71 Z1171 71),Z4939,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2078 u100 100),Z5604,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3018,Z6977,Z3018,Z3018⟩⟩,⟨⟨Z657,Z4302,Z657,Z657⟩,⟨(R u28 Z1347 28),Z5085,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2254,(R Z6022 u52 52),Z2254,Z2254⟩,⟨Z3446,Z7191,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3761,Z7514,(R u65 Z33 65)⟩,⟨Z901,(R (R Z4757 u12 12) u76 76),Z901,Z901⟩,⟨(R u65 Z1703 65),Z5308,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2581 u52 52) u54 54),Z6761,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩⟩,⟨⟨Z298,(R (R Z3986 u12 12) u76 76),(R Z7771 u95 95),Z298⟩,⟨Z1072,(R (R Z4857 u12 12) u76 76),Z1072,Z1072⟩,⟨Z1956,Z5454,Z1956,Z1956⟩,⟨(R u115 Z2864 115),Z6885,(R u115 Z2864 115),(R u115 Z2864 115)⟩⟩,⟨⟨Z440,(R Z4168 u114 114),Z440,Z440⟩,⟨Z1215,Z4964,Z1215,Z1215⟩,⟨Z2145,(R Z5639 u114 114),Z2145,Z2145⟩,⟨(R Z3118 u128 128),Z7017,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4399 u114 114),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u28 Z1399 28),Z5141,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u109 Z2334 109),Z6114,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3506,(R Z7264 u95 95),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3824,Z7581,(R u65 Z68 65)⟩,⟨Z948,(R (R (R Z4778 u12 12) u76 76) u114 114),Z948,Z948⟩,⟨(R (R Z1764 u100 100) u114 114),Z5338,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u115 Z2656 115),(R Z6809 u95 95),(R u115 Z2656 115),(R u115 Z2656 115)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4014 u12 12) u76 76),(R Z7793 u95 95),(R u71 Z322 71)⟩,⟨(R Z1100 u54 54),(R (R (R Z4890 u12 12) u76 76) u114 114),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u7 Z1984 7),(R Z5495 u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2920,Z6903,Z2920,Z2920⟩⟩,⟨⟨(R Z490 u76 76),Z4219,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1233,Z4989,Z1233,Z1233⟩,⟨Z2186,Z5754,Z2186,Z2186⟩,⟨Z3319,Z7065,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z733 71),Z4563,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1471 u61 61),Z5194,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u126 Z2393 126),Z6330,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3568,Z7302,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z179,Z3860,(R Z7621 u52 52),Z179⟩,⟨(R u28 Z984 28),(R (R Z4800 u12 12) u76 76),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u36 Z1833 36),(R Z5376 u114 114),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2735,Z6834,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4044 u12 12) u76 76),Z7845,(R u7 Z339 7)⟩,⟨(R Z1128 u94 94),Z4918,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2021 71),Z5547,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2953 121),Z6939,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z545,Z4263,Z545,Z545⟩,⟨Z1288,(R Z5045 u114 114),Z1288,Z1288⟩,⟨Z2230,(R Z5805 u114 114),Z2230,Z2230⟩,⟨Z3382,Z7124,Z3382,Z3382⟩⟩,⟨⟨Z800,Z4667,Z800,Z800⟩,⟨(R u62 Z1520 62),Z5218,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2461,Z6610,Z2461,Z2461⟩,⟨Z3620,(R Z7409 u52 52),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3679,Z7493,(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R (R Z4741 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z5270,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R Z2504 u128 128),Z6734,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨Z284,Z3911,(R Z7700 u95 95),Z284⟩,⟨Z1038,(R (R Z4829 u12 12) u76 76),Z1038,Z1038⟩,⟨Z1924,Z5421,Z1924,Z1924⟩,⟨(R Z2821 u114 114),(R Z6867 u52 52),(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R u1 Z398 1),Z4107,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1195,Z4945,Z1195,Z1195⟩,⟨Z2083,Z5610,Z2083,Z2083⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6983 u95 95),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z674 u46 46),Z4319,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1367,Z5095,Z1367,Z1367⟩,⟨Z2271,Z6038,Z2271,Z2271⟩,⟨Z3455,(R Z7213 u52 52),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3776,Z7518,(R u1 Z37 1)⟩,⟨(R Z912 u114 114),(R (R (R Z4762 u12 12) u76 76) u114 114),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u36 Z1715 36),Z5318,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R u115 Z2640 115),(R Z6791 u52 52),(R u115 Z2640 115),(R u115 Z2640 115)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z3991 u12 12) u76 76),(R Z7778 u95 95),(R u7 Z305 7)⟩,⟨Z1076,(R (R Z4864 u12 12) u76 76),Z1076,Z1076⟩,⟨Z1962,Z5464,Z1962,Z1962⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6889,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z461 u12 12),Z4183,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1221,Z4972,Z1221,Z1221⟩,⟨Z2160,(R Z5711 u114 114),Z2160,Z2160⟩,⟨(R (R Z3123 u92 92) u128 128),Z7026,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R Z704 u94 94),(R Z4447 u114 114),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u28 Z1407 28),Z5153,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R u109 Z2344 109) u125 125),Z6138,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3524,(R Z7270 u52 52),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z88,Z3828,(R Z7597 u95 95),Z88⟩,⟨(R u115 Z958 115),(R (R Z4784 u12 12) u76 76),(R u115 Z958 115),(R u115 Z958 115)⟩,⟨(R u115 Z1803 115),Z5345,(R u115 Z1803 115),(R u115 Z1803 115)⟩,⟨(R u115 Z2660 115),Z6813,(R u115 Z2660 115),(R u115 Z2660 115)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4022 u12 12) u76 76),(R Z7801 u52 52),(R u71 Z327 71)⟩,⟨Z1105,(R (R Z4899 u12 12) u76 76),Z1105,Z1105⟩,⟨(R u7 Z1992 7),Z5506,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2928 u128 128),Z6911,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4232 u114 114),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u57 Z1242 57),Z5010,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,Z5770,Z2198,Z2198⟩,⟨Z3331,Z7075,Z3331,Z3331⟩⟩,⟨⟨(R u71 Z746 71),(R Z4568 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z5199,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R u63 Z2409 63),Z6346,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3589,(R Z7330 u52 52),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3866,Z7627,(R (R Z191 u76 76) u100 100)⟩,⟨Z1000,(R (R Z4806 u12 12) u76 76),Z1000,Z1000⟩,⟨(R (R u36 Z1844 36) u52 52),Z5383,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6848 u95 95),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z343 7),Z4058,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1137 7),Z4923,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u36 Z2035 36),Z5568,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u121 Z2961 121),(R Z6950 u95 95),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z628,Z4274,Z628,Z628⟩,⟨(R u28 Z1302 28),Z5060,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2238,(R Z5841 u114 114),Z2238,Z2238⟩,⟨Z3388,Z7148,Z3388,Z3388⟩⟩,⟨⟨(R Z807 u76 76),(R Z4686 u114 114),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1565,Z5226,Z1565,Z1565⟩,⟨(R (R Z2477 u46 46) u64 64),Z6678,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3647,Z7437,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3656,(R (R Z7459 u52 52) u95 95),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),Z4715,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1608,Z5233,Z1608,Z1608⟩,⟨Z2482,(R Z6702 u52 52),Z2482,Z2482⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3876,(R Z7656 u95 95),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1009,(R (R Z4813 u12 12) u76 76),Z1009,Z1009⟩,⟨Z1898,(R Z5397 u114 114),Z1898,Z1898⟩,⟨(R Z2766 u125 125),(R (R Z6854 u52 52) u95 95),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z4070,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1146 7),Z4930,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2044,Z5581,Z2044,Z2044⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6955,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u109 Z638 109),(R Z4289 u114 114),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5074,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2243,(R Z5858 u114 114),Z2243,Z2243⟩,⟨Z3424,Z7164,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3716,Z7500,(R u65 Z26 65)⟩,⟨Z879,(R (R Z4748 u12 12) u76 76),Z879,Z879⟩,⟨(R u65 Z1689 65),Z5281,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2515 57),Z6750,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z291,(R (R Z3975 u12 12) u76 76),Z7706,Z291⟩,⟨Z1051,(R (R Z4836 u12 12) u76 76),Z1051,Z1051⟩,⟨(R (R Z1945 u46 46) u54 54),Z5432,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u63 Z2839 63),(R Z6876 u52 52),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u65 Z422 65),Z4123,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1205,Z4952,Z1205,Z1205⟩,⟨(R u121 Z2119 121),Z5618,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3048 121),(R Z7003 u95 95),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z679,(R Z4346 u114 114),Z679,Z679⟩,⟨(R (R Z1390 u92 92) u95 95),Z5111,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R Z2291 u76 76),(R Z6066 u95 95),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3472,(R Z7239 u95 95),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3801,Z7539,(R u1 Z42 1)⟩,⟨Z917,(R (R Z4769 u12 12) u76 76),Z917,Z917⟩,⟨Z1743,Z5327,Z1743,Z1743⟩,⟨(R u115 Z2646 115),Z6800,(R u115 Z2646 115),(R u115 Z2646 115)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z3999 u12 12) u76 76),(R Z7783 u95 95),(R u7 Z315 7)⟩,⟨Z1082,(R (R Z4872 u12 12) u76 76),Z1082,Z1082⟩,⟨Z1972,Z5471,Z1972,Z1972⟩,⟨Z2907,Z6895,Z2907,Z2907⟩⟩,⟨⟨Z483,Z4200,Z483,Z483⟩,⟨Z1226,Z4980,Z1226,Z1226⟩,⟨Z2169,Z5734,Z2169,Z2169⟩,⟨(R u63 Z3228 63),Z7050,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u7 Z714 7),Z4528,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u28 (R Z1419 u12 12) 28),Z5163,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z6162 u52 52),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3534,Z7287,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3833,(R (R Z7603 u52 52) u95 95),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z972 28),(R (R Z4790 u12 12) u76 76),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u36 Z1820 36),Z5363,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u115 Z2665 115),Z6823,(R u115 Z2665 115),(R u115 Z2665 115)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4028 u12 12) u76 76) u114 114),(R Z7813 u52 52),(R u71 Z332 71)⟩,⟨Z1115,Z4907,Z1115,Z1115⟩,⟨(R u71 Z2007 71),(R Z5515 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2945 57),Z6924,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z531,Z4248,Z531,Z531⟩,⟨(R u121 Z1271 121),(R Z5023 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2220,Z5783,Z2220,Z2220⟩,⟨Z3353,Z7084,Z3353,Z3353⟩⟩,⟨⟨(R Z780 u12 12),Z4583,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u62 Z1509 62),Z5206,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2432,Z6514,Z2432,Z2432⟩,⟨Z3596,(R Z7366 u95 95),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3668,(R Z7466 u52 52),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R (R Z4733 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u28 Z1617 28),Z5240,(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2489,Z6718,Z2489,Z2489⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3880,Z7662,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1018 u92 92),(R (R Z4819 u12 12) u76 76),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1903,(R Z5404 u114 114),Z1903,Z1903⟩,⟨(R Z2771 u125 125),Z6858,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z368 71),Z4082,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),Z4935,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2071,Z5599,Z2071,Z2071⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6974,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z652,Z4298,Z652,Z652⟩,⟨(R u28 Z1342 28),Z5079,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2248,Z6010,Z2248,Z2248⟩,⟨Z3430,(R Z7179 u95 95),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3758,Z7509,(R u65 Z30 65)⟩,⟨Z891,(R (R Z4753 u12 12) u76 76),Z891,Z891⟩,⟨(R u65 Z1698 65),(R Z5299 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u115 Z2548 115) 121),Z6756,(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩⟩,⟨⟨Z295,(R (R Z3980 u12 12) u76 76),Z7713,Z295⟩,⟨Z1058,(R (R (R Z4853 u12 12) u76 76) u114 114),Z1058,Z1058⟩,⟨Z1951,(R Z5437 u114 114),Z1951,Z1951⟩,⟨(R u115 Z2857 115),(R Z6881 u52 52),(R u115 Z2857 115),(R u115 Z2857 115)⟩⟩,⟨⟨(R u65 Z430 65),Z4131,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1210,(R Z4960 u114 114),Z1210,Z1210⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5632 u114 114),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3071,Z7011,Z3071,Z3071⟩⟩,⟨⟨Z689,Z4363,Z689,Z689⟩,⟨(R u28 Z1395 28),Z5118,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u109 Z2323 109),(R Z6094 u52 52),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3501,(R Z7261 u95 95),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3808,(R Z7576 u52 52),(R u65 Z65 65)⟩,⟨(R Z943 u51 51),(R (R Z4774 u12 12) u76 76),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5334 u114 114),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u115 Z2651 115),Z6805,(R u115 Z2651 115),(R u115 Z2651 115)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4010 u12 12) u76 76),(R (R Z7789 u52 52) u95 95),(R u71 Z319 71)⟩,⟨Z1093,(R (R Z4885 u12 12) u76 76),Z1093,Z1093⟩,⟨Z1976,Z5490,Z1976,Z1976⟩,⟨Z2914,(R Z6899 u52 52),Z2914,Z2914⟩⟩,⟨⟨(R Z487 u76 76),Z4214,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1230,(R Z4985 u114 114),Z1230,Z1230⟩,⟨Z2180,(R Z5741 u114 114),Z2180,Z2180⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7060,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),Z4547,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1461,(R Z5180 u114 114),Z1461,Z1461⟩,⟨(R u126 Z2388 126),Z6218,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3550,(R Z7298 u95 95),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z141,Z3854,Z7608,Z141⟩,⟨(R u28 Z978 28),(R (R Z4796 u12 12) u76 76),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u36 Z1827 36),Z5370,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2710,Z6831,Z2710,Z2710⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4041 u12 12) u76 76),(R Z7830 u52 52),(R u7 Z336 7)⟩,⟨(R Z1124 u94 94),Z4914,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2016 71),Z5539,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2949 121),Z6934,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z541 u76 76),Z4260,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u121 Z1279 121),Z5040,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2225,Z5798,Z2225,Z2225⟩,⟨Z3373,(R Z7105 u52 52),Z3373,Z3373⟩⟩,⟨⟨Z794,(R Z4652 u114 114),Z794,Z794⟩,⟨(R u62 Z1516 62),Z5212,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2452 u127 127),(R Z6582 u95 95),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3613,(R Z7393 u52 52),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3674,(R Z7484 u52 52),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R (R Z4737 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1653 u92 92) u94 94) u95 95),Z5258,(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R (R Z1653 u92 92) u94 94) u95 95)⟩,⟨Z2498,Z6725,Z2498,Z2498⟩⟩,⟨⟨Z267,Z3884,Z7678,Z267⟩,⟨(R Z1022 u92 92),(R (R Z4824 u12 12) u76 76),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u109 Z1911 109),Z5415,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R u126 Z2812 126),Z6864,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z387,Z4096,Z387,Z387⟩,⟨(R u71 Z1174 71),Z4941,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2079 u100 100),Z5605,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6978,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z660,Z4303,Z660,Z660⟩,⟨(R u28 Z1349 28),Z5091,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u36 Z2256 36),Z6029,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3447,Z7203,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,Z7515,(R u65 Z34 65)⟩,⟨Z902,(R (R Z4758 u12 12) u76 76),Z902,Z902⟩,⟨(R u65 Z1704 65),Z5310,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z6762 u52 52),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z3988 u12 12) u76 76),(R Z7772 u95 95),(R u7 Z302 7)⟩,⟨Z1073,(R (R Z4859 u12 12) u76 76),Z1073,Z1073⟩,⟨Z1957,Z5455,Z1957,Z1957⟩,⟨(R Z2875 u127 127),Z6886,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z446,Z4174,Z446,Z446⟩,⟨Z1217,Z4966,Z1217,Z1217⟩,⟨Z2151,(R Z5640 u114 114),Z2151,Z2151⟩,⟨(R (R Z3119 u92 92) u128 128),Z7022,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R Z701 u94 94),Z4407,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u28 Z1401 28),(R Z5142 u114 114),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u109 Z2336 109),Z6118,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3517,Z7265,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3825,Z7582,(R u65 Z69 65)⟩,⟨(R u115 Z950 115),(R (R Z4780 u12 12) u76 76),(R u115 Z950 115),(R u115 Z950 115)⟩,⟨Z1765,Z5341,Z1765,Z1765⟩,⟨(R u115 Z2657 115),Z6810,(R u115 Z2657 115),(R u115 Z2657 115)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4015 u12 12) u76 76),(R (R Z7796 u52 52) u95 95),(R u71 Z324 71)⟩,⟨(R Z1101 u54 54),(R (R (R Z4891 u12 12) u76 76) u114 114),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u7 Z1986 7),(R Z5496 u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2923,Z6905,Z2923,Z2923⟩⟩,⟨⟨Z491,Z4227,Z491,Z491⟩,⟨Z1234,(R Z5006 u114 114),Z1234,Z1234⟩,⟨Z2187,(R Z5755 u114 114),Z2187,Z2187⟩,⟨Z3321,Z7070,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z736 71),Z4564,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1472 u61 61),Z5195,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u126 Z2394 126),Z6334,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3570,Z7308,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3861,Z7623,(R Z188 u76 76)⟩,⟨(R u28 Z987 28),(R (R Z4802 u12 12) u76 76),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u36 Z1836 36),Z5378,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6836,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),Z4053,(R Z7849 u52 52),(R u7 Z340 7)⟩,⟨Z1129,Z4919,Z1129,Z1129⟩,⟨(R u71 Z2022 71),Z5548,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2955 121),Z6940,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z599,Z4269,Z599,Z599⟩,⟨Z1293,Z5052,Z1293,Z1293⟩,⟨Z2233,Z5812,Z2233,Z2233⟩,⟨Z3384,Z7145,Z3384,Z3384⟩⟩,⟨⟨Z804,(R Z4679 u114 114),Z804,Z804⟩,⟨Z1554,Z5220,Z1554,Z1554⟩,⟨Z2463,Z6618,Z2463,Z2463⟩,⟨Z3642,Z7417,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,Z7495,(R u65 Z22 65)⟩,⟨Z864,(R (R Z4742 u12 12) u76 76),Z864,Z864⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5271 u114 114),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R Z2505 u128 128),Z6740,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z285,Z3947,(R Z7701 u95 95),Z285⟩,⟨Z1044,(R (R Z4831 u12 12) u76 76),Z1044,Z1044⟩,⟨Z1925,Z5422,Z1925,Z1925⟩,⟨Z2825,Z6869,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z401 1),Z4111,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1197,(R Z4946 u114 114),Z1197,Z1197⟩,⟨(R u57 Z2086 57),(R Z5611 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6986,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z675 u46 46),Z4328,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1381,Z5098,Z1381,Z1381⟩,⟨Z2274,Z6042,Z2274,Z2274⟩,⟨Z3456,Z7216,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3778,Z7519,(R u1 Z38 1)⟩,⟨(R Z913 u114 114),(R (R Z4764 u12 12) u76 76),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u36 Z1723 36),Z5320,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u115 Z2642 115),Z6793,(R u115 Z2642 115),(R u115 Z2642 115)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z3992 u12 12) u76 76),(R Z7779 u95 95),(R u7 Z306 7)⟩,⟨Z1077,(R (R Z4865 u12 12) u76 76),Z1077,Z1077⟩,⟨Z1963,Z5466,Z1963,Z1963⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6890,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z464 u12 12),Z4189,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1222,(R Z4973 u114 114),Z1222,Z1222⟩,⟨(R Z2161 u46 46),Z5713,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R Z7029 u52 52),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z705,Z4454,Z705,Z705⟩,⟨(R u28 Z1409 28),Z5154,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R u109 Z2345 109) u125 125),Z6142,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3527,Z7273,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3829,(R Z7598 u95 95),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u115 Z961 115),(R (R Z4785 u12 12) u76 76),(R u115 Z961 115),(R u115 Z961 115)⟩,⟨(R u115 Z1805 115),(R Z5346 u114 114),(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨(R u115 Z2661 115),Z6814,(R u115 Z2661 115),(R u115 Z2661 115)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4023 u12 12) u76 76),Z7808,(R u71 Z328 71)⟩,⟨Z1106,(R (R Z4901 u12 12) u76 76),Z1106,Z1106⟩,⟨(R u7 Z1993 7),Z5510,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2929 u128 128),Z6912,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R Z515 u12 12),Z4239,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u57 Z1248 57),Z5014,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,Z5772,Z2207,Z2207⟩,⟨Z3335,Z7077,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z749 71),Z4574,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z5201,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R u63 Z2411 63),Z6357,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3591,Z7335,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3868,(R Z7628 u52 52),(R (R Z192 u76 76) u100 100)⟩,⟨Z1002,(R (R (R Z4807 u12 12) u76 76) u114 114),Z1002,Z1002⟩,⟨Z1871,(R Z5384 u114 114),Z1871,Z1871⟩,⟨Z2748,(R Z6849 u95 95),Z2748,Z2748⟩⟩,⟨⟨(R u7 Z344 7),Z4059,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1139 7),Z4924,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u36 Z2036 36),Z5569,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u121 Z2962 121),Z6951,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u109 Z629 109),Z4278,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1305,Z5063,Z1305,Z1305⟩,⟨Z2239,Z5847,Z2239,Z2239⟩,⟨Z3390,(R Z7150 u52 52),Z3390,Z3390⟩⟩,⟨⟨Z808,(R Z4687 u114 114),Z808,Z808⟩,⟨(R u63 Z1566 63),Z5228,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6682 u52 52),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3649,Z7440,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3658,Z7463,(R u1 Z7 1)⟩,⟨(R u1 Z817 1),Z4716,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u28 Z1611 28),Z5236,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2484,(R Z6710 u52 52),Z2484,Z2484⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3877,(R (R Z7658 u52 52) u95 95),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1012,(R (R Z4815 u12 12) u76 76),Z1012,Z1012⟩,⟨(R u109 Z1899 109),Z5399,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R Z2767 u125 125),(R Z6855 u95 95),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z365 71),Z4077,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1148 7),(R Z4931 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u36 Z2047 36),Z5582,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6957 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u109 Z641 109),(R Z4290 u114 114),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R Z1339 u94 94),Z5075,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u36 Z2244 36),(R Z5860 u114 114),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3425,(R Z7165 u52 52),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3718,Z7506,(R u65 Z27 65)⟩,⟨Z882,(R (R Z4749 u12 12) u76 76),Z882,Z882⟩,⟨(R u65 Z1692 65),(R Z5292 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2516 57),Z6751,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z292,(R (R Z3976 u12 12) u76 76),Z7707,Z292⟩,⟨Z1053,(R (R Z4849 u12 12) u76 76),Z1053,Z1053⟩,⟨(R (R Z1948 u46 46) u54 54),Z5433,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2848 u51 51),Z6877,(R Z2848 u51 51),(R Z2848 u51 51)⟩⟩,⟨⟨(R u65 Z424 65),Z4127,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1206,Z4953,Z1206,Z1206⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5619 u114 114),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 (R u115 Z3058 115) 121),(R Z7004 u95 95),(R u121 (R u115 Z3058 115) 121),(R u121 (R u115 Z3058 115) 121)⟩⟩,⟨⟨Z680,(R Z4347 u114 114),Z680,Z680⟩,⟨(R Z1391 u92 92),Z5112,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6082,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3473,Z7240,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3803,Z7541,(R u65 Z62 65)⟩,⟨Z938,(R (R Z4770 u12 12) u76 76),Z938,Z938⟩,⟨Z1756,Z5329,Z1756,Z1756⟩,⟨(R u115 Z2647 115),Z6801,(R u115 Z2647 115),(R u115 Z2647 115)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4000 u12 12) u76 76),(R (R Z7785 u52 52) u95 95),(R u7 Z316 7)⟩,⟨Z1084,(R (R Z4873 u12 12) u76 76),Z1084,Z1084⟩,⟨Z1973,Z5474,Z1973,Z1973⟩,⟨Z2908,Z6896,Z2908,Z2908⟩⟩,⟨⟨Z484,Z4203,Z484,Z484⟩,⟨Z1227,Z4981,Z1227,Z1227⟩,⟨Z2171,Z5736,Z2171,Z2171⟩,⟨(R u63 Z3231 63),Z7055,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4531 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u28 (R Z1420 u12 12) 28),(R Z5172 u114 114),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6166,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3545,(R Z7288 u52 52),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3835,(R Z7604 u95 95),(R u71 (R u65 Z125 65) 71)⟩,⟨Z973,(R (R Z4792 u12 12) u76 76),Z973,Z973⟩,⟨(R u36 Z1822 36),Z5366,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u115 Z2697 115),Z6824,(R u115 Z2697 115),(R u115 Z2697 115)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4035 u12 12) u76 76),Z7823,(R u71 Z333 71)⟩,⟨Z1118,Z4908,Z1118,Z1118⟩,⟨(R u71 Z2010 71),Z5517,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2946 57),Z6925,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z535,Z4254,Z535,Z535⟩,⟨(R u121 Z1274 121),Z5025,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2222,Z5784,Z2222,Z2222⟩,⟨Z3355,Z7089,Z3355,Z3355⟩⟩,⟨⟨(R Z783 u12 12),Z4584,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u62 Z1510 62),Z5208,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2434,(R Z6526 u52 52),Z2434,Z2434⟩,⟨Z3606,(R Z7367 u95 95),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3670,(R Z7472 u52 52),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R (R Z4734 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u28 Z1618 28),(R Z5241 u114 114),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨Z2491,Z6719,Z2491,Z2491⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3881,Z7668,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1019,(R (R (R Z4820 u12 12) u76 76) u114 114),Z1019,Z1019⟩,⟨(R u109 Z1905 109),(R Z5405 u114 114),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u126 Z2800 126),Z6859,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4083,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1165 71),Z4937,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2072,Z5601,Z2072,Z2072⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6975,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z653,Z4299,Z653,Z653⟩,⟨(R u28 Z1344 28),Z5081,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u36 Z2250 36),Z6014,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3443,Z7185,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R Z7510 u52 52),(R u65 Z31 65)⟩,⟨Z892,(R (R Z4754 u12 12) u76 76),Z892,Z892⟩,⟨(R u65 Z1700 65),(R Z5300 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2550 121),Z6757,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z296,(R (R Z3982 u12 12) u76 76),(R Z7728 u52 52),Z296⟩,⟨Z1067,(R (R Z4855 u12 12) u76 76),Z1067,Z1067⟩,⟨Z1953,Z5439,Z1953,Z1953⟩,⟨(R u115 Z2858 115),(R Z6883 u52 52),(R u115 Z2858 115),(R u115 Z2858 115)⟩⟩,⟨⟨(R u65 Z431 65),Z4139,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1212,Z4962,Z1212,Z1212⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5634,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7014 u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z691,Z4371,Z691,Z691⟩,⟨(R u28 Z1396 28),Z5123,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u109 Z2326 109),Z6098,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3503,(R Z7262 u95 95),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3809,(R Z7579 u95 95),(R u65 Z66 65)⟩,⟨Z945,(R (R Z4775 u12 12) u76 76),Z945,Z945⟩,⟨(R (R Z1762 u100 100) u114 114),Z5336,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u115 Z2652 115),Z6806,(R u115 Z2652 115),(R u115 Z2652 115)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4011 u12 12) u76 76),(R Z7790 u95 95),(R u71 Z320 71)⟩,⟨(R Z1098 u54 54),(R (R Z4886 u12 12) u76 76),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z1977,Z5491,Z1977,Z1977⟩,⟨Z2916,Z6900,Z2916,Z2916⟩⟩,⟨⟨(R Z488 u76 76),Z4215,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1231,Z4987,Z1231,Z1231⟩,⟨Z2183,Z5748,Z2183,Z2183⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7061,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4548,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1469 u61 61),(R Z5181 u114 114),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u126 Z2390 126),Z6245,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3564,Z7299,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3858,(R Z7610 u52 52),(R u36 Z160 36)⟩,⟨(R u28 Z981 28),(R (R Z4797 u12 12) u76 76),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u36 Z1829 36),Z5371,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R Z2718 u100 100) u114 114),Z6832,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4042 u12 12) u76 76),Z7833,(R u7 Z337 7)⟩,⟨(R Z1126 u94 94),(R Z4915 u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2018 71),Z5544,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2951 121),(R Z6937 u95 95),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z543 u76 76),Z4261,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u121 Z1280 121),(R Z5043 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2226,Z5800,Z2226,Z2226⟩,⟨Z3375,Z7112,Z3375,Z3375⟩⟩,⟨⟨Z798,Z4659,Z798,Z798⟩,⟨(R u62 Z1518 62),Z5215,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2454,(R Z6585 u95 95),Z2454,Z2454⟩,⟨Z3615,Z7399,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3675,Z7489,(R u65 Z19 65)⟩,⟨(R u65 Z853 65),(R (R Z4738 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z5264,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R Z2501 u128 128),Z6726,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨Z268,Z3885,(R Z7683 u52 52),Z268⟩,⟨Z1023,(R (R Z4827 u12 12) u76 76),Z1023,Z1023⟩,⟨(R u109 Z1914 109),Z5418,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u126 Z2813 126),Z6865,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4099 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,Z4942,Z1182,Z1182⟩,⟨(R Z2081 u100 100),Z5606,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z3021 57),Z6979,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z663,Z4306,Z663,Z663⟩,⟨(R u28 Z1350 28),Z5092,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u36 Z2259 36),Z6030,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3451,Z7204,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3763,Z7516,Z35⟩,⟨Z904,(R (R Z4759 u12 12) u76 76),Z904,Z904⟩,⟨Z1706,Z5313,Z1706,Z1706⟩,⟨(R Z2585 u54 54),Z6765,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z3989 u12 12) u76 76),(R (R Z7774 u52 52) u95 95),(R u7 Z303 7)⟩,⟨Z1074,(R (R Z4861 u12 12) u76 76),Z1074,Z1074⟩,⟨Z1960,(R Z5458 u114 114),Z1960,Z1960⟩,⟨Z2878,Z6887,Z2878,Z2878⟩⟩,⟨⟨Z457,Z4176,Z457,Z457⟩,⟨Z1219,Z4968,Z1219,Z1219⟩,⟨(R Z2157 u46 46),(R Z5641 u114 114),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z3120 u92 92) u128 128),Z7024,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R Z702 u94 94),Z4415,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u28 Z1403 28),Z5145,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u109 Z2339 109),Z6126,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3519,Z7266,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3826,Z7583,(R u65 Z70 65)⟩,⟨(R u115 Z952 115),(R (R Z4781 u12 12) u76 76),(R u115 Z952 115),(R u115 Z952 115)⟩,⟨(R Z1791 u51 51),Z5342,(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R u115 Z2658 115),Z6811,(R u115 Z2658 115),(R u115 Z2658 115)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4016 u12 12) u76 76),Z7798,(R u71 Z325 71)⟩,⟨(R Z1102 u54 54),(R (R (R Z4892 u12 12) u76 76) u114 114),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u7 Z1987 7),(R Z5497 u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2925 u128 128),Z6906,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R Z492 u76 76),Z4228,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1235,Z5008,Z1235,Z1235⟩,⟨Z2188,Z5757,Z2188,Z2188⟩,⟨Z3322,(R Z7073 u95 95),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z740 71),(R Z4566 u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1490,Z5197,Z1490,Z1490⟩,⟨Z2401,Z6338,Z2401,Z2401⟩,⟨Z3574,Z7314,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3862,Z7624,(R (R Z189 u76 76) u100 100)⟩,⟨Z997,(R (R Z4803 u12 12) u76 76),Z997,Z997⟩,⟨(R (R u36 Z1839 36) u52 52),Z5379,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6837 u52 52),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z341 7),Z4055,(R Z7851 u52 52),(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),Z4921,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),Z5549,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2956 121),Z6941,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z620,Z4271,Z620,Z620⟩,⟨(R u28 Z1299 28),Z5057,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2236,(R Z5839 u114 114),Z2236,Z2236⟩,⟨Z3385,Z7146,Z3385,Z3385⟩⟩,⟨⟨(R Z805 u76 76),(R Z4683 u114 114),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u63 Z1557 63),Z5222,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2472,(R Z6622 u52 52),Z2472,Z2472⟩,⟨Z3644,(R Z7421 u52 52),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,Z7496,(R u65 Z23 65)⟩,⟨Z871,(R (R Z4744 u12 12) u76 76),Z871,Z871⟩,⟨(R u1 Z1663 1),Z5273,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2506 u128 128),Z6741,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨Z287,(R Z3951 u114 114),(R Z7702 u95 95),Z287⟩,⟨Z1046,(R (R (R Z4832 u12 12) u76 76) u114 114),Z1046,Z1046⟩,⟨Z1928,Z5424,Z1928,Z1928⟩,⟨(R u63 Z2827 63),(R Z6872 u52 52),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u65 Z415 65),Z4114,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1200,Z4948,Z1200,Z1200⟩,⟨(R u121 Z2112 121),Z5613,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3034 57),Z6988,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z676 u46 46),Z4330,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1387,Z5102,Z1387,Z1387⟩,⟨Z2280,Z6050,Z2280,Z2280⟩,⟨Z3458,Z7223,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3780,(R Z7520 u52 52),(R u1 Z39 1)⟩,⟨(R Z914 u114 114),(R (R Z4765 u12 12) u76 76),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u36 Z1724 36),Z5323,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u115 Z2643 115),Z6795,(R u115 Z2643 115),(R u115 Z2643 115)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z3994 u12 12) u76 76),(R (R Z7780 u52 52) u95 95),(R u7 Z308 7)⟩,⟨Z1078,(R (R Z4866 u12 12) u76 76),Z1078,Z1078⟩,⟨Z1966,(R Z5467 u114 114),Z1966,Z1966⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6892 u95 95),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z472,Z4191,Z472,Z472⟩,⟨Z1223,Z4975,Z1223,Z1223⟩,⟨(R Z2162 u46 46),Z5715,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 Z3204 126),Z7031,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4455,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u28 Z1412 28),Z5155,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6150,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3530,Z7278,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3830,(R Z7599 u95 95),(R u7 (R u1 Z99 1) 7)⟩,⟨Z964,(R (R Z4786 u12 12) u76 76),Z964,Z964⟩,⟨(R u115 Z1808 115),Z5348,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u115 Z2662 115),(R Z6816 u52 52),(R u115 Z2662 115),(R u115 Z2662 115)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4024 u12 12) u76 76),Z7809,(R u71 Z329 71)⟩,⟨Z1108,Z4904,Z1108,Z1108⟩,⟨(R u7 Z1995 7),Z5511,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2930 u128 128),Z6919,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R Z517 u12 12),Z4243,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u121 Z1265 121),(R Z5015 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2210,(R Z5775 u114 114),Z2210,Z2210⟩,⟨Z3337,Z7078,Z3337,Z3337⟩⟩,⟨⟨Z758,Z4575,Z758,Z758⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5202 u114 114),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u109 Z2428 109),(R Z6394 u52 52),(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3593,Z7336,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3873,(R Z7632 u52 52),(R (R Z193 u76 76) u100 100)⟩,⟨Z1003,(R (R Z4809 u12 12) u76 76),Z1003,Z1003⟩,⟨(R Z1893 u45 45),Z5386,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2755,(R Z6851 u95 95),Z2755,Z2755⟩⟩,⟨⟨(R u71 Z361 71),Z4060,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1141 7),Z4926,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2038,(R Z5573 u114 114),Z2038,Z2038⟩,⟨(R u121 Z2963 121),Z6952,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z631,Z4286,Z631,Z631⟩,⟨Z1313,(R Z5067 u114 114),Z1313,Z1313⟩,⟨Z2240,Z5848,Z2240,Z2240⟩,⟨Z3413,Z7153,Z3413,Z3413⟩⟩,⟨⟨(R Z809 u76 76),(R Z4688 u114 114),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1574,(R Z5229 u114 114),Z1574,Z1574⟩,⟨(R Z2479 u64 64),Z6686,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3651,Z7441,Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38474 ok38474)
