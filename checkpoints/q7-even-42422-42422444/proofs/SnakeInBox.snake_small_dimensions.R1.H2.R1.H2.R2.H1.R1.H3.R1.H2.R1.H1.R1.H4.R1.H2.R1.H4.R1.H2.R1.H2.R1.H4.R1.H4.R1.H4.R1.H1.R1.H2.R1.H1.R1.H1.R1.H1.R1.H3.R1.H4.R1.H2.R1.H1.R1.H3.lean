import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s30330 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008905281637974068) (lf 90117) (lf 90117)) (node (lf 15100813457) (lf 13691076684) (lf 15100813457) (lf 15100813457)) (node (lf 5973352517) (lf 8191120057635816423436) (lf 5973352517) (lf 5973352517)) (lf 16040902862)) (node (node (lf 352267) (lf 6715425576528734748700) (lf 352267) (lf 352267)) (node (lf 97318121824393) (lf 1103472078054785036) (lf 97318121824393) (lf 97318121824393)) (node (lf 1712209) (lf 8191246163922941165590) (lf 1712209) (lf 1712209)) (lf 1941725)) (node (node (lf 1204243) (lf 954855487093506088) (lf 1204243) (lf 1204243)) (node (lf 132504104607913) (lf 1103500667370799146) (lf 132504104607913) (lf 132504104607913)) (node (lf 1777753) (lf 7674701315354766327856) (lf 1777753) (lf 1777753)) (lf 3326251)) (node (node (lf 10537361555) (lf 9150566944242804670516) (lf 10537361555) (lf 10537361555)) (node (lf 4362575925) (lf 7969849198544423469064) (lf 4362575925) (lf 4362575925)) (lf 123709890961569) (lf 3359091))) (node (node (node (lf 1204359) (lf 12214255623) (lf 1204359) (lf 1204359)) (node (lf 15235113123) (lf 1117009263874359380) (lf 15235113123) (lf 15235113123)) (node (lf 981897982156300426) (lf 1044953870201716748) (lf 981897982156300426) (lf 981897982156300426)) (lf 1085498367919587536)) (node (node (lf 112711552835717) (lf 9150449837458353291292) (lf 112711552835717) (lf 112711552835717)) (node (lf 10994736874783047434250) (lf 1103496267847827476) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1080987069898670284) (lf 8781559990880253329434) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3211529)) (node (node (lf 46732801187861) (lf 8486313016404165951532) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466515) (lf 1103492972534120516) (lf 1466515) (lf 1466515)) (node (lf 1558297154224275530) (lf 7969930296323065118788) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3350935)) (node (node (lf 88521223397525) (lf 105565330604086) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362592305) (lf 1071984263790706696) (lf 4362592305) (lf 4362592305)) (lf 61029808136231) (lf 3441021))) (node (node (node (lf 2483134469) (lf 1117009264881107028) (lf 2483134469) (lf 2483134469)) (node (lf 810740302977712260) (lf 15435907174) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 121509793849485) (lf 8781370836397368541204) (lf 121509793849485) (lf 121509793849485)) (lf 1859795)) (node (node (lf 1187979) (lf 10469851164) (lf 1187979) (lf 1187979)) (node (lf 130304007577765) (lf 1103469879971020826) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569875) (lf 1044943975939096608) (lf 14698569875) (lf 14698569875)) (lf 3162391)) (node (node (lf 1252017190627065862) (lf 11543593004) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 34638307581975) (lf 134705745363024) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853149) (lf 8191327260602071187536) (lf 14832853149) (lf 14832853149)) (lf 3391821)) (node (node (lf 4228112407) (lf 1008906379203444790) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 8781316788803793485836) (lf 13356277955) (lf 13356277955)) (lf 9076843046387410583718) (lf 954848891969896476))) (node (node (node (lf 73735) (lf 136348502524010) (lf 73735) (lf 73735)) (node (lf 1035927981128999046) (lf 1103475376321282056) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 6375989323) (lf 7969714098252183502870) (lf 6375989323) (lf 6375989323)) (lf 974903)) (node (node (lf 3288473609) (lf 7084369471799921393704) (lf 3288473609) (lf 3288473609)) (node (lf 7449600047) (lf 1103496268921569316) (lf 7449600047) (lf 7449600047)) (node (lf 14967054535) (lf 8191246172719034187814) (lf 14967054535) (lf 14967054535)) (lf 3178785)) (node (node (lf 14563942551) (lf 8265006135112823734324) (lf 14563942551) (lf 14563942551)) (node (lf 4362510377) (lf 7305631303900850290696) (lf 4362510377) (lf 4362510377)) (lf 14967070927) (lf 3342687)) (node (node (lf 10625612834976808796176) (lf 9150566950839874437184) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 112163408068740) (lf 7453205258689818394636) (lf 112163408068740) (lf 112163408068740)) (lf 1630363545428901930) (lf 92368305733672)))) (node (node (node (node (lf 155659) (lf 12080734260) (lf 155659) (lf 155659)) (node (lf 1335331) (lf 119860995244116) (lf 1335331) (lf 1335331)) (node (lf 1477229061658411016) (lf 7453277316283856453644) (lf 1477229061658411016) (lf 1477229061658411016)) (lf 202317723713584)) (node (node (lf 1400971) (lf 98966515908636) (lf 1400971) (lf 1400971)) (node (lf 128104984289445) (lf 1103490769752735756) (lf 128104984289445) (lf 128104984289445)) (node (lf 6510223437) (lf 8781623039076013375510) (lf 6510223437) (lf 6510223437)) (lf 210014640652350)) (node (node (lf 5570224147) (lf 8855446054063609479208) (lf 5570224147) (lf 5570224147)) (node (lf 1080961228892078224) (lf 1103490772168654896) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8120967257) (lf 7969885249331675054128) (lf 8120967257) (lf 8120967257)) (lf 3211569)) (node (node (lf 14698111123) (lf 9150593965840568942644) (lf 14698111123) (lf 14698111123)) (node (lf 4094074909) (lf 8191237149027105013768) (lf 4094074909) (lf 4094074909)) (lf 1013431976714764448) (lf 3252619))) (node (node (node (lf 1335435) (lf 1080963975187660854) (lf 1335435) (lf 1335435)) (node (lf 88253503491431971867082756) (lf 126458467762266) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388921925) (lf 7010456383720266088468) (lf 44535388921925) (lf 44535388921925)) (lf 1085497268139327664)) (node (node (lf 7527046280383705464964) (lf 8265096193911231774748) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055131685) (lf 1103512760522489876) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080987069898670224) (lf 7453250305681208459296) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3178765)) (node (node (lf 12147925139) (lf 9150404810258172526636) (lf 12147925139) (lf 12147925139)) (node (lf 4094074901) (lf 134705745264708) (lf 4094074901) (lf 4094074901)) (node (lf 121510733439179) (lf 8191327254005001420868) (lf 121510733439179) (lf 121510733439179)) (lf 3211591)) (node (node (lf 990879889489084564) (lf 9150503894947532996662) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4362477601) (lf 6051198665889813790732) (lf 4362477601) (lf 4362477601)) (lf 135805726957799) (lf 3359103))) (node (node (node (lf 4630814725) (lf 1117012563415990362) (lf 4630814725) (lf 4630814725)) (node (lf 56628540153895) (lf 16643981418) (lf 56628540153895) (lf 56628540153895)) (node (lf 8707854109071898132676) (lf 7674593213570546450452) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2007157)) (node (node (lf 1302667) (lf 1116978477548781596) (lf 1302667) (lf 1302667)) (node (lf 1062946280693907596) (lf 134705744920602) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12544308436063486623764) (lf 1071984265401319456) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3293463)) (node (node (lf 10256632915856606773254) (lf 7084369478396991160372) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 855784546461073558) (lf 1103512765085892696) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832804045) (lf 8781650092559614853200) (lf 14832804045) (lf 14832804045)) (lf 3375445)) (node (node (lf 10805829783) (lf 131953610063926) (lf 10805829783) (lf 10805829783)) (node (lf 13624729795) (lf 8781325796003048243212) (lf 13624729795) (lf 13624729795)) (lf 132506789404841) (lf 1116978478823964700))) (node (node (node (lf 1122439) (lf 7084306414808068325404) (lf 1122439) (lf 1122439)) (node (lf 2751782949) (lf 1103490769484300296) (lf 2751782949) (lf 2751782949)) (node (lf 7449862223) (lf 1044926383081701398) (lf 7449862223) (lf 7449862223)) (lf 2023655)) (node (node (lf 5436219409) (lf 9150404808059149271080) (lf 5436219409) (lf 5436219409)) (node (lf 91880723694654925561987088) (lf 1103512761596231716) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14564253847) (lf 8781587019075087368230) (lf 14564253847) (lf 14564253847)) (lf 3293473)) (node (node (lf 14563844233) (lf 8265060178308352278580) (lf 14563844233) (lf 14563844233)) (node (lf 1405158271735988264) (lf 7453223270889304653832) (lf 1405158271735988264) (lf 1405158271735988264)) (lf 53332690018385) (lf 3514795)) (node (node (lf 10805829789) (lf 126456722931776) (lf 10805829789) (lf 10805829789)) (node (lf 1630279) (lf 1044923083875680268) (lf 1630279) (lf 1630279)) (lf 15906480301) (lf 954857688062918700)))) (node (node (node (node (lf 548883) (lf 1116991672695062580) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 1008922871877861460) (lf 11208532131) (lf 11208532131)) (node (lf 99740291179273090748661770) (lf 7674737324360576057356) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 132507192107185)) (node (node (lf 80999653353768227677749252) (lf 7084369465202851627036) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1044931881915957412) (lf 1103512759985618956) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 101553901350691461298487312) (lf 7453232287984164061210) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3227907)) (node (node (lf 14161191059) (lf 131952670539816) (lf 14161191059) (lf 14161191059)) (node (lf 12282405043) (lf 1103512762401538096) (lf 12282405043) (lf 12282405043)) (node (lf 16711950553) (lf 7969885257028256448574) (lf 16711950553) (lf 16711950553)) (lf 3424565)) (node (node (lf 18143888236557) (lf 136351522422836) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732417495893667069982) (lf 1044943974328483848) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 1859683) (lf 3449251))) (node (node (node (lf 1597603) (lf 12886007872) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 1117012562409242714) (lf 99517413499043) (lf 99517413499043)) (node (lf 1495239061920104516) (lf 6272613642368306118676) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 13651122103079349665842)) (node (node (lf 253969) (lf 9150539909450900865052) (lf 253969) (lf 253969)) (node (lf 11068316686594672508940) (lf 1103475377260806166) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1745107) (lf 7969849211738563002400) (lf 1745107) (lf 1745107)) (lf 3162383)) (node (node (lf 14295474325) (lf 112161729380396) (lf 14295474325) (lf 14295474325)) (node (lf 134152566751396) (lf 1103500669249847366) (lf 134152566751396) (lf 134152566751396)) (node (lf 999920078253867210) (lf 7969930297422576746566) (lf 999920078253867210) (lf 999920078253867210)) (lf 3342663)) (node (node (lf 1302559) (lf 8486457137089800208438) (lf 1302559) (lf 1302559)) (node (lf 12953567408) (lf 7010429357724455305228) (lf 12953567408) (lf 12953567408)) (lf 131407143526567) (lf 3473791))) (node (node (node (lf 13221568645) (lf 15435874315) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120685952419553286) (lf 1117024657037197418) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8707854107422429315212) (lf 7305703368091958116372) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2040053)) (node (node (lf 1695903) (lf 6715425583125804515368) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 1103490771094913056) (lf 3288719399) (lf 3288719399)) (node (lf 119311307415701) (lf 7453277329477995986980) (lf 119311307415701) (lf 119311307415701)) (lf 3244315)) (node (node (lf 12282224791) (lf 8264961099116549947444) (lf 12282224791) (lf 12282224791)) (node (lf 1107989974220062870) (lf 6272523563778688778248) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1826911) (lf 3490133)) (node (node (lf 12819095707) (lf 112163071557696) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 7305604284502109274124) (lf 15235375299) (lf 15235375299)) (lf 131957033582760) (lf 864783491727163403))) (node (node (node (lf 1122313) (lf 9150341751067296202780) (lf 1122313) (lf 1122313)) (node (lf 2751782921) (lf 1103503963624030216) (lf 2751782921) (lf 2751782921)) (node (lf 16040730831) (lf 8781442895090918227990) (lf 16040730831) (lf 16040730831)) (lf 1693419988264583256)) (node (node (lf 14026940557) (lf 105564391079976) (lf 14026940557) (lf 14026940557)) (node (lf 91882494649641645491159056) (lf 1103490771497566246) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 16577716375) (lf 7453367404769078444074) (lf 16577716375) (lf 16577716375)) (lf 3211559)) (node (node (lf 118757994446996) (lf 8265096207105371308084) (lf 118757994446996) (lf 118757994446996)) (node (lf 12819259547) (lf 1044926382142177288) (lf 12819259547) (lf 12819259547)) (lf 1585320401457315920) (lf 3441003)) (node (node (lf 123708011454623) (lf 1116998268758081600) (lf 123708011454623) (lf 123708011454623)) (node (lf 15503843527) (lf 8191093036038052151308) (lf 15503843527) (lf 15503843527)) (lf 7584211047) (lf 1116987274648551468)))) (node (node (node (node (lf 1138821) (lf 918834388602028086) (lf 1138821) (lf 1138821)) (node (lf 11476983971) (lf 131955623329876) (lf 11476983971) (lf 11476983971)) (node (lf 120410282221763) (lf 8191264172823892541452) (lf 120410282221763) (lf 120410282221763)) (lf 132507057856721)) (node (node (lf 112709673787525) (lf 9150404801462079504412) (lf 112709673787525) (lf 112709673787525)) (node (lf 1044931881915941000) (lf 1103478675661520916) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 132506252353741) (lf 7674611231267590848538) (lf 132506252353741) (lf 132506252353741)) (lf 3350935)) (node (node (lf 14161240211) (lf 7822230229749414133804) (lf 14161240211) (lf 14161240211)) (node (lf 1499315) (lf 1103500668712976446) (lf 1499315) (lf 1499315)) (node (lf 16711885013) (lf 7969885260326791331908) (lf 16711885013) (lf 16711885013)) (lf 3309881)) (node (node (lf 10478020867438799962132) (lf 7527136373262611120182) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12819292319) (lf 1044949471886704648) (lf 12819292319) (lf 12819292319)) (lf 15504007331) (lf 3219847))) (node (node (node (lf 1409359877) (lf 13690830859) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499013) (lf 136354475212896) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912724082885) (lf 7305631310497920057364) (lf 114912724082885) (lf 114912724082885)) (lf 2007219)) (node (node (lf 385031) (lf 123155772080156) (lf 385031) (lf 385031)) (node (lf 97318390292621) (lf 1103490770423824406) (lf 97318390292621) (lf 97318390292621)) (node (lf 1794259) (lf 8191237162221244547104) (lf 1794259) (lf 1794259)) (lf 3293455)) (node (node (lf 117110136283269) (lf 9150566939844758159404) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499191) (lf 1103500669518282826) (lf 1499191) (lf 1499191)) (node (lf 999919527894007962) (lf 8781623065464292442182) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244363)) (node (node (lf 6375612447) (lf 119858981978166) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 7674512144379207122956) (lf 1597507) (lf 1597507)) (lf 135805189808295) (lf 774704907143184412))) (node (node (node (lf 11074183301) (lf 16644104312) (lf 11074183301) (lf 11074183301)) (node (lf 127005875298467) (lf 1103466580228128776) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465223) (lf 7969885233938512265236) (lf 5436465223) (lf 5436465223)) (lf 991351)) (node (node (lf 2214731789) (lf 8264952085320225423400) (lf 2214731789) (lf 2214731789)) (node (lf 4228243499) (lf 1103473179177041956) (lf 4228243499) (lf 4228243499)) (node (lf 9003002017000365523092) (lf 1044931881713664038) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3440925)) (node (node (lf 10805764245) (lf 9150404814656219037748) (lf 10805764245) (lf 10805764245)) (node (lf 8120623157) (lf 7305577260705321746440) (lf 8120623157) (lf 8120623157)) (lf 15101321435) (lf 3473755)) (node (node (lf 14966841503) (lf 954868681233039424) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289283) (lf 6272613637970259607564) (lf 117111747289283) (lf 117111747289283)) (lf 61030076801099) (lf 11274616839))) (node (node (node (lf 756683911430455428) (lf 7822194192156302082076) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3288670217) (lf 1103463281961631756) (lf 3288670217) (lf 3288670217)) (node (lf 14966972615) (lf 7674728322658879438870) (lf 14966972615) (lf 14966972615)) (lf 136905708437720)) (node (node (lf 11879587985) (lf 918826690074476584) (lf 11879587985) (lf 11879587985)) (node (lf 106114751766673) (lf 1103512761730449446) (lf 106114751766673) (lf 106114751766673)) (node (lf 1108007568621060246) (lf 8191264189316566958122) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3326247)) (node (node (lf 1269787) (lf 8265123228703135580212) (lf 1269787) (lf 1269787)) (node (lf 12752142490) (lf 7453277314084833198088) (lf 12752142490) (lf 12752142490)) (lf 123710025179345) (lf 3309935)) (node (node (lf 106113677893777) (lf 123158993305676) (lf 106113677893777) (lf 106113677893777)) (node (lf 4765294601) (lf 7231889365801174908940) (lf 4765294601) (lf 4765294601)) (lf 16108085478) (lf 864790088797028363))))) (node (node (node (node (node (lf 155653) (lf 12080021511) (lf 155653) (lf 155653)) (node (lf 15101075617) (lf 136353133035596) (lf 15101075617) (lf 15101075617)) (node (lf 5436383241) (lf 1044928581433901068) (lf 5436383241) (lf 5436383241)) (lf 1974385)) (node (node (lf 614411) (lf 7084360458003596869660) (lf 614411) (lf 614411)) (node (lf 128104984289447) (lf 1103473177566429196) (lf 128104984289447) (lf 128104984289447)) (node (lf 5436465229) (lf 8781541974282720559126) (lf 5436465229) (lf 5436465229)) (lf 16376496348)) (node (node (lf 1543675923) (lf 9150539916047970631720) (lf 1543675923) (lf 1543675923)) (node (lf 132503030800529) (lf 134705745051690) (lf 132503030800529) (lf 132503030800529)) (node (lf 6510288981) (lf 7969849220534656024624) (lf 6510288981) (lf 6510288981)) (lf 3457325)) (node (node (lf 14698127515) (lf 123157382692916) (lf 14698127515) (lf 14698127515)) (node (lf 4362575917) (lf 7305793433487435923464) (lf 4362575917) (lf 4362575917)) (lf 123709890896033) (lf 3391859))) (node (node (node (lf 1335431) (lf 12214919222) (lf 1335431) (lf 1335431)) (node (lf 8338730055520019054755) (lf 9150666041026793046100) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 981896882577490058) (lf 7305586274501646270484) (lf 981896882577490058) (lf 981896882577490058)) (lf 1085498367919587504)) (node (node (lf 112711552966797) (lf 112160655638556) (lf 112711552966797) (lf 112711552966797)) (node (lf 11611234467) (lf 1103500665894404116) (lf 11611234467) (lf 11611234467)) (node (lf 1008921229322190992) (lf 1044925284241145888) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3227913)) (node (node (lf 46732801122309) (lf 810742498040643628) (lf 46732801122309) (lf 46732801122309)) (node (lf 1482805) (lf 1103496271069052996) (lf 1482805) (lf 1482805)) (node (lf 1558297154224275482) (lf 8191291225207982391364) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3522881)) (node (node (lf 88521223397517) (lf 864791191127326774) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362592289) (lf 5534689831825006821388) (lf 4362592289) (lf 4362592289)) (lf 13208400242012121219110) (lf 3473789))) (node (node (node (lf 4630618117) (lf 1117009265149542484) (lf 4630618117) (lf 4630618117)) (node (lf 810742502000967812) (lf 131956831289446) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 121510062301381) (lf 1044925283435839508) (lf 121510062301381) (lf 121510062301381)) (lf 1859763)) (node (node (lf 1187975) (lf 131951865233436) (lf 1187975) (lf 1187975)) (node (lf 130303739076749) (lf 1103475377529241626) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 8781541979780278698016) (lf 1744981) (lf 1744981)) (lf 3211543)) (node (node (lf 1252030385236402194) (lf 131952938975276) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 105015642841255) (lf 1103512764549021776) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305045) (lf 1044953874765119568) (lf 15101305045) (lf 15101305045)) (lf 3457357)) (node (node (lf 6375596055) (lf 9150593966940080570422) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 7305586270103599759372) (lf 13624713411) (lf 13624713411)) (lf 9076870068535266164902) (lf 1008892087498440732))) (node (node (node (lf 188423) (lf 1117024658043895920) (lf 188423) (lf 188423)) (node (lf 1035927981061849222) (lf 1103478674856214536) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449731147) (lf 1044923084546768918) (lf 7449731147) (lf 7449731147)) (lf 16712130791)) (node (node (lf 5435957257) (lf 7822239234749645635624) (lf 5435957257) (lf 5435957257)) (node (lf 1450033) (lf 1103500666968145956) (lf 1450033) (lf 1450033)) (node (lf 16577716441) (lf 1044943976341749798) (lf 16577716441) (lf 16577716441)) (lf 3211553)) (node (node (lf 14563860617) (lf 105565196386356) (lf 14563860617) (lf 14563860617)) (node (lf 8120705077) (lf 7674566185375712411656) (lf 8120705077) (lf 8120705077)) (lf 14967070879) (lf 3408225)) (node (node (lf 10625756950164884652048) (lf 123158187999296) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 116561454579844) (lf 7674566187574735667212) (lf 116561454579844) (lf 116561454579844)) (lf 1630361895557480490) (lf 1080956277062172683)))) (node (node (node (node (lf 286731) (lf 1035926879402246196) (lf 286731) (lf 286731)) (node (lf 2617548835) (lf 981901274113589332) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 7453340366678639755276) (lf 1663051) (lf 1663051)) (lf 202317723467824)) (node (node (lf 1663115) (lf 8486313007608072929308) (lf 1663115) (lf 1663115)) (node (lf 128104447385737) (lf 1103496267310956556) (lf 128104447385737) (lf 128104447385737)) (node (lf 7583965261) (lf 6272613645666841002010) (lf 7583965261) (lf 7583965261)) (lf 210014640521278)) (node (node (lf 10134659219) (lf 9150593959243499175976) (lf 10134659219) (lf 10134659219)) (node (lf 1080969475564830864) (lf 1103496269726875696) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 15101272277) (lf 8781541988576371720240) (lf 15101272277) (lf 15101272277)) (lf 3244337)) (node (node (lf 8043492070650799079562) (lf 126455917625396) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4094009373) (lf 1044942874816839688) (lf 4094009373) (lf 4094009373)) (lf 1013431976714698912) (lf 3375481))) (node (node (node (lf 1597579) (lf 1116992772206690358) (lf 1597579) (lf 1597579)) (node (lf 10773096719422698307588) (lf 14630600794) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 44535388921869) (lf 7674539170375017906196) (lf 44535388921869) (lf 44535388921869)) (lf 974947)) (node (node (lf 7527046286980976582794) (lf 116558702215196) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 24741897609229) (lf 1103469879702585366) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080987069898653840) (lf 7010555469509138186272) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3195149)) (node (node (lf 14295408787) (lf 8043645201829859950636) (lf 14295408787) (lf 14295408787)) (node (lf 3557072917) (lf 1103512763743715396) (lf 3557072917) (lf 3557072917)) (node (lf 121510733373595) (lf 1044953873959813188) (lf 121510733373595) (lf 121510733373595)) (lf 3227975)) (node (node (lf 990879889489084556) (lf 8043735279319965663286) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11806208975238779502624) (lf 6124985642184786214924) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 131407277777095) (lf 3383707))) (node (node (node (lf 9463472261) (lf 15033491552) (lf 9463472261) (lf 9463472261)) (node (lf 88858040197222780681601030) (lf 136355548954736) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8117504253868195217548) (lf 8191102047635353419796) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 991349)) (node (node (lf 1695883) (lf 9150666010240467468316) (lf 1695883) (lf 1695883)) (node (lf 1062944631225090188) (lf 1103472079396962336) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544308434414017740820) (lf 7453232293481722200100) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3326231)) (node (node (lf 10671546515) (lf 7527091336166825705524) (lf 10671546515) (lf 10671546515)) (node (lf 1107989974220161190) (lf 134705745477726) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832803997) (lf 1071984268622544976) (lf 14832803997) (lf 14832803997)) (lf 3391829)) (node (node (lf 12819112095) (lf 136351656640566) (lf 12819112095) (lf 12819112095)) (node (lf 14161600707) (lf 6051225687487578062860) (lf 14161600707) (lf 14161600707)) (lf 136905372803241) (lf 810740300963545128))) (node (node (node (lf 1237127) (lf 7822176177757792567324) (lf 1237127) (lf 1237127)) (node (lf 22542605918217) (lf 1103492968507588616) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448523) (lf 7305703369191469744150) (lf 14027448523) (lf 14027448523)) (lf 16577781943)) (node (node (lf 9731940489) (lf 7822284270745919422504) (lf 9731940489) (lf 9731940489)) (node (lf 91882494649641645491191848) (lf 1103478676869480486) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 16577667223) (lf 1044957170481479718) (lf 16577667223) (lf 16577667223)) (lf 3178789)) (node (node (lf 14563942537) (lf 112162266251316) (lf 14563942537) (lf 14563942537)) (node (lf 1405189058732671016) (lf 1044925282630533128) (lf 1405189058732671016) (lf 1405189058732671016)) (lf 53332690018337) (lf 3457383)) (node (node (lf 123705863954589) (lf 12885770304) (lf 123705863954589) (lf 123705863954589)) (node (lf 12027736546106338197510) (lf 6272631652368769122316) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 131957301805228) (lf 11543085063)))) (node (node (node (node (lf 548899) (lf 1116991672963498036) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 9150593983432754987092) (lf 11476967587) (lf 11476967587)) (node (lf 99740291233317385788735498) (lf 7969885229540465754124) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 132507192074449)) (node (node (lf 81000833945388945089052676) (lf 7822239228152575868956) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8560081976655523119240) (lf 1103469879568367636) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 123709085573325) (lf 7231889373497756303386) (lf 123709085573325) (lf 123709085573325)) (lf 3252619)) (node (node (lf 10403111059) (lf 136350717116456) (lf 10403111059) (lf 10403111059)) (node (lf 1482931) (lf 1103489673596534846) (lf 1482931) (lf 1482931)) (node (lf 1843417) (lf 7969930293024530235454) (lf 1843417) (lf 1843417)) (lf 3506485)) (node (node (lf 15944730714125) (lf 9150620987438333214772) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575607) (lf 1044946173351772168) (lf 12953575607) (lf 12953575607)) (lf 7181492323) (lf 3473785))) (node (node (node (lf 7158066364012550996100) (lf 12885426187) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517413531813) (lf 126458870415456) (lf 99517413531813) (lf 99517413531813)) (node (lf 1495239061920104460) (lf 6493974571253223391252) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 2023669)) (node (node (lf 385041) (lf 119857237147676) (lf 385041) (lf 385041)) (node (lf 11068316684945203691532) (lf 1103478675795738646) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14698586323) (lf 8191210140623480274976) (lf 14698586323) (lf 14698586323)) (lf 3211535)) (node (node (lf 12147925125) (lf 116559775957036) (lf 12147925125) (lf 12147925125)) (node (lf 134152566751380) (lf 134705745281094) (lf 134152566751380) (lf 134152566751380)) (node (lf 999920078253867162) (lf 1044949476047454278) (lf 999920078253867162) (lf 999920078253867162)) (lf 3457353)) (node (node (lf 2214846491) (lf 954863183674900534) (lf 2214846491) (lf 2214846491)) (node (lf 12953567392) (lf 7231790286609372577804) (lf 12953567392) (lf 12953567392)) (lf 127008828350631) (lf 3506559))) (node (node (node (lf 10000375941) (lf 868363) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 1103458883646619656) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854109071898083468) (lf 7305793440084505690132) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2007253)) (node (node (lf 927828394321723526) (lf 7084360464600666636328) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 4228259887) (lf 1103496268653133856) (lf 4228259887) (lf 4228259887)) (node (lf 9003002018649834406084) (lf 8191291207615796346916) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3277083)) (node (node (lf 1302679) (lf 100067638165556) (lf 1302679) (lf 1302679)) (node (lf 9076653868811560468630) (lf 1044912088490803208) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6510338139) (lf 3359067)) (node (node (lf 14966579355) (lf 9150503900445091135552) (lf 14966579355) (lf 14966579355)) (node (lf 8338874188302428700867) (lf 7453178237092054122508) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 136355080093864) (lf 918826692020633640))) (node (node (node (lf 9740061023700435124228) (lf 6641602571436743295004) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3288670245) (lf 134705744773128) (lf 3288670245) (lf 3288670245)) (node (lf 13893198023) (lf 7305766419586253045782) (lf 13893198023) (lf 13893198023)) (lf 136905775456473)) (node (node (lf 10805715081) (lf 9150449844055423057960) (lf 10805715081) (lf 10805715081)) (node (lf 106114751766697) (lf 1103496269055787046) (lf 106114751766697) (lf 106114751766697)) (node (lf 16577519767) (lf 1044942877098541098) (lf 16577519767) (lf 16577519767)) (lf 3227943)) (node (node (lf 118757323341960) (lf 116560312827956) (lf 118757323341960) (lf 118757323341960)) (node (lf 12819194011) (lf 7453250292487068925960) (lf 12819194011) (lf 12819194011)) (lf 1585320401457315872) (lf 3457387)) (node (node (lf 10805813393) (lf 9150666030031676768320) (lf 10805813393) (lf 10805813393)) (node (lf 1035941177349128326) (lf 8781388846397831544844) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 7449960551) (lf 819754097288069172)))) (node (node (node (node (lf 1204357) (lf 954863185621057590) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 136353669906516) (lf 12013854883) (lf 12013854883)) (node (lf 120410416439491) (lf 1044946173620207628) (lf 120410416439491) (lf 120410416439491)) (lf 132507057856689)) (node (node (lf 112710479126669) (lf 7822284264148849655836) (lf 112710479126669) (lf 112710479126669)) (node (lf 1400875) (lf 1103486372243030036) (lf 1400875) (lf 1400875)) (node (lf 123709085556881) (lf 7969876230037792391194) (lf 123709085556881) (lf 123709085556881)) (lf 3416479)) (node (node (lf 7748434236364146507923) (lf 8043591158634331406380) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 134705745215550) (lf 12282388643) (lf 12282388643)) (node (lf 16711950553) (lf 1044943978355015748) (lf 16711950553) (lf 16711950553)) (lf 3162431)) (node (node (lf 10478020867438799962124) (lf 7822284278442500816950) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 105565935550622) (lf 8781587002582412951560) (lf 105565935550622) (lf 105565935550622)) (lf 126459072495778) (lf 3375485))) (node (node (node (lf 2483101701) (lf 1008922873824018516) (lf 2483101701) (lf 2483101701)) (node (lf 6641602578041397330052) (lf 9150621011627589025888) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 121510062301387) (lf 7674566191972782178324) (lf 121510062301387) (lf 121510062301387)) (lf 2023651)) (node (node (lf 385055) (lf 1008892085552283676) (lf 385055) (lf 385055)) (node (lf 130304007577771) (lf 1103496267982045206) (lf 130304007577771) (lf 130304007577771)) (node (lf 1728707) (lf 1044942876427452448) (lf 1728707) (lf 1728707)) (lf 3326223)) (node (node (lf 7822230220957683957892) (lf 123156845821996) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228309031) (lf 134705745313866) (lf 4228309031) (lf 4228309031)) (node (lf 15101305051) (lf 1044957172628963398) (lf 15101305051) (lf 15101305051)) (lf 3293515)) (node (node (lf 2080595991) (lf 981884781439172662) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 7969660049559096819724) (lf 4765294659) (lf 4765294659)) (lf 9076870068535266394310) (lf 810733703893778460))) (node (node (node (lf 13221666949) (lf 16643981323) (lf 13221666949) (lf 13221666949)) (node (lf 819747502366670982) (lf 1103469878763061256) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 6376005711) (lf 8781541973183208931348) (lf 6376005711) (lf 6376005711)) (lf 8121147495)) (node (node (lf 3288473613) (lf 98967321215016) (lf 3288473613) (lf 3288473613)) (node (lf 7449468971) (lf 1103478676735262756) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834291348) (lf 7453340380972290916390) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3473693)) (node (node (lf 10134659209) (lf 7527136372163099492404) (lf 10134659209) (lf 10134659209)) (node (lf 4362526761) (lf 7674512142180183867400) (lf 4362526761) (lf 4362526761)) (lf 123710025195727) (lf 3490139)) (node (node (lf 8191210140627843104918) (lf 9150539929242110165056) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747289221) (lf 7010483400919983849484) (lf 117111747289221) (lf 117111747289221)) (lf 61030076604459) (lf 11275395112))) (node (node (node (lf 1138699) (lf 94568469331996) (lf 1138699) (lf 1138699)) (node (lf 97318121824421) (lf 1103464381473275916) (lf 97318121824421) (lf 97318121824421)) (node (lf 16040714439) (lf 7969876227838769135638) (lf 16040714439) (lf 16040714439)) (lf 25502318652)) (node (node (lf 14027071633) (lf 8855355982071061905448) (lf 14027071633) (lf 14027071633)) (node (lf 132504104607917) (lf 1103489672254357546) (lf 132504104607917) (lf 132504104607917)) (node (lf 1108004269683425430) (lf 1044953872214982698) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3162411)) (node (node (lf 10404098780955983101962) (lf 119858847760436) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12752076954) (lf 1044931879700398088) (lf 12752076954) (lf 12752076954)) (lf 123710025179297) (lf 3408241)) (node (node (lf 123705863938193) (lf 1008918473831350348) (lf 123705863938193) (lf 123705863938193)) (node (lf 5973352519) (lf 7305676342096147333132) (lf 5973352519) (lf 5973352519)) (lf 131957436235982) (lf 918833289090400308))))) (node (node (node (node (node (lf 286725) (lf 12080701492) (lf 286725) (lf 286725)) (node (lf 123708011454609) (lf 1117004865827848268) (lf 123708011454609) (lf 123708011454609)) (node (lf 5973254153) (lf 7010555458514021908492) (lf 5973254153) (lf 5973254153)) (lf 62129856716849)) (node (node (lf 1155211) (lf 7822230220953321111580) (lf 1155211) (lf 1155211)) (node (lf 128104447402121) (lf 1103478675124649996) (lf 128104447402121) (lf 128104447402121)) (node (lf 6510223439) (lf 7969930271034297679894) (lf 6510223439) (lf 6510223439)) (lf 7449862207)) (node (node (lf 1812111379) (lf 119858042454056) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607889) (lf 1103512761998884906) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526963769429) (lf 7305793455477668479024) (lf 66526963769429) (lf 66526963769429)) (lf 3522861)) (node (node (lf 120407194820755) (lf 8486511179185817124916) (lf 120407194820755) (lf 120407194820755)) (node (lf 4362575901) (lf 7674728314962298044424) (lf 4362575901) (lf 4362575901)) (lf 123709622460577) (lf 3424627))) (node (node (node (lf 1597575) (lf 12214255627) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 123159932829786) (lf 1351717) (lf 1351717)) (node (lf 981897982089117834) (lf 8781325800401094754324) (lf 981897982089117834) (lf 981897982089117834)) (lf 1085498367919390896)) (node (node (lf 6346382602072256233604) (lf 9150503880653881835548) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 94569476931722) (lf 1103503964429336596) (lf 94569476931722) (lf 94569476931722)) (node (lf 1080978823360118928) (lf 7453232291282698944544) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3260681)) (node (node (lf 10182836931262867980292) (lf 9150395803058917769260) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 33538661834773) (lf 1103500669115629636) (lf 33538661834773) (lf 33538661834773)) (node (lf 1558297154224209946) (lf 1044949475913236548) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3547567)) (node (node (lf 86322065875085) (lf 9150449851752004452406) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356162593) (lf 5682263784414951669772) (lf 35738356162593) (lf 35738356162593)) (lf 128108608643271) (lf 3506557))) (node (node (node (lf 2483200005) (lf 14630838362) (lf 2483200005) (lf 2483200005)) (node (lf 810742502202318980) (lf 136354877866086) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 130306155323589) (lf 7305658332095684329492) (lf 130306155323589) (lf 130306155323589)) (lf 1728691)) (node (node (lf 1302673) (lf 136349911810076) (lf 1302673) (lf 1302673)) (node (lf 792728653582860428) (lf 1103489671180615706) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48933972254741) (lf 7969930276531855818784) (lf 48933972254741) (lf 48933972254741)) (lf 3227927)) (node (node (lf 1252030384766599174) (lf 136350985551916) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 105015642742935) (lf 1103503968992739416) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305037) (lf 8781623070961850581072) (lf 15101305037) (lf 15101305037)) (lf 3490125)) (node (node (lf 6375858207) (lf 126456051843126) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 7969669056758351577100) (lf 14161584323) (lf 14161584323)) (lf 9076870067985174806694) (lf 10470121500))) (node (node (node (lf 319495) (lf 6641584557038233780252) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 1103486371437723656) (lf 1384489) (lf 1384489)) (node (lf 6375989319) (lf 8781370837496880168982) (lf 6375989319) (lf 6375989319)) (lf 2040055)) (node (node (lf 3288604689) (lf 8264961092519480180776) (lf 3288604689) (lf 3288604689)) (node (lf 62125695672361) (lf 1103503965503078436) (lf 62125695672361) (lf 62125695672361)) (node (lf 14967054487) (lf 1044946175365038118) (lf 14967054487) (lf 14967054487)) (lf 3244321)) (node (node (lf 10805747849) (lf 864790091615698996) (lf 10805747849) (lf 10805747849)) (node (lf 8120606761) (lf 7969714090555602108424) (lf 8120606761) (lf 8120606761)) (lf 1008928926708908190) (lf 3440993)) (node (node (lf 10625756967207516225552) (lf 1008911876761583680) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 954875284410613892) (lf 7969714092754625363980) (lf 954875284410613892) (lf 954875284410613892)) (lf 16175177933) (lf 1116985075625295912)))) (node (node (node (node (lf 548875) (lf 98965107064884) (lf 548875) (lf 548875)) (node (lf 2885984291) (lf 9150566961834990714964) (lf 2885984291) (lf 2885984291)) (node (lf 58829979623499) (lf 1044942875085275148) (lf 58829979623499) (lf 58829979623499)) (lf 132507192107241)) (node (node (lf 1155085) (lf 810733701947621404) (lf 1155085) (lf 1155085)) (node (lf 128104984289417) (lf 1103500665357533196) (lf 128104984289417) (lf 128104984289417)) (node (lf 62128917192781) (lf 7674566195271317061658) (lf 62128917192781) (lf 62128917192781)) (lf 210014103650366)) (node (node (lf 10403094675) (lf 126455112319016) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 1103500667773452336) (lf 1466419) (lf 1466419)) (node (lf 16711885013) (lf 1071984266475061296) (lf 16711885013) (lf 16711885013)) (lf 3260721)) (node (node (lf 1286173) (lf 12080463924) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 7674737322161552801800) (lf 1564735) (lf 1564735)) (lf 1013431976446263456) (lf 3408249))) (node (node (node (lf 1335443) (lf 1008911876090232843) (lf 1335443) (lf 1335443)) (node (lf 95119098552483) (lf 131956025983066) (lf 95119098552483) (lf 95119098552483)) (node (lf 42336231399437) (lf 6051252713483388846100) (lf 42336231399437) (lf 42336231399437)) (lf 974931)) (node (node (lf 7527046286980775231620) (lf 954848890023739420) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 33538393350181) (lf 1103472078725873686) (lf 33538393350181) (lf 33538393350181)) (node (lf 1728595) (lf 7305703374689027883040) (lf 1728595) (lf 1728595)) (lf 3244301)) (node (node (lf 117110136283283) (lf 105564659515436) (lf 117110136283283) (lf 117110136283283)) (node (lf 93091568025196665124454420) (lf 1103492972668338246) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610245001371) (lf 1071984267817238596) (lf 122610245001371) (lf 122610245001371)) (lf 3260743)) (node (node (lf 990878240020267148) (lf 8265096208204882935862) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115691323553) (lf 6272559594774731063308) (lf 106115691323553) (lf 106115691323553)) (lf 131407277777063) (lf 3408255))) (node (node (node (lf 10000343173) (lf 15033171979) (lf 10000343173) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 1117019159479009382) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707800064226900869260) (lf 7453250299084138692628) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 958549)) (node (node (lf 1302663) (lf 94569274638376) (lf 1302663) (lf 1302663)) (node (lf 1062946280693858444) (lf 1103475377931894816) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12544308436063486509076) (lf 1044926384021225508) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3162395)) (node (node (lf 12282159251) (lf 7822239241346715402292) (lf 12282159251) (lf 12282159251)) (node (lf 1107989974220161174) (lf 134706148212846) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14832738461) (lf 1071984269159415896) (lf 14832738461) (lf 14832738461)) (lf 3424597)) (node (node (lf 14966595743) (lf 1116992771199942710) (lf 14966595743) (lf 14966595743)) (node (lf 15235342531) (lf 6125012663782550487052) (lf 15235342531) (lf 15235342531)) (lf 136355549880550) (lf 819747500218302504))) (node (node (node (lf 1368199) (lf 92369446043676) (lf 1368199) (lf 1368199)) (node (lf 3288670247) (lf 1103496267042521096) (lf 3288670247) (lf 3288670247)) (node (lf 14027448519) (lf 7674638250666331865110) (lf 14027448519) (lf 14027448519)) (lf 2023607)) (node (node (lf 10805715085) (lf 8043645199630836695080) (lf 10805715085) (lf 10805715085)) (node (lf 91882494582086001678942224) (lf 1103486373450989606) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14161600663) (lf 1071984265803972646) (lf 14161600663) (lf 14161600663)) (lf 3195173)) (node (node (lf 87970997764232) (lf 918833287144243252) (lf 87970997764232) (lf 87970997764232)) (node (lf 1405189058732654632) (lf 7305658325498614562824) (lf 1405189058732654632) (lf 1405189058732654632)) (lf 53332689952801) (lf 3359083)) (node (node (lf 12953329823) (lf 131954281152576) (lf 12953329823) (lf 12953329823)) (node (lf 13893165251) (lf 7010501415318493364236) (lf 13893165251) (lf 13893165251)) (lf 1957999) (lf 11543085067)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864791193073483830) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 126458065109076) (lf 12013838499) (lf 12013838499)) (node (lf 113813212455107) (lf 1044943974596919308) (lf 113813212455107) (lf 113813212455107)) (lf 132507192074417)) (node (node (lf 81000834017446539126980612) (lf 100066027552796) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1044928033423917192) (lf 1103472078591655956) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 132505178595533) (lf 7305676349792728727578) (lf 132505178595533) (lf 132505178595533)) (lf 3260675)) (node (node (lf 12013723795) (lf 1035920280386322472) (lf 12013723795) (lf 12013723795)) (node (lf 12148170915) (lf 1103490773108179006) (lf 12148170915) (lf 12148170915)) (node (lf 2040025) (lf 8781623061066245931070) (lf 2040025) (lf 2040025)) (lf 3178809)) (node (node (lf 18143888187405) (lf 1116991671688314932) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575583) (lf 7969930263337716285448) (lf 12953575583) (lf 12953575583)) (lf 7181459491) (lf 3506553))) (node (node (node (lf 1089541) (lf 12886040640) (lf 1089541) (lf 1089541)) (node (lf 95119098552453) (lf 15033253984) (lf 95119098552453) (lf 95119098552453)) (node (lf 1495237412451287052) (lf 7010483405318030360596) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2007267)) (node (node (lf 253963) (lf 981870487788011548) (lf 253963) (lf 253963)) (node (lf 11068316686594672459788) (lf 1103486372377247766) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14295916739) (lf 7674728328156437577760) (lf 14295916739) (lf 14295916739)) (lf 3244303)) (node (node (lf 14295408773) (lf 119858310889516) (lf 14295408773) (lf 14295408773)) (node (lf 1098977826827436180) (lf 1103512763877933126) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 999920078253801626) (lf 8781587036667273412678) (lf 999920078253801626) (lf 999920078253801626)) (lf 3162443)) (node (node (lf 2214846487) (lf 8855392018564662329398) (lf 2214846487) (lf 2214846487)) (node (lf 106115624206496) (lf 7305577262904345001996) (lf 106115624206496) (lf 106115624206496)) (lf 135805726941351) (lf 756690508365234204))) (node (node (node (lf 11074117765) (lf 16107233392) (lf 11074117765) (lf 11074117765)) (node (lf 100616656707747) (lf 1103463281693196296) (lf 100616656707747) (lf 100616656707747)) (node (lf 1695823) (lf 7674728321559367811092) (lf 1695823) (lf 1695823)) (lf 2007221)) (node (node (lf 1187857) (lf 7822230227550390878248) (lf 1187857) (lf 1187857)) (node (lf 7449485359) (lf 1103500666699710496) (lf 7449485359) (lf 7449485359)) (node (lf 9003002018649834406036) (lf 1044928583178731558) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3375389)) (node (node (lf 1499287) (lf 819754095341912116) (lf 1499287) (lf 1499287)) (node (lf 4362526773) (lf 6124985639985762959368) (lf 4362526773) (lf 4362526773)) (lf 6376087583) (lf 3391835)) (node (node (lf 12819095703) (lf 8265096213702441074752) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 7674539165976971395084) (lf 1613893) (lf 1613893)) (lf 1117024664621465768) (lf 954855489039663144))) (node (node (node (lf 11342520453) (lf 6715389547731715719196) (lf 11342520453) (lf 11342520453)) (node (lf 26940786647049) (lf 1103512759717183496) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972619) (lf 7969849206241004863510) (lf 14966972619) (lf 14966972619)) (lf 1121531563521933528)) (node (node (lf 11879456905) (lf 8265060171711282511912) (lf 11879456905) (lf 11879456905)) (node (lf 97318390276241) (lf 1103500667102363686) (lf 97318390276241) (lf 97318390276241)) (node (lf 1108007568621060294) (lf 8781541985277836836906) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3260711)) (node (node (lf 118757994446984) (lf 954862084163272756) (lf 118757994446984) (lf 118757994446984)) (node (lf 12013887643) (lf 1044928581165465608) (lf 12013887643) (lf 12013887643)) (lf 1585320401457250336) (lf 3506539)) (node (node (lf 12953329821) (lf 116561923440716) (lf 12953329821) (lf 12953329821)) (node (lf 5436399685) (lf 7453232280287582666764) (lf 5436399685) (lf 5436399685)) (lf 110620845065368920025317422) (lf 819754091852234763)))) (node (node (node (node (lf 1335429) (lf 981884783385329718) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 1035944469642133588) (lf 15235080355) (lf 15235080355)) (node (lf 8043708269824413548682) (lf 8781559983183671934988) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 132507057660081)) (node (node (lf 112711552868493) (lf 105563585773596) (lf 112711552868493) (lf 112711552868493)) (node (lf 10994466657705893576714) (lf 1103489670777962516) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 132505178579089) (lf 1044942876024799258) (lf 132505178579089) (lf 132505178579089)) (lf 3482023)) (node (node (lf 1220629) (lf 8264952087519248678956) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 1103512763341062206) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 8781541999571487998020) (lf 1794139) (lf 1794139)) (lf 3244351)) (node (node (lf 10478020865789331144716) (lf 8043645207327418089526) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1581121) (lf 1044953869933281288) (lf 1581121) (lf 1581121)) (lf 1892455) (lf 3391869))) (node (node (node (lf 4630585349) (lf 14228185172) (lf 4630585349) (lf 4630585349)) (node (lf 810742502202319010) (lf 1117015860944126048) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 114912724082829) (lf 8191075026037589147668) (lf 114912724082829) (lf 114912724082829)) (lf 2023635)) (node (node (lf 647215) (lf 9150593952646429409308) (lf 647215) (lf 647215)) (node (lf 95119232770189) (lf 1103500666028621846) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728659) (lf 7674737335355692335136) (lf 1728659) (lf 1728659)) (lf 3178773)) (node (node (lf 1237015) (lf 1008900881645305900) (lf 1237015) (lf 1237015)) (node (lf 4228309015) (lf 1103500669920936016) (lf 4228309015) (lf 4228309015)) (node (lf 14832853205) (lf 1044953874362466378) (lf 14832853205) (lf 14832853205)) (lf 3342667)) (node (node (lf 4228112411) (lf 9150566945342316298294) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 8191020978444014092300) (lf 5033730115) (lf 5033730115)) (lf 9076870068535266394278) (lf 810733704162213916))) (node (node (node (lf 13221798021) (lf 16644137080) (lf 13221798021) (lf 13221798021)) (node (lf 1035920284480454790) (lf 1103472077786349576) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7449747535) (lf 8191291198819703324692) (lf 7449747535) (lf 7449747535)) (lf 8121147447)) (node (node (lf 5435957261) (lf 8855247895680004816936) (lf 5435957261) (lf 5435957261)) (node (lf 4228243495) (lf 1103489671851704356) (lf 4228243495) (lf 4228243495)) (node (lf 14564352199) (lf 8781505954281794551846) (lf 14564352199) (lf 14564352199)) (lf 3490077)) (node (node (lf 14563860629) (lf 7822284277342989189172) (lf 14563860629) (lf 14563860629)) (node (lf 8120705079) (lf 7305586267904576503816) (lf 8120705079) (lf 8120705079)) (lf 15101321423) (lf 3162463)) (node (node (lf 1318945) (lf 119859653066816) (lf 1318945) (lf 1318945)) (node (lf 116561924366530) (lf 7231844329804901122060) (lf 116561924366530) (lf 116561924366530)) (lf 1630363545429098570) (lf 11274616843))) (node (node (node (lf 106507) (lf 774704904928591900) (lf 106507) (lf 106507)) (node (lf 92919941079177) (lf 1103466580496564236) (lf 92919941079177) (lf 92919941079177)) (node (lf 16040845519) (lf 7674737329858134196246) (lf 16040845519) (lf 16040845519)) (lf 2007277)) (node (node (lf 14027202705) (lf 8265096200508301541416) (lf 14027202705) (lf 14027202705)) (node (lf 132503030833297) (lf 1103490771766001706) (lf 132503030833297) (lf 132503030833297)) (node (lf 1108007568620961942) (lf 1044957170749915178) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3195179)) (node (node (lf 10404368998033136959498) (lf 8486484157588052852788) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11946770586) (lf 7305766411889671651336) (lf 11946770586) (lf 11946770586)) (lf 123710025113761) (lf 3457393)) (node (node (lf 123708011454621) (lf 9150593979034708475980) (lf 123708011454621) (lf 123708011454621)) (node (lf 5436399625) (lf 7453250294686092181516) (lf 5436399625) (lf 5436399625)) (lf 16108085454) (lf 954862086109429812))))) (node (node (node (node (node (lf 548869) (lf 12080021515) (lf 548869) (lf 548869)) (node (lf 8265006124671624773776) (lf 9150666036628746534988) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5973352457) (lf 7305703363693911605260) (lf 5973352457) (lf 5973352457)) (lf 202317723713616)) (node (node (lf 1269899) (lf 8043591149838238384156) (lf 1269899) (lf 1269899)) (node (lf 97318121808009) (lf 1103489670241091596) (lf 97318121808009) (lf 97318121808009)) (node (lf 62128917192783) (lf 8781587010278994346006) (lf 62128917192783) (lf 62128917192783)) (lf 210014640652382)) (node (node (lf 1812127763) (lf 123156577386536) (lf 1812127763) (lf 1812127763)) (node (lf 864788446778294416) (lf 1103489672657010736) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 8120901717) (lf 7674737344151785357360) (lf 8120901717) (lf 8120901717)) (lf 3178801)) (node (node (lf 14698143899) (lf 1008905279691817012) (lf 14698143899) (lf 14698143899)) (node (lf 4094074925) (lf 7969876220142187741192) (lf 4094074925) (lf 4094074925)) (lf 1013431976714764496) (lf 3473779))) (node (node (node (lf 1204363) (lf 1035927978913873974) (lf 1204363) (lf 1204363)) (node (lf 29140078370853) (lf 1008926170412744794) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679437) (lf 6272586620770541846548) (lf 1679437) (lf 1679437)) (lf 1085498367650955440)) (node (node (lf 7526974222789667537028) (lf 8043735265026314502172) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1417261) (lf 134705744871444) (lf 1417261) (lf 1417261)) (node (lf 8855446076609906966672) (lf 1044926383752790048) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3293449)) (node (node (lf 10537312403) (lf 100067101294636) (lf 10537312403) (lf 10537312403)) (node (lf 4094074917) (lf 1103503967650562116) (lf 4094074917) (lf 4094074917)) (node (lf 1558295504352788506) (lf 8781587035567761784900) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162439)) (node (node (lf 88521223348365) (lf 112162400469046) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362575921) (lf 5903624713299868942348) (lf 4362575921) (lf 4362575921)) (lf 128108608643239) (lf 3539325))) (node (node (node (lf 4630683653) (lf 14630469643) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 16107044970) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 7453232284685629177876) (lf 114912724033677) (lf 114912724033677)) (lf 1108019663920054450)) (node (node (lf 1695889) (lf 1035913683316555804) (lf 1695889) (lf 1695889)) (node (lf 1062946280693907620) (lf 1103500666297057306) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12544308436063486623812) (lf 8781650066171335786528) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3277079)) (node (node (lf 1252030385236402182) (lf 1116987273641803820) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 135802505322663) (lf 134705745428568) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101304989) (lf 1044957173300052048) (lf 15101304989) (lf 15101304989)) (lf 3342673)) (node (node (lf 10805829787) (lf 12214681654) (lf 10805829787) (lf 10805829787)) (node (lf 15235326147) (lf 1044917586317459468) (lf 15235326147) (lf 15235326147)) (lf 136905372803303) (lf 1116978478555529244))) (node (node (node (lf 581639) (lf 6715371533333206204444) (lf 581639) (lf 581639)) (node (lf 26940786663461) (lf 1103489669972656136) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731143) (lf 7010510428015306260502) (lf 7449731143) (lf 7449731143)) (lf 16712130743)) (node (node (lf 5436088337) (lf 100066832859176) (lf 5436088337) (lf 5436088337)) (node (lf 62126769446957) (lf 134705745002532) (lf 62126769446957) (lf 62126769446957)) (node (lf 16577667271) (lf 1044949473899970598) (lf 16577667271) (lf 16577667271)) (lf 3277089)) (node (node (lf 14563942549) (lf 9150449850652492824628) (lf 14563942549) (lf 14563942549)) (node (lf 8120705065) (lf 1044923083607244808) (lf 8120705065) (lf 8120705065)) (lf 1843297) (lf 3490145)) (node (node (lf 10625756967207516209168) (lf 9150593972437638709312) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 116561924366468) (lf 8191075021639542636556) (lf 116561924366468) (lf 116561924366468)) (lf 16175177901) (lf 810742500255236140)))) (node (node (node (node (lf 286739) (lf 1080962875676033076) (lf 286739) (lf 286739)) (node (lf 2886000675) (lf 123159530176596) (lf 2886000675) (lf 2886000675)) (node (lf 99739700883462732043010058) (lf 7453376395475658784780) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 132507192107217)) (node (node (lf 42334217805837) (lf 9150395794262824747036) (lf 42334217805837) (lf 42334217805837)) (node (lf 792726454291169416) (lf 134705744805900) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7584096337) (lf 8191075029336124031002) (lf 7584096337) (lf 7584096337)) (lf 3187075)) (node (node (lf 12013707411) (lf 11275157544) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 134705745100848) (lf 3691421747) (lf 3691421747)) (node (lf 1777877) (lf 7674737351848366751806) (lf 1777877) (lf 1777877)) (lf 3309873)) (node (node (lf 18143888236565) (lf 131953475846196) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362592311) (lf 7969885227341442498568) (lf 4362592311) (lf 4362592311)) (lf 1013430876934635680) (lf 3424633))) (node (node (node (lf 1597587) (lf 12885426183) (lf 1597587) (lf 1597587)) (node (lf 99517145063587) (lf 136354072559706) (lf 99517145063587) (lf 99517145063587)) (node (lf 44535388872717) (lf 6125039689778361270292) (lf 44535388872717) (lf 44535388872717)) (lf 811091)) (node (node (lf 139275) (lf 8855392004271011168284) (lf 139275) (lf 139275)) (node (lf 26941055082509) (lf 1103473178237517846) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 7969786161343779700768) (lf 6107603027) (lf 6107603027)) (lf 3293453)) (node (node (lf 12147990677) (lf 9150449846254446313516) (lf 12147990677) (lf 12147990677)) (node (lf 99517816152213) (lf 1103496271203270726) (lf 99517816152213) (lf 99517816152213)) (node (lf 120410684874907) (lf 7674755370644922777670) (lf 120410684874907) (lf 120410684874907)) (lf 3293511)) (node (node (lf 990879889489035404) (lf 116560447045686) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 106115624206496) (lf 6493920523659648335884) (lf 106115624206496) (lf 106115624206496)) (lf 128108608413863) (lf 3441023))) (node (node (node (lf 11074084997) (lf 15436144742) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120682653817520134) (lf 9150666050922397696102) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8707854109071898132620) (lf 7010555462912068419604) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 958517)) (node (node (lf 1695879) (lf 774711501998358568) (lf 1695879) (lf 1695879)) (node (lf 3288719403) (lf 1103489671583268896) (lf 3288719403) (lf 3288719403)) (node (lf 117112149942421) (lf 7453250307880231714852) (lf 117112149942421) (lf 117112149942421)) (lf 3195163)) (node (node (lf 1237139) (lf 8043600170231632674868) (lf 1237139) (lf 1237139)) (node (lf 1107986125593821334) (lf 5460866824533992112136) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8265136760400524181660) (lf 1071984269562069086) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3473749)) (node (node (lf 10671579287) (lf 9150666024534118629430) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 6272586616372495335436) (lf 14161633475) (lf 14161633475)) (lf 1117024664621465768) (lf 819747494782369803))) (node (node (node (lf 1630343) (lf 756690506419077148) (lf 1630343) (lf 1630343)) (node (lf 26940786663433) (lf 1103500665089097736) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966989007) (lf 7969786155846221561878) (lf 14966989007) (lf 14966989007)) (lf 2039929)) (node (node (lf 11879456909) (lf 8265006128515753967656) (lf 11879456909) (lf 11879456909)) (node (lf 91882494649641645491191824) (lf 1103489671985922086) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14966907031) (lf 7305703380186586021930) (lf 14966907031) (lf 14966907031)) (lf 3162407)) (node (node (lf 972865490509791368) (lf 9150503893848021368884) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12819259563) (lf 7453232278088559411208) (lf 12819259563) (lf 12819259563)) (lf 53332287299617) (lf 3391851)) (node (node (lf 15100813471) (lf 136352327729216) (lf 15100813471) (lf 15100813471)) (node (lf 15503777987) (lf 7453223273088327909388) (lf 15503777987) (lf 15503777987)) (lf 7584211051) (lf 11543863340)))) (node (node (node (node (lf 1106053) (lf 864791188308672523) (lf 1106053) (lf 1106053)) (node (lf 15235063971) (lf 14227947604) (lf 15235063971) (lf 15235063971)) (node (lf 120410416455883) (lf 8781541968785162420236) (lf 120410416455883) (lf 120410416455883)) (lf 132507191877809)) (node (node (lf 86321394720901) (lf 819740901202378780) (lf 86321394720901) (lf 86321394720901)) (node (lf 1044931881915957384) (lf 1103473178103300116) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 132506252353743) (lf 7453250302382673575962) (lf 132506252353743) (lf 132506252353743)) (lf 3318163)) (node (node (lf 12013756563) (lf 7084360466799689891884) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 1103496270666399806) (lf 12148170899) (lf 12148170899)) (node (lf 15101272277) (lf 7674737355146901635140) (lf 15101272277) (lf 15101272277)) (lf 3277113)) (node (node (lf 33537319477269) (lf 9150666023434607001652) (lf 33537319477269) (lf 33537319477269)) (node (lf 106115691372703) (lf 8191291192222633558024) (lf 106115691372703) (lf 106115691372703)) (lf 15504007363) (lf 3187075))) (node (node (node (lf 872488965) (lf 1116998269764829248) (lf 872488965) (lf 872488965)) (node (lf 99517145063557) (lf 131956428636256) (lf 99517145063557) (lf 99517145063557)) (node (lf 1495239061920055308) (lf 7231844334202947633172) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 2007251)) (node (node (lf 385035) (lf 9150566931048665137180) (lf 385035) (lf 385035)) (node (lf 97318390292645) (lf 1103489670912180246) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916691) (lf 7969876233336327274528) (lf 14295916691) (lf 14295916691)) (lf 3260687)) (node (node (lf 14295670933) (lf 981879283881033772) (lf 14295670933) (lf 14295670933)) (node (lf 134152566636692) (lf 1103496271471706186) (lf 134152566636692) (lf 134152566636692)) (node (lf 990912328639266970) (lf 1044953874094030918) (lf 990912328639266970) (lf 990912328639266970)) (lf 3195211)) (node (node (lf 4228128799) (lf 9150539923744552026166) (lf 4228128799) (lf 4228128799)) (node (lf 12953452704) (lf 7453151215494289850380) (lf 12953452704) (lf 12953452704)) (lf 131407143297191) (lf 774704900767711243))) (node (node (node (lf 13221601413) (lf 16107044875) (lf 13221601413) (lf 13221601413)) (node (lf 127005875314855) (lf 1103464381204840456) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436465227) (lf 7674737328758622568468) (lf 5436465227) (lf 5436465227)) (lf 2023543)) (node (node (lf 1140957193) (lf 8043591156435308150824) (lf 1140957193) (lf 1140957193)) (node (lf 3154468903) (lf 134705744969760) (lf 3154468903) (lf 3154468903)) (node (lf 9002984002601856041108) (lf 7453277330577507614758) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3391773)) (node (node (lf 12282159251) (lf 8855256909476329340980) (lf 12282159251) (lf 12282159251)) (node (lf 3691421737) (lf 7231790284410349322248) (lf 3691421737) (lf 3691421737)) (lf 12913153249393756454942) (lf 3440987)) (node (node (lf 14966579351) (lf 116561118134336) (lf 14966579351) (lf 14966579351)) (node (lf 5704884293) (lf 8781343810401557757964) (lf 5704884293) (lf 5704884293)) (lf 136355549880488) (lf 981877086803935272))) (node (node (node (lf 11342585993) (lf 7084324429206577840156) (lf 11342585993) (lf 11342585993)) (node (lf 2751766537) (lf 666609718516678668) (lf 2751766537) (lf 2751766537)) (node (lf 16040714443) (lf 8781505945485701529622) (lf 16040714443) (lf 16040714443)) (lf 136905708437736)) (node (node (lf 14026940553) (lf 112161460944936) (lf 14026940553) (lf 14026940553)) (node (lf 132503030833321) (lf 134705745018918) (lf 132503030833321) (lf 132503030833321)) (node (lf 999917878626533526) (lf 7674755355251759988778) (lf 999917878626533526) (lf 999917878626533526)) (lf 3309863)) (node (node (lf 118757994430600) (lf 9150539922645040398388) (lf 118757994430600) (lf 118757994430600)) (node (lf 12752142506) (lf 8781415865796572561416) (lf 12752142506) (lf 12752142506)) (lf 1585320401054597152) (lf 3285391)) (node (node (lf 15100813469) (lf 119860458373196) (lf 15100813469) (lf 15100813469)) (node (lf 5973270597) (lf 1044926382410612748) (lf 5973270597) (lf 5973270597)) (lf 132507192058063) (lf 864790093561856052)))) (node (node (node (node (lf 1597573) (lf 1008906381149601846) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 1080980466318524500) (lf 12013887651) (lf 12013887651)) (node (lf 927853687049044106) (lf 7969930265536739541004) (lf 927853687049044106) (lf 927853687049044106)) (lf 132506789224625)) (node (node (lf 95118293049477) (lf 864776897476165660) (lf 95118293049477) (lf 95118293049477)) (node (lf 90068884478223274941366282) (lf 1103490770289606676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 132506252353681) (lf 7453376403172240179226) (lf 132506252353681) (lf 132506252353681)) (lf 3178761)) (node (node (lf 46732801122323) (lf 98967589650476) (lf 46732801122323) (lf 46732801122323)) (node (lf 1466531) (lf 1103490773510832196) (lf 1466531) (lf 1466531)) (node (lf 52232909840411) (lf 1044946177378304068) (lf 52232909840411) (lf 52232909840411)) (lf 3309887)) (node (node (lf 10478020867438799912972) (lf 8265006136212335362102) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 4362592317) (lf 1044957168468213768) (lf 4362592317) (lf 4362592317)) (lf 56631493189671) (lf 3416479))) (node (node (node (lf 1409392645) (lf 14228217940) (lf 1409392645) (lf 1409392645)) (node (lf 774711505958748292) (lf 9150666047623862812768) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 112713566560397) (lf 1044923084412551188) (lf 112713566560397) (lf 112713566560397)) (lf 2023603)) (node (node (lf 81605370723245044590002182) (lf 126454307012636) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390243469) (lf 134705744887830) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569923) (lf 7969885240535582031904) (lf 14698569923) (lf 14698569923)) (lf 3227925)) (node (node (lf 10256632915856606773254) (lf 126455380754476) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3691307031) (lf 1103503968455868496) (lf 3691307031) (lf 3691307031)) (node (lf 14832853197) (lf 1044957172897398858) (lf 14832853197) (lf 14832853197)) (lf 3375437)) (node (node (lf 6375596059) (lf 123157516910646) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 1044916486805815308) (lf 5033746499) (lf 5033746499)) (lf 8781695141208057757862) (lf 819740903148535836))) (node (node (node (lf 1105927) (lf 1117019160485757030) (lf 1105927) (lf 1105927)) (node (lf 8486322021408760414342) (lf 1103473177297993736) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5302214727) (lf 7305631311597431685142) (lf 5302214727) (lf 5302214727)) (lf 974951)) (node (node (lf 2214731785) (lf 9150395800859894513704) (lf 2214731785) (lf 2214731785)) (node (lf 7449468967) (lf 1103490771363348516) (lf 7449468967) (lf 7449468967)) (node (lf 14564352151) (lf 1044942876830105638) (lf 14564352151) (lf 14564352151)) (lf 3522845)) (node (node (lf 10805764233) (lf 8043645206227906461748) (lf 10805764233) (lf 10805764233)) (node (lf 8120623145) (lf 1044917586049024008) (lf 8120623145) (lf 8120623145)) (lf 15101321375) (lf 3318163)) (node (node (lf 53330676293661) (lf 981890278997311552) (lf 53330676293661) (lf 53330676293661)) (node (lf 954875284410613892) (lf 7305631306099873546252) (lf 954875284410613892) (lf 954875284410613892)) (lf 1630363545429098538) (lf 1035920282600914984))) (node (node (node (lf 221195) (lf 9150359765465805717532) (lf 221195) (lf 221195)) (node (lf 128104447402149) (lf 1103469879031496716) (lf 128104447402149) (lf 128104447402149)) (node (lf 8781650092566125297862) (lf 7969885235038023893014) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2007261)) (node (node (lf 7674638256168252833928) (lf 116559507521576) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 106114751733905) (lf 1103496269324222506) (lf 106114751733905) (lf 106114751733905)) (node (lf 1108007568218308758) (lf 1071984266072408106) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3309867)) (node (node (lf 10671595675) (lf 981883681927544884) (lf 10671595675) (lf 10671595675)) (node (lf 104465551409306) (lf 7674701293364533772296) (lf 104465551409306) (lf 104465551409306)) (lf 123709890961617) (lf 3482023)) (node (node (lf 12953329809) (lf 126457528238156) (lf 12953329809) (lf 12953329809)) (node (lf 5973270537) (lf 7674611223571009454092) (lf 5973270537) (lf 5973270537)) (lf 131957436235982) (lf 981883683873701940))))))
set_option maxRecDepth 524288 in
private def p30330 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x246c49c836312553aee0e480d29d73084411f4eb78c3e03d414083b306153ad60af84f89d4f11e42e246f7820e3a9a0a1c6f70ebe1b240a141db82a6076a35bc5c900f102fe35b80be9d6703d4011801d1d553ac607e8e469d5f03f4756c46f01a538fe71f80949d570a3403c45d18c3e1742754c08302913a9e1a0813e9d4b034c07780f9035d1cde07d80d28d6702fc39b86b29ce339c40f24e259c4a02fa751c2d71c053a862b681e49d3f03f474e47378f321cda74ec08901a5108604584209d370bf40694e99867e052274bc5130b1d109604584249d2b01b40694e9384060ed2747c1bd00fe3a3a748c3411c193a3e083834102911e062ec87809d1b00dc04a4e8b8116034a744c0ed01a51aee35d80be9d0f0ce40a446b18d6202fa122c24504991e0e3cf87830c613a1630f830a9d070184135803b00e53a06351870a9cff037c13782d11c1938c61d282f09c1b0184718875f0dee092c00780051c1938c603086a70d9238c2712ce2504a139f630f8308860f0a9c18346ff8ebe1bfa73dc21305911cc639087309c7f38fc05f4e798d6602fa70dce1b03c139de06283069ceb1a8c356429d81020a72739c06101be06d40f0813f1ce3389c3724e6f8a021622736c069009a03d403c4e6b8cb2154c6d84e4b810a03bc15f8e4a8e8f080c2c746998d321d1a734c1dd0765390672084fe9ccf0e341d94e658bda1712731c4ab0ae51d563cf87548f1f1e443c746b98d7202fa3a5c79f0e95398623d84fe9cbf11ec2fe4e5d89321892523c5f1148d37ee0768dfa9cb7184c2fe47a98f561ea43ce4e59820e052272bc47101a5395623e85649c7703ac71d46fb8f2e1bea729c7890de5386e37286a38f121a8a6ffc06504de386a0a0c06302811c260ec84fe8dfb1bf438482ec8d571e643554d679bfe0bb23c0c6310cf6359c3c04e519c9a1a2a727c64b0f3a393633d8d670f511e863d0867a9c9701540524e35810201941078e35053e1bc4724c7990df9391e23680d29c4b38943794e4583fa0eda721c0651c6939060b084f49c7f1ac43cb86a89c7b036c15782ec9c77021402580a48d3302fc34c86ba8d6b1ad405f472b8f121caa71cc6f70ebe1cba71bc2bd048538d6107824c9c670efc1f546c5806e035c6fe414980c60522349c0bf0d6a1a4c362814780c6051a347c06301c209e405f86b10d6a1a3c349869f0d8a38c60398003027d360e0278d829c47388c05f4e2f81220ba4716c6ab0e131e643844e2b811638a623580d29c4f1e243624e258f121ad2711c6b90e1f0bbc34bc6970e1d37ee04281a71bf53886031832b06d204fc38a86c18f2e1b02708c0631c21387e031803b01be37f603980bf1bfa1a7a0a4c0bf0d6a1a4c36281488da71ddc3694e0983ea0eda377ce090ddd38760dd813e9c3700e40394e1987520ba270bc7970ddd1b3e3cc86ce8e4f1e5c3934e1581ca0784709c0bf1bfa1b82708c1071c1f02fc35a86930d8a0502363c6c70eee1bd2706c13f00e6382e3608e098f2e1a7a6cac08b1b291bae031813e84531bac106832b008a08a2703c6970ded38163d6876f8f3e1dba122c6f7017e1a5c35c423d847a00741224e03841e092a700c2e91bff02fc3838dfd8f2e1ac26fdc053014937e6036821104b51df6304869d8d3a1df26fbc6590d1235666ac86709beb01446bb4df384060eda6d8c509091e36c26f8c21b043a191a0fcc54d03f137be32986829bdb07fc0694deb80ee05d26f4c155069d35c632d86708f3b1964345469b8d361e746b84de78ce2192c6ec878c9bcb04bc6e6c6551b99378e0ee83b68f371e6c33d4de18b960c1a6efcddb0ae1373618883328aeb19ec2ba8dcd0f3937762b98ddb8ec6376634d879d0cf519e6328866d0cf119d632886749baf19643384dd59b2e00ca6e9c6610d1537462b88dcf8e9637363cf87629b97194c258850f0a9604c426a4dc98ca60c4c09b83329b8f14fc3414dc58cca14546e1c6510cf11e163c286309b83127431246d98db21d363c8874c9b7f03ec1db4dbd8ca2171c33186768e931d243a9c7ab0ea536ee3a987ab0f1519d62e386749b7303e41834db786f20dec18f82a48e231e443884db5860a034a6d9c54d013607ec0d541f983f2026c0d54db18ce236be2b884ab8f1e1e443b244a18942031c2554215842a084c1be4dad86fa36ae0448213054913f61e484fc9b53022c23983c908490cc632a83309b4f1bbc3cb87068e371e5c38d4da587f62e426d1c72d1b431ddc3634d9f86260cc26cec08906f9366e0e685649b33032c06780329b2f085410b86469b2b11d42124d938c42364623e80d29b1f1514227475d8f2e1d726c6c54508a5362e2f486829b1315f46c3c46f0951361603480f5050e01e26c1c069051601e26c0c129046200ca27ec08b08e6107227bc4fd0c7a13da2c1c5830d0535fe27c84f70cd235f26b9c08b078635ca6bec46d1af701bc1e083f29af311b42544d7780d203dc03c4d7588de15926b9c43908d610726b7c5e91add35c6325867a9adf18dc6b6c54d0d0535ae20685211ad319ec3a98d678f561e6a6b2c67b0e061dfc3d14d638c6e35862f485450d05357e322863d04ae0d3a6aec6450c7a073c0e8834c9ab716dc6a84d598f16355e3d587a89aab04640c54d53896a12dc0194d518432098a338c64b0ce127f6245848f13f9) (ReplayFast.packedGroup 6 0x6727d8c5df071a3ebe14d83769f5b1d6c3d987590eda17bc2ee862b8c561a1a7d5c39306320dda7d4c54d014606ba7d3cfa7076d39a61c68e689f1f080c2a18f8e9f4f3b6c2c74fa5809a01e27d1c7670f653e861eb84309f3f04bc1994f9d8a861a0a7cdc54309a53e6625c85329f2f17bc34446d78dae1d8a7cac76d1eb53cce3ba87451e653e4e25984d29f230f241f94f8f8b1e16241db8f8d9db60eca7c5c64d1f0613321f3c05b07c10f761ee801f07cd3e262478f878d2a1a743054f8581e202a221fc43f07860f7a7c1c7510f0d3e063328dc29eff1d0c2194f7d8aa615ca7bdc53d096613527bcc78d1bad3dde189837c9e7b028c79e4f7586260cca2f0c79b0ec217827b9c1551ee319b427f4f6f86223d8a7b6c66d06993dae25884d69ed31a543b685e29ecf12c426a4f6586220cd27b1c66d1ec305541a64f5f8caa1a0a7aec4c90ea21e543384f5b8bde17827acc6390d053d5e0fe83b29eab15047a84f538cda055428784f89ea3060c29945258aa614927a7cf251e9b12bc7a5c7571e931d342644f478a0a375a7a2c301076d3d0e1198eec9e831d843cd4f3f8a0a1324263811d07aa3cf60d7845303ba12042bb4f3b896614c279cc6330d0539be0ee8e6e9e6f18dc34141fb83f607ac0694f358e0a0aca799c08300fa122c2194f3185f60eda797c2fb07693cb618983769e570bec3124f29810601f424684329e4f07741da419b83be066a792c4af0a4d1b6e3a186da9e470194397872b1c0e1ad4005824c9d13020c23186b08ed7021474446318a7e14da2d1c5a30ed618c2048c1e10dc60242790c057014d3636210842507863632602c2d505c2301278fc1cd01f63ab278ec0630f22368c3754f1b807e018c06c8f17027e3c6636086a89e2f06540484f1585a60e941c84f138caa0902788c2d3074a1ae438f83909e1f036c21680430f4d303e60e85a1181d3c3602580a69e17158425c85309cfb0a2473e4f09867a1baa783ced706113c1604886e303c53bce07a80511de53c0e1d281b71bfd3c060e083410dd53bfe27281768dfb0aa410686fc89a3016c2684efd8c360a5277dc5491bdd3be62a5868287970f341e586469def0f141ef4ef588da0fca779c28d00f13bc61058e830dde092a777c47b07e53bb618883309da304147684ca181fa3a1264fcca10b42327a775c06b03aa034a774c33f0dd53b9e00c80789dcb1bd46d081469d7701ac75d461d8c3a1a0a771c5490d053b861cd831906f93b7e2f382ca9dbb0e540694edb83b23aba76cc1d91b213b5e2f286829dab00e403946e38d561b8a769c04f00f13b46022832b02493b3e1e283e29d9b00dc0c88dfe9d970cfc70e4ec98a921352763c46d09453ac630c86829d570f041ef4e8f80620f82746cd97047d39fe32886828d7b1b0435e44d189a20f8a71fcd97048538d6391867a8dfb0b3c37e829e822b00b408a8333048538ce07580788d9b041c0d986a90d9a05ea718c0f1088e02a21e3c3c107c50f161e383c50c8d0b0e16186829c5f01cc7058e1c9c4b1a8c0394e1f9c9a1a1a6d2c7670ae11eae06d8041055e1eaa6cece070d4e01ca1a8c4310e8a1e1a1a4c3490c7e0d426c0c01f1d8d1eae03e8e2e8f4f01f471f424580ca09123d2c0651c491e8e0da8e1e8f3f04cc6c0479985a638c23cbc2dd1d1d1e462308e328f13021c6ce413f836a04fa35bc0690d6d1e160378eaa8eff01bc7584779836a39fa3bbc07d1d191dce16b8e348ed3101c6d2407380c201ca0bdc07f02f5092e032824a812b01f404a429f81020a7a0bec07f02f9024603e80908823020c20843eb80ce0faa127c065049d094e0328252849b0194126425180ca09420a2c0630289103e041840e812701f4049432d8c9e0cb2266c64d0999132e32684ca8993193426442a181020a82209c0830825131e32684c68e831e443c247358f3e1d0236bc79f0dad1a463c486908d7f1e2435f46b18f2e1ac2392c7970e691c8e39287228e0b1c9438246df8e4a1b7a3b3c7690ecd1d6e3b4875a8ea31da43a847458ed21d1236ec7690db91db63bf87728ed71dfc3b547438efe1d0a399c77f0e651d863d5876c8e431c843b0475f8ebe1de238cc75f0e311c5e3bb87168dcf1ddc37346ed8f321bb233dc7a70cf51e1e3d2867a8d2b1e8c33d46318f0e18c200ac69500291a4634880149bff037c0308dfe9d4701947514e1d820e018c70e4d7981ee35e26c4c0fb1b111076045841c815b021405640a9810a02a219ac6550669356e0368d5a84b701b412d441f8116107a211c08b0845098e036826284bf01b412f425d80da0972130c06d04c10a9604482a489ab194c26a43f380de0fca053c085014d029604280a48157021405544db8ca6136a26bc65309ad134e32984d289b3194c26c43338caa0cca19bc655066d19de32886769aab021c6aa418b810e062a33ac6630ce9367e32a8d9e9c3703dc6c14d5180da35426ffce1b00e51c0e3bf87028def03846ff46f386761bca0dec1bd00ca1bda763c03104853b162c284a89d871594701c4b90a6d1c7e3af871e8de70b7403281bd07221bcc7014e0d83761c7619f8e0c8de71bcc3c4871c8e7b1c8439e46cd8f2e1b3209fc103027d3b0604381d31d5d3afe017801b07c53af60b484f89c43040c710407980d201e26c2c10d006524e60278d849257)) (q (ReplayFast.packedGroup 6 0x32945b7827521dd324e4038f331072215c213807f00fa020423a841f084200c400f83c3079214b41528bcf192632547c283f51931444e2c98f68a22316842e28850a21f20e442b84270bd544361c3910b8fda215e2f388569e673ccc4035109891a15c2799cf3310a5441e28b8586a20b18fc1bb510385e60ed23dbc389070e1eda880c51321f3080c2c44f33a1f23ccc41c50ff83fa40b287ec18321b143ee3278f409eff3dfc34a48398c9e20e42f485e50fda215c42983871e8243e604180811eb543de18c834aa1eb0b8c1db50f3805a006c1204d9d8422097a059c33f21cd00e619f8271020600e405986eb017602c46ce8250816700e413886c91b42381c3528251016601ca878c645069d43be01c8f02a1db0c4c1bc50eb84f637e2874c4770bf5439e10582690495439623e90e383b21592854c38907162492845c3fd215141f61be82b71b591da683e8b990ed22e7283ed08b20f943861b388f6a1bf082c16e824a9e1b03ac78650dd85120adc86dc213047d436625985328b3316640194d598cb2356434350d78a0a379a86ac5ab1ddd434e10c82a4a1a3037c03950cf88ea14b42b250cd90da21ec1138888a19700e40708072a19319a42dd50c783aa0e6a862c21104c537c631d86350c820a0c6f8825ca187015c05250538b42414a860c54d035d42fe2a484d8a17b12bc26350bb895a13fa841c20b210542e66ed8576a16f14b40c550b580de01ac859c637216318cc27f50af836a0394707409181b202426d1cda307d52fd603e808317e91ed63ea87b502421f2a856c06b00de13dc06780cd1ef61592855c1c3028142a668d84031a65429e0e085c2a14b01bc59950a38a7e113a850c2df05ae33d284fc06f002e008c7898ade8127065406c8092a13b3f2c303509b8042005c28b813aa1330d043bc4699855e0252248c6990921425e32290958c7e13fa849c0e104de0b443588e0f0d3e000c0394d379a36101469b509187f20ffc695508f965e42362018b1ea1170ffc1fe8d42a113083c1224e4385ae390a778c26b1de13fa63368fe8a10f2e441fb8b8aa10b00441f5508384ce4162840c025002e41fe32983e2a0fb34cc2038d36a0f71cb43958da10d6a00240a050798c8218ec27d50778c36175a2e1c2dd1d2116fe2e1863b0b7d41d65d381b5174541ce32c8686a0e317a40518452a0db033c012906c9c2306ec708506d8bca107a40fd06d103d41be08e81dd02d9314e29f8f5e96af01bc5ab8b5987fa100c6294b5780de01a45ac83f516ad41b62478828a0d7009400b83e2973f0ff45cf4b6d80de01b403483fb080e2db2833c0cf019a01bc03590670ac941a6037806b096213ea833c4b909f5050e0a18252a0cb033c06184a31b8e033c06184a90bca128a670c06f00da01ac640833f19c136963458da50f65418e3338676a0c301b40358311069d417e78982caa0bb007412d4f15836e3c5282dc3a104da0bc282cc2d10489088e32086450445415e18c8378a0ab082c829c2df049941466cc83f2a09f16bc7f0504d818e18023afc0f9075a081c2bd81728e7737c412d45f5882217d43af873aa09702946b680a8a093147c0be504780c6070c35c504581da068c05250438382040c784504189760f44323503f818603041e1805b006540f629f84171e1540ee32a8d8aa073081424d858aa06f144c2c341fb893607ec816503580da097401480d2a067164c4ff5031896219b4323502f82aa19b4815502d8a8e162a815c4b90a623e4427f502983963a727d6c5531f5a18bc31685dd1c0a1a1a7d6c5531f5a409221bc6950e8610da813c66d09e940962a98520a04717a405182c8a043015c056501f806e1e9a80ec38b1bb1406e322833099bb05941db4813867e33723e4c81302421f222d1c2490b453b3624586069b8706cc766451b8a36370a80cc5111f0130c62a28c30a02f0c046f9501584060eca809c54d089d40462f6868898631794618500f810a022417d8c8aa01302140439008a01b150c2858f66a01719ec36f819c9863022c0428499089d309e0448c27201606440c98c30a017309c0428089175a063c5ec50098a8e07f40d55007895e1322802c03700e5400e34a869d0c0d322e2f382c8984f02140448087179e322c0ca8c26a0033d042ef4e4d9c9a1a227ffc5511c9d3fc625785531ad52f6e7f88c3503262f6a7fec939076d3fee2a985229c07022c0438e029ff307d41d94ff783ee06aa5eac195031e2f527fac4af1fe73d243d04f839f06131a7f8c18f03222ec27f7c21904b93fb613d8eb89fd7084413d825c9fd3055425884d309f213ec23c8d7a9fcf17cc6ec87ad1fa93f9610f82210c8d3f8e04082cf0d713f86108827f04b93f7e07e84a69fbb118c1df85a107d53f6e20f84251fb314fc7cc4fd7810611843584d2982660cda65ccd290ad215bc65c4d299a5215b465b4fd58cbe1a227e9c0f90396034a66cc0f9039a034a5bdcfd316f609c466c4fd384da09e45b847a98f521e2a7e4c06b1f913f4625c8f509f9f3a74069808706f93f363048fcb8d3a1e4a7e4c06f09ed3f1e07d80ed17713f160718e829f87040c0838ba49c1f018c7074fc180ba00ca7dfc5970cd6191a7dec2f90bd23eee04e82c89f73031c7dbc25d1f6b007403c4fb38c0a0bc27c8c4731f211a4e0da86928db70e2c04784370db6) (ReplayFast.packedGroup 6 0x1d2c3b784c70c5e178a66dc96319af0e144444cd199a20e241c0889a99a322141c2895c999f22341c289648db3048466586d90999332e0ef819899730d6450d416f80f205ba65ac35911291b5e09086d6995327bc652c3591341327e447835d1101326617d83b08daf077c2bb86d7033130ce09081df18660e8461a4c97821a04ea64ac359112d324e0e3820699230b743d34c47830a14bc29f84170832022c21382a703120dcc15186830ca22a945ff803301aa00d462380fd01f603dc24e8c5d859a17f411a85d715ae2c6c5a58a8f161e29cc5a681b905a60184626c4690f4d311e328845300ba0b3407c82fd05ea175c60ecad7169615b45a04aa58c6601ac03784fe95372a9454d8a9d152e2a7c52a81c500860b7423280d70f4d306e0908c1990820d6440d4c0f954a2a8454d8a9714aa116c06e81c505ba407a0c2c53f082e1064050809d03092ffe0c380d2907720043e18c03107506165ff8021030a3a72605c363118930261b188c897ff2ffc3414c038c9a0e24090900a98030d644d14bff81160a8c85a803297db14045f685690ade32e42628c3c97db2fb4691856b19692fee1ae87f297f337647bc4bf3839e13fa5f8cf411eb52fb62628c5d0ad630ea2fac4630be92fae06c8f0497b309c47064115821604525ebc67d20bd2f4e169905a8e3b09c438e4bd181d23eca5e7c50f1fd12f360728e189797070c78e4b738902422a34cc0410d312dbe8488d3696a317bc7d641bf837e412242bc6532061214e07e8e7c90a300fc78b484d83823c223ccc0e50f311e460338790908f150460748398a7a43f23f6c05d21b91ede0e990ce8f0b074c85b4777a01a42b2049c03f01251cfe2a690708d6f0e3c6e9460f83b20e6a306c5411fa104fe031813e8bd703d43c2429381ae1dda05ac5a71be102b60258e328153179c2f28097015a031c05580a917ea007c21140ad8bce179404b8421083e2fd400f80ac812f2da4623407b9e66201c887809700fe01f404180b517a602045fe807b18320dcc6058293010601f43068c1a85271a1460e41a18b920fca05ac8071e6620e421388570bd6201c7998857012e20e421386810cfa01f404080b5018e2da435b40b5900e3ccc03d8857012e20e4213868100fa020405a860f0e7e11ac23b847317fe2fec0d08beb05260ff45a841a180fa02045ff807f179e30041958bad03422f642c587ec8e7f025c040807d0d02201c41c842700f63ccc42b80b50c1e19f435bc41f07860f245fc8bfb0d6e3ac460146b780fa02041fa8bfe8c1f01fc03e90d301d611dc23982a50062088421181830a662f345eb8bd10c7a4442075c421083e0f3c7a840b5900e3ccc42b87b7100e20e4327808300fa02d407584811efd03ae403809700fa020441c842717fe03ac00f841f08e62fec1fe8b51009e01345f5832b175903ae04b807d01022ffc4038f3310ae01fc5e78839084e1a0407580d108ee11cc5fd83fd16a20a4c5f5832b175a04340b4818b027614bc20d83e109a50a4e11e828b050e189a075c07d01022ffc20f83c307922fe41fa8bfa816b201c799885710a620e421386810cfa020c03e808121a62de407584810c1e3ac42358433083e1cfc1e480b481d7201c799885710a603ac8698839084e0a94018841f08ee11cc35b80830102186c2df82928d6f020c04086270d6e0a4e42890fb015d03ae0758f3310ae0a92075c8071e6601ec42b90d3012e20e4213807f00fa00c4109841f08ee03ac5f98bf117960dcc3428bec81d7201c5b787dd1dfa0a3a05ac5bf0ec22144057c5930bc5025e4038f3300f620e42138c0910ae17ac05780f10d0203b42c580eb01de215c41c84270106020405a8097052633e467b8ca90fdb15b4426429390a6434c152803104264434149452780fe020c04087530ec2178c423862f0a4d02d60418081204202b400e82a519e22dcc2018cf6815f215c41c80af070e1fb2057c4270152015402580ab031a193c0578001016a01fc041807d0102325467c8c97199e2dcc0d18b6f195201cc35286e703c615b47bf4c0f830614d2604c8071e6601ec41c84271812031c210841f003e215c5b488071072109c5fa80ac981320e42138857015602a400e801f08460a945fac68117df060c5f0c5330c8a0df25b7c2270fd92da60638833854a00c420f407b90a6201c799910d0c9e01f40408c9300f620cc112867b1e6a442a419c0810106333c03e8bfd1072215c2138b69015a014c4194b698106020403f8c9700fa2ff40d288338656313203dcc93100e3ccc887910d10ae020c03e90d300f60a9400e803104260a4c30d80ef18350a4e063807f010601f45b48bf517a62fbc604837304ce20cc3ee80f305261724306885107e6303a5b4c0c71072109c03f808301d602b45b78c9116d21f7414985c90c1a21441f98c9e96df06941b98b6e80f7201c799885721a6324c887808300fa32645f0807b047a329460d4be180fa020c30d8c1a80f701f40418bef00fe2f4c0e98bf500f6302413387dd194a0a4c0348d910c4e11bc74e4833810601f46058c0917c20ed41d28832994b01f404185c90c1a21442f98c1c993320e464ac427188f02a45bcc01d05492dbe0c6808303462dbc5b487dd0c9e020c04082930b92444c4284b6996f22da41378cd096f3099c1358b7896df332c66d8c4719ae))) (q (q (ReplayFast.packedGroup 6 0xe6a432c32106f2355408989630dae13fc6598864920f25fc4c38995095e141481287498e92131a436c2b908a616a41518da9011600cc0c5805b00a20bdc73f86830c4218e431986350ba60de42e2839b068a05b236bc4bd02ae3dc21b7c5f31bed076e1b18a3082df19646dd40dd80ba0f8a024c05f0b52022c2138425004a05bc0ed82b905fa0adc17b8e9b20620dbc21d80dd120e01241cc886d195101260d88425005e007c09d83c3079e00941518da901160a9c82b825b0dae32a471980491535037621282b7004a022c74d82f705fa0ae4017801f02762f9c6198425005e007c09d83c3079e00946d4905701ba33dc4eb40dd8546096c0d8808b08160a9c36b80dc90db0d541b088e681bb2fb402488b9137e04841c78bdb18510126024836110d9012609081df186a30b461b8ba7187a30ec61c8c2f0092037422d806719212fb64f18bed113a27747a781210aa630f40c88bbc97cf10941e882f705fa00bc00f813b004a36a4045897317ce2ffc619ceeb00f240a40b64bff85460de482b830d0c7e096c5ff86210b8218025ffc5c70b47193446d897b1316254c25785930cbe17cc2d14be7881625cc3268425005e007c09d83c3004a022c4bf8965130e412425785531fa6409482b875b12aa1ecc35b436f884a0f0c15c802501160bdc17e802f003e04ec229861d0c7201e41bc90291dd605b20edc2a300be109400f816f03b60af4120836f193e10941e1802508a6127470646d797fe034a1b7c2bd2062109400f82a304821b5c1e180250b52022c66380d3193e114c1b78df115361094017801f027630cc4558a0903be154c5f38c8f032630f2619c08b084a009406983cf1b5230cc1cc8eeb09fe18cc7588c3f1e1223126f8cdf1073232a26f8d05719510dbe21282a3003e1b5c1b7898c993f10ec6f8436f8b5240c44b189830116109401280d307a20f3c6d48e1906de0e6477590b1193e191a70cd0571df937c631286290b921802663c49d01fe0a2c31441db80be10940b783cf004a36a404582cd013a034c0ed8bffa052072484a837883b7017c6d485a9084a00941e783d1078600bc00f813b02de0a8c36b82cd087a1104045809d01a638640ed836f07323bac5ff8ca9153637c47194bff97fe41244b190b10c8e260c64fcc9f03be19a44bd86011316154c2f98cc6a09325d44bf888d199e25944c38bed0aa6407e0ef8ddc9c33162c706c683205240826f8cc0b0242077c61c8c3707ea30ea619cc331815241e4b1899106ce236a36bce7f2116110412082cc82df017c212802f07860f441e785a91b52102c153817906ea0dcc0c580c50362073c0e38df105720adc17b903102de407c36b843b2162187236bc42708a619fc3238e190cae00bc00f813b1c1a1b5c483836514711b5e36b8c3f18151b5e5f683810c2a1b5c45988c51b763c92706c80117da31067a78e0c93b30d8c4ec46d782422fb40ef86d70db22e9c61c8c3d188230d461680dd0092019c23282e10f4d30fe09081df187d407e1e883cf20bd36ee6dd867090cb223c339c86506be22020b7c425005e007c09d83d1079e194473f86470876198c30086210ce605ba6f8c05f084a00bc0c581c7039e05e42d482a3203e0b348389031084a00bc00f813b081609048459091209212047198df1144a28e445c8f25095e141c0908f4a9be30e042818df0a123422c818840b1002275c281889d1e9f04847a789dca117172c73f843b0c5141268248628a0e340c4212802f0316071c0e7837306ea0f441e785a920bf36a44b190b10c8e2224659c66d12f6260c4a9855303be0e3c659505b86ce2362824c28b02d940c624c8d8ca03f017c212802f0316073c1e78da9088242c434145a981160bec7f98425004a00bc1e783d10786407c818903f0cfe10ec312862919320dbc32385a90c0140fe34184530c72127476e8378a0630bec7f9808b013a11040698683072a408631c8378a03f0dcc0c581c707693fce24a8d6f88ee189202fcd6f00bd07ee0fd8e9c9fd30d844874fd18a0a13327d9c355105538d61c08e3507552fee5fd87f69f5b33c43c64d6f8a7e060c6b785329f0b3cd450d405f80be3e127cac7510f2a375a7c2c53f1ef33cdc2994f618bde37da7a8cbf114953d065f88a189e6b0d8c4eb4f338c9e04847f94f1d93de0d544e54c0186c6300278bc35513993c261ae88949e0b0d3c1cd4efd93222a961ae895280bf2a9402f4c9786c6292a62ec2030b152ffe325864d12ed2a96297853f082e1064045818905461a0c5528bff0066126c04e858b08a603e4623c05d0599303e34a8f95146d2a6e1b18a38952f28f441dc36313c9200651c87c386c6278a17ac359137d06161ac89c080bf311c29f8683141e194415183730312311c0c284170832022c21382a705ea10e402f8bff0066035407e80fb01ee127401a8c5c80bf05e400b805f00d201b403788010f8620ec64b812115350bd631982a306e60dd40c48c47030a14fc20b84190116109c15384531dfa2ffc019903f00ba014416682f513062a5c7b0825a8d27018c3494a97952e048445c4a9794f22a5c0328c0e9dfb05e400b805f00d201b440087c31076325c0908c0e9cfb077c85c4e3386c6286a70cc8ff06ca286a706c8a106ca21a26f8c6d7181534de478836513dd33e61c48381113d33de1b088fe99e3) (ReplayFast.packedGroup 6 0x12421e82c31b52062c19086d706ed33e62a98e5085870bec16382c91fe6110416184250c7200bc1be837703a2062a21ec08b0092105c29f8be1030e10f467c4e29802e008c706c2c905960bdc1204cf98d0618e4319837719f201ac0368f049b772fe44b340a181420b2221ec53f082e022c34182fb1f7a18dc16382c90a6610f405081871e5618a40698601004636162e4824099f33a6c7dd80d299e319a42e24ccf8c4a0bdc2e94ca59bae154c3d44bf1884a11ac2294a2d93b23c72255c573095619c250fc08b09a613541e18d84942333e46674a0d8036007c0c580d10849282e1ac89c893cb192c4c8499b8692276240ac83706b22052476c64b0c9e2042453c15902ce13da430c36711a921161b1836511d9203679f89608eeb0d8c79f89e48db3007c120405f83ea0ed2024c04900be0a6c205880d108a1b6445387750c9e3d041c089d690770d8c1ac899a8eeb229c41d86d9101a0a6c20588610eea3d6c61a49d986c632924cec359133925561b189dc914f20ec36c80a3187a0a6c2058e29114e282450c8b51141d229e0518c3d1c52028c20588a70eea3d6c79f8a36914f28b47ad87710f1e3d1c512483b8db2203432780a30a9a30f414d840b107625544538e7f13b525562a6840b1cfe38a45118a0d16a2284a430c64f1c1a2fc241dc6d90536153473f840b19e21dd47ad8a4a8db3203436c886113b2203436c88610146153461e808b0816282c79f883b03ee06ac4aa902c94171b644068dbb10c3028c61e8e2910c2287c5058e6b142121864308a2a987b00947a548618146153420581f5035605e479287570f1e141c6eb46d9901a153461e86d91cfe288236cc64f0146153420588611e121b6473f89f107021e6c3a98f2502f23fda36cc4af0c9e028c2a68da9081628f44f283810f421e6c3a687531e4a05e40d6811d0cca132c26483d50a021cfc27a846b0db125d60ac84f690c312bc051854d081639fc4308e2912ea28f27a4c4bb006530f62a68e7f1461211602f8049101a35a44228f491e6a35a4051840b1e7e0d8c2a68c3d13c53d262a68e7f1436153473f840b1e1230f451c4f09895e25d62a9886d0eae1d543a687630a0625d2422c84519e138361c089dc908b21147064d699e9e0bec7a48ff3004a1092678c54d1cfe28ba4e6c4af0a9a39fc2058a3d10c2154c8128f490eae1d6c3aa89f10e9a1ecc3b186b7139a35a44bac5730992077408e8fa892ab11ac24d8f08901b0a6c2058cf1101a25ec4aa877512e525567ad898e8eeb12bc051854d0116102c3b887750e9a1d6c7928179035a047426583d50e7e11ac21280251ea12036051854d1b52102c4bf880d12ea39fc4ca89070cb238a44b28ff702f23c943ab878f0ce20d7428089549c53153404581fd207206ac816817f1c513eb64ae835d12993e5655289629f030d744a74f51835603ec79ec1e901a533c614d8f3d12e6153473f840b1ea2126439f858707aa1404678878d1bae26427a8c54d1cfe028c205897b13223cfc4c14d698a0235a27a7c0a30a9a022c23b8425004a0f0c39f849d01a61a0c0bf86390356072c1bc4f3d92fe3cf44ba4f4d83e606aa7a5c0cf0849241e4bf890712e93cfe257854d10da1d5c3aa874d0ec63cfa79ec54d081639fc4838c3d893207dc2c54907932a15344c389070a0a21b461e83d50eaa04743b18f3c9e93028c2a6808b05f63cac7f98439093a40fc784c17f01a53bf62a28e7e97e32fc451645118a223ac633284f493770d644dd4e0d86c638344ee4e198a8a126481b4e0d85f60ec41db81ff1fe640a26f8c4af0a0a21b464787569b770d8c4ef49a38a020d8c1ac89a31ad3055427b4d638be237da69bc1cf0226062a67bc355139d331e07d84a88db312ec21240499b8a012402f8da908161b62659c38907022282654c88f070a259a4aac4f702aa255236cc29b0db215146b18ca90d0527067b489c10f4132a63198c9f8a2613d2648c39320ad30e62578c2f9f2a1322607c4770bf922d65fc88ad8a0213d236ccc390c9e22b436c864f116a303c1c488b8916b22d46178b511165323e3a68329099130be327838902423d447b487a10a0a27063178f48916b230c327838902423d442828c2f145922b632788b51422288450588ad07121e6c5fc87530a0240941ac84ad204e26ca45ac64f116a28f445d838917f214041ac84f702aa270245acc8f116a05bc4644c8f8c9e0e2461f8c418a0a2fe261fcc29146130f643684af0a0a3d2a61ccc391306263c5a8897a987326544bf898702de25d261bcc0b113930d61b189ec9813302444f4c338a0630be7a6886c985b14047c04c299ad221b2454c65f0be21a1a36ccf4107121b644544be787320d32457c297056e0a52331c6630b75229e1c08f408db3229c5a888ae8093017c20585a90092125423b86d90a8a189417b8dc517ce34dc1b18bff86c2244a5f3c9731537260c4bd816f132121b6257902482df12bc812850502dd219625e86468db311dc20a849501a2031c06790370db11d2632c8fad0ce11b6631282b908a60bdc73f85a91b52102c103886d10ca0f545f38e3315360c8436c86d706f11b660bc811317da0e0436c88b3095e1d247924be793ae0c8436b837902262f9c5f6c50109ed2f9e0bc8c4090cb081c17b8e7f10c92f6e46c835f12a1219643286d78dae)) (q (ReplayFast.packedGroup 6 0x14a41d58705142e193c869829b1eb2102c2c847058a5225ca2c8c38913ea24cc04791130bc219ec50a85ed0e0a16fc15985c9044e23fa294c3ab05363d6420587131ea214a44608f5111122314326887b070e3da42f091130b2217b433188be8a5314a47a887130756434c7ac88c10536102c4198b690a5615046488cb490eb0d6443a4b698c9a1a0c31b86330c6a14cc0c1887b070e444c2f08e65117d20ce4198541111120ce34186370a66060c4444713875610f45bc809705363d640c6813b0e262da461b8121071219344194c378536102c09083890c9a1e1c7b485e10ea218bc2f684cb099230dc29d83d70b223eec3319032986f39fc34189451406023c53c4b69931a19347ac840b100228361c5891e900317847b485ed0b2230dc33189908e27434c14d8f5908161c4c40081210712193404b8833881620ca44fc66b21ed20ce4a08a01011e19ec3c38bbd14f21b7c3a28683033e10cc29d856d146920060908389053619343c38f690ea218bc28384c88e27263448f838b0c9a17847b485ed0b2233c461b45298c9a0eac869829b1eb2102c4008529113e1c4c4f88c9312cd1c4e3268833070229247b485e1118a16442c985ed0a82060c3898a44906720cc4ca489f8a520eac869829b1eb2102c5068b691bc2183444f4de18c9a324e6498d85870e24b2649cf690bc222742c885930bda15040c1871313d12da63068882941b14a41d590d305360d8c7ac840b1066183444648338c9a20cc4e0c383123d20ce2f08f690bda16444448c370a82060c389c5c50c7a14ca294c3ab10021c4c4f783ab0e262004854843d16f2063409d829b1eb2102c5068529149120065b488330ceb11ac23b88811bc21882294c3850c9a0a6c7ac840b0a5219d429d88011ed2178488985910bda198c519467582420e1414d840b1cfe193451c8d851cde2702294c40b05360e14326812103be324c33f85291b0a383488989c10cf6140436f8675033e023c49f4e0d870a0d544d38f690632199c2c886469b0b2514501867b011e1b7c0cf4c9383be159c090818d012e2da47cc8c931cfe2e9c4a2808f140528363268991131a17847b48c370bda16443314713875628347ac871312c619bc400892d13a214ec6b7c08f1fee3e62506c3ab06c60e142058f5905361c4c32690d3131a260c29d85e11ed230dc2f685911e721712389cd6f12c60e240908fa0887b00b415243ab887a3d4438983ab1cfe14ac1bd837d063e0c645068d850735283606280d1083e007c0538e0c907720ec4bb8a0d13b520ee41d8fac875710f47a883ab0e263614714cf8512e5302e1aa89c2875710f47a887131b0a0eac44e8c0b11112fce8138bf2875710f47a887131b0a1934045908b075614ec5f08179030e258c09083891c5123be1b288eea1171c4c326808b070a0eac29d8be102f2061c84a81211c5319ec60186df011a06641648e2903ba422a84ac64d132242462838bf8a117162c2358e9a875710f47a887131b0a0eaa5f9cbf309ea0e6c8824d8585f6220416382c9083e015401880a701e23cac3148d850c010eae1d590719472417e4f1836313053fde0bc8c028e4714143268bf887571c4c7a88ff7118a27bc326838503be264433d81210e461b7c665819f02f202341bd82c9071a0eaa7fbcf511fee415e444904986c6227281fc0f1014d3fde282864d1ade258c1c48bf89f431414326878713b21d4426484ad1ee535be282864d070a2fe21d5c2e3075526a61aa89a891a70d7c4694cb98702444a457c1791f3122062358d6e8e9313040c485328e2722043a482fb087a3d4465c8a17140223040908ff7138e0d645248dbd1aa222bc3898751185a3e82457c30f11820e24196822506ae0b344878f0d0b9622ba7d0c3d7099932e644087490c9e0bec14d843d1eb23d442058fa111560e247fb8f690bc2444c4d785910bda28543318cb89f433714440874905f60a6c21e8f51207e3e841c488c51fee32d27d0c64f08163e8281fca031fee0d644d34ff787260ec27dec46b083d1d26205843d11020bec4b589730e9226447de8dbd13153ef64c6829b1f791d264c6829b0816141c1eb87489f7b17cc057876d0f623f541c683b09f4317843c385ed0e8a3cac2408fa0986f2634889898a91030a6c21e8f591ea2102c4408c3719a23fdc4eb4c3791023d4461b83810712227261bc4b911020a6c21e8f591ea2102c61b850109ea13dc813863f0c66431c1bc852b0d053eee501850513f130de7dd8fbd0c9e3da43c3862f0ea213240908c36a06f0d8c4e84ff78c9e285c8898a151ed217842c885ed1c66198e2e386629f7b27ac1b18a48910310f47ac88811cfe14a47ddc66519af145427a4881887a3d444b9864d1eb22644440853b0d0618dc31984f50a02258c66b8bf8910310f47a8899112e63d6425c89631f7626441c2835d1ee622027ddc64d17f214144c14fa986323efa7acc3c908e6107a7a8c5411e9f060c7bc4a0d86aa26da4dec35513791b5e46f835b12b11106024843d05861b5c22082c905960bdc8798a0d1e9603440e88425042a1b627a5c18b1dc128361bb837b063e28341204bf39e962fca7a3c31907320dda36bc43d0dae034421283cf009236a47a38f4b83a2075484a837c9e8f034421283cf1b522fce1bb837b0c7e2fca36bc0490dae3d067ac837c8daf) (ReplayFast.packedGroup 6 0x67c1c48121031a193403d808b0842108c068846b08ee00c4017818b0e060a943d087110f1e1d3441e86251b6e0df418083ad061a18e419686830a9e163428084c90c5a12bc3388c93044e241241ec0d1031a025a381c07b084211dc235819f1e561c0c44082f71b8a20065ff89ee8e07108423584771e56220417b83650b470d8c4784433884a007c2a29031207202920f8c6330c6a16ea0cfc07b033e10cc0c68441141a01ec0cf81f1086514be23b8620886706346d4808b0842108c068846b08ee00bc1e8818b08663cac6488db7071a30da219c18d0c9a336c211802f084203446d4840b012e0a6c40042b38a8a4242158c179061a0df20cfc18d00f6067c1588441141a01ec0cf82b103e3193420581f0856306346d48421084603442358477110200c401783d11e560c04152818b1f560df412d830d0c7e17142d140978316025a0cfc18d0c9a01ec205819f088216440f8c79b0ea625ec4368e191305067e0c68cdb08460f3c6d4840b01d719343cd876116d2262c33488b4812f3d2c1bd407b80f6285c07585e70bca025c03d88ab03e2067c03d840b1e0907c60cf807b01d61a043a4906d0bce19f41c4864f08161e6c3b08b691e6a28541d58de0833f25cc03dc0eb0bca179c04b807b118217942f38681140226346b7894080f703ac2f385e5012e01ec0f8852f070e193483686810cfa102c34a876d16d222fc0cf8dbd1189067e20583870c9a1a543b68b69117e1d2482480a9875632d203dc83d03e214bc07585e70bca025c054807b0d02023c09083870c9a1d2420586950f0e300c38187430dba05e4219819f0a662f840d980e7079e0a6c8698b79083e444c15882b3027611548418baa907b07c429780eb0bce179483686810cfa0e1c326874908161a543b68b691c1a0d644ff89a7075640da297c0eb0bce179404b81f10a5e1a04836867d0e9220f41d5892706b236f44a2483d97de19ac62089f5128914be205852e8e270c647d583930cce434c1a5452f8c9a179c43d893f071214aa0f8c0eb0bce179404b840b03e225ac444838b011e193438943ab8cd6022c6488fab0a5e2de47f28fa9006507c607585e7123d025e340809717e903ae075853f1cfe03ac1d581f1107a38cc29f8f4f1162226c1ac8365112642dc4354e33875607c441e83630c1a22c241ec60d110907c61d580eb0a7e105c8588e7f011638cc24c858b107a07c44eb4e339c6625ca858c0eb0a7e39fc1d590b10712437450d8a0f8a12283a86eca1b219f193c5fc50b7872642d618083b0a1630eac4b94fa18a122fe27c1c319106719ac1a746778c9a3e0a1d5c3ab0cee03ac29f8f4f1cfe23121d5d0b1106619dc07583ab0a7e3d3c44e86831f4232d2858c363106719dc419508b9f9e3d3604d8f4c8cef03ac1d5908b0cee14fc84a8e7f149142b65248e6f1fd142561c490329ea319b40aa84f883e340e40f84f27860218920f8c1f101a519de1d580eb21163d4433b83890c9a14fc20b808b08161a543b688af06ae39fc78e885912260c046f6c3b1076e0e546f648af93962da46de89c48cef04841c4864d0a7e105c045840b0cee19ec34a86df0eda22bc64883931cfe05e40c38859033236d479348af93de199c5b489f513d119de29f83890242193420b808b081619ec34a86df0eda0d845b4867710b2244c52288af0b92095c33584990c5243dc7e9858a8cef199c7378677121b171c48648af947222bc6654f51875603ac845841701163d4409083890c9a14fc4ec86830c6e14cc0bc81870cf61b7c1ac8199104607747d6cdb5076d3d4618c840b075603ac845853f1f5a0e2432683630d2a0d943b688f116d23d444f44e6f8cce39ba848c4990b0d422e29f891f071639fc84a50338c9a4242808c64506fd3fde24c86209f433eac1c98fa09f77434c87b4fad9f560e4c3418fa1a1a618cc87b4f998a022fe27a8c1551e73095c336834e9ccb0d544e34bef924e0d54496452986ba258a075c52917de03ac45580eb142e03ac294840b1cca25cc782c64f07121a543b68b69143636f450a4e6592e63cd47d58de186b226ba075c52917de03ac46083ab0a522fbc07588891bc22224326840b10f60e1c34a876d118a2da46de88be9bc32fbc8248fab19692fbe2a08bee81d70eac0758de10e0b0e24326840b12821c145004de18c9a102c4b6892307161c1604787128a571a543b68b6881d703ac29483ab0a5519d606386748a570e24326840b0f0e1d142958de11cca023c3824e6f8b9619da732c64d0d2a1db42058b691c1b280c6de89fe9bc30e24649c64d0d2a1db4205894516d236f449f452b8c9a0e243c387450cf61b7c090840b06b2324c29d852b06f60df41c68319124e269c4df8e4f011e10cc2b6819e99270d646498de11f56269c5f0808f1fed37866b7903699270d646208fab124d31061b1892c96d3164c2f985dc81d714a47ac83ab01d62da4295837b06fa0e343218319186f19344c8891f12a60e2c7f386611bb2262c3d690110cc52da60758e7f132127d62e386768e271e1c3a2870587ae10d2075c3ab01d614ec326891f13060e2c62040eb9eb20eac075459187160e1448b40eb8d06247c31b86330716193445a4097887a2de404b90d3011603ac0c181ab01a2106c6cc8533035a36dc10f863d02b207d478245298a5216447a888aa8b23)))) (q (q (q (ReplayFast.packedGroup 6 0x544b9417b96d23814477411f8a8e062c1be40eb879e335a057c59110e60e0c441404987020e241c38876808f0e1c3c3401580f600542f385e50842108c01882a508d61a04023858b01a2080c01781f7012d011e00a85e700f6102c023898d0c9a28ac4a088b11469011e03d80150bca108c1e8842108ee36a402386630bce00c415283c308d6102c075811f02f612bc057893f14660e1c1eb85030ced011e03d80150bce102c024840b00f600542f38047153505be31f81058b7617142e4825a808f226c457889b0e260e7c3e140159b8a067c00a804700f6049408288c0808f005403d8047081601260bf898d02de012451e416f82de22d449e417f926e25fc5188a27070e1c8a024c64d073e251c1c38c3e808f01ec00a8c3d0116076c0fd843d0092110434182fb0c720df40bf8e9b092a011c39f41db884211ac23b8f2b03d5011e03d83c3084a11dc2058015033e011c48380a31b52076c3ba89cc83d7102c0f581db152e07ac326886d0eb60e7c3c3838113e1076e0ed89de83d725fc4b28995065a261a023cc091119005600a819f00f636a40f582b10bc2011c21183cf0a210ac632882b11ada102c3268889117222cc458887a856336a42058421084611ac23b86750062007c1e883c30cc6090c15280eb023e05ec057886b127e28cc11384890aa6334a057c4af0c9a164c2f9865f16d202bc3b887ad0e821c1434441eb802a19440cf864d00f636a4205868303f6108421180d108d611dc01783d11e56198c0f585471112025c14d889d197222fa0fdc54d088107ae6d4840b0842108c235847707a20f0c795866301d6193408f817b03d628cc48689e283d712bc326886d0aa61d646b5876d07022da44f4417b944a2114514411f93ee27e44ff85530cbe02bc3d688ee81d7260c4b5897b1316154c24485f31a91011e09290ff0865005603d80eb024a067c0238015023d049623585dc802b00542a2858b024a07dc462412586c607dc219889c802b102c210842301a22204018802f07720a941718015024a43fc46241258c9a23142a3902d0d06077431c8377071a38d44f740158c9a049400a90ff1f56062c1bd83ad10ea16341c38f98802b005428085870a8e025a092c12521fe22ca092c64d1166151c2c3850117f20e1c495411f808e03ac0cf807b1b52102c08f85450932162c2c3850103d611dc4c8817b024907ae61e808b084a363400f80ed20964114052863906fa07ac0fd417b8cb219343128bf91bae1e343418755015e18e431986351e4a05e41be837921a60eb44b185c5070624fa092c1f7110d047e075819f00f610842358889020b07dc816404781d6067c03d80470562102c210842308d611dc44083b905ee3cac4008955002a14042c385472091005625786590c9a0d8c5fc8dd7191e1e343c587570e96149c2908f2509921554091811f064a05ec3c186d30b2a20bc00a404781d6067c03d82b10816108423588890a8e161c280899112f612bc6eb878d0e961d5426484c70a423c9408280470aaa05ec36886bf02490ac624c804908821cfc05183c301ba0b2a057c593095e19343aa876f0f063c9415880ae921b0e0429548ef8be6197c34348458be60f5c2448d268e2312bc33b40eb80f6102c0758711108a23bc44dc945070e226a477c40b115d22d61c39032915f1934457839f12760e1c3cd87531e4a05e464882f4915f193449a83870f361d841ac836516d226e44828a29113f0e4c12b889e908b2644205897b02de260a406c8db06be254a388c0eb0c9a01ec205880d108a1c44457892f13ce22c61c38c28873f19341cf48af8c9a0e7c4f1484593ba102c388480d901a258c3268845124a26241c18c28908b0cb44c1480d8c9a25e44c0895f123614141c18bf88e272774388c38106c6226a381c3830f0d0cb6326886d0aa61d6c3d9832d0f0d03ae03d80eb05f62204210843d8882012481140eb80f603ac21e87030882012481182f710011c0e38184410092408c17b836311dd1c161c6830d06ed1c0e03d840b0882012405190231e7e0bdc422443d881610f451c864d13de28bc50183811fe110f63e1864d12aa0e7e6f88c2881d701ec20580eb08820e7c4c08f0913110e7e03d840b08820124051902305ee0e7c79f905b10190e7e4af836711ad03ae6d4840b08460f3c4c8898312c625ec075886d0aa61d6c3d9832d873e1e720cfc32d033e01ec21e818d131a04843828433146a28ac2058c328bbb1264210443d831a067c508898d087a19bc2ee89ea8bc319d477e84208bbb42b4732443da0662922196c07b031a1104210846b08ee3cac0cf898d11020bdc7f489ea85630a6c158419f833e063403d8703088217742199095081610f432683890f361d845b48dd90f5a1e843888121113639fc389843b115e0c3c330832d06ae21ac2f685e10d120a6c155838d180622ae0bc837a90d718943108301121910f6090840b115510ce0458545093210cc341858b01a23fcc31c83ad1b6e0ddc21e818a8bbb21ac0c687030882067c1c4812100f617742a284990b0e140477e864d1fea28ba2eec389024219346d4840b113619d421283d10f421e6c3a6876116d222c42f685dd0c5e30b426448b18cc628a46198a32915724d4619893a9137193451c8c29145d224e07680a490d742540cf483d86320df47a3818a8e07) (ReplayFast.packedGroup 6 0x66e329853d0d06179c41c819b05870e241c3887c8337193c29e84b30a66194c34185e702f220e420582c3033628144648441128d066e29e84b30ca61a0c83685e71eb21d2441c819b065a14048138c94865b193c6ec878d1ae20d6446383ab112d066e327853d096614cc0bc840b219e14047bd84d3023a0f5450087870dba1d140cc856f086103ae00a853d096614cc0bc8839009228440cd899512ca22344c3864b0f0e2fe436e850101d6332a0cdc64f0092005441c8a1103f614f4259853302f2066c1968a05119227c451e87870dba332c08e8f7b0a02122473e432d9eb214f42598749219e14047bd84d300b60f0c20f8d9905462fca0cdc015009220e429e84b30a6605e40fd864f1422102c161832d140a23244f8819b128d0cb602481fb1eb2268c00a80491072284486742c393f622ec220893c8093012400a82c31b5202a421183cf02090b0e00a8049058605fe28c817e858700540bdc53d0bb904162868eb0809300540248105024b150c0929106820b01240fd842307a20f3c018842108ee0b0c6d480150ca6102c19689811312154c0bd89931f520412196c015065a10d42f386531df110d602481fb084211dc235832d064a193c211802f01a20b0c2058cb3145e280c51c86750aa610d2196c04903f60054196843388460f3c1e1854a865b01240fd82c3084600bc21080d1031600c415283d108ee36a420584331f5605bc196476f9f760dda382c381070e24ba196ca2f14720cb452245559816279a288c05301de029226cc9bd13c10b0e02481fb08460f0c1e7842108d6136400a85110e0a152c2108423006211dc2358325054a3eac1e8802f01a236a4045840b031636dc0b7838d05862484445898512fa0e2c2a98e4e8a2301240fd8421002a144402481fb08460f0c1e780150a96012426c8da90816336c2aa435188460f0c1e7802f0062108400a82a50a960d423acc319107a04341be438f8c9625ec48f89631306254c2a9865907060e3c728416f82de1d56152837c8aab192c3cd875312f622244b189830aa6409455281df095a19b44568ddc89b3012400a84d90aa91c162a18c5c89b302a421183c3079e152c054842108460f0c1e7802f01a2062c64884d90d021c14440471387120e1c43d44d989b2134c0b383b70e0b0c04369c35906ca239a2aac04903f6108c1e183cf0aaa0054824854b8a9604c426c46bf8632215a33ac09705363da2331c5011bcd17762f28dee8b2b0e341bd4555809200540fd842108461554288c5430a2115560c680d1005e025c14d83890c96102c3e1836313ba27442a98f69086b18bc6b54433884600c421082a5005e0d46068809683f70054054c6530bca3b8a024c0150ca6102c259853d107214cc0bc86830bce179402480a913ca223c4b7892521521102054c049002a20e44628049015200520cfc48906a102a61c4864f0a7a194c34185e50bce2514501808f1406102c0bf8517147212247bf4049802a20e4024888900920054259853d0a66194c34185e50bce05e4205864b123e07ec4b5838b033d012602480150ca614f4341906d0bce1d2441c84330c96194c205887b070e1a543b68b69015222fa219c049002a0e2432586530a7a1a0c2f2906d0bce12cc29981790e92102c34a867b0e861b7c1ac84330756249c21a89a68867194c341864b07121a543b68b690cf61b7c3a185e50bce27fc21a893e833f1a5433d87430dbe10ca0bfc53d09661652057c5171f1d012600a8839033e12cc29e8533015e2644024864f128a17742aa89ef1072231432784b30a7a14cc0bc817f147117764f788c502f214845018a390337023c3c386dd033516463348646815f067c00a80af0b2220e402483630bb917863258bf88bbb14f42d4855513c516a63258fa08b23067c0578015096614f441c80490b2216562698f7b07860f9a2c8c64b1f31149e12b8f8288831e1c04786dd0e8a10ca057c015107222240cf8015107202bc259853d0a66110429385910aaa25822c8c64b0a1236ea293c53d0a4e260c2aac499220d149e32587870dba12cc29e853302f21552220c0af0c9605e420585210f0e1b743a284410a4e1556665811d1f321352293c95b086a245a290c511083e00c4012801f0a2e287a288c46b220d110648e8969086b023c219c435033a0f5408e84d883f725ac047891e833f179c00a853d1bdd05fe3c386dd1996047428784d481d704747bd407b8a7a12cc02e805909b1005600a8a1702fe01ec0cf80151b7a10ca03dc07b0bca067c32881fb0d0501ee0cf801500f603ac4b9842108ee11ac1928da908460f4433184338816193c50a8b690eda1a541c38932858717cc5b48e051fa903ae03d8421033e034421183cf07a20b0c1cd8da9005e00c400a8433054a0ddc31f80ea88670b0c23b866301a2194420585e70d0625cc32784330a8e334404b829b088110ce219835513ad11067b4859314290b0e32883190cce191a0cfc19f002a11040bf8a1b00f6179416180151bc20c647d58c9107260a94869802d00621094068818b1ada18cc1a542c38bca14442d482c28a2317946b44441833e005403d8421084611ac23b8031064a0a9450d8fab087b37844b94433936226ac4d6832d8aa605ea082c66902090c962f38f2a856336bc6eb41eb86320dfa0edc2f70599067e00a8f8502ff)) (q (ReplayFast.packedGroup 6 0x20e241ed04d0c4913ae02b8e3089bf13ac26f864690730c74019480188de128a3c0c06521251dbe24485768a97152c4f3476182aa3d4427b84bb07e51d6e05190128eaf05541a4468b8e921a2c1b183550ea720044db468b8d16276c28189e68d17141c3b7454b8d16152a381c3a1074632ba36bc90306c225da345c9e10aa6279a087c10f0222191a304c1f31e79152e4e989e110d6276a28cc6090a32152a304c6d71071105620a8d8e8bbb113c20acd8d082a3652292c6690b79148e0c18536887b026c1cfc5470d050e3e062839a86a7175c2dd4351892e127c7e7430d82fe0cc20fcc5ef1f9a375a0c2d0f50c1105be2ee809b03061d546d9802301a6105c2ad8846820b126c24980d28137026c6e28a39020a0c4c18c82f51305041604d8dc514723e7c4c1835906c626fc08289e28137372c6e2809b1492285c0b789c70cda06145158757131a0d8c092839313d5061618c852482df371404d8a49142e06146e2809b149221cc0b7418594561d5c0b7c3591319026e6e5816f03f20c64189830d01360d4432c864b06a610f425781f5071e06121a8c1f906320c4c04d8523013618342a885411c0619646eb81830f16355c345838d1b6d06164a98351030a0e7a0fccdcb03f10d46493838712a507e60b7810502de07e404d8f9f06a1148e282843c86a30d4c21e81f5071e249c4a98365070e239c1a88f45110d0e3e32c855306b20d7c46d8f451b62263a1a9c9b906b225ea0b7c09b0ea6372c04d85250ec20e3c336864b02de1e042828933141225cc1c387030cb2154c0aa875b1ca2148c1c683528f03192c1b1891f12f6154c43a416f8c9624b44b189dd070e19642a9816f1ca10e3e4ec838e8ec337943b0835d135e1d5c4dc476193ae1d5c4ee475386320c4c3a0c9d91f291a3633486470b33165c2cc462f80ba0f842ecc031047d158e16980e91c0114960c184b90c1a15043aa85370ac6158401180312116107a04dcdcb013507e62ee81f886a7434c1a9417f845e08dc019416f871a049204dcdc51472251450d8a490c9a026c322830d0c72190c189831f063226444e583870cc237643d6816f145e12bc0bf81858f020d420b7c9cb0cc229240c185411eaa14dc2a888ef108a1a1c5228a4b0bda1a347ac816e8137371450d864d1492251451c809b13de061451784af1f3e26441c3879b0f4205fc1a887530bb220f43a081791922272a0c2cdc51472026c4f7885d03f1026e50d864d1492251442e83830e0637643cd875b0f5a1d841d58a45030a28bc2a9852506a2148c41e86b7140617b42f790d302f2272c2a68a4b06f21d5433583990bca007401882210b8a0fc41e3862f013614320c2c859030615041be87550062183425c81850ac214dc74e8f4d083d1d0618786610e8107e60c18755030600c41bc83950a82183425c85610a6e18bc0fc841e9117222c4e9488182ce2202457c66d1bd122b62f28452915712ec7df489b86c625ca2aac5551311225e32e87f2911f223c1b18f80911f26744af488d99ee265a445c9a912dd136626c89808d1b17946b6462b870e1e822efc9c112c5148e2a9837706fa0e340bc8e510c5a148a1a8c5530c9a37641a887ad0c550d462a98dd90f361eb43a987610d1a20f42ef838d06a1221e2f789c891070e046c2488182b213ea43ec4f909f611e42b24873830621ca43dc0d1094521de7e5860a90db0c4c7cf47af8976191a3abc553095e0c4c282886d0eae1ebc41e879d02f20e34876486d8e9a21b243ac659070637741d18e5090db21b42644873862636b46cf486d823a0cca435c3d70912140c6e890bc90af0e6c1bc48458bde1984343474f88ea107a3a1c551108d0b0e1618fcb1ae1131e0fa8f44886312bc206850307ae122426384310e861d3a33bc62d0ced20f62578ffa8e0b1c144b38383124920e641c835d11a520e64688367129120be1c382e51f0d200628189c28f8726dc1ab89028eeb0d941ac88e28ee305646bf476f8a1227523a4c7491312140c4bb47498a12141c4b847458a0e26b228cc51906aa0d5c47946d786c60d941ac88e0830b03240c246bf86c60d9447542e785ce3e1a33ac52106ed18be01180d28bc701ac03481728bbb021c01487548b2b01a403682968a971b5c4b34525881a05fa1bdc08701120dea290c31f064200ca0d6c087010a06b228cc8e906c22692286cbf108a111061e1841e886b17bc8394433881a2d42211c4890a1215c21e8d09d1bad0eae2c985f31f623f521a8c29b11550cb61c98ff8858717c430341fb8aaa0d641b1899e830b07646db417f8f361d4c34a876d0aa6149481281790c5e18b42f18e5105361652092c3190edd04161c98fab0cda3eea075c1670765012600a80eb024a0414024898c820b03ac0fd8423079e36a4024801502fe0614082842108ee11ac192842307a227c435f8f16830b07ec0bf80eb084211dc235842307a2012400a83250d7e30020bfc0eb03f6108c1e78da9009200540bf8105149105fe0fd804901d6108c0188421054a00bc0688015011605fc7d581850866062c6db838d0586193c32c8e510aa626ea0bfc1fb06a203ae00a86530a7a03ac25985331dae1482075c01501d605fc07580150a7a066e2f28e7e81d7005429e84b30a6605e441c80490ca6102c0fd80eb0d06179c0cd888d12da248c4f2838b0881) (ReplayFast.packedGroup 6 0x127c5134a9b953601dc280811d0ca2194c32a87fb0d152d563288653154b286c2818a38941f141c5074a9b83fe3d12286c67f0ca619f400c802b010a03040658e0307c614342514a9788f613d253ec653078d28d62778170907f034433e846f1b25182630480d303a620fa421c6330c6e07340e484f88f93047433f86510ca619540d687c9108528c631c8788945718cc31b806b00de13ea514c67f1d49289e100858e944b175c2924a1f8b8a1cec1a18646942f37e412d821b0661043e0878032942b0a8c1be4a11803a3a3a435c86b0065283623e8cd8921b074c48648e189722382504c06100c6019c5ae47ab874a0b4c3d549d593a609d44ea4a0589622806336815509f527ee29d8547031527de2588f5293eb40342a1850b13cf016c26949c18c2a43a23f7c33b0fdd25960448964907f19fc0d447ef85ba09423e2c27d04220d1412d46e38c9a3762155c2ab1582065453e42ab8326063c53f40938b1213bc04983b6844f2ecc1fb8bb483cf089c4c8409380d6163c2c48f8d1b8a16242c7846f01ee079c2b3801920121e2431c8079010a0e74143828d05e627043718093107e21742838c208127109c04982ab18851b8e04286e319460aae3e287ef0556309a371cbdd17ca0fdc5ef41e78b1e16240eb806b00a20edc757802b07c5024e06c819501261b8c0f349e581a600a412d49d38076274a4f0c26f12e1277e01583e093b316b412e49d59d020ba24e9c27500e5273634184451383187407e84a4937b031406884a4888311ac22049bb8a86145c2c749b7803600bc1f049b1836a39c437549998b3a082c126495b83ae35d24a5c21904b5246e11e8eb9122f0c4402c833280270034009824491d711a422e85709153179c163485f90be26641b1894a90bf0d741ac895a907305540ba482b905620e4457484980ba090a41bc847006604a4199482b8b2e0fbc2e048278622246c463481f8cb617cc34348158caa245a3fdc15502e51fde0e589648f670e4c3d8c3191ec5158e22d81c50ac51e160f68397075d06162f7865907660e347cb87b10d3a06123c1c05d11e51a2678f846d09e9199607b806903b23ab2089c1130f0904fe0498f19027d195e17b82428c1b14f486c41098c1a19940848657102219b47d946579b8a20da306c1090c1a1fdc337866d102918361b181090cda2fea2cfc06d00d60d222b9c3591039138e1a4838d0f510c3e037806d00d631dc63385a118e5042632b884b00d601a4332866d11da042418788111056143c6e581751f921f1c0ee8551071237742ba8e5106762db2187c1090cd219b4271884b00d601a41ac830f104d138e425806b00d2202c187c50f1f9215440ba81dd0a12398c6b841098212178c03580690042005c09d81f502e90426334866d0cca195c319884b019e030c036850109c60424408882b10be21041ab87e5061e15cc2cf81671e8a218c2ff84a90be2123c674459f909601b4035806902da07d43e3812118962d542a983fd109241946244573908220ac408806f00da008400b8ce10aa6212430687c702760484622430f902220ac420806f00d6008400b833f06760c3c6408553109218343e3813b0242308a187c841102220ac18788ed00d601a401080170b3e168434487ad0f661d2c3c18767095e21242b9816d0c1a04ea2b9c1dd03ea15dc3e383f50993048426641098cd219b431981090fe6212c405850100d601a401080171ae21e543b384c9027605b40ee85770ae61dbc24785530ff6203c3ff85e51b8d1326425880b1ae21e2c6ab835f0f96033c061806b03ea3d1440785ff095217c46b188a9067a23aa084c84b0a0219a4336839d019e030c035806906ca0d643e68827103635c43c6878b0f2a1d2c6ab8767136206340fa8f4502da20a42ff881f095204742f888a911d62e6c2bb84c9021239ca4d8c81b00d601a4010801702761efc0b6812103ba3f442bb83d516ad26ae3369060935315443d449a38bda37da4cfc29505e6090a4cec5e705f6188a4cac5b704b9264e6e68240930f32cc654454185aa2f42291c5410a451a6606d869890a3036442849858a7a3e4a4c0c64f13c9146e333851a8ebf072c3af497f836e3c42226c06320f5112e2268681089525f619d90de92f316847ee8e3904a125c637a86a512df01cc002824c92db01fc70842f985f2034a4b4c23306610f7e02d83de92cb03ec72b495f8466367a4aac51721f1251e0ef85729283180431047a98f52375a49ec0850116114249bc087011614da49acb6f1739055e0ab84fb117e13e2435c83910d524ce0a6834e925b05547a886451ed9248e31e863f023506062908033024e060425e89228e071c0c68183a9196124ae01f81b7012116d62da8646899712bc265475388d6128a3a2c7450ea5249606180cf0945248e0a7811a92430c6445747af8cda1eba48ec1cb10ad246e10888ae922f0c447df48658cd22192479c08b11e524360ec8378920f3b0c29a487b818a21ea479c3c3006523ae643856d18c923a617d82cc91c71254312429f8bb60a7a470c3cf08391d16284874491a7419c7e448c784ba22ba45fc47907e520f6077883c91771d3c29b48b59206140c48548b38cd620e432348b18bb617d2443c3c1108d21d677f816c90c31afc430895c90e734ec5cf8d4690d719b44324847862a0c5c01948398636))) (q (q (ReplayFast.packedGroup 6 0x3e408e867f0c6618e4328867d0caa18dc28988d10a323d8c6f481cb040e36e4185862100da06b474d8d9308f63dca468c16b0a2618e432a83ad1ec623441af88da91a319544688951168229cc247827712ae2354573490387f22c922a5c54b05060a2414682650126047431c88af12062cf457a817314de2b8c0718e830d3e385c4be8b19075a431a481c54b050618e44578289051a099432881610bba1f0c481839d060217342ce894d133625dc56c8e21155d25de16e8976933702ec0e08977155d240e2a5828302c218e445785dd0f86240a4bbc2510dea385c6d0869f2086295c55d8fc5155925365768ab5007229923e1c7c315da0cfc55a49038ca219544e5899b12a517760e583ad0735152e07c82e303ba024c08e867f0c6618e432886530c9219f432a86370bba14647b18de9071a072c0368db90c12144c2e982070b5e06b45148f7308ea15842a8875b0f52152c71a89908c1318cc32886550c7214646f4806d1ec62e6c3048c028bbb19442ee86150bad17761d686391ec6177246ac2fb04791f0e19e833b155d177651883ad0ca240840e385dd0f8601bc2e985d707e236d23e1c6350c6619442e285d28bbb0eb431c894b06ed024e08e85010bba024c5f08c010c122f440aa89028eeb194432986550eea1f0c4bb47758ca61dd43298655129a0d7c46a4bd1823a14043048c0303fe210c49b49038ca2194c32a874917a2240a49bc6330c6e13e427d84790cfe034c49b887c9807210c32886550a32081c0aa80f302e5182633f86330ca2195431b81ad03ea07cc28c81551ea213ec23c8608980314045154bff81c603845854bfb9d020bc247ec50911f92fd6081814497e72b8430f8ada97c3024c10082030bba140431c86510caa14645cd8f62944f194432a85188127140408e809302ed131615f823c8127177408e84c50a0205c433f86510ca619545f980930e920554481c74506ae0d6448144c58bba140408e867f098a02b40d78bd10b1e37d45678b29098a140408e867f0ca219f432a80ad12ba175c0d78bd10b1e37d430f8add144e2a1a5e8c6510ca619543a481210a06141c45e4a27832a0b34866495d8caa013c1208213047a19f40568939059125660fe85888bbb17745138501023a18e432886530caa25644ae807717c21d245e885cd0b5e360c14688af076e1d140af832b15b20cfc5564bd1823a14044ae8be100ea29f45e88b2897c319fc3298203012605c25e8cd7908022d024aec501023a1944329865502e605dc0e4820303fe1d24518895d14e60cac573840516272ca402e8a7c92bb19440378bf10b9925662ee8501023a19fc32886530caa25744ac83b702e224e4146809316262b9a4aec5dd144e140408e86350c66194432986550c6e05dc515820303fe1d2419584f5146236243b485cd12ba0ec476c8cf104fe2c4652e896795be0ff4570495d941a0a0c67849598a0218cc31b87ef82be13ea2eec6330bba257414280750fde29f432880770ca60f8c01580690a0218e432a863712b222bc27a81530d16157406949598bba01d43f78a7d12b125762ee80750fde29f432983dd16660fec5a08447023a19fc4ac815f17e606bc2838bd092b31404319863709f51fbe2ee807700d2289c280811d0cfe19f43f78b29098a0fdc2008bf316662d040b88d7908da12940f7893d02091fbe2ee80770ca2194c32a8d83050a0a344ac87ef06562574283896692b318cc31c86510ca6195456e84c517e60d3c41d47ef8c7219443298655115e1fbc262883a8fdf1944329865515de2c1c195883b0752141c567895902be0cfc55b4737880a101c591472f85be0b4458845dd8bba289c1328501023a19fc32886530caa05cc0bb806b0e5e2fcc5fa8507080e1f243f78a7d09de017439b858715c22c4e19587488e6f05cc0bb81c900d611b439b47ef8ca22ca459185cd0b5e16ac2368d8901f616745778b2b164e1fbc70b869f21962c1c7e98be08fdf1fbc7218b1320522bea5fcc3ff163d2fd608e8501144e17740bb86330c6e101c1ff8b2f1b1213d25f7c69f00e51cbe08e85010e5d1776280811d0bba299c397c4c517e605ca2eec65307ba1cbc52e8a73144e140408e86510caa05cc0bb832b0e92080451885dd00ae2fba2eec1c9210219442e685dd17e30fc406945dd8ca60f7433f86330cfa18dc27a8d890ab21772397ca270ca229cc2e6859d04ca140408e867f0c6a18cc329867d04fe0a240b9817714be298c03581c905a22fcc2628a6707ba01741e383e314d217141dc83c314d6117c1f5872f1c0e390c5f88a6112ca113a5f9c6510ca619540aa883a97e3015432a824d1c86082471b8a6097df0f1c2238be594d20fec5364bd18ca219544c8812111892236328865511192da632886551e3a2642513cb69144e14045158a3117a22f740694be18d0a2c4a5eec67f03de157c2c44bd18cfe157424b8586973f19444624b9b96f218e431b8a2b1ea215747e74b798cfe07bc0ec858896d3289c280811d0c6618dc5158a3116d213e427d847902e2210c0694b698ca6194428086330cfa195431b815516f22da427a846d08f61894180868a96d319f423e846f1e4e2da25bcc1530a0228c45158a2701a52db6328865314352da632986510caa1a2a5aec8bd0242284a54dc843145618cc31b868901a5289e2808a9b0cfe) (ReplayFast.packedGroup 6 0x19cc7a282ad1195048e0d4832b01262b8c21781210246152c1948039023a07a456582650ce60ad4262816309ca297457281b91bfd13160b68aad05020cfc56c42b58ca20ad44e1442f8352048419580390126047433f8651085e19cc2628357113207cc4e144c58ce619fc3288871121607ce0d784c515962b8c570856d15ca02b40f944c58caa1312217c1a9065600e409fc339023a05540b680f512ba01e40568acb15c22ab40288a8115ba10bc09f454b835200e408e867f06c2152c3e486d7024221d40d7888d118f0554056816c911b00e408e854b03d21f2236bc6510ca619540f486d690eb047432881e910e11f262a581a9065600e43e4811d1069210e3298b07078e2c2241ac6330c7237a40aa816d04fa25723e4cadb07522b2a2a5c39d16d10ad6328864905c6152c4e782f71252359415a41a983522352339c67f1d2d152e3248f8883d318cc31c8de902aa0a040b641a9807206a41db811d0cfa19544b1836706ba07a446d895302aa07ec0b886290a26263c247898283f718cc31c8de902aa0a140b641e995a60ea458541a98072047432a81a906ba07a40b6815512a507a61b381e9012618cc31c8281051a07ec0d6c1ad069d07ee1ae865512a507a632a88da835300e4049867f0ca219540f4858b03f606a44b086730a32152c60e46738cfe162c32a8961051a30720d4c1a9051a19fc2c58655183a260a0d4c3b3023a19fc32a87c9072e07440d480ad055619ca3e4c0f50766210c33f858b0f9220d2421c0690c7218dc7b98079003a00645f888c6906b19fc2c58655183a2f6a3e4c655071a152c3e48835194a2f6a41ac8d706be253a3e4c67f0ca2194c32a86370a6200542eb454b8c6618e432886371bd23dcc2d785d283f700e4049811d02ee05b4274815502a607ec1c6839b0caa254c112835f11b63d144d183558c6a18cc32885d70b9a0a0c2e2422594e6237c5a041fb8caa0ecc4b141e98072024c08e81e910e907ce272816c83d318e4328865515da0ecc7b1851912920a0414687c3035b058c5a340458ada06e40f2403983d2089402281ad0126194432988d50072288c09088cb03ea27cc2a5888c8073024c0d68045044a07a446a832b0ca207cc0b581610a26152c2e685d70b3a00e415681f5091e07ea156c6510ca6123c5ae403994da2b8455d827f00722bca0f9c093035a011411288d506561f2408e86390ca22cf4586884314562b8c3028b49055a07cc46c83b11ec62c6430489a5067609fc57a41f38ca2194c0f981ff13b6048445042ad9456210c04981ad008a23543e4811d0ca20e741aa8835055a236409081f301e61fec44c48dd9cea0a4a46cced901a611ec58941e9808a07a446ac6510caa264241acb0d07422c620f4c04503d22db2156c32b044a01140d686330c721944329865513b620ec1aa8361055a1b5a0f4c1ad0cfa189402287c90c7219440908859118a07cc0fa81e916d205547b18a291f9d0ab66f4815504fe0a144c44225835a19f431480450126265c328865511a9011641a82ad008a19544b14045906a06b4049865506ba0114301822512a6152e32885d70b9a24dc0b08b3d161a03a42a54225808a0d9c41a81ad0126089432a8b471682123c28988d8844b024c112404586ce20d40d680930cfa1954022862911ba08965a3816b12a2089414c404586ba20d431986390caa01144ab8b9b1bd101161ae88350caa254c0d6867d0c4a17b41568aaf06ba0d9c41a86330c7237a40aa8f6300da09fc1428a971312011453d8a6315662ffc4bb8072931329745ff898894f719f4166865514f6040c0a28da10d4a432c5e88a5294f719f4166865514f62f46157891e952f072c04280ed152e1daa4c4ca5d13122ab2557c6330c72194433e86550a32174c2eb8de90b5a1892468c3fd15bd20d61b18359055a18e432989a1106a275c7b18121113a07cc46849378c6618e45cd834e91a318cc31c8de900da05540e581ad012619f40698a29152e18945cd8be0855b06b43198637055a05ac0af84f9126e13ea156c1ad0cfa0ec455785ed0c4a1944049839d17c2175c13285cd055a058459e8b0d14de03a45e842ad8b3a0ab45858a63156600e41fe8aeb0b5e2c22156c59d04ca0e3404982d511a229b455d8bff1daa00e434f86a715e61b0434b827f17ea0ba4570865d055a379a468c09301d2150438586a31c4e3b5452b88d10f512f865a38b0f168205ac0748a7304f22f4676a8e810a812e6e32885d704ae173249bc1ff04060ec40e5806f09c213bc49b4b138c6618dc7204aed871a26a255ac40315dd2abe0d683b1071a024c6fb4a97812618cc31b80cf155e2d2476c8a96955f06b4328867d02c205ac5148a750c4a2d345a185cd07e20ff459a4a29819e18cc31b8ed91cc1266e2e285cc8a97167413286330c720ce412b8af5069e0b44128815f1c2e29bc34f8ed4835b024c2a581ad132f2d1c195816b12a1262676a89778206382c0a2495196822b9c539894d87fa100c5898b3291bf0ff459945dd93920c044d041ad8a96024c5a3854b1682024c0d6826502c205ac55f8a730206038c76a869f0d82051482183390bba2c6a46ac997168e2d0424785131311234608190aa835b194433e8655035a237c5a3851302d626245a08a73091e09dc13883fd132e2b9c57b8b330c4208444ca41ad968e)) (q (ReplayFast.packedGroup 6 0x1224241842b07ba2c845928b1f08e613f403784e10216147459381b10aad0afe2ce8a91151216bc541822984d63a0c3779054824f194417b85e7057e10b409384810086100c30a82290ba5049e17b82bf085a0adc2f386c3085a0adc15f867f0ca20bdc2f386030086174c30f86150b3a08a45458aff08a62d0c1fc82db024e2cba00ac74f002910b615f8a8101ae01f42f382cb00c219fc328865305ee0bf417182a70086174c30f861517e62ba420183fd08ba2b7456f909f07ba16bc213844f15b20a4c23982df0d523a740d886b0857f0afc21687bd080621d456e47bd885a0afc468443f80a604ea217c0570ca610fa216c2bf05c62fcc02142298cfe0a9c15b87e71646114c57d8b2b07fa0b6c58f87bd0b5e3d643548aef16421bec107829e8297016c09d41279eb22cdc1de842d1161042e32a82fd0bce3a6c74e8085085e0b2a058c127005a0bdc31986390162042c17d86550ca214641a7825d0672043441a90f3005e006c32985e711aa235c4b3803b04ee0f8c0a584030451052e5628e2f156d049e17b86330c7202c408582fb0caa194428c834d024e20d4017801b0042009c17e85e701c6037c06b814b11b32354569414b8cfe194c7e981cb02ce081c24b858715160f8c23a8449014d02c641a80710c7218dc058814b0236071c0b648d7932a05362d786208163195417b865105f6053417b865521e620d446c802f003602c4570865307c6100c56e40b18c7218dc08d82fb05ee040432a90f3106a235c46c80b1005e006c32988df07c6010c32886150ba62394483869f1d06242a483c6510ba61674483890b921616bc55a490b87fa4232483ce170d8209ac78090551c862c741b98b0491cb100c55b48df906a0bec17b81010caa43cc46b8021004e3a6c46c80b1005e006c55d88df0d3e0184328865307c62c8c5a086150ba62d0c1fc8b2f08e611e42d78b37167e2bcc0e182df1fad237e41a802f0036194432982f71d06010c57983e30ba616bc591822987f22cba058c6510caa0a9c05880e301be035c5508ad31516058415c8abb15fe146419c86eb0d822b8413b822891b3008401386330c6e1dfc757814f09fd235e41a807105ee0bec32a8651029a05ca41ac2f700360bf403c8834911b18cc31c86510caa22320a6c14d0a3120d641a8a6d11ab187c021483585f60bdc00d8a27029a00bc31986390ca2194c41a83e30ba6299c1fa8a690b5e0d3a021c83500862d020d6c05100f1010e0218b29035a0bec17b8a270ca642041ee849910751b0e32982cb0d860372463cfef1fd60b2a41dc6390c6e3dcc2868edb1ec506b641d8043106a194c17b82fb054e2ca45a08a73144e0f7453e88750c2e01842138439003200d45478b4d16761dfc06b846303621e9c1cc82e11635010e0d688351682185c5a683f9166611b417d82f7144e42942028b470c6618e42748abf069a010c04282b9057e3f4c76d8b0315ce2b5c5a5808105b609dc23487a2808706b454780d705f60bdc32a8a27067220d45a083f9166611b4852803d0c6618e417e85e7157e0d3446382cb085e010c3bf48c7856e3a7457381d104ee38bc56441ad906a18d4319863905ee0bec2f38b4114e6289c30b895d015a20ec2dd82cb16663fbc1fb81ac90c304ec52a46c38062007c5eb40c986721462021c1b1157e051c547804307aa20ec41a86510ca6195417b82fd05f60a9c36186ab0192231c1eb88611435231e04a829301b229b452d81ef1d8d032636186ab01a20324037867f0bce0a9c213845308a2025414983c901b2296c78f81c71fb520ee41a82f705fa179c153895d015a01e402682cb0032007c41d488d869e146241dc0ad0c6a18cc5a08a8f154e185c3bf8ef502a616f455f894b01260ce45a38f1b02d62b5a41ac2f705fa120441a840314e601e4026808d154d20d617b8835015a20ec594887580ae29f241dc481044920d62f384810c4219fc31c86530caa0bf459483dd0fce113c165908108ee3a7448680488fcf19fc32983dd00ba113c3e4c3c307c51ef62408453150e2c7c7ac829308562c823dcc3851cf91dd6666827716e11b5e1be81d106ed1afe2b2832901a519ce1fe83f51715195e01883e28b2312c42c844c583be1dba156c4c5085e0ab22a5c6570712152a32bc7bd07161f9a2eec53f18620ca22adc48d0aed152e1c387b8898b02140448ede885f0064014865704810ca606580c90116021c48342b58c7e190c2dd42ad810a022464541fb81823b9a0f9c3190f1107a604480871eed06a625c8538827f17a46b64123882e156c298408d823a19443298655007206a4195808d06b207ec09f82ad03d2048c4da8f451075048e339865303d2048c4d6413f83f606a4046836506c60d6419583290072024c090811d0cfe19cc15a813f10ce07cc47242b58ce607a44df82e30c923e242ee41fb835202341b283630072047433f8653076e07ec35f8121050e06bc43441fb807204740d4808d06c60cac1ac83b703f62682046c0390a9602341db865113dd07ee0fd883515cd0a1e3288655118e1462046c54b03520cac01c86510ca602344ed8287055b04fc3ba42878ca619443398a131e8a288c091c48f16820a24570408d807210bc046811d050e05b40bb828909d20892046c42f035204842a5832b0072047433f865115c2048c04681af1142) (q (ReplayFast.packedGroup 6 0x94a005c0090016050a549c081041e420c82c8ba904ca09bc7698b4e9523101c5a74a8197460d145d84a7b87f62eea106c20d05ae09ac1264a2b87fa2ee2514c2cf144f0aa414e4a2387fa2d3a509cba713e71b347e349db8d82273c19c834513b3051c5d149cf9aa2270e2d68bbe936b13845dd49ad9de605ac5d989a588022eea4d1c2df13462efc70d80b31751268e37a8da1067e051a093c26501ee3b4c09349978b5e3ee41f949958b3a17fc30a8bbe931301a407a80d292ef38745d1496187fa0ffc5dc85791775255e358800b049525460db82d30d610b6604082d90d69253e2018bb292930b4416b8baf1d3e2eb249bc0f702ed24a61e28fc0921701b453c89d300e62ea401a8211007a00cc1e28bb285df019c22b808301ce0fd41fd8bb3177601447798baf11b2241c35886e10e0e231c24783a905e20bbc1368273054e2eac0d18ba8920f06d446fc1631745235e0418bbf07ea2ecc7798baf11b21b345d380e708b2019c0dc86b111ad236616782d105aa2eb45d58bc104320a144ec48d78d9a2e9c2b681b907ea2ecc5df8ef3175e039c46848d585a2116403380e908fa11dc5de8bb701061b345d381b90ada1ac4468c6e1118f0ea40f248b182c62eea446cfb5018e00c41f9883b8b5e2efa41ac21104fa0972155c46505562ef23f3c6cd17711ef61fb8bb31bea1d3e1428bbe8ddb057c5d186ed175e1d3c5d587a5850a1d7e0b58bbb01e606b43aec3f717651d3e16a84670836168419f82510dea1be46d08731210a0512376cef3176605ac1fb8bba8d9b0ff41fd8b4f02d62eea361c2810d7b417403c46ad87ea2eca354c123176113f60409088885710ac19d8bb109fa1826040807f175a0dcc5d244fd8d62091434f800521a111060408083175a2edc2358e9c885709443d28e1700022fba20dc26704de2efc5d48b4f05fa386c5dc42fd84da2efc1fe8b4f05be16841fd8d83177603cc0b18ba717460ea419f85411b4e0942165c43908810ae62378e5b177d0aae22f8459176e2ee40458664850f10e45d941e382be2e8a0d7ce911745044e0ee81b503662e8c5d290c10225069653c8682834709f475c414d87fe13945dd412784d22ea2091c6851779042e3428bb0820f16841dd846707d503260648b8707fa3482064c3f507f22e52058c4e709ba191a025c261218a0a62021c15302e500e633684f8802b0bec17b8a270c7222bc01c80150086187c53940438096010c00a803914b60bec17b8a2701620bf42f3810704b2235c06441078ca6195446382870c11032601c801500962f94537404b8072005417d82f70086296c51386330c72059c0b08a55069e0d3403681cb0216012c04640958ba61882025c6330c7205841a7806d0b0a11b441d40398ca2195417b82fb0a32012c02180c90072057c549809315a900e6064809505ee012c03486350c6618e417e8171069e0d340e5810b035a3ee436185bb0c3e00e4550874f153d032617b83390096010c31986390bce05ac0b18aab069e0d3435680ad15962a4c165837315820aac70e86bd1da1025617b86330c720bf42f380ad00f2007404a8163069e265446388d50299025619c8043012a057c0d184fd15a9025617b82fd05f6012c304817080970bdc17e8fa48087194432a82f705f603240ee86a9009605b417d82f7002a012c3548a5711aa29b4513804300da02c4319863905fa179c1a680950246231c12e8107006211541f9412384b2235a04ac6330c721aa417d82f7002a012c513834d14ae2354536804300da02c417e85e714d2116408388c704b2025402c8f12812b010c17d82f7002a012c51385e714a6235453680e70d52295c03682a714ba0b2c02086ed03b2042c23a8a6b08560dcc04a8a5903221b32083c1b501ce194c32a8085057210fc0d28a61031a296404081071c3a052471382db0dca29d40f18ed90ada29c2025c41b02d20bdc17d86510caa146417b80430d5a106c35488d50a02077433f86330c720bf42f382a7069a0e3403c801d0096014412e88d70246049c16581af06e61bb42a8874f05561ea45cf474f87ea2a72376c6371ee51b0e2fb839902151ab6027842c8d53235420d801502c6168e0ae8483811a295220dc41b090513f6328865302aa1d12241c48305ee0bf40ee8fa502e1120e0ee841b02e910b632a82110481010e021841b8ca2195417b82fb02aa14620d1c06b0cfe163c2c4849703ae042a093ca8915723c6c54f412395162a8478d8aba812f040c0a4404385ee0bec44640158caa02c402181270572194417b82fd05f614640aa86550ca214643298287010a01c433f86330c7218dc1a6834f03963a540d1875f040e025c2988123083600520d1c1cb03463b82143c1a7087d049e02180b10ca6195417b82fb024e10fc143412785ee0bec32a86510a320ce4093827700860ae401d8071054e05540b681a5085a08342418ac1155638bc07188d8890709dc01d90d10d4208ae376822a885b2b0c5588acd01be38ba15fc1b5028d0a4e23486b08453168c46d4043824e00ec328865305ee0a9c021861f0c2a174c2ce82bf15162d0c06b822915e616bc59783f916460f7421382930d5a1a8c241422981ae08a215fc65105ee010c2e98615024e038c1fe82bf085a00ec241c27700e510b61fe84070806194c153869f0d421d743558293084e) (ReplayFast.packedGroup 6 0x6c406880c505ba0a745d181cf03ae07245d28bbd174e01fc06f8123175e187c1d183a50dc207942b384a8874b03345d5806503623f5c3588bb708d211945e08bb505270f2486a4123853a2e8c0e48ba701be073c5d2807f03ae2ef45df80cd175606c406880c504de0e9409181e50ace12a40668bab05ba01940d886030c261e645e082930e0d048e14e8ba303922e9c06f81cf174a01fc0eb8bbd019a2eac16e806503621b8437386b112e211942ce812317690a760668bab06820b740d8870d053a2e9c3c8c0df0e391c360668bab0d92381c13880cd17560d045df81b10b86437c75180e117520dfe5d68baf064f0adc42942eb8c2e12a2091c46105d5033619381b115ba1b040918baf05022d3c1bf8ab500c22b0c5d88bbd0d4a1a8c373870d174e037c1d181e5152e01142b38ba31772073c5d2807f0e36185c5e080cd08d21ad238dc0d1018a12a2386c1c90d0a0a72091c1230d5303940708391974e00d45a7437f95ba1b0457d412382460ea41d08ba703962ec2091cadd0d820c9c0d883910e161c3435186e715862d3c01a827d174e2ea40f2837f02462ed21bfcafb17621aa41bf8bbc8d53075c0e98ba31f8621321bfc035174e15ac5dd81e111bd048e193837f0e3616dc5e081230d511c6e068826300620fca1c8cac915ba1b04193879115f62ec416982e912ee0b8c56e871b06fe0c9c0d88ba905320e44154833d175a2e8c6a881d70b5a078c5de4afb836207540e88ba31f86050256ec69f15862b245a74acd859e0aa45e64ac98e9e0c9a561c327177e0a0c13f8baf17522abe07089d292ef09fc5df488d85062efa35ecbb31afa2ed21c8c3a105a60e421bfc15117460c9c0918bc104ae03443004327955e0dfc5df86bd12ee2f045d18327111a2b062d7825c92ef25dc062801d00f20dfe1bf8a9717450dfe5d381cb176207345de837f12ee078a1bfcba70396071c10d821906fd1af606286bc8f2309943c88ba3155f07540eb8bb1177a2abc0f1479184ca2b0c56087909587099412d801d018a01e43c84ac1958209945df85ad0b5e2f04193cbb508ce03140d68bb306720fd41938bb8958309940628fb68f232d3c5df87911fc227023c8cbbf0b5a2f043c886a9974607540eb86a88f232efc2d68bc10b5e2ed42338b4f15821e445de81cd15652b065a7825b042227023c8cbb50b3a06c40688339028e1b2c39883fd0f220fac5dc8bb707f20ee45d98439083d2ad60eb81cd17462ace54b8ba6955f05444e182608247048c0e58aaf174d048e3a7812295631a7c360884c82472ec454b8ba7039a048a557c74f03b22ef423481d1174a2d3c06f80cd12d92aae2268693010200345d683eb0b3a3fba54bc1dd048b04f40b640cd81a2031406682db05c22eb45d8902903aa05b2002c2450d6200145f74a27868a00d45138eb71771289e7798bb3144e16bc53bc3f51769289e1408eb304b9270613b8ba8932b03e475d404581c601124bec3fd176925961d48ea08ebf35ec4a74719977e0a0c5d746d5806a2e9c07380690daa16742d08bc1177e0bbc5db871901ea2ebc16883a921ce259437a471988ee022c06981d1174a01fc70882d113822eba36ac20b006a2e9c0da8ee5049d0dae1b48035174e06d41b58bab1dca082c82990e7049e2f041688471132a2eba1b5c74f064f03dc01a8ba7036a37d403c832717650da60f08bb1006a2e9c0da826504d209cc5df8bab175e3bcc07a86c300f22ecc1558339064f00741dd825d0b3a368c0a341e18ebe2ee40f08273177e2ebc15fcef30d5907860338035174e06d422c80e711aa2eac19e83a312ca0afc3648e270e3e1c6437282d906d60da40f281e1175a0c9c2b682190daa01fc05f82d305c22ebc5e0828112ef270c12e46d5833a1b546ab839105c241ca15fc035057e2e9a4b2c035174e039c0da8a771b421b9c38b8e1d03c20da41c4900a91ab0cf4105826905ba092c3d2c6f51ca6368435a80090dd51d7e19e8035174e06d43af8bab041609a416e8ee504951d7e01a8ba707460e345df82851d6e0ebc5d7827311e11bb614083ae8d0b0cf45d141e38d0a2f0201acbbf0dda2ed401a81e317611bb607986ed17560a144cb801f00f11bb60798d8317521bb41328965176225f437a8da10676057c5d18bb10382051a376c965176203cc0b581ad00f22eec5d9815f003e2e8c86a81c1178210044d18bb883c71e945d581e30ebd00d63768bc112ee2eac3af828d175e00d423888d5177126b68738ba892ef03cc4bb874f00f125de3a7801d04ba2efc2d785ad176a1bb45e04965935a00d2175cf91176d08ae15382ea83c703cc6c18ba904ca25f437a8da10de239241468baf06760b7410586ed1782078c5d6822b053b071c0e48977174908ae04480f300d225945dc88d501a5078e0798d83144e2ea201ac0f31b062ea4105824700d240a45d682d7006a09941468baf03c60aa412586f11c920a7201ac06901e640a45d682d71b062ea4105807902be006401a8ba31fa60cfc1348baf04960aa411586f0935b26b45d582850b5e3ee24d6c47308da2ee423c845500d203cc0e58a9717822aac4d68bae95570b7c0798d83176e020c5de8bb904da03a45d4820b048e057c0f18ba30496381c8234a97a1aa11ec01580d283c72eac19f81e282870704031834100161ad40a48e53001e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xad60a78ba300fe06ec08080b70291046e49182b50b76190408d414588da2ee2091c14f067e2e8a05cc0b9029e2e8c08b883b01720ce40a78ba3005a098c08bc33f175502e605c8479177a053c5d18455038611b45dc80e3020202dc2398ea9176d02e605f81171772048c05c8b4e82471b1c5d786a9005e0fcc2ce80b7028a36844f081228d8f045c5dc8027017e1dfa08bc117177a13845dd81bd15211a465de868589c20dfa08bc0e3005e0fcc2ce84bd029e2e8c05b810114f2070c22d814900fe002c5d28bab022e12120a2c14f174604040a245eb829e1a1228fc47908e62ef428f8bb6837f06fc5dc45b984e22d3a2dacbc10acf11f423b81be883f109420f853f0a65155e0108027017e035407180d308e22ee2242c5b30b72191a1c8c88d04b902e6010802701ee391a05bc0b7005a02e45e082d5175e0e441d2c88d04b50e4601780270042006c05b80b917820b6c5d6852105c22ec41b9834505bb12f408d40b9817211c423d847d08ee2ee45da81bf977a2edc1fe83a48173009c01080b7005e006c53c8521097a18042d885b4816f0084013802d017e2eac16f82d105ae2f045d78bad016e0a9474d85fc816f2eac16f8bc108ee2edc23d8bb5077e11f45de802107222ee416b8bad05a22ebc16e8bb1017202dc080802f0036009c2908373174a06fc368907d1752082c348803b074b235c5a7439185be2f0405f84711291087653c821b043a02c45dd8031003a0fcc0638407169e0a1403c40b594f20ff42038bb5177e2eec05a80b085b30194071827106763a8c72982d9036e07045d38ba302c20dfe2038bba86d711ec05f8989003217ac5df42b99756082c5da90530df2394c703873108ce0b7c2d08065006a2e9c08383eb1766003402882b9177a073c5dc80e307f61ae44838bba857300d45d381b90d6a03540728079175e0a345df412781fa0a3405f806903f6395c5e08ef31766386c5d482b91756082c093877f1769049e09390530df21cc408342b9817e01a407e828d03f6395c5e081cf177a11a403c801f1c362ea436189970672289c5da836b174501161ce80e3075a2e9c0dc8e1300890a7e5d68209049f0b6c14f41e1806a2e9c1778bb708ea022c05f81e1175e03d474a8615175616845e041e18b3a0784127829d84e62ea2127cfe104da2eaa0f0c8d90c0600d45d389070b3a1164071806703c22ea40b18fe107522e8c5d582f1067e1c2c3838e5312ad078646c86030b3a00d45d382ef176e1164071806700d2093c0f08bad209a2f042d08bab050a3fba127c475011602fc06941cf837a2ed401a8ba708de03dc0e78bbb120e15e42548bbf1c36187c5d48baf04e600d45d3861f175e03943098bc105aa119c70d8ba90c0603dc0338069017e3a745d681e181020aa46b341cf977e06f45da81cf175e3bcc3ae41cf9c362ea407b846f037a2ed40e78df504ca0a145d581e105722f020f0c035174e082c03480bf20a6394c38581d7959a3a745d641cf844e06f601a84e11469050e1e08bb3177213844d2412390762eaa066c035174e2e8c0da89a2817f06c40668bab02462ee40718143169e00d45d380bf177a075c0ec81d317462ec45d28fc305ba0d0403f8149090a0dfa05fc1231772050c5a78035174e15b422d80e3019a2eac03281b1037a2e8c0ea81cf17622e9416e807f017e1b9c14e41bd82462ee422d8143169e00d45d380e3037a2ed40668bab049e07445d882dd068207842ce8f91176e020c349424f819a2eac0a18b4f07220b445d789391752082c5d28123177200d45d3856d08b606f45da81b1067e3b2c13486c90d96381c390824f0b3a3e445db851f0aad0e465d2807f1f86048c5dc845b01c603345d581b11d31050e0918bb901c606f45da80cd17560344203840317762ecc5df8d7b09c216742d584e9177a2f045d1829305be050c4b68bb103a22e921bfc3a313610a761d181e483c303345d581231772038c073c2dd0285038e07180e7072106f60918bb9037a288a0e3c59d0bfd06f60de8ba302c6048c53d8bb8837b048c5dc81bd174e039c22c81c7176207445d2896d019a2eac1688baf038e2ec40918bb908b20ff45a780cd175624e45d48269067e1b520e3c12317720ff45a780c5177e360c0f08ba8837b048c5dc8459019a2eac01a81c703962d3c5d28bb101c61e5a091cbbf02462d3c01a8ba7019a2eac53c829d175e0b4407281bc853b0344062828d0c3e0c242548d61137906f60668bab037a2ef4149837f00fe00245d281cf03a22e8c5d8829d06820e920dec1bd03ae2e8a0dec1d3174a07645d880cd17560d040de83a58d8e0e92149c46505262ed21d2c0cd1756048c5a78e1b13590dfe0918b4f1c362ea40668bab00ca06c405f86b91b42381c1d2837f17450e960668bab03aa2ec419d90e686ff048c5a78e1b175203345d5806503620a747e181d111aa2ec214ec0cd175606c47744123819a2eac0918bb103aa07445d18ba5053a3684765429d977e048c5d881d9177a07440e58ba701be0a745da8293174a01fc0668bab00ca06c43528e8317520dfc05f429388d211845e08293176d0dfe0668bab05ae0b441bf429d82462ec40e88ba500fe072c5d380df03b22ef40ea8ba31f862efc0668bab0362119485587811c2236845d782d70d4a2eb474183271751048e5df80cd1756) (ReplayFast.packedGroup 6 0x3345dc806517460fa414e83690571041e0668bb9006a2e9c05f836b044e2ed41778bb6819b03340938bae819b042c5e08065174600d45d380f7039e2ef42348e1b175206d40318069017e1aa446c8107019a0a145d5833f21ce394c22086b4819b042c5e0806501ee01e400f89970199041e46c86a902162f040328ba3006a2e9c0e78bbd08d206d45da81b3003a01442268bb3020e0eec5d583eb050a1674555833904bd01964588065177203dc0e78bbd0226386c5d48035174e01a405f856b03ca11b40938baf04e60afc374869703ad07960328bb903ca2ed215fc6a9118d06ce0858bc11c362ea407b807904ca0a1415c4113806a2e9c0dc81cf1779019601a8ba714f201940dc81b703662ef45d88ba509de13c45da82ef176e11d4089852d083a0dc4820406580ca2ebc7798bb3057e13a44d242bf80ca2ebc7798a771765089e23b898883cb386c0858ba9178207945d782730f7a0ae20f2cef3044d019615f803501c6120417e8bb502c606f45de858d08b600d45d38a790752079437088d905c6055427984ed07221ac40328bab050a1cea1c8c08100fe20b45d68ba506e60eba17ec3fb11610afe01a8ba70ade22c214ec74f006a2e9c1778bb707d20afc5d786ad00d2002c02881ad11e6031c108829d05bb2ed401a8ba707222eac17e85a117524154729870b05b90e465df8035174e0bbc5db808b0c0a0b54034845900ce038c05f874f07221a5c0b18ba3036a0ea435c87e31f5a1f421c8c03507210ad65da8bab056a2ea4105856717820ff48298b4f1ca600d43858391974e0b761d48540856b0bf42da429383722e9a104c1c3038a2a020f1cbbf0506087456041c7841228a45d641af974607040d7414f87fe101435e40cd819a2eaa091c0fb0c2611c4762410b82162ebc2408bbf02463f1c5d380f7169e11c4309814f1756078c5d181c705a209e403086a91dfe2ef428a8293037210ac2ce85cc83c70cfc3bc41c7824612047e3893682472ebc3098471017e048c2f180d301122eb40e3814f1755071e1368bbb0c2611c40e382b507522e9c01a81e2838f071c72142b584da0b443548e530e160ba41548ba91c36078e5a7840507fe2ecc5da81bf87824352091c61308e212a45d785790b0a2ef45d382930372053c5d581c70245053e2d685fa82471aa405f806505a209b4549842b175a2d3c044806901a5042e5df861308e229e407e810b024e16ac5a78bb502320fe408dc9cd1765046625285450951042e5df84710c2617fa080c345021502e605c83f9176902e65608bbe816f03f472b4029801600a400c802b01162edc5df845f176a16ac828400b817e009c010802f01722ed408d8ba500161154232845f08b22ef45db8bb90a5a107408287b68017046c5d2814f174602dc0808021004e02fc0058bbd02322f040df847d01a6048c5dc8fc71d822e9c8578bae8247002c5de8119178206fc091814f174602dc08081e3174e06d4707411980162ef4091811b174a02e45da814f174602dc0808021004e02fc08c8baf1d822ee415a8ba7036a0ff45a7898908ea2edc0418e0e856b002c5de802102362e9408c8baf1d822ee40f1c0b90d9a2ed208cc0b9176a04645d585a100162ef4091814f174602dc01080270836004c0da8ba71e3e1f9a08cc1e3169e046c5d28119005e006c0108027005a29e43a7825b04ba22cc2d38bbe83c702e45da83fd00162ef4091814f1746008401380bf17723c7c2378ba701a606d407b8b4f00162ef408d8ba501722ed40a78ba3016e0404707808307f22edc5d9852d1ae5048e0108027017e035407180d308de2ee2005c02d00162eac0f1833904b6048c35487188247046c5d2812306e62eb4040814f1746070c05b81011c1d078e0058bab0246053c5d181c302362e9405b810103c6052404083731759078e01681e28247002c5d5802d176217ac09181e38d522ebc16e859d0721048e5d88101029e2e8c2f581c3016e05240df81e28017048c05c8bb5056a2f042d0814f1746070c05b810105ba002c0a442b5829e2e8c0e180b70202155c70781bf82362e940178083037e2eda155c5a10836004a0dfc477031210920ddc1c30e39004e791801307d5046e15583a51782046c5d5814f174606ec05b8027017e155c0df89890e3a2d3a0dfc3a5178202e45da847708fa11c40df42ab829e2e8c08d8bab067e2ebc08d8bab01722ed40a78ba30042009c05f864117620ad422a84590556034c7e38b4f0ef22e9a15acbaf0d520ad2320c6a902362eac15a80b9176a053c5d18021004e02fc22a845901a62ee407b8fc7169e42645d343a581722ed408d8bab0b42053c5d183a5067e0b721d2c14f1746046c5d5833f0c810b7605c8bb5029e2e8c0808021004e02fc06a80e301a62ee4237846b177a2f2c5db411b82f2046c0a7802d05ba098a08dc179029e00b408d825b05bb0c7416e411b874a2ebc0bc86c7029e2e8c0dd807f01722ed403180b713862f0408d874f08ce09fc5a786b117521a7c4e943a5805a0e9403f814f174606ec05b81790d8e02e45da86d1177211640808e868da305e4363807f029e2e8c05b8021004e02fc07e80d308aa3842363c59d01722ed40a78ba302020084013802d017e035407186a90aae034c5dc8baf023611bc235828304b62ef45db83391795190605c8bb508ce)) (q (ReplayFast.packedGroup 6 0x2d3c13786a900c20012066c007176a11b4014806f00222d3c022806517561aa405f8e9d175a3e442ce82cb15262ecc2028bbb09d213845d181c3177900a60668029177103360718bbd008a01945d582d10d5200445a7826f019a06bc5d88007176a01bc22e845717822edc0458ed8805302fc0038bb500de00a45e0846301bd00a60718bbd008a01945d582d10d5200445a7826f019a06bc5d88007176a01bc0148ed881c7001c5da806f017e116c2308bb901bf38ac5db40cd800e2ed42778bbd08b611a406f8bb8800f03340088b4f07fe2eec0718007174613940b082931779001e0038065022d001e0328bab020e2ee40808011169e011413782d104a2385c34f86f90e621aa4039800707d504062d080de81c7038c066c45f08ca2edc0668bbc81c7041c5dc804500ca2eac16886a90556037e0858bc0819b041c5dc846f00222d3c1fc8961050e128a032c06d008a00445a780bf00ca2ee47158bb701be2ed413c80cc81bf01945dc806d017e11b4069802b177e16bc77a40cd80ca2ee40368045017e03345de846f1d3a034c5d6810b1782176c06f846f00222d3c4b084a881bf2efc5d686a90c061bf45d4827f0fc103360328bb9008a00445a783ff177e042c5dd8bc102820b541df845f01061aa40088b4f00c21ad439583eb05aa1aa40088b4f00c23a2434f859d1fc2274c5d44065977e01940894035859e00d2032c0450d5200445a780610b5e413c3428ba9177a00ec13a845b00ca2f0410e82d504c608247c88bb7010637f2032c5af017e11ec0934045975e2efc06f8065177201145d585af03c501160088b4f04e22ebc06f806f019a02fc0718ba902362eb472186f11c9201140808e8b176d04060718ba902362eb45d780cd1c861bc472480450202037c0378bbf017e034c3ef85ab1782176c3f04045841e0b5c040810100ca2ee45d780df00222d3c030845508f211cc23d82d9177a2edc5e08bb1049e0114183411b80ca2ee45d78bbf00222d3c08cc7ed129d038e0328bb9175e037c03780cd00222d3c05f80e2820301945dc8baf01be01bc0668bbf00222d3c05f826505120a0c5d48bab01c7038c34f8e17041a41545d68bc108f63a72071c011169e038c7414065975e037c03780cd177e00445a780bf14f2042c30f846d17823a7408c84a9175a0b6c0808bab041e01941328289049a2ea470b803b0d3e43445d385851776101408d4065817e2efc06f846d02022eac0328e8482030a0c2d7903480cb2efc30f80df08da29e40a2810b178202fc0378e9d175a0b6c0668309041e0e740088b4f017e0994144824d17521dfc70b803b010e1a7c5d290d10de6019206fc0cd177e00445a78a79176a04040a1810b0c3e2f0406f8bab05be051442983091752099401d820b049a069470b8ba70d3e43420a2c4a50232362a06fc0df02022efc05f806d0506279474e8faa81bf2efc0a1861f01be2eac141830a81bf2ed40a18bbf0c3e04040088b4f028a037c5d381a580222d3c1ff84a90b0a2eea0a2c14302162f0416f8bb508ce2efc30f8101019a00445a7814507fe12a45dd89610b0a2ef45d381b90025050e0898bb882032ed40668bbf00222d3c0a18101034a328451541a5834a0bec0838bb900222d3c1fc8bb3088612842a183dc834b03340a18bbf00222d3c184861f1455051600885b8820303345da8143177e00445a78101028a0c2430d8f5f04ee08f45d4414580222d3c0d282c1138104065da8011169e28ac066814308aa033c0658bbf017e042c30f8eaf08d62f041848bbd176e0a9c30f8101175605145d48327175a176c3b94101877e0fac394872d1c9236840dd8339041204044ec41bb84b6252c14f4145854e415410586f11c92175c1278e7f05762eb20a1cbbf00222d3c132828905062ea45d581431782415437c873107fa2ee42358fdd176d050e0088145169d03360088b4f019a2eac0a18bb5036716845e08145821628aa0a1cbbf0b3a050c5dc861f08da12a480c85cc828700445a780cd1756038c0a1847908f62ef45e082df080e2eec27481bb1745050e0088b4f0b3a1d7a032c065176105060dc81c3174e05845d1412780de034c01583f2819b16745df8283019a17445dc40cd8b3a2efc14180bf206a0334089cbb5020f004451140cd83c60512032c3ad174d00d615482ec80232efc01a8ba700ca2e8c03181b5019a2ee4071801104ca0a34142828b175e2eac5d488d907520cfc87386f51ca6381c6d086e70e161bac15f82f10012121c35c4011819a2ee40718035174e01945d181b500c6041c5d788d902262f040088bb50b5643547c88143176e2ef47eb856d11a1004601a8ba700ca2e8c0668bb901c6041c5d788d908b206d42268127215e1a4c008833907d616741308116824f041c5d788d900ca2e8c0668bb908b200d45d381b501c611341fd8bbb02262f041778bb708ee0024006814107d6389c2ce85fb0dca07844b28bbc8227041c5d780cd1772044c5da8a7b176a03345dc829d1756106c15a82dc822703345dc845d020e2ebc46c80e3006a2e9c0328ba3036a018c1d481bd177a15b415f86e90dc21a5c3588541010200241368bad13622eac19c894a820f00d45d381fb019a2ee40718065174606d403180f5020e2f0422e893900f22ea400f817102262ed44cb8bab067e0b7c3d290e68227) (ReplayFast.packedGroup 6 0x84e03e80610d89083623882ea841302e441b41fb8a92134a0f2c5870ee216220f1c263051d07860e8839a83b70e342a8892c83af209c77641cf9b9a3bb40998eb8838f01b431c88ae838311f430041bd8c221a0a0ddc06f110d06ce47b83d711fd06be02d8ece834b114c29f8425089505f607090d107522fea0a7c2751e0505366a18d2b08062e72088c1111e9105263768348828707fc6f541418aba163423684f68237080c7984119821a062a029c053207d045e07680a780a6029a089c2571241042e3ba827104d22daa083c02d003608fa080c48d0c0d038e2f3823503b5037e0a8831917cd03362f382fb0c5102fe1ed90be8173245c77640b5862222ba032c5e90599012e1888eed1b9a0ec41a580591fd901162a1858e805303242018b8e8027179c2f484a48023143c7b3400f85e60eda006c0f10149002e2f4875a801304244694007832a1eaa002c44b0bd236a429f84528003001c5d18011048a00040028011169e03e45d782d105a62eac5d8800b001e09d40048ba8801700147e38011169e03e45d7897d00020b4c5d882cf175a0b545e082d1175602ec00280d5018200445a7800b1ab60d0c1a3890b13b61a7a000c0050002004c0068fc68027001c5d18011156500360068bb500222d3c22d8690801b001c5d18005002211647e38ab280130014108826504ba19ac06180c100222d3c0058a790686004a000c005018603040088b4f001629e4000800917560034132800f06860d1c13b8ba90422004e02580b91765003e132800500222d3c1308df9175209d45d78bbf01fa16bc4be8bb8801b00340008009175618240038ba3000a03540088b4f00c237f4001803b02922ea419c8028801300043048009001b00140038ba3036a2e9c7e381c3177a00445a786cd080e26d45da400980122ebc0038ba300221e045a74009800e2e8c00280d500222d3c07c8ba7036a1c72000c0071746001406a80c700222d3c0308bb1038200045d780fd177200245d583411de22efc0078ba88013001c5d18011169e00140008baf01f22e9c0068bb101aa43ac5d4803b00261e8c03980091561004e0088b4f000a03f45dc826504b6086c05a4001801a00445a7800104ea09bc05f8ba904222eaa000c00501aa00445a7800717462ec40e080010b862eaa000c00d00222d3c000803b008900060038ba3176207040088b4f00c2001406a8dfd001a2ec40038ba3010200040048bad00262ea410980bf1562019205fc011169e0994137825b1755019600280d5002201cc5a74013976200445a78009000e2e8c0e0800501aa0cf4066400d976200345d5801300ca2ecc0058081175a08640418bb7000a030c3c18ba900120ce40038ba3038203540088b4f017e2ebc066c6eb1c16274a05fc007000a004407c816c80cb00140088b4f00ca2ebc07e84031771019600980090672001c5d181c1000a01947e38ba70dd61b2438f8f1480cb00442018b4e80270ce4009800501aa00445a7806117723f1c07e8ba712fe2eba009c007174607040088b4f0672004c3478bae80970844494401380222d3c18c80b4801f004c35a81491ca6003c201825317660ff42ce8d7b1769004e00280fd177200445a7808102322eb2006c007048e0d22003c005000e03f45dc8011169e101c5dd84e912f9001e0068bb509d22eec5d7800717560b440088b4f04de001406a84071772004c0a786e70b3a25c2009c00d176a13bc5de84e917762ebc00280fb174e06e42b582be801b00445a78baf000e2eac006814d177900361688011169e09bc0028465001a06e4509400d800a03540088b4f0366004a003c00500222d3c0068bb509d22eec2038006801b05545d7800501aa00445a7800d0d3e274c022cba9005308444bb825a801b05545d78029177a003416a82cf1782273c5d6400d80222ebc37d800d0b3a012c7f08d5104c6071c5d4400d88ca1c9c00280d500222d3c03083eb07fa00347e382930d6100a6002801113e63bfa003cfc702ed001601480051772001c5da8011169e01145d181c30d2101160028bb9000e2ed40088b4f09d20dfa014c0cd175a02240148007176a01bc022806517560b440088b4f0d52018405f80df0d6a020c5db847301a5037e0668bad0112001c5da806f017e034c7298011169e018402286a9005201945d582d1000e2ed42398bb7010639e4367826f08f22ef47eb8707000a2ee423d8bc10c0a0bc41ce80cd175a02fc06f8bb107360ce41b9824b174a003c28f817c81bf01140328bab05a21aa40088b4f00c2001c5da8473176e11e45de8fd70e0e00145dc847b178218145e940cd800a2ee40148007176a01140328bab05a200445a7826f0d52018410784fd1fc6167437f840317660f047c88eef176e2f042ed82a0800b042c0038bb500222d3c0228065175609bc35480df0b3a35f45d9803d000a389439c4005800e2ed423680df0b3a0fcc1dc80cd176e2f0405f806f000a3a745d685db177e00a453c8411084e1294763861901c62ef40dc8583174d038e277857d20e9037e0668bb71782001c5da846d017e01bc74e8bad0bb601945d5820f008a0b440088b4f04de390c3788e49054100160668bb701060014022806517560b4435480cd176e020c0088b4f00c200a40038bb504de16746be8bb3007a37f2002c029008a01945d582d10022))) (q (q (ReplayFast.packedGroup 6 0x4ba187c51705df068c0358069040605d2170c0a300c909f609b82ee825f04bc0b6423b80de01b403580c91ee1068e41881a304760d74411423b9b8a2162104c06d0be2204c18741a380da24820c9c0cf01863b120c8c06d00d60cf419d8c68831f1c4c48f838b1111058e2598d54828f0bfc0a3415b99aa09c45ba414783fe0eda087c6430c7e191439d85c0817b175c2e040bb8fde0eda048c27f133501fe03f8b730ce62e4203fcb991a4a0fe4699407d80fa064c0c88c3a80fb00040c78be280f325cc1eb896a809f28bc2a98a38807f013c108827d085a01e412d8835007e19ac060806909b20c441e58208807f09f40278079007e20d42d8821104b610b412080c100d20c4428f403f80d2013c108827d085a096c03c80c1007e14042b58546807f00fc13e804f00f203dc06a8939073602b4048806300fe02f408781691826342465f8d3900fa06d41d4854108ba02ec711410f809e09f4108899304b502f603f809104fa013c03c821104b60ce407b839b015a30446988cbd02d2315c05d8f1a80ff09f40278079106a01a4060821104b6121c056839b01aa03dc19c866b0b4e00fc05e809100fe264c0b48d45198a307c233807d0d2502f621682110856090203fc3f508b2024409e803f04fa013c03c883500d20304108825b090e169c335833901aa0e6c216824113260c446f2834d02d2130465b8c9b036a01fa048c04f04fa084412d89390ad615b4034804f04fa01e441a80c10422096c243803f0122159c2b5806704fa013c03c88350b4e084412d866b01ee0354060839b015a10b45e28c89190a318403e84670c0a05c408783a9017a0d0c1e283f518f502f61a68c75047606dc1538e22812324e40488c6b02c63422048c09101770a9c0d14091807e09f4027807901ee03541cd80ad012231fc6418c5f178631f40b48605184621441d4870f0d5d024613e8939073602b43e2815b02c61c0c62c8c131a2232fc0ca892a807f09f4108825b067224e41cd80ad007e068c15380bb017a02443e281631a220b4c68440bd817a0b5460b8d3919863c6c0b48c5a817b34246568c0702d2133a05dc939007e09f40278079106a01a4108825b034603dc1cd80ad01760844216855d054e19ac1208425079e02f469a84011a3902f616a85570802341205dc03f009e09f4108825b1272264c0ad809199060b54635403f834601a4027827d00f220d4060821104b6167401f80bd01760ce40a386cb0e620fac1dc8209048100fe49c809105c20b5401f856f0f8a058c681456f84fa013c108825b127215b6637856782d2264a01fc09105aa013c13e8079054e03dc49c803f07f631b201fc2d505c202ec13e804f00f203dc49c839b015a1f140ad8c051a0232ac627856f007e06545f54091809e09f4108825b127202442b38c708123013c13e821104b60a9c05d839b015a0b4c04885670ada09f4027807901ee0fec643409182c605a46328bc9184a00fc0ca83a9012115b664487c51a2915ae13e804f0422096c2b3c15b132515762ae8d0b05b633ba2aec2cf05aa33d2260c4c1143d01fe03f8e588983021c6ae84c10231155e68b80631a0e30446978cbd05aa118c0da8f0e8a8f19b427d90790c8a147a2a0cd310c0a3422041c64d14350206040807d01062ff228fc7af10d513f651c8a4b14922d44517434d8cd60d32278c12b09ad0d36188834c879f022c1e782088983191c25fc4c1097e00ca1adc35b1396239c1b389a086b713c4489835b13dd13c61af835d11e113b627684f111220d7c45044f186b60d9c44c44ed90ce21c41ae886889b3013c12043cf879e2052267cf1b18a1121e33582110b7609042cb8208823f047c2c5446581123642229cd2d19e6176c68f444d8372070c631410f80d201340874345868a098a220c4b909f107260ea81c9076639da215c3111b9a191c2678ece884b0174108824100da02244a583111b9a24a40968ece883b03f4254441b8a8a1264314844f01de0eea1f4c63f0c8616f21ddc44f218611221d2c6991c5a38f21d0c4b10022143c154812b0782134a1cdc0f31da50e4600c89de86ff00bc00f813a86f701741e3437581ae40121b8c4b11f350dae37187630c9a0f5c24485031f1615dc0ca843686d340dc4b5434b922627bc1b08990868f251c7d188ee868328ec4778a3c864f260c44481df12c50c2e24c8628860f156415942fd90be222a177c10920d10bb631f84fa85d70f5c24484090ede3f44038906e85bb373c26442d993da0b2e64b898e857f263c5058a4a826b282c4c7412b825604d401942bb86f636da15cc6530b21083607e820c856b17a462940f581ea1b0a0d1c04f03450aae17d88a88553143c502429f8bce23a20d3c53d1e75045e0d38116853b12c44fa419f8c9a067a149c2df12f1047e29d811e822b006c08a428b8bca3fca143c0ed1e4109de44784d884e701646ea426d8a8a163a134c52d1b29032631e90f0805300a406483ff07f60fdc5c24029805209a42028401171909a668b8407170500a60148d1884c304dc008425f9cc6375a050c5e906ea0284290425d8cb6379a129c38d0f61093e2a38fa71ead092e1d0877c848f151c4ac41e583ca3e6a122c38b0f41090e2a18954805300a4698422780ba195c121421d87ba0f8c02b8d8e8437086c52785f314a1086e2f785f11499) (ReplayFast.packedGroup 6 0x1a220dc67d0c510f6e2f2841a827304e428f40298a9200a426a84d307b204aa014c549096a00a409583db09b5157629f90a30a6202642124241858e090416443718bca3fda14ec29d06e1155e4f384d48a8f1a04311437187c20dc22a0c385203d01ee259807a8a430764034451f825a00ca18ec31d126513c661a898e80f7194c03d8e3e89c70e141c4896289b30c446e6806b066113464f483631315133e7ba8313066208bc11b865509830444094833c897712ec19e4205840a0bfc1db44bf8bde0402176c1c705d90c2e2f2830a83cb12c42a181e4895b142c1b841e5a01a142c0f244418ab21102136c49904d9093e1798df2848f07f4804824f048d12ae2a2903a8483015412043198632074c1bc4487860a3702232c2ff00d1116609b8f64885b04dc6e6442b831604640838336815703bc055400980121192212c009097d1056004851e879f002427843c5801237b21d0c009074109ce004827282570024095439b80121fda127c009049d028600480a08223002408843518012166219ec0090d190c3e004882a861b00243c140b7801202da17cc0090d7d0bbe004883e85db002433a42eb80120be213ec0090d11097e004883684770024506418180120602104c00911e5071e0048edc834700244234105801204120c9c00906a106460048fac82ff00240bf414580121482097c00919b104260048e9c81a700247e740af801202ba067c0091d350326004876a8187002478f40a580123b62037c0091db501b60048db480d700243cf40698012034a019c009006500a60048d52804b105407683bb014a007c6ca402384ae02d2010c50f1ef5005e004830c80270f640fd40099b8a0e6c13e884b0012004c01480c90346005c3ea82f305121fa401087fd0a1208ec60c402184fa01bc035812f13560cc43e0881b0c8a18fc1c5865d0cc613ea00bc0091096141400b86590ce21e543b387930e661e343a581a3005201ac1758023091e008418088548043212c00b80090026141406486590ce21e343a587950ece1e4c399806b05d626ac01490770fa6097c08e90070041008e00480130a0a032432c86710f2a1d9c3c6874b005201ac03485770ae207742a8816d067a04741989007051241dc061402198a61f5a00bc27d1096002401481a300da01ac0348021002e009409d816d03ba0eb41a480cf0c5a1974011842b0fe5033e035806d06920424425850500de12ac2a884ff0972154c0c940258212212c0048505034601bc036806b00d207d40b6811d004612b431684ff0aa21ea41c68349079e0d64187402380121414617400980520b8c06481a30fca0c0417988630fe2002401188ed10220e1c2898f891095008e01480c90fca004c1448d9e801300a406487e500260a24037806b00120bb4198401390b201bc0348025002e004c0118dc905de212c28483e31269008e00480138346004c01480c9019e01bc0348025002e26ac289850f1096008c08e825f06020f8c20e807e8047144c425850f002626ac0d180290192033c01280170046097c18083e3083a0f12011c5130a02004c4d580290192071c3e6819100460cc44d4833c804700a40098513038e195401140c38fae314c3e940238052068c06780c300de01a40128017004608fc26882fb028a01fa0e3c1a3019e01bc034802506021074268807e802714040d18013038e1094101909b205a2bb47ab41c784fa140411d81091096071c104830f0cb20d641e7c0290192068c3e68301085a20a2187c109109600a406481a30f961fcc180865d085a203a104c0c90052068c067806f00da01ac034811d02da0eb40fa87b5060217f42df845918361fcc407880b032208220e3cc190ff9064e2b987fe8027004c06483cf0052068c036806b061e064c21283ad0602212c1a4825e802700a40d1806d00d2005c01184870afe267c01480c9019e030c3e583590f9a071c341861d00260c22243c1a30052032406780c3083a249418082fb0a9a1f2c7838359038e1f321e7c167061d00261778008861f01ac0348021002e05b484d827d027500a60d18df3061e00a442c85951096068c24080cf018612a47a285c903ba14242bb87650f1e35c4427430f81921f6a014c029061e09f4014c06f00d20f3c01442ed8c8a0bb21e7c1a307d60f3a216c50900de01ac6d88f5d0aa242ea11dc06d00d60d24576823a84bf01a4035816d03ba05cc28087cd06b2097c3e543cf834601a4035816d03ea077421281730a02212c1e7906b078a10b412fc333067a154412f442d80da212c1e7806b085a154427184591836225c25544598f7e0d643dd442d879e08ec40283590857306c3df4029a0d600a2212c1a300d601a4101816c879f068c1e78e090f8d0f3e420806f00d241ac01481a3079e0fae0b383b6879f0f140908f7510210f16037806916ae315c62a83f916b5032642c80c90737144c17743438ba601fa064c39b10960d7c064881b06ca1fcc3a2826500d6375c3c687930f2a1d2c399876705d620641e285510aa63f2419e881d06620ccc29f816706850f166eb878b1aae19640d184ab1cd21e72064c36500de01b4035859f016a03247b9838d0e9226a21cdc30f04fb143c13e87768687068c00b802306863d7a1a6c26714bd0d0e1db82c1047d0cf6037806b212d0cee2f28f5e825f068c035806903ea)) (q (ReplayFast.packedGroup 6 0x3902001c0d701a2165417d81e90602367c7ba805900060fc4239847b07da097c10a85d30856151c78540038b2a035c7ba8d9f0626056c2ca82fb01ae3dd46cf81a90602285c1d6838d08aa02fc055832308fe17b430a8dab000605743b4400397da02041ce8002835316540f480d71eea367c02c8301142e372405f847702521f241a180d98cd20d442e240d79eea07a42c580d70b2a0c1417d81e900d2372405f80ab06020e7432a83ad03b207447ac81a90a9e3d7c0de83dd0c36053427384dd026604a439d859707e6159c08580d881af165418281e900d2372405f858b03b2074406b81a90373153c7af83dd0c3601fa06bc30105f607a4182806911c2035c31f81d903a215ac210415b81a21584097c11920f903ae26a81ba81af07242dc812f09fd02fe2ca83051d8e200405f83ad1eea03ac4ba40bf8b2a0c14251845508d6187c10688010caa196c763848105f602ac1808a171b3e0c4c7ba8591023a37242a7851d097206a46d5864102f218ec0dc84df04920f541ef83b902b6282406b8271041e02fc22682a104262fa43c88bc685430b7c16b8cfe841f21bc46786db11f1056e32d854f0a3a056a0dcc65b0a9e147418284a308aa11ac30f820d10023b1c17d80ab060207ec1ef83b902b601840dc827101ad06e603080d7041e0a841ff8cc11a7630540dc82128543164c2e18c20841f428416f83ff1a99056e18284a308aa11ac30f820d05f602ac18084b702b62dd45b8863d041e0a84380873d08262e4a25bcb53096e170a2cac3b703fe0ec40e581e9062616547ba8d9f0266059c0ac86630ba20fc423d83ed0c4e18242e945d189ee11f42b083250ba1198e763880109ed163e2c7858901fa1874252c46f0949164e69e859319f5031e06383088cb71874250462d8b1e16342af89fa8c43085c05846178ed23aac0a641fb83f624d225dc865097600ca1b6cb5918aa0fe462b411f8ba60db2082c395020a047a0a6c14d0c2e10142008b988c2f2e2c2038d24823f114c3aa82a50ab2043408f44438bca3d7c2218629037e18922d3c5a70912123c47d45a79212122c47a45a188da13b21cdc3b707360ec22a3c6810a8e188443d877e8ab702a41f0445386261d542d38118887707e448840cd819a3cc21ecc0c106110db6250807e83c717240f142db80b60f8a06cc1b3197632746068dc31715033680780cc800703646fb800282b7187430b815b08761d4a06ccb7116ea2d9c5a98b5f05ae036419f86928007156c1ec836d000600dc38a86c110e642ac5e340d781022fdc6758ca719ca335467680d70372176c20982db0d65092622984b716e209245c58b9117420f5c31644538cb609c40d984531a3634b42d089148cb7337c1fc8ce28c9b176403f464786620c540f1464180b23a3231ec2d705be2dda316c5a113fd183621d8fbc85e30bc474080728bb317641f1460b9b9a0c4448d815d069d164e2ed8d4c85d3038416882e90e161a8c729896e8ac711b420e415b82b612da2adc27119c60ff4673415b84e2056c67685db19c914de131829687b30db438b86a521a20dd41ec44d580b6017419b44b797262dd42ed8ba087b32f8c1fe8bde80030dd476a800083f72dbc84340bf9a9e33f42ed8d3e802f152425b81fb09aa0f6409680bf002d14a62448a0689db1074259ccc7076d110632a85c5143e43ac80d4249936624041248a1c860f05947fe429b8cda144c0aa8440841312cc10483c30a6d04c609889c70e8204c4337864b06b604e44e285930be60c1c8008fe705360e34796430793420e0c493866f070a21b44af84ec82031234080855b2212182c47582d503723852012c5e5004904c6294813103c109862a4826084db143c25881fa804b144c2a2826d09320c1c01282b2850f0a1c0bb41318a5219bc4af835a825704c43c485630255181e0cb855a8ac70c7c151837d086b1b5c08c4209896622ec306400b8e7e082400541f98bde07e47b084350ac6181a243c48f13f10e66328885c817f191405f43198bca121a187c39906310bbe06382ee8107192c041427d8cda0c3a13cc0611bf9032e065827c833f0f5c0cf417d84f205f20a7c03b029d186607289508c2303844ea44cf81f62a6a177c0cb05dd0f4e321863f0c8a0f4c60785c4827307a426740bf862a04e405f81a28c13068c30444b78c8a12dc25a80168bbf220c2ef460984be00b400b45ff846e34a22fec20302ed0fa623885fc81c7191431f873b07d1027e04f80e28bd7061c2f185350c8a24322f1c1870a6d043e31c810e8ba304646d645c390de233c04788f88b7f0a6486282968b73072438483b283c30c4c6cf81e10b6b0c4c6cf8dab06ed169e15285a68b6307b40ba45a7872a3cb21a4c54707620d2431441e58ab207922cfc50f00511666289824683c307846d6452986b214a22cbc3510b7916561ca81c703fe06422c8c5f707e216fa2c5c3b1076607b40364157897a055a2bfc2f31c89129e101806f9be60ecc2c4806f0b1d127e7ef8dbf094d0e5e24f84971dd505461cb815082af19b40ab40cd933a03341cd8c988ae7127424a80688ae3031c06882068a571034295456f87123cca2b6c38b033115ae29c841f0662159e018801f047d147e32c8e4c89b705c40ba804d1aed0d261cd83b6808b145c1018044818b0314063856482a305441a444d38732) (q (ReplayFast.packedGroup 6 0x5c7c58a1a81b33dd418989691b3e08bc05e40c78cce0c441a7815d0cf100ae4af807f0cda04941c68f751b3e0c446d6810d03d208dc11780330caa0f2c0888a0101ae14044d44019803200aa05fc27f1dd900ae01583e3127902166e6807e802f005c042892e817b1d5405e8118810b005c04240bd854a1b5a05cc03702f902c65078aa4815701dc1008174810b0e1443f408199920ea4686407f8006257c0f0406b943601661eb8a02809714cc29c86810c1a14bc20f401787160e0c45040059a262e041fe8d1080073dd400183071b3d000e43680031be6000c1018d9f0006001417d81e907660c04289817702ea0cbc02c8397009500160018df3000640646cf80050466175c11c84ab0caa0adc1608f5f1f3a14ec0358f75065e005a035cf5f0caa160c2c08616802f000c28981751a6e0df2002c0031be6000c00285130bf900166cf8003065e01640028017075a0c2407e804ba1b6041c289862d06f900166cf832f03d2000c1178017075a0014025810507b9012e6cf81e9002e0eb41448003040a08bc02c851304be05d477583ed03f5008e28584ad07820a7200bd0150005001632a850b002e142c2a1858e8007371400183931edd000e00280030bca0cec02581e9069201ac2e98f75000a01ac02586470466008c7c8800307620edc0f481cb088637ec2b9844a80d707a4025802307e20f12025c0050046000c18082fb03d2012c7c8806b066e0ccc72580eb00fe112a035c04b000a0bec1808003004637242888d9f00b201ac03fc5671de901ae7c885d90895012e7ba800506020bec0f4802307e201b40e480030caa14440258059065e08fc0f6862102e9012e1f783f10cd207a418085e50caa0cc4322864301d61cec0d2861f041a1492002c0231b92001402585a11eea01ac2ea808100b20f1c03f408180d617540f48331062a03ac099825f07da13b403fc3eb029901ae05f8646809707a47ba802307e200146e4807f00b20f1c276832f00b2012c1f7865500d6175c11f82170162053203fc3ef0251012e32a803900b20cbc11784bb0b4a16cc14b4039853216bc14740058046372400185630096001419b833321d6392c321831701d6112c1e48f9102fe397c5124005800637240118563009600147c88d9f1c96016401c404b803202140458039878e112a002c0231b92000c32a866907e20fbc20e80390252392c02c832f00963b3c002404b865e016472583f1083a195408385d9067a112c25c8da88073008c3348dc90caa00e419881af045e08dc14481b9029900e601183ef0bfe068a011c003007217946298023076e012c1d840239eea372401c800303d2008c03f82fb060a367c02c856721b6020424a82ec8103174c326407f8bca314c7a28301216a012e7ba85e5114e43944718d9a807307a401180390baa367c025805d047201fc05580808097012c7ba4081876e3624040404b9b3e37240f4802300721754001804b07c601ac03f81fb02ce0edc055c0c70839012e6ce85d5073a159c153804b16f6244c0558dd70f261e2c487869d1aae1f643ee843a8157141c47e404b865e1754025871b083a40f4097404b8ace0adc72585e9065e01fc3e490a3086a41f201cc1e90046000c2e685bf06260cc4199822f12d20bfc2da8453207a071a011c6690006008c2f28c530272012c199833100b237e401c802d042e03642e086150bee0f12025c6690c8a190c025888103da020419b8df91caa1712025c10f0c860edc1d986150881008e33481390046012c19980590072085c10880bc809704e405540398caa0cbc260402381560cc2001cdc500963bb40858023104e000c250804b1dda373405c810b004600e41888655016a121426e85af0c2d00e6188866d0caa0f2c258812d1b2e09cc82883910bae121441984e90299008e188866d0caa0f2c05c8eed1e8608bc0119051117e009c25e8115037200e2085c04b0cda0c4405c8003094219546e48ef700fe000c2eb804b0cda0c4405c80030942195401185cd1b923bdc03f404b9b8a000c250815b009607a417f810b023e37240d4822f046e0a240d986170373195405883cd04bd06ce19781a307da185c03484e903da05b20d4c5cd0351047e00184a11b92047c08580030b99035e06b84fe83530cc414a831504c5042e02581e902160fbc0d4822f046e097a0d4c1e9066e04a619881330345042e025815b000612846e4810b023f0f7403f410b83d20a24141833706620f7409983d30c11012e7ba815b0366000c6e4810b00b20cbc08f812900961954118905100560f2c1f682eb09ce13cc2d8411f87ba047a085c5d5021606a20d9c15b000619a40d98337066643ac32185d70b7a397c08741b39b92000c25085d707ba06a40858059065e04a40d980030942195430b80b103d20d420d9c5d700fd042e198810b062a096a025c0c70095056e001815b036617342df41b38272056e0ad83330caa000c6e4863f0c8a175c0d4873b16f506a625083dd0366169c692415b9b92000c25081330bae0edc0b3861681af057427a40bf845e173429b40ab8bae043a025c56707e5000e6e2859506020bec001866d00960eb43368eed0c1620e2001c595060202fc6e480d700060ecc05583f107da3dd40b383df0ba60532055c0d70b2a000c1d98dc9017e02042b081b88103229c19986450c7e) (ReplayFast.packedGroup 6 0x8c0a885430a2e0502011c02302160522011c1b90292008c2ef8723035d06ee4ee836312f504be82b8dd70f2a1d9c0dd8327025d06ee1b1812118722772011d0b7004504be7be897a804705240978943131e19641c3802321ae28620dcc1490a1206cc1968166836708a41b3836512c505266e2814913220d843d989ee829337144c88dc5122637144a283870c9e044c5228a4904a63f9a097c12f02920d944c181490a12123c0978365123e375c17288768293371451c812f1b8a123c4c08991105e2512097c12f0292042e6e2898312760e1c011810a829304bc6e28a38825f05240d98509025e17820d9c1491b8a244a0d7c0231136275a0bfc8c51b96286a0a4c14902fe14242ef85e082ff05246e28705091e26044f782e7128905262478dc50292264428482c3113e262a0a4cdc51302227c301807b02fe14040588509005205220bfc48f035e0e1c2d4817f148906be49f82c3128906ae2b988ac83530e040c041a5813a03fa0d1c5f31c3d064e76483e109ad054608780170a26091c08d410f84ae054433581550a26043a01fc5e70c52188c24b8600804b00fc012418585ee095c2e4827d046a0a4202ac48f02fd003602a800c8303197c2f88695049639320bfc5f1200505b62e68d24812b17942b9816d209a02520b6c5e50ae601a414583ba829317e425085cd0436352c0a1c9fd0a5228fa0a0c2030b121d1c0aa88390cca0522087cd5f0285037e00b81ce80f70c6c087403f82aa144c055811303ee037a011c02302b6167c18d8259115d008e6e5842d0cda008c022807b007d017e1c9805e81bf05043b0855f00d1027e17b82e1045a027c33680df030215cc017800a827f18e409f415b8a922f3a01fc9f7055211e4287810d21c607343ab803f107104d628981f7026a20e414288ae8287050c27d814d87e201a209ac639073d040608086708147028c0d582f3026a440a09cc2f31c1104d61b990228267240c598412780621b62080c7950ece1e4c34e878d0e6a3ca4080411f8d06111425641158ab24402082c499199e0dc204acf27012903365088848809b17240664045808a01344e88105002e4382082c045009a0da203cc4e307022222026c04d00f20d8c08280790c9622244c184890a121ee2082c105008a008c3a0410580f20d8c4448973070a047a03cc105002e01e4022866f08b20d6a087c255115d0416022889d09c601e4325874113ee154401189e31bb6108a03cc0450cde01e400b8eed06b501e6022889d09c6047c4eb404d9dda0132011c0230551013609880458f66011400180c6808b005c0828045009a25ac1c488a2808b011400b850911720e244c1404d802e04140c782a704ca01141ce8dd70f261e2c34e8d57009a043c403898f100601e2087c38902b5013600b8105031e043c0264105808a04142d489f8820b041432c8de70a12011400b898306b2227c4df41058cde041408a81050cb2011400b864b0272379c3bd85091466053451b410f8a1e043a082c301008a013400b85e10a12260c1ac8105137d04562e682f305320a441d88f0d058a0e4c6a8410f853e3c3415583011e623264066828f022e172410c834502e504163c2810e80f307e44c6404d808a19bc058804d008a01e42f083891146375c7e5815a80f3013402280171306263c4b5888912e6375c2f080790209013600b8301022a063c85a82ab053e03341c982a300990456022866f021702c42f0404d9e1a078a022c04d008a03f608a8df2809b011480b82031dda19b4289810b107237cc026828101fa0c7409d411b8406144c08588390182041e03a813a808b000c02280c78da62032022c0c7002e041c022824309021544093811b0269049e12780170a9602ba08dc64b0cb239447c3838d05c63a4a083c017049e063c0838359135e047c4d34107802e25cc08f896a81c706144c640c78236367c09380c70bee17b46f98305202a0e340e3854b020d031e0938d9f202e04cc6f98203202a0e341ca81670a02031c72785510b12163433f861f01c6064a093cd9f202e04cc80b90151be60c141c6820302ce14040638fff0b1a125c26d81d50326049c322863f193d059e0c785e082af14f410440c1805e055a009c4b50025024604885d6814303042ae4087810e02820adc8b9118612fc460414d8be23b3209cc18f1bb104ce02285430ca602bc6f9861d07b104be46d8387119901b6036812d838e0ec2088c1dd0221047e28383d7023d04a6258850f079d04962a18bce823f192c6ec878d0cee19c208cc9210a260a143fd40fd8486011407e84a4822b080c0aa810b0a2639b40ba411182aa05b2087cbcf0a7a0436258850f0cda055443e410b8406144c0aa8170820f192c28f41058f2a1d9c3c6874b0a0a181c7e840c78a0e031a075c3891bb1031e0638389070e21e2063c9190716221205fc8dd06e902f60e98068810b005c0eb40818a1e3daa03fca03145e1034524402b947223140ef89ee802f04e400b807f010a418c05f80c7002f0c4c7cf81e900fe3bb411b822f0caa0c4c20a8dcd022219b47a180170056000c05e859b0a7e40f41e586010d06179410d89ef1242280413d827f02ce020200bc0171bca01fa06cc48b090d005e01580030caa07a41898d9f1eea25a41178237023a0364212807f0cda10542cd83cb1b922804280851500d6))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec1dd80ef0c4a18a404485ad018206242e3859d037e03b406a83d51c76012c7af86030aa21a0c03e838d16224334055808b015204ea045c08b15a62a840cb8e4e8117022c42183fd14c5022e0458af107fa297a045c26704160b441268e530e1600d453083fd15f901f6341863906ed012e03e80090bca006c03d804b07b614fc194808b06060eec2f58572811700242f2801b00f614fc03e804b07b60ca43118629011615cc04ac1872022178a045c49d0a7e0294045853480971794004801b00f601f429f85c90b96012c05483010bd6006404a404b803601f404c8131009502662e485e5001201ec29f80890932125424e832909a607ac045c1870ae502262f2844f107a0eea03dc18300f610f2025c5c900fa00242f2853f0096113c2248057107a0eec82586370a45012e03e80090932026c2e5853f0bca3d7c38289810b9205ec0258551010b3cdc298404b8f36355c522834111de012a03ec01b0a7e17947af80490a5a3d02025c8c9144227c42818540803702a429f85e51ebe006c004808b0d0618e47bc890d02de105c0cd804b083218e44868109010a0c6403e40858c721d5400e80890ae618042e483e3115a224c0c88084811714b434186550091012e004801b0a7e179420c804b054a105c04586291282088410f801d0a7e243408480ef05720f8c456408b8012006c29f85e50832012c152821f011224342b9404b9e6e012a00dc5e50a7e1a0c04485e50a7e18dc2f181070c6e14fc2f1801b092a1274084401b8c6e148c004853f0bca0eec22480990ca6195c15240098bca14fc09f801b0bd60ad434182ad002a022c16682c7013a00242b986248117006c2f2853f0d060ad415680a90bd604fc0cd808b057a041a045c0150c720ab42a885e505920ddc04e838d014a189431184810932125426981c70116172428c408b8d1604c4522865f1b4a155200dc13f0bca14fc296841700361a0c31c8015121a0df4084809d093a04d200dc13f0832105c296808b0a7e1794190890d06fa0424067809d059a06ac00d8118827f04fc29f85310c6e3b5a09fc2b5009104d62f282c9059a22b4151830c825f008c4e541258756291208dc5ef07a104662ad80dc822715f440041118f321864383410f855e02fa085caa70d05041e2b990a2818f008c06340c18c62088c212407180460d6a002c005018201c2082c0230e8103f6237852081bf008c15f40d981b2037c5b183fb16c9037e1fe83ff1989036665e8b61080e32fa060c40707fe343a05ac02304c502ae48981e71289028e2a681f50145027e0ec8108810b008c28c407f9c3624e4312407d8046215a03dc63906f901e632783890d2900be017819280e32df41fd8b7e80bf24741bc40598efe171202ac47d1d4d008e0f980230622195402a88ab016a136406f4055810a008a01fc07f09f9009603e8c8d00fa2f54615402380461ecc0d98dc50695008e011802505ee179c02a8059022604d401f4059804a0154737805900be01e40898125206638a202cc0251cde01540118981132223141c485130536044c0608a2f148a049408381ef0352144c0aa80ab0536179c17b8e6f06160414159811900121d6202ac05900aa0094737802300be417c6e58185013e142471484d106d235c424483d70f1a1e4c3ca874b0e661d9c26684090ede0474038811080b3017c02a8023004a39bc0c284d120ae417c2848d710f1a1e543a5876700b20da4262842312c615444fb8e2907ae132202cc0251cde017c02a8023030a134482f85091ae21e543b3878b1aae055482b866d02b638a4097853f2056154440f894713d5015602a818d004a39bc0118a391302264426389ef02fe0e0404f8503140612245248431033e377c517840b0e8501560128e6f1472231402f89ef03be26444c0898700f6280c02a8e29016201ac02c40559cde280c244805480f700947378023030a291451c89ef03be26440ad8e290162048403d8a2f0a7e40bc5248551068d01ee0858f7c80bf42dc012c05f0046009403d857f203227bc4c082d91322044c1c080d880f703f402fc05f004a40642788513022601ec26881491c5217c42838d6303b6356207ec0252032017c4c389ef13020b6408980d98302291202fc10f004b017c0aa80250cde128407e8dcb07ba1ecc27883691c5203641eb852702d903f601287b320be01e42d4405f80f6167c012866f004602c407e805f09e2417c247905f0a9a0554158813f0aa2154c79c902f0375017e179805e81fb01ec2cf80250cde02c43d980fc80b30b7426240258f6600946e2899113de0e040aa82d91472280c246898100460a9c19c84a1023605fc261850300b20f7463c8f8b086e3c6c85c411b932227bc1c08a031302077c02a836b1c5101564fb85510ae900963d98dc5004a008c51c899113de0e040aa898105b204fc79c8055148900963d98dc500f6167c4c082d9147202c42478024820f055441c810702e1042e6e7900680f3138c03c889c81fb415c27185e0804b23143dc89ee8047009401181b30046044c2ef8023004a06bc268850704b9008e011810b01f9043e2cc807b021e052408d4025804a008c07e851b0695009608580230bbe40644c0899120320a6c5178113148a054401281a9940614ac5244151a032044c52289ef0352292a0a4c543074105062f78a488217) (ReplayFast.packedGroup 6 0x1f400a8653007601045378b0d166209d4033c3f9164a0f742238427021e2a32020c0150ca6016c5318a6514d20b4c03383f714ce0f7421c8447084e29ac529845f0082036c15787a7036e071452d8d8914e1016e00a8653080a0ffc58f8b0907ba111c13a8427021e2a2201dca5d15be0ffc5714007802a001c03e803b0ca200e42eb404b8ca6283c5aa403b94e62d1c01bc67f0cfa034453e805b0126042a003c0d9006e03e45398b1b1696001c5a383ff01a235f45994007802a2c3c539807d15ce09d4169858515ae001c7c884e916762afc230809c800f29cc03e8ae71666001c00d4037894201f400a86510cfa00dc16680f1088e12a42e6846d009500de21380370bf6036403e80150ca212a42e680d501e229cc5878ae716362d2c5478b4d00c200ec16981c5055e313201bc42701b201f400a865108aa11b42e680b714e62c3c5738b1b169600dc06d82af00c20b4c0e287a681b303e453980d91652006c20284e1168d03e632885cc81b319446be85cd00fa2b9c58d8b331b12001e539803b002a2c3c13a82d30cfe194c33e8ad7036e036422f8b3b085e0f0c21c8a8f07be001c08540d994e6005458780e101b10246120823c80fb03e403e8a67012211b408981068123005432a86350c66194400d8b1f01220ffc592812301a70edc00f407d8ca6195402e8a7d00fa29a408a8d81054e0f7402f842701a501f603e805d14fa19fc31a86330ca2194c33e865507ba006453980910212007a03ec65307ba195407a81151b020a9c02e8a7d00be005431a86330ca2109c22380bf150a0ffc5478a8d04fe173404881231506167453f83a900f9045602e907e8143017400a86530cfa195411e81271e260f9422380a081f303d43288655003e00541db83b1039603ec07c80231462045413f821104c607c42368068822b005407c86350c66194414b811308da0242089c0151be612ca07cc3d50cfe19f423880f9020e24f4084c015073503e600a81071be6127a069c447017e2a22068c405165102de54784eb009502ae43a810880b302ac57140558ca219548384015816e03e407a828d0506034c51880150c6a18cc31b80d107e2015402c80d7090503e607c8107146203d417f81c6816f041c51880f5022a0c0406980230cfe194c33e8113141e29cc05b8b47083a05a4046810a822703e408380f505e61944180838d0046192432a8a4b132225144e583870cc2050472640d381a603d6328805f0caa03d2069c0f91462008c08380150cfe18d431986390ca619f431b830105e60bfc08a839501a60fc405b828306aa016402a8477011a035c04d83bb07ba0db207cca31020e0ecc0f680f9002a053408386330766017c00a86350ca21954589823b03e2171414180f5818e244a05bc0150c6a18cc1f885c121920fa407a822480b318d431980b700b1005600a86510b9a044a08ac67f0a26129a089c0150bf22d340898a410bde290a089c5f3148d005600a86510caa041c180823d0ba62b9c088c0c7015504262018b28820f1954328801e820b194c20183fd163e02341e182db153d03f602f891280cb037403240f3849e031a077c635133500860108110812f008404b40d9804209e2067c0212105031601090ae818300843c040bd80421242053c0210d75027601087a2812b14ec08a40818102264202fc05f0006371404a408186ca020204ac26500e1022600180c6810337141ab812e80bf371402f835706ca04ba02fc265018e2642029c3591371010e1ab8912804b11bc05e400580060012010c02300860094010836306ce1fd400b87ce808700841ae8025804a000c0118021104a0d6440340258042008c01288170ff20d7c00b87d0804b00840118359102d00866e2885a80232a8454c8605155100362f28e5c800b001409b801e800b40340028dcb004612c4287802101020044340800d02ee05c402881531a6e064c1e0804312b6031472a81ad0262009417b8624808713d431f8333003f041404a8990801b0204287900d1b9612c4006805101e6057c0c982070782073427b400da01a372c2b8808114220e44010850f004e001401184b1008605cc0c58565132a007c0c983c109ea18fc02f40059b963c3428780c10046372c7868117014e014c09b800d01120f9c1e0838f0a1e001406c83a3026227ba044c50f095a261483880c50112154c244809d1a8103061438080803f143c258801f0aae04a43408c46814339ec16640338066051450a40258942050c01288cb114a22f44648433116d01961ee83e300ae019204ec09d080a10045cb409d9a46101c5c44027804e26da04cc275021d009e016802700523afa017cf7b02c600bc0c5404988ea012204ac0231459022e07d81128113008c13b408580461a2a03ec26f05d1011e327804680f707742b6404b94e6006e59983f91651003601182fc8013002400d85e5001a14fc0c1807a801b006c29f85e51ebe00246c0804b001a09a403dc6830c7236b2006c009003614fc2f28f5f1b023bec2f2800d01ba1122025c53f0bca3d7c0248084801b179406e800d08a1006e29f85e50036012c7af8049083209a47a0404b8036177429f804b00f612740c3809501fa14d203dc5730097179429f844f0012006c03d83bb01de189431480890b5a012c29882230141012e2f2853f089e112402b801b0012)) (q (ReplayFast.packedGroup 6 0xabc1138ade80630054584826504ea028456f4021802a2c2407086530cfa19fc00c80070002106c3128b2f09ca2ae4010844f165a015c22b83e3006200d4578826f214e030458a81b5014a03b456840358b5a02d2010c105165d0036329867d0cfe00640308007000200541fe806700e612642bd800d00fa087459b803108be008401a8ae0804300c456980151616001c00086030caa049c4248265034a00840528b16806b2b4c00a8b0b17fe018400380010c0609d455780210d4e2c5c34b80a5006a06941528afe80fb2b4c00a8b0b000e194c1e1842f05b6037454580ff15422b840528195029e2c5a039c65307fa019c2138007002a13940398b0b157601f459b83c3085e0374545809915c101f61fe80151616000433e86250836194c33f8019000e102c22f844f00ae0f8c01880910b5a01f457981b10181024600a8b0b17fe18e432885d3016a099457988af214e030458b81b50c1e02940ff8ad280fb001c23e800100121592039c00708de000431c8009121a1592033c007000218cc31b8b3d093213ec004895a80c704cc2028bf8809709d402585af15cd001e0318007020e28c400a83b702c2133a031c007002a18cc31b84f9216611b4289850d078a041a02ec0e105e101560f68068800f001c02a805d14ae168c537405d802a000420d867d0c4a015402e800700c62cf40ae808d1541018e00a8001083619f4312805500ba001c319863707fa100c03181bf01ae023454f4063964a13a402d405d957642cc0df88e480b72c7c59183fd14cd015602d805d00aa070c59f840314e1017600a8b0b0806298a02ac67d002a000402a841b0b9204f48598f910c4a016c86a83b90062018c301805d14da29c453580390852019c16880b514bd019e22d80a7017a1cf42a9840e80bb100c59f8b3708c202d40608af280b7005400080550cfa189420d813d2166435401881bf0b922c8c5338b07164e116c0e180c1016a2bba02ac13d0002005433e86250836194485985ab0ba5001e31986370a02001c09e84f88073005402a4007800e00e202acbff01d2298a01cc00114da00e401dc093154100e600a867d0c4a106c31986370e6e06fc06b40078cfe14042c3840714e2295c003809314aa002e00a8159076d001e2b48054800300e401d8015051e194c02d800114ce3afc1ee80070cfe19f432a80dd00ba00c41e18d81089e002c21f84828003001c02d8a6d0002194432a83f514d229cc2e685ab00f9016e000803904ca00ec003865100ce2bcc168805b16461cdc1fc8b3d165e2d042e6859d164600f400a8bff00e61a7c70b8251067e13a455d405b800e00ec0338af3002a2ffc01c82650cfe1944329867d0caa0f7475f8b410b9a167402d80dd00ba00c41e18d81089e002c15e814b15fe2a8472186ef1da9019e000803904ca00ec329840307fa019c57b8aef15e20f7443a837b037e109c5418ad915f20b5430283a480cf0ff420180010072099400386510caa016c4a685cd0b3a024484785ab00ce2caa048c67f0ca619f432a83dd1d7e037402e837b00620f0c6c0844f00160af41bf8afd153e390c37786f680b700e401d80d0800300e4132803b000e005432886531616298c5758bff00021a7c70b840307fa2c1c5848b0f06f606fc2e68adb0e5e2662000c01508062c1c32983fd16120f0443a82db000100e632880070072016c04885d71681024632885d71299016e328805a8073194401c805b8bae29ca01cc651000e016c2eb8b41015600e2025c04b012229741378ad8812309d41a6404b802a298c56d826b15d500ee00a86510cfa195401d804b0b9e3fbc0488ae7058e0442048c0150cfa1954108809080970054025803b01f20a6204ec015076e3824449404b8046084413f803b002a14da01dc007002a1944329867d0caa00ec025809d01aa29cc53685af0b5a09fc5348a75059a29741fa860514ce263c16c8ebf00ae0cac704886081ab0274153804b0076001c00a86510ca619f432a80d50b5e16b413f82cd12ce03645a18b2f05aa119c1fc83ff0c222c8c557839d074e0f74032842f0d3e38a421383b9166e1c94388840e81b3194432a83fd166a0b5430282cb0c210356003804b00762d0406a8b4d0b6e089206ac2650c6a18cc2f680d90b75027602582650076001c04e80d50b5e16dc5a08b4d01b303644a68ae681b3181416a865308062ca41ee8875084e0e9454740d5800e0274025803b044a16b413f896701aa2cd41fe8b4281ab194c06a8b2f08ce0fe45918aaf07ba1a7c35084270e4a1aac34c8a8b085e2cdc86983bf0822176c57f40d58ca21954033409d8076001c328865514e629b42d6807d94ea019e30280de80b7001c32885d70449012e02d803b000e16bc2db8b4100962d3202dc00700b616b4112405b8c6a18cc32883528097181402f89108077001c00a8b0f1616298c2d783fd161100e657380150ca219f432a82cd0221001e003807d002a194404e80d50b9a175c01d8a6f0096299c1fb803914d1012e537867f0ca619f41ee80190096124c24d8b7900d100ee328807d013a03542eb80150b9a00e413280150ca600ec02d8b0d00ce2cc206aca7315ce2d1c01b805a813b027405b40d1802a0a3a05bc0150083194432a80d2800f001c020809d82c203ec6c48585095211b48594041802a0ed40834007800e) (ReplayFast.packedGroup 6 0x59c2838359095a26ba009c0030022063c2f0800d0a120bd2008c011001a0bd42848013001a0d6444a83890bc1004e008800d000606341ce80c706b2131c0518821137e269c4e485090cb20402008c00301e500360018089001a004c127898f12a61974008867105e61e543b38983091e378c2bb4013800600344c780110026260c247811b1319004e001800d131e004c0fe80e28027000c48f89530cba0044338878f0c9609144444011901214242838983015e25ca006c08900060c0400680030022022480b891f0c96375c3c6901d01362222008c00301120c04006898d193201341c6836f131500362848df31305002e014802d003a004c09582a300661b5c01740078046001c0298dc5145d001e4bd801700be2412000c00d000e000400a86530cfa0064312801b002201441e3800b16660fec5a0401b8032003400080150802041c1db81650075004600380150cfa006431286510caa2c8c5958b07002218146f982d88033003428080010ca2194c32a80f7003211b400d80851c52141c1cc8bdd00d1006e00c846d000203dc00a8a310259006600685010002005431986370176041a008c00d0002005432886530caa024c0428cdd153900360068001002a057c020400d80222d1c00c8011157a005458680071692003400086390ca2175c00585cd050a3ce423c8af5067e041c08989c90c0a2cf200cc00700222d2400a8b0d05aa2af4000867d0c06188c03f8ae301ea09941428af5016601d4729870b1c7a2a34083839d04560272008c00d000e000400a867d0022188c00c8007002a19f4000867f169a2afc5878b4105aa11740b5816915ae042c08180c4803303dc2bc8d8680230044000800b01ea05ac7a281068017001c005401189c200360068001016e05ac5a3400d8002003470d80f5050a001c00a801b00322b6c5748ae3155a2b9456c8a9505aa05ac19f81c308d20044565401b8c66000431b8ebc8033000407a828504ca02dc0b58abd168a2a8c57a833f0386041c1ce8e208023039404b400d800e000400a86510cfa1954312800d02d605a41db808d00220b62006c6330c6e13e2005c0010c6619442eb828501dd001e00a86510caa001c6f9801e800f195432880150002001c0b580d2800f000400a86330ca2194c32a8637000e01dc005808507620edc51880a51d69002e3288655003e28c4000801502120edc0b2808d1545001e02f8001002a1944329867d0caa02b44ae80c7059a22d402c4001800e0004277801a8003002c006801907fe1014203800100421264597401b8016003400c8501000e000400d857d02e9006e00a867d0049002e006801907fe14040038001002a18cc33e8637001613ec00d8025883618940df87368037003400c8501000e0ffc0058173001a006431985010ca6194431b800707fe002c27d803708de283c000865500be02140ba88b503ea0dfc0d0400b8126194c328865509de002c54f4019801a000432886530caa006c00c8a57004a12640498a550017002c04240258032295c00680070ca60f7453383f709de29a200cc0190037003400080150cfa106c3128a6d07f6100453481bf14cd006609e800d0a0205d4003867f0ca619f40458019099d00360038015001a29bc0128a690036299c1fa8a6d0af2143408380c3076d006e0068a6f000e006c2728a568037194c1ee8015000219f4018801b088e18940e08006803700e40068031006a099409e865307ba109c537802514d2005453180010c0619f432a8a5301b6006c3128a7508720b542338a6b074a29744b680dd1b0209fc52c82c914be0dcc3e182928037294c32983dd084e005453180010c0619fc33e8613089e0f0c06e80650036297201cc00d14e500d632885d314e500c6006803500be00c201ac59d0ca60f7400a8a63000e000433e8655088e015c217841b0c4a29b41f18a6b0b9211f42d6803908ae049c52f8a5d019e06c40da80c914b500c632983dd084e003400380010caa00c401a80dd024e172417740358ca619f433f83dd084e00340038001002a18e432a803101ba049c1e185c9089e0c2c24e890d05f100c6529801514c60004301867d14ba0b3400dc3a505a20b3c52f90d314c1003600380150ca6003423c801b004a2c3459283dd10ea0f046bd8427151a0374025810f15c50096270800680370034003801500361384586401b801a100c01280070002038400d849909c22d1c3098b4905aa13bc55e80311f221edc2d78ac717b22bd2018c007001a100c0128001003613845a384ef157a184c5a482d5093a109c070803d0c06194459c83bd020e0e7401885d304ca0172018c463000e11e400086030b3a16bc2fa8af50bb6039c580809f1631009600384e11679006e01e8007001a0004301808b09c22d1c56a8613004a2d22006c0070002180c00a8653001a0f7400d8021080600f41fc8b2f1612022c3098ad1166a009616a817c8043194c1ee80630036001c0008603002a016c583808b0af220043098acf01e22cac54382d5017100360068021002a0fe458480010036100c5978613166a0b54301805f002a0fe4584803d00ba0e74083402180c6006c329867d0cfe00640038001002a016c5838b1f093a03843098b2b09ca0b542338ab712da0094562400d884e00543298655001a2cc45848021088e2a2401880bf054e))) (q (q (ReplayFast.packedGroup 4 0x37244c040038a1e0014287800b139619846e588c50962013c42e89450716000c2a4826d0b3e09842ab8027063e26040008a4503462922001c50f0006260400b8313026e0cd43178f6a800728e450184891b9623144a2838b009e15d40158003007d002e086830f13ed000e00187b31322272c00d8357216a244a002c4b1009e2174011800513961eb433086b71ba61a1c4f7838d0bda292442288ef1496291479783250cd2032c008400590ba372c002850f00160c7c2cf40059b962314002898101d6264200dc3931396006c46284c70085006e4a283870c9e0c8c1c989cb0cc20e541c6885d0036286c72883570aa2244c1218147009e01b402481a6803725141c3864f0726272c330838d098639443c383570ea2244c80b804f0162002403584c880330e7400ac071002e007a000c0010679004e17f8465038e061c15d401183fe0152006c13100320044009800d0a12079417a40138022006404a8a0e802300540098003002200340b385071bc1004e00080130036080c4dd8549023d006e0098007001a02a417a83591cd6272200acdcb002a00666eb878d001a004434d838706b2249a009c011001a000c1ce80c7002606346e584c7002a166432c85e1070e1fac498893b0202250a00ac501048e283a009c0030022003402280cd0026) (ReplayFast.packedGroup 3 0xe347ec8531030e102c20c82eb1eb6021c7d74003801600644f780030b32000c00c89ef03ea26444c087b313961984008813900362512001c007118a005c0018a1b095e286c4c880b10add005e00c89ef10ba144c101806f003227bc00b89910a86151450d812113022514315874d00d6132a00dc387000e00644f78a391cce33e200bc24f01f9003e00a88c513220e2450180171472003c1b58a1a801f143c00a88c513220e244c08a03003227bc7bd8985023a055c33d86df0712017c4898179033a066404781dd001e251200bc019012a27ba00ac0150b32026c0fa800f01f9004604089128017005c07e40058106)) (q (ReplayFast.packedGroup 2 0x4c4228f970aa20e347ec83af02f201ea000c003002a231442e8323001e01e43b68007000a251480e87ad0972167c00e802d063e29240008124800f00644f780070f66272a003c003002a231425c801913de2174330800b130226440078389001214fc81e8a490d2a3764525876d0f5a17bc3438f970aa2) (q (ReplayFast.packedGroup 1 0x6000800b132100060018015118a000450d8121003227bc01189cb000e2514191800f0012292c1ab8913000a217480e87ad008e1b7481e86611492) (ReplayFast.packedGroup 0 0x371400080230019)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30330 : (runProg 6 (evenMask 217) (s30330,get4 s30330 0) p30330).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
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
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h50 h52 h54 h63 h64 h76 h87 h93 h94 h100 h107 h114 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s30330 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4286,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z802 76),(R (R (R Z5739 u50 50) u114 114) u117 117),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u36 Z1829 36),Z6979,(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4937,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1002,Z6046,Z1002,Z1002⟩,⟨Z2030,Z7275,Z2030,Z2030⟩,(R u126 Z3207 126)⟩,⟨⟨Z387,(R Z5153 u117 117),Z387,Z387⟩,⟨Z1226,Z6478,Z1226,Z1226⟩,⟨Z2242,Z7700,Z2242,Z2242⟩,Z3525⟩,⟨⟨(R u93 Z631 93),Z5395,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u62 Z1513 62),Z6852,(R u62 Z1513 62),(R u62 Z1513 62)⟩,Z2493,Z3833⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4345 u50 50) u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),(R Z5784 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1921 u117 117),(R Z7032 u52 52),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R Z2925 u128 128)⟩,⟨⟨Z292,Z4989,Z292,Z292⟩,⟨(R Z1049 u29 29),Z6150,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z2077 u100 100),Z7387,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3352⟩,⟨⟨Z459,Z5203,Z459,Z459⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6606,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7808,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3613⟩,⟨⟨Z679,(R (R Z5437 u50 50) u114 114),Z679,Z679⟩,⟨(R u28 Z1611 28),(R Z6883 u52 52),(R u28 Z1611 28),(R u28 Z1611 28)⟩,Z2632,Z3876⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4582,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z914 u114 114),(R (R (R Z5853 u50 50) u114 114) u117 117),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1959,Z7081,Z1959,Z1959⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5043 u50 50) u114 114) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1115,Z6234,Z1115,Z1115⟩,⟨(R u121 Z2128 121),(R Z7472 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3422⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R (R (R Z5299 u50 50) u114 114) u117 117),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1358,(R Z6682 u52 52),Z1358,Z1358⟩,⟨(R u126 Z2384 126),Z7843,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3672⟩,⟨⟨(R u7 Z722 7),(R Z5490 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),Z6900,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2663,Z4082⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4714 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z968 u87 87),Z5982,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u7 Z1992 7),Z7198,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u7 Z340 7),Z5089,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1149 7),Z6382,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2220 107),Z7615,(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3469⟩,⟨⟨(R u76 Z579 76),Z5345,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u28 Z1405 28),Z6786,(R u28 Z1405 28),(R u28 Z1405 28)⟩,(R u107 Z2438 107),Z3757⟩,⟨⟨(R Z779 u12 12),Z5630,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6940,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R (R Z2743 u54 54) u61 61),(R Z4176 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4292 u50 50) u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z811,(R (R Z5762 u50 50) u114 114),Z811,Z811⟩,⟨(R (R u36 Z1844 36) u52 52),Z6986,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4946 u50 50) u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1009,Z6074,Z1009,Z1009⟩,⟨(R u36 Z2041 36),Z7289,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z402 1),Z5175,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1231 u87 87),Z6506,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u36 Z2259 36),Z7714,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3546⟩,⟨⟨(R u93 Z644 93),Z5401,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u62 Z1519 62),Z6860,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R Z2503 u128 128),Z3854⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4358,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z885,(R (R Z5823 u50 50) u114 114),Z885,Z885⟩,⟨Z1925,Z7059,Z1925,Z1925⟩,(R Z2930 u128 128)⟩,⟨⟨Z296,Z5014,Z296,Z296⟩,⟨Z1077,Z6166,Z1077,Z1077⟩,⟨(R Z2081 u100 100),Z7428,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3372⟩,⟨⟨(R u76 Z469 76),Z5220,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u28 Z1300 28),(R Z6622 u52 52),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2326,Z7812,Z2326,Z2326⟩,Z3644⟩,⟨⟨(R Z701 u94 94),Z5462,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u28 Z1623 28),Z6887,(R u28 Z1623 28),(R u28 Z1623 28)⟩,Z2644,Z3880⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4642,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z926,(R (R (R Z5858 u50 50) u114 114) u117 117),Z926,Z926⟩,⟨Z1971,Z7102,Z1971,Z1971⟩,Z2965⟩,⟨⟨(R u71 Z324 71),(R Z5052 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1126 u94 94),(R Z6286 u52 52),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2159 u46 46),(R Z7488 u52 52),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3428⟩,⟨⟨(R Z519 u43 43),Z5314,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1388 u92 92),Z6698,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u126 Z2391 126),Z7847,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3707⟩,⟨⟨(R u71 Z736 71),(R (R Z5496 u50 50) u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),Z6916,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2699,Z4116⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4908,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z972 28),Z6002,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1997 7),(R Z7225 u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u7 Z344 7),Z5100,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1203,Z6398,Z1203,Z1203⟩,⟨(R u107 Z2224 107),Z7626,(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3473⟩,⟨⟨(R u76 Z587 76),Z5366,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u28 (R Z1415 u12 12) 28),Z6800,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,Z2459,Z3763⟩,⟨⟨(R u76 Z785 76),(R (R Z5638 u50 50) u114 114),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1765,(R Z6944 u52 52),Z1765,Z1765⟩,(R u126 Z2818 126),Z4214⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4306,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z840 65),(R Z5770 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1894,Z7017,Z1894,Z1894⟩,Z2908⟩,⟨⟨Z268,Z4953,Z268,Z268⟩,⟨(R Z1018 u92 92),Z6098,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2054,Z7326,Z2054,Z2054⟩,Z3321⟩,⟨⟨(R u65 Z422 65),(R (R Z5180 u50 50) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1265 121),Z6530,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u107 Z2274 107),Z7778,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3566⟩,⟨⟨Z654,(R (R Z5406 u50 50) u114 114),Z654,Z654⟩,⟨(R Z1574 u29 29),(R Z6867 u52 52),(R Z1574 u29 29),(R Z1574 u29 29)⟩,Z2507,Z3861⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4446 u50 50) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z895,(R Z5833 u117 117),Z895,Z895⟩,⟨(R (R Z1945 u46 46) u54 54),Z7070,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u7 Z304 7),Z5019,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1100 u54 54),Z6186,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7457,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3382⟩,⟨⟨(R u76 Z479 76),(R (R Z5262 u50 50) u114 114),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1336 u92 92) u94 94),Z6638,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R Z2342 u125 125),Z7823,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3651⟩,⟨⟨Z705,Z5468,Z705,Z705⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6892,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,Z2652,Z3884⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4675 u50 50) u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z942,(R Z5869 u117 117),Z942,Z942⟩,⟨Z1975,Z7121,Z1975,Z1975⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z331 71),Z5073,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),Z6322,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2177,Z7516,Z2177,Z2177⟩,Z3445⟩,⟨⟨(R u76 Z525 76),Z5320,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1392 u92 92),Z6719,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2401,Z3713⟩,⟨⟨(R u71 Z745 71),(R (R Z5602 u50 50) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),Z6925,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2715 u100 100) u114 114),Z4139⟩⟩,⟨⟨⟨Z141,Z4919,Z141,Z141⟩,⟨(R u28 Z978 28),Z6018,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2013 71),Z7247,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u71 Z364 71),(R (R Z5121 u50 50) u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1207,Z6422,Z1207,Z1207⟩,⟨(R u107 Z2234 107),Z7661,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3500⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5375,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u93 Z1485 93),(R Z6816 u52 52),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R (R Z2475 u46 46) u64 64),Z3805⟩,⟨⟨Z794,(R Z5648 u117 117),Z794,Z794⟩,⟨(R u107 Z1808 107),Z6956,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u63 Z2830 63),Z4246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4326,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),(R (R Z5776 u50 50) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1902,Z7024,Z1902,Z1902⟩,Z2916⟩,⟨⟨Z286,Z4964,Z286,Z286⟩,⟨(R Z1022 u92 92),Z6126,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z2070,Z7338,Z2070,Z2070⟩,Z3328⟩,⟨⟨(R u65 Z431 65),Z5198,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z6586,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u76 Z2284 76),Z7799,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3586⟩,⟨⟨(R Z675 u46 46),Z5432,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u93 Z1591 93),(R Z6876 u52 52),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u121 Z2548 121),Z3868⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4531 u50 50) u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z907,(R (R Z5841 u50 50) u114 114),Z907,Z907⟩,⟨Z1951,Z7075,Z1951,Z1951⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z312 7),(R (R Z5036 u50 50) u114 114),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1105,Z6206,Z1105,Z1105⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7465,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3388⟩,⟨⟨Z486,Z5290,Z486,Z486⟩,⟨Z1341,Z6658,Z1341,Z1341⟩,⟨(R Z2347 u125 125),Z7829,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3665⟩,⟨⟨(R u7 Z714 7),(R (R Z5482 u50 50) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,Z6896,Z1659,Z1659⟩,Z2659,Z4056⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4686 u50 50) u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z958,Z5966,Z958,Z958⟩,⟨(R u7 Z1984 7),Z7154,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u7 Z336 7),Z5081,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1143 7),Z6350,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2187,(R Z7586 u52 52),Z2187,Z2187⟩,Z3454⟩,⟨⟨(R u76 Z573 76),Z5325,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u28 Z1398 28),Z6741,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u107 Z2428 107),Z3738⟩,⟨⟨(R u71 Z751 71),(R Z5613 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1743,Z6934,Z1743,Z1743⟩,Z2731,(R (R Z4165 u50 50) u114 114)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4927,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u28 Z987 28),Z6030,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2021 71),Z7267,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨(R u71 Z368 71),(R Z5144 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1222,Z6446,Z1222,Z1222⟩,⟨(R u107 Z2238 107),Z7675,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3506⟩,⟨⟨Z599,Z5390,Z599,Z599⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z6833,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,Z2485,Z3824⟩,⟨⟨Z798,(R (R Z5732 u50 50) u114 114),Z798,Z798⟩,⟨(R u36 Z1822 36),Z6974,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R (R (R Z2873 u87 87) u117 117) u127 127),Z4263⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4289 u50 50) u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z803 76),(R (R Z5741 u50 50) u114 114),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u36 Z1831 36),(R Z6980 u52 52),(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2878⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4939,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1003,Z6050,Z1003,Z1003⟩,⟨(R u36 Z2031 36),Z7277,(R u36 Z2031 36),(R u36 Z2031 36)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u1 Z389 1),Z5155,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1227,(R Z6486 u52 52),Z1227,Z1227⟩,⟨(R u36 Z2253 36),Z7701,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3531⟩,⟨⟨(R u93 Z635 93),(R (R Z5397 u50 50) u114 114),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u62 Z1515 62),Z6856,(R u62 Z1515 62),(R u62 Z1515 62)⟩,Z2495,Z3835⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4346 u50 50) u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z859,Z5786,Z859,Z859⟩,⟨(R Z1922 u117 117),Z7046,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R Z2926 u128 128)⟩,⟨⟨Z293,(R (R Z5006 u50 50) u114 114),Z293,Z293⟩,⟨(R u93 Z1054 93),Z6154,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z2078 u100 100),(R Z7409 u52 52),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3353⟩,⟨⟨Z460,(R Z5204 u117 117),Z460,Z460⟩,⟨Z1288,Z6610,Z1288,Z1288⟩,⟨(R (R Z2318 u46 46) u61 61),Z7809,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3619⟩,⟨⟨Z680,(R Z5439 u117 117),Z680,Z680⟩,⟨(R u28 Z1612 28),Z6884,(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R Z2635 u52 52),Z3877⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4584,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z915 u114 114),(R (R Z5854 u50 50) u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1961,(R Z7093 u52 52),Z1961,Z1961⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z319 71),(R (R Z5044 u50 50) u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1121,Z6246,Z1121,Z1121⟩,⟨Z2136,Z7473,Z2136,Z2136⟩,Z3424⟩,⟨⟨(R (R Z516 u12 12) u43 43),(R (R Z5300 u50 50) u114 114),(R (R Z516 u12 12) u43 43),(R (R Z516 u12 12) u43 43)⟩,⟨Z1378,Z6686,Z1378,Z1378⟩,⟨(R u126 Z2386 126),(R Z7844 u52 52),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3675⟩,⟨⟨(R u7 Z723 7),Z5492,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),Z6910,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2664,Z4094⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4722,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z969 u87 87),Z5986,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u7 Z1993 7),(R Z7200 u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z341 7),Z5092,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1182,Z6386,Z1182,Z1182⟩,⟨(R u107 Z2221 107),(R Z7616 u52 52),(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3470⟩,⟨⟨(R u76 Z581 76),(R (R Z5346 u50 50) u114 114),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u28 Z1407 28),Z6788,(R u28 Z1407 28),(R u28 Z1407 28)⟩,(R u107 Z2440 107),Z3759⟩,⟨⟨(R Z780 u12 12),(R (R Z5632 u50 50) u114 114),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6941,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R (R Z2744 u54 54) u61 61),Z4179⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4294,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z814 1),(R Z5764 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,Z7003,Z1871,Z1871⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4947,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1012,Z6082,Z1012,Z1012⟩,⟨(R u36 Z2042 36),Z7295,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z415 65),Z5176,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1233 u87 87),Z6514,(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨(R u107 Z2269 107),Z7717,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3547⟩,⟨⟨Z647,(R (R Z5403 u50 50) u114 114),Z647,Z647⟩,⟨(R u62 Z1520 62),(R Z6861 u52 52),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R Z2504 u128 128),Z3858⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4362,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z887 u50 50),(R (R (R Z5824 u50 50) u114 114) u117 117),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1928,Z7063,Z1928,Z1928⟩,(R u57 Z2939 57)⟩,⟨⟨Z297,(R (R Z5015 u50 50) u114 114),Z297,Z297⟩,⟨Z1082,Z6174,Z1082,Z1082⟩,⟨(R Z2082 u100 100),Z7435,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3373⟩,⟨⟨(R u76 Z470 76),Z5239,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 Z1302 28),Z6626,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2330,(R Z7813 u52 52),Z2330,Z2330⟩,Z3645⟩,⟨⟨(R Z702 u94 94),Z5465,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1630 u64 64),Z6888,(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z2645,Z3881⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4650 u50 50) u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z938,(R (R Z5860 u50 50) u114 114),Z938,Z938⟩,⟨Z1972,Z7104,Z1972,Z1972⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z326 71),Z5054,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1127 u94 94),Z6294,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2161 u46 46),Z7495,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3430⟩,⟨⟨(R u76 Z520 76),Z5316,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1389 u92 92),(R Z6702 u52 52),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u126 Z2393 126),(R Z7848 u52 52),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3708⟩,⟨⟨(R u71 Z739 71),(R (R Z5497 u50 50) u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),Z6918,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2710,Z4126⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4911,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z973,Z6006,Z973,Z973⟩,⟨(R u71 Z2007 71),Z7241,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z361 71),Z5117,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1204,Z6406,Z1204,Z1204⟩,⟨(R u107 Z2225 107),(R Z7630 u52 52),(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3488⟩,⟨⟨(R u76 Z590 76),(R (R Z5367 u50 50) u114 114),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u28 (R Z1419 u12 12) 28),(R Z6804 u52 52),(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,Z2461,Z3789⟩,⟨⟨Z788,(R (R (R Z5639 u50 50) u114 114) u117 117),Z788,Z788⟩,⟨(R Z1791 u43 43),Z6947,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R (R Z2821 u114 114) u117 117),(R (R Z4229 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4308,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z843 65),Z5772,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1897,Z7018,Z1897,Z1897⟩,Z2910⟩,⟨⟨Z269,Z4956,Z269,Z269⟩,⟨Z1019,Z6110,Z1019,Z1019⟩,⟨Z2058,Z7335,Z2058,Z2058⟩,Z3322⟩,⟨⟨(R u65 Z424 65),(R (R Z5181 u50 50) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z6570,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z7787,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,Z3569⟩,⟨⟨Z657,Z5410,Z657,Z657⟩,⟨(R u93 Z1580 93),(R Z6872 u52 52),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u57 Z2518 57),Z3862⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4447 u50 50) u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z901,(R (R Z5838 u50 50) u114 114),Z901,Z901⟩,⟨(R (R Z1948 u46 46) u54 54),Z7071,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z305 7),(R (R Z5030 u50 50) u114 114),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1101 u54 54),Z6190,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u121 Z2115 121),Z7458,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3384⟩,⟨⟨(R u76 Z480 76),(R (R Z5271 u50 50) u114 114),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z6646 u52 52),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R Z2344 u125 125),(R Z7825 u52 52),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3656⟩,⟨⟨(R u7 Z707 7),(R Z5469 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z6893,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,Z2655,Z3885⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4679 u50 50) u114 114) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z943,Z5954,Z943,Z943⟩,⟨Z1976,Z7145,Z1976,Z1976⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z5075,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u7 Z1137 7),Z6330,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2183,Z7558,Z2183,Z2183⟩,Z3446⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R (R Z5321 u50 50) u114 114),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨Z1393,(R Z6729 u52 52),Z1393,Z1393⟩,(R u63 Z2404 63),Z3733⟩,⟨⟨(R u71 Z746 71),Z5606,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1706,Z6926,Z1706,Z1706⟩,(R (R Z2716 u100 100) u114 114),Z4146⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4921,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u28 Z981 28),(R Z6022 u52 52),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u71 Z2016 71),Z7258,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3105⟩,⟨⟨(R u71 Z365 71),Z5125,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1219,Z6430,Z1219,Z1219⟩,⟨(R u107 Z2235 107),(R Z7665 u52 52),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3501⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R Z5376 u50 50) u114 114),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u93 Z1487 93),Z6823,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R (R Z2477 u46 46) u64 64),Z3806⟩,⟨⟨(R u76 Z795 76),Z5650,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1814 u100 100),Z6958,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u63 Z2836 63),Z4254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4330,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R (R Z5777 u50 50) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1908,(R Z7025 u52 52),Z1908,Z1908⟩,Z2917⟩,⟨⟨Z288,Z4981,Z288,Z288⟩,⟨Z1023,Z6134,Z1023,Z1023⟩,⟨Z2071,Z7373,Z2071,Z2071⟩,Z3331⟩,⟨⟨Z436,Z5200,Z436,Z436⟩,⟨(R u121 Z1276 121),(R Z6594 u52 52),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2287 76),(R Z7801 u52 52),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3606⟩,⟨⟨(R Z676 u46 46),Z5433,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R (R Z1604 u87 87) u127 127),Z6877,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,(R (R Z2556 u114 114) u117 117),Z3873⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4562,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z911,Z5845,Z911,Z911⟩,⟨Z1952,Z7077,Z1952,Z1952⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z314 7),(R Z5038 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1106,Z6214,Z1106,Z1106⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7466 u52 52),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3390⟩,⟨⟨Z491,(R (R Z5292 u50 50) u114 114),Z491,Z491⟩,⟨(R u28 Z1346 28),(R Z6666 u52 52),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u126 Z2377 126),(R Z7830 u52 52),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3668⟩,⟨⟨(R u7 Z716 7),(R Z5484 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),Z6897,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2660,Z4058⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4687 u50 50) u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z964 u87 87),Z5970,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u7 Z1986 7),Z7157,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z337 7),(R (R Z5082 u50 50) u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),Z6358,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2188,Z7599,Z2188,Z2188⟩,Z3455⟩,⟨⟨(R u76 Z574 76),Z5341,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u28 Z1399 28),Z6743,(R u28 Z1399 28),(R u28 Z1399 28)⟩,Z2429,Z3739⟩,⟨⟨Z754,Z5615,Z754,Z754⟩,⟨Z1756,Z6937,Z1756,Z1756⟩,Z2735,(R (R Z4166 u50 50) u114 114)⟩⟩,⟨⟨⟨Z194,(R (R Z4931 u50 50) u114 114),Z194,Z194⟩,⟨Z997,Z6034,Z997,Z997⟩,⟨(R u71 Z2022 71),Z7268,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z369 71),Z5145,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1223,Z6462,Z1223,Z1223⟩,⟨(R u107 Z2239 107),(R Z7683 u52 52),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3517⟩,⟨⟨(R Z620 u29 29),(R (R Z5391 u50 50) u114 114),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z6837 u52 52),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,Z2487,Z3827⟩,⟨⟨Z799,(R Z5734 u117 117),Z799,Z799⟩,⟨(R u36 Z1823 36),Z6975,(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R (R Z2874 u87 87) u117 117),Z4270⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4290 u50 50) u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z804,(R Z5748 u117 117),Z804,Z804⟩,⟨(R u36 Z1833 36),Z6983,(R u36 Z1833 36),(R u36 Z1833 36)⟩,Z2888⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4942,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1006,Z6058,Z1006,Z1006⟩,⟨(R u36 Z2035 36),Z7283,(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u1 Z392 1),(R (R Z5166 u50 50) u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1228,Z6490,Z1228,Z1228⟩,⟨Z2254,Z7705,Z2254,Z2254⟩,Z3534⟩,⟨⟨Z638,Z5398,Z638,Z638⟩,⟨(R u62 Z1516 62),Z6858,(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2498,Z3837⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4347 u50 50) u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z864,(R (R Z5817 u50 50) u114 114),Z864,Z864⟩,⟨(R Z1923 u117 117),Z7052,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R Z2928 u128 128)⟩,⟨⟨Z294,Z5010,Z294,Z294⟩,⟨(R (R Z1072 u87 87) u117 117),Z6158,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R Z2079 u100 100),Z7417,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3355⟩,⟨⟨(R Z461 u12 12),Z5206,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1294,Z6614,Z1294,Z1294⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7810 u52 52),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3620⟩,⟨⟨Z683,Z5441,Z683,Z683⟩,⟨Z1614,Z6885,Z1614,Z1614⟩,Z2642,Z3878⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4626 u50 50) u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z916 u114 114),(R (R Z5855 u50 50) u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1962,Z7100,Z1962,Z1962⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z320 71),(R (R Z5045 u50 50) u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1123 u94 94),Z6262,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2151,Z7479,Z2151,Z2151⟩,Z3425⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R (R Z5301 u50 50) u114 114),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1384,Z6690,Z1384,Z1384⟩,⟨(R u126 Z2388 126),Z7845,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3677⟩,⟨⟨(R u7 Z725 7),(R (R Z5494 u50 50) u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),Z6913,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2665,(R (R Z4100 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4905,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z970,Z5994,Z970,Z970⟩,⟨(R u7 Z1995 7),Z7201,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u7 Z342 7),Z5095,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1195,Z6390,Z1195,Z1195⟩,⟨(R u107 Z2222 107),(R Z7621 u52 52),(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3471⟩,⟨⟨(R u76 Z583 76),(R Z5348 u117 117),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u28 Z1409 28),Z6789,(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R Z2451 u127 127),Z3760⟩,⟨⟨(R Z783 u12 12),(R Z5634 u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1763 u114 114),Z6942,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u126 Z2812 126),Z4182⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4298 u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z817 1),Z5766,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1879,(R Z7014 u52 52),Z1879,Z1879⟩,Z2905⟩,⟨⟨Z247,(R Z4948 u117 117),Z247,Z247⟩,⟨Z1015,Z6086,Z1015,Z1015⟩,⟨Z2044,Z7302,Z2044,Z2044⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z418 65),(R (R Z5178 u50 50) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,Z6518,Z1235,Z1235⟩,⟨(R u107 Z2271 107),(R Z7732 u52 52),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3548⟩,⟨⟨Z652,(R (R (R Z5404 u50 50) u114 114) u117 117),Z652,Z652⟩,⟨Z1553,Z6864,Z1553,Z1553⟩,(R Z2505 u128 128),Z3859⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4443,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z891,(R (R Z5825 u50 50) u114 114),Z891,Z891⟩,⟨Z1931,Z7068,Z1931,Z1931⟩,(R u57 Z2940 57)⟩,⟨⟨Z298,(R Z5017 u117 117),Z298,Z298⟩,⟨Z1087,Z6178,Z1087,Z1087⟩,⟨Z2083,Z7437,Z2083,Z2083⟩,Z3375⟩,⟨⟨Z476,(R (R Z5241 u50 50) u114 114),Z476,Z476⟩,⟨Z1313,Z6630,Z1313,Z1313⟩,⟨Z2336,(R Z7817 u52 52),Z2336,Z2336⟩,Z3647⟩,⟨⟨(R Z703 u94 94),Z5466,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1640,Z6889,Z1640,Z1640⟩,Z2646,Z3882⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4651 u50 50) u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z940,(R Z5864 u117 117),Z940,Z940⟩,⟨Z1973,Z7112,Z1973,Z1973⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z327 71),(R (R Z5067 u50 50) u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1128 u94 94),Z6302,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2162 u46 46),(R Z7499 u52 52),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3441⟩,⟨⟨(R u76 Z522 76),Z5317,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1390 u92 92),(R Z6710 u52 52),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u126 Z2394 126),(R Z7851 u52 52),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3710⟩,⟨⟨(R u71 Z740 71),(R Z5504 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1701 65),Z6919,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2713 u100 100) u114 114),Z4130⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4915 u50 50) u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z975 28),Z6010,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u71 Z2010 71),Z7243,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u71 Z362 71),Z5119,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1205,Z6414,Z1205,Z1205⟩,⟨(R u107 Z2230 107),(R Z7632 u52 52),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3489⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z5369 u117 117),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z6811,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,Z2463,Z3801⟩,⟨⟨(R u76 Z790 76),(R (R Z5640 u50 50) u114 114),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u107 Z1802 107),Z6950,(R u107 Z1802 107),(R u107 Z1802 107)⟩,Z2825,(R (R Z4231 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4318,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),(R (R Z5774 u50 50) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1898,(R Z7020 u52 52),Z1898,Z1898⟩,Z2911⟩,⟨⟨Z270,(R (R Z4960 u50 50) u114 114),Z270,Z270⟩,⟨(R Z1020 u92 92),Z6114,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2059,Z7336,Z2059,Z2059⟩,Z3323⟩,⟨⟨(R u65 Z427 65),(R Z5183 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),Z6574,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z7793,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,Z3581⟩,⟨⟨Z663,(R Z5413 u117 117),Z663,Z663⟩,⟨(R u93 Z1582 93),Z6874,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u57 Z2525 57),Z3863⟩⟩,⟨⟨⟨Z35,(R (R Z4448 u50 50) u114 114),Z35,Z35⟩,⟨Z902,(R (R (R Z5839 u50 50) u114 114) u117 117),Z902,Z902⟩,⟨(R (R Z1949 u46 46) u54 54),Z7073,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z308 7),(R Z5032 u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1102 u54 54),Z6198,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u121 Z2117 121),Z7463,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3385⟩,⟨⟨(R u76 Z481 76),(R (R Z5286 u50 50) u114 114),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1339 u94 94),Z6650,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2345 u125 125),Z7826,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3661⟩,⟨⟨(R u7 Z710 7),Z5470,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6894,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z2657,Z4050⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4682 u50 50) u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z945,Z5958,Z945,Z945⟩,⟨Z1977,Z7147,Z1977,Z1977⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z334,Z5078,Z334,Z334⟩,⟨(R u7 Z1139 7),Z6334,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2185,(R Z7576 u52 52),Z2185,Z2185⟩,Z3451⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R Z5323 u117 117),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R u28 Z1395 28),Z6735,(R u28 Z1395 28),(R u28 Z1395 28)⟩,(R u63 Z2417 63),Z3735⟩,⟨⟨(R u71 Z748 71),Z5610,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,Z6927,Z1712,Z1712⟩,(R Z2717 u100 100),Z4150⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4922,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z982,Z6026,Z982,Z982⟩,⟨(R u71 Z2018 71),Z7261,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z3118 u128 128)⟩,⟨⟨(R u71 Z366 71),Z5141,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1220,Z6434,Z1220,Z1220⟩,⟨(R u107 Z2236 107),Z7672,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3503⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z5378 u117 117),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u93 Z1490 93),(R Z6827 u52 52),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R Z2478 u46 46) u64 64),Z3808⟩,⟨⟨(R u76 Z796 76),(R (R Z5711 u50 50) u114 114),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u36 Z1819 36),Z6965,(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2848,Z4255⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4338,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),(R Z5779 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1919,Z7026,Z1919,Z1919⟩,Z2920⟩,⟨⟨Z289,(R (R Z4985 u50 50) u114 114),Z289,Z289⟩,⟨(R Z1044 u29 29),Z6138,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2072,(R Z7375 u52 52),Z2072,Z2072⟩,Z3335⟩,⟨⟨Z440,Z5201,Z440,Z440⟩,⟨(R u121 Z1277 121),Z6598,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2295,Z7802,Z2295,Z2295⟩,Z3609⟩,⟨⟨(R Z677 u46 46),Z5435,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1606,(R Z6879 u52 52),Z1606,Z1606⟩,Z2613,Z3874⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4566 u50 50) u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z912 u114 114),(R Z5848 u117 117),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1954,Z7079,Z1954,Z1954⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z316 7),Z5040,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1108,Z6218,Z1108,Z1108⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7469,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3412⟩,⟨⟨Z493,(R Z5294 u117 117),Z493,Z493⟩,⟨(R u28 Z1347 28),Z6674,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u126 Z2380 126),(R Z7838 u52 52),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3670⟩,⟨⟨(R u7 Z719 7),Z5486,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),Z6898,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2661,Z4060⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4688 u50 50) u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z966 u87 87),Z5974,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u7 Z1987 7),Z7164,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z338 7),Z5085,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1146 7),Z6370,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2217 107),Z7604,(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3456⟩,⟨⟨(R u76 Z576 76),Z5342,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u28 Z1401 28),Z6757,(R u28 Z1401 28),(R u28 Z1401 28)⟩,(R u107 Z2432 107),Z3750⟩,⟨⟨Z758,(R (R Z5626 u50 50) u114 114),Z758,Z758⟩,⟨(R (R Z1759 u100 100) u114 114),Z6938,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4167 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4933 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z999,Z6038,Z999,Z999⟩,⟨(R u71 Z2023 71),Z7273,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z370 71),Z5150,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1224,Z6466,Z1224,Z1224⟩,⟨(R u107 Z2240 107),(R Z7685 u52 52),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3519⟩,⟨⟨(R Z625 u29 29),Z5392,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z6849,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,Z2489,Z3829⟩,⟨⟨Z800,Z5736,Z800,Z800⟩,⟨(R u36 Z1825 36),Z6976,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R (R (R Z2875 u87 87) u117 117) u127 127),Z4274⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4291 u50 50) u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z808,Z5750,Z808,Z808⟩,⟨(R u36 Z1836 36),Z6985,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4944,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1008,Z6070,Z1008,Z1008⟩,⟨Z2038,Z7286,Z2038,Z2038⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z398 1),(R (R Z5172 u50 50) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1229 u87 87),Z6502,(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨(R u36 Z2256 36),Z7713,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3545⟩,⟨⟨(R u93 Z641 93),(R Z5399 u117 117),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u62 Z1518 62),Z6859,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R Z2501 u128 128),Z3839⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4350,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z875,(R Z5819 u117 117),Z875,Z875⟩,⟨Z1924,Z7056,Z1924,Z1924⟩,(R Z2929 u128 128)⟩,⟨⟨Z295,Z5013,Z295,Z295⟩,⟨Z1076,(R Z6162 u52 52),Z1076,Z1076⟩,⟨Z2080,(R Z7421 u52 52),Z2080,Z2080⟩,Z3357⟩,⟨⟨(R u76 Z467 76),(R (R Z5216 u50 50) u114 114),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u28 Z1299 28),Z6618,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7811,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3642⟩,⟨⟨Z689,(R (R Z5458 u50 50) u114 114),Z689,Z689⟩,⟨(R u28 Z1617 28),Z6886,(R u28 Z1617 28),(R u28 Z1617 28)⟩,Z2643,Z3879⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4627 u50 50) u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z917,(R (R (R Z5857 u50 50) u114 114) u117 117),Z917,Z917⟩,⟨Z1963,Z7101,Z1963,Z1963⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z322 71),(R Z5047 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1124 u94 94),Z6278,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2157 u46 46),Z7487,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3427⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z5308 u117 117),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1385,(R Z6694 u52 52),Z1385,Z1385⟩,⟨(R u126 Z2390 126),(R Z7846 u52 52),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3696⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5495 u50 50) u114 114) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),(R Z6915 u52 52),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2697,Z4114⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4906,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z971,Z5998,Z971,Z971⟩,⟨(R u7 Z1996 7),Z7218,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z343 7),(R (R Z5096 u50 50) u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1197,(R Z6394 u52 52),Z1197,Z1197⟩,⟨(R u107 Z2223 107),(R Z7625 u52 52),(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3472⟩,⟨⟨(R u76 Z585 76),Z5350,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u28 Z1412 28),(R Z6791 u52 52),(R u28 Z1412 28),(R u28 Z1412 28)⟩,Z2454,Z3762⟩,⟨⟨(R Z784 u12 12),Z5636,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6943,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R u126 Z2813 126),Z4192⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4302,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z823 1),(R (R Z5768 u50 50) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1893,Z7016,Z1893,Z1893⟩,Z2907⟩,⟨⟨Z267,Z4950,Z267,Z267⟩,⟨(R Z1017 u92 92),(R Z6094 u52 52),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u36 Z2047 36),Z7304,(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3318⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5179 u50 50) u114 114) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),(R Z6526 u52 52),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z7777,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,Z3550⟩,⟨⟨Z653,(R (R Z5405 u50 50) u114 114),Z653,Z653⟩,⟨(R u63 Z1560 63),Z6865,(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R Z2506 u128 128),Z3860⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4445 u50 50) u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z892,(R (R Z5826 u50 50) u114 114),Z892,Z892⟩,⟨Z1937,Z7069,Z1937,Z1937⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z302 7),Z5018,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1088,Z6182,Z1088,Z1088⟩,⟨(R u57 Z2089 57),Z7440,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3378⟩,⟨⟨(R u76 Z478 76),Z5245,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1322,Z6634,Z1322,Z1322⟩,⟨Z2339,Z7818,Z2339,Z2339⟩,Z3649⟩,⟨⟨(R Z704 u94 94),(R (R Z5467 u50 50) u114 114),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1653 u92 92) u94 94),Z6890,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,Z2649,Z3883⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4674 u50 50) u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z941,Z5866,Z941,Z941⟩,⟨Z1974,Z7119,Z1974,Z1974⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u71 Z329 71),(R Z5069 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),Z6318,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2171,Z7506,Z2171,Z2171⟩,Z3443⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z5319,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R Z1391 u92 92),Z6713,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2396,(R Z7852 u52 52),Z2396,Z2396⟩,Z3712⟩,⟨⟨(R u71 Z742 71),Z5506,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),Z6920,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2714 u114 114),Z4131⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4917 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z976,Z6014,Z976,Z976⟩,⟨(R u71 Z2012 71),Z7244,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3071⟩,⟨⟨(R u71 Z363 71),Z5120,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1206,Z6418,Z1206,Z1206⟩,⟨(R u107 Z2233 107),Z7636,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3498⟩,⟨⟨(R u76 Z594 76),Z5371,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1484 93),Z6812,(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2472,Z3803⟩,⟨⟨(R u76 Z791 76),(R (R Z5641 u50 50) u114 114),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u107 Z1805 107),Z6953,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u63 Z2827 63),(R (R Z4232 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4319,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z847 65),(R (R (R Z5775 u50 50) u114 114) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1899,Z7021,Z1899,Z1899⟩,Z2914⟩,⟨⟨Z284,(R Z4962 u117 117),Z284,Z284⟩,⟨(R Z1021 u92 92),Z6118,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2064,Z7337,Z2064,Z2064⟩,Z3326⟩,⟨⟨(R u65 Z430 65),Z5195,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),Z6582,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u76 Z2281 76),Z7798,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3585⟩,⟨⟨Z664,Z5415,Z664,Z664⟩,⟨Z1585,Z6875,Z1585,Z1585⟩,(R u121 Z2547 121),Z3866⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4462,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z904,(R (R Z5840 u50 50) u114 114),Z904,Z904⟩,⟨(R (R Z1950 u46 46) u54 54),Z7074,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z309 7),Z5034,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1103,Z6202,Z1103,Z1103⟩,⟨(R u121 Z2119 121),Z7464,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3386⟩,⟨⟨(R u76 Z482 76),(R Z5288 u117 117),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R Z1340 u92 92) u94 94),Z6654,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R Z2346 u125 125),(R Z7828 u52 52),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3663⟩,⟨⟨(R u7 Z713 7),Z5471,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z6895,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,Z2658,Z4055⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4683 u50 50) u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z952,Z5962,Z952,Z952⟩,⟨(R u7 Z1981 7),Z7153,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3018⟩,⟨⟨(R u7 Z335 7),Z5080,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),(R Z6342 u52 52),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2186,Z7582,Z2186,Z2186⟩,Z3452⟩,⟨⟨(R u107 Z535 107),Z5324,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u28 Z1396 28),Z6740,(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R Z2423 u43 43),Z3737⟩,⟨⟨(R u71 Z749 71),(R (R Z5611 u50 50) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1723 36),Z6931,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R (R Z2718 u100 100) u114 114),Z4158⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4924,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u28 Z984 28),Z6029,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u71 Z2019 71),Z7264,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3119 u92 92) u128 128)⟩,⟨⟨(R u71 Z367 71),(R (R Z5142 u50 50) u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1221,(R Z6442 u52 52),Z1221,Z1221⟩,⟨(R u107 Z2237 107),Z7673,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3505⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5380,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z6828,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,(R (R Z2480 u46 46) u64 64),Z3823⟩,⟨⟨(R u76 Z797 76),(R (R Z5726 u50 50) u114 114),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u36 Z1820 36),(R Z6969 u52 52),(R u36 Z1820 36),(R u36 Z1820 36)⟩,Z2857,Z4262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4342,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),(R Z5783 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1920 u117 117),Z7027,(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z2923⟩,⟨⟨Z290,(R Z4987 u117 117),Z290,Z290⟩,⟨Z1046,Z6142,Z1046,Z1046⟩,⟨Z2076,Z7377,Z2076,Z2076⟩,Z3351⟩,⟨⟨Z450,(R (R Z5202 u50 50) u114 114),Z450,Z450⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6602,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2310,(R Z7806 u52 52),Z2310,Z2310⟩,Z3611⟩,⟨⟨(R Z678 u46 46),Z5436,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u28 Z1607 28),(R Z6881 u52 52),(R u28 Z1607 28),(R u28 Z1607 28)⟩,Z2629,Z3875⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4568 u50 50) u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z913 u114 114),Z5850,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1957,(R Z7080 u52 52),Z1957,Z1957⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z317 7),(R (R Z5042 u50 50) u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1114,(R Z6226 u52 52),Z1114,Z1114⟩,⟨(R u121 Z2126 121),Z7470,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3415⟩,⟨⟨(R Z514 u12 12),(R (R Z5298 u50 50) u114 114),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u28 Z1349 28),Z6678,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u126 Z2382 126),(R Z7840 u52 52),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3671⟩,⟨⟨(R u7 Z720 7),(R (R Z5488 u50 50) u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),(R Z6899 u52 52),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2662,Z4062⟩⟩,⟨⟨⟨Z88,Z4702,Z88,Z88⟩,⟨Z967,Z5978,Z967,Z967⟩,⟨(R u7 Z1990 7),Z7195,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u7 Z339 7),Z5086,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1148 7),Z6374,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2219 107),(R Z7610 u52 52),(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3458⟩,⟨⟨(R u76 Z577 76),Z5344,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u28 Z1403 28),(R Z6762 u52 52),(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R u107 Z2434 107),Z3756⟩,⟨⟨Z774,(R Z5628 u117 117),Z774,Z774⟩,⟨(R Z1760 u100 100),Z6939,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R Z2741 u54 54) u61 61),Z4172⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4935,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1000,Z6042,Z1000,Z1000⟩,⟨Z2024,Z7274,Z2024,Z2024⟩,(R u126 Z3205 126)⟩,⟨⟨Z386,(R (R Z5151 u50 50) u114 114),Z386,Z386⟩,⟨Z1225,Z6474,Z1225,Z1225⟩,⟨(R u107 Z2241 107),(R Z7687 u52 52),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3524⟩,⟨⟨(R u93 Z628 93),(R Z5393 u117 117),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6851,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,Z2491,Z3830⟩,⟨⟨(R u76 Z801 76),(R (R Z5738 u50 50) u114 114),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u36 Z1827 36),Z6977,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R (R Z2876 u87 87) u127 127),Z4282⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30330 ok30330)
