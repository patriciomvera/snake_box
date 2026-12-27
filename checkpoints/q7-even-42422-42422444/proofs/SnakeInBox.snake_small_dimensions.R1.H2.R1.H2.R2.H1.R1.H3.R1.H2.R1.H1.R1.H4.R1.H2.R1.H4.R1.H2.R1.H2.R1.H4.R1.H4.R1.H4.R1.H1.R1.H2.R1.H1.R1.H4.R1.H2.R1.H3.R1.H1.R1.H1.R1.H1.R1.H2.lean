import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s34404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 119855828107354) (lf 57349) (lf 57349)) (node (lf 10805780625) (lf 981883682867068980) (lf 10805780625) (lf 10805780625)) (node (lf 129207314800843) (lf 6125039685380314759180) (lf 129207314800843) (lf 129207314800843)) (node (lf 24696717360) (lf 127557845942340) (lf 24696717360) (lf 24696717360))) (node (node (lf 112161730035853) (lf 92369446043676) (lf 112161730035853) (lf 112161730035853)) (node (lf 102815948431523) (lf 1026922977675739194) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027423888) (lf 1044949472692011028) (lf 14027423888) (lf 14027423888)) (lf 3211543)) (node (node (lf 83417800140907063963435012) (lf 11275075624) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12148170915) (lf 1053968764695822438) (lf 12148170915) (lf 12148170915)) (node (lf 1558297154224275482) (lf 8191264180520473935898) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3195211)) (node (node (lf 102815008792731) (lf 981879282807144492) (lf 102815008792731) (lf 102815008792731)) (node (lf 15235342531) (lf 1044928581165465608) (lf 15235342531) (lf 15235342531)) (node (lf 128108608643239) (lf 7453367404769078444074) (lf 128108608643239) (lf 128108608643239)) (lf 3473789))) (node (node (node (lf 1335443) (lf 8412471985918548705304) (lf 1335443) (lf 1335443)) (node (lf 12148121763) (lf 14227767368) (lf 12148121763) (lf 12148121763)) (node (lf 114912724082885) (lf 8781442889593360089100) (lf 114912724082885) (lf 114912724082885)) (node (lf 958565) (lf 972891882277961802) (lf 958565) (lf 958565))) (node (node (lf 1695879) (lf 774704905868115996) (lf 1695879) (lf 1695879)) (node (lf 33538393350157) (lf 119854821228616) (lf 33538393350157) (lf 33538393350157)) (node (lf 1531287650685304900) (lf 1044926383081701398) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3293473)) (node (node (lf 954862087519248530) (lf 918826689403387944) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 171531867422744) (lf 972854494452875272) (lf 171531867422744) (lf 171531867422744)) (node (lf 6510338127) (lf 7305793446681575456800) (lf 6510338127) (lf 6510338127)) (lf 3490135)) (node (node (lf 18143888187405) (lf 963864886311043116) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377247941) (lf 972885280778911752) (lf 125908377247941) (lf 125908377247941)) (node (lf 8781695141208057757862) (lf 1071984266072408106) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 10470088732))) (node (node (node (lf 1368199) (lf 10201333784) (lf 1368199) (lf 1368199)) (node (lf 10847144907794593103878) (lf 14227865684) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449731147) (lf 7305586274501646270484) (lf 7449731147) (lf 7449731147)) (node (lf 210014640652350) (lf 1071984269562069086) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 9731940489) (lf 8633913981795782049820) (lf 9731940489) (lf 9731940489)) (node (lf 7449468971) (lf 1026932873280389196) (lf 7449468971) (lf 7449468971)) (node (lf 12618104422856248672326) (lf 7674755344256643710998) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3211569)) (node (node (lf 13745439023113) (lf 1035920280117837864) (lf 13745439023113) (lf 13745439023113)) (node (lf 104466155389082) (lf 7453160220494521352200) (lf 104466155389082) (lf 104466155389082)) (node (lf 1585320401457250336) (lf 127557845647392) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3424613)) (node (node (lf 6375612447) (lf 12080382004) (lf 6375612447) (lf 6375612447)) (node (lf 98531217821735768159698950) (lf 8781587002582412951560) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630363545428901930) (lf 1044949474571059248) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 12080021511))) (node (node (node (lf 221195) (lf 918817894920978456) (lf 221195) (lf 221195)) (node (lf 97318121824393) (lf 983136) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535523156041) (lf 7453232284685629177876) (lf 44535523156041) (lf 44535523156041)) (lf 3326217)) (node (node (lf 5570256915) (lf 94569274638376) (lf 5570256915) (lf 5570256915)) (node (lf 3288719405) (lf 981902374564741206) (lf 3288719405) (lf 3288719405)) (node (lf 135804116066455) (lf 972865490777276442) (lf 135804116066455) (lf 135804116066455)) (lf 3244351)) (node (node (lf 119307817394325) (lf 112161729380396) (lf 119307817394325) (lf 119307817394325)) (node (lf 1564849) (lf 7231844327605877866504) (lf 1564849) (lf 1564849)) (node (lf 1876069) (lf 1044943976341749798) (lf 1876069) (lf 1876069)) (lf 3359091)) (node (node (lf 14966841503) (lf 7896125296833490157620) (lf 14966841503) (lf 14966841503)) (node (lf 1477224663142137864) (lf 7674512144379207122956) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 7449927759) (lf 1044946176975650878) (lf 7449927759) (lf 7449927759)) (lf 15301927012)))) (node (node (node (node (lf 548869) (lf 128651921129578) (lf 548869) (lf 548869)) (node (lf 1368227) (lf 8634112153373526245428) (lf 1368227) (lf 1368227)) (node (lf 1053962173398221003) (lf 7674566187574735667212) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 811091) (lf 972888583474593862) (lf 811091) (lf 811091))) (node (node (lf 647185) (lf 756690505747988508) (lf 647185) (lf 647185)) (node (lf 129204361715875) (lf 1035940071326974024) (lf 129204361715875) (lf 129204361715875)) (node (lf 6107619411) (lf 1071984264596013076) (lf 6107619411) (lf 6107619411)) (lf 3162395)) (node (node (lf 99516071190675) (lf 11275272232) (lf 99516071190675) (lf 99516071190675)) (node (lf 837768498751226002) (lf 936825696159399948) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122610245001371) (lf 8781587012478017601562) (lf 122610245001371) (lf 122610245001371)) (lf 3391821)) (node (node (lf 120409073885339) (lf 8043699245025388494892) (lf 120409073885339) (lf 120409073885339)) (node (lf 1613893) (lf 7674638242969750470664) (lf 1613893) (lf 1613893)) (node (lf 135805324288199) (lf 7674737340853250474026) (lf 135805324288199) (lf 135805324288199)) (lf 3383707))) (node (node (node (lf 872488965) (lf 94568200896536) (lf 872488965) (lf 872488965)) (node (lf 15369347241) (lf 15301640264) (lf 15369347241) (lf 15369347241)) (node (lf 114362968260804) (lf 7453376395475658784780) (lf 114362968260804) (lf 114362968260804)) (node (lf 991351) (lf 999917878088810570) (lf 991351) (lf 991351))) (node (node (lf 927837191354318982) (lf 810733702887145500) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879686315) (lf 126451891093576) (lf 11879686315) (lf 11879686315)) (node (lf 117112149942421) (lf 7453340372176197894166) (lf 117112149942421) (lf 117112149942421)) (lf 3260711)) (node (node (lf 10256524826167014998022) (lf 954855486422417448) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 34638710399003) (lf 5903624711100845686792) (lf 34638710399003) (lf 34638710399003)) (node (lf 105784551419033653416149022) (lf 7453376406470775062560) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3473755)) (node (node (lf 88521223397525) (lf 1026915279752134700) (lf 88521223397525) (lf 88521223397525)) (node (lf 1026937276964839618) (lf 7674737322161552801800) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 128108608659625) (lf 972885283463266352) (lf 128108608659625) (lf 128108608659625)) (lf 11274616843))) (node (node (node (lf 40134926082057) (lf 10201530392) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486285992611741450374) (lf 14228062292) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027448523) (lf 6125012668180596998164) (lf 14027448523) (lf 14027448523)) (lf 3187075)) (node (node (lf 10805715081) (lf 8043699236229295472668) (lf 10805715081) (lf 10805715081)) (node (lf 11879702699) (lf 963886876543598676) (lf 11879702699) (lf 11879702699)) (node (lf 119311441748119) (lf 972891878788300822) (lf 119311441748119) (lf 119311441748119)) (lf 3424565)) (node (node (lf 1677910025) (lf 1035920281325846568) (lf 1677910025) (lf 1677910025)) (node (lf 4094124077) (lf 1044917586049024008) (lf 4094124077) (lf 4094124077)) (node (lf 6913040483) (lf 7453277330577507614758) (lf 6913040483) (lf 6913040483)) (lf 3457383)) (node (node (lf 4228112407) (lf 12080578612) (lf 4228112407) (lf 4228112407)) (node (lf 127008023109831) (lf 1044957168468213768) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407411765419) (lf 1071984266475061296) (lf 131407411765419) (lf 131407411765419)) (lf 918833285130780683))) (node (node (node (lf 42334217805837) (lf 8043744270026546003992) (lf 42334217805837) (lf 42334217805837)) (node (lf 15637815465) (lf 15436021862) (lf 15637815465) (lf 15637815465)) (node (lf 5436465225) (lf 7453340371076686266388) (lf 5436465225) (lf 5436465225)) (lf 3260685)) (node (node (lf 14161191059) (lf 8633850937998068514856) (lf 14161191059) (lf 14161191059)) (node (lf 11215841098488869093392) (lf 1053959968602800214) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076770979996205891734) (lf 1044926383350136858) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3547567)) (node (node (lf 972865490711134356) (lf 11543511084) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1597507) (lf 972865489569316872) (lf 1597507) (lf 1597507)) (node (lf 128108474425541) (lf 1044946175365038118) (lf 128108474425541) (lf 128108474425541)) (lf 3375481)) (node (node (lf 53328528793625) (lf 918833288083767348) (lf 53328528793625) (lf 53328528793625)) (node (lf 99739700883462732043010058) (lf 8781316788803793485836) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411994831) (lf 8781587032269226901566) (lf 131407411994831) (lf 131407411994831)) (lf 15704342539)))) (node (node (node (node (lf 548875) (lf 92369177608216) (lf 548875) (lf 548875)) (node (lf 11476983971) (lf 112162668904506) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921925) (lf 7674593209172499939340) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023651) (lf 972891882009526342) (lf 2023651) (lf 2023651))) (node (node (lf 647215) (lf 94568469331996) (lf 647215) (lf 647215)) (node (lf 1053937981860438178) (lf 1053958868151468104) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14295916691) (lf 7674566193072293806102) (lf 14295916691) (lf 14295916691)) (lf 3293467)) (node (node (lf 117110136283283) (lf 954855485617012776) (lf 117110136283283) (lf 117110136283283)) (node (lf 11363716799950764785684) (lf 1071971068376105040) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 120410617757850) (lf 7305658338692754096160) (lf 120410617757850) (lf 120410617757850)) (lf 3244369)) (node (node (lf 981871590655615122) (lf 8043735273822407524396) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 55531042054213) (lf 7305766411889671651336) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526567) (lf 8191264189316566958122) (lf 131407143526567) (lf 131407143526567)) (lf 3506559))) (node (node (node (lf 4630618117) (lf 8633850929201975492632) (lf 4630618117) (lf 4630618117)) (node (lf 125355869667490) (lf 116561923440716) (lf 125355869667490) (lf 125355869667490)) (node (lf 114362968211596) (lf 8781559983183671934988) (lf 114362968211596) (lf 114362968211596)) (node (lf 974935) (lf 127557846040656) (lf 974935) (lf 974935))) (node (node (lf 3288473613) (lf 117658213859356) (lf 3288473613) (lf 3288473613)) (node (lf 96768634470540) (lf 954875279242330188) (lf 96768634470540) (lf 96768634470540)) (node (lf 972894631594852500) (lf 7674728322658879438870) (lf 972894631594852500) (lf 972894631594852500)) (lf 3195179)) (node (node (lf 118207768879251) (lf 8412679160297501147176) (lf 118207768879251) (lf 118207768879251)) (node (lf 11584834534455804051498) (lf 7674512142180183867400) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1004422578034032798) (lf 7674755349754201849888) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3375457)) (node (node (lf 87971467575444) (lf 1035922480349102124) (lf 87971467575444) (lf 87971467575444)) (node (lf 56630151028807) (lf 7674755336560062316552) (lf 56630151028807) (lf 56630151028807)) (node (lf 15638249640) (lf 972886382974910512) (lf 15638249640) (lf 15638249640)) (lf 1026913080728420363))) (node (node (node (lf 79791760605869319544422404) (lf 963853888912949272) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1384489) (lf 14362280022) (lf 1384489) (lf 1384489)) (node (lf 13893198023) (lf 7674539170375017906196) (lf 13893198023) (lf 13893198023)) (lf 3318163)) (node (node (lf 14027071633) (lf 8634031075386093895708) (lf 14027071633) (lf 14027071633)) (node (lf 11745452199) (lf 116556286394452) (lf 11745452199) (lf 11745452199)) (node (lf 135804250415303) (lf 999917874599149590) (lf 135804250415303) (lf 135804250415303)) (lf 3227961)) (node (node (lf 2214797321) (lf 7822230229749414133804) (lf 2214797321) (lf 2214797321)) (node (lf 4094009373) (lf 7305604282303086018568) (lf 4094009373) (lf 4094009373)) (node (lf 15772459235) (lf 7453340380972290916390) (lf 15772459235) (lf 15772459235)) (lf 3457387)) (node (node (lf 10805829783) (lf 918833285130944564) (lf 10805829783) (lf 10805829783)) (node (lf 1035945575865442438) (lf 5903624713299868942348) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 130857655943338) (lf 7453376422963449479230) (lf 130857655943338) (lf 130857655943338)) (lf 1105992))) (node (node (node (lf 95118293082253) (lf 981868288093667352) (lf 95118293082253) (lf 95118293082253)) (node (lf 1400875) (lf 1026922976333332538) (lf 1400875) (lf 1400875)) (node (lf 6510223437) (lf 7453376399873705295892) (lf 6510223437) (lf 6510223437)) (lf 3244303)) (node (node (lf 12013756563) (lf 8043591156435308150824) (lf 12013756563) (lf 12013756563)) (node (lf 11879686289) (lf 1026940569861783642) (lf 11879686289) (lf 11879686289)) (node (lf 14564376788) (lf 7674638252865355120666) (lf 14564376788) (lf 14564376788)) (lf 3227975)) (node (node (lf 1269787) (lf 837764093523214380) (lf 1269787) (lf 1269787)) (node (lf 5570617411) (lf 7305658325498614562824) (lf 5570617411) (lf 5570617411)) (node (lf 1892455) (lf 1044949473899970598) (lf 1892455) (lf 1892455)) (lf 3473785)) (node (node (lf 87046200935750735069642768) (lf 954862085102796852) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 113813212455107) (lf 972859992279531532) (lf 113813212455107) (lf 113813212455107)) (node (lf 1076488969238724782) (lf 1044943978355015748) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 102263641669690)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7822176175558769311768) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 125356808634426) (lf 15235113123) (lf 15235113123)) (node (lf 1495239061920104516) (lf 7674611223571009454092) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1859763) (lf 127557845958726) (lf 1859763) (lf 1859763))) (node (node (lf 1433745) (lf 7895981168451274506268) (lf 1433745) (lf 1433745)) (node (lf 1417261) (lf 1053959967663112264) (lf 1417261) (lf 1417261)) (node (lf 14698569923) (lf 8781370837496880168982) (lf 14698569923) (lf 14698569923)) (lf 3178785)) (node (node (lf 117110136348821) (lf 1026913080728682536) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120606761) (lf 7231754255613330292744) (lf 8120606761) (lf 8120606761)) (node (lf 53332690034767) (lf 7453250305681208459296) (lf 53332690034767) (lf 53332690034767)) (lf 3473749)) (node (node (lf 1286173) (lf 954857687056285740) (lf 1286173) (lf 1286173)) (node (lf 97926681079912863791333380) (lf 1044939576281907208) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143297191) (lf 999917875941326890) (lf 131407143297191) (lf 131407143297191)) (lf 10201653272))) (node (node (node (lf 319495) (lf 810731503863889944) (lf 319495) (lf 319495)) (node (lf 56628003282983) (lf 126457528238156) (lf 56628003282983) (lf 56628003282983)) (node (lf 6376005711) (lf 999917873928060940) (lf 6376005711) (lf 6376005711)) (node (lf 25502318652) (lf 1071984268622544976) (lf 25502318652) (lf 25502318652))) (node (node (lf 5435957257) (lf 10469965852) (lf 5435957257) (lf 5435957257)) (node (lf 4228259887) (lf 981896877006602316) (lf 4228259887) (lf 4228259887)) (node (lf 52232641470535) (lf 7674737329858134196246) (lf 52232641470535) (lf 52232641470535)) (lf 3391789)) (node (node (lf 963853893275631750) (lf 8486484150990983086120) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015911211163) (lf 6272568599774962565128) (lf 105015911211163) (lf 105015911211163)) (node (lf 1004422578034032798) (lf 972891879459389472) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3490145)) (node (node (lf 1302559) (lf 112162266251316) (lf 1302559) (lf 1302559)) (node (lf 98530627489893313900199942) (lf 8781559980984648679432) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030076604459) (lf 8191264192615101841456) (lf 61030076604459) (lf 61030076604459)) (lf 954857688062918700))) (node (node (node (lf 83572548509830) (lf 1035911484024619032) (lf 83572548509830) (lf 83572548509830)) (node (lf 3288670217) (lf 128657491050586) (lf 3288670217) (lf 3288670217)) (node (lf 16040714439) (lf 7305631310497920057364) (lf 16040714439) (lf 16040714439)) (lf 3211529)) (node (node (lf 1543675923) (lf 1026906483659112476) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 1035944470581657684) (lf 16040452263) (lf 16040452263)) (node (lf 118211661586583) (lf 7231844337501482516506) (lf 118211661586583) (lf 118211661586583)) (lf 3391803)) (node (node (lf 88520954929289) (lf 8486313016404165951532) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819325103) (lf 1044919785072312328) (lf 12819325103) (lf 12819325103)) (node (lf 15504007363) (lf 972885282792177702) (lf 15504007363) (lf 15504007363)) (lf 3441009)) (node (node (lf 12819095707) (lf 1026919677798449204) (lf 12819095707) (lf 12819095707)) (node (lf 44535120453641) (lf 7010429357724455305228) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449960551) (lf 8781541996272953114686) (lf 7449960551) (lf 7449960551)) (lf 14362402902))) (node (node (node (lf 94568470151309) (lf 1026904285978066968) (lf 94568470151309) (lf 94568470151309)) (node (lf 90068884532267570048622602) (lf 918836586618650682) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027440332) (lf 972888580119150612) (lf 14027440332) (lf 14027440332)) (lf 3178773)) (node (node (lf 29139004497941) (lf 112161460944936) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959857203) (lf 1053968763756265568) (lf 3959857203) (lf 3959857203)) (node (lf 14564360344) (lf 7453376403172240179226) (lf 14564360344) (lf 14564360344)) (lf 3408201)) (node (node (lf 85231410240267290920763402) (lf 8633913990591875072044) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161584323) (lf 1044926382142177288) (lf 14161584323) (lf 14161584323)) (node (lf 13208400242012121219142) (lf 1071984265803972646) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3375485)) (node (node (lf 10805829785) (lf 963869284357554228) (lf 10805829785) (lf 10805829785)) (node (lf 129206375243971) (lf 7305604284502109274124) (lf 129206375243971) (lf 129206375243971)) (node (lf 7449747505) (lf 8781560013969997512772) (lf 7449747505) (lf 7449747505)) (lf 125353386082376))))) (node (node (node (node (node (lf 90117) (lf 9060679776) (lf 90117) (lf 90117)) (node (lf 725166411895472272) (lf 1053941275965521972) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 129207314768067) (lf 7231844329804901122060) (lf 129207314768067) (lf 129207314768067)) (node (lf 974947) (lf 1071975471724216388) (lf 974947) (lf 974947))) (node (node (lf 139275) (lf 6862945485923151052828) (lf 139275) (lf 139275)) (node (lf 129204227498147) (lf 1053944575440011322) (lf 129204227498147) (lf 129204227498147)) (node (lf 1728595) (lf 999917874464931860) (lf 1728595) (lf 1728595)) (lf 3227927)) (node (node (lf 83418980732527781374738436) (lf 125355600674856) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12148170899) (lf 909801899371872264) (lf 12148170899) (lf 12148170899)) (node (lf 1558297154224209946) (lf 1044946174559731738) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3244363)) (node (node (lf 120407194837147) (lf 94564443029548) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161633475) (lf 7231916385199915925512) (lf 14161633475) (lf 14161633475)) (node (lf 135805726957799) (lf 7674728333653995716650) (lf 135805726957799) (lf 135805726957799)) (lf 3506557))) (node (node (node (lf 1597587) (lf 8486258962213521129496) (lf 1597587) (lf 1597587)) (node (lf 15369347235) (lf 14362001480) (lf 15369347235) (lf 15369347235)) (node (lf 114912724082829) (lf 7453340366678639755276) (lf 114912724082829) (lf 114912724082829)) (node (lf 958549) (lf 8191291228506517274698) (lf 958549) (lf 958549))) (node (node (lf 1433759) (lf 98966515908636) (lf 1433759) (lf 1433759)) (node (lf 1351112876781576234) (lf 8053850184) (lf 1351112876781576234) (lf 1351112876781576234)) (node (lf 1531287650685304852) (lf 7453250300183650320406) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3162407)) (node (node (lf 954862087519273109) (lf 8412634124301227360296) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 171531867324440) (lf 1044912088490803208) (lf 171531867324440) (lf 171531867324440)) (node (lf 6510338079) (lf 7453367399271520305184) (lf 6510338079) (lf 6510338079)) (lf 3359067)) (node (node (lf 10478020867438799962132) (lf 981879283209945132) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 116561924366530) (lf 8191237149027105013768) (lf 116561924366530) (lf 116561924366530)) (node (lf 9076843046387410583718) (lf 7453340386469849055280) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 85770967253020))) (node (node (node (lf 1630343) (lf 125354526933016) (lf 1630343) (lf 1630343)) (node (lf 127004935774371) (lf 125358553464916) (lf 127004935774371) (lf 127004935774371)) (node (lf 6375989319) (lf 7453160227091591118868) (lf 6375989319) (lf 6375989319)) (lf 210014640521278)) (node (node (lf 10805715085) (lf 837755300651417628) (lf 10805715085) (lf 10805715085)) (node (lf 4228243495) (lf 8634112166567665778764) (lf 4228243495) (lf 4228243495)) (node (lf 12618104422856248672278) (lf 972888580253368342) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3244337)) (node (node (lf 1677910037) (lf 92367030583336) (lf 1677910037) (lf 1677910037)) (node (lf 102816283967642) (lf 7674521149379438624776) (lf 102816283967642) (lf 102816283967642)) (node (lf 1585320401457250336) (lf 1071984265401319456) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3457381)) (node (node (lf 2080595991) (lf 125356405981236) (lf 2080595991) (lf 2080595991)) (node (lf 118211393151171) (lf 999917873659625480) (lf 118211393151171) (lf 118211393151171)) (node (lf 1630361895557480490) (lf 999917876343980080) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 12080701492))) (node (node (node (lf 352267) (lf 954846690329395224) (lf 352267) (lf 352267)) (node (lf 128104984289447) (lf 126459138850916) (lf 128104984289447) (lf 128104984289447)) (node (lf 53331750412365) (lf 7674593213570546450452) (lf 53331750412365) (lf 53331750412365)) (lf 3178765)) (node (node (lf 10134659219) (lf 6862963506918730334248) (lf 10134659219) (lf 10134659219)) (node (lf 3288703017) (lf 1026938369496318038) (lf 3288703017) (lf 3288703017)) (node (lf 9076798002144061571270) (lf 8191075029336124031002) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3277119)) (node (node (lf 119307280490633) (lf 116559775957036) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564833) (lf 7305631303900850290696) (lf 1564833) (lf 1564833)) (node (lf 1603345245797105732) (lf 7674755353052736733222) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3391859)) (node (node (lf 8191210140627843104918) (lf 8043699249423435006004) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1663051) (lf 972858892767887372) (lf 1663051) (lf 1663051)) (node (lf 909391) (lf 8781560010671462629438) (lf 909391) (lf 909391)) (lf 15301640203)))) (node (node (node (node (lf 548871) (lf 6198808653873847435288) (lf 548871) (lf 548871)) (node (lf 1400995) (lf 1035926878395613236) (lf 1400995) (lf 1400995)) (node (lf 1053962173263995074) (lf 972865489837752332) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 811059) (lf 8191264204709729747014) (lf 811059) (lf 811059))) (node (node (lf 385035) (lf 8412471988117571960860) (lf 385035) (lf 385035)) (node (lf 129205167055019) (lf 1053954470104891464) (lf 129205167055019) (lf 129205167055019)) (node (lf 14430150867) (lf 7453178242589612261398) (lf 14430150867) (lf 14430150867)) (lf 3195163)) (node (node (lf 117108257235091) (lf 8412553059507934543912) (lf 117108257235091) (lf 117108257235091)) (node (lf 1482805) (lf 909820591069544490) (lf 1482805) (lf 1482805)) (node (lf 122060489244874) (lf 999917874867585050) (lf 122060489244874) (lf 122060489244874)) (lf 3440973)) (node (node (lf 120409073901723) (lf 918828888426643500) (lf 120409073901723) (lf 120409073901723)) (node (lf 46734412128323) (lf 972874285662470152) (lf 46734412128323) (lf 46734412128323)) (node (lf 135805324288167) (lf 1044943976610185258) (lf 135805324288167) (lf 135805324288167)) (lf 3408255))) (node (node (node (lf 1409359877) (lf 6862963498122637312024) (lf 1409359877) (lf 1409359877)) (node (lf 15369412777) (lf 15435874376) (lf 15369412777) (lf 15369412777)) (node (lf 936861435992506508) (lf 972886380558991372) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8121147495) (lf 127557845991498) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187857) (lf 102265050841116) (lf 1187857) (lf 1187857)) (node (lf 97318390292621) (lf 128650914381896) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311307415701) (lf 7674701301061115166742) (lf 119311307415701) (lf 119311307415701)) (lf 3309863)) (node (node (lf 84023517438318590189256710) (lf 8412670153098246389800) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 33539064422427) (lf 7231790284410349322248) (lf 33539064422427) (lf 33539064422427)) (node (lf 122610245099727) (lf 7674737335355692335136) (lf 122610245099727) (lf 122610245099727)) (lf 3490139)) (node (node (lf 88521223397517) (lf 94566053838892) (lf 88521223397517) (lf 88521223397517)) (node (lf 125358554316997) (lf 972886380290555912) (lf 125358554316997) (lf 125358554316997)) (node (lf 15638249700) (lf 1044942877501194288) (lf 15638249700) (lf 15638249700)) (lf 92368037019688))) (node (node (node (lf 79790579942186610048679940) (lf 837753098406936600) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1035920284480454790) (lf 119861129461846) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14027448519) (lf 7231817312605183361044) (lf 14027448519) (lf 14027448519)) (lf 3195139)) (node (node (lf 11879456905) (lf 8633995046589074866204) (lf 11879456905) (lf 11879456905)) (node (lf 11879702695) (lf 8634058127770183745620) (lf 11879702695) (lf 11879702695)) (node (lf 122610110881991) (lf 8191291199919214952470) (lf 122610110881991) (lf 122610110881991)) (lf 3522869)) (node (node (lf 18143619751945) (lf 98967589650476) (lf 18143619751945) (lf 18143619751945)) (node (lf 4094124061) (lf 8781325793804024987656) (lf 4094124061) (lf 4094124061)) (node (lf 7181475939) (lf 7674638259462424887334) (lf 7181475939) (lf 7181475939)) (lf 3359083)) (node (node (lf 6375596055) (lf 7527109350565335220276) (lf 6375596055) (lf 6375596055)) (node (lf 963883583311200390) (lf 1071984263790706696) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 129207851638955) (lf 7305793463174249873470) (lf 129207851638955) (lf 129207851638955)) (lf 981883680853491723))) (node (node (node (lf 80999653353768227677749252) (lf 963853889584152600) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15637749897) (lf 15704457322) (lf 15637749897) (lf 15637749897)) (node (lf 6510223439) (lf 7305793440084505690132) (lf 6510223439) (lf 6510223439)) (lf 3293453)) (node (node (lf 10403111059) (lf 774711502937882664) (lf 10403111059) (lf 10403111059)) (node (lf 11879702701) (lf 1026940568519573594) (lf 11879702701) (lf 11879702701)) (node (lf 9076798002144061472918) (lf 7453250302382673575962) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3178821)) (node (node (lf 972861642219094152) (lf 125355869110316) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4765294659) (lf 8191075019440519381000) (lf 4765294659) (lf 4765294659)) (node (lf 15638241507) (lf 8781559997477323096102) (lf 15638241507) (lf 15638241507)) (lf 3408249)) (node (node (lf 53328528777241) (lf 8043735278220454035508) (lf 53328528777241) (lf 53328528777241)) (node (lf 99740291179273090748661770) (lf 7231799293808627335180) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411994799) (lf 127557845893182) (lf 131407411994799) (lf 131407411994799)) (lf 983047)))) (node (node (node (node (lf 286739) (lf 6862945483724127797272) (lf 286739) (lf 286739)) (node (lf 12013854883) (lf 116560715481146) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921869) (lf 1044926382410612748) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023635) (lf 8191291226307494019142) (lf 2023635) (lf 2023635))) (node (node (lf 81605370723245044590002182) (lf 774704902646890524) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1053944579064430763) (lf 116556286296136) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14698602707) (lf 972865490508840982) (lf 14698602707) (lf 14698602707)) (lf 3326235)) (node (node (lf 99516339658901) (lf 963862685005971496) (lf 99516339658901) (lf 99516339658901)) (node (lf 12148170901) (lf 5460866824533992112136) (lf 12148170901) (lf 12148170901)) (node (lf 999919527894007962) (lf 7453232291282698944544) (lf 999919527894007962) (lf 999919527894007962)) (lf 3375445)) (node (node (lf 981886983952629915) (lf 954857685445673004) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 46734143692805) (lf 7453340364479616499720) (lf 46734143692805) (lf 46734143692805)) (node (lf 127008828350631) (lf 1044946175633473578) (lf 127008828350631) (lf 127008828350631)) (lf 9060286475))) (node (node (node (lf 4630683653) (lf 774702706844860440) (lf 4630683653) (lf 4630683653)) (node (lf 125356406538402) (lf 117661435084876) (lf 125356406538402) (lf 125356406538402)) (node (lf 1695823) (lf 972891878117212172) (lf 1695823) (lf 1695823)) (node (lf 16577781975) (lf 1071975472529522768) (lf 16577781975) (lf 16577781975))) (node (node (lf 5435957261) (lf 10469769244) (lf 5435957261) (lf 5435957261)) (node (lf 1433647) (lf 963882476886474828) (lf 1433647) (lf 1433647)) (node (lf 117112082825364) (lf 972885281718435862) (lf 117112082825364) (lf 117112082825364)) (lf 3244331)) (node (node (lf 118208171548823) (lf 963862687287787560) (lf 118208171548823) (lf 118208171548823)) (node (lf 11584825526706189451290) (lf 972858892499451912) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 122610177982622) (lf 972888580924456992) (lf 122610177982622) (lf 122610177982622)) (lf 3408225)) (node (node (lf 87971467575436) (lf 1053936878858616876) (lf 87971467575436) (lf 87971467575436)) (node (lf 56630687899719) (lf 972888579313844232) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638233256) (lf 1044943977012838448) (lf 15638233256) (lf 15638233256)) (lf 92368037412904))) (node (node (node (lf 79791760605869320014209030) (lf 981868287690866712) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3288670247) (lf 14630518874) (lf 3288670247) (lf 3288670247)) (node (lf 14966972619) (lf 972862191839690772) (lf 14966972619) (lf 14966972619)) (lf 3350935)) (node (node (lf 14027202705) (lf 8412679153700431380508) (lf 14027202705) (lf 14027202705)) (node (lf 12819226795) (lf 8634103163766457532500) (lf 12819226795) (lf 12819226795)) (node (lf 119311441649815) (lf 127557845565462) (lf 119311441649815) (lf 119311441649815)) (lf 3277113)) (node (node (lf 88520954929301) (lf 7896017206044386557996) (lf 88520954929301) (lf 88520954929301)) (node (lf 1564735) (lf 7453178234893030866952) (lf 1564735) (lf 1564735)) (node (lf 15369789635) (lf 7305793449980110340134) (lf 15369789635) (lf 15369789635)) (lf 3285391)) (node (node (lf 12819112095) (lf 954862082686779444) (lf 12819112095) (lf 12819112095)) (node (lf 8486466157489704943750) (lf 6124985642184786214924) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 129207784521898) (lf 7674737351848366751806) (lf 129207784521898) (lf 129207784521898)) (lf 13691314252))) (node (node (node (lf 112710479126669) (lf 981868289704280088) (lf 112710479126669) (lf 112710479126669)) (node (lf 32438747504683) (lf 102262635036730) (lf 32438747504683) (lf 32438747504683)) (node (lf 6510223433) (lf 7674737328758622568468) (lf 6510223433) (lf 6510223433)) (lf 3260687)) (node (node (lf 14161240211) (lf 810740299956912168) (lf 14161240211) (lf 14161240211)) (node (lf 11879653521) (lf 1035947769116541018) (lf 11879653521) (lf 11879653521)) (node (lf 119311374647448) (lf 7453340374375221149722) (lf 119311374647448) (lf 119311374647448)) (lf 3260743)) (node (node (lf 32437673631771) (lf 7822257251347178405932) (lf 32437673631771) (lf 32437673631771)) (node (lf 6644359235) (lf 7453232278088559411208) (lf 6644359235) (lf 6644359235)) (node (lf 56631493189671) (lf 999917875672891430) (lf 56631493189671) (lf 56631493189671)) (lf 3506553)) (node (node (lf 10625756950164884619280) (lf 8043744285419708792884) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 120410416455883) (lf 1044917586317459468) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407344681134) (lf 7674755369545411149892) (lf 131407344681134) (lf 131407344681134)) (lf 102263642062906)))) (node (node (node (node (lf 1204359) (lf 7895963151853741735960) (lf 1204359) (lf 1204359)) (node (lf 11611218083) (lf 128655343566906) (lf 11611218083) (lf 11611218083)) (node (lf 1495239061920104460) (lf 7453277316283856453644) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1728691) (lf 1071975471858434118) (lf 1728691) (lf 1728691))) (node (node (lf 1695889) (lf 8412490002516081475612) (lf 1695889) (lf 1695889)) (node (lf 33538393350187) (lf 117655797940296) (lf 33538393350187) (lf 33538393350187)) (node (lf 14698569875) (lf 7453232285785140805654) (lf 14698569875) (lf 14698569875)) (lf 3211553)) (node (node (lf 810733705035423890) (lf 1035920280117641256) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 8120606745) (lf 7305541231908302716936) (lf 8120606745) (lf 8120606745)) (node (lf 6510338139) (lf 7453277327278972731424) (lf 6510338139) (lf 6510338139)) (lf 3490133)) (node (node (lf 18143888236565) (lf 8043744281021662281772) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111747289283) (lf 8781505937789120135176) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805189808295) (lf 127557845729322) (lf 135805189808295) (lf 135805189808295)) (lf 10200743947))) (node (node (node (lf 581639) (lf 10201137176) (lf 581639) (lf 581639)) (node (lf 10846892702916925472774) (lf 128656551526476) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7449747535) (lf 127557845483532) (lf 7449747535) (lf 7449747535)) (node (lf 7986864223) (lf 127558248759390) (lf 7986864223) (lf 7986864223))) (node (node (lf 3288604689) (lf 837755297430192156) (lf 3288604689) (lf 3288604689)) (node (lf 7449485359) (lf 112158239883340) (lf 7449485359) (lf 7449485359)) (node (lf 47834326425623) (lf 972886381230080022) (lf 47834326425623) (lf 47834326425623)) (lf 3457325)) (node (node (lf 963857191877664902) (lf 8634058103580927934504) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 102816351084699) (lf 7010438362724686807048) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332689952801) (lf 1044949473497317408) (lf 53332689952801) (lf 53332689952801)) (lf 3514795)) (node (node (lf 2214846491) (lf 116560312827956) (lf 2214846491) (lf 2214846491)) (node (lf 98531217785703672605851654) (lf 972891877848776712) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 58830516477995) (lf 1044946176036126768) (lf 58830516477995) (lf 58830516477995)) (lf 981879282806915083))) (node (node (node (lf 92368641532038) (lf 1053925882802536472) (lf 92368641532038) (lf 92368641532038)) (node (lf 11879653543) (lf 14630715482) (lf 11879653543) (lf 11879653543)) (node (lf 16040845519) (lf 7453205263087864905748) (lf 16040845519) (lf 16040845519)) (lf 3227913)) (node (node (lf 1812111379) (lf 85769960816668) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 1053958869091172436) (lf 16040583343) (lf 16040583343)) (node (lf 135804653068487) (lf 7305631313796454940698) (lf 135804653068487) (lf 135804653068487)) (lf 3506491)) (node (node (lf 119307817394327) (lf 810742498980167724) (lf 119307817394327) (lf 119307817394327)) (node (lf 12819325087) (lf 8781343808202534502408) (lf 12819325087) (lf 12819325087)) (node (lf 15504007331) (lf 7453376409769309945894) (lf 15504007331) (lf 15504007331)) (lf 3457393)) (node (node (lf 14966579355) (lf 1053941275965325364) (lf 14966579355) (lf 14966579355)) (node (lf 44535120437257) (lf 7231790286609372577804) (lf 44535120437257) (lf 44535120437257)) (node (lf 909419) (lf 7674755366246876266558) (lf 909419) (lf 909419)) (lf 14630838362))) (node (node (node (lf 112160656195725) (lf 1035911485232824344) (lf 112160656195725) (lf 112160656195725)) (node (lf 90068884532267569981440010) (lf 954865383637680186) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912791199888) (lf 8191264177221939052564) (lf 114912791199888) (lf 114912791199888)) (lf 3195157)) (node (node (lf 46731190542357) (lf 116559507521576) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557187619) (lf 126451891093600) (lf 3557187619) (lf 3557187619)) (node (lf 1794139) (lf 972886381498515482) (lf 1794139) (lf 1794139)) (lf 3424585)) (node (node (lf 85232590831888008332066826) (lf 837764096744439852) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235326147) (lf 7453250292487068925960) (lf 15235326147) (lf 15235326147)) (node (lf 13208400242012121219110) (lf 7453277332776530870314) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3391869)) (node (node (lf 88521223381137) (lf 981883681256456244) (lf 88521223381137) (lf 88521223381137)) (node (lf 129207314784459) (lf 7453178237092054122508) (lf 129207314784459) (lf 129207314784459)) (node (lf 24696963152) (lf 972891881875308612) (lf 24696963152) (lf 24696963152)) (lf 128649974579207))))) (node (node (node (node (node (lf 155653) (lf 125353386246244) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 98964100350004) (lf 1335331) (lf 1335331)) (node (lf 981897982156300482) (lf 7305631306099873546252) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 974931) (lf 1071984267817238596) (lf 974931) (lf 974931))) (node (node (lf 253969) (lf 756690504137375772) (lf 253969) (lf 253969)) (node (lf 129205167038635) (lf 954875276826345544) (lf 129205167038635) (lf 129205167038635)) (node (lf 5839167571) (lf 127557845549076) (lf 5839167571) (lf 5839167571)) (lf 3277079)) (node (node (lf 83418980840614172431630340) (lf 126455112319016) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12550824099) (lf 118756383563784) (lf 12550824099) (lf 12550824099)) (node (lf 1558295504352788506) (lf 972891879056736282) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3342667)) (node (node (lf 102814874558611) (lf 1053936877918814252) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235375299) (lf 7305703361494888349704) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777095) (lf 1044942877098541098) (lf 131407277777095) (lf 131407277777095)) (lf 3539325))) (node (node (node (lf 1597603) (lf 8633832914803465977880) (lf 1597603) (lf 1597603)) (node (lf 15369412771) (lf 14630469704) (lf 15369412771) (lf 15369412771)) (node (lf 112713566560397) (lf 7453367388276404027404) (lf 112713566560397) (lf 112713566560397)) (node (lf 958517) (lf 1044949476315889738) (lf 958517) (lf 958517))) (node (node (lf 1695903) (lf 7896017197248293535772) (lf 1695903) (lf 1695903)) (node (lf 1351112876580225036) (lf 125352379449416) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 12544308434414017740820) (lf 7453277321781414592534) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3211559)) (node (node (lf 1237015) (lf 8633995053186144632872) (lf 1237015) (lf 1237015)) (node (lf 1405189057927249944) (lf 5534689829625983565832) (lf 1405189057927249944) (lf 1405189057927249944)) (node (lf 6376087639) (lf 7674728328156437577760) (lf 6376087639) (lf 6376087639)) (lf 3391835)) (node (node (lf 10478020865789331144716) (lf 8634058105779951190060) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 125358017388738) (lf 1044942874816839688) (lf 125358017388738) (lf 125358017388738)) (node (lf 9076870068535266164902) (lf 7453367408067613327408) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 954848891969896476))) (node (node (node (lf 1122313) (lf 126454038577176) (lf 1122313) (lf 1122313)) (node (lf 127005338443943) (lf 126458065109076) (lf 127005338443943) (lf 127005338443943)) (node (lf 7449731143) (lf 7674521155976508391444) (lf 7449731143) (lf 7449731143)) (lf 210014103650366)) (node (node (lf 11879456909) (lf 981870486714122268) (lf 11879456909) (lf 11879456909)) (node (lf 7449468967) (lf 1053954471044661324) (lf 7449468967) (lf 7449468967)) (node (lf 122610110882003) (lf 1044946174291296278) (lf 122610110882003) (lf 122610110882003)) (lf 3309873)) (node (node (lf 18143619768329) (lf 8634103139577201721384) (lf 18143619768329) (lf 18143619768329)) (node (lf 855786745484361882) (lf 972859992011096072) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 193520556703776) (lf 7453250308979743342630) (lf 193520556703776) (lf 193520556703776)) (lf 3506533)) (node (node (lf 4228112411) (lf 126455917625396) (lf 4228112411) (lf 4228112411)) (node (lf 127007486173379) (lf 127557845450760) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407411962059) (lf 127557845778480) (lf 131407411962059) (lf 131407411962059)) (lf 12080021515))) (node (node (node (lf 614411) (lf 8634031073187070640152) (lf 614411) (lf 614411)) (node (lf 128104447402121) (lf 128658162139236) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436465229) (lf 7453250299084138692628) (lf 5436465229) (lf 5436465229)) (lf 3195149)) (node (node (lf 10403094675) (lf 774711499716657192) (lf 10403094675) (lf 10403094675)) (node (lf 3288702993) (lf 1053959967663194198) (lf 3288702993) (lf 3288702993)) (node (lf 8191327264458147414166) (lf 7453232287984164061210) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3309887)) (node (node (lf 119307817394313) (lf 117659287601196) (lf 119307817394313) (lf 119307817394313)) (node (lf 1450145) (lf 7453205256490795139080) (lf 1450145) (lf 1450145)) (node (lf 195720855199842) (lf 972888581327110182) (lf 195720855199842) (lf 195720855199842)) (lf 3473779)) (node (node (lf 1318945) (lf 918833286473154612) (lf 1318945) (lf 1318945)) (node (lf 58829174317131) (lf 8191020978444014092300) (lf 58829174317131) (lf 58829174317131)) (node (lf 7449960551) (lf 972891881472655422) (lf 7449960551) (lf 7449960551)) (lf 15436144742)))) (node (node (node (node (lf 155659) (lf 85772107743256) (lf 155659) (lf 155659)) (node (lf 1466531) (lf 1053941276905127988) (lf 1466531) (lf 1466531)) (node (lf 1053962173398212802) (lf 1044923083875680268) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 679987) (lf 1044946177512521798) (lf 679987) (lf 679987))) (node (node (lf 385055) (lf 8633832917002489233436) (lf 385055) (lf 385055)) (node (lf 129205167022243) (lf 112158239719496) (lf 129205167022243) (lf 129205167022243)) (node (lf 14698586323) (lf 7305631311597431685142) (lf 14698586323) (lf 14698586323)) (lf 3244315)) (node (node (lf 99516339626131) (lf 837761897721184296) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557187605) (lf 909823889604427824) (lf 3557187605) (lf 3557187605)) (node (lf 122060489244826) (lf 127557845598234) (lf 122060489244826) (lf 122060489244826)) (lf 3457357)) (node (node (lf 120409073868947) (lf 8633995055385167888428) (lf 120409073868947) (lf 120409073868947)) (node (lf 46734412161093) (lf 1044931879700398088) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608413863) (lf 7674755355251759988778) (lf 128108608413863) (lf 128108608413863)) (lf 3441023))) (node (node (node (lf 4630585349) (lf 774702703623634968) (lf 4630585349) (lf 4630585349)) (node (lf 15369412781) (lf 15704342600) (lf 15369412781) (lf 15369412781)) (node (lf 114362968260748) (lf 1044943974596919308) (lf 114362968260748) (lf 114362968260748)) (node (lf 8121147479) (lf 1044957172897398858) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140957193) (lf 10469572636) (lf 1140957193) (lf 1140957193)) (node (lf 11611234445) (lf 954875277631717452) (lf 11611234445) (lf 11611234445)) (node (lf 118761551708356) (lf 7305793441184017317910) (lf 118761551708356) (lf 118761551708356)) (lf 3326247)) (node (node (lf 10256777031044749778950) (lf 8634031081983163662376) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 34638576050203) (lf 7305577260705321746440) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245099679) (lf 972886381901168672) (lf 122610245099679) (lf 122610245099679)) (lf 3318163)) (node (node (lf 86322065875085) (lf 8634103141776224976940) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 8191246156226359771144) (lf 1630279) (lf 1630279)) (node (lf 128108541542568) (lf 7453376415266868084784) (lf 128108541542568) (lf 128108541542568)) (lf 954855489039663144))) (node (node (node (lf 79791760533807327459983364) (lf 837753101628162072) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1035923583082487942) (lf 14362083414) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14966989007) (lf 7305604288900155785236) (lf 14966989007) (lf 14966989007)) (lf 3227907)) (node (node (lf 14026940553) (lf 918820093944234012) (lf 14026940553) (lf 14026940553)) (node (lf 12819243183) (lf 981901275053113428) (lf 12819243183) (lf 12819243183)) (node (lf 135804653084887) (lf 1044949472826228758) (lf 135804653084887) (lf 135804653084887)) (lf 3178809)) (node (node (lf 2214797333) (lf 810742495758942252) (lf 2214797333) (lf 2214797333)) (node (lf 4094074925) (lf 5903651732698609958920) (lf 4094074925) (lf 4094074925)) (node (lf 7181492323) (lf 972874287675736102) (lf 7181492323) (lf 7181492323)) (lf 3391851)) (node (node (lf 6375858207) (lf 7822257255745224917044) (lf 6375858207) (lf 6375858207)) (node (lf 1035941177349128326) (lf 5534689831825006821388) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130857656139978) (lf 7453367415764194721854) (lf 130857656139978) (lf 130857656139978)) (lf 98965107179572))) (node (node (node (lf 81000833945388945089052676) (lf 8634040080386325397528) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 128104984289417) (lf 918836583665827898) (lf 128104984289417) (lf 128104984289417)) (node (lf 53331750395977) (lf 7453367392674450538516) (lf 53331750395977) (lf 53331750395977)) (lf 3162383)) (node (node (lf 12013723795) (lf 98967321215016) (lf 12013723795) (lf 12013723795)) (node (lf 11879702697) (lf 1053962166686449754) (lf 11879702697) (lf 11879702697)) (node (lf 9076798001593970114710) (lf 1044928582373425178) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162439)) (node (node (lf 972865490711134344) (lf 128654404042796) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 5033730115) (lf 1044923083607244808) (lf 5033730115) (lf 5033730115)) (node (lf 15638241477) (lf 972891879862042662) (lf 15638241477) (lf 15638241477)) (lf 3424633)) (node (node (lf 53328528744465) (lf 954862083492184116) (lf 53328528744465) (lf 53328528744465)) (node (lf 99740291233317385855918090) (lf 7453160222693544607756) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407344877774) (lf 1071984267414585406) (lf 131407344877774) (lf 131407344877774)) (lf 1106040)))) (node (node (node (node (lf 548883) (lf 756688305114120216) (lf 548883) (lf 548883)) (node (lf 15235080355) (lf 117660227125306) (lf 15235080355) (lf 15235080355)) (node (lf 42336231399437) (lf 7231889365801174908940) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023603) (lf 1044949476047454278) (lf 2023603) (lf 2023603))) (node (node (lf 1187975) (lf 7527046286976412385308) (lf 1187975) (lf 1187975)) (node (lf 1053944578930204834) (lf 981902372551442504) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14430134467) (lf 8191075027137100775446) (lf 14430134467) (lf 14430134467)) (lf 3490077)) (node (node (lf 117108525703317) (lf 981877083783888936) (lf 117108525703317) (lf 117108525703317)) (node (lf 12148162708) (lf 5682227753418909384712) (lf 12148162708) (lf 12148162708)) (node (lf 1826911) (lf 7674593220167616217120) (lf 1826911) (lf 1826911)) (lf 3391829)) (node (node (lf 981886983818403986) (lf 8412670155297269645356) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 55531042086981) (lf 7674701293364533772296) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726941383) (lf 8781559999676346351658) (lf 135805726941383) (lf 135805726941383)) (lf 756688309341978648))) (node (node (node (lf 73735) (lf 98966247473176) (lf 73735) (lf 73735)) (node (lf 125356406571170) (lf 13690994764) (lf 125356406571170) (lf 125356406571170)) (node (lf 5436465227) (lf 8191291194421656813580) (lf 5436465227) (lf 5436465227)) (node (lf 16577773782) (lf 1044957173300052048) (lf 16577773782) (lf 16577773782))) (node (node (lf 2214731785) (lf 125354795368476) (lf 2214731785) (lf 2214731785)) (node (lf 3288719403) (lf 963882478497087564) (lf 3288719403) (lf 3288719403)) (node (lf 118761551593620) (lf 1044942875756363798) (lf 118761551593620) (lf 118761551593620)) (lf 3260715)) (node (node (lf 711652314142883974) (lf 981877084186689576) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 105015911276715) (lf 1044916486537379848) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610177917086) (lf 1044946174962384928) (lf 122610177917086) (lf 122610177917086)) (lf 3440993)) (node (node (lf 86321998758028) (lf 102266661453876) (lf 86321998758028) (lf 86321998758028)) (node (lf 56630151012419) (lf 8191264170624869285896) (lf 56630151012419) (lf 56630151012419)) (node (lf 1925227) (lf 7674755358550294872112) (lf 1925227) (lf 1925227)) (lf 94567060275244))) (node (node (node (lf 92919001391241) (lf 83569326751768) (lf 92919001391241) (lf 92919001391241)) (node (lf 26940786663433) (lf 125358956118106) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040714443) (lf 6125039689778361270292) (lf 16040714443) (lf 16040714443)) (lf 3482023)) (node (node (lf 7674638256168252833928) (lf 8634040082585348653084) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040452267) (lf 1026937271326900308) (lf 16040452267) (lf 16040452267)) (node (lf 135804250415255) (lf 1071975468637208598) (lf 135804250415255) (lf 135804250415255)) (lf 3309881)) (node (node (lf 84122774184073) (lf 8043591158634331406380) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228341791) (lf 7674539163777948139528) (lf 4228341791) (lf 4228341791)) (node (lf 15369789603) (lf 7453367402570055188518) (lf 15369789603) (lf 15369789603)) (lf 3375473)) (node (node (lf 14966595743) (lf 981883680853655604) (lf 14966595743) (lf 14966595743)) (node (lf 44535120453701) (lf 6272559594774731063308) (lf 44535120453701) (lf 44535120453701)) (node (lf 1071985919098699946) (lf 972886383914434622) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 14227767303))) (node (node (node (lf 112711552868493) (lf 1053925882802733080) (lf 112711552868493) (lf 112711552868493)) (node (lf 58827831877675) (lf 918836585008037946) (lf 58827831877675) (lf 58827831877675)) (node (lf 53331750363153) (lf 1044943975133790228) (lf 53331750363153) (lf 53331750363153)) (lf 3293455)) (node (node (lf 7748434236364146507923) (lf 102265856147496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 797232803100295312) (lf 1053962167626055770) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311374647448) (lf 7453367395972985421850) (lf 119311374647448) (lf 119311374647448)) (lf 3293511)) (node (node (lf 32437673615379) (lf 8412553061706957799468) (lf 32437673615379) (lf 32437673615379)) (node (lf 13356277955) (lf 7674593206973476683784) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 127557845696550) (lf 61029808136231) (lf 61029808136231)) (lf 3187075)) (node (node (lf 88521357631641) (lf 963869282746941492) (lf 88521357631641) (lf 88521357631641)) (node (lf 129206509478091) (lf 6125012663782550487052) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407076245678) (lf 972888583340376132) (lf 131407076245678) (lf 131407076245678)) (lf 116557292929096)))) (node (node (node (node (lf 1335431) (lf 8043537104443686584344) (lf 1335431) (lf 1335431)) (node (lf 12148088995) (lf 12483231802) (lf 12148088995) (lf 12148088995)) (node (lf 1495237412451287052) (lf 7674638245168773726220) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 135255098540210) (lf 1044957172628963398) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1302663) (lf 8486276978811053899804) (lf 1302663) (lf 1302663)) (node (lf 26941055131661) (lf 119853210615880) (lf 26941055131661) (lf 26941055131661)) (node (lf 8043744303020015894674) (lf 7674593214670058078230) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3244321)) (node (node (lf 954848893111279762) (lf 92367030386728) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 8120508441) (lf 7453115184498247565320) (lf 8120508441) (lf 8120508441)) (node (lf 6510338135) (lf 7305766425083811184672) (lf 6510338135) (lf 6510338135)) (lf 3408215)) (node (node (lf 18143888236557) (lf 8412679162496524402732) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907840311491) (lf 7453367386077380771848) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394310) (lf 1044957170749915178) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 83571943997464))) (node (node (node (lf 1122439) (lf 112160387203096) (lf 1122439) (lf 1122439)) (node (lf 88859811084653856798556166) (lf 13691191372) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302214727) (lf 1071984264059142156) (lf 5302214727) (lf 5302214727)) (node (lf 7449862207) (lf 1071978771601277022) (lf 7449862207) (lf 7449862207))) (node (node (lf 5436088337) (lf 7822257242551085383708) (lf 5436088337) (lf 5436088337)) (node (lf 3154468903) (lf 8486529206778466173004) (lf 3154468903) (lf 3154468903)) (node (lf 52232641372183) (lf 1044943975268007958) (lf 52232641372183) (lf 52232641372183)) (lf 3522861)) (node (node (lf 963857191810515078) (lf 981877085797302312) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 104466155454634) (lf 7231799291609604079624) (lf 104466155454634) (lf 104466155454634)) (node (lf 193520556818512) (lf 8781587015776552484896) (lf 193520556818512) (lf 193520556818512)) (lf 3375461)) (node (node (lf 2214846487) (lf 117659824472116) (lf 2214846487) (lf 2214846487)) (node (lf 98531217821732469624815622) (lf 8191291192222633558024) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1630363545429098570) (lf 8781560002974881234992) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 94564442800139))) (node (node (node (lf 92369178402950) (lf 83570937364504) (lf 92369178402950) (lf 92369178402950)) (node (lf 11342766217) (lf 15301640288) (lf 11342766217) (lf 11342766217)) (node (lf 8781650092566125297862) (lf 7674566191972782178324) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3260681)) (node (node (lf 1812127763) (lf 8634103132980131954716) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959783715651750) (lf 981902372954128470) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609976533143) (lf 7453205266386399789082) (lf 122609976533143) (lf 122609976533143)) (lf 3162431)) (node (node (lf 119307280507017) (lf 102266124582956) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015844126878) (lf 6272613635771236352008) (lf 105015844126878) (lf 105015844126878)) (node (lf 15772442819) (lf 7674737338654227218470) (lf 15772442819) (lf 15772442819)) (lf 3482023)) (node (node (lf 12819095703) (lf 98964100153396) (lf 12819095703) (lf 12819095703)) (node (lf 1477224663142154308) (lf 7305577262904345001996) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 7449960495) (lf 972888582937722942) (lf 7449960495) (lf 7449960495)) (lf 1106016))) (node (node (node (lf 112161729937549) (lf 1053925883742339096) (lf 112161729937549) (lf 112161729937549)) (node (lf 102816082665643) (lf 963872582892437562) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912791199888) (lf 8781559987581718446100) (lf 114912791199888) (lf 114912791199888)) (lf 3227925)) (node (node (lf 46732801155093) (lf 117659019165736) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187603) (lf 128650914381920) (lf 3557187603) (lf 3557187603)) (node (lf 52232909840411) (lf 7674755346455666966554) (lf 52232909840411) (lf 52232909840411)) (lf 3457353)) (node (node (lf 85232590957989897477251082) (lf 918828887084433452) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13624729795) (lf 7674611221371986198536) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777123) (lf 1044931881982099498) (lf 131407277777123) (lf 131407277777123)) (lf 3416479)) (node (node (lf 10805813401) (lf 8486484157588052852788) (lf 10805813401) (lf 10805813401)) (node (lf 120410416439491) (lf 7674539165976971395084) (lf 120410416439491) (lf 120410416439491)) (node (lf 24696963120) (lf 1044949475913236548) (lf 24696963120) (lf 24696963120)) (lf 9060679752))))) (node (node (node (node (node (lf 286725) (lf 126452897874022) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 1026919679140855860) (lf 2886000675) (lf 2886000675)) (node (lf 1053955576194228418) (lf 7453205258689818394636) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 974899) (lf 7674755370644922777670) (lf 974899) (lf 974899))) (node (node (lf 385041) (lf 7895963154052764991516) (lf 385041) (lf 385041)) (node (lf 102816082649251) (lf 981896874993221704) (lf 102816082649251) (lf 102816082649251)) (node (lf 6107603027) (lf 8781650059574266019860) (lf 6107603027) (lf 6107603027)) (lf 3293463)) (node (node (lf 86321931657363) (lf 128654135607336) (lf 86321931657363) (lf 86321931657363)) (node (lf 12550824083) (lf 666609718516678668) (lf 12550824083) (lf 12550824083)) (node (lf 122610245066907) (lf 1044949473094664218) (lf 122610245066907) (lf 122610245066907)) (lf 3375437)) (node (node (lf 120407060603027) (lf 94566053642284) (lf 120407060603027) (lf 120407060603027)) (node (lf 8338874188302428700867) (lf 7453277314084833198088) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777063) (lf 7453376411968333201450) (lf 131407277777063) (lf 131407277777063)) (lf 3359103))) (node (node (node (lf 106663500726406) (lf 756688308335345688) (lf 106663500726406) (lf 106663500726406)) (node (lf 12148121769) (lf 786504) (lf 12148121769) (lf 12148121769)) (node (lf 114912724033677) (lf 972885281047347212) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023543) (lf 8781587038866296668234) (lf 2023543) (lf 2023543))) (node (node (lf 1695919) (lf 8486313007608072929308) (lf 1695919) (lf 1695919)) (node (lf 1351112876781576204) (lf 1053968763756265544) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 1531287650685190164) (lf 7305766419586253045782) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3227943)) (node (node (lf 47830836387863) (lf 918826691014000680) (lf 47830836387863) (lf 47830836387863)) (node (lf 1531963) (lf 5682263782215928414216) (lf 1531963) (lf 1531963)) (node (lf 6376087631) (lf 1044942876427452448) (lf 6376087631) (lf 6376087631)) (lf 3440987)) (node (node (lf 10478020867438799912972) (lf 981879284820557868) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 125358554259650) (lf 7453376393276635529224) (lf 125358554259650) (lf 125358554259650)) (node (lf 9076870067985174806694) (lf 7674728336952530599984) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 11275395112))) (node (node (node (lf 40133852209157) (lf 128653061865496) (lf 40133852209157) (lf 40133852209157)) (node (lf 783718705347707014) (lf 128657088397396) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7449862223) (lf 972859992816402452) (lf 7449862223) (lf 7449862223)) (lf 3162371)) (node (node (lf 14026940557) (lf 85769960620060) (lf 14026940557) (lf 14026940557)) (node (lf 7449600047) (lf 8634040113371674230868) (lf 7449600047) (lf 7449600047)) (node (lf 119311441748167) (lf 8781559988681230073878) (lf 119311441748167) (lf 119311441748167)) (lf 3391797)) (node (node (lf 2214797335) (lf 1026913082071089192) (lf 2214797335) (lf 2214797335)) (node (lf 4094124085) (lf 8191029983444245594120) (lf 4094124085) (lf 4094124085)) (node (lf 1859683) (lf 1044928583178731558) (lf 1859683) (lf 1859683)) (lf 3359079)) (node (node (lf 6375596059) (lf 128654940913716) (lf 6375596059) (lf 6375596059)) (node (lf 127008023044291) (lf 1071975467697684488) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407411962027) (lf 1044957171152568368) (lf 131407411962027) (lf 131407411962027)) (lf 837768490630152203))) (node (node (node (lf 1155085) (lf 954846691940007960) (lf 1155085) (lf 1155085)) (node (lf 11879653513) (lf 15301804132) (lf 11879653513) (lf 11879653513)) (node (lf 53331750412361) (lf 7453277320681902964756) (lf 53331750412361) (lf 53331750412361)) (lf 3244301)) (node (node (lf 12013707411) (lf 8486276985408123666472) (lf 12013707411) (lf 12013707411)) (node (lf 3288670225) (lf 117655798022230) (lf 3288670225) (lf 3288670225)) (node (lf 9076798002144061571222) (lf 7674593216869081333786) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3350935)) (node (node (lf 720660063086346376) (lf 119858310889516) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12752126112) (lf 7674566185375712411656) (lf 12752126112) (lf 12752126112)) (node (lf 195720855199812) (lf 8191264187117543702566) (lf 195720855199812) (lf 195720855199812)) (lf 3252619)) (node (node (lf 53328528793629) (lf 8633995059783214399540) (lf 53328528793629) (lf 53328528793629)) (node (lf 58829979623499) (lf 1044916486805815308) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449960527) (lf 1044949475510583358) (lf 7449960527) (lf 7449960527)) (lf 15704580202)))) (node (node (node (node (lf 286731) (lf 702645109585575960) (lf 286731) (lf 286731)) (node (lf 1859747) (lf 12482838586) (lf 1859747) (lf 1859747)) (node (lf 1679437) (lf 7453232280287582666764) (lf 1679437) (lf 1679437)) (node (lf 13651122103079349665842) (lf 8781560015069509140550) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 647199) (lf 756690507358601244) (lf 647199) (lf 647199)) (node (lf 837765199746654370) (lf 1026937269984591944) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14295916739) (lf 7453205264187376533526) (lf 14295916739) (lf 14295916739)) (lf 3277083)) (node (node (lf 117108525670547) (lf 918826688061177896) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094074901) (lf 127557308424272) (lf 4094074901) (lf 4094074901)) (node (lf 122060489179290) (lf 1071984264998666266) (lf 122060489179290) (lf 122060489179290)) (lf 3490125)) (node (node (lf 837756402579759250) (lf 918828890037256236) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 55530505183301) (lf 7231979435594699227144) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143526599) (lf 972888581595545642) (lf 131407143526599) (lf 131407143526599)) (lf 3473791))) (node (node (node (lf 1409392645) (lf 8043555118842196099096) (lf 1409392645) (lf 1409392645)) (node (lf 98967590600866) (lf 983112) (lf 98967590600866) (lf 98967590600866)) (node (lf 112713499443340) (lf 972888579582279692) (lf 112713499443340) (lf 112713499443340)) (node (lf 974951) (lf 999917878491463760) (lf 974951) (lf 974951))) (node (node (lf 2214731789) (lf 112160655638556) (lf 2214731789) (lf 2214731789)) (node (lf 11879686285) (lf 8486457149184428113996) (lf 11879686285) (lf 11879686285)) (node (lf 118761551708308) (lf 7453367393773962166294) (lf 118761551708308) (lf 118761551708308)) (lf 3162411)) (node (node (lf 10256777031044682629126) (lf 954855488033030184) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 32439015923739) (lf 7453151213295266594824) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610177982670) (lf 1044943975939096608) (lf 122610177982670) (lf 122610177982670)) (lf 3342687)) (node (node (lf 88521223348365) (lf 1026915281094344748) (lf 88521223348365) (lf 88521223348365)) (node (lf 56629748359235) (lf 1044943974328483848) (lf 56629748359235) (lf 56629748359235)) (node (lf 128108541542568) (lf 7674737344151785357360) (lf 128108541542568) (lf 128108541542568)) (lf 1026913080728420359))) (node (node (node (lf 79791760605864921497911300) (lf 918817891968155672) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1035923583015338118) (lf 125358687682646) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040730831) (lf 7453178241490100633620) (lf 16040730831) (lf 16040730831)) (lf 3293443)) (node (node (lf 11879587985) (lf 8412670146501176623132) (lf 11879587985) (lf 11879587985)) (node (lf 16040468655) (lf 1053958868151566420) (lf 16040468655) (lf 16040468655)) (node (lf 122610110881943) (lf 8781587010278994346006) (lf 122610110881943) (lf 122610110881943)) (lf 3211577)) (node (node (lf 1677893641) (lf 7527082324569524437036) (lf 1677893641) (lf 1677893641)) (node (lf 4094074909) (lf 6272586614173472079880) (lf 4094074909) (lf 4094074909)) (node (lf 15504023779) (lf 1044931881713664038) (lf 15504023779) (lf 15504023779)) (lf 3441003)) (node (node (lf 10805829787) (lf 8486340042399976734772) (lf 10805829787) (lf 10805829787)) (node (lf 1035945575395639430) (lf 5682263784414951669772) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 130857656139946) (lf 7674728344649111994430) (lf 130857656139946) (lf 130857656139946)) (lf 12483354682))) (node (node (node (lf 81000834017446539126980612) (lf 963853891194765336) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1044931881915957384) (lf 963872580610621498) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 5436448841) (lf 7674728321559367811092) (lf 5436448841) (lf 5436448841)) (lf 3211535)) (node (node (lf 14161207443) (lf 810740296735686696) (lf 14161207443) (lf 14161207443)) (node (lf 11879686313) (lf 119854821277786) (lf 11879686313) (lf 11879686313)) (node (lf 119311441764505) (lf 7453277323980437848090) (lf 119311441764505) (lf 119311441764505)) (lf 3211591)) (node (node (lf 972865490711117960) (lf 11543707692) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 5033746499) (lf 7231871349203642138632) (lf 5033746499) (lf 5033746499)) (node (lf 127558718603460) (lf 8191291208715307974694) (lf 127558718603460) (lf 127558718603460)) (lf 3449251)) (node (node (lf 10625473221738958618640) (lf 8634031088580233429044) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 99740291233317385788735498) (lf 7674521151578461880332) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407344877742) (lf 972886384317087812) (lf 131407344877742) (lf 131407344877742)) (lf 983051)))) (node (node (node (node (lf 548899) (lf 7527028270378879615000) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 12483035194) (lf 12013887651) (lf 12013887651)) (node (lf 44535388872717) (lf 7453250294686092181516) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859795) (lf 999917877820375110) (lf 1859795) (lf 1859795))) (node (node (lf 1302673) (lf 7822194192156302082076) (lf 1302673) (lf 1302673)) (node (lf 1053944579064422562) (lf 117654187327560) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14430134419) (lf 1044923084546768918) (lf 14430134419) (lf 14430134419)) (lf 3522845)) (node (node (lf 117110136316053) (lf 92365419773992) (lf 117110136316053) (lf 117110136316053)) (node (lf 3557105689) (lf 5903588682303826657288) (lf 3557105689) (lf 3557105689)) (node (lf 53332690034775) (lf 1044926383752790048) (lf 53332690034775) (lf 53332690034775)) (lf 3424597)) (node (node (lf 981886983952621714) (lf 8634031084182186917932) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 46734412128261) (lf 972881982243979272) (lf 46734412128261) (lf 46734412128261)) (node (lf 135805726941351) (lf 1044949474168406058) (lf 135805726941351) (lf 135805726941351)) (lf 10200743943))) (node (node (node (lf 188423) (lf 8633886957998994522136) (lf 188423) (lf 188423)) (node (lf 125356406571176) (lf 125358016593996) (lf 125356406571176) (lf 125356406571176)) (node (lf 5436465223) (lf 1044949472155140108) (lf 5436465223) (lf 5436465223)) (node (lf 206716307161204) (lf 8781650092559614853200) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 3288473609) (lf 128653330300956) (lf 3288473609) (lf 3288473609)) (node (lf 3288719399) (lf 981896875395989580) (lf 3288719399) (lf 3288719399)) (node (lf 1761367) (lf 7453376400973216923670) (lf 1761367) (lf 1761367)) (lf 3309867)) (node (node (lf 7895918115861830975622) (lf 8412697174696010661928) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015911276699) (lf 5903633718300100444168) (lf 105015911276699) (lf 105015911276699)) (node (lf 122609909481630) (lf 8781559994178788212768) (lf 122609909481630) (lf 122609909481630)) (lf 3473761)) (node (node (lf 87971467526284) (lf 12080185396) (lf 87971467526284) (lf 87971467526284)) (node (lf 56630687948871) (lf 1044946173351772168) (lf 56630687948871) (lf 56630687948871)) (node (lf 61030076801099) (lf 972888581998198832) (lf 61030076801099) (lf 61030076801099)) (lf 918828887084204043))) (node (node (node (lf 756688309946753158) (lf 1026904284635660312) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 2751782921) (lf 126458467762266) (lf 2751782921) (lf 2751782921)) (node (lf 14966972615) (lf 7231844334202947633172) (lf 14966972615) (lf 14966972615)) (lf 3178761)) (node (node (lf 1204243) (lf 963856090218020892) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 8634112170965712289876) (lf 12819226791) (lf 12819226791)) (node (lf 122609976631495) (lf 6125039693076896153626) (lf 122609976631495) (lf 122609976631495)) (lf 3359035)) (node (node (lf 119307280507029) (lf 810742497369554988) (lf 119307280507029) (lf 119307280507029)) (node (lf 1432179320012783646) (lf 972862191034384392) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 15772475619) (lf 7674728331454972461094) (lf 15772475619) (lf 15772475619)) (lf 3408241)) (node (node (lf 10671579287) (lf 98962489540660) (lf 10671579287) (lf 10671579287)) (node (lf 40136939708425) (lf 6493920523659648335884) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 1044943977952362558) (lf 1957999) (lf 1957999)) (lf 14228185172))) (node (node (node (lf 112711552966797) (lf 83570937561112) (lf 112711552966797) (lf 112711552966797)) (node (lf 90068884478223274941366282) (lf 8412634134196832010298) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553310987325458780586000) (lf 7674755343157132083220) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3326223)) (node (node (lf 1220629) (lf 11274879016) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 125352379449440) (lf 1466419) (lf 1466419)) (node (lf 14564376728) (lf 972885281986871322) (lf 14564376728) (lf 14564376728)) (lf 3342663)) (node (node (lf 50031738740763) (lf 8486340038001930223660) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624713411) (lf 972868788104249352) (lf 13624713411) (lf 13624713411)) (node (lf 65427854647335) (lf 1044957170481479718) (lf 65427854647335) (lf 65427854647335)) (lf 3219847)) (node (node (lf 10805829789) (lf 8634040095779488186420) (lf 10805829789) (lf 10805829789)) (node (lf 120410282221763) (lf 7231817308207136849932) (lf 120410282221763) (lf 120410282221763)) (node (lf 1076488969238724782) (lf 1044946177378304068) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 117656804573256)))) (node (node (node (node (lf 1597575) (lf 756688306724732952) (lf 1597575) (lf 1597575)) (node (lf 15369314467) (lf 13690830920) (lf 15369314467) (lf 15369314467)) (node (lf 1495239061920055308) (lf 972874285930905612) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 991349) (lf 1071984267951456326) (lf 991349) (lf 991349))) (node (node (lf 1433735) (lf 8633850931400998748188) (lf 1433735) (lf 1433735)) (node (lf 33538124898317) (lf 1053962166686400584) (lf 33538124898317) (lf 33538124898317)) (node (lf 1744981) (lf 972868789043773462) (lf 1744981) (lf 1744981)) (lf 3277089)) (node (node (lf 954862087250813074) (lf 7822338313941447966760) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 171527303921688) (lf 7674476113383164837896) (lf 171527303921688) (lf 171527303921688)) (node (lf 53332690001951) (lf 7453340377673756033056) (lf 53332690001951) (lf 53332690001951)) (lf 3424599)) (node (node (lf 15944730714125) (lf 8634040091381441675308) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377182403) (lf 7674728314962298044424) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870068535266394278) (lf 8781650071668893925418) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 810733698323546123))) (node (node (node (lf 1237127) (lf 119856968712216) (lf 1237127) (lf 1237127)) (node (lf 10847144907794660253702) (lf 119860995244116) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 6375989323) (lf 5903633724897170210836) (lf 6375989323) (lf 6375989323)) (node (lf 210014640652382) (lf 130857454731374) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 5436219409) (lf 8412553052910864777244) (lf 5436219409) (lf 5436219409)) (node (lf 4228243499) (lf 8634103159368411021388) (lf 4228243499) (lf 4228243499)) (node (lf 65426780905495) (lf 8781541974282720559126) (lf 65426780905495) (lf 65426780905495)) (lf 3178801)) (node (node (lf 1253401) (lf 1026913080728879144) (lf 1253401) (lf 1253401)) (node (lf 104466155454618) (lf 7305586267904576503816) (lf 104466155454618) (lf 104466155454618)) (node (lf 193520556818464) (lf 999917875270238240) (lf 193520556818464) (lf 193520556818464)) (lf 3391845)) (node (node (lf 4228128799) (lf 119858847760436) (lf 4228128799) (lf 4228128799)) (node (lf 98531217821735768226848774) (lf 1044949471886704648) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1630363545429098538) (lf 972891880533131312) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1026915279751708683))) (node (node (node (lf 106507) (lf 918817893310365720) (lf 106507) (lf 106507)) (node (lf 15637749927) (lf 15704342624) (lf 15637749927) (lf 15637749927)) (node (lf 1712209) (lf 972865490374623252) (lf 1712209) (lf 1712209)) (lf 3293449)) (node (node (lf 5570224147) (lf 1053928082765594652) (lf 5570224147) (lf 5570224147)) (node (lf 1450033) (lf 8412697199984778100822) (lf 1450033) (lf 1450033)) (node (lf 135804653068439) (lf 7674566195271317061658) (lf 135804653068439) (lf 135804653068439)) (lf 3211583)) (node (node (lf 88520954912905) (lf 11543314476) (lf 88520954912905) (lf 88520954912905)) (node (lf 12819243169) (lf 7010483398720960593928) (lf 12819243169) (lf 12819243169)) (node (lf 15772442787) (lf 972886382303821862) (lf 15772442787) (lf 15772442787)) (lf 3506545)) (node (node (lf 14966579351) (lf 7822338320538517733428) (lf 14966579351) (lf 14966579351)) (node (lf 1477224663142154248) (lf 7453151215494289850380) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 909415) (lf 8191264200311683235902) (lf 909415) (lf 909415)) (lf 15301640199))) (node (node (node (lf 918828892453732493) (lf 6346436651858344083484) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 129204361732267) (lf 102262635233338) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027440272) (lf 972891878654083092) (lf 14027440272) (lf 14027440272)) (lf 3162391)) (node (node (lf 46732801187861) (lf 119858042454056) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550840499) (lf 1053967665184194660) (lf 12550840499) (lf 12550840499)) (node (lf 1558297154224275530) (lf 972888580521803802) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3490121)) (node (node (lf 85232590957989897410068490) (lf 954857684640268332) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161600707) (lf 972870987127537672) (lf 14161600707) (lf 14161600707)) (node (lf 128108608643271) (lf 7453340383171314171946) (lf 128108608643271) (lf 128108608643271)) (lf 3441021)) (node (node (lf 10805813393) (lf 8634058110177997701172) (lf 10805813393) (lf 10805813393)) (node (lf 129206509461699) (lf 972862191302819852) (lf 129206509461699) (lf 129206509461699)) (node (lf 202317522141232) (lf 999917877686157380) (lf 202317522141232) (lf 202317522141232)) (lf 117656804851798))))))
set_option maxRecDepth 524288 in
private def p34404 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c063bb87009ffb0b240544f5584ae00d4049866d0eea195c02780071fc51bc60498f55025519c6049866d0ce21dd43b386570de2013400483b89ff7010416580a89ff3071403080dd1efd3fde13d801302f13fd62db87609fdb3fb42064ff3805201ba7f7c435006a0dbc7f74ff1806a3fbe1ec83ba9fd73fac0494fed803e02a278ecf1d01253fae3388f83009d19de33b80929fd300d40a2812a9fcf16e41f747119f061c427dcc1451f713f9633680929fc73c5411e4fe182923caa3b1c77d0ec6183a7efc32d06ad3f767c186c29fb70dd41e54fd9828a02d412a82b71e5700d47b0872d0d5608ec00980071e553d8601a865f0d0e3d827a7cf4f047d1b8e3a986e29faf14ec7eac0931e633cc40f94fd381ba3f460e18063065a05e47de8fcf9eae1a327e6c72d0d6d3f2e01f81df099e04da7e2c1c500c23f127e4c2331f8f082c15846f78dce1bda7e2c35702f21b9439686909f87082c1174fc18cde024a7c2cf8503dd3efe7c186669f7b03740944fbb8912145c280475b80821d6a36cc77d0db13ee601a80b5037a07bc0948fb79eae1a727dac7530d693ece01e80cb00b53ec613b8faf80d61adc396866a9f5b18a428d8f009f57031415780789f5307f40d84fa78596091a7d2c6390ed61df43bd4fa389da056c271475b85961d6a240c4810a7d3e8615781b68e4b1df43924f9f9eae1aca3b6c76f0ed919d633a80928e2b1df438a4eb38d5e3acc1744f9d8c6214743214f9b83b20d727ccc03d1ec93e5e0618f4c8f0f1e243c38ef69f2b056402e4f93889e02a27c8c45b0a693e3e06080789f1b025c03c4f8b8eea1aba7c4c2070aea09027c3c7670d4d3e1634e8f838ece196a7bdc03904aa3dea7c0c14503dd3dfe01b80931eaa04ba36bc7890dad3df6052835c9ef700ac0254e5d8eee19923b0c60f0c7239743b04f798c863dde31c8e5d0f0d3dd6727873c9ee71594791c60f1e461cf27b8c0630072081c7b382770d4a3d4e3bb86b09e9f3d4c35346a380723d9a329c38f1d3d194637b80930ca619da324c6a30d56192432886570dea3d3a7b7c67101253d3e7a7804e9edb1d9c3784f6b8d463d9a7b4c6ab0e5a1bd27b3c20704793d9609f80589ec70dbc25e83c09ec3012c00281289ebf01ac17486651ebb1ddc3604f5b889202a27accf5501253d467a880929eaf1d9c3414f558d063d4e3b386709ea319cc75381288d8b19443624f4f80120eea7a6c1af00f13d2e3ba867e9e1f012c0498f0f0cad3d263a9868e9e4f3c9c3514f47838604a27a2c03d00b13d0e3ba86a29e8300f402b4f3f8eee1a2a376c7750dd93cf6049868b0eee19ba79dc063056a3ce605d8f349e3b3c7433a4f378072094c11d81ef0d461dd434c4f3583de3cce0498f319e1e1a62797c0e302693cb634287530d513cae094804b1e5319fc793c7750cad3c960f781010d3619ee3bb867a9e471e243b04f2181763c4278fc15900b13c7611d8f1b8ca21aaa78cc78b0e9b1df43a64f17817a07ba78ac6ab0126194433a4f13840e08ea788c2e901261afc787c7750cd93c3604b8f0b81320d72784c04105ae1d6e104824680bb00f402e46558caa1d6a783c6290c82394672886369e0b00941174f0388be10a2780c4731d953bfe10982150c393bf60f5853e9df701cc2184ef98c5618da77bc6290c853ba60fd81b68d8f1df436345418c721504774877a9deb176c7194ef39d36009a778c1131ddf0bfc18a4eed8a7a3bae38a8ee98efa1cca773c1fb1dcb04540d84ee3891613bc08a84ae9dc30bfc76fc1170629386e1d98e1a8e2f1dbc38b4edd8e261c8e3c487229db70cfc1a0830505211b263b786c89db3086416a82909daf07fc03981b29dab0b4c1474ed385a20a42768c3a108513b3e1fd84289d9b18fc2fd87870f121d52765c6371d9314f4240c76d0ede1cd223cc47901361202763c623090a1282762c02307453b0e106820b06853b0619f83431d7f082c75ec2d30521135e26e84d701e93aee01e80cb04ce015a75cc03d04d60172275c37d09d53ade228837d08193ad62bf861c9d671dd435f4eb188ae077c26e85308dbb1dd436e4eaf813602941014ead80860f3431983ca9d5700f4064815f00b13aa63798ea78ea61a12752c3cd1d4715fc2c4861c9d4302840134e9f8c42159c74ec6390e821dbc3bf4e9b841a083c30e4e99808611441e54e9788a610320b2c03d01a2059274ac45b01513a4e308861709cd3a462268e8f83aa14c2746c51b0a813a2e06481d102b2080a744c0c9007a05960b280589d0f058427c4e8581c60472741c44d08fd3a0601e80cb04ce016a73fc03d04d6016a73ec1090442009a73dc2cf0be913ae228840489cb13ac30984e49cf3113423f80970a6939de0ea82029ceb139c27286331ce539a61bb8e689ce7112c299c04306ea0f32297c533014a14ba738c44b08fd39be01e80cd00b539b60ea844d0a6939ae01e80cd00b139a621084490809399e22583ca9ccb125424b8e63844a009a730c4ff1cbf18e43918e5d8f121de272dc211051d39661f385c09caf1dac39fc77d0e7d0a8e15186bb8c721aec3ae87809cab0f9c2824e5381d203cc0d84e518ed2393e3c487869c9b03cc0c84e4b8c2e184c2d1859d05b2091a724c48f0922009a723c21105a2093a722c517091213fa31bc61f0c6d390e23784731575) (ReplayFast.packedGroup 6 0x351412a80b70572030c357813f02a631947bd865b0ece1b0c7fbc2e9053207f403c46af9a8a074401f813501c63194015813b0186095401c81c500c20ae46c780b709a6133c6c38d910886024c788866d05321dd403e8657009e0f641eb8d8d084e3602326c64d06cd1a9e13d86b30ece1a9a344c68503dd193603182b91f6e015c34482070c9a04fc0a98f130ece1acc13d832d16a6313c3458f270d5d3c4e15c86a78d4e1abe01c90311e251a2e05b8f7a8c9b081c0e88063057200fc09a813b0042008c06b80ed01c61a2c5a98c4f016e095401586af0c9a09dc18a8299029e211c11a8f678aa2174a357c1cd1a02133c67f464d840e00e403186b30d621d9c3bb864d0cb61a9c3378019009e3d9c04983af0ae210cc1e68cf88d17030c35f819904051a26061806305723edc02b8b7319ca00d405b81c5065a1a2c09f815318c2096401580db0096195c3ba86890d5e05e40cc86e08d17074401f813501c6318412c802b01ae0cb40e280b7006a030c03182b91fbe06640bc868d0d161d9c3bb865b0cde013c049843308d211fc6b14fdf8186080a7edc03f03a2056409a4fb780ae149c1b34059807e01627d7c0b1053a067435b4f659eca06740cd8bde9ecb301c0cf8c5a8d6f018c196827b0d6e1cb433586bf000a01aa7a6c2b91e993d7635987670d4e00e415c8f129e9b02ec1744eb39d6609da35fc063038a0cb481f81788d0b018c34f869b0ea61ddc35a868b1fed1a0e7ae86b08cff3ebc13c4527807e0564064805880af149c02b8d511b4633cc6bf8ca9056e070c103867f1a3e02ec3418c23033a051c79b468399e619fc68f80bb040e03740e18061056e030412981471e6e1a3c10382b7007200f413b8f710d661ac42b887670eee1a0c337812b012612dc1db843307a2374233fc20701ba070c03082b7007219fc7ed8c228cff081c15b803904a63c4c35487530d4e1a143b381290d66050c13b8c6905323e5a02bc05719de35246bd816580c2071419682c3208d015e02b8f4d1fbe33ac6518c170162059468c819d028e07147de8fb703dd059601e80c91eca3ef433f86850eea1d4c35f86cd0d5205927efc20700c600e415c901b17f63f6e14e82771fbe1aca7a6c2b91a8a339464d8c0f00c6071419680dd053a09e435b872d0d2205e40ce819f1a263aac63040579fb6015c6758ca31e9a40440a38d18a0233a246c74f4d838a030415c803d1f7a19fc34287750ea61a6435f86cd0d52059468c80bb03de066403c829920220ba20b2c0390572094c18f823b0616081435580bf1b1a05946c746ab85d20a646c9826b045d015e15c901b1916072402b86ab208602ec66e4057840e018c01c80c1007a04fc02b82511e261a9c3b386b304ee0a640a381431e9a3372821c1c9040e00e415c86ab19ba40dc7efc7670d4e3f7a81bc06301821a7435981ef04ee1a3e0cc868e8d57081c03180390182094c78986ab0d4e1cb43b386870d6604a413b80d905323d367a68c4ea037081c03182b9065a09ec35987670d4e00e415c8fdf84a63c4a7dec1c500723ef27edcce51fb602fc05d8d631a2605946b24fdb993603746a2832d05723f6c09f8fdf03323f127efc03d0182015c12882b900f21b8414c8eb29fb7326c01b81c51a8a0cb406082b91fbe06643708fdb0d653f7e64d8fd181ba00dc7e84fdb8ece1a0c7de45278a4e40dc6794f6b816e014c7b582770d621ddc337869b012607c4219846708fe376a7b5c0b7009600b46e68053053201f42138ddb1e620f646ef8dd11bba010c22b84cb1fb50f4e01c8fdb07a6195c2b887751ed53f6e025802d1fb63732798d01b0a763cc27b0c01b00460f32293cf61208635246a28b7319ca149c64d46e180c609e4347c29900f1149e06e81c5016e0cb403182b90d1e05fc0bc81990a4e359c37081451a26030c82446e1838a00d415c8fbd0d061d9c3708fdea09304fc73b45278a4a149c7bf468f806a018c346868f0ece1d4c34186b51f7a09e40a281410532344c7cb8c60a0873d84161803920862d4c6778ceb191602dc12a8063040e07247ec8f131e56337435381410ece313c3598f97053209da821c2c300c20714821832d208f081c13d86b10eee1b7c7ef5043a08635ea822c04307a5410e16181c519462dec81cc255207141067ab86e0a07f3ed413d503d8a6a14dc81dc4930a213ed67da868ea05f034423e4f61a05e40dc0e2903b1a9235145b98c9b0572096405b81491fbe3d84372c72d0dc940ee0e282c3206240ec5c38ca5183605240568f2aa0770b0c0e2903319462dec81cc0b71fc140ce1618039038a3f7c8198f12a063094c81850379aa2368c5c98ca9056e02dc12a8149206b070c79550338d4e1d9c370503184ae2e1a817cce519e62d4c6778c8b0586095405b8149205b072479547058dce1c12815c413119540a633190278eea1a22812c1db2029016e01e805aa0470394013502183a202a280fc2090461090601c8240a03b03247a2501b817e10e404946738ce6024a7e9c0391fa540660699017889602a280ac0d320271134054501184a2016a807c26d00b53c7e01f8f1ea01b055402b500b806a024c01a866d0eea195c0258251048d40260318f7ea00f1bb432b4651806a01943288feea00b3edc0f94fe786de3f9a7a7cf4f0125400e15e8f12a003034c7fe4fff8dde)) (q (ReplayFast.packedGroup 6 0x3fcc75950519d3a158a827ce471e5a368a826c2db015140be1038ff780c63aca7f4cfd91a263fdc8178fe8a09715b41d350499e96368a817c2511ad240bc09f8eb8a05f02ec0dd82b52032303c0ce81ef0d3639747a9829d00d6001c13b50198182016a334c66920071a7c0f74ff98e46146427f4ff79fb2344c05d8ff716e63fe401a80bb03760ad40318151201e318480c8299205e00b46aa9003033201e40638d631ab6014c823c6570cba1ba434f846b03e5400e0a8803501763cec0f784330d3a400c7c18052a007356c801502f806a02ec15a806300963a6432b865d03321ba434f807903e6031c2358d62a0330ad403182e91d661b0c00390119f06012a807c1bb033600ac74c4d65884e01f26adc3d91aca35a46ad900d895615b4805c375074d400e6b180c720213fde7ec8d1301763fdc7fccc0f033a0a7415a80631e8e001c7594ff7812604fc7fb81631ac93fde68980bb03760ad4630819b03de1a8436282e91fe70a640d88f8e9fe3053c0254fe984b22dca7f3c37b06f218727f2c0c31fed3f8e0258f291b453f661b180569f6f03240af8f409f63067c7af4faf8efe3e9e39c853c9f1b1c3c3bf4f899f0e391a7c2c1451b453dee14c822e9ee31a2c6328f6b835e3f7a7b1c15719fd3d3e7a7827a8d570c2c3554f5f81b61afa7a7c6b50dc60d5a7a6c04120153cc605f8f309e6f02ec79b4eb3856a3aca35bc2bf0d6d3d1e02f8f5e9e2700e47f14ea580723d3a3c4c0431d49194621e86508c9300ec32446bf857e1afa3c2c0651fcd1e0e1618ff88f0300ec7c4477d887e3d8a3bdc043201d1dde02190188eeb06f47f4476f837a3f623b3c4371fe11d7602f8ff28ea70af47b8404f806a013a025c0350095014601a8050809b00d40264053806a014a0bcc06102f108ee01c823a80df017c037427780c609da0bdc06102f505fe030817e877b00ec1de43bb80760eea035c05f00d50fae03283ea877300ec1dc43c180760f021dfc03b077d05f6030817c847b00e411e423f807208fa097c037025d04ae01b812a825b00dc0964129806e04a21f4c06507d10fb603283ec80db017c036475188e21062188c6250621129e31184a6894b188c25244a38c46128a13dc06304f50fbe03283ee8943188c250427980c609e22b3c6210acd158e31085628acb18842b2474b807e403238fc76f0e3d1bee3b786fa8e831dbc3a0473b8efa1dea384c77d0e111ae63be86b88da31d9c368467d8ece19f2374c7751fc9191e3ba86468d971ba436546bd8dd21af234bc6e90d2d1ce639d87388e571cec39547218e761c8238dc73b0e351c3e39d870e8dff1cec37f46958e761a523a4c75d0ea11d1e3ae87488e1b1d7438646fd8eba1bf23a1c75d0e851cbe3c4874a8e5b1e243a346e78dce1cba36ac72d0da91b4e3a986d28d3f1d4c34f464b8eee192a31cc7850c711dfe3c186388ef71dec31c47798ef218e23b2c7810c71193e3bf86388c1f1d9430740198c9e0062325c64b0031191e32380189d3302d401a8f129ccf0cb40e282bf06ad391e01c90029b47037401b8f468cb706ec32d46b180823e9a357c0431ccd1a9e0668e708cdf034474142478082091a127c041049d092e020824a84930104124424d808209321e6c043079904d601f8134827700fc09d413d807e04f209cc03f027104de01f8136879f010c1e743d180860f421e5c043079519b61be8e988c9b033473f44658082391a1d7c1af02be3f7a049c0c11e89016616d8f9280af015c2328d511b4633cc6bf82b700c2081c1d78d1f01760164611829d04a63aca02ccda3075e347c67981bb1afe018402c8b930d0631a404981571bb9024e07182550176081c15b8039007e04d409c809703be377c32682991f1a06640a880bb1ed6195c3ba866d0125193610382b7007209dc35887770cde024e04984430c991a0e0dd86ae80b3368c1d78d1f017633cc0dd8d7f040e018415b80c100b204fc0aa8c69033607bc34f87530d6a09dc33fc2990ccb06c403c405981820162326cddd09a637421d7cd7f040e33cc0308da3056e3cbc63483af184602c414e802f033e3ec21d7c3af02b637721d7cf2f18d233cc3268b931b4607446bf803f02760ebc0e38ddf099e37721d7c02b04aa02dc06d820700c20adc01c8ddd09a6133c6e883af1bbd19360618f1e88cb015c7db864d0d4e0ae4232866519ca2d4c5fd8ceb19ba095402f829d040e09dc3418f4c8ccb071433280390cfe2dec60b8d19016e0954014819d02a23c4a7aec553070d3c4e7c2804a8cff018415c832d040e09ec33f82551eb919fe15c8b651f5e2c72332c061057235145b98d13181e0cb405b819d00520a7433f44659e2633ac60b8b7b1e5e31940a7819f1a8a2dec05b8039038a018401582b91ef6195c32c87750eee19b4332809300da103c2198465205e36321d7c44301263f8c336866f0eea1ddc32b864b009e0ebc00c4f138572018c7898ce516a62fec10380b704aa40fe14e8eb29e27018c79782b9038a0cb481f820704f61acc3b38f12a0872cbc0cf8b1ca07f018c6078c61053a036c0cf82791f6a05e2797c1d1007e054c797464d9f6e1934353ccef1a9235ec030832d0586081c353465b80c2036c0cd81788c9b3edc02b864d19d62dec32d8366a03715740135011884e11f2357c0b70296066c7c28f7a8cb7) (ReplayFast.packedGroup 6 0x36346c884fb1d2117862f08d910886361c2698d8e8bc315c421984dd1b0e11147fb8d9482a700647f482b719d6094c0ac8b7b206a328c01f805703a6030c0a981c71b220cc46ca85f918f63632198c2db1d290c3622b85e082a70adc129903519460c340a98c651fca1a2a186c0c3056e094c81a8ca3007e074c030803906a63dc47b58fdf0cae19646328199204e1ba433d80db005605ec0bc84330202040c243834701520c3416d83311b2a1b6c2239072875f01ac080867d0ccd056600c83af182e3fa41298ceb056e40740ac815f1946319406e8da3033e00bc38886810d0e397433d8f1b00d6040411d829918f30c2c102822e98e3155c2d14c319b460ede796823e875f032402b8fe9003233ac15b83af03860eda1d7c1d3075e319406d80c900c200e43328f6f1eae04a46518f950e2309ac6c94665a0b63634234c64d1b250ede78f8ca280333fa41038019053a02c403182531d6500667f48057076e2fec1298469027e199400c815101262d4a332c13f03a6030c7b58c4f029e3d145a944699fd20edc1298bfb040e015c61881e5017611a40de81c1191634046388b5318f2199223bc71108ed31ee226903c98f3038c7b18fcb19fd199623481b904a6081c05d80631d660a6415b8c4f0d16195c7c5827b064e3c2c0f2866498e30304829846b82aa3d12234c0bb04a6081c0318eb3053231c45a9846b189e11a40638cfd18f2340c025805319fe00b41ec8cf5201a33e2235c0bb056e00e4015868b1d32195c32e81990dd21a7c03c81f3018e11ac67e4c7184a6081c05d80631d660a6415b8f8f03323cda618c3b71fb2337233fc44d0a6d178626e83d0876f3fa402b90690cfe0edc09f8147029a2fb482c8bde876f094c82f81dd076e2c743418bdf2086055c61743b784a6417c0ee81bb03ca17841db8f648bc3094c05d82b700723cec0f784330d3a3e1c35185710bc23fdc618467fa0d23fa402b867f198e054412a81bb0176081c0318c7118f63acc14c8469012e026c0638df918f23cc40258053005a0f6465b80e31986055c09b8fcb09a6382a661cdf51c5238241ba9084996f32bc65b8cc5201a330a6fcccc101c6388463ec157026911a612a80bb056e00e403c807d03323cec0f78e9908661a740168f831f0e014c35183b10ae211a42f08c7d084e3fdc6fc4c7d9be614cc7034c7b84aa413a63cc0bb00c60adc01c904698e309540dd80bb040e018c15b8039209e1a0c7598c43053200fc63e80c718ee31e47988c7b208e31c2798c063056e00e47984c7d80f201f40cc8f3b1d3231f4016842718d9331e663813f028e05345a09059165d331e12981bb209e2d040ee8cc703362cbc8218157176540be8308e46998f094c05d82b700723cec0f784330d3a3e1c35185710bc23fdc5dc467f81823e648348fe900ae422433f908b04a603040dd80bb040e0adc01c8f45205e055414c8f8f1e76044c81b84331f0e1a8c2b885e1198e0b6c83785f0a1173fa4129904f1fd142268348fe903323e3c14c8253205d19fe0608fe904a619fa843c41700d93fa66728fe91a89421626e83caa107112c23d5081818611fa839c72b09fd416e83984370086361a638c0ab0136014c82d83d918e241fe1ba84cb079541f61ba83a2a0f700941d250798dd219dc32b86f720f1006600c8cdca0f3013c00483b8a0ef12f4097507581520b6c6de5073887241cc0f08d90a0e710cc21d80a905b636527fbc2db0be919fe8348fe9040e079433f8ff6a05f02ec8174ff781763fda838cec3045d413625b853098fb10cc63b8439087631ec63e81e12099400e80186b4a0df174c2a8855f046941a67f48253003140fe1ba90449a670a6403e40199fd2081c15a8057003202dc699903f180e0a7401482770d663e0c82e804aa07f34cc00c8fe920d2081c81f906f02923cbc5f6506f840e40fc797905ea0d33fa41038019207e34cc8379068a07f02dc15a8063207d41be0a78bdea0d33fa405b8207056a018c759829d17be1a2c32b8f43047534ce00c80571fb234cc82ec14f18b604fc0a4905c9a673f647f480571a6641a2836c32706b934ce8278c8f01c641ac0ab8d32a0d7077409a4fb582f23ed413d50699fb200647f48207056a015c62d868b0cae3e2c13b827b05320c9c8278c8f03ba3c2c33250679d3608d2831c4590a653f9632f86c51fc9416e05b868b009600b463640199fd2081c031801920b6418c603829d01623aca831c13f20c602ac0588f451639418e103806320ca418c58e5065827e4072831c29d1d65416e00c813f1fb2024c5b250579f121aca335c36b0775006600c80bf1fb22d943358d309f9b0b943a9466b8c9a34d21dbc155208500667f48207056a015c82b8019180e2d9414e82771f9a19ac1db905b209e4176647905983ba410e0718134876f301c7b2905918b500661038039056a018c82e8b1d053a1d4c13b85710d663f347ab866b20863cbc5a081c301ba04ac33a84b7076e10cc5d3904506d20dd400c80311739410e58e904320b22cba82eceab20b9418635486d3063d41760648f4502b2417c14e905ca0bf413c5f6505d840e0ad413b8fcd0cd6413c6218bed005e067c0355059805e01aa82bcfe920ae41645b280c11e8a416e0aa9054a0b3081c0318f9705323aca82bcfe91fb22d941039052a0ab413c647505380c6))) (q (q (ReplayFast.packedGroup 6 0x3f4c13d80d70d663e1c7ed846082bf0af4103819f0d1205946348fb702be09448278ca903a2410a230cc430cca3eda139c057057a081c031803900321184139830d0cf22e4c5b2832d1fa61a1413d8b4103e21ad47a9803f1e923f040be843309f614645da81df1d6202a45d382cf088a2ee233cc67918461a84603467980ae1b7c235830d0cf2347c15e820720063fcc13b46df8cf21b7c6544679857a081c19686bf1fa609ec06d86b31f0e1d2c33c86a118b51d2e3508c8e84e7015c15e820704e61a260a98b9284e7118402b820704e6308c35f8fd301ae3f6c5f642738032118402b8273035e1a24371c6df19523e541368de08dbf05648274689857a081c19686bf1fa609ec06d86b318863e1c3328f948cf31d2c332c2511c8d196e01f902088c306641398056861b07140dd8d1e84e7006415e82071f56308c0a9c32d038a3d3a02bcd45003233940a98b7300ae303c18686791a2606ec33282cd015a00a401a80611d3207bc128869d0d361a7c7c18e5d1e7e0134035806d0532118433982730cb6318417a868901a6358a230c40f086611846b180d308f919e600c835f061919960ce835f1a250c360a98b7300ae303c0568d4519ca354415f832d0cca19e41868d128cf3054c5b98d451aa20afc02b8c0f015a19940148ce50dc2195c0268b0d04a2198c036806b053219e463086891ac6103c0e2803500c2006436f843306e70dcc33946df819e11ea344c3db1ab6355233cc6e10cf2036c7d88c79020119966728d4502a62dcc02b8c0f015a00a400c819d1a261a24025866519ca303c1288019033a344c0678d451aa20cb415f8e670dbe3d4c13c829905e919966a880351cce35440e2832d057e018436f86e31e7e3d4c339827b0cca004c27d817e8d13354432b86dd1ccd19961678d6b0876111c6b18e6d1acd015e00c836119ca351402b8d131aa2306c0a98b73016a1a8202bcc1b0cca094400c815316e635146728b87035e3184015868901b61b8435f8679040a015a60dc8f500312e1e7d580188ccb00640a98b7319ca35143558d13016a23d43328b0d8dc2195c0258005000e1afa370c32d057e409c7c586e1002609ea47ac1991f551b8619681c502f11aae1b280188d430afc196830c8d130d7c6a8468386163dea0a9c15304a23ecc00c466986b602a2333c5d30c32083c2a883150465183e334806a82a700646728d4502a6344c307866586c23542198c1e1066118ee2fa85f30aae174a307c2bf065a183c607819d015e0c32307c32d057e032c75d860f0c7631840aa8c9b01ba3f1231dc32d01b6196c35f868d040a001c33e826700ad183e19682bf03321b8435a83738dc6399a186c1bb0d11054e00c835f1a8a339400c8d51065a099c1a088f480af0404157830b045d006600c805702a62e1c0a88149029e346c6528f2f18cd054e09f866480af00646778d7b1a92015c0a98b872062413c652830d1a3607748078c671b6e038c63e437181c604f2186cd7b209e32941038061057a00e4586830d015602e40568db5183601646de86671b5a15d43a986a305321a947cb8f5318ce09ec06d802b065e192c337837306e236e4300863b0caa183a333c44b21010c36103806100720c3460d80290096195c32c8e5d0cf63cbc63380db033e191c081806d06d2127c207838b07463692186c1dd007e081c15e80390186199c2b886831b720cc41868dbd0aea36b2341c0c300c2071c3418433088e41d2341cfc10dd23d4c32b827700960a640158f9718cd199e15e87530d460a6478d8f970cbe319c015804a80b3077401f805882a700646a48d7b057a33bc0a98d1b0d0609446dd864d1b6a016c02e80990136199c21b86a11b59199e05e81bb00c200e47b78f571b46199c65246a1887636f42c285f7079a0e042e9468380321a0c6bd468b8ae20f32341cd4919de413c65286650ccf05746db466580ba09ac6dd4527826e008c1e541538192054c0acc25100b5054e00c8d7b1a9233bc82785271949006602b801902a605645bd81510292053c68c8ca31e5e3192234cfe7074d056609f90651a3205340a38c6520b2328a0a9cfe90032094c675805702a634640dd815916f611a460b85e18052067474c446980720adc0308253017606ec81a8ca30d0631942f084691b1917860718d8f02ae3f2c6c884391fad11a605d80c708d206640f78e990d4200b43628d8105d2109c6994469818e01e403d8299084e0ba46c086c3005a40420accd1919d606ec05d8253056e05640ce81ef0d3a1a8436886c51e6e0c7c10286aa82b30adc12981591b46328c0dd80bb00c200e460b80c108d20554632819b03de1a6433286e888d3024c60b4159837602ec3438f4b0d8a1a6417481ef053206640ce8f8f182d054e00c8153017e02dc6c6846916f5054e02b8fe90032094c67582b702b22dec81a8ca302a6305c2f081c71b22199c345471188b63fda36dc37507951a2e1298b7b0052012c32c867b1cba195c7a182b7206a328c11d820500261a2c63280e31f96363a345cb7b0052067c080806b06160a64117823504de15b4337906f1b0236341ed885a8bc3094c5bd82b7206a328c2f0866782b6363a2f0c039056e01841298b7b0052012c32b86e908663d0c81390351946074c11d823f002615c42f081370046038c8228c651b0e067c21b844302f6) (ReplayFast.packedGroup 6 0x17062ed85c098fb15442e64c7b8e6a31e63b6863698d30fec2854c678c5218da632c7150a3a3186399853c98b706242864c4f8a36140a621cb531853121c612c72718471c5c2514c1d8aaa154c0134c1b8e5e1de2607c45f0a79301e25184a101ee0e240db843103ca117c2a24bfb891a142a5dcc2850b9d1b5e3bc82f90dae0cca5dacfa50c6d2e9e142833c97271c343944b8785fe0cf25bdc20b05212dce032805f16cb11c420d4b53890e1412597c2d306723e6a586c0390dea3db478d8f6f001e08f2585c06508821ba2581c0b9015a02dc60e48f58776401c027474b83aa034480946e3806e12f43be8ea9025d1b8615c83568dbf155c2e646bf85721ade33a86e506ad1ace01683d707761aae803804c8d430b3c22785f08a5714ac347c4930a151a260eb80eb031d1a1604d80991fee155c2f9467981e20bfc0c7415981960562332c1c90251191e2b683a482a704d409e84cf02dd01be11b823106020c52036c0b30062105c0374057831e064c079850a8033006402b815300da2dec1b281511a3111ae17a80a708f90ec603080390586071478e415380ae054c35583b102a233721d8c6ab02a6015c323805708d6054c35581510762347a331c55f2035191e0a8905c8bc3178421c84431c0d178671184371c15163e01180e701d2411428cc58f0b2a18721d8c2570761054e2358057027e14640a98b5316ca191c2f0814720b22d02323cb65029a2cba1d8c2bd076114662358057003214645a9835f0bc30af410386888a33033c7cc446b80ae054c5b986ab02a2344a1e9c38106fe18720b2c6f7077101b609f8eba80af0064036805702a62dec05a83651a31054e7408018810710a403e405780da00640a980b500ae0d9466e405780da054c05680b5010e015c00c808302ca301a1d4c2571c8d05960b2835f1845059612b83b08107054c02b801904ae0d84041806d02a602d402b8207010e05941d48d1e82cb081c7cb829902c9020e036815300ae00641e98257059a02e405a82070106021c055803906be316c69880db005641540ee80590eee34dc69485750d461d4c35282990c960dac6b28d2288c73f9c1d143d380da054c05a8057040e021404380190d56347c62d832d01b623d47da43b588960f320a9c01902a63a045a94329889e17d20a9c01906c2054a0afc48b09590566136805a82a7057c02b820700da021c34480ab02a60564827846b1951054e103808702a5057e02b820700da021c00c815f1d020ca21d8c20707510ca65c98f5f165d057e0cc815f1f563d920afc32904a206640af83b11f563e5458e43b1840e3eac6118bed065a3ef47cf827a865306641d8832902be099c7d58f9520bd0ca610383a906510ec61038b9307530cb482b827a865331a40cd8d1e80db00641b0806c84e706ec2f04101890e13fa036c27300da33ac585805700320b7c6bf82c3038a095c81a8ca31b2609a41d482c304ae071458582df01b600ac02586570cb2409c7a18e5d047608140808c17033e0ca2080c2570056012c32c867b01b60abc7d5822f03320c2c08043a998ca0ea460b80290096195c32c90271e86397411d801307620ca6035817906520a8a1d8c19d1e5e34621d4c2c304ae0abc7d58f970332346474c81ef000e1a747c3823a861b11641e64273803201b47408b7a80db00641b0806c83e3115c822417584d20bd2070c03f03ba02a2036c0e100da006402b817504ae118c5fd417599e605d412b81bf19ba0ed432b804b00563eac0d78c4e82eb05d466e8257018a0af41038e470d4a1aa47a9869f04ee1a3c0f74175857a081c12b8e470d4a3c6c7a9865f04ee012c14c802b1f2e313a036c0e100ae0af40318039003201b406280cf01a60c340ba8c231a3e376c0148257209e403c0258ca918d2377432b80e302ae3f2c37484391bbd05d618682bd040e0cb413d8257076101b6070805704ae01b20b9c1df026901b60708057057a081c0318039003207c413981c5061a0f4c61180290096195c32c8f8b1cba19ec13d817302ea3cbc036864718d2103c1b48103093e0e2c6e683a90ada37821e9c1c5061a0abc7cb8c6900560f4a139c05701c20af41038273076209ec1968c2308c700a41e9c04b0cae0ed67a18e4687630af403180390d663d4c7c18f871f82012c02986a3086600b401483b10ae230942998c2884e7006402b80e104e607c415783b51a3e01e40cc82bd00c600e40f78e990d3a1a640168f831f0e1ba46e680530d4610cc1d885710a6637421dac03f057a081c031803903a23e5c63480db0056012c32b8f430dd2191c351843306d20ed40548dd1059e0f4c6f184dd088e377a139c8f5161907c615e820704e632a41968b0d04f606643598f83009600a40f84273857a40d20f8cfab17d9038600c836101c105f62a8856e81c3015c15e820700c600e400c80e10196031406780d316a62e4c5b28b1d061a2ec4196819d0d0a3ed413d86e103e200147a986631f82118c03640e181c22d4c73f8d0282cb415c13b40e180ae0af41038063007200641398165061a14647408b0317262d9419686bf0d6e1a1413d80e1053e07c435a8f531e923f043bc8ff902f9146603382bd040e06747b28b651a3e0cb413d86b31eae3ef464781551d75059615e820702be1a240b286e288c30b3c17a4165857a081c19686bf1f62)) (q (ReplayFast.packedGroup 6 0x443e5e290c9a1923862886c3950722243a035c02900d5442e81385fc8a0f03cc28351099e5a04b2883c2c30475441607181550239440e13482a90ada44061058230a1ff123428650fd83b6355287dc61d1fce43e62ad80269ca318a4728863ea1ef0dd435750f586860d72879c58506193b4e1088ed2a1e30b0c752406b815a01ac02550ef82a202d402550ed88a6142429a50eb8aba0fe42e645ef8412093a2f6c5ed014e17ba2bdc5491b02177c2bd50e98c22185c1318eff059609227e7cfcf02fd311e5998149188d428e2ba90a2a1cf0f545de50e5835601ea871c4870941438624184eca1bf377c2a250dd89f614c286dc1bd01761bc2307c0af0c1d2ffe0d0819b17fd37c601f804309ca028404e8d010a691a360e584bd025519f66f883db1c29040e017819f020502ce33e868c806700cc05950d98ade185c2594b6789f213dc5b1c48b09652d865b08b6707aa2d8a86bc043007a2ebc5d283d5177d43561ea8b42a1a737e42fd45798bbe15e2868c043007e185c30884ec8dff1bfc1ee50cf8c36185427650cd816e095415b86e90de2195c002804aa1970f5c70050c987b238c2863c2071e251a8e15e86a29a4b2ec420a8b1e9a4334841ec8d24a18b1dac38a84a68de71bcc7b68ea71ede003409550c38c2e184427446ff8dfe1dca860c7010d493cae2a485628b4b0b0c79545a18b4a18442d0504b80523c3a66dc01f20952fe65fc8cdb033e30125fcc1a103362fe285fc48b19b942f6314863e9ee30fec2e64b29858636e2593c07708612c5e0e18f70962b2c545948b13033a2c9a58acb15162e067c5a64b158342066c58a50bb88e61f7285cc017000e23d285bc0f703ca059a635c043216e0f641ed8c6aa16f010c01e8b2b965a0f545954b25807e00f459250b587b22f22859c0fd094d1ace1b586b2a163010c01f848b09d12c9661f90b1029a051c59250b1807e30fc01e8b3702862ca261fc151029e052461f50af84823cb409750ad831206c2855c03f007a42ac5a1814716cd42ae0a88149192142a602180410a9e168a853c0a1012a11fa852c65d0de60f641dc800900991b860df86e0a10f0adc78950298c9208f2059c0b3038e067c27e908720524262851c2c504794286256811ea13f007c0128e490961427675083cca13716347cd4f35837e3cd284cc0db033e05ea283c507032d425e77f8246a12b13f40bf5093838603740975091818606ac03c508f892a42361c2861ca1170254844c377004d420615e8240a0eb07240974fcd87e614aa173c03b0aea01942dc820705ce3f3478942e785c609dc7a982e71f811ca63a48728a0e720a4034880ca0d30e447055065871e158a82fc51b20be182430290618b7a3c6431f505f8a36365481b505d872233f2829c35120a5416e03e81b2a0af0fec21750558e1e1d1268ccd190add414e034904f8eca1c3420f504787ea10b269bc5db0a9634dc2de50378a3613fa7c6cf8d0ea140d62ec854d0b7940c603b82b0a04f1d043ac42a385be0a8a5f7c46f0bf52fae8138bef08222faa813c413082a32c2810c4711f5d406e6ef853ea02317442e985570be940367278640a00f1c6c2505003874a12ca7ffc73b19fd3fe607b8ff389463fa638d8fe58ee618da7efc6390d2e06927edc54b0ac93f661f384fe9faf121c2514fd38052012a2bec57d0c393f163b286550bf53dde7bb86409f7f0c7c7dec6d50cbd3ede28d85009f6b00a40268fbf0eb92ff60d0819b17f9308e611864e9f63344c2504bb58c3e2ed2605c19f18153e961688211049124ae165820904b6092248fc92b123e0e3c4884f9f8bca1cec3c58f58842f085c10c861c9f37082412f82489f2b10f41b783c11ffe0fba7bdc44106de15d41e04f738aea0efa7b8c0dd0de13dae6ad840c9ecb019421f86e89ec70b0c0e68f6e85570314155807c9ebf076419c818e9eb318bc3204f4f819e074c0544f37819e3cc60ea80a89e3f11641e84eb385920aa4754c20b051d353e7548b8d04ae353a758c0c91e813aa6129825916f13a563c3876889b7125426d83810c3937d601f8df49d23124c62d4e0b8a96158a704c41308222f6a703c5fd1bf319543b846ab8d560ee26fac04309c9378e06880c317c137862cc824e80d73efc0354ddf8e721dfa6eec2d30151376e06c80dd179d1bc601b86f082f3070c0bc8fcf0255374604d80990be537361788075056136f60eb80eb027936ee265845707a135162288d449b7306f47ac812c9b6f0ce476a4db58b7e36b61a98da584e20cf26cac72b0f221ca43a485db0b7a364e301863e9b23031403e4d8f80ee06da6c6c45b1cf5361e2398ecc9b0315242b2472d890a128a2bdc57b0e5a1cf26b3c4851acd35fe39f85649af715247b94d6b8e721e426b3cf9d0946359638b878c9ac7044c18a4d5b892614326aac0e5031d35462ed86409a9312342564d4586fa0f3269bc5631a671d043a74d299a26129a691c42308f1347e3b286550c01346e2128d1986ee0e8a689c71b0efd340e28d853e9a0312342574cff8ed6319a67ec7150e7e33e62b18609094133d624684b299e7319c677c76b19d7187c39d4cc38c5215441fd850b19861732672c48d19bb0e842594cc7891612c2661c5d7196f145431f4ca98eca1d242e14ca5891612ba651c18919370fec2884c8f8a2a3bda645c2850685) (q (ReplayFast.packedGroup 6 0xf7e1ef922d14d50f7e8f481a5834a0f7c52f83e315b647c457a441d959648dc56b43df834a297c1f18fff069a265c8ca89a485c3009c18290fa834b1834893923305c206941c492291d3e2bfa170d2330c1a449c914862507c62bf40d2838907423e3456241a58c1a449c246850d246648a40b8862507c606943bf86950e1e237c562841d13650696306848d224e143491981a515f9079e28e8efc834b123425980f7245205c4312877f0d2a1ce446f81a50346019c05781eb03ce10c422f853d0a4226cc22f805f0c4a193c37d8d1f05c60b8419186cd0dd200d401d83df0ff549066c087430ee23be291fc46d20a548ce3069127245b48a47ffc6251ffd18363068389245a48cc4d98aff242f0d3474f460da45a48ec90b84b30c1a2bd291ec1eb2035485e1f18af50906189491c9216a47748b457e5233a4660e841bb840aa4730d344d952378a3645da919cafd15ea48cc259860d81ee26cc1a686250ef21c8c32786c907c640dc3068310a46b130438f8726a467467475b83e30906184c30b861b091e1034053845516f639241048ec3067a169c0b883530a0a1cac3c89153160148c68ff922f9f5a2612916c62512da48ae1a68ffe90630c6c4185229869e489e1a6889e95bf146c56f52258d92488e3058310a4430d34450521f822a13da78ccf1915e548760628078a437149428d8ae6a43318cc27b52179cbe40da75ec3431d7a0cfa90ac4ef09c5484e18d884292070c64481521188da14f2907ce570c6d48363069034a4170d4c1a052098c320cf281ac6c90e820c4481a8562a40f0e24259441d86a210728c1c6330c391076034841d034a40d61c480f709653d668c18ef69e33179481a8f191eb13b267648c66a40b16f478c90bca3f340d478c91f8a00f0e4483490070e8947368e68636a4070d343bf520183fa06da8ffc34d19e547f61ca8fb0a3f703dc18851f98bca18bc31f51f7890e3ec28fac39519f947ce1a691d0a3e3188c8b891951cbd47be0b88340a3bb47743a251ed8a3a18fa8f5c62b138945be39c87210e3618c4242851d22dd47a60c4850d0c363b028f3c6231ffd3ec63118fb0a3cb0d4c19e51e38bca282a846c3832119463e8c78310a3c31aec15251df8622183425251dd8e36129a8edccfd19fd47660b88d5aa3af126c0c6850ca3ab147480d51d386fa114420351d18a96473e74e8564a39b1dac3928e44a397112423f51c9813610328e3c6330b4d471672484ad095e0ddc654c10f004d28265069193141131e630f8ca90c9e180c63c51c38632241a8e0c52509fd46fe31885251ef146f66b5853ca37727fc7d689daa37310342248430a36f07ac86f4c7b98f614fa8dac5db0a4a3942811c4ad095e0ddc8114adf8a3a2b7a8d9c74f0e82382a503c61f0c42281a8d8c0a5026946be0108023052e029c20651ad8e4a31828d5c023023d46a60108196a33b007c8ce51a7892a009a8d2d1871409468e0fa80a8a343180c31b519f830206ca8cec0a10819301e3b587730e2a1ce4603519b88fe03440d951998e361d128cbc38506ee15ba8bac9eb22ea27ba8cac48722e2462439351938bbe3c1a8c8c1d701d606428c7c60d09454636068847ea31711542f951898e2e0c3c2515187a0be28028c2d08f0819460e1a9918182e20cfa614cc2922e145fe23990dea2fb1d348bdc7570bf545e623985faa2ef18bc2ef863ea2eb417c4f6517385863f828b8c487206d45be25084c107aa14f28b6c027060e45ae24b861c9dbb40dc76e84a0a2d32a4c56c8e1b1591459e5778ae715f614942f28e3ca2cb2bf428d8af4a2c71c8c3985117a22e05b28b0c5db1ca1457e1c88ec6a2bb1c6c3b98c66a2b71c4c7279152a2b3176c78351578a961d8a4fbcf9d13ed455630f862313e1454e2ef8f589b7300dc6dc514595b62b5c8a28ac6a2a334cc2b2514f86360c64408514d88e618028a5c21105a20a5a8a4c0ff0fad386e2f28e1aa28f1cbc2e046d7868e1b5a8a2c5df22871474728514185aa17ca60dcc1b0b810b9e15a82e682a7077c0a94f4781623d1a2bcc62f0af1429605c90a49fc3095c7f04f6380723d8a371c1cb0dc5163e22c858ea0730adc81c46518172194233ec45f0cf93fc60158ff08207036c081513fa196386282fc5db20bd42560e390949ee711147b950ed81a6420a7a7c2cd1e9d403e0ea853682f303740bc417581a605d20a5c14b201d1e1621e87848f030b043c0477d80761df2874c1db21d9378616c8de08ef7032c3bd475d815a1d72283c1db0a0d3b662c090e89cb7171c76c4d8985a2396a6c1cd891b060f5c5be5133a26601f289ec3a5095944ee2ba9028a27306242875137831244d6286861b068544ce04c809b05220094203513188b644be16a80a8a0ff115c83f512d88e214f2895c625068e1d92894c6150679449e0c490fea24b1c3c3af512385960932338c6710006004435551218412092a88fc6190b453c9e05b9028810f052412b80d90056021c094808d010a08fc793804a810f00ac12b86871d4e3c6c32e823f010e3fc288ecf290099446e17f833ea233096c3ad511782760dc40b7511588aa0b542e485f0a05342e4814511388b6078429a5081840e4202670c3951c15302e1a7835112b52ffe5ff8c0b19c12cce61f8b4502862cca33ec3d90cf92a9e2ef85db154d44461a182a91d81) (ReplayFast.packedGroup 6 0x2dec09e856f0c6a0d0c2d481ad203205aa4c1ce5309391f3601e804104dd12a692487cd0952123489381890a22114c4c144a989521f341d091baa4c711c423989d0a4bf146c4ff521f9f76145c8d649e1895a487c25947cd895227842469127031212b425985150a22450c087811908a614dc2668af90f9a497c50152618b46167412285f2a4bf497c4ee916113b5497e92e91611391497650692558c523c02501ca0314091f3675e83f7249643ec3e6524985fe32a608c831493e7147428d89f293c312a44f0848b0966046465491bba4aa280c8dd89e38bb6319c72887710a3619544f190d388e217ea501c9e51406275c2ed8c671dcf11bc8694ca993c2122c2598119095227244f0848b09664974654856f095204649248305045e16a4773525d9f2e07fc2178431237249661f8847ea493122c25981190c3a3b0431981a90b623b9e134836706a645645044ca9891612cc08785550aa632a4750809d13ef14d486849e19dce045492e8ee7022a49642548ee7023249244f08171067e0d4c4fb525d8c3649622e1c3e70b85461e04f829093ef49548da8c670ed2393c8ac89f693c33b9c24184a9023249244f04e55836206d40ff807c93c346d48c38c670ed61dc43b98e550e4a195439c835313c211c42a2860103ca279e16f836693c3279c4f089e29dcf12d477384f6a4b7074c0d84ee7a49249347735257818a0bd272ac7691c9e1dac39289f713c23e744f949e19f7639544f05187941a28044f483e7230d49565068a0113d20f9c8d2524d83fa06dc03e8dbd2499492692a924924ae496627b84aca4af186c2478ec1035a46e292ac11503fa12cc0db81b10c2e01cc2b78e7f1b7a059a8dac9fb13ea280c8da8a04a4a7492c19f5251a496009c0c28ebca49f026c298524d8182059a925c305060e009a8d8ceb7081246c42764ee7822a06d4773807ca4932d9c25a51b9a37210ba91dc42f1cb7031c23f4a4d85920a424cdc62d14991b7619e8e5b0c3912a6254848d031214448938453130612cc8a18537095a133457c810f1dc6145436e899b0fda009c1fb923b248f0d344b7523b8c4a408451e52398c4a48e24cdc62921f648a47ff834d133648c62ed8471246148a618d8846a1f70fdc013809f18ce3b6c3b483530f0d1b762549127091a06242888453228614dc77186dc93070e8441fc377080d1b766038a60895343ec254883f0a2a18944c186dd2476491c91784712452269a923c625131e2a341a68e431f5d48ee314923b24911b7631283270dba48e656289b308e248a61a68fae95f30c142aa861c931345dc57c483f9cf23b42417c517235a3912254c83f0742260c312882f247211e49148989095138ce28e86310bb618fa254d2470efe1ce4238853d0a3a491c1cf8389209e437c03381e5036606dc0c284a90956176c71985ed10022b8431982e0a48f0e8455c522987421894914834d248d48a628d87650ef21d247278723245148e6417883f130648e457a4fa78efe14747d352398c4a146c91c877f0e7244b41d08ac4905f20fc1d0882f1305492692485db08e24492924ca872487176c2399124a47748ec1a69242a45f0f9c82f499b9e0225f236ec62503321b7491589a48dbb18a4312851b245e0d343bc877f1ef2406c7278739063606fc85e853d058e02f41ab81ef0dba1a624c4c34d134d20fe4c4883f14b5262641f898321f6146c4cd834d24722624923d05f07ce263a4c4ced11312117c39b8655248b176c2fd499b8a3618943b287790efe1d2472787230e7226244cd92298bb618fc32286030c0a0d4c2df850123df09c48f7499b8c4a1dfc39c851b225a2b124c4cc0f1da120fe4c1883f105f48a47ff834d134a26242ed8471248a266c771831b105d491628e9231a37a42f2914c6290a3648a41a692312487417c78083e712f948a628d86250ef2393c85e85db0a3618a47808a2c990f0454900483fa1f6260c768842f08be031c5658c8714b2176c2fd87551c9e42f418d851d107e3b8c5254c878a3648a491d834d061e0c6c41481150bb6321a91dc51b0c4a48de3bc8e4f2467176c85e5229a4520d3491752298a3618947d749839306294a892c5fb0eb21db46334ca98c2e15542a98ca90965260e91d898321f6449491486250eca1de43a48e4f0e462aec72cc5db07ce396432085bd04e20d4c304834102e23952892c625224a48a61a689aaa24b3b4422f8c1b8bb63f12565c44f08fd260e914838907422b2c1a6898b1306176c1f3846f083244942fd4acb8c4a2b2a37dc3e718361d943bc82710e92393c37d833ca45b0d344b44acb8eca1de43a48e4f0e4628d41f38acaa4530c6c18c89010fba210408a84b3043e3922905c5df0bf5470622c83caa1f743ec22990e90a6a450e05181e11db526461ef83e321f647a48a1899120be264a8a1c3df21f629041a6862507c6170c51f50fba28643ec89383df12ce0f8c82f514387be43ec893834d0c4a0f8c8a185c38ef21c8c3b287490a36313c81b81710c1218142e18f7904e2482a8a1d1431dc6296c8cac31b107d450e2ed8a5b2286292a87dc969224e0f7c1a686250ef21c8c72787650e920f8c565cacb14a5301e18d88409597176c2e086410b7a09c41a98609068214160b885048ff712248e046fb86a619062ed85bd0c06190234ac487180d183623880690835))))) (q (q (q (ReplayFast.packedGroup 6 0x16a414385e485c32bec2b7839d1d822be492583610f990a1e2d4841c845f41c40d2c3df095206240c0818513ee06942b7839d045e087c7509251081a14d401f80951bea11fc27c84a5085908be0c481a507be27dc2b7839d050e0e24254822f1e120d4c1ac836105c217b438989c70f0e23cc4ad91e305c637223c3cad919051c4e1ef818913ee06942b7839d050e08bc784835905c20d4c1c481710952310c2f2871315e50b8631985a30b3e3adc1e4863a834b06240b884a9034a1e1c1c482e10b52282470d89c915b3319c3b587710e2a195487189fb13aa27f4239920a941328242f28a6115b21c4e243871295b3189457a8aa1134e176c239834d1f89179656c8ad1159a2b6c549862f0bca146c6c34a09883a18a431b876b0e2a438c312873b069a259a20ec6290c6e1da47278a41083a176c728851b147d0b860d283df13ee1e1c1ce8389030a062425485b10c660b842418a091c36128438c871b0caa1dcc63389dd140a28342ed91789c3727ac4f789f113da295e2ed851b1ca128261ef818913ee0e74319818505c2120c1c481710952310c504871389423ec4389834d0e4626ac7db89a6941318944978ad11526266447dc47310cb0d341718d1e8f0f06241178269043e21cc1b39251035620dc432422f9f8608bc182833c834b12a41a981a5071223ec2d48787141245644e4478786a606243c38a5713232bcc243899095e7189457a89a715e60d347cf4a578c5218dc3b5871521c6295a3c3c6251c3626641a687869c37464c52248fb834a0e741c4835307be27dc0c284a90b6218cc170848311f6320c250871b0ee6319c4e44c8393de45644f848fb834a0e741ef85b10c6627dc0c282e109060e2447d89911887189418c922b11c126469238fb091f712a45248695863223ea0d2c33706b20d4c1ef89f70302062464185a9043e21cc92884950c3a189c77d8e79224e0f8c2118ed306c606dc07b83e306a606240b881a51322310c31b8e1b0d2a295a621cc431e31449e77d842f070e01cc80b4efb9df610a41f880a893ef06140c081890aaa154c75089f724a1320e1ac818103120f7c1178f09003a00948dc80730152320c2d883c9238d3b4e50491592349295e8c98a5699072b2c8c5842895f718642aa8ebc95f30cfc1a0830519051e1e56d8f9f15b112960d681ab02ce00f480c821f24a10f7e1ef8189095247a48a185150a6e029c1f9845708b6346c76d851107120d4c24186130c2e186c1a18ed30b4e2be407b878709e2449c57d84a50e26393c7ce8a508f0f386c89484a50f0e1c4a894d1592289386e8ac8a5e95f72a8c57e8ae71c362bea893c4f122d22b6a68dc44d07e610a257cc4a907be06240d881b515f2346c288861b1d2b0d8c19f4e539d2a319a57cc3df031206d403981b106c649941a083f7050d20e6229853687bf12a41ef84f115f20e748938839003600f401f8e5290730e74893839d050e492c9288343004236f408f816d043e20e48e4805aa24f07f41b181a9023e006c9294e5382da047a57cc3df073a459c1438e5306c644a457c4e5387be459c0d88dbd0a5e12a4278839d1ca62be430a839d036e109c0498b33224e4944021910f0f39449e105833d06a6449c816ce311a8214ec71d4af9895213c47298af924a2320c00d809501424674854849d08fe40b42168b2503560d8c1a051678ada0f7a57cc021093a2be2850d24b06790b8657c82e11d420104021809f0be6169a816c63515f21e649284e5383fa06c46de81689907461c9284c3f879616824c1c03f007a05aa41cc39d1d8206b4928842d043e39ba41bc0d11df50f7e25484f107be20dc0118983023e04e429791b513e6320c6688143106920de29784a909e20f7c8dc828710e6260c850924b012627cc1a18bc3035a06ac6de8c3f106e458441c4c798586050405b902c90e702548dd4865a4ca496421843df8a5e260c72980230aa615bc012822f027209ac13484a9023e459c278886503ee07fc1b1926507c626441ef8c7910e603f46234873a0be21ca932c42f085206ac23f80a71db531e62a9856f004a08bc2d485ed04d2097c00f852f07c60f7c1f880a905ba09c418d8c79069a20a2432c0230272007c0db81b106ce2ccc039817103020d4c1ac80a907e210a422f92670c522192729d1b900e646ec928828724960d0c0b8833d06c60d4c2548e5315f2189c4c180210272047c049916709e22ccc932842908be2194933c873243e21ba432c6370ee6456442d886d22de2192932c52f07c626441ef915910e621bc5a985171b29459e2978983095213c485080250046154c08f856f045e16a412f826904d617b493286350c3a499c0d883631db6029c1e8838707be301c2979166a4cf007c0c0833706760d9c16e81ff035602a41f8842ea4cb008c01284f10c360e0c75e842f030206ac09b836706a6449a850c983095213c48dc80730126394c14391bb214249428ddc0a1233a11fc21450a180420c1409c90a1067a0d4c1b19127966621dc8ac8874850f2dec04f828724a1394e30d849d030a3b024c1c4a909e207f44c180250aa615bc117826904d60d9c0b7816d06b60dc24c1c1fd095213c48dc80731306394c214847f0142029c052925124962dec0108555068604f42b781ad0c9a05aa729d1b9233a1034928924b014e0294010855515f2) (ReplayFast.packedGroup 6 0x1402121c55b0486168a418c83114bf2ab452f4ad9873612ca542c3a514b300941184831950a296451a8ad90a362bcc57d88311dc62be44cb483195f620c2579c51b15f6267c2448af318cd2bee310922a950b2a1456c89c695f3319c2438af38ed61da43928e4f1eb2140256cca5914ae28d252cc863155a296255cc2b9017e3c42542cca9146a2ae45068863150a2962568c62d14952b3610e80269573291c556ca35150b18a45004a539fea191251aca35003a299a51fc54b0b7f176c2df4a3592de28245354a0b892a15648c14a098bb60a6a501d1f50ed50a6e31091d105361d5c39f8fda92ff46cc4bf480982e22022500c6371cae3f6a4ffd00d0ea927de2928ab293b71d0439a49a79eea3f6a4d2c0210df5268e6c985be932711c486f46458a36188c39d86450f16364a322c51b0e761de43c587230e5e191414385bf06a647ba14dc54b0bfa0a6c8a8897e9317397c7dd48698a3614744344981812e029423f840d085125fe2a585be927b062462d8511228620e249dce9d1c1524d61fb924a92530e448714915a04e1802479d05d22f5218e0c48ec08e532d4c39485bc90070f9c20c48018c4247ca3c6c62123a11d668cc85668e4f139c27484570a691bee08f81b08bff0b6484b422f813614da00ec01d045e06244fb44a9814a11ea252c353170d10763af853c87cb0f8c78142e588a61022117c41d045608bc17283e515da2a7c4d2893b0c5218dc3b886550bfd0f96172822f083a0bfc25483e5159e121c37d43e58c52146c5068f0115210b9611784a915b62aac57a8afd11e6146c500422f85ca08bc20e822b094a24d41f289a2894b107492184a48bff0b8c8a644a58456260448a83e598ce176c1718e06853f176c892422f85ca107417f822b10022a84577822f053e28d42d885db22f20f9428e89db15c10a7e5778aa109522b3420e822b127a269c55c846d071a188c2ed82e322f2347c3ab87090e2a1d3420f84a1053e18242df42e5883a0bfc11584a9094a0b942ff872712520c746b188628e4f0bfc314848714161c9c3ac85db1e0e17ec31b835308be1dac88d871502e2438c5048b528df7319c3b5871513fd17fe31482ff0a362834780897f0bfe2442172c41d05fe08ac25486fb0f1a264c55682e512511e3617f822b090e282c393874f0eb21e3472c85db131617f2172c3e70bb60b8c17285fc8df718a428d8f01095228349178a84894b107417f822b094a1bec4d58803128608bc51a85db05c616c42fe83e52436276e3198e650c391bee20e82ff0456146c37d84730bb60f942fd48f3883a0bfc50188f307c615b428d84291d82117c0b8853d22c60a1a479c9db18511bee17f8987123a17fe2ed82e311e5129620e82ff0952129455d89ab15462b441c6862307ce11bc2ed86fb05ca10642ff87070536451a252c4a9094a48bc55844a585fe28fc2528732947f146c51f8a4588e614f251fd22f151928d617f8ec1030a08bc2b7839d1cc5283628d848705fe282c393878d050e3bdc0b883532235282e38b89fe94130f8c1c484289407146c17f8ec102e20a1c39387250e2e1ccc871853d07120f6c22f856f21ae08ba500c9911589129639284a5050d27fe4ed84a293ef0bfc76049ef8e4614024f1cc651d8d276e07b831493230e342368eed21c51d7e39c875e9317262c171892091e70f942fe45418412168a1f2c7570eaa1d34727863f0c8a180c6da42e58eae1d543a68e4f0b8236b4320401d85ca27241f2841d003a0b948f485150a8248cc3c8873924c614f22a0d25d13b50f9600e8a0305cb007420e91e90a2a23cc53092470c4a0c9c91c87790e5e1cec3c58757147a1fac4b787ef08e2176c2a086450c7e17fc0df860305ca1afc1f285bc92c31cec3c5863e91e710748f48515003a23cc4c8834d12da48c44b049918312189425489910c9e406c38b81e5036203dc2518605176926463129237148d23ce916841d0c4a47a428a923714bd21ce2298406901303dc0d848078c5a3fa476347cd871a3b1a3c3d20b1bf23be22f2c45f0a2a14f22e1c5152179107600e85c30952270420e89e913ba27c450087cd141910762e1801d138210742f289e313fd17964dc85e5245e276a2f2c487071a11b42f290e307ce1c5492f8c60883b170c00e841c8e2746b481b45c3803a170a2f2c38d08da128420c870d0e31170e25485c30e261e1c2f247cd890e0f9c1c68edc8f0f0d344b38787090e0d348f8851b23120f9c39a921113091e1e1a689608bcb18947ff877f0e3617945508ab9071a11b425390df209e03dc0f28067036d1796312877f0e5628f42f2838d23ed17962f28aaa8e2712a42e1922d0c4a1dfc38d8a35144e294c1c690e28b87290451f85c3069a258a2e1c6251462170c52345e587ce45c2252c1711d81107625489df13d627bc1f3917487bf121c28042e1804a0e8a143c4871f6d08be2aa855324a106963158a44803b08bc0d28ed707be0a1c74884931f9a14b428a851107c60fdc57c82e106b216a4054801d100e47e4404401d8036007487d4287845e06941ef84a905c216a4143841d07120e7457c835306c606c407b84a51322282c8ad84a6894b18a48628636883b0b8476b8afb095221cc76082690c361854925841d1db60d9c05180a703fa499429a84f91d6e138a20ec35906b602a41f89126850f)) (q (ReplayFast.packedGroup 6 0x4547718cb09e4f0adc79352139dd61282902c28b04fa0072068c1cf01a23d6a8fcc1cf031d3fae01a8feaa3ef3bfc125467b8412091a082c6810cf60412809c0cd007a078480951f585a202a28f9c43d06de0ee210cc293051e08642e65077839641da8a0c5c92281108e063842300f53ee62a885ce91e711cc47947e5807e00f43f24ef9816e013a6fac7d91adf1fb43ee862d0a3a3c043e84ccb8aae2ee25dec0ad00523f8a240c3e30b99027e04f84810fda028404e85370c4e2ef47294c998bae39425dec7d101420254020803f007a18dc23f90bb0ee2332c6b78bbd0caa072481c86008fcb07f408a81668903027c3ec851d0fb9037e1eb8dfc813f1fb404f86330f861f7401f803d06361f943cc84ef1bea14540b681e509023be204fc7ed0f861f7431980a1013e025401f803d06361f943eb87990fa23be43b587690ee61c54727873923e606640fe81670bea42ec23f80f70bbe45dc64c8bc10a8a128c06f8fb8a3e71f5c01f803d003604843d0816701fe07942538545071231aa74ecd8106a23a728f8c5d71e0d47be2428ff2a3d312f400a51e38e2a3b1a8e8c78b23931cfc6c051c797720a14904457b8c5e15ea7ffc5151ffd46fe03b842e940f18945034b2980722ca27a8c0371ea11afe0df86be8ccf0aa433346f3806e1bca7b4c5751ef63da411f50a587b600b402646ab8d5219740258007047900560a290a507b23a9c3ba8015000a1aaa58bc061162d35ae29e8d6b0c8546ee310873aa36b0bc417580a8a3673b1408e51b1827a46b61818314a35303447c94f37859e3cda8d2c0a3014a17ca8d1d0fb05e9467689f8bc4a33335141da8428a317184c30a80f4a3130e842b7514da496009c0838185092e45328c3c0c100f946062a9917b873e15ba8bcc5970c3945d628585110a56076c054516b891a12440cb516984160a5a8b3c1cf032d458e0db81b301ca047a570d21b15c22bba8adc4d107a54556013818524a5454624a8386a29b04c407a514793da438c4fd514588da3e9a8a1ce5f036d44d61cf848f096544ce319916aa25346a41474ee982263ba2893c1e1067d44962a9839d0add29962d08a650cd9310e0c38c42987f299461f50fb85920b3c2e750f99a3231f286bc2c9051d12a604b84a8a19b082c14a50b5862e2722623cc47029e050c5a250a983ae03ac09a507183b2065a64ccccf0a763262806c0d902553ffe21f85e084ef16e413b4ff5823212cc7f4c61b06293f0e04b924e9f7718948aa4839907214427dbc45707993ec66a08bc51b8a334c3b78d749f5312f458b4f9f832e06c27acc3f7085136be2018c7c9b4f2e246d383d71b5d21ce43985109e3302a4781c52d0306143276ece631cb23b7277dce590c3929fe53f851d14f93bde1ba8e589dbb043418a4edb9c3a42d471a4ed3898a133474d4e5f821a009a72cc3010606009a70dce1b02ce04cc0cb4e5789aa132430e4e1b8262059a6fcc44d08f537265a484bd175d36d66cd8deb065a34326c9c0392199361e236854495c314745704cb18a5e14dc0c181f5036132b647f851b120132a67248027021e12ba641c1b7036a07d40cb48718266078a435c07708591b5e31286d690d321a4438852510d519c601d867081cf039c074861c906318a441841fb83f6468a632c6231f5d1c4e28d871298c311bc68f4c5b80e206ca621c49b0a1930a61298d72967b11cc2388a8695a3154414285cf155a2b440c4913506820cc461487ec95a32cf414285510ba6173c22a8aad15a2185403b903107f2492c73d90a90ada11fc2184c298bae062489a85151ca12cf614285510ba6173c22a8aad080a007c3348341030202a417582b103560d9a334c3590cd12bee0c0834095bf39ec7fb836695a30d0c19e818103120d64054801f080a0d848184aad80e20bc41584863890e218a532c6330b3d297e5bd8b8694a732c459e83d9195905ce274817309c5290e2a59064946b36f40d84a0386ea0f3a4f7c54b0b79262e7a2826e927b176c7038c6690030e5440049358e7e45ea431c9ef0ef120c63188a5090030e445464645890e1224564429b8bb20a6a00ec8010c8a007452e4645803a2004532886310623b8c00e864505fe28d44008a0c9063007432282ff05ee28d440089350c52187c52a8a43090e20c249aca350c8a218c74885150c52319c30d81890a221da43b98e4f0e72190c29f835303ca0d0476d81b3013e24d2431c01d0c8a0bfc30d8a35100224f4431861f14aa293c506811503fa06c452f81711315218e400801d0c8a186c49e8a3505fe18a452a82f70c3e290c52784851063270c52f8a5323e11916418801d0c8a28d440088631dc62832431c831003a218c51a88011405297e4b5834d138520c6654864590c6200400e883114aa290c4b589c3069a176c3224a0da426270a418c8631061280e56f861f14aa270c4b58a4f069a2ab2418c01d100228d45218a0d14a9200652f88011062280c4008a6a906320c417f8801138d280e57d896c926b24d489949559406319a400c95515a228d44008c2892ab2b4451a883105fe282452b895485cb0b948d84ad1831220c430d851107c62b447488515146a152c2ed920495a320c430d893d15a228d2614ca5712cd2b4652b8ad114012d4e08a8fa895f318cc30e8af38ab243e2556c4890efe46fc39583532302) (ReplayFast.packedGroup 6 0xdf4879536b816a3f829b4c2a902e93ca67948052a6cf074c0ee8bd1028a2f329b2c217052d4d8e052809708fd4d8605d80b726134c245e8467b8cf64d7e12f8be6a6bb098c5f3534583a607740ec8bd1268a2f329adc3d117b94d660a48b12a6af051c5e85355a2322f5a9a9cf4116254d46128809700b54d3e2228be88cf7028c33d534d82a22f440e8814917994d2e0a88bd0a6931114223844117ba2f9494c8bdea68f12f41df53459f0a2f3a9a1c2a905e94d060f2911906cd4cfe36d8bdaa67b1164822533b83ba04f232dc0cf0cb54ace05c815125654ce62fc933797ce098c5eb426184c24bca99ac4b70a6d4cce31e8be88bef15c42fb43b7876e04b2857c1c9006e003c7b78f7f1f0e004c120400f801a003c857508780c6081c843933184a2095402d8b12a65f0acc1658bd3040e424e1208f2d21254cb65f480990876111c5f0932b9d062f92994c47f17c14c9e09f8145026a2f32989c4b7097a4c4a992c4652647161c5f3532183c2172498fc5110a714c767f08bd2a63716d414b5319802608f298bc03d019602a298ac3270332063a15fc063057e3dba800c2b7057a2f5c8008bd4a50715c42fa4fcb82b63f2a8c8cfe7004d3ae601d843500ca02f48c8826517c62f940ac8bd704224a0c37486991d7211cc0f95283837206f40dd8bcd179e057426780eb026d464605e81e506de00ec21a8065007a05645eb821125061c0c7b781bf038206f40dd8bd917ca2f345e784350bf22fa41988dd10b6a0fbc27d81b723214a0e21a836f1eda0eec2b8928317ca4c542fc8099013617d45f45283886a0b7c1b78f6d077615c40f285f917d21c441b3426580ca2f9c0ac8bd704224c2c5e880bd086e00ec0e086e9262d084615982b5056e0aec5ea8bd317d208441329282a62f4c2c5e8853b03822f9c05e86991d7207ce09f81f2a62b47cc25e8f4525e22f32989c13d1799404e221901317c94c462fc8be8a61f17e45f0404f8172013a986c35f17b14c2e1ec930996264c1e7448be2a18f018c86352ed837207040de8be525da2f32954c151047e3a947a1800325514c1612a930397ce2c4c980c5f90c9a2f8205fc0bf058a095497fc3d9227520fe210883ea02710dc8098be0a5fb40e45e652fb8b0a2f9a97cc71117b207148748bcea5ef080409a52f597b20d8c5e852f38bf22f5a977c1dd25de04ec2678be2a5df4bbc58992f182ba2f8a977c1dd07b22f8c5f092ed899e19fa975c63d17b14ba62698be2a5cf15d41b5844507814b9626e92e38c7a2f922bec5830af94b8603881b6a5bf4b7c5d083d91bf54b7e1ea83d717754b7626884c70c39324e5b4814919253e0605a8f80a5b7138430e52d99c1231ba63bd2d918ee10545f052d9882e10445ef52d781b23d427dac0ad1f694b5612b8052a5a70ddc1d352d18686076419e4c25890e309427f52cf81e2063a966c3d907aa2e92965c3a706ee10b2964cd1907554b1e2459182a58b19bc2164c5388e215125ffcbff18a5313630a86190b3930060cf8c0097f32fe4626511f8c2a447a961c02500460c22960c54f0b3a169c2d49270a57f18b490752bd8046126493dc51124f6142a907d20f1c1534de218842d07120f8c69b52bb83fa04546c752b98aa2008c142830717723d9c1a18455031a101295bc0c500f54ad61a8873aa56714ec0e081f2a5630b6c2e752af88aa3fda956c5a70b554aae18c89c0a0ab1424747441f883e41542b34f239e46158a954c65700951bae37686eaa54f02e485252a58042093a951c1fd02dd269e4d38d50a543155c2e7529f850a0a34118529da32e101a94dd0970b4d4a66265866ca12f0b5c84b50fd8a2243f428552978b6a0f9c2058df285030a041a152958192080a949c3a109593cde22d8f36922b096448a8566a2730fec89c529188b6114c36f512783b6449a947c1c30376071c64a528d806a00dc01d8b3ea17b146c85e4ecb8c5a145c7654fd9a41e41a2775c4891fb13a367eb8eeb1d1946a607280e90a193b362ef862f1d992fd616a91a8834306840cd8bf499db018c0308cec848718cc1219259004d4a2e16b8246a277111489d4cd985aa0a5a638c27102e20cb41a08a7a9807112c1e84bf797ee067c0cd8c0297ef2fdc0d08cd8989b31345ee4c4998922f4a62ac5f318e217d2629cbe318a6067462f4c4d98b206746264c499892067462a528985b617ca943c14702a22d12355c2550d5504ae06e812a851317ac14485cea50b085c147405783b20ce402b4c7599020f6463a52838b0e0922940c4fb032149fe14e82b505d13f767ee82e8a4fb00a4026483f889220fa620c3d9188149ee0ed818ea4f3077c09d527780460e9293ac02500460c247f35005837a40140945273889210ba938c21105a2091a882ceab03664412937c0971e8949b6228837d208949ae58683bb24d3004400b8f12a4cf111c21d853ca4cb038c09c424d85b2093292fc1dd0275497672c802702120c5292cc559078e168a8aec48522ba128a929c621176a180c8e752518bb624d47ed524f88de0e3c813c5fb204e158a6ebd20f0acd36ce6eb8db3185a3b5414e8d8aa48f39242564ab98c6e33f43b5478f8872073455c47478e8e1e3a905c46f24151bfe37f8636a473100c2855237a3a2454a918c34b0e7548ae05f84391e2145f62a587430ac916f68be85bc9963))) (q (q (ReplayFast.packedGroup 6 0x2ac54386e701510d162da85e717a907c65f480eb179e071433d8bd30072018404683450d6a19d47b78f1b1eda07c425b92e517ba15d41e08017048107c6971867b17a603ac5e78061038a1ad401181f117ba15d48788ef9a60a095c9b78bd68d6b03b40758447088a11045f28bdd17be135c936434597d215c435a8633068a2fa431e8be51db34a44733c08b0a6d0d160758bcf06a619ec5e980ed011a00842f3834517a91ad65f480eb179e07141a9867b17a600e403080ef01da023406b8023004218742ab85e717aa081c19686b504f616e45ef8e090ce63d240bf84fb1d2e4b8a704c0ed01d6008c223843b088a2f945f08bdd09ae1aba35ac061011a035c35a8f531e923f040bf8445088213ec5ee8eb717bd179e19f8296868b07141a9803900c209c41969081068a286c7c385e71edd1dee3728e668dcf2f8422692e28db7164c2cd861c8d270fbc193931a8cf700842e3d35f048d16460459077025e4cd45f24539a6ba0922294c01b019a405a046c08d056600842948be905762f5c9ae82468a53023415980210a52093a132c3d904ca2c4a294d3230119137e2c89178811b0acc5e982c517d21b6c2f98bd3057a2f541618bd90ef60ce4011801b24961b6c1628be90042022c2e3808d17ca14a424b916d09be03d2294d321093614e2046cbd3057a2f541628be90b922f7c2da82c317b21dec19c8bcf064e0adc5eb86db00363d3c5e8867b17c2024404680d7004614ec27e90950d261c1437383ef0a520dbc25b91c117b91dee5e982b717ae022c15986db05862f6400d80a9057a2f5401082f11da91b6e5e982c317b20acc045835d058a2fa422a8bdf08b22f741b7845b17ca006c15e8bd5056e2f5c1618bd90122035c011832724960ce45e784fd212a1a4c38283ef0b6a444233dc2c517d2022c22790008b8b11542e28f6a842b19ec109821525ba2f8a33dc025079d162e16284bd0aea424a1d8c039040e018c54382570762391c5e78f871ec60afc5f281bf03922f445e680eb1f962f8a283c2c926d111de12a8ef885830b3c7c94239888a00ec160806304720734233c27917b108e622282c100c611dc23385750471119e03182c1088a00ec54386770dee1ba432b83d90116119a23bc03b150e19dc37b86e90cae0f64045857108cf1d9c9a383bf00122f3425b804d06ab04fc09d4279950e0d7c5e881c11e664aca0ebc2cb04c60bd414c85d71db20eb422981d717be3fbc3778f530e02119c2c582a917aa0b042dc87850ca209e4193835502ee2f645e785072535119e7d2824904ef2f5410282c104ed075e2b881d7047324ac5e941d783ae2c4c2b88a87011615d45f4845b059e1c445ec80a9058600fc5e681c91fc1075e045930717a23ae45ef84531ff64c5c5e982cf0aea2fa20e9c77b17ae2f845f18dbb0b0a4c420e7cf1b2101022e0dc867b17a64d8c5f08a8703a608e4589930717a2022c5f281df03c2076c5e68bd9179e376c1618061039e3d442339004839f08e458980971f31022e11c8b13012e3e649b18be104722c4c9838bd10a7610e4543867b17a600e40dc808b179a07740eb8bd9179e0b0c0308fd481174d8c5f0843904722c4c9838bd1150e073c5ee867b17a6029423b81d917b20b0c045857107a2351425b8bdf00ca36e223bc67b17a608e45898477056e3a045eb4477979e01846ed936317c210e454381b91ea108e60e9936317c22a1c0e78bdd0cf62f4c05283db17c62f6c5f385330db641fc2b88585096e134c5f28be9179a43cc9a682c5215e2c5c5ec81d9179d074e9b18be103a610d45ef843917ca073c5ee929917c5074e9b18be1150e074c5e8823917b207745e6814703c22f9429d81d91bb6401211cd36317c22a1c11c84771626022e33d8bd326c62f84543808b03720b0c9a88ea481174d8c5f08a87039e2f7433d8bd3014a0194030808b17be2f3c1be81d703b22f345ec90af096e0f2a23bc1d317a24d8c5f08a8708ee0184001800d179e075c0ec8bcd17b2051488e866488ef2f9c0e98bd126c62f8454381cf17ba19ec5e980a51c122fa42c2853317b63ca416182bd17b22f540f09367222a2f948528c770a7611da794d36317c22a1c11c867b17a606e47aa4e09a6c62f8454381cf17ba19ec5e98039037202949a682c51ede3e0c852804d17b600141ba856d0796402c25b8ca50de2134c5e641d3a6c62f84543867b17a606e498381d103a62c4c5e6917317b12a1e05c80bd261108e62b88239150e2c4a594c20b05520a42543d30717a2073c5ee936317c219ec5e980a5012e0f341e88d4506ea0dfc25b8bdf08563d140328e09027e04cc5e68b2917b207640f08bcf0a262f9427e8a86847315c40e78bdd0cf62f4c0dc80a504720f346a2837517be2f6c032802d04ae3faa11cc67b17a60b0c11c8bd926ce3ca49a241cf8cf62f4c0e78bcd03ba2f64161936317c207445e880bd24de2c4c1ec843726da15d49418be8a6db095c8145283814a028c941526f839e2f345f1815d24dd073e9b18be1086e19ec5e981b9039e2f4405e936d097a2f940f081db17b22f3c6ed82c300c23d4409f814524de2c4a9b7ce8116254db69b18be1039e2f4421b80bd002a2c4c04b8e7f17cd073e9b18be1086e19ec5e99307039e07540e98b13179e2f945ec80b9097a1e0a879c44317ba111c21f8be917be) (ReplayFast.packedGroup 6 0xb2c16682c917a62f645ea83cb079a12dc2b8907502633cb484040ef80b22f3404680d70046006c04580a9262e02ac0678b1317a205140de8f5100c22f3c07880f30f122f9a075c77b0d21016604680d7004603ac07680ef179e018402c81c502622fa416782db05aa0b645eb8bd917aa2f4c9b0832d00720cac0f88bdd0dce2f942e28bdf212a10fc79e41f180b204c45f482cf17ae0b645e9825305aa2f54723805902622fa416c8bd3007203ac5e782db17b20b545ea832d040e0b3c5eb9361038a029c030808d01ae008c3528f871ea63cfc7b7827b02fe10f42da81f0865704c45f480ef01da3d52098c05902622f5c16482cb17aa2f4c19586a5065e15c4840432f86561a9402c813117ae0b2c5e982c917aa0cbc3c08bdc865f01640538f60865703ac5e7805902622f5c1668bd905922f5419682cb17a6081c0e280a7011a035c0118f531e7e09ec0bf85b50b7207c627d840d17bd04c607780ed004204c45e981f117ba0cac36d824a865707c45ee813117a601640538023048a0f320f8c0d701d62f3c02c813117a60b5c5ec82d117aa0cb40e2936100c202340f88b13006a11143398f4902fe13ec16f85f90c7a2f841b38e6d17c907c602c813117a60b5c98389e68263016404c933126c207c45f284472606071401c80eb179e01840468f6f1eda19d478d808b02622f742ba90a3002e001c1e08f0f096e0d52098c059014e022c09892e90a4d04c60118131079507c601181f1087611145f0832f17b907c601c9361038a01640758bcf00c203bc076808d004619d478d81f117b207140758bcf00c201640538023210a2f742ba90f083e3029c1698bd5040e428c0f88bdc838b0164053809901d62f3c07780ed0046006c0e381bb038a2f945e88bd906624c1c7a782d717d22c4c5eb8bd303e22f7405f932883e313745f38ea32089016600d808b00b202a40f88bd11bc60cac5f4865b25e507c61958be91c1207c2197c4dd0d5d07c60758bcf0376016425c8bdd00461a2c33d8bd3007203ac5e78061011a006c0458059015202ac3398f4909722f741b68bdf065e07c45ec80ef01da035c01190c717aa0d74193817f09f610342e5861d09c22f9c2c4904489730cac5f4832f0036022c02c80a9015607c45ec867b17a600e40758bcf00c2023406b8575088a13f45e881bb0ce612e45868f131e922f9400b83c10a4a41b40bf44fd81564c1c6f184d7a61644ec589436d86562fa4220801b0116016405480ab03e22f6433d8bd3007203ac5e7806101da023406b84fd17ba0db426b835d17ca0c9c0e38f3d21290db61958be908820f8c00d808b00b202a405581f117b219ec5e980eb179e03bc04680d706da4c7c5f244fd86562fa433d8bd30aea0cbc00d808b00b202a405581f117b219ec5e980eb179e023406b843d06da2f9425c81bb17a24c1c6f1930b20522c4a25cd2ef24d50db601c8061038e19cc7a4835d064e4252197c08b00b219ec5e9832b17d24c145eb931702b10cae07680ef00b22f9c2be85f480b30164128867b17a6026c02d815984ae2c4a02cc67b17a605641b68bd5086600e40758bcf00c2023402c8bdd08ae2f940e386751e36391a02cc05917c219ec5e9815906da2f541038433007203ac5e78061011a035c58384fd17d2116c22a8be517be071c13286731ede3c4c7a48f6d0ae615dc84a91f306560cbc25c876089fb081c21980eb179e023485185750d5a431c37b81c70d262f941b7845317bd01660ac836d17aa10cc04d81f117b219ec5e980eb179e02342258059089a2f745f48be50aea071c863415983e22f6433d8bd301d603bc54386b517c22fa422684490a263be40ac8b13016e02d45eb835f17a105665e78a8717c211245ef844d17ca13f42258be9260e2f4405d8bd70d5205642d046a9a60e2f4405d8bd717a62a1c5f0844b17ba15d4133893886db10cc33d8bd301d62f3c046836d038e06ec5f28bd108b6115c226930717d22f745f08b130aea4c2c9b6436d886607c45ec867b17a600e40758bcf00c2023433986751ede19dc7a48f1b1eda1c141a28be906da11442248bdd17c215d4349801721464c141b08bd68d27026c3b38b1325e23d121b6c0eb179e018404684330cf62f4c01c86731e9219dc382834517d23dbc7b681f117b2035c0108bdf06da0a5c193909517ca115c5ee857506de4bbc1dd436d97be2fa42198061011a00e433b87051ede3db42da8c7d06da13f45f28457089a2f745f0857506de0eec23783ea86db10cc01183ef07da0db420783a517b50d1621980d70042116422d845517ba2f945ef84fd212a0dbc34941f18cf62f4c01c80eb179e0184076808d01ae00841a981c503e21ad43548f491e6610cc22c845b08aa19dc5ee8be517be1c1427e909506de0cb41a283ee9e6707c407780ed1e663d562be8be69e6717d40f84f298a1a10322e2d33d0b8a4b6a373c4dd26791aa60f886b501d62f3c0e2867b17a600e403080ef01da023401186731e522f943548437086a2f745ef84dd0a3249b2354c02301da03bc0f880eb179e0714030808d0cf62f4c01c86b50ce6006c045843301523ca45f286a906a600845f09015019a2f5c58982550dce2f7421e8bdf0bea15c43518bd50b92179a794c44317ba1b9e28c830c8d6b006c04580ab150e02a42278be083e3006c0458be903e2)) (q (ReplayFast.packedGroup 6 0x94412a9352866303bc5ee808d0aea4c1411f426181e62f4c0778bdd00b22f3401b808d059e0b245f48bd50aea018c78a908081eb04fc02e8b1281e7003c5f280f305a22f5416c8be900c602341658bd726c201645e6803705ae2f640e486770e0a04c405380d7011603d45e8904d068904c60248bcf01de2f7427d85090f0a2f7a07ac0f305a22f54031808d05962f5c9b08059179a00dc16b8bd9039219dc38282d917d2029c0078be500922f3c0778bdd01ea12dc1aa8e8f17be13ec3c240f581e60b2c5eb936100b22f3416b8bd903920b445ea806305b22fa404c800f17ca01245e7808d01ae1bc409f8e7725e6061c7368be081e701245e780f301e20084198813101ea003c5f280d101de2f74010826116260f641b98571077e1bdc330824701de2f741ec8059179a09440a4805286e7008499c8248826303d40078be500922f3c0778bdd00b22f340468021096e04c4093837317d20984589814517a20d545ef8651267215c4124437380b22f340988127001e2f9406880ef17ba00dc04680d702fe116c3398ea70b2104c607a8049179e03cc078802102622c4c130833197d2137c127426180420984123413181de2f7402c8bcd096e03d40078be501a202340108331026206f40e492f486db116c807435588a64152198c00f17ca01245e7808b00ca2f7c22982bf8a1214c2098c0370cee3d3437b8009049e15c43b340f5801e2f940688049179e03bc5ee8059179a00dc0468023003600840458be10e9611345e880a9037a0334589814501ea12dc29884fb0a122f7c032836f1f823d34380802d07d22f6c207864717cd03d60078be500922f3c0778bdd00b22f3404680d70de219c403283d717be2f6c2848e6881a3006c04580ab150e02a42268be0801f00840078bd301ea0b5c12380d126c24cda068c049179e03d4010800f17a60b5c12780f301e2137c5978bd500c62fa42b8824700b22f340e580ef17ba12f401b808d01ae006c378867726721bdc5f0877d17be051c0688bd081eb003c5e9802101ea4d845eb82cb06aa15c429c40f597b203bc5ee80d700b22f3483b8f57001e2f4c0e584bd006e02347bf82bf17aa0b440bf9332801f03d45eb80ef17ba0cc45f48575026201645e681cb097a023406b8355001e3dfa098c0ef17ba01645e680d705922f540989076866303d45eb8059179a072c0778bdd097a023406b82cf0d6a05fc7bf432ba61a2f420bfc049179e008c010806300ca2f540bf8bde81eb01645e681cb01de2f7425e808d01ae4d8407a8b13260e2f441988be906560d160a386f086570084031806517aa2f7c19585c919b10cc69b08059179a072c0778bdd097a0234196c575260a03aa195c049179e03bc5ee8059179a035c193833917b241dc82086e081eb4d8407a417f88aa172414b818d081903d602c8bcd011a072c7f040eb961a49a41e0404981d601245f480f517a601645e681c3011a022c16786b502fe4c5c7f08b1282ff01245f48059179a070c03080ef17ba00dc046843308aa116c227867717be2f945f086f706de12f413283b881d72f5c07580f517a603bc5ee8059179a006c045832b17b20cb42198437202605fc054432d97ae4d840248be900b22f340e1806101de2f7404680d701163dfc25b84bd17ca116c29b432b81d64d840248be901ea2f4c02c8bcd038601840778bdd006e023400d802101160cb47e0878306560cc479f8701096e12f45ea832717ca0d1414b80a90b6a17245ef836f07de13ec7e1432d81de2f7402c8bcd0036022c219843701522f84066817f9bc62c4c3b78bd081d74d840248be900b22f340e180ef17ba035c04582db05aa2f645ea832d01d60cac0bf844309f63e445f2404986da2f5c9b0804886db0db405380ef17ba03d45e9857500b22f340e180d701160b241668bd517b2081c997832d0b1612dc3c08be50d4a3cfc86e817e86db03bc5ee80f517a615d41aa804981de2f742228059179a070c0468061006e19dc37b86751e3603d45e9857501ae3d447528241260a005c5eb83bb00924dba1aac0ef17ba01645e680d70036022c0558a8701522f84226844917ca1b8c5ef40f5804203d41aa936117ae0b2c29c435581ea0d541b682d105ae2f541958bd886db03d4952435581de2f74010844517d20b6412740f580420d5416b824702e20164077932304be03d21aac02117ce0d549b08bd704c61ac21aac059179a2f645f3858717d203bc5ee84450386023403080d71efe12dc25e8be506562f5419883271db2452a198c059179a01840e1808d006e1ada195c059179a01840e1808d006e0dca07ad18b189a167430b80f48583095c5e940ef81de115c5f28059179a10cc0e5844b17c22a1c06b808d08a22f7c0328f51027e026c7a2935881df01645e6808d0046022c1e583cd096e15c41958be101de2c4c9838529019a2f4402d8f45037a0944122813f076e2f4a077c0ef17ae008c1e58497096e0f3402c8bcd01ae2f8c2658be5039604bc753814926c215c402c8bcd011a1aac5e986db0b3203c45f48bcf088e2c5a077c32b17c2006c04580ef01a61ddc160932c8657008c1e5832b065f2f942658be286572a1c01183cd0ae20f2c24b84b700b22f3404680d7039610e47bf8061001e2f3c5e980f10db507c612a8477038b001c11d40ef80b22f3406b802301de) (q (ReplayFast.packedGroup 6 0xdc5898a8725fd056601b81588113022401b8b1304ae44645e9408983a62f7401b8b1301122f8454383d903ae11545ef8fef0dee198402983652695075e5ee8037162602245f0821117d2075c5ef845317ca08e45ea82a9014e0bd20ebc43317ba074c01b8b1301122f841ec8a87217219245f490a317a62f9c1f181d708b902260e982110866029c0508be7006e2c4c04580ef202a11245f482f517ca2f7c044802d17b609de2b685b281130a640448bd30a0e2f542dc87528113022432b8f8b04ed02261b7808907821bbc7a982778d6249c413b4089806e2c4c25e8bcd011243bc5e8426587b2013a0e9c1d3042309a45f341f3a64e2f420e9c1d317a615c45f381f308c20bd45f480a7059215d45ee853317b616b46a28f6704222f8421790ec842300dc58983db154d07ce0e98bd305d615c45f385ad03e62f742ba8be9055239ec2f684551ecd07ce2b881d317a607cc5f0808b1a8a084422b826508b22fa2132cbe517be10d40328037162600d4162827925d5084602180a883e7022c0778be90aea1ddc5ee41d38ae224aa01bcbe704d619345f08a87260e2f441328bcd037a00dc7d98bd704220cc45f4834517ba16146a281d317be01745f28f650a761a640f94345a60e2f441328bcd028e09945e6930717a219345f08345097a2f9425b833117d23ae45ef84551ccd0d169838bd104ca2f343268be1150e3ecc5eb8211086e36e47d98bd7042209945e6864d17c210dc9838bd1037a2a1c379833117d23ae45ef845500c600445ea83c105aa17242fb43319f664c045eb42bfa5d22f72132c00f01162f8c0ae8134842b10dc1ea866a80772f745e982b700762a1c219800f011617e45f4845508b62f7c5f2806506de099410a800f011607040e58bd1179a4c1c0448b1323e61bdc3308053027e04d2130c1c117a108567b78f6d26260ee2042c08517cd073e6dd8be282ff2f9c2c3892a82634d74891412f82a62f9207acbd51ebe2f3a077c0d717ce113c22f8acb1bc6033407780f397c62f5c5e88b1317a61dbc5e682b704b205449b0800f0116054c09e8be5096e134c87981c117ba4aa4338857107ae16ac2b68bda81df02642c385f481d74bf458940d7889e0346069847e8113003c04584b7011204da048cbdb011b108423d408982b62f8a042c263042a092202cc197179d01265898089011e024402c808b00920b3c80a405980824c72024cbd116262f5c0428bd326822f44589808517a610cc02490e917be10f45ee85991fed012604580491bb62f3c8368058810b022404780911fc1016604784330a6e444c25b84fb1f9e1dd2024c2d90ede2f4a007c0ef17ba01245e7800f088610f45f290e917bd003e0248bcf00b22f3404680d70036022c0078be504c202140758be902fe116c05480d117c2378c81280cd17a22f5c589814521b50346042800f17ca03ac5f4817f01a2098402c8bcd011a035c0798bd1037a0d12079c0eb17d2003c5f280f317a603bc5ee808d00364c1c79b930b16262f5c07a86f50dee3c6c33081f081eb03bc5ee80f317a64c2c00d80eb17d2003c5f28f3717ae03d49838b131e4e15c402c8bcd011a00dc130808501a205fc83c91f325f22f7a07ac0eb17d203cc5e9800f17ca006c12880f517a24c1c79b8b1304aa2f5a07ac08501d62fa40bf800f17ca034413080ef17ba01645e6808d01ae06f400a80f50de103ae0078be5010a03441308049179e03bc5ee8059179a023406b801b011604bc5eb902517c203ac128813117a206f400a8b13262e032c2298f4117be04fc03286f0826302140078be5025e2f5c1308059179a03cc5e980d1011a03bc5ee8575215e4c32075c085001e2f9400d8049179e04bc5eb902517c203bc5ee80f317a615d4068826100b22f3404680eb037a2f4498384d6825f03bc5ee80f317a615d40078be5010a03441308059179a023400d930501d606f45e893070e962c4c05f8be0810b09840798bd301de2f7402c8bcd011a04c404282bf17d215d48578bd9059a0b4c5eb8bd5260a17e43518be10d5a1bdc7bd92e717be39a45ed408584c203cc5e980ef17ba01645e680d7010a4d845eb82cf059204bc5f48bd50d0e15d40e742bf84c201645e6808d01ae0b6c16a8bd917aa0724804413184c2003c5f28049179e01645e6808d01ae14245ef806502620afc5f482db17b207247bf42bf826201245e7800f17ca14245ef84fb04c203cc5e980ef17ba01645e6808d0aea42bc7ca8bd90b720b4c5ea413184c2003c5f28059179a035c042936117ae0b3c164812f17d22f543408701026109860798bd3001e2f940778bdd011612dc130936101a22f5c05382cf059214c45f48bd50aea4204860813084c303bc5ee8059179a12dc0798bd3001e2f94046801b04c206f45e8930706da2c4c5f482bf0e962f84985825722750afe053900e84c301645e684b7001e2f9404680d704c20afc5f4817f06da4d5c7a842bf84c203cc5e9800f17ca01245e780ef17ba01645e68037011a035c00d8575057e3dbc7a88ea51eda3e1c09f930504822f5c00b902507762f841ec8ebb16250afe0078be500922f3c00d808b00ca2f7c22985091f8602a2130c00f17ca01245e7808b014e098403282bf17bd09861308bd7013203cc5e98059179a00dc04680d71ede3d447c3813f06622fa416a8bd51c8e) (ReplayFast.packedGroup 6 0x3dbc7a886571f0e001400990a5009a09045ed83d90ae214cc5ee40178012034c5f08011179a02ac01b8b1300c600345ea812922063a9c5ed865d214900460048037162600440678bd102a2005c0428bd2802f022c0078135001200440678127006e016400b86ed001200440678bd101a62f8409384b7015600dc589800f07b210dc7b991f3077e2fa45ef8571222a2f5415e8671038204ba042d119002101660b784d317b9005e0048011019e2f440698be1024e02ac01b8b13001e022c32b801717a604c43198be309a613245ee8eff07b21ac4993825100a5005e32b80371626095c0048011019e2f440698be1024e02ac01b8b1317c6134c5ee83d902a2014a008c127057e2f5c01d8bd3056e00dc5898255024e12dc02c86570dda3d0c008808501d608f400b83bc810b00dc004800f01164bdc06a401180b2195c5eb803b17a60adc09384b7006e2c4c1ec8be117c603ac267801117c9016601b8b1317ae00ec5e98255001202ac007808b026a04fc02983d91bc603cc5f3403b8012026410485c68023110c3768009015600dc5898035077e0f041ec80111bc609843744009810a00245ee805917c202440048bdd006e2c4c0448bd3007602fc5e681c917b2022c0218ddd17aa03bc32b8f43075102fe05f8127801e022c09e40ef817e01645f0800917ba00dc589808501122f4c12a804f267d02fe0048bdd25d200245ee803b179a072c197403b80762f5402c8be100122f740218085011602fc05482d5262102fe042800917ba01645f0809188b24c4201dc05917c200ec0048bdd010a02245e982b7006e2c4c12a9361006a018c8638f6f0ae23e0c0278bdb06ea0c34988404f805a0f6c027405981de00245ee844b008600dc589808501122f4c12a808b024e02fc6ee8bd500b23e24381405980122f7422580590ae20f341b4809117be2fa40458043024e02fc6ee8bd50b7200ec1f5840f210501660488bdf17d200245ee844b0116010c09380bf1bba2f542dc808917a6081c01d8085056e00dc5898255001e1a8c3528f530e0209ec193847d081e0fb427d817700b1049e0488bdf00ca049c042808917a60adc9b0809117be019401b8b13006a00ec33b870517d200245ee844b0ae20f341b481d2824f00ec042808917a60adc01b8b1304aa4d8475240bf97b2112c04581c9039a2f345f284dd0a6d02460048bdd1a8a15c45f4809117b200245ee866d007602149b0808917a60adc25b90af25ca2f32048c00917ba0df4225803b008602140448bd326c2022c6ee8bd50d5e35142b8908717c6134c94c8bcd03962f9201dcbe3086600ec5f28439265100ee9a48be900122f7426592fb1e3d0026007808b0012023c0484009817e00ec5f08037162602149b0808917a60adc12a80eb01de2fa481483d717b600240938f6917be0236224808c824f04fc007808b096e049c0eb400981122f4c01d8be101d600dc589808504aa0adc11f8f430cae1ab437b80bf26c22f8c007808b0096002497683c117a212dc0b28bcd03962f94226900e82cb056c09b40bf801e022c048c0bf012212dc09e40eb8aea03aa048c165087a110c5ef809117c9059601d8be1010a02245e982b726c20cb4075409180762f842268037162605941eb809082cb00ec5f0808501122f4c15b8037162609549b0913b01d703bc5f440bf810a02245e9803701d500ee1d6808501122f4c15b8037162609549b0808b017e00ec1ec843717d240a42b8816517aa0b54054803f179a08443c980351ede3fac7c381c48423072413c8bd882cb02245e980371626021412a82b7086e4d841ec90290ae202fc5f483ad007605945ec82db042209e40708bcc84f3072c3888be4842302245e9820700c610dc01b8b13010a0adc12a9361006a3c720b2c08917a6081c0318437006e2c4c04282b704aa4d8401a81651e39075e09b8bcc82cb10dc01b8b1307b202140448bd3056e09549b0800f011607245e6823b0d5a3d0c32b847700a6002409f8137096e0592044c08905b22fa4042930f17ce075c5ee858d04be44820ebc25f2242022416c8be9088a0b44053808526c200dc58985710b0209141088bdf011a2f6c016836b07ae075c47a421197d22f541f185b90baa241c0ebc03704b22c4a044c041011602245f08f5b17be08440eb8bdc842302245f080410116405a0ebc08917c24cac0448be1010a003c04580ef17c62fa40eb81c103962f445e6815b0269075e15d836f087a01949b08037162600d4007808b1ede3db40eb93130781075e15d936100ca00dc58980350cee1c140e9c5d908f2103c1f5408997ce02147cd8587262102165eb8be70112074c5e982cb0b1a02120e9c1d317c22f5c0448043006e2c4c04581d717aa084405482cf059a2fa45ec843b0761084615e806303a62f845eb8089006e2c4c01a843308ae0ec42338be483af075c11c8bd683af08445eb41d397ae39c4044c08908fe02245ee81d301162f840eb8bdf04f22f547fe8ffb17a600fc5e6803716263fbc37b866107b22a1c195865105862f641af8b2525a90cae0de81c9065509e60eb8bdf17ba2f84044808b04f23fec5e9427983a600dc5898fef0dea3c6c12b86a283af2f84044808b1ff62f4c5ee81d303ae2fa413c914117a909e621b803716260f6454382bd26d908e6164934283af00dc58982c504ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38da328c61b075a18a4259838908e61bfa2ecc04309de0f2c2fb866d08ae2fec1e791c10d5e0eb42ec8ae10c5214cc30d863d0c93481c37f46478c32173231ec47308de2ada2fbc10b004d17665fd84ef0c363b4436f85d909660e242fb851d149517de5758ae115ba4afc57645d9895610a22e3c63123d917161fb92bc8b4b02c493f41d38c66074a2cec2ad22010a262ad82888b2302b493e458b8c6649622c0c04123e915e63158bb48aef00f4779457388863ea229dc49322e911161628f6885cf1114173453986ea0dfc2594533952a147454e41c38cda43dc21641038b9a174c22c912e8167426405981028187030c872412b838604aa298c2af24ad14a60fc83668a4f0ddc21283a48a270ce404b809920e244a407292e08a130b542e48b7a82b34b7c0ac8dee847f184430c823e8a0f0e5455c4503a4221ccc39a873f0eda468483245018a3a35aa0eac5df077905960ea816489fb47448bb44dd8c46308a26bc5470ac512e62438fd7101214020e7c623039d125e1a8864e82b30564708447b86da119419e44778bb6177c580446787ee0e74217444780be00d4056904a888302b4014804b0cae3d2c0e584bd025910fe8ba84011e3110f61a880690d760a9a0ebc2e303ad0fb63108623151d0fae2a491770e8e15e21f4c5db126a382a1dfc5d30b9a0b542fa43bd93fe17ea1ddc5df02510ee625582b8876f16cc2d8854f23050ec696183d2875313a4071817286e712ac762811e86df0be41a3831086db0b5c1274355891e124473143458e7e1b1c9118564866321f457484ef15b5005621b8014828b05140de8e98865f133c93c432d8a2e3eba195c48d07f643f4259403b8aa2011c82b820b055a00ea126c58704990c361a8834b12f50b360218ef68597188c69442c1831e06540ed850a857f2e7c2098b9c84f32fac657426184c209e449142b9a3560e9a15ac3d307950aae010811c84f727644e8839513a509e648f8261071a2462132c10d15e50986886891e84ab03a48d3424981ca0642120cc0d082a349a11fc3d3079d08f624d84991cc508ee64c85a68423062415581b2840f0094147829505aa43aa0f9c55f008d07c6010823083af177c8858d8083a715641e3859c839f03ec611411b8046046a0e6c9ab08e2263a0e2c4531e6105fe0bf8c45029e2d0a0bfc14302922cc20bbc177192a05245b5417782a2051c5a341659d5e14da0acd2df07b62eaa098c5570aa216aa097c3e71b2a140a094c549204d049e0698e8281eb4a1c64940f389660e2490740ef89164a4a075c4ef194902fe1a8806923c102461c483e3237d023e1c485668117041c6c7408984ea366a042c485072a128202cca3502cd014e0f08536809f0a142e9404da0ae0e6c024c0270abe0a34023c3fb0ba500ee03c8099018e3b3c1484037804e392456c4017885210bc06380788027188c43140118bda17d422a85d2801f02d48f4400d87ea1b7a004c42500f9001e0068017000e003c16182bd17b22f540048bcf036e3d7a004c011179a001c15e8bd500120adc5eb8013006e2c4c00b8bd1028a02ac7f1802d17b6440c5f34013806e2c4c160800700262f6415c82c717ae05fc5f44017800e00240678bd7056a2f5415d8be9056e4c945e9400780222f3400480ab006e2c4c003808f002e00ec0248de2802f01345eb80371626095400b8bd28077001c01b804d0012035401d8bdf17a2011c5ee8011179a2c4c0298bd3009e195c7a58f430cda351425b857126321dd201dc011179a00dc220843f0075013e5e8805317a600445e6803716260514026800901aa2f5c003804717ba02ac025804f000a2f6c73990f70ae212dc3558ea70ee9014e003804717ba002404c909b17cd005e00b8006809b001c0478011179a002405580371626034c5f08049a63a011c5ee843908762f945f48599039d011e0088bcd001200dc21b844508862f846f1803b97d201245f240178412002404c825104922f9c84d8587269e2f72009c2511e11001e003800d80762f4a003c037162600445e6814902b200340088bcd001202ac01b8b13006a2c1c0098bd7000e195c32e865f008e1a7c3628bd105d206f47c086e906a201847ef400782b2002405580371626012c00b8003000d011e7a18f4b00222f3400480371626003c0ff83a91b4603d200bc00900222f340de8bd11bc6072c5f280ab006e2c4c852805317b64c2c5ee907f17c5001e0098bd702b200445e680090156026c01b8b13006a1ba47b78f0f1b26195c7c38007096e014c11e83b30ae24d6a009c011179a002405580371626033c5e881bd1fc100360088bcd001202ac04d8037162600d45ec81c9001a2f5c06980cf17c22f440a2801317a6005c5f34013a6aa003601b8b13001a095402c820917a5003600480ab006e2c4c01a8011179a2f640e4800d1ede3e1c7ab86e90d32195c04d804f17b600ec5e985a51d4a07c411d804d0ae2011c009826520ea2f7425b903e809f00dc589802d009d00365ec8011179a002404a80371626003c0318065000600345ea8bdf041642245ed8059009e195c7a581490cc901660048099006e2c4c1288255048e2f4a027c009015600dc589800f0116013c0258de303e501360088bcd039200240558037162600d4007808b17c2378c0698bd117ae3e1435f8bcf262a3e0200bc0170dd2) (ReplayFast.packedGroup 6 0x1ff434488050ffe188486f901b1d3e0f541ed851f0a2e2d4459680b316351d163b186370e8a1f823b1c62d0fb11d163b5873f240e159a33ec67d14ce3b7c30d8ad9044e1df44b78a61147a22e4517838f0f051a261a4834b114119f61138edf0c362b643be879309de187c33e862d1336293c5118a3312ca22c4236838f20a519f61138edf0c362b643be841f176a19f41a4834b0f0a22541c7889a8cfb2ed41a4834b1bae226a2ddc5bb1dbe0c0c3b18117004e44d403740df8cfa2efc06f8e148b773b7c1818763022e009c29c85ba8c1f3a041af81668b7716ec1b2860e8ce3351c12b8b808c1f045c2dd82af0ce208b476f86190f26089c2d9874506061d8c7708eb30b9e3a042ff84ef083e04fc0b3813d0d1206e438f83890ece11dc6448c3d1a1e183c6a147678c3e319c3b5873f0ace48c445a4671822e48022ddcedf0c3618643c98117045a089c2d987450bfe44841818763004e2b64277841f1dc216ec0f281fd0ce6353c38f83892112173493d84790a5e19c423b88088b77045c113879309de3b7c18186190ec63b841b384c10e3e059c84490190b9a16ec1584745844e3b7c30a822d0b6617fc89087f10e8a026c62a47458fe2045c1138edf0f2608b42d983030ec6009c2778ee100b61fcc260816703f20d72338c671127e24644918937126211b476546718ace3a7c3b3874506963b6c39c88890ce2145c44347f38bae17fc890861b15b2185462a85ed08b611543338bfb1a9e0d9c0f287f3101325244a3891d124e152492747f398ce18a43b987390fe624fc92089408fe731ec2a2851b16791fc676f861b022e0c0c3b1802715b2026417582db05aa0d9c15881fd00f517fe30c86150c36168c2ff8c4c8f9f16cc2d14793822e3b7c30d84ae8f13097c956478586920d2c449476f8b9a174c16a92848ecf3a7c362c34b115916ee16985ba883f3b7c30d8117083e12ca354c38f1bad19f633e92cd175d140e239847114d9107e3b38ee1022e3b7c181861b0ec60c2c09f83890ede0a6411682270f122b642818a81121a29cc53c846d083e159c39f875708f216cc48a8c810c022efc12982790d8a1aa467445039dc2283c3b38ee1022e1d8c76f861b0c2a0c0c3b7878915b208b41668389142228646eb85030c5a145490a8a148edf1d9c7708edf06061d8c3b787850f131f3c0134785822e0e2476f861b1dc22b641cf8a770efa25d45388a8108da22fc30f90528edf045c1c487671dc23b7c181861b0ec61dbc4bd87f3004e29cc56c877d14f2230c3c1c46d00d2107a3b7c1171dc23b7c181861b0ec61dbc3c187f1004d1e0e77081170ec63b7c30d83030ede2b644b8877d11761e061a892528efb045c771877ba49a39523b7c3890f9e42240138ad9142211b4281876f083e14545fd806719051dbe31085670e861d944ae835111551d9e7708a168ec70c0476f476187424362375c0fb0e59003e7ff8bb71c4a383469a800f19891b9e69989ee833f1b9c0cf819d18b91b9e003819b18110e664f986e713f50dae7a2809720850976104825d0d8908567008e1907aa38c2018c41700620f541b582150dd60e62120c2411a691d4e310862315a91d1e031805f00ca305a38fce49096515ce03085728e3b2bdc57f905f15e11c1616c8246875f126c24c802684f302c401783ae83972fac13c8bed082e3302092c125037a4a3c0e58ce28d0710dc21d84351c1d183e0cd80db015e00bc79286830c1d1c0e33083be8dff013c22a8bb88def2e342fc8bbe8deb37245e446f3850a0ac2378c1c92212441a19bc1d9066e4b3a377ca89155e0e4455e40ad815a44ea373c52513e9179676785e518d11b8e7028d850b7237da335c66b1d251b860e081cb192d1b1602d8099048d1afe4d7923713611aee2ae84030ba91ade1a889728d6b365c61b829d1b811ab601780b1053a0eba355c0a3012e0bd21d7c0db033e0eba1d6d2cf075a02742e28e588d530c54113901900ba016c04b8ee90cf11a9630e831501d2464234fc2851f711a4e247849115991a4603c842c8d171524832468187f61b7a33dc51b132119de310893a8ceb11c430046738192016a338c8c51b0e2322335cfb7218519862f586de8cbf086c0134651815a3f4a324c09f216101161c6846d07c2361c2538045216d176626786891ab5139e27284e706fa114475645bb8c2a186c9b244c181da4cea1d6c0f103290cc61a3873a81e70834277866d238218642e685d909de010c2fb813f066213042dd86af0cda186c1d68a57152e18a40798ae31da22acc23786488b7713045728fad153113061d6862d0912149426045b7891218b428b84c189821c847f24331893e0eb42db833115562bf424485170c62130438f8735148916de33683cb08ae2fec35782f7075a294424485b715c218c432884c115761c747688af70c42455a2dbc66d0d5e0f2c22b8a510912029c8e083ad0a2e18c432884c10e3e1cd42db8ed1148a2a322dbc0430b6e396450345b785ee0eb402185b724960a5a2dbc4890a2e130438e87250ec639142db85bb1b3d194624492351dd5191e238882e8bb3176427783cb0cda115c5fd91c10ca22a845fd864722c22a7a328c5d909de0f2c336845717f60f3c8e0865115de1b7c5fd916115d9194627780430bee176433683cb08ae2fec8e086af0c8e194457a84730bb6)) (q (ReplayFast.packedGroup 6 0x1ce42b3834d071209ec4e989d70bca12e44ea49b1929a18a44d886370c3e1db44af8497115926c631486370a0a3bbc08c8a21145218a43b5873f0aca18247fc8eee935f125444a499185fe3b04777897381ca04724a6ca290c5226bc51486290a0a264428289730c3e1d9432a894d143e434c5134973945218a44b989af940228b24b9ca2912e614124c8c6371322266c515497392e626bc456834f136d26be14282ff044e3bbc64592d1127e1f44124855d0806013a4b9c62912e628ac4c8863693370a146e68ccb0bd217ac31d866907f21ffa4c8d1c90ed5263e2ed90d2930711c4829497b8cd21ffa4b9c28519962ab42f485eb0cd22bec05449718d2612ba4a6c5d70bbe176c5158ccb145924de1a491ba8a6714cc28d8525152d1b1603b81b28a0b28bc6798505141e1b141a4834712be26dc08c8937071228a43d6cc670ed61cfc2b34505945e33cc3628a2f0a0a283c5148a2118ce1dac39f834919fa0e244a6895f00ee415c7ed8a2c8bcb3b3c2f287ad0c2e113c7b84505945e33cc28286c58d8a283a282ca2f19e628bc5148c670ed61c9438a8a21141e28944a68cfd0692121c7eb838912be03dc282494d9442255450f49498bd217ac0544941871203dc663411785e60bb405440b3822e02cc2dd493f90760c7447b493b822224e62458894926f12cc248848f0442009a49ac14902862cd2498c1810ff1248e0e58149013b02746928411082e2c7215fc2bf0369247e5e2814919a5246693a83a483eb05bc0b581f5027924360ec925a883f0d3c1a8894c8037006c20f471f80361c7a47ac01b226116ee00d85ba9193006c779469380361a4a352c01b0d49197e00d865e8bef006c2fb41038036040a1aac01b06a910fe00d843e847b006c11e41c58036071212ac01b04a9231600d8af2912b006c57c426580360992449c01b1df5222600d8f5a910f006c8c84037803600da431c01b1839202600d916c900b006c92342438036090a400c01b17e91ffe00d90a08ff3006c8da47f7803649723fac01b22a91fce00d914c83f7006c0fd453b803614ea3f6c01b21111f9e00d91428fcb006c76e4669803619a23f0c01b19511f7600d8e588fb7006c92547d98036408a3ebc01b23891f4e00d8ddc8e97006c3a547d1803639f23e1c01b1cc51ee600d8e648153006c05440278036009a3dac01b1c911ece00d8e4a8f572a343cc87ab15451eb61fd923b1d9d1eae2388dfa8f4f26dc3d2c31b1075141603b91bf036a0f8c2824049873601223d1c2852412013a026c01b00991e763ce833919351e8622d903c8f3b0fec02385d10aae1c4202bcc692272185c1fd804700ae143a3ccca9310022a921d7c01b075e48e4013404980360e9464d818d00911d7e30e86638036198a3a2c3e30ea1192600d8acc876f1d7c86942bfa2ce06da0c9c39b0959048619c8192815b006c72f40a19dce18da04ec2bf163101061eb8d56803f2d240a88c968037006c00f80a1013a034402087d0813b0d9400d4045828e09ca01fc149028e2db201ec2c50159007e6fa86490fae007c022801b007a09a43d5403d8fba11cc04e801f0c5218dc3b987390ed61c5400d803f007a151429e81e50a2a059c3f980f7094609a424183b6813f0d940b3409d803601143d98269003d010e24284dc803f1fb400f801b007a00fc1b2816c803f02743a2801b008a0284021803d003e37d4277809f0f4e08ac1d380d101bd027e00d80450f561e8c17787b504560d4492987f8813b0274278809f0fba1f5c3cc862902421f423ccc03f007a03dc0b381fd0f3902763248df48037429c00d409586ba0d9a00dc01b012a37d432487d1007e00f43cc90bb02fd02563f6801b1bea19243e880950f320c6c3e140958c92027404a8119040601063cc90bb2155006e021803d0fda010407b801b09e21e843fa915d0fed006e3e88043007a006c3d0c15919b6443a00dc7ed0c521fb4020801b09f21d1430f80450f421eb43d282270c6e1ee495a876a8f431fb4020801b0fba03dc021803d0c6e04843b586330e2a129c1c480df0b6208ac2d54121808600fc7808ff30a2a438200dc0f70036048408f809f03fa0d9c31483530c6e1dac3b487151c9e1f5c021803f0946120c64784ec8f2b18246bf40418fa201143d38795007a00fc0b381fd03ca05ac27887dd0fda01041378cdb0fa61e7418a87f30a2a18a463d479d8f8645243d04795808a010c020803f007a13e462387950f3a09bc66d81588fa7010c01e8c6b18e631bc1eb8b30808b01143f646b384ae2e22022c6b30fca011425b84f10c5a260c07b91ef0fad01163ec87e50d661f743eb83190f861f441288043007e18a4633876b0ee21dcc38a86fd0e7201143e992550a2a146c86887f30fb60c542498c6901ee13b43f384a70c663f641c487e10ffb16c42b746b39ade1f943ec864989de19246f84437886e1aca3f9c043007e433a3f8c2571ae512e628d84b88fcb1fb418e87988f270f5c6954745807e00f40fe87448f071214803477d84b2352a3b3c1190965101627d8404896b046425a476387123522324c1170c911d1608981668cfb4a7c5c345779ee2185c634451f83fe316a20fc61b075e03ce1468342816704fc24f8edf083e1e4c113861b0c2a0c0c277867d159a15dc079803f012a02743f287dd02ce01e433c81e50e8a) (ReplayFast.packedGroup 6 0x31040bf404b8bf22c0c328804b005a309a5c6cd831b4e169458f4b6b976e2e042dc8bca8bf32eec5c585f9178d2d1e60483d918092cf60578b1e883b11cc20e4541960619447f8800688d7185c309854081a7034c2354b2d9c8236742dc8e2c964b387c58ec3d91c712c5e70f8e0d0b72362a589c831077b176c1de4b0d89562c1e1cd8964960311e457dc693095a12bc1cd81110c912be671f8dc50bf238c22adc6190ab2156a576c86f0f0621e256cc859105a0a6c42b4ad7872247748344ad3814e3df2567c1e100a6029c1ae441d883a1802566ce8506292b1e16785f089fb2b3c5638ad715a6147427e4a1b890a0d2c26e475987221d648af4a199d5e4632509c3a1144d28461d0913523721c7c11180790136031c2068ed0933f40c4593886b04160ddc3f687f5188646ba208c411082e30ba02cd01900b106960d28bb4932f284c50c8955142126164dd895513711f364c68997133e1f344c249ad88e2434c629912d0c02499c15d81c11e71267633c8acc82bf13bc0af49798bb62fba4b8c54b1e4525b689287c292cb1f7418a4873891a21cc87f48e391c60c524b1c39d1eb124f62a792c691ab3fd41cf87e491a7089417f8eef12e63af2467cf0924e22e1a3c7cb270fda21aa335c11900dd179e4b18fd712cd16ee2ed893d22b248cc3c785fa827304e409d8dbd24be03b401080a30bcd0d162a7866a83b30d341a24015816a0052059c5bb016504860ec81208ea7187c3a948bf891e2b62458c2991b65225e27d9296887f0d4c638441f892610fa133c5a9152907d63ec8ae30ab207d4319841f078e099c115811303fa225c134878906ce0b6c486835c912f07f420f8ae30b16074c1229119234a0252133c7d903ea107c67988d5112d07d63ec8ae3004623544588d63022607f427881f502d2099c260836691631f6467988d51162225e113889f0d6e225c115889a9163089c777822b116203dc31b876b0e2a233c50088d1117e0d444c248cf919e234c3968351133922fe38a88d1117e0d4482e899691ab08ac05948c1878e22f627c81728fb31f6411388bd19e6230446a8897045625ac1a48a1891ab258c1a48a12918325b41a48a1a917b23043ec822702323fd4576822b062a1a4c55e84af0a720ddc93b8e550c2a186485484f7141214540ed8971032d225e2b088d50a091ade44b834b0d6d225e45e8349112d22c6316896506a222c24aed265235a04e2460ccf3044e1f644ae489f913e0d441a488c092bb25741a88349115525764ae834b1121227e4bc834b113d1f66113801d0fb122fe4d6835111b91f6667982650c5218dc3b5873f044e264477782ff1d8229dc1248693043a08ac13d84f7095a1f641c48bfb0ace145478088be91ab3f64302900691a3234439688d495eb0e1c30985a2932b18cc30c89950fb92bce6fd8da90bf2380a577c44f08f92bb63498ad91579156e2ad8a889353023c7fa493b85fe24ec7774995878e169a4bac493112925c6295926104be08ea471c61b15b21f7246cc11912e1220e6cd902f1ae91ab63568dc490ff21fc441835111c522fe46c83511351226e44d88bf06a225d244dc3490696226a467c99506a2233a575c227003920f618d883c9083210418d89c095cb07f402c4183812e060a571c7f700421922570c2af1b21298e88b81dd02d9229e453835112b1234e467872d11a528e60b780e302d902b611080ac8317062c51c850f0c36449a51cc18b0a2123a63e88eee911b17bc137462b911a23a40348924834331240d08c0119ad0696302862b034a28e48fe8a62944f185c513886295bb0cdc0ec8acd9aaa0c52565cacb06920d1c4a54acb92ba0d344da4abd843a02b63ee80ad06292ae6839883c956f0e548294ab3862a07c408e47b381460a4455045418a821eca557c1f902d92a861ad8b8692ef06143fa83630361211618d8844913b22744bb4a9f814e091a54ec0a707952a5e08c9135095e12443e1494d8a2a253254ac54f23111dee77181150ef52a3e3ee8a898bca0c524ecc8ed06362042296c48b0a1614444ec852d259d16ee11585ba950f46941ae4a7781460d6c52f487f86960d2443f4a7186a24752536c099048a262a20fc2ff1dde087408488c5083d295e1cf87e0949f039c08e41fb83f606da525c491146925de4ac834906a2273c00e88a6913b0d341a3834f12ee007444e4a4586a20b2a51ac21f004d28ce40a8923121d28ae6e88aca944f043c2594a2598722f0c6688bbd1a15288e61c8d0b033a34fa173c86905cd288603d82b085cf342c70b8e291ae6370c6cc8e3d251e0b9a2aad18107421d842b785550bed285627780ee8cd7154c3354a0f80ce0ac2504c48b09d9060e0fb818320b527fe2498f0293eb08642e849f3891a43f2117c097045d279e0ff81b093b3123430e49d3a3c61e2a4e8c7b5095e12b41cd85f6936314dc0ed8510929b0f8c5fd47a781ca06522f2c111004d073e24281ce8973043c38f42659dde0bfc10e822704aa107c44a82650aae04440848990883f09548c1427b929a257c514827b141228b213dc9b10f4e2534282827b097222b420f8cf2897307f408a8ee3215a06dc0d88dbd0a6606140b39187006e394c182828d23c909ee4d8894d0c5209ec456841f176909ee4d887a7129a257c514862903fa18dc30f876b0ee61cfc38a87250e76))) (q (q (ReplayFast.packedGroup 6 0x212a173c2e70b22012c044856d00f2089411688d3052a16c42a784f512ba286475781650da2091c2f9875d062a311c30d8615060624fc2d391f915e619b42868b7f10d20f6c717475d949e16243ae46d181321b42173c591009602242b68079044a08b446982950b62153c27a895d01ea0d9c7848add150e2b4c567880d05ce0c545ff86150102169c336801685cf0474527802301d246a42c48f2905cd20ae56993631e1611fa2c8c04b011201e411688d30b211d760ac893e8b232f642c846d18146080a2c8c4f512ba03d44068629176a0d441a5882a80f301e42c88659827e0c2c740825d09e235d46e2825310ce089c32c83671d563bbc86688828cb33afc4414591809601e4740826b0ce60d9c1a991588b1b0d9c21fc4f114c5063e3148bb50c6e431435b40cb863e40bc3668b3920922d3a03cc13f0616032c11684f1031e10fc1008079178a0d946e2825906bd0b7611684dc847b25b423c418f89e2032c112822d0456012c2b6856b0b6216440fc82010cb21a841b186290c6e1dac0c785850b12163411e82ff07a61fda11ed0cd05ba1fdc1e280a8831f1d34112815922c2145429987f7047a008c1c3850d07c619e40c78da50b811a86100807908f249cc8c6465986ca1646278843f019513765318bd706cd032e09f804b06160224065820109e208e4128822700f20d7e7df835e847313c45e2813f06160d946e282590472407c88088828473371405b8259027e0c2c14c82210b2235d415b82e90d861b4418f40cb8096022409f80cb03ea0874278816d09ba2f1411c8d4089bb09bc1b68366847309447d58c3b04e636f468640cb89e2012c044813f06162f140659101203e07766cd8d7504ae40ba065ca3903ba0a640258089178a04fc7d582a91876366c03683a707562f4c1ba840f1c563ed406585b9221e1a8471f40cb874e44642d2406d98762f1426e8e010cb23974036875d1c62103c23c40898b5607d42d9404b809608e427a895d019608b411588d300ba433448f80888f07029c1678c3e811320cc044884c819708e427a804b01963d1474080cd1ba22be2065c2390196257427a804b123d032e065885c847308e4115804b09e21e0c433c67300b63a0404d80cd06ce4a2457c478389e208e4112822b009608b421f81e506ca219c3c18d4e90cf24bc447891d11d6250c311835122fd1e0e2788591848e0b6412380a7231a2be221fc1dd045608b45eb4239827e0c2c11c8251064a1b4c32e86d10d86089c02584f1087e080403c87831d563a0477790cd0b211e0e2788251027e0d7a376c2ed04b602a41e285a101ae443a21fc4f1027e0c2c11c8251064a1b443618227009610fc7c78e8106ce3afc2c845a587560ddc1ba842d145616822c8cc3b1b3616946e2443f89e20774278813f061608e412883250da619740258fab06bf2f143288c3a8473012c2c881f9040219cc2788bc50472371412c892f126624743c1894684730d7c11c8b871bd6366c4ce8d0d1b6a10fc5398a7d0f062a022c8c04b0b22016c740809b019a0d9c94484f115f11646025859106ce13c45e88bc51b8a03dc12c892f123a2b5c4a34591809616422fcc23105ea0094107809b1ba230fa2c8d119027e0c2c2788bc51aea2f5c12b82a9110513762788e0118762f1495385911c6244fc1e5c44b01a107367578a190795012e0e68269045609ac113804b132213744ae81e509ea1d4c5898eaf077a032c623811d00460e9c1e5c3cb02b1137627a850512ba03d4065caed10cd012e0e6822b0b5615c4113875304d609a4128830b027e0c9427886cd0da61bb432e80cb03ba07940fc820100f20ef4025900b074e0ddc0118379027a05ac189857d0bf219446178c331fde30aa025c04b0b0a05621deca9b118e261c5388aa283bb05bc0b6836703ba0dc2065c1cd09e209ac113822b0b56117c9b18a2b222e4634053844b08922b8c2ac87890c2618541c38315071203dc1b18a5f0a0a032c9288ad481972b5c44d82ca812b026404b80cb012907362d98a1b00ba40642d8854f0ce6016c740864d04ba15b4116822506ce026404b809b06a61fdc944843100460d7417f8eef17ba03dc2d38627039a0ef454d88c709ba2a4a1dece43077907360e683bc97b3033c10180a305e9286e2d9822d17b22f6c46985b312ba2c4c2b68a1a9627117c50c836706a62c4a5edc5b30ada16c42788bdb044a08b42b68bdf062a05bc0b5830303f204f25efc0f7062604245ee81591536231c549898709bb12141a884dc97bb162415ac3d31d420ad25edc4f1045a11e49b191170402463403c927297b316cc116856d02ea2f64469895d143713d42d885b30a9e286c6238848943713d407b811d01ce16240ac8a9b118e2a4c50d8a7297b316cc11684f106ca2f5e355911697ab231c2998a2282eb16cc1168175014e0342338c67116d52f4e3f68377044a0e9a5bac2571ac20f646b8467184ae19c46bc85b91ad12dc612b8d7896df2dbc5ba4a8785b62a1a373c6e71fb52dbe5b783d516e12f4618a84c102cd2f3e1928fbd0a812f3612b804180820f6c1ec8d52808301046ae4b1b805600a40034b1996322c7c1ea8b1a96ff2dfc5e385b917652ef60a48a53173f0f6c1eb8cb8968f0c94369865d21de19445a34b9d973a1974369832502fe053c0a48c40973b2c0c2a08ff10292) (ReplayFast.packedGroup 6 0xadc2b941c787b233ec65d8e171b62071c81c413b9b7e2eec6648e111a0a38bc15b8b030ae500c609d805d027600c409f90190ce63a0412e805b019a08bc27880399c7640b461d8dc51c6235d46a081c10872017c15b80390cb100c62d985b1005a17842b88561027604fc80c86731d02097402d864d044a15b43fb8097045e13c4011813d02d20ebc07b8249006219442998c291b8500c62108435087e00c415b851907aa33ec6188cba8a3333dc6188cb2887f36fc6648d05056e30c221ac43504a600c660f8da9006236c221ac2531b7d10866af8d5907aa35b216ec5872202198c4b690f884732f2412b8d76827704ec21a82391dde04740728363223508e621a82dd02760bfc016820103f23bbc08481610cc608e4112817d0d4a2f4c2108c7d051602a42f4863484730b7411c8435886a04ec27a88cf1dde257407b811d01ea039488d83530a3110d621a843e8d5f221448888e5121e188c21e443f827600b494f843f170d1ab600885ce8d1b2e845dd8bab00622c822f0c66d0b0a31f216ec13b1dde03dc16e895d023a233c072911b06c60d4c27a80f50a330d84036881b1032359c40f42dd8b6216cc2b5822502760bfc01687f70bc20a2c16e820103f202a42f484dd87fe173221ac22d09e213720eecba321ce2eb209dc13b03ba13c401684350a3208b4112868d084305f42a88f671f7219b4964845507f61084747910f0a6638ea067c0cf2345146609d843509e22f142c4851904b2095c6e291191ae914664138813101620841a59252886b04ec0ee84f1005a07e42d28109086a08b4112817d17a63d9c63e82d5051d10d60ee813b04710776278843512ba03d409d8bc51a8207741b38dc506a62b7412c8d0d103e206c40c814b1acd07761858eb32232077221ac58d09e228e409d802d1d6610d42a8896d0d5910d60b78a3909ba3acc11082eb05e210d42c38e7b0022157475044358b0e0c4c21a85e90a3211fc88785048d5b34647b345878cc6173a192c0df0a0904ee09d84f10b6608b4112802d026216c41b2832512ba161c2e7868d8da20a3a2c3c5870b0601b4527887f188e209c8f38818864b04ec27885b30ada08b4112802d0b620d940fc87f70b4a03dc189804b0bc23624103806d08f20c922f0cf671f720e0c2be413b85ba04ec2d9856d045a089427a802d12ba0d9c07a8ed51e1220ac7b3806d0cda056440a413b85ba00b475984f50b6616c40988175045a15b47b38fb921f60bd43368583012e0564527813b166620ea16ec4f105ba16ca21ac5570fa20e0c2e9432582b2194200ac0151ffe178421a8e34802b02bc12b8d711ac235dc68b8ca1097a0052057cb7917022db45918b490dea0af40578db880532dd45a38325000a00a43668f4b1db62fcc3468c2c8cbb3a6c30e88c90aa608c2328c9131222457448e431f84ae40bc18f86d30cba194460a83db18311a862b681948cb302bc7ea4417882e166e2ba86ee80db01b41298257171501b65bb82591a9901465bb8d5f07b235b201fcf1f070d00b6036802d007e257427a8050807f01b402e802d80da1964036826b00da16cc2d8854f203213c40168e8104ba19cc02d864d044a08b42b680990136025451684310be63bbc02580f70b4e189c579803f0c3e18dc3b5876d0e2a1f3424b88d0807f2b6c1c68ac4803f00fc00f406d80da1a844ae802d0b3613cc2c48cd310b621b443a887d0c5a11cc78081f51c6212f42c890f71c311a8601684f100da166c11582270d42089c09f825106160bfc53b8ec1222e42441af46a18ea6227c2828cf30efe2ba456d916f15f901060208b6e8b3701b41158089005a2bfc5748adb0eb22aaa27ec92d20ba2512036c02d00da13c427e88470b13257448f44fd805a16cc116806d09e228b44ae88d309fa311c42344fd8b6216cc2b5856d023a293c0118589039a05640ba82b590560d9a036c06d09e200b427e84dd03f2169418981090d42089411e8a2d221e0ad42cac23f140615ba15ac54f221e0ad42cd85950ade0dd47508c3e8d4313c403684dd047213f6278806d09ba07e427e85a5a36205aa27ec4f100da16cc2d884dd0ada089401680f700961a840ac8a9915224574555406d80da13c4016822d0b6608e40b780f70bda16cc71f84770c5218dc3b58715154e16441c484a709f901b6278822d0b6608e40b78299027e16347d591190fa216940364427904a248c49242e7908e248c51d419594b20e9a09cc8df15b629144d94079845a16ca025c31302122f72016c07909ea00b4025895d00a30944185825d04d60874113901d1a82334c4c88295028e220a025c07900ba00b6025807909ea0c2c173813904a207d44ae891f005a280c115821d044e0eac1d3899115b217140118295221e04740ca8d9b1106109c6428d0d12561ab461d402d89ea2f14700802d0b223efc02845919c022f148ce83db180638c2252c3a308f20b261ba910e827301e435b822500960b9c11686af0c5213d431b876b0eda1c5409c8d9b0eba45642528590827349c409c829105921b447d8475d8eba443c3368e2b0b720dd48e08e3e8ebb20fc5158e2b0dd716e471f46af80961adc03c84f505ce24fc7008bc5233a0f6c7188479224a1aba35bc2e7009601e427a895d123e18a4500884285cf012c044822b05cd164630f864f0f0a1adc45d8a6f0dd6)) (q (ReplayFast.packedGroup 6 0x16cc09885b106aa08942f08a8f070e0fe420183e301020b9c2d985b10bc215c41aa8561026213dc23c804b02b21a34148831301ea15f4067806d00790b9e938824d1f710a46427885510a2191c429423f9cd2443a0e7c02d09560444116822108461fb423c83a5178a198c1ba90c9009e27cc2d041c787fa02a2069ca53173e034a0c8cbbd063d059649f8a2e826f19c417340d3a1aa2cfa058c0b10ce228ca058ca8b1246216a028c02d00a21044058822b160216ac2588bc50b12280c86440b1882200b40598051039e0c2c2d884b1140618f42d881f10b12440480f8bc51aea443c12b9363026e163a028c1cf005a02cc20880d3045608743ec8b01052201444ae8a8f06ea443c0584051839e034c115802d01661f64208895d00a202c628c8aa5118e2a6c4c38aa3250e18845384051852200b4069821d01662a3c1ba81cf08222bec040895d07122c0411f822b0fb209441858051062a311c5ce82f710de21e443e8b05168a2eac25f84bb12e1014601680b30822034c3ec8b010522087412f8a8f06ea0ddc1158afb24ee073c040855b0d26257411f825106261a942be862700a22fec0b2836701ea0d4c43c89a710f9014602881cf0a5e12f405887a70f660642058c52f00a2071c058814919910a46016841101a61a4c256423f843a0944059830b05da096c1348291047d0736887836501ea1462069c02d016610440e780d3039a18f418585b3203e44046a7823f92ba163a0e6c411039e034c0e68225047d07360168d4901660c2c2d98231203e44042d08d4f004a07344ae80f51105034e0e7802d0ab6034c2fc863d844a0e7c54745f98b6608c480f80250f0617e2069c02d039e156c7d584111a92194431e80d30ade1932328c411005a073c7d5804b0c7a3524069864d044a158418981110ae244645ee81590d1a14bc29987f111ed19362d98231203e168406f8025153a17e231ecd49095a123c8dc45ad8082094c5e68b851b4e0f545c145a5895601ba2cdc479221d109e213859b124623e22cdc81f102e48bc40e45918da20d9a2c7c91f1105073e0e78221045a00b411385ad082212c45018589221e13d423c45898bda2a9c71f44f587362a3a258cd490b22168220bc4110959073e0e7841684f309e412986b284f3318c6088d4b04f2339a0e7c221045a00b411384110b66073c2588315059a17fa258c221045a02cc21183a506ea2574887891f0a31108e1cd85e4839f11e487b8a2b039d105e110823e882300b4150c0b309ed08fe01680b309ee20120e7c39b189a2a22025cfe9096100c631e847313ed00b60258031005a3a0412e826b045608741138f8f039e3d1480e84230132025c04d80cd06ce13d4218823f0cda0a842fa8d75187638c47008e19082e38fa150c55714ca447c1ae8509062a25cc1a1423f809600c40e78f45019a089c7c7802d04560874211843104d613d404d809904ba0a8411f85f51aea38c47008e191c7e10442cd42a18096073c7a280311d024074117826b09ea0d9c0668097013200b4113822b043a108c7c785570dbe174c1ae8db71dde143c08e858f042a09ec5ea41cf809600c41138f8f045609ac740802d09e2073c2c483ab05422b8c20185a18a6616362978e3a854311e46e28c3b1c623804208897d151a18a41508bb48b1301541f684f3885a10861fc8ae2839f3a04278826b0456073c2108479075638c470083d51c323c7c57c442184d608ac278805507da4b2c7188e0108560f543368e1887db11fc22790eb15c5073e74084f104d6015409f8227043a08ac12e82510616155c57181cf07560fb4532850911050fb62ab8af5078a0d7c294810286bf19a421041cf8aae0fe487586610ba62524147835b0a51012e02581cf006208ac113802d043a108c1af83ed0b1a13cc2d585888b1b216440788571d3a20b225ecbab168a2f1c5e18bb3097a111201ec58d029232ec66a803d17e116360a48c9e88470eac1d3837721d6008c2ae85d305aa108a1afc02d039e08fc1af84f302b108fe3368f1f047e1732279c04b09e90d7e018822b039e300c02584f30b5646720e7c04b006200b4115821d044e16341af827b10ba231c54d8a93130e0d440e7458d8aae0e9c1bb85d300461984211c28f023a3bba1afc4230062012c27a802d06be056433685a10b1a09ba2d0c5850dbd16360ac825f0b322be223ecaa5118e2a4c4c38ab71519108e0188227009613d4016855704560d7c4ae8a1908f20d9c07a882b101a3bbc527811d0c26008c07283a71936005c211852f08f915ce33691c10ba90d7e018804b04a20c2c7d5826909ea16241af451984f6217223ec869144510fe3f685d2809700c4016804b087e09bc2c6820103f22b8c011847d111a119416c858688fb252412286df07fe02a221fc04b006208ac01684f1087e07e4571813b08fa12a613d8a2e88fb0bcc88786ed1406164221fc4f100620bb40258227045600b40b68a3906c2445c6de866326c6446c2828ea9221e10d633685d2877b11f42548777089e168209dc47901ae43aa025c031044e0874115802d04d21d4c2d584f1027616340f2820103f216940258ae3129243ac1d5815904f60ef2210ced50ba504ee01884f1045616ac016847926c6445c1008ae3129243aa058c0b10a662892058c0510276071c5ab8bab16422e2c5a28bc30162) (q (ReplayFast.packedGroup 6 0x3bbc0ba825f1b1209140e980df0fda18ea0bac3150606186430a8eef091602cc4ca8b630fda14b40ba83670ede1b442f941758fba0c0c8358174856f01141898111016600b41158939043a02de2d5823e808b02cc01680b701360294757836715a63c2417f8eef00f6410c49d85b11a9e0adc11682211442179459783c3008a12ac1de42b78222122c32e85730c220f0c96e87c3227902de23c802d0afa3bbc18a83010b1a0a6411685b30a0a2a3c2c891211a9e060c6e08d71177e320415b80b71fba3fc22c8c3c70bfd163618a83030b1a16c42b58a59079a111a2c6c315005a122c2c485ff059a12ca2c4c02d091616cc2b684b28afb0c4c0888479005a15f411682210b6624e42f291211a9e02e40c18e310956456c1de457d822200b424589390cba16c43088573079a0dd42b78a588ae716c4223856ba3021f0a223ca8507790b160c883150c3618547d141919e5e3a1c27240d98c6623142d340cb80820644065409d882e072c04e8b1b01b10af659686e1057a111c606936b17e50af616282bd1b41156679791ad02690b2616483a689bf137c299c4f9052113d62d9816889bf122c3b342e585ca008c20544bf9c561bac6cd44bd895646ca21ec27b154a231c54689870c4210f225dc09d143d0bd6053809b05e90a9e1a88069054d12d63198eb50751129669d83d91a5d0f5e887907d0521012e252804b07ae0f6c6e944a59b9e2e3c1ec8dca8887247448d887f0af1014e0298b488873209c8c9882287fb155c14e419d844a153c14e416988f205a2003cbf9162a0f5c5fb800707fa06746254169875605a214ed133135e009a082cb89163e0a745be40d981b204148064437888610e45d4443596562cc220bcc7725b231b21fecc5707ae31621e2cbb90cfa1bfc7fb43bd8b5e11e406f84a8863f155c963403d807a209a150c183177e379c6e08c81199a31e46b8418388e611bc49041758c2a26541e39113141105a61488416817309ec48e4045978a334c6a08c3b008a3432016c0b9005a05d40b48113021a04647358183012610c40f9cbd3085905a605c802d062a3a0418181f306ce06dc99d8169012507ce0fe901c830705d405c802d0226043408c8eab00ba39ac0498f4505e60d9c0d9822b030600b405c8f45157a009404c8097044e36dc115826b02ea0d7418f8aeb042a198c21a40b9817205d615084f0817300b405c81f302ea0e743f24175878a02e401681f306aa0e9c1bb837506f210440ba8519077a443a1e2c02d082225740ba891e877b4d8c33f8e3b0a1621a21aac119160d07ce01680b903062a5c0ba8411094a06be115816483070eac83d81190f6a12ba0bac0b90ada05d40168411017216cc2d58abd044e06bc0c1837b06f2008c01290eb087e15f417f8206835f16cc01680b9082205d42d5895d15f62af41bc8377250e03d462381a9035e03dc18985110afa43ac044842d08be296c5248e8d14c1060e044884882eb00b405c856d0b6623641d540b987fa02e401684110fca008c115823d0522059205cc02d082200b40ba83fd12ba1f9411585b10ae2060c2148f590cda14bc0ac85331c5e2f0c6688dff1c2e02e40a4843683070ff4016822d0fca08ac2d88023004a25740ba816502b219b41bf8bdd078a0c4c62381f3030614dc285417587fa00b423c84bb26c608b43f2822b0ad605d42d883bd003a20ac1aa8367085e0e1c0d78fe887fb0ff401684b5097a0a4418fc50504f60c7c593801d1d9e168225ec02d07fa12ec8ce84a8897711e4336844b085e12c6039847e87fb00b41fe841182264a8a1fec5b3005a2af41fe841108522c9c33683f902b20074282441187fa16ac2d9802d157a1564011802512ba12d4208841784f60c7a208c5ab02b219b42c28bdd0b9a0c4c0448c471c863bd443e43fd8b5616cc0168abd096a117c23c9363044e0ef400e8089149229845338a510a0a0e444f143bd87f243ac217807312910d569b1847900460fdc69183f1032e466a18fc4790f550a467008e3107b62f120ebca8d08e22a8a0e7c89f1402226a0e6c2ff1d7a1ecc1244053999a0f6c65a4051923a2aac4c38a8d118e0b8c03485db1841012e5c883d5172900f68ac8824806309ec48e8987154a075c554402d805a02cc01e805d0d2613dc2578111006200943244031805a02cc01e8f45012e017417980c90d2613dc257811115f612b404d836700a6033404c8a8f21160e7c5fd824906ba0bfc113834304d609c41488e3b1c6211bc018403d807a073c016804b043a096c0e6826f044e01440598693151e157411f8a6d04ee0bfc26f86de852309ec4c38aa5151a231c31080be84ef3aa42e9425b86ee2a3a0e6c03d05e60bb412d821d0456012c0e7802d01662574547802306ea0e6c0e6827705fe18d44434277807a00b4028821d151e157475985d2839b02cc88f83bd062a12ac0e6423f84de22341b6859083e714bc03c88691c5d073e016803d05421a4c257804b007a00b4028822b043a2a3c1bb86930b560c4c2be86de80f311cc237885e809700f40168693082d00f6028802d007a012c03c863d0b4a2a140f88a59046244040f986630ba615cc11f85a080f300b401e804b00a208840e782a109ea340418a84790b420b34887404b807a00b4059895d01660a846a4891f10d2163201ec277005a02cc4ae805100f2) (ReplayFast.packedGroup 6 0x4b74269831300a624d4065809d10c1032e30f8c670ed61dc432a860108e611bc459923114e902ae019800705de11e405580cb04561d4c1d580df04f6075c23e40cb806609a400340b182ea13b2055c033000e11e40598269045602ac18a84a901be12f488740ab800e00cc1768269043a2a3c011822b223200b424580b305de094423c861505fe0c4c942850501be1fb4160836106ca01ec63a84a5029e052c03c8d0680f72e045bc8b5920662e6200ac007006611e40168265002a0f1c03d8269045608741d585050fee14ca03dc55b258e0c0c3244015800e00b4132803308f20054134822b00330eac1924015800e00cc016855b258e0c0c88c82690485001e0198019000e16c400a8eef062a186418180ab059a15bc7778315059a16c423c802d008a01ec28282910fba134c1e1816703f21fe2055ceb31f56448c2d882df015608b417a87fd17a63d9c56380b10d5e19c451640b18b6211e40258b750ce22efc5db8baf16462f2c5bc84130aea2b0a025c5b108f2060c61b8d971c4a02c471c40158066001c89185b100320b7c23c802d06263eac00a8d450096042406582f500f6218c3e192dd1cf60dd41eb8c7d0d5e12ec5538b70819700b4110909d07a60f0c3fc84d109c22aba025c11d008a08b401182f5079900567d58313224616c416f804b021202ac112822d05ea218c3dc861d1cf6034c5e98c7d149a005406586ae802b1d1c09f85b108f2443c0b08e57099a00542d8847903060ada069c0ab0b6211e40be80df0556032e5538b71179502ae1d583bc809711e427c91b302b20592003c019006600b4319804b062a446430d861906060c0412580070b3e17fc1678459013e05ac32d816e813f00b4269809e800f0c5430d802d0c660c0c180824b027e3eac88c857105be11e425b830b0b6615b411689950fee16142308369012e02ac100867902ce054c00386af115a00be58a82570341001e00380cb179a2d8421a81dd163207040f78437005e1a747928f6d01b60f045a840cb800e2202025c02d0096153c1898225053902de1e387dc816316e4315404b805a18cc00c803305be16cc88c83130b160114084804b01621414474843c816300b423c83d7118a4b72025c5b308d62322022c4f909e900660198479005a02cc88c80450b62012c77783151f563acc30a8619060615ac00c8d4500f60b3429682eb198e174c3ee84d3078617c409b84268033012c77780450b620c54181856b0a0a0c0430c80331d663eac0599119005a122c23c83bd088e1fb4175866705820d9400880870ce22dd400c8bbf162a40ac5914087830620445df81511a75012e02281110096218c2d8917b0f85012e1898033256e044402285b10166446423c802d0096351403d82a9044242741e9837507860e0426884e11cf60efc14880b080f70bd452c83cc809701142d88033016611e41de8447097a0aa41b0910f170e1412022c03301664464016857100820c5418185890bfe15ac18a8eef08f214141668cc709a6014c49a8079190235c40438bbe808300b40888313127100ce23c830b008a00cc128804100963bbc18a822b044e08742828619075616ac04080df04de08fc6a28de1027e17340288bcf08ee2f2a028c1a50c52073a025c479062608ac10e83ab0b56223413782d708f60d9c2828e87052101060198251008a11e4016830b0c66099402083150456089c30c83030756141404087dd078e454406f815904be1e2427c850908aa01ec09f91f902b6032a020c02d062608ac10e8255112a042427c84b502d100ce0228479061602dc77783150c36185430c8303060200cc2d891211a9e098411687c3010221fc020813f0886060c028837502fa012a028c22d0b623bbc23c830b0306037c5e9876f00970a545df86b5179e15e447340418b6211e427c83d7088500ce05b831506020c0c30c86150c363bbc0228479005a0c2c125813f006608b404087dd078e164435091510082425c123824d05ce0d9c05382b3081207941628515009601448b08a2c809712dc0ac804b0bb2034c0e4812d0d0e1b9436a8357064218a46798c7b069225a2020c02d016e0c5430c80451dde0c0c180861b0c2a092c019822d0fba0f1c2c886a122a2020409f857108f226542848455008216b403d91f9058a145406a823b03ad03561858279020a095c3be407b86ce03540b382db01c1010623c88f7030601046c186a31f0e3d0c36186570a822e32019c61908f216cc1d5850504c216442ff82911a9e0f2426984cb24e2091c2cc81670132173c8fc807b080e110401983db04b236aa019cba5166a2d645db8b2300662f22220cdc104b22efa125c02d09f205cc1e38026816f011405b824b062604242d891211a9e0984431802d0f7208b40408479098e0f5c96e8440898f247448d890f122e11c43c344418c3a16c46a7813f08f200b41eb81831cae133415bcbbf186e333470a84411c690aae2d8847901be23da130c4790756098405c81831bf9092e2d8847909f246cc155829109ea092c116817d1a9e234c22140b7808a11e401680b702120c4c31988c5112a0a743dc82090b66353c2d180b9098e0f5a0bac15709c502de0168633008a13e427a854f149d011623c802d0166011415b8eef04560874282857302ea02da2b9ceaf15a60d9a0bac3150fba0f1c181821d044e))))) (q (q (q (ReplayFast.packedGroup 6 0xa60038015001e0f2c0148d45005e3eac215837520160f3411682f4805f351417682ef243a08ac805842b26c61dda014c00f002a001c0168633079203440178fab062600a41168469086100a61898fab07920344319802903e22acc0ca88c5112a10ac96e849309b23adc067816c805f003c0168633002a08ac1328505005e11a410e8269013a0a42017c02d016e003a014c3130f72197430e810901c613e41a2400f802a00cc01485b1000e00b40078eef062a186c30a8303075a1f7445e896d0b8a00bc020802d105639e416283668083005401980290b62448400780071dde0c541d6830312da1f742e2802f1a9e141430c80df17a6141402985d3077e1674823402f9dde141418a8301046200b430d8615060622f43ee8619224216c47d582eb05e20aa40209363024e035c09d8889058a0e1c1c480530ce200bc11c91650f5a2372029c0af120e18a45008bb511160d2c48540419dde141401683150c36185418188bd0602186406f8bd3087e443c008807500a611dc27681670c52319c28a81e50ed231ec72785db1311003e00a8033005244842d88007001e25b4116810901c613e40b2910f143201ec07a80ca801f0c4c00a8033005244842d8800701a604240208627001e0e9c3e8803101be4674743807b1a9e0d9c00b8353255e0b740578c670ed61da427e8e4f1aa101ee17a80d0801f00b430891210b62296414c807b1a9e02e400780ab078a02bc633876b0ee21da439f84fd0caa393c7ed87af0f6216ea057c92f1286251c23b88f2815717144158e7903220d9a007c5b1224201ec6a780b914b20a64012802d0c220c4c069810901be443c5e981571d0e13349468edb001e3ffc370842d00ca167421f85ed00ea1bdc48384a50b7217747908d7c80f7296401686110c260c4c2d880d301ee44847d582eb05e20aa4356801100f64d8c0688127111210cc7e68191070e09241c480ab047219c48b28c670ed61c542538a46815704fc4838b6b097e055c15e8c1319d209cc68b407b94b20aa417882eb1f56184408481f3005a454406f8f5907e23fb45508504808300541898033005216c406981092242001c01684690082009c46487d1092601ec6a780b9233a037c743936306ce3934761882a80f73eac17a80d10856461473d82dc808311a424a908f14b202c4055804080eb387c58e8bca805300540198007005a01ec115821d0b56034c57180d5005209bc446847b06da029c2e280e0805300b403d8315045616ac0698ae3043a095411382ed05e63eac0148075027613ca03aca5f039a3f3433440299f56446417982ed005a18442d5821d01ee094475985c50f4e33b4014936301a2049c06b83ed111210cc0c88387071201d40c784771c7d01d609f80f702ae01d423b81391af20af45e540299d6614147d591190c22042409f85ab0616037c8878bd3087e055c74384cd0bda0adc03a8683005202ba06ac007002a00cc03d822b0b56034c571802d044e11a4847801681a70c5408e84f9159a008c70c8bc5123e0e9c865851880f700b430d861506060bfc18088bd15c6171411585ab00f609bc446836d0146029c06a407b85fe00b418186150c3622f45718227040e08ac2d58313075a0c0430c825105da0bcc88c807b26c6035c1f6835d00ea11dc6bc8da11a1e40cc6f6407b85e60bb411585050b56089c128802d01be2f4c21f85ab0a0a443c88c85ed00a6183c03d807508ee2c9203ac629039e2ed2029c133099e11740544033805a18cc00a805300ea0c540198225041e08243e74075800e0054029802d0c66186c30c830305fe17fc45e85b30ada1f0c8a885c507f20fc406980d100e9034e016863301a64a6c070c52901ab0d9c29a82c481a700b454391a506ce3e4416240758bfe16cc2b68fab0861014e0168633002a001c11582650a0a089c10e8033062a186c30c83030fba22f41038053223e313412280751456108413b407581be2f4c21f807480a700b41328227040e08ac31987890bae014c2e98a2b00eb3744348405384ca171411583e307f207d438e86e714d500ce319831304aa225408484f907510056003802d002a00cc02985b100ea0c541668b6280eb00b40298d45022225b403a83cd213a0ed404d82210d2101d61cd8a59078610a4217807508fd014e1e3855b0fba4b1a019c015000e00b424580b315f62c342688b670222232418983d2802b001c47180b3000e0054019912102ca04442d8802d0916014c50c9363026a034c5868e7501ea049c06540d3943216c400f80cb1f5649cc06840cb9a9e0d9c1a9843881573a0c03a842e80a7443c58680de80833a6c443861d11920e142144033805a00cc2d985ff0ab64b1a019d0bf062624f200ac007016600b457d8b0d16ce044400a822b044e087432485ab047e0bb41798fab00664d8c7418135111228243089150806710ac06f83f907ee073428240158166001c57d8b0d00822d9a003c479005a00cc00382ed05e602ac00a822b043a09a40298169013b13e496e83810fed014e01682ff06261f7428283c307ae02a427c84d303f2059a00ac01501563514019800705de0bcc176802d043a2a3c1e183810152014c53b8e7b0b99014e019800705da0bcc055802d043a2a3c1e180a903720e041ba8015045609a4059849f1a8a0bbc03f82df08f212dc18585050522) (ReplayFast.packedGroup 6 0x8ac02e901901663a0412e867300b608b411283670132026c04a87f705fe3bbc0118553135e058c2d88ff712da346463e8b7b0b62006400a84c6803316c402580159aea094c6e2400f800e00b4007822700ba40642d9813f01663a0412e82210ce6016c1588367019a025459783530fee0bfc7779105004626bc0b1802f0072008c04d80970b66139481e908b0429003e003802d001e01741188a5900b616cc339806f0166058c18080970136033404a8195008200c41e68214801f001c12e8e81005a09ac10e80151dde0c5430d86150c320c0c3ee858b003202cc02a8033066e00f416683c31a8a0d7c7c786a71a8a10ac028800f14d61e34533403d807a3a2c74484e8807b3b541a985051f1e0ad45698ff70b9e00f427681e10a6a40f42e2837700a21afc23b88b10d6a0f54702403d826605742718535042a17141d5403386ce14a47458e8909d21c9c6a2927a8033001c740901d1e8a3c341b34015805a001c135821d04a209747408f8f1d560c4c12a836706a60054319802f003204fc059805502c604243fb815500661a9c01cc4db007100ce01684e51d0608541d58bd30d21006631983531d563e3c7358f4520b2026c7fb801909a20f340118375095a047200cc02f003200cc216842325a500ce01784b7236612f412d84e50a2a01b47298e42803310c400c402f84f62aa491b8aa48033006403c802f028e34bc1ea8d26805f32d41ea8cbc8033333469d8c37028e2ae200ac007005a087412a8313002a058c3fb815507a613a200ac007005a087412a83130c3a3a04755836704d6094412e8e6b1e8a416404c809701361a141ae8265002a2a3c1e684f909d1005625b83d31fce423c2ae842916f612a400a86e3162e0f540364015802a232c5628abf0f02263200ac46f00d9001e00a822d002a0a640038199005a02b4012802300323bc417f92491dde089c01984f9008a233c5e28d7500ee1e3c12b8c3b26c601ac821891e80330054003802d005e07f405981130822089c0b38d8f0b66134c23c8018805f14140038015015a089c01785b3007a001c0fb855903fe141400a802d004a008c03a90310f1e200423f90eb014e0a5a03ac495004a16cc25b8479008a137c08c825b0a720c5430a859123ee28246a782a103061c44036ce391ae238942228e14807b001c1b382b5015a0094011928b0f1e353c043402f802a089c0038365005e00f4022807704421f9a01ec02d044e16cc01286b10b160bac2828007061600bc27c8045178a35d46c78257007900be08c8fa0802b005400387e5004600b446a802f1de20bfc11589af00e900be00380150fca008c01687b911aa01b40fe802f045601d627c81650b6208f44b683d680db001c00a87e5004600b43dc807506ce0ad403681b7121a06c41ae90710132258c03e406d86a6009446a811320b213e401780f506da01b4115843880eb001c00a87e5004601d44b6808902262b840db4089804608f400388d509f20f5c0d74075800e00540168075062a08ac88c85b1132a0b3c29881b680eb001c00a87e5005a1ee446a8113005e09a42d8402f804618cc4604015802a001c0178d63062a046403a84f9011206a474a4089805a001c18a810d0066358c1b3905906b203d404488950bde2234065408986160954104820b00da220a03ac007005e0c5408c8d63002a00b403a84f90a0a022415a918d0cde112c0c8408985920a4203ac007005e0c54086802d006716cc2d589af157900be00a8007005a0bfc01781fd022610440b38367036e04cc26781b106ba1f7470d80990d1e0fdc03e402f86020bfc18186150c36001c016802f00ea13e445e850502d20b3426f844b006611fc8c683c7018e1f9a03ac5b3005e0c0c30a861b000e00b455e88bd078e16aa017c30105fe0c0c30c8615002a001c01681191fea19ac12d850507120d541668e5508f242a4504851503b6065c295802f04de0224930836d0bda0d9c03a81e508ee18a46338dd70ee61ce452e84730a8502266c4827705b21752017c0071fea0b3417f85050602096c33586190c2a1e242d5802f0bd609da017c0071fea0d54044928906ce0794530802f0e661cdc39f865513522b044bc8afe805f390c2a14015805e001c01680151ac602740ca807b0b66137c0b2409d800e0c540868d63005a0c2c1288abd05da09a44d784a9007b446427c8169007a2ca41fc813b21d610a4029d063221d00f66ba858f1b3642a482c8d0d206637aa00ac313005e01bc18982ff0606001c0168abd05da0bcc00a81fd02ce04cc0db80a915c23f347cf402f800e00b408c8ff5249219ac18a8355074a0ddc17682f306062b8429d82be8053176c4bf40158c2a186c28284f9117a0f2c16683c70b560a42007c689061a230a003c00f002a001c014802f006735142258e73247500be6a2842906ea402c1e6822d01361a42014c00f005a0f1c4b2802d001e0f1c1e48029002a00bc189819d0b66402c019936308fe463404c80c706ce0d4c1ae8f091a9e010411087d10de60274566891f00790106319823103e23a6c76189751c9900ce189802f0b6600cc1108255013a1b6c148806d017100ce2d9901f0462353c10780b925ba0a42017c313043a0a742bf859304dd00a60078015000e0f2c0148eef062a3eac18182cd08560df432487c30b661414148809f09f1)) (q (ReplayFast.packedGroup 6 0x62400d409f8c5218dc3b48e4f0ed6190c679839900df0c3c0ec406d805e004400e800b99fe002c0b7404982d225541004011802221040868629005e18dc3b98739009207940fb81ff1a06027c0264049802218a431b87710caa0434037802f0ac201b402481ab06a60d9c11082df017243aa0d5c8411ca6146c026406d80de00bc00886290c6e1dc432a8841021a1584036836705be1804239827a80db075c1a983611e0e175c0d5890d021e01b4105858683572b4c786835d0fa60b5c2e7813113150436122801180de00bc08a81fd190e22fc0d88073021a06ac05b82210302198c121833906b2090400841ab821a01bc0178ee30c5204540fe81b11b7a18dc3b5873f190e059c0d5890d1d020d9a0d5c07303621584126916b0712149c26b85cd0ede252431a410d80de00bc08a81fd0c5222fc00e8dd70712093467a8980813f06ac112406f805e027c0fe810d03ee07fc037924104be07d62ab824080df00bc04f81fd021a07dc0ff856100de0e9c2b0818f0152490412f82890469063e05383f504ba27d2086c02f013e07f412240d7a3b605a205bc185020e06c204fc09f07121eb204fc02f04b602dc0eb86290c6e1dc432a80d7013e08ec1b3820705be0bcc0c085fd0bae043204fc35306b63c1c04f91930bae097c2ab82410b9e048476b40d7805e096c05b86290c6e1dc432a80d706ce0b7c0c781b102e2180422f8ecf05be01bc31485610c6e1dac3b886550c02117c13d81f508e6301a12fc8451389063e16f862901ee18dc3b587710caa17f430085d70bbe117c76781d9023e2714010855721ae173a06bc0b7005e096c2b0835301ae063c07b890d06ba0b6c2e786170c22071a0c7c6291e0e18dc04f91930bae1dac2e781d90aae271206bc2d3051e2cbc4d240b7805e096c0c780b7036e06c403981850302198c120824304ba2b7a05bc18f005e096c08386630486175c05b822106ce0fe406b842884bb0fd4227842884b700bc00e818e848b319c11585db0489076638a81d90bcd09360d8916b096506760ce86f284970bbc1b34249965e40c2122c76b0e7e382c1c487710caa1d344f783e50bf5090e87585cf051a009a120c949021908fe1fa86688477157c2ae87f4821b173c2e692050219062e1fd8f71227206240c587a08357185c1fd8c69193606ac962422587f63dc4023894911ea20041df850f2122411a0fac7250e2a158428283a7044a10a41f18c4f03e908c6012823281772ab4334400b8c4215841988996800344b4629867516e6263c869851b0a4602ec15d82e91e221b04000800b0e023d1c1f78b64834b1dcc39c87710caa1dac3848b73135905be8dd81a502de24dc4aa89cc844308843fa4207867e0c1c37d402f8476001c103862119e608c40178164809b46544df402f850a00bc6e6897b0ffe0fd41a991f10ba101262468c69193601240c68e83018e013211ed1c3138d08ee003862918ce2ed43b8917d138e0d3c45b4231800e18a46338bb50ed6057445192b5129508ae91489c6813f3c1c04f8e52844f0c1c32f422593f624a44f64221851a1ffa024c48d00923b3a10ec5d70dbd07d64ea905d13d5064685e8191206d015e1fd804f0f46185c02b416582ca07d2103c561000e087410388af069e494a10ec9b9040f09ec31486a8840326e418c88f883eb26d41a588a283e725242e741f19206270a0eec95306a222920ebd14f13b20c7441a41d5874220120e7cee313c100be2ae802e8327123c0c941cd8f1216ca0e4c6211e45071e00390668383103c44b40578f3a015a0d7c6310a0104862898120827704ec45941a5929e25544a841a1a24e14da0cec2850f460d048e38455126100b6345921108da0e3c521851b0a3a10647ca83dc8037006c016419785c619d20cad2c3211906462eb8480831f2b2c67941758fc2009c255897682df253c1a489ca82d727b44f289d7071a451a099c7710caa1dac384813282d31a544dd4165869e0d1c455415d869e0d34448415b869e33ca0a9d2ab120104ee1a8813a8297271c1a79227138d04ee1a789568273498c4e041378c662022099c75121a604761f185d718f9044e447892700d223aa088cac115e20f9c57f410d87ea02a2084d2712541041613883e31ecd038630b85cc81ab339450840d3934201a455a40cf876e314a02ec05d0f31032e31090508173175c2fe40b786a63c1a036c66300da009a057c45b077d02b663a8b3481572d8469083db0f25027e28a85d70aed02766a290630b990256854832f21fd02268e5842e810f177c43d407983121264201851080eb37646f483d9173501be2ae806d840e00ba035c099013617d202ec05d15aa0e341c88ac080bb0e3c1c88ab080ab390c0eb40518a9200e2025c1cb028e0902022c5ab111901066f28b9707b2375201ec2e5070d00e631091ce806742a482c833e806318bc0ea402f87f2174a016c8390a19003e0c0800e803327fc0e3853a802b0d940d9400f86b6446a003c007001e005402e901903fa044c0db4015800e00b41858251157a0094011801503fa3bc402a8113044e39fc740825d06ce06dc2c583531daa461c0d88ad320e23fdc35d83f70d1e145409f8e5308ee36848178d78802b2af40118007005a024c80e8f450132025c179836706ba06cc113801d04ca062428986630d59003e003802d001e) (ReplayFast.packedGroup 6 0x5b4946811509e212dc0968bc117622e5410c8065058e06b459e8f34825b4a3405e81b9037a04b478b41b996822d2c59d806504e503760fe82ed05e60b34093817b027e06641778251196202a40dc81db03be020c0b6928d09e212dc10b80dd05ea086405e8f170d3204b45a082b7167504b634e8f57025908665ca8b4316aa3f440bc8b7d064e086217ac2511d3202d400281ef0d3a1a647ab8775025632ac15b8cc082570f641348cbc81bb01d40958e99016a00140f7869d01ba3d5c1ec8665197d037666780dd1a1104ae5e08b4b02562d6a10bc1fd05da0bcc05481df02da32c427884c5099a049c0bd82ef03b6005403e84290362041c6c691a50c7623143b782170fea0e740e34117969a2d745af8fd1166d020e0bd81fd05de0bcc22b811703b6077c0b6801520fe020a175c4cf05d30dc4572417b9d0207f4229811703be05b417781db19620bcc00a80090362041c134817b10c615ba0bdc007046a3b4c278412b9e2e037634d8f3f0d3a3d5c06e812b02f612dc173c4fb0a5d0a3e147895a85bb07fc0544295852a302c45442db9f7231f427592c0802307f400842cd89520b345178283045247fc4af42d98f4a28ba166c007136d07860f087d28597177c5544293880617dc67a4283945e0c6447b41f983f221c20e5c4170286072a121c01d0525063e1cd8387078e27820b5c291076a4672086c20b000e08d2066c3630441032e334833e811f04340b588b9005e2874047896f0692299c1668a61031e0e2416c8937019631a43c58603196d023e1668a61021a299c0478a4911e628ba047c18f07120b340868a6702d622e41fd886b08be04a45348557008e0a0c36f844f00ee0e6c06687e1231a001c047418f821a05ac45c83fb031d043601d83a114920e241fd82a10bae3d9c2a880071392043445c834f01fe0b2a086c00714922984017824305b2294464d810d0c66061c30e8217061105ae5338a6107f6066416682d905ce326c63482db0a2a0e2416e8f2b04e22cbc53485570dbe05ac31982e9050a0cec36e42e9993605c450e85c50dae224c4e442e78c421d0c3a08765092e0d2c4b7805714390b767b385d314ce155c53481d983b245da16dcc9b18d2076c28a83fb1a363b3c82b845f018e02a43308ecd14d10b6624684931492294428e85c704861e441c48739181e3b3a13aca6b04ea176c517834914c211cc2fd85db0eae1d5436c874d1c9e16fc4d18e330c16145428d8a510666476452d42d38c4a0d3c3b242cf800e2722166c5d70bb6177c535868114d10a8e1a686250c721b2c18882f7067a0d9c13882a2856711b415940cd9dc612344f0838914c204540fe90ad145e321c95d842507422fec53384731962116c1f480a7019a29aa164c4711f4d06463b587690e4a393c0c8403b87f600ec0c7c02f237e063a162c60524250446088871c8117449404582c2833f067c66f819f17fa3142161c223004d046e08d909e8583146c7768fd6857f284c8c442bd869a2ed2155c55509ee0aaa15bc2c7161500fe2a8803f0b52462201fca150aa20e8410f87b50e3e00fc2fb42b5961e3f12159cfaf129a3e32155c19314964a4a150c5511ee1040e228810284a7094c6e3429598164882147c99901fe2282144c34d003509e61a7923c84ef152c2ed924e81230fa404885bc84e70b1c79a42658722417423986f9122a0f82044c08908f109860c2866284bf36042ef92370af61cf439f82c31c9e1d5c8bb85fb0bfa148c915425b89f201741d5805508f237ea126c007023d092e0a690de84930fe48df424588e606ba121c9d30b8d08ae2398206831f415c0c784b11d9d089628e83ea840f177c7e241c38cda070c21741d99eea3caa0d5c47324a1062e2d58e3482df123c01f416b98d23dc40238c9b045e076c47a410d98d20fec03640d78c4235ea066c3f513e9006e310801a817313dc71d405ba032016c0668430807f0e6c87583f9007d02be4a4800c811f0ee40db406f846a082c837406d815e1732024c3f9004d00be6518617031500b600380008017310c1d74001800200b40058001108200bc03b8048809b064c3f040498c5218dc500876b0ed208ac39f87251c9e15942b385470c120e240c8905700990006005802f03fa000408a8ee31dca4b846de862902ce18dc02d876b0e7e086c047871e800301bc005802f03fa0a6402482ef06ce0d4c036862900920944017819918ce3c1c3b587710ee6178c38486550e7202e4283800113d902e6633876b0ac2277c82e827a80db01bc09f806d0172255452040b9805e06644aa86290faa027e0d2863680db28c4036830f19e501be005802f03fa158495d801102d2035c1c8827a80db18a46338ff30f2a1daa008c07703660bbc124824a80170044005802d908200bc0cc856118ce1dac3b887730e7e1c2437e86550e7201b44dc802d04f501b618d883d0f361e5c4d6400b805e00443bd800a8037193c9128038801701b40178011009207f400d800b06ce0b7c17682f3083e319c679876b0ee21c5403786550c02498c0b5400b8022002c036802f03fa0d641ad809f00f2062405b80270fb60a3487a409f8022319c679876b00de261200dc011001601b4017804903fa18a431b801b06ce0b7c17980b70cc601f411081b30302381c08b85d709b9006e008800b00da00bc1a9835b013e))) (q (q (ReplayFast.packedGroup 6 0x1dc7e38233206207fc0228297235e029c055404584fe0c7c0224037830a074403b8d8f006e0d947e341d1830a122c161900283970bbc05741c5804e1f6c14041bf80aa06fc088854513b6158a0dfcafd15762a8c13b8af6837b012c4b741b9869e46da0d5c06b15dd069e17182a6834707741a6834f1131067e2468cf50a4e14420bdcc9d0aea32e20b6c96b005a25ba0aac473059900160028a5082a3020c1148a0c801b17a4006414f800e0a0c477414984d21bca0a3cd951dd5050e2468cf520ae0cac0d68c9a8247189490140d381a6235a07dc5db006903e6128808281db01044e440af800e020e0418154812b29a449983b3123902462ed8090810704fc00380ae80cf2cbc158401f817a007c530831b000e270200fc01f00ce001c0254067817a001c0578251003e019c5348a670fde1fac12f80071392007c533806714d215241a6803880cf001c00f8a670c4202f405789c900ce020c07c896f012a059c0f5834f1bbe03b207cc621069a1cec39980ed029a0a2204ac2ef06ce025450e835b0de601c40494095868e0cc431c87330d9603b40a6836e810729ac04a89c880cf007c53389c9017a02bc31081e500ce28741a38331225618e439987490d2e03b45358275147e25bc13882ef0106059c07c8a0f034d03b64c98d03147a03260478a5a80cf079400f8a671392188405e806703fe07dc064896f003a0d342ab82411326048a064c9c9012629ac04ac1ab05b1020e4e486210eca1d2404140939292332a041c0af05de152c2ed8a3f04e240c4091924f05b1019e0f2801f14ce272405e80af0c42059c75786d101f20d3c3b2873b0c721d24399869703ce068c0d38a5102e2019c04182ef0de629ac2f98a3f03a609c411383428107059c4e480f9051225ba025c02d1419007e00380bd0106048c23c82cd08e6007c0258093012a31fc07d904302a2025c7a28bba812b053c0a68bbb203a34e2049d0a9015e13dc27c83730452024c04a8e552152059c0cf81d1040502568548099012e0bcc4f3813502ce03b40cf9295127a2232049c08113ce01f2025c17d00960254049829101be134c27b4095812a37ec61984151c41025627b84d301be0dac5b3404ba3a6085427b84f90992135404a82e4803f0b3423c80bd0246007c04980c902fa012c0e591d316ce0852025c17d012611e405e8eab1e8a026c94e804a81933d14064814906e6051c648814318b9051e0a3814d1889052666481471a71007e23c80bd024602bc114817f01ee007c1b9928701f5007e1668479017a05f406f91d312463e5c00f412393720c6c51e40fb9a7231fc7978eab199205245dd4083817a02bc0b68083017a44940b381eb02f603ec3b091890742124415580e30c22466427685151dfa1cd43b68c671392189413c40fb817a059c09180fb09f2317c3688365203a22320bdca95024603ec27c8c8482db05b405e80af010627240bd86291e0226da0bdc5150a36310c4df416d817a02bc15f831b1492020c05e831b02da145428d8c4314b505b605e831b02f614f4239816c82f703f439987310e2a393c85984a3071218140be856f0c7e153c23b40bd800e2124016884302f633ca021c6310a3a121431191d500863e9c3bf89611ef206fc05e872108760b1c96b84c282f7075c0038835069a08a4414416d85b22772057c1d7216a02ba0b3c8b90636001c45140fb81f603e44dd415583ae2122096c551009e088c95c8403004d04ae13e83590681049e2438190824318b476591cd08be0f8c768411791ae0ecc4634107804a08d2072c9b10a5d037627d840c81b3038c0aa824c81a3082438240918a9601dc69b845f0121000600081f0816b07143a5886a8117475c2a88047051a0eba041d125146901d603a856d237e2c9c224918d00ee363c36280e50586119c03a856d237e1b14593844901a240c423f812106cd01d689282c300ea363c07286c480eb01d41b2903080eb01d41148eb1224a088c11680830552022c1688d4f015f075c48440ab88fe21aa045d16906c61fd2041c0770aa208b4045918900ea020c8b1836503fe07dc818827f01520fd4823832918f9022e0458d8f0d8a03942b682490585022e1b281ff03ee40c42b6827f237e222459340838aa201dc892918900ea458c1b281ff03ee40c44a480af0b0230fa03ac1fd0115014e0298290808322e407f8a48806b14748de85c6800b0c644de4003808209b40bd826300060bb40fe82cd024e145409f82ef000e00d4055838906c201d40418ee3099e1334262816701ee041c05a85d708b618ec9428e51000902d625b80ab0332001c12880d90b5631f42b4801d0486187493a83090746081421681ad022e02d468e8d110de2323205ac3d91a6234f42228d1481072b9408a84f080eb34b45b483d91a7101060fe82cd024e000c01a84a51d022db201ace8101050016002853f0e661c5425389f105462662002ca05054626aa001ce8106c20b34093813f0332094406e843308ae116c0968035016a01040df81ef1d321a7434c8003000a3d5c37482c702da19940958cce808304b401a80dd08b6115c05281fd059a049c0bd813f033201d402082eb02ce045427884b705ea06f465583d9194d04b606e845705da0bbc0fe817b024e10cc22d812d02db115c05282cd024e0ba42678269221d04b609f819902ce) (ReplayFast.packedGroup 6 0xd3c517862509de001404591451479022e05984ef000a058c255807b06a609445308199145e005c1b08f090cda16b422f81ae80f709440598a61069e06645178625011613bc2558161000a0d9c28e80ad243a451451e807b086102b653082f1055e408404484311479022e0598a61145e18946808d4901ee042c1c4808b07420e7c51e846d20a60b0c4b7408b869e094406f4087810e094405d8065015603c416684730116122c07784791c6215b4256408b815a0b34045808704a202ec03280ab01e20b3c312847310ca25bc06780f911723b8c06d40f988e618941a780f8819f285406740f9947a48bc5358fc5040e175c534863305b503c6128800114ce28bc167826514923b8c45c834f01be250474f40df80020b3c00d8a668177022c12880ab01760c644db85b71d9602741ea8807137502ee0458251010e02ac28b8a2f0176037c7378bc304b2095c6e1875b1ae5037e28b84731c5d02ee25b852e810f022c128808706320a0c05580bb01be0194244847301f600d4389811d14d5037e27780db8632292412882830c4a036a043c251011626dc4e0808700ca13c4167809d80023b2c090809c810f021c4e084ef01be022c12882cf1376121c2d8847301e20a7c4e340f18a9e064463340df84a216ca043c0870177022c166825100022984128800114ce0b3c503847304ca29242778065065a487c1a7817116a622e2043c08b010e13bc7dd80ad145e298405d8a4901b711cc432896f019e19ec51e40cf949201d407682c08177021c27782cf015b09440a98319136e26ec045851b027e18a431b8c7b0ed61dcc38a87250e72438c7eb83df0a7a0e4c0cd80db037611d47924087811609440438319136e019427881530aaa3b2c04ec46d0401021e04e825100ca28bc045848904a22984278852f0aaa021c51e927108da00d438985d707ce3ee453540ab82a6298204ec25100ca1494045ca5b0632001c4df4087847235dc740825280e30c6447f406786fa0e142d34065800a23f2031c01f109101862ed88de80bf27a4454806912b5011e1fa825d0b9900be01780470c6e1fba023c6290fdd00be3f7802d0fc6001c3e2802f04521fbc18c87a8805f1dac3a6806500c617043f487ef005a00bc3df876b0e4a018403280470f76313c3de40478ed2393c3b58709008e1edc5b987bc808f15443f782a1008e175c16a8ea90b86022a017c05f000e00ba02fc34d19de1fba017c76b0e4a1c2435c806100ca017c03182a506a20d243cf87c713822d943e4802f189e1f2a024c30b003d0116331804e807b1bfc01bc285017500ce003801e80570124214401f808a00dc18d813f0106007c0198a690b52299c3f787eb007a00ac530847300ce059c038834d068e06f49288a1d14d6086c0a48285026201dc2e987d704b501c631290df1f5e3f1468f81ed03d2053429082bb05123c42022c037063604fc041801f006629a42d48a67007a18940228a6109ee11cc0338167003206f41a6824b0035019e31281b8808b04fc27c403d806e04fc16c4033806e0c6c09f8083006608a44b7834d059a18941158a60806704fc2b88032806f00ac476813f003e0b3c02585a9136e27143c38473138100ae09f80f880333b8c055802b003206c40fb8007007a18cc0f281b500e201dc771848b095e12cc01b8389200649dc293819f0a720dec09a8a091bf2246402780f100aa04440df817f0a9621f201ecee301563b8c019c5ab003d006600c8033023200f40878086803300f4771802b0916019c00c84ad0066043c331809d02e6185405685050b56443c05781cb08f2011481840ad8032122c256822314ad021e2458633063e3a6c184403d8066122c00c84ad1dc600ac0338119007a064c93a839f06ea18cc28285ab0b3500f6245802b021e006401384ad010e3cbc01e4087891600ac0878019004e12b404381f7007b1b1401e40878056043c013808710e63f3403b87f91f8d021e245810f0032009c25680ad1cea139c04340ad891600ac0878019004e147c2568e971d06021e435803d844641ea019c019021e00ac28f81c5091612b41c48ee300ce043c0c9839f06ea05cc30a86330066032c2d584e5089a021a00cc0df0956043c015803d00321b1441b80ce807b198c14286ff01760d0200cc0df021e00ac0e2812900aa11e406f84ab1dc600ac245810f003200f42f680ad08ee38e201ec633118a0f1c01e40198a3e04ac00c412982323b8c078c02d02a1037e08c810f01be231407840df895600ac28f80cf08f23b8c24580670232043c05681290c22218c282814101bd04a625581290a0a12ac015851f019e11e4771848b00ce046408780ad01be13440a0c3b1119104a608c810f044615bc0138309141602b2078d2c7041a0c22067c07701122c9a033ceab1e8a03040d9402b805606a40d68ee30396019c1b340ad8b5608a42d84087a21e03c201bce891e8a03040db402b891612cc01b837b06ea0e7c45f8007071212bc77190a90462021c0158f45203a4b82043cee32152486450481db258e24640c48f91039a3132015c25108f2001c0cc85ab01e202b4025847900aa2efc666802b028205144308877010e033a078ca2904f60b2c02a812914d100de24584b31dc600dc1d280ab845202ba01bcd8f06ca363c24584af1d1201dc01b8fc7004e061c078800700ea)) (q (ReplayFast.packedGroup 6 0x41f42b685fe83db01d45688571030617b40f5c22908f201542b885b11c7107360e6815b01f605720e6c17f07ce200c383872302f613fa0e0c3e7038237cc0e9845500cd01c60c4811301f201c41c181c4822706240e6404d803201dc03a8c8709ee0b9c026817b1c76086c2d94103800a044a052c0a50136040a0d4c3e30835027e0d4809e83d3414c0a241e781de414a0f2c0f3013d077e1ea82cc83bb0ecc16641db89f612720ebc4fb0a69074e27d840883a313ec20540718a1a01c20e6c50f00e1072e288807083870fcc03841bf87f601c20dec40100e106ee201807083730fdc038418d831a01c20c4c18900e106de24c8070835b126c03841a9892601c203dc2d700f505be2ae816e80870e7c0214173800a05ca0c7c48f031d051e1f38525028d069602787a30aae0d4c8a981868347295c256405f8c4a017c584419f8b7e36b46a8419b81060c42029c0530599020e17c813e8003000404141978002299a064c001019102ae00080aa80bf000402f4193800229fa01dc001007503b600080ec80c3000403040d38002034a0c8c001051d02560008094822f000408b4041800201020c3c00114d1044e0008112830b000414a40558002015202ec00100b9060e000847682ff0004322417b8002486a0bac0010fd505ce000832282db0004564416b800229420b4c00114f9059e0008ae682c700044fc4161800228f20aec0011569056e0008aba82b3000446641538002236a0a8c0011391053e00089f0829b0004524414b8002250a0a4c0011331051600089aa828700045304141800229e209fc001143904ee0008a7a826b00044b741338002230a098c001134104b6000893282530004475412780022422090c00111ad047600088b88233001c03a92bb005904460008a6a821f1894327871702131b248c74079800201e207ec3c307e2454207ccc4300e103ce2468070814740647408fc88133155c04c80a3051607ca078c16b0599034631a8194815f33d403840a1873605d204fc50b00e1027687f807081170e34166408394d648bc51e407980662122031c7b50115015e0ac82cc809703f4160402d8096018a00fc1c30896396a005c3a1144e011c05783f9077d00060058001003e18a400382cd176a08a4016801d159500b60a592430275002e003801f00020b34114821f19e600b4239855118ce33cc76487870ee22b2c28a851b0a3a195403885fb0016175c0ae81a31b5e04dc03c402da45a270200fc007003e18a400082cd0c6e1db4016823d02a6001430f92550a2a1474656806500ae3a444708497110100b600382cd005a0a7a00fc0070c520b3400f86370ee2195411e9245005b11cc0a9401f800e18a400082cd0c6e1dac3b887250caa007c0b4802d00ca020c1d0814300e202740a94083800e019400382010002020c2a88629000a0b34050920b0bae24147dc8c7d01a2082c1f18a650ada0a4c3fd8070805b001c00f81690c5218dc3b9873901060004166815309de285410092110a3604cc3b18070803f001c31486370ee61da472780010aa20b340a9812722de01c40328493198608041c681328003319c3b580f1000233ac1a6816c8003000401680f102b622d2000c007033200b400f800102a200443ef8a5d146e18a404f40f1805a001c4e1405780ae04b2068c0d1021102167ce8d65010901c652d802d0c5201c400389bf14aa08a415e896680e30014038800711e103be1c782cc81bf07dc8cf40918122007206dc3d90599033e1c882cc8193176c54140bb88f2189409c8b10816704540fd40af857e0e842d8821f097228d201bc0370aae1bfa056c30501e502ae0648a6a811f060c0a7408d82f6333a03cc08d13822564002801f23d6241441a808f114e0d240fe89cf00f227f428d8f01059901e603c80b71469023e8f58bb4811b2274679408b896644d40ba4043891e3d72017c02f0085021e017864a80d701ac2f68329089e0234381407b849e119410990f480b31aac294403b956a2ac46b38aba800b001c01d8005136d00ee01d80058632001201dc251000e02ac23980af010e04fc01d82cf0f82187c3148637053e1dac3b88769138e195472792550a3a01942498cc3040202840cb81a52462175c4a5869f136900ee128800700022724002ca61062e21241858087000a2924517808b12de00ec239826514ce01641b381e503fa151445c80410e660d3c3638715231d0166239862505be01641a78347083a22e450e851500ea44dc0fe821080b3318460d8059147900ee1a98251062e21241858087000a2924517807b08e609941228a6700ca40ec6ad83e30a2a14f46b587330e62181438a874d1c9e12843208389071a29ac01d8a3c8117094453082830c4a23ea03dc171062e1fac312808b1172062450e834700f6299c239886512de01d451e8c612042264c29185211e761b5a045c31710920014524830b04a218941a784730116145428e80650926142c1f18c1b14d6023c51e838d1f19022e2398c6480b3023c535400584a2001445c8ee303fa321c08a8058800b28bc1a7800514ce01ee3c68a6b011e194c51e400594c20d3c5178625091a0014259838907420acc51e4005821609440598a61145e01ec1a98005048a01942778d49073e0b0a002ca2f14c21894246896f000a35249498389247e28f2002c0b314c2) (q (ReplayFast.packedGroup 6 0x159c067814c80b3056c02a81e680af01547e2401f8cda10a400f8478806f044402a81510c4a000401b8c1a80a3000408e404782a604840aa80348073000c01c403d837e10a201cc04700120c2c0c2862500a2193c3648057007a044401283110c0e016401c814280b3258428d8142807b011c01e405780a2011c0048057007a044202bc30b030a048c38d80190b6a00ce312864f0d920c4401982fb05fa05d40a680ab02e605848ef86cf072e0e2c0434053840e061a028c04700120c2c0c28019021e0522023c00906160064076403982461cac00c85d70bbe061c0238197242e00e402e86090dbe0f8c81b81be808f155c63e85a9232e087c09b403d8012189418581850e761e2c3bc872f007a011630582f70c0e067a01ec0090c4a0c2c0c2864f0d920c42015c6770221006603c815f008e00f410d80eb02161fb41c4800709de0064015819713a2159c39f87571d3e05440b2834f008a05640a9806121a500f6277848b095e00ac0038231008e16cc0a884ef0032065c2fb820f041a082c963805101e20e2401e81110b9e01ac0294051800e028a023c0070056065c245801320ce18cc0288186807b19dc01bc34f023900ae01584ef00f100ae65280790216057c1cf82c302be15b47718a1502160e7c51a808109de040c61d402180420c14761820b25a24a02012c005024d004e5658013030900763b2870d0c1a041405f401583d2056a007c13301fe04ea001c0030029002e0aa81428007001c0098001001e000c00e81810aa200dc1d0802b0016011c782805b013207d401281d700e6321c3ed80bd215224f40bd8176806f0004026401380ae003c01b8009069a00f40bd800302e2004c0a682e700020c2c00e810700b202e4643806f044201cc11f405980020074004830b006e015c01e800f05ce05ec1a6800302e2004c0a682371b7a060413585ab03ea003404c81ff00e602cc0bb80bc809b00cc02640578286065c01b8009069a00f43108161059205aa026c77b017900f6003802d1dc6005201dc155028900de00081348057099c0054029800a04a2011c3e304390056001814300120534007800102e20a1c39581230269003e0c480148013001c0a840038002007405680150006026c004800f0362416c00681870c5e008c1a1802900f202dc3f9866301fa0e74086402980020074006863500c6198c013875f06f2011a011c00d030e186c17b86150c320bfc3ed80a5008e01b41c4839d0736065c15c8549016205fc0e4400f83fa01e2004c09b000200741fa83ff019a416a001c001003a00a40568015033200940d981b101ee000c1f18d230012025c03980c50182075c20280230aba0df41bb8057001e0cfc1a185c9005605ec09e8c2502ee02f43bd8ef11f7605fc0a4814f069a3982015c327096e0ff472b818700f600cc02a808d02f204945aa8cf12072339a007c001003a00a401281b30006348c00480c1002a01cc202837d0706025c0eb80c507c606c407b861506ce003c86780b12085003e1a9817b098230940bb80bd0ef600ec520816d08e206ba004c0ad001201f406583070055000e000801d005200940d881b3002a00dc0eb8097001e0d6c893807d0476088418383bf031e047c02c800306cd00de000801d005200940d881b3015a005401b80c7018a030401e804d0f6a095407481db06f20dfc2788056809b000400e802920220cd40268063816e01e2026c75f0cc60efc2e685830b2e353c1378126807b000400e8029004a06cc0d88037018a0d9a01bc001003a00a40128015015201f40658669001e186418387db03c60efc0c7847f023e036421481f902ae0e74805817b1c2e38bc06d8bc2802b000400e8029002a06f408981cb08b60382014d20506860d0430c92b0802b000400e8015015a00940d981b10fea1f6c013834301f206b407180b703c208bc0e580bd0182172c07384cd01e900960fb82dc802b06dc0dd81ca8003018c014800100ce0052000c025032e00dc08885db0002056c1f3814713de059c3a780190e823384520403780520a1464583410c3200f2014c025032e05c401b800502960bbc014815b009a044413086f3007a030c1b3404d8a9604bc2ed83e702f61ca40384029806e00140a582ef004a065c033804d206204445208271019e00a201bc025032e00dc0888091000100de28d818102e20a1401b87a3238e0f8c2eb8c4f0e561e4431f862f030e2ab4049403786a600940cb8037246e061a038c0191481005603b80070d8a06d4095851f002a07f41b180b5133e3f1c19f8089060e028408f4067850a01dc8188361033900960128063831201c40318453039606dc0d681c480c70624095851f015219a406f82ad0681009603a805500ea2b4408881ed004a0b9c00c8ad100ea1454088816100c648bc5204063811604045c98802804b2b4408880750382006403181a3045211e402a817b02c20f9c71181d303a207340538025048e019a0e6c45503a5068e56885ed0306061c03a81ea80c7070430980190446068c03184ab13c1070603a8ad10382184430a811100aa07bc11182290ade16c414e81cd02c2022c0a641ef80aa11e408883891d8a0b840e68633030617b43f68e2703db0f9c0b041c1844601d40f6818704522b440f7805508f208a40888161029a0f9c0458df303822a7c0e941ef88c6) (ReplayFast.packedGroup 6 0x200640b58003000a050c0aa80fb022200d4011882e8007000c002800700020024565800d001604440a88083001e0e241d08677032d003e00086250c721b2c007400d801a000c00380091596000423c80550102017c31c81610d96054404180150712003e8fd80ae801b0004079801913c20e24001800700122b2c002800d0742065c33b800b02210036000804d001300040798003000a001c00c8151001205941a389e1001a285c0b485030282064c1c480350a7a0324399800f0e121d12007c0f30032079494880e4801b046400040098012065c1148024801300240b080ef1d3d002600280010012002e00680128013001c0a886250006193c041800101e604442a590348007001400080190012003c4cd800b002e000c0f2822f1d063b442148197071200aa001c11100060084008800100320e8406a81d5003e13dc02185f6802f00040028009001e266c005800702a200641f18017091e06e40bd802d0035005e1f18001000a0024007899b0016001c0a88019002e070c0bd8001000600640108ea10f6a006c9498cdd021613da00dc1110c4a00040cb854b0c9e4834730401780021f6c088801901ba068404e818d058600463c68196801f001c00481510006000400c8005001e332c2eb8011069e011a008c00f001200142ab804f1996175c000800702a2189400c8831000200644b08f7702f60d4c0dd87db174d003e00380370011002e003800900220542004c01d0036000c0048007030a005c3bf870f0222000400c88310002006400785db008e258428a817b0016079403481a8803b002402a40178012015400d8009000e000c0c28005003a003c00b85a902fa0e2400ac015000200647d380d3209d00760048003004d005600a81528037002400180070039002600d86250011006e0a18003000e061401781971d3e006c1c480f7005100be0008005005b099c012401b832e006c004402980020064057817b02aa3eba013c007140e06140148027001d00a60038a07032e051402c8152804f001c50381850002006401480271f4e0482014c00100323e9c0984027800e281c0cb80ef1305005e0038003002e00763128139010211e402f401782c208dc0c280290e761e2c31c86bd000200640a1811d034e00740968e330221003e000801902ba3e9c0ad400580f2003c2f68183002e00140164011869e0142002c00f002e00440c185ed0006001400380bb0452061402b40178022003c0c180010032061c317800302221534002802f0742035410f82290216009c00b81b907c605ec830402f8022003c0c180030222061c0038197140e00bc0a8917d05a60142017c185053600ec7e24011800a061c007800700020064317802f0062065c31a80330022054404180d70906071a019c11102ca1e32018c00100320e8410f82290e3e04542fb80d1002d00be00781830bda0014003802f017608a45658056805f003c0c185ed005b11e402a85ab1c71004e00c80f3037e0394016400f80f200140008013007e006400783cf0b56065c0c38001003200bc018817b05ce38740ef81d8806316d4055402f832e061c0008019005e08bc1738e83007a0e241dd402f830e000400c802d02f63b32016c1bf03c9004e02a84790002006400783cf002600140c38007005a0bbc179877b00fe00c2016c0010032015423c8005001e0f3c0098187000e00b40fe802f0b5608a40408031830a017c103402f80aa11e40c38001003238540ee811702c60d3c2ef82b4805b01540c3836706a600c2009c1870002006427b847900aa38440ee816a801f000400c855d001e05bc00980430b9a0efc0008019089e116c02a85ab03ca05ec71a40138002006405283d0801f0004003801906ee003c31a8195000613dc08d400f80020014007801907f206ec173817b002608a402a818a80270ddc000848f039e003c00c83f903760b9c0bd926d030e020402a8e13002630d2007c3f908f100160078001003216c42ca8004802707740694005802600140c385b1000200642ef8095011e387c0d58e14802700042aa8078801f001c0c3819700020064002806502860254112400b828a147409840018012004c09f8001069e0144005400182860004020800f0b6a189432787170ef21c8c39d878b001605340d283e322e200ca007c6250c721b2c3b287490e761e2c088804500020104188400b801e0004312830b030a00e4689800a801f05340008299001e00e4016812102a60d34024802e805b0d3431280ff0246125c38d8108801f0d340098001001e189432786c90335004e0a68001023a18941a386390d960be407f831080170004185814903221cb4098400180160094114800b0002004c09d8a17004a0bbc0cb802d0282017402580bd03fa0d9c1a9808502d20e54029851500b6146c1f1809e80b70e543a8870b0e821c5c67c40538a7a0b146b5404b832e002c0008013027600b40a0839500ba285c02590b30e321c543868733083244b41f18515013e064a016c00b004a0c2c008802c8027002c01283470452016a005c025001605340a180130c4a000c1858acb00a616a42a7877f0e721c6c29e8515043e15bc1c490e31d8e03e40b58a350612282a02ec503142d004e185801300b7065c31287650e86)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34404 : (runProg 6 (evenMask 217) (s34404,get4 s34404 0) p34404).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h32 h44 h46 h52 h54 h56 h63 h64 h66 h69 h82 h91 h94 h96 h100 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s34404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4642 u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u96 Z801 96),(R Z5395 u124 124),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1911,Z6933,Z1911,Z1911⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R Z7813 u44 44) u52 52),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z4906 u27 27) u91 91),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1054,(R Z5575 u124 124),Z1054,Z1054⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R Z7165 u52 52),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,Z3424⟩,⟨⟨Z461,(R (R (R Z5095 u27 27) u91 91) u112 112),Z461,Z461⟩,⟨(R u121 Z1270 121),(R Z5864 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7385,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3663⟩,⟨⟨Z628,(R Z5250 u100 100),Z628,Z628⟩,⟨(R u65 Z1701 65),(R Z6827 u52 52),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2643,Z7661,Z2643,Z2643⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4762,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z895 82),(R (R (R Z5444 u27 27) u91 91) u100 100),(R u82 Z895 82),(R u82 Z895 82)⟩,⟨Z1951,Z6991,Z1951,Z1951⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7833 u44 44),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4935 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1090,(R (R Z5685 u100 100) u124 124),Z1090,Z1090⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z7225 u52 52),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3473⟩,⟨⟨(R Z491 u66 66),(R Z5141 u112 112),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R (R u28 (R Z1417 u27 27) 28) u32 32),(R Z6727 u44 44),(R (R u28 (R Z1417 u27 27) 28) u32 32),(R (R u28 (R Z1417 u27 27) 28) u32 32)⟩,⟨(R u63 Z2409 63),Z7461,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3722⟩,⟨⟨Z663,(R Z5283 u124 124),Z663,Z663⟩,⟨Z1755,(R Z6859 u44 44),Z1755,Z1755⟩,⟨Z2662,(R Z7687 u52 52),Z2662,Z2662⟩,(R (R Z4062 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4806 u27 27) u91 91) u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z943 u27 27),(R (R (R Z5466 u27 27) u91 91) u112 112),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u7 Z1993 7),Z7046,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7852 u52 52),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4975,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1145 7),(R Z5741 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2210 u44 44),Z7278,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3546⟩,⟨⟨Z548,(R Z5173 u112 112),Z548,Z548⟩,⟨(R (R Z1497 u94 94) u125 125),Z6758,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z7484 u44 44) u52 52),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3778⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5320 u27 27) u91 91) u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1791,Z6877,Z1791,Z1791⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7725 u52 52),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R Z4253 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4857 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1002,(R (R (R (R Z5492 u27 27) u91 91) u112 112) u124 124),Z1002,Z1002⟩,⟨Z2031,Z7101,Z2031,Z2031⟩,Z3359⟩,⟨⟨(R u1 Z405 1),(R (R Z5058 u27 27) u91 91),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u56 Z1186 56),(R Z5794 u124 124),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2235,(R Z7303 u44 44),Z2235,Z2235⟩,Z3609⟩,⟨⟨Z585,(R (R Z5211 u27 27) u91 91),Z585,Z585⟩,⟨(R u128 (R u96 Z1641 96) 128),Z6785,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2560,(R Z7616 u52 52),Z2560,Z2560⟩,Z3833⟩,⟨⟨(R u71 Z751 71),Z5364,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6896,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u56 Z2831 56),(R Z7785 u52 52),(R u56 Z2831 56),(R u56 Z2831 56)⟩,(R (R Z4346 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4714 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 (R u65 Z840 65) 82),Z5408,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R Z1921 u69 69),Z6941,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u57 Z2945 57),(R Z7819 u44 44),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4914 u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1062,(R Z5658 u100 100),Z1062,Z1062⟩,⟨(R u57 Z2095 57),(R Z7172 u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3441⟩,⟨⟨Z469,(R (R (R Z5100 u27 27) u91 91) u124 124),Z469,Z469⟩,⟨(R Z1282 u91 91),Z6081,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2336,Z7391,Z2336,Z2336⟩,Z3672⟩,⟨⟨Z635,Z5260,Z635,Z635⟩,⟨Z1712,Z6834,Z1712,Z1712⟩,⟨Z2647,Z7668,Z2647,Z2647⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4769 u27 27) u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z903 82),(R (R (R Z5448 u27 27) u91 91) u100 100),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R (R Z1971 u110 110) u118 118),Z7016,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7837 u44 44),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4950 u124 124),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u82 Z1103 82),(R (R Z5700 u100 100) u124 124),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2171,Z7259,Z2171,Z2171⟩,Z3503⟩,⟨⟨(R Z514 u27 27),(R Z5150 u112 112),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1450,Z6733,Z1450,Z1450⟩,⟨Z2423,Z7468,Z2423,Z2423⟩,Z3738⟩,⟨⟨Z679,(R Z5292 u112 112),Z679,Z679⟩,⟨(R Z1763 u66 66),Z6864,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2696,(R Z7708 u44 44),Z2696,Z2696⟩,(R (R Z4131 u27 27) u91 91)⟩⟩,⟨⟨⟨Z161,(R (R (R Z4811 u27 27) u91 91) u124 124),Z161,Z161⟩,⟨Z966,(R (R (R Z5471 u27 27) u91 91) u124 124),Z966,Z966⟩,⟨(R u71 Z2007 71),Z7055,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3318⟩,⟨⟨(R u71 Z365 71),Z5004,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1158 71),(R Z5759 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2219,(R Z7283 u44 44),Z2219,Z2219⟩,Z3566⟩,⟨⟨(R u28 Z554 28),(R Z5185 u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u62 Z1509 62),(R Z6762 u52 52),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u57 Z2509 57),Z7582,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3789⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5325 u27 27) u91 91) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1808,(R Z6881 u52 52),Z1808,Z1808⟩,⟨Z2761,(R Z7732 u52 52),Z2761,Z2761⟩,Z4271⟩⟩,⟨⟨⟨Z267,Z4868,Z267,Z267⟩,⟨(R u82 Z1009 82),(R (R (R Z5501 u27 27) u91 91) u124 124),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u56 Z2036 56),Z7139,(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3376⟩,⟨⟨(R u65 Z422 65),Z5069,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1203 u32 32),(R Z5812 u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2239,(R Z7330 u52 52),Z2239,Z2239⟩,Z3620⟩,⟨⟨(R Z595 u92 92),(R (R (R Z5215 u27 27) u91 91) u112 112),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1659,(R Z6789 u44 44),Z1659,Z1659⟩,⟨Z2589,(R Z7621 u52 52),Z2589,Z2589⟩,Z3858⟩,⟨⟨Z765,(R Z5371 u124 124),Z765,Z765⟩,⟨Z1893,Z6900,Z1893,Z1893⟩,⟨Z2863,Z7790,Z2863,Z2863⟩,(R (R Z4355 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4753 u27 27) u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),(R (R Z5420 u27 27) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1925,Z6966,Z1925,Z1925⟩,⟨(R u121 Z2955 121),(R Z7823 u44 44),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4922 u27 27) u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1072 u69 69),(R Z5668 u100 100),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u121 Z2119 121),Z7197,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3447⟩,⟨⟨Z476,(R Z5128 u100 100),Z476,Z476⟩,⟨(R Z1313 u18 18),Z6685,(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7416,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3691⟩,⟨⟨(R Z647 u69 69),Z5269,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1726,Z6849,Z1726,Z1726⟩,⟨Z2652,Z7675,Z2652,Z2652⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4780,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 (R Z913 u66 66) 82),(R (R Z5454 u27 27) u91 91),(R u82 (R Z913 u66 66) 82),(R u82 (R Z913 u66 66) 82)⟩,⟨(R (R Z1976 u110 110) u118 118),Z7026,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7844 u44 44) u52 52),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4957 u27 27) u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5715 u124 124),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2186 u122 122),Z7267,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3519⟩,⟨⟨Z523,Z5159,Z523,Z523⟩,⟨(R Z1469 u61 61),Z6743,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2449 u112 112),Z7474,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3758⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5305 u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1771,Z6869,Z1771,Z1771⟩,⟨(R (R (R Z2717 u100 100) u120 120) u124 124),(R Z7714 u44 44),(R (R (R Z2717 u100 100) u120 120) u124 124),(R (R (R Z2717 u100 100) u120 120) u124 124)⟩,Z4167⟩⟩,⟨⟨⟨Z165,(R Z4840 u100 100),Z165,Z165⟩,⟨Z970,(R (R (R Z5479 u27 27) u91 91) u124 124),Z970,Z970⟩,⟨(R u71 Z2016 71),Z7063,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3326⟩,⟨⟨(R u71 Z369 71),Z5017,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1167 71),(R (R Z5772 u112 112) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2223,(R Z7287 u44 44),Z2223,Z2223⟩,Z3583⟩,⟨⟨(R u28 Z563 28),Z5198,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u62 Z1520 62),Z6772,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u121 Z2538 121),Z7599,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3806⟩,⟨⟨(R u71 Z736 71),(R Z5352 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1816 u100 100),Z6886,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7776,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R (R (R Z4322 u27 27) u91 91) u100 100)⟩⟩,⟨⟨⟨Z287,(R Z4876 u112 112),Z287,Z287⟩,⟨Z1023,(R Z5526 u100 100),Z1023,Z1023⟩,⟨(R u56 Z2044 56),Z7152,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3385⟩,⟨⟨(R u65 Z430 65),Z5080,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1222 96),(R Z5826 u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),Z7348,(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,Z3645⟩,⟨⟨Z599,(R Z5223 u100 100),Z599,Z599⟩,⟨(R u1 Z1674 1),Z6811,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2613,(R Z7625 u52 52),Z2613,Z2613⟩,Z3862⟩,⟨⟨Z780,(R Z5380 u124 124),Z780,Z780⟩,⟨Z1898,(R Z6913 u44 44),Z1898,Z1898⟩,⟨(R Z2874 u120 120),(R Z7801 u52 52),(R Z2874 u120 120),(R Z2874 u120 120)⟩,(R Z4374 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4758,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R (R Z5425 u27 27) u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6977,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2962 121),(R (R Z7828 u44 44) u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4928,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1076,(R Z5676 u100 100),Z1076,Z1076⟩,⟨(R u121 Z2126 121),Z7201,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3469⟩,⟨⟨Z485,(R Z5132 u100 100),Z485,Z485⟩,⟨(R u28 Z1409 28),Z6723,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2403,Z7428,Z2403,Z2403⟩,Z3712⟩,⟨⟨Z652,(R Z5275 u124 124),Z652,Z652⟩,⟨Z1735,(R Z6854 u52 52),Z1735,Z1735⟩,⟨Z2658,(R Z7682 u44 44),Z2658,Z2658⟩,(R (R Z3990 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4797 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z924,(R (R Z5459 u27 27) u91 91),Z924,Z924⟩,⟨(R u7 Z1986 7),(R Z7031 u44 44),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R Z7848 u52 52),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4964 u27 27) u91 91) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1137 7),(R Z5730 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2200,Z7273,Z2200,Z2200⟩,Z3528⟩,⟨⟨(R Z543 u91 91),Z5167,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1487,Z6752,Z1487,Z1487⟩,⟨(R Z2453 u127 127),(R Z7479 u44 44),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3762⟩,⟨⟨Z705,(R (R Z5316 u27 27) u91 91),Z705,Z705⟩,⟨Z1787,Z6873,Z1787,Z1787⟩,⟨Z2735,Z7720,Z2735,Z2735⟩,Z4214⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R Z4844 u100 100),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨(R u28 Z987 28),(R (R Z5484 u27 27) u91 91),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2022 71),Z7075,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3352⟩,⟨⟨(R u1 Z389 1),(R Z5036 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),(R Z5781 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2230,Z7299,Z2230,Z2230⟩,Z3591⟩,⟨⟨Z577,Z5203,Z577,Z577⟩,⟨(R u96 Z1581 96),(R Z6777 u52 52),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u121 Z2547 121),(R Z7608 u44 44),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3828⟩,⟨⟨(R u71 Z745 71),(R Z5357 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1825,Z6892,Z1825,Z1825⟩,⟨(R u56 Z2826 56),Z7781,(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R (R Z4334 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z4892 u124 124),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1047,(R Z5540 u124 124),Z1047,Z1047⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z7159 u44 44),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,Z3412⟩,⟨⟨Z452,(R (R Z5091 u27 27) u91 91),Z452,Z452⟩,⟨(R u57 Z1242 57),(R Z5843 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),Z7377,(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,Z3653⟩,⟨⟨Z620,Z5231,Z620,Z620⟩,⟨(R u65 Z1694 65),(R Z6816 u52 52),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2634 u52 52),(R Z7632 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3873⟩,⟨⟨(R u96 Z790 96),(R Z5388 u124 124),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1903,Z6925,Z1903,Z1903⟩,⟨(R u56 Z2888 56),Z7807,(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R Z4490 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4666 u112 112) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z806 u112 112),(R Z5399 u112 112),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1914,Z6938,Z1914,Z1914⟩,⟨(R u57 Z2939 57),(R Z7814 u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4907,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1056,(R Z5582 u124 124),Z1056,Z1056⟩,⟨Z2083,(R Z7167 u44 44),Z2083,Z2083⟩,Z3425⟩,⟨⟨Z462,(R (R Z5096 u27 27) u91 91),Z462,Z462⟩,⟨(R u121 Z1271 121),Z6005,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7386 u52 52),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3665⟩,⟨⟨Z629,(R (R Z5251 u100 100) u112 112),Z629,Z629⟩,⟨(R u65 Z1703 65),Z6831,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2644,Z7662,Z2644,Z2644⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z897 82),(R (R (R Z5445 u27 27) u91 91) u100 100),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1954,Z7003,Z1954,Z1954⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7834,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4937 u27 27) u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1098 u18 18) u54 54),(R (R (R Z5691 u100 100) u112 112) u124 124),(R (R Z1098 u18 18) u54 54),(R (R Z1098 u18 18) u54 54)⟩,⟨(R (R Z2159 u44 44) u46 46),Z7232,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3498⟩,⟨⟨(R Z492 u66 66),Z5142,(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R (R u28 (R Z1419 u27 27) 28) u32 32),(R Z6729 u52 52),(R (R u28 (R Z1419 u27 27) 28) u32 32),(R (R u28 (R Z1419 u27 27) 28) u32 32)⟩,⟨(R u63 Z2411 63),Z7462,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3733⟩,⟨⟨(R Z675 u46 46),(R Z5285 u112 112),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R Z1760 u66 66) u100 100),Z6860,(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨Z2663,Z7699,Z2663,Z2663⟩,(R Z4074 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4807 u27 27) u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z947,(R (R Z5467 u27 27) u91 91),Z947,Z947⟩,⟨(R u7 Z1995 7),Z7047,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z362 71),(R Z4977 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1146 7),Z5743,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2212 u44 44),(R Z7279 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3547⟩,⟨⟨(R u28 Z549 28),(R (R Z5176 u112 112) u124 124),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6759,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z7488 u52 52),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3780⟩,⟨⟨(R u7 Z716 7),(R (R Z5321 u27 27) u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1802,(R Z6878 u44 44),Z1802,Z1802⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7727 u44 44),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4254 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4861 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1003,(R (R Z5494 u27 27) u91 91),Z1003,Z1003⟩,⟨Z2032,Z7102,Z2032,Z2032⟩,Z3372⟩,⟨⟨(R u65 Z415 65),Z5059,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u56 Z1195 56),(R Z5796 u112 112),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2236,Z7304,Z2236,Z2236⟩,Z3610⟩,⟨⟨Z587,(R (R Z5212 u27 27) u91 91),Z587,Z587⟩,⟨(R u128 (R u96 Z1642 96) 128),Z6786,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R (R Z2581 u52 52) u54 54),Z7618,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3835⟩,⟨⟨Z754,Z5365,Z754,Z754⟩,⟨Z1871,(R Z6897 u44 44),Z1871,Z1871⟩,⟨(R u63 (R u56 Z2833 56) 63),Z7786,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,(R (R Z4347 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4733,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u82 (R u65 Z843 65) 82),(R Z5410 u124 124),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R Z1922 u69 69),(R Z6942 u44 44),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u57 Z2946 57),Z7820,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4915,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1064,(R Z5659 u100 100),Z1064,Z1064⟩,⟨(R u121 Z2112 121),Z7182,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3443⟩,⟨⟨Z470,Z5109,Z470,Z470⟩,⟨Z1288,Z6469,Z1288,Z1288⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7392 u44 44),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3674⟩,⟨⟨Z641,(R Z5261 u112 112),Z641,Z641⟩,⟨Z1717,(R Z6835 u44 44),Z1717,Z1717⟩,⟨Z2648,(R Z7671 u52 52),Z2648,Z2648⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4770,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 Z905 82),(R (R (R Z5449 u27 27) u91 91) u100 100),(R u82 Z905 82),(R u82 Z905 82)⟩,⟨(R Z1973 u118 118),(R Z7018 u44 44),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z3020 57),(R (R Z7838 u44 44) u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z334,(R (R Z4952 u27 27) u91 91),Z334,Z334⟩,⟨Z1105,(R (R Z5703 u100 100) u124 124),Z1105,Z1105⟩,⟨Z2177,Z7260,Z2177,Z2177⟩,Z3505⟩,⟨⟨Z515,Z5151,Z515,Z515⟩,⟨Z1455,Z6740,Z1455,Z1455⟩,⟨Z2438,Z7469,Z2438,Z2438⟩,Z3739⟩,⟨⟨Z680,(R (R Z5296 u112 112) u124 124),Z680,Z680⟩,⟨(R (R Z1764 u66 66) u100 100),(R Z6865 u44 44),(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨(R (R (R Z2713 u100 100) u120 120) u124 124),(R Z7710 u52 52),(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z2713 u100 100) u120 120) u124 124)⟩,(R Z4142 u100 100)⟩⟩,⟨⟨⟨Z162,(R Z4814 u100 100),Z162,Z162⟩,⟨(R Z967 u91 91),(R (R Z5473 u27 27) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u71 Z2010 71),Z7060,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3319⟩,⟨⟨(R u71 Z366 71),Z5008,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1161 71),Z5764,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2220,Z7284,Z2220,Z2220⟩,Z3570⟩,⟨⟨Z557,(R (R Z5193 u27 27) u91 91),Z557,Z557⟩,⟨(R u62 Z1510 62),Z6763,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u57 Z2512 57),Z7583,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3801⟩,⟨⟨(R u7 Z723 7),Z5329,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1813 u100 100),(R Z6883 u52 52),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2764,Z7769,Z2764,Z2764⟩,Z4283⟩⟩,⟨⟨⟨Z268,(R Z4869 u112 112),Z268,Z268⟩,⟨(R u82 Z1012 82),(R (R (R Z5504 u27 27) u91 91) u124 124),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u56 Z2038 56),Z7145,(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3378⟩,⟨⟨(R u65 Z424 65),(R Z5071 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1210 96),(R Z5817 u112 112),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2240,Z7337,Z2240,Z2240⟩,Z3632⟩,⟨⟨(R Z596 u92 92),(R (R Z5216 u27 27) u91 91),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u1 Z1663 1),Z6790,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u82 Z2590 82),Z7622,(R u82 Z2590 82),(R u82 Z2590 82)⟩,Z3859⟩,⟨⟨Z771,Z5374,Z771,Z771⟩,⟨Z1894,Z6909,Z1894,Z1894⟩,⟨Z2864,(R (R Z7792 u44 44) u52 52),Z2864,Z2864⟩,(R (R (R Z4361 u27 27) u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4754,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),(R (R Z5421 u27 27) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1928,(R Z6969 u52 52),Z1928,Z1928⟩,⟨(R u121 Z2956 121),Z7824,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4925 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1073 u69 69),(R (R Z5670 u100 100) u124 124),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u121 Z2121 121),(R Z7198 u44 44),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3449⟩,⟨⟨Z478,(R Z5129 u100 100),Z478,Z478⟩,⟨(R u82 Z1322 82),Z6713,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R Z2347 u125 125),Z7417,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3707⟩,⟨⟨(R Z649 u69 69),(R Z5270 u112 112),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1727,Z6850,Z1727,Z1727⟩,⟨Z2655,(R Z7676 u52 52),Z2655,Z2655⟩,(R Z3927 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4782 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 (R Z914 u66 66) 82),(R (R Z5455 u27 27) u91 91),(R u82 (R Z914 u66 66) 82),(R u82 (R Z914 u66 66) 82)⟩,⟨Z1977,(R Z7027 u44 44),Z1977,Z1977⟩,⟨(R u121 Z3058 121),(R Z7845 u44 44),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4959 u27 27) u91 91) u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1129,(R Z5718 u112 112),Z1129,Z1129⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7268 u44 44),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3521⟩,⟨⟨Z526,(R Z5163 u124 124),Z526,Z526⟩,⟨(R Z1472 u61 61),(R Z6744 u44 44),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z7475 u44 44),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3759⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5308 u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1773,(R Z6870 u44 44),Z1773,Z1773⟩,⟨(R (R (R Z2718 u100 100) u120 120) u124 124),(R Z7716 u52 52),(R (R (R Z2718 u100 100) u120 120) u124 124),(R (R (R Z2718 u100 100) u120 120) u124 124)⟩,(R Z4182 u124 124)⟩⟩,⟨⟨⟨Z166,(R Z4841 u100 100),Z166,Z166⟩,⟨(R u28 Z975 28),(R (R (R Z5481 u27 27) u91 91) u112 112),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u71 Z2018 71),(R Z7064 u44 44),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3328⟩,⟨⟨(R u71 Z370 71),Z5023,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1169 71),Z5775,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2224,(R (R Z7288 u44 44) u52 52),Z2224,Z2224⟩,Z3585⟩,⟨⟨Z573,Z5199,Z573,Z573⟩,⟨Z1553,Z6773,Z1553,Z1553⟩,⟨(R u121 Z2541 121),Z7605,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3823⟩,⟨⟨(R u71 Z739 71),(R Z5353 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1817,Z6888,Z1817,Z1817⟩,⟨(R (R Z2770 u118 118) u125 125),Z7777,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R (R Z4326 u27 27) u91 91)⟩⟩,⟨⟨⟨Z288,(R Z4881 u124 124),Z288,Z288⟩,⟨Z1025,(R (R Z5530 u100 100) u124 124),Z1025,Z1025⟩,⟨(R u56 Z2047 56),Z7153,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3386⟩,⟨⟨(R u65 Z431 65),(R Z5086 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1225 96),(R Z5830 u124 124),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R (R Z2290 u100 100) u112 112),Z7364,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,Z3647⟩,⟨⟨Z602,Z5225,Z602,Z602⟩,⟨(R u1 Z1675 1),Z6812,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2629,(R Z7627 u44 44),Z2629,Z2629⟩,Z3863⟩,⟨⟨(R Z783 u32 32),Z5382,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1899,(R Z6915 u52 52),Z1899,Z1899⟩,⟨(R (R Z2875 u120 120) u127 127),Z7803,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,(R Z4414 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4759,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z891 82),(R (R Z5427 u27 27) u91 91),(R u82 Z891 82),(R u82 Z891 82)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6986,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2963 121),(R Z7829 u44 44),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4931,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1078,(R (R Z5678 u100 100) u124 124),Z1078,Z1078⟩,⟨(R u121 Z2128 121),Z7221,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3470⟩,⟨⟨(R Z487 u66 66),(R Z5133 u100 100),(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R u28 Z1410 28),Z6724,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u63 Z2404 63),Z7438,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3713⟩,⟨⟨Z653,Z5277,Z653,Z653⟩,⟨Z1743,Z6855,Z1743,Z1743⟩,⟨Z2659,(R (R Z7683 u44 44) u52 52),Z2659,Z2659⟩,(R (R Z3991 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4801 u27 27) u91 91) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z938 u27 27),(R (R Z5460 u27 27) u91 91),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u7 Z1987 7),(R (R Z7032 u44 44) u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 Z3228 63),(R (R Z7849 u44 44) u52 52),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4967 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1139 7),(R (R Z5736 u112 112) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2204,(R Z7274 u44 44),Z2204,Z2204⟩,Z3531⟩,⟨⟨(R Z544 u91 91),Z5168,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1490,Z6755,Z1490,Z1490⟩,⟨Z2463,(R Z7481 u52 52),Z2463,Z2463⟩,Z3763⟩,⟨⟨(R u7 Z707 7),(R (R Z5317 u27 27) u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1788,(R Z6874 u44 44),Z1788,Z1788⟩,⟨Z2738,(R Z7721 u52 52),Z2738,Z2738⟩,Z4223⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R Z4845 u100 100),(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨(R u82 Z997 82),(R (R (R Z5486 u27 27) u91 91) u124 124),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u71 Z2023 71),Z7076,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3353⟩,⟨⟨(R u1 Z392 1),(R (R Z5040 u112 112) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),(R Z5784 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2232,Z7300,Z2232,Z2232⟩,Z3595⟩,⟨⟨Z579,(R Z5206 u124 124),Z579,Z579⟩,⟨(R u96 Z1582 96),Z6778,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u121 Z2548 121),Z7612,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3829⟩,⟨⟨(R u71 Z746 71),(R Z5359 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1831,Z6893,Z1831,Z1831⟩,⟨(R u63 (R u56 Z2827 56) 63),Z7782,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,(R (R Z4338 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z4896 u124 124),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1049,(R Z5549 u124 124),Z1049,Z1049⟩,⟨(R (R Z2078 u100 100) u112 112),Z7160,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z3413⟩,⟨⟨Z453,(R (R Z5092 u27 27) u91 91),Z453,Z453⟩,⟨(R u57 Z1244 57),(R (R Z5845 u112 112) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2295,(R Z7379 u44 44),Z2295,Z2295⟩,Z3654⟩,⟨⟨Z621,(R Z5233 u124 124),Z621,Z621⟩,⟨(R u65 Z1695 65),Z6823,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2635 u52 52),Z7637,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3874⟩,⟨⟨Z795,(R Z5390 u112 112),Z795,Z795⟩,⟨Z1905,Z6926,Z1905,Z1905⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z7808 u44 44),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,(R Z4497 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4686 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,(R (R Z5401 u112 112) u124 124),Z811,Z811⟩,⟨(R Z1919 u69 69),Z6939,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u57 Z2940 57),(R Z7817 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4909 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1058,(R Z5653 u100 100),Z1058,Z1058⟩,⟨(R u57 Z2086 57),(R (R Z7168 u44 44) u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3427⟩,⟨⟨Z464,(R (R Z5097 u27 27) u91 91),Z464,Z464⟩,⟨(R u121 Z1279 121),(R Z6013 u44 44),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7388 u44 44),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3670⟩,⟨⟨Z631,(R Z5254 u100 100),Z631,Z631⟩,⟨(R u65 Z1704 65),Z6832,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2645,(R Z7665 u52 52),Z2645,Z2645⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4764,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u82 Z899 82),(R (R (R Z5446 u27 27) u91 91) u100 100),(R u82 Z899 82),(R u82 Z899 82)⟩,⟨Z1957,Z7010,Z1957,Z1957⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7835 u52 52),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4943,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1101 u18 18) u54 54),(R (R Z5696 u100 100) u124 124),(R (R Z1101 u18 18) u54 54),(R (R Z1101 u18 18) u54 54)⟩,⟨(R Z2161 u46 46),Z7242,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3500⟩,⟨⟨Z493,Z5144,Z493,Z493⟩,⟨(R (R u28 Z1420 28) u32 32),Z6731,(R (R u28 Z1420 28) u32 32),(R (R u28 Z1420 28) u32 32)⟩,⟨(R u63 Z2413 63),Z7463,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3735⟩,⟨⟨(R Z677 u46 46),Z5288,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R Z1761 u66 66) u100 100),(R Z6861 u52 52),(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨Z2664,Z7706,Z2664,Z2664⟩,Z4082⟩⟩,⟨⟨⟨Z141,(R (R Z4808 u27 27) u91 91),Z141,Z141⟩,⟨Z950,(R (R Z5468 u27 27) u91 91),Z950,Z950⟩,⟨(R u7 Z1996 7),Z7048,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z363 71),(R Z4994 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1148 7),(R Z5748 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2216,(R Z7281 u52 52),Z2216,Z2216⟩,Z3550⟩,⟨⟨Z551,Z5179,Z551,Z551⟩,⟨(R Z1499 u125 125),(R Z6760 u44 44),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7572,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3782⟩,⟨⟨(R u7 Z719 7),(R (R Z5322 u27 27) u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1803,(R (R Z6879 u44 44) u52 52),Z1803,Z1803⟩,⟨Z2757,(R (R Z7728 u44 44) u52 52),Z2757,Z2757⟩,(R (R Z4255 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4864,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1006,(R (R Z5495 u27 27) u91 91),Z1006,Z1006⟩,⟨(R u56 Z2033 56),Z7112,(R u56 Z2033 56),(R u56 Z2033 56)⟩,Z3373⟩,⟨⟨(R u65 Z418 65),(R Z5061 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u56 Z1198 56),(R Z5798 u112 112),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2237,Z7326,Z2237,Z2237⟩,Z3611⟩,⟨⟨Z590,(R (R Z5213 u27 27) u91 91),Z590,Z590⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6787,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R (R (R Z2582 u18 18) u52 52) u54 54),(R Z7619 u44 44),(R (R (R Z2582 u18 18) u52 52) u54 54),(R (R (R Z2582 u18 18) u52 52) u54 54)⟩,Z3839⟩,⟨⟨Z758,(R Z5366 u112 112),Z758,Z758⟩,⟨Z1874,Z6898,Z1874,Z1874⟩,⟨(R u63 Z2836 63),(R Z7787 u44 44),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R (R Z4350 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4736 u27 27) u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u82 (R u65 Z845 65) 82),(R Z5413 u124 124),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R Z1923 u69 69),(R Z6944 u52 52),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u57 Z2947 57),(R Z7821 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4917,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1067,(R (R Z5661 u100 100) u124 124),Z1067,Z1067⟩,⟨(R u121 Z2115 121),Z7195,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3445⟩,⟨⟨Z472,(R Z5113 u124 124),Z472,Z472⟩,⟨(R u28 Z1291 28),Z6509,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7393 u44 44) u52 52),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3675⟩,⟨⟨Z644,Z5264,Z644,Z644⟩,⟨Z1723,(R Z6837 u52 52),Z1723,Z1723⟩,⟨Z2649,Z7673,Z2649,Z2649⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4772 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z908 82),(R (R (R Z5450 u27 27) u91 91) u100 100),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7020 u52 52),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z3021 57),(R Z7840 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4954 u27 27) u91 91) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u82 Z1108 82),(R Z5710 u112 112),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7265,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3506⟩,⟨⟨(R Z518 u27 27),Z5153,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1461,Z6741,Z1461,Z1461⟩,⟨Z2440,(R Z7470 u44 44),Z2440,Z2440⟩,Z3756⟩,⟨⟨Z683,Z5299,Z683,Z683⟩,⟨Z1765,Z6866,Z1765,Z1765⟩,⟨(R (R Z2715 u100 100) u120 120),Z7712,(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩,Z4150⟩⟩,⟨⟨⟨Z163,(R Z4824 u124 124),Z163,Z163⟩,⟨(R Z968 u91 91),(R (R (R Z5474 u27 27) u91 91) u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u71 Z2012 71),Z7061,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3321⟩,⟨⟨(R u71 Z367 71),(R Z5010 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1163 71),(R Z5766 u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2221,(R Z7285 u52 52),Z2221,Z2221⟩,Z3581⟩,⟨⟨(R u28 Z558 28),(R Z5196 u100 100),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u62 Z1518 62),Z6764,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u57 Z2518 57),(R Z7584 u44 44),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3803⟩,⟨⟨(R u7 Z725 7),Z5330,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1814 u100 100),Z6884,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7770,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z4306 u124 124)⟩⟩,⟨⟨⟨Z269,Z4872,Z269,Z269⟩,⟨Z1015,(R Z5521 u100 100),Z1015,Z1015⟩,⟨Z2041,Z7146,Z2041,Z2041⟩,Z3382⟩,⟨⟨(R u65 Z427 65),(R (R Z5073 u27 27) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1213 96),(R Z5819 u112 112),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2241,(R Z7341 u52 52),Z2241,Z2241⟩,Z3642⟩,⟨⟨(R Z597 u92 92),(R (R Z5218 u27 27) u91 91),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u1 Z1666 1),(R Z6791 u52 52),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u82 Z2602 82),(R Z7623 u44 44),(R u82 Z2602 82),(R u82 Z2602 82)⟩,Z3860⟩,⟨⟨Z776,(R Z5375 u112 112),Z776,Z776⟩,⟨Z1895,Z6911,Z1895,Z1895⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z7796 u52 52),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,(R (R (R Z4362 u27 27) u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4756 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z853 65),(R (R Z5422 u27 27) u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1931,Z6974,Z1931,Z1931⟩,⟨(R u121 Z2957 121),(R Z7825 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4926,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1074 u69 69),(R Z5672 u100 100),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u121 Z2123 121),Z7199,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3456⟩,⟨⟨Z479,(R Z5130 u100 100),Z479,Z479⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z6715,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2401,Z7418,Z2401,Z2401⟩,Z3708⟩,⟨⟨(R Z650 u69 69),Z5271,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1729,Z6851,Z1729,Z1729⟩,⟨Z2656,Z7677,Z2656,Z2656⟩,Z3978⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4784 u27 27) u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u82 (R Z915 u66 66) 82),(R (R (R Z5457 u27 27) u91 91) u112 112),(R u82 (R Z915 u66 66) 82),(R u82 (R Z915 u66 66) 82)⟩,⟨(R u7 Z1981 7),Z7028,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3069 u91 91) u124 124) u127 127),(R Z7846 u52 52),(R (R (R Z3069 u91 91) u124 124) u127 127),(R (R (R Z3069 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4960 u27 27) u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1132 7),(R Z5723 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z7270 u52 52),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3522⟩,⟨⟨(R Z540 u91 91),(R Z5165 u112 112),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1484,(R Z6746 u52 52),Z1484,Z1484⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z7477 u52 52),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3760⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5313 u27 27) u91 91),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1777,Z6871,Z1777,Z1777⟩,⟨Z2719,Z7718,Z2719,Z2719⟩,(R Z4206 u100 100)⟩⟩,⟨⟨⟨Z184,(R (R Z4842 u100 100) u112 112),Z184,Z184⟩,⟨Z976,(R (R Z5482 u27 27) u91 91),Z976,Z976⟩,⟨(R u71 Z2019 71),Z7069,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3335⟩,⟨⟨Z386,Z5025,Z386,Z386⟩,⟨(R u71 Z1171 71),(R Z5777 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2225,(R Z7289 u44 44),Z2225,Z2225⟩,Z3586⟩,⟨⟨Z574,Z5200,Z574,Z574⟩,⟨(R u63 Z1569 63),Z6774,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u121 Z2542 121),Z7606,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3826⟩,⟨⟨(R u71 Z740 71),(R Z5355 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1819,Z6889,Z1819,Z1819⟩,⟨(R Z2771 u125 125),(R Z7778 u44 44),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R (R Z4329 u27 27) u91 91)⟩⟩,⟨⟨⟨Z289,(R Z4885 u112 112),Z289,Z289⟩,⟨Z1032,(R Z5535 u112 112),Z1032,Z1032⟩,⟨Z2048,(R Z7156 u52 52),Z2048,Z2048⟩,Z3388⟩,⟨⟨Z436,(R (R Z5088 u27 27) u91 91),Z436,Z436⟩,⟨(R Z1231 u120 120),(R Z5833 u124 124),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R (R Z2292 u100 100) u124 124),Z7371,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3649⟩,⟨⟨Z611,Z5229,Z611,Z611⟩,⟨(R u65 Z1689 65),Z6813,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,(R (R Z7628 u44 44) u52 52),Z2632,Z2632⟩,Z3866⟩,⟨⟨Z785,(R Z5383 u112 112),Z785,Z785⟩,⟨Z1900,Z6919,Z1900,Z1900⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7804 u44 44),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4474 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4760,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 Z892 82),(R (R (R Z5429 u27 27) u91 91) u124 124),(R u82 Z892 82),(R u82 Z892 82)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6987,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7830 u52 52),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),Z4932,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1079,(R (R Z5680 u100 100) u112 112),Z1079,Z1079⟩,⟨Z2131,Z7222,Z2131,Z2131⟩,Z3471⟩,⟨⟨(R Z488 u66 66),(R (R Z5136 u100 100) u124 124),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u28 Z1414 28),Z6725,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u63 Z2407 63),Z7454,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3718⟩,⟨⟨Z654,Z5279,Z654,Z654⟩,⟨Z1744,Z6857,Z1744,Z1744⟩,⟨Z2660,(R Z7685 u52 52),Z2660,Z2660⟩,(R Z4002 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4802 u27 27) u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z940,(R (R (R Z5462 u27 27) u91 91) u124 124),Z940,Z940⟩,⟨(R u7 Z1990 7),(R Z7036 u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 Z3231 63),(R Z7850 u44 44),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z343 7),Z4969,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1141 7),Z5738,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2207,(R Z7276 u52 52),Z2207,Z2207⟩,Z3534⟩,⟨⟨(R Z545 u91 91),(R Z5170 u124 124),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6756,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7482,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3775⟩,⟨⟨(R u7 Z710 7),(R (R Z5318 u27 27) u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1789,Z6875,Z1789,Z1789⟩,⟨(R (R Z2740 u54 54) u61 61),Z7722,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4227 u112 112)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),(R (R Z4847 u100 100) u124 124),(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨(R u82 Z999 82),(R (R (R Z5488 u27 27) u91 91) u112 112),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2024,Z7077,Z2024,Z2024⟩,Z3355⟩,⟨⟨(R u1 Z398 1),Z5043,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1177,(R Z5789 u112 112),Z1177,Z1177⟩,⟨Z2233,Z7301,Z2233,Z2233⟩,Z3606⟩,⟨⟨Z581,(R (R Z5208 u27 27) u91 91),Z581,Z581⟩,⟨(R (R Z1605 u91 91) u127 127),Z6781,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u121 Z2550 121),Z7613,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3830⟩,⟨⟨(R u71 Z748 71),(R (R Z5361 u100 100) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6894,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u56 Z2829 56),(R Z7783 u44 44),(R u56 Z2829 56),(R u56 Z2829 56)⟩,(R (R (R Z4342 u27 27) u91 91) u112 112)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4899 u124 124),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1051,(R Z5557 u124 124),Z1051,Z1051⟩,⟨(R (R Z2079 u100 100) u120 120),Z7162,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3415⟩,⟨⟨Z456,(R (R Z5093 u27 27) u91 91),Z456,Z456⟩,⟨(R u57 Z1245 57),(R (R Z5848 u112 112) u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2310,Z7383,Z2310,Z2310⟩,Z3656⟩,⟨⟨Z623,(R Z5247 u100 100),Z623,Z623⟩,⟨(R u65 Z1698 65),Z6824,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2640,(R Z7641 u52 52),Z2640,Z2640⟩,Z3875⟩,⟨⟨(R u96 Z796 96),Z5392,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1908,Z6927,Z1908,Z1908⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z7810 u52 52),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,(R (R Z4506 u100 100) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4702 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),(R Z5406 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1920 u69 69),Z6940,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u57 Z2941 57),Z7818,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4912,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1060,(R Z5655 u100 100),Z1060,Z1060⟩,⟨(R u57 Z2089 57),Z7171,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3428⟩,⟨⟨Z467,(R (R Z5098 u27 27) u91 91),Z467,Z467⟩,⟨(R u121 Z1280 121),Z6029,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2334,(R Z7390 u52 52),Z2334,Z2334⟩,Z3671⟩,⟨⟨Z632,(R (R Z5256 u100 100) u124 124),Z632,Z632⟩,⟨Z1706,Z6833,Z1706,Z1706⟩,⟨Z2646,Z7667,Z2646,Z2646⟩,Z3880⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z4766 u124 124),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u82 Z901 82),(R (R (R (R Z5447 u27 27) u91 91) u100 100) u112 112),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨Z1963,(R Z7012 u44 44),Z1963,Z1963⟩,⟨Z3018,Z7836,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z332 71),Z4947,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1102 u18 18) u54 54),(R Z5698 u100 100),(R (R Z1102 u18 18) u54 54),(R (R Z1102 u18 18) u54 54)⟩,⟨(R (R Z2162 u44 44) u46 46),Z7258,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3501⟩,⟨⟨Z500,(R Z5146 u124 124),Z500,Z500⟩,⟨Z1447,Z6732,Z1447,Z1447⟩,⟨(R u63 Z2415 63),(R Z7466 u52 52),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3737⟩,⟨⟨(R Z678 u46 46),(R Z5290 u124 124),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R Z1762 u66 66) u100 100),Z6863,(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨Z2665,Z7707,Z2665,Z2665⟩,(R (R Z4130 u27 27) u91 91)⟩⟩,⟨⟨⟨Z156,(R (R Z4809 u27 27) u91 91),Z156,Z156⟩,⟨(R Z964 u91 91),(R (R Z5469 u27 27) u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u7 Z1997 7),(R Z7049 u44 44),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3317⟩,⟨⟨(R u71 Z364 71),(R (R Z5000 u100 100) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1149 7),Z5757,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2217,Z7282,Z2217,Z2217⟩,Z3564⟩,⟨⟨(R u28 Z552 28),(R Z5181 u124 124),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u62 Z1507 62),Z6761,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2507,(R Z7576 u52 52),Z2507,Z2507⟩,Z3784⟩,⟨⟨(R u7 Z720 7),(R (R Z5323 u27 27) u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1805,(R Z6880 u44 44),Z1805,Z1805⟩,⟨Z2758,(R Z7730 u52 52),Z2758,Z2758⟩,Z4259⟩⟩,⟨⟨⟨Z247,(R Z4866 u124 124),Z247,Z247⟩,⟨(R u82 Z1008 82),(R (R (R Z5497 u27 27) u91 91) u124 124),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z2035,Z7122,Z2035,Z2035⟩,Z3375⟩,⟨⟨(R u65 Z421 65),Z5068,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u56 Z1201 56),(R (R Z5800 u112 112) u124 124),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2238,Z7327,Z2238,Z2238⟩,Z3613⟩,⟨⟨(R Z593 u92 92),(R (R Z5214 u27 27) u91 91),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z6788,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R (R (R Z2586 u18 18) u52 52) u54 54),Z7620,(R (R (R Z2586 u18 18) u52 52) u54 54),(R (R (R Z2586 u18 18) u52 52) u54 54)⟩,Z3854⟩,⟨⟨Z762,Z5369,Z762,Z762⟩,⟨Z1879,(R Z6899 u52 52),Z1879,Z1879⟩,⟨(R u63 Z2839 63),(R Z7789 u52 52),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R (R Z4354 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4739 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u82 (R u65 Z847 65) 82),(R (R (R Z5419 u27 27) u91 91) u100 100),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1924,Z6965,Z1924,Z1924⟩,⟨(R (R u57 Z2948 57) u61 61),Z7822,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4919 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1070 u69 69),(R Z5666 u100 100),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u121 Z2117 121),Z7196,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3446⟩,⟨⟨Z473,(R Z5127 u100 100),Z473,Z473⟩,⟨(R u28 Z1300 28),(R Z6681 u52 52),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7397 u52 52),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3677⟩,⟨⟨(R Z646 u69 69),(R Z5266 u124 124),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1724,Z6848,Z1724,Z1724⟩,⟨Z2651,(R Z7674 u44 44),Z2651,Z2651⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4776,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 (R Z911 u66 66) 82),(R (R (R (R Z5452 u27 27) u91 91) u100 100) u124 124),(R u82 (R Z911 u66 66) 82),(R u82 (R Z911 u66 66) 82)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7023 u44 44),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7843 u44 44),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4955 u27 27) u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u82 Z1114 82),Z5712,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7266,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3517⟩,⟨⟨(R Z519 u27 27),(R Z5155 u124 124),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1464,Z6742,Z1464,Z1464⟩,⟨(R (R Z2448 u112 112) u127 127),(R Z7472 u52 52),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3757⟩,⟨⟨Z689,(R Z5301 u124 124),Z689,Z689⟩,⟨Z1768,(R Z6867 u52 52),Z1768,Z1768⟩,⟨(R (R Z2716 u100 100) u124 124),Z7713,(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩,Z4165⟩⟩,⟨⟨⟨Z164,(R Z4838 u100 100),Z164,Z164⟩,⟨(R Z969 u91 91),(R (R Z5475 u27 27) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u71 Z2013 71),Z7062,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3325⟩,⟨⟨(R u71 Z368 71),Z5015,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1165 71),(R Z5770 u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2222,Z7286,Z2222,Z2222⟩,Z3582⟩,⟨⟨(R u28 Z560 28),Z5197,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u62 Z1519 62),Z6767,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u121 Z2535 121),(R Z7586 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3805⟩,⟨⟨(R u71 Z733 71),Z5335,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1815 u100 100),Z6885,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7771,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R (R Z4314 u27 27) u91 91)⟩⟩,⟨⟨⟨Z270,(R Z4874 u124 124),Z270,Z270⟩,⟨(R Z1021 u92 92),(R Z5523 u100 100),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u56 Z2042 56),Z7147,(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3384⟩,⟨⟨(R u65 Z428 65),(R Z5076 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1219 96),(R (R Z5821 u112 112) u124 124),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2272,Z7347,Z2272,Z2272⟩,Z3644⟩,⟨⟨(R Z598 u92 92),(R (R (R Z5220 u27 27) u91 91) u124 124),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u1 Z1672 1),Z6810,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2607 u118 118) u122 122),Z7624,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3861⟩,⟨⟨(R Z779 u32 32),Z5378,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1897,Z6912,Z1897,Z1897⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z7799 u44 44),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,(R (R (R Z4363 u27 27) u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4757,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5424 u27 27) u91 91) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1937,Z6976,Z1937,Z1937⟩,⟨(R u121 Z2961 121),(R Z7827 u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4927,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1075 u69 69),(R (R Z5673 u100 100) u112 112),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u121 Z2125 121),(R Z7200 u52 52),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3458⟩,⟨⟨Z482,(R (R Z5131 u100 100) u112 112),Z482,Z482⟩,⟨(R u28 Z1408 28),Z6716,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2402,(R Z7421 u52 52),Z2402,Z2402⟩,Z3710⟩,⟨⟨(R Z651 u69 69),Z5273,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1730,(R Z6852 u44 44),Z1730,Z1730⟩,⟨Z2657,(R Z7680 u52 52),Z2657,Z2657⟩,(R (R Z3989 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4795,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z5458 u27 27) u91 91),(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u7 Z1984 7),(R Z7029 u52 52),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z7847,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4962 u27 27) u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),(R Z5725 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2189,Z7272,Z2189,Z2189⟩,Z3524⟩,⟨⟨Z541,Z5166,Z541,Z541⟩,⟨Z1485,Z6749,Z1485,Z1485⟩,⟨(R (R Z2452 u112 112) u127 127),Z7478,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3761⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R (R Z5315 u27 27) u91 91) u100 100),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1782,(R Z6872 u52 52),Z1782,Z1782⟩,⟨Z2731,(R Z7719 u44 44),Z2731,Z2731⟩,Z4211⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4843 u100 100),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u28 Z978 28),(R (R Z5483 u27 27) u91 91),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2021 71),Z7074,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3351⟩,⟨⟨Z387,(R Z5027 u124 124),Z387,Z387⟩,⟨(R u71 Z1172 71),Z5779,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2226,Z7294,Z2226,Z2226⟩,Z3589⟩,⟨⟨Z576,(R Z5201 u112 112),Z576,Z576⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z6775 u44 44),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R u121 Z2544 121),Z7607,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3827⟩,⟨⟨(R u71 Z742 71),(R (R Z5356 u100 100) u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1822,Z6890,Z1822,Z1822⟩,⟨Z2825,(R Z7780 u52 52),Z2825,Z2825⟩,(R (R Z4330 u27 27) u91 91)⟩⟩,⟨⟨⟨Z293,(R (R Z4887 u112 112) u124 124),Z293,Z293⟩,⟨Z1046,Z5536,Z1046,Z1046⟩,⟨Z2052,Z7158,Z2052,Z2052⟩,Z3390⟩,⟨⟨Z440,(R (R (R Z5090 u27 27) u91 91) u100 100),Z440,Z440⟩,⟨Z1235,(R (R Z5841 u112 112) u124 124),Z1235,Z1235⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R Z7373 u44 44),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,Z3651⟩,⟨⟨Z615,Z5230,Z615,Z615⟩,⟨(R u65 Z1692 65),(R Z6814 u44 44),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2633,(R Z7630 u52 52),Z2633,Z2633⟩,Z3868⟩,⟨⟨(R u96 Z787 96),Z5386,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1902,Z6924,Z1902,Z1902⟩,⟨(R Z2877 u127 127),(R Z7806 u52 52),(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R Z4478 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4761 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z894 82),(R (R (R Z5443 u27 27) u91 91) u100 100),(R u82 Z894 82),(R u82 Z894 82)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6988 u44 44),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7832 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4933,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1084,(R Z5683 u100 100),Z1084,Z1084⟩,⟨Z2136,(R Z7223 u44 44),Z2136,Z2136⟩,Z3472⟩,⟨⟨(R Z490 u66 66),Z5138,(R Z490 u66 66),(R Z490 u66 66)⟩,⟨(R (R u28 (R Z1415 u27 27) 28) u32 32),Z6726,(R (R u28 (R Z1415 u27 27) 28) u32 32),(R (R u28 (R Z1415 u27 27) 28) u32 32)⟩,⟨Z2408,Z7455,Z2408,Z2408⟩,Z3719⟩,⟨⟨Z657,Z5281,Z657,Z657⟩,⟨Z1746,Z6858,Z1746,Z1746⟩,⟨Z2661,Z7686,Z2661,Z2661⟩,Z4059⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4805 u27 27) u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z942 u27 27),(R (R Z5465 u27 27) u91 91),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u7 Z1992 7),Z7038,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7851 u44 44) u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4973,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1143 7),Z5739,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2209,Z7277,Z2209,Z2209⟩,Z3545⟩,⟨⟨Z546,(R Z5172 u112 112),Z546,Z546⟩,⟨(R (R Z1496 u94 94) u125 125),Z6757,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7483 u44 44),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3776⟩,⟨⟨(R u7 Z713 7),(R (R Z5319 u27 27) u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1790,(R Z6876 u52 52),Z1790,Z1790⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7723 u44 44),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4231⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4852 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u82 Z1000 82),(R (R (R Z5490 u27 27) u91 91) u112 112),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2030,(R Z7078 u44 44),Z2030,Z2030⟩,Z3357⟩,⟨⟨(R u1 Z402 1),(R Z5052 u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1182,Z5790,Z1182,Z1182⟩,⟨Z2234,Z7302,Z2234,Z2234⟩,Z3608⟩,⟨⟨Z583,(R (R (R Z5210 u27 27) u91 91) u100 100),Z583,Z583⟩,⟨(R u96 Z1640 96),Z6784,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u121 Z2551 121),(R Z7614 u44 44),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3831⟩,⟨⟨(R u71 Z749 71),Z5363,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6895,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7784,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,(R (R Z4345 u27 27) u91 91)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4904,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1053,(R (R Z5570 u112 112) u124 124),Z1053,Z1053⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z7163 u44 44),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,Z3422⟩,⟨⟨Z459,(R (R Z5094 u27 27) u91 91),Z459,Z459⟩,⟨(R u121 Z1268 121),(R Z5858 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7384 u44 44),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3658⟩,⟨⟨Z625,(R Z5248 u100 100),Z625,Z625⟩,⟨(R u65 Z1700 65),(R Z6825 u44 44),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2642,Z7654,Z2642,Z2642⟩,Z3876⟩,⟨⟨(R u96 Z798 96),Z5393,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1909,(R Z6928 u44 44),Z1909,Z1909⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z7812 u44 44),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩,(R Z4614 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34404 ok34404)
